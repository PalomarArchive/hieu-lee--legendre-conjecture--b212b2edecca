"""Select the proof dependencies of a target from a pinned Lean NDJSON export (format 3.1).

Name and universe records are cheap enough to keep in full. Store only three
edges per expression (a negative edge names a declaration). This allows an
exact backward traversal without keeping the JSON objects of millions of
expressions resident. Lean checks the output before any theorem can use it.
"""

from array import array
from pathlib import Path
import sys

try:
    import orjson as json
except ImportError:
    import json


def edges(record):
    if "app" in record:
        v = record["app"]
        return v["fn"], v["arg"], 0
    if "const" in record:
        return -record["const"]["name"], 0, 0
    if "lam" in record or "forallE" in record:
        v = record.get("lam") or record["forallE"]
        return v["type"], v["body"], 0
    if "letE" in record:
        v = record["letE"]
        return v["type"], v["value"], v["body"]
    if "proj" in record:
        v = record["proj"]
        return -v["typeName"], v["struct"], 0
    if {"sort", "bvar", "strVal", "natVal"}.isdisjoint(record):
        raise ValueError(f"unexpected expression {record.keys()}")
    return 0, 0, 0


def declaration(record):
    if "inductive" in record:
        v = record["inductive"]
        group = v["types"] + v["ctors"] + v["recs"]
        return ([item["name"] for item in group], [item["type"] for item in group] +
                [rule["rhs"] for rec in v["recs"] for rule in rec["rules"]])
    v, = record.values()
    deps = [v["type"]]
    if "value" in v:
        deps.append(v["value"])
    return [v["name"]], deps


def select(source, imported, targets):
    names = [""]
    decls = {}
    children = array("i")
    with source.open("rb") as stream:
        if json.loads(next(stream))["meta"]["format"]["version"] != "3.1.0":
            raise ValueError("unexpected export format")
        for line in stream:
            obj = json.loads(line)
            if "ie" in obj:
                if 3 * obj["ie"] != len(children):
                    raise ValueError("expected dense expression IDs")
                children.extend(edges(obj))
            elif "in" in obj:
                if obj["in"] != len(names):
                    raise ValueError("expected dense name IDs")
                v = obj.get("str") or obj["num"]
                part = v["str"] if "str" in v else str(v["i"])
                names.append((names[v["pre"]] + "." if v["pre"] else "") + part)
            elif "il" not in obj:
                group = declaration(obj)
                for name in group[0]:
                    decls[name] = group

    todo = [-names.index(t) for t in targets]
    used = set()
    keep = bytearray(len(children) // 3)
    while todo:
        i = todo.pop()
        if i < 0:
            if -i not in used and names[-i] not in imported:
                group, deps = decls[-i]
                used.update(group)
                todo.extend(deps)
        elif not keep[i]:
            keep[i] = 1
            todo.extend(children[3*i:3*i+3])
    return used, keep, names.index("_private.OAI")


def write_slice(source, dest, used, keep, private_root):
    with source.open("rb") as stream, dest.open("wb") as out:
        out.write(next(stream))
        index = 0
        for line in stream:
            # Keys in these two pinned exports are sorted. String values have
            # escaped quotes, so they cannot supply the literal key below.
            # A single module cannot contain two private declarations with the
            # same user name. Retain their full original module paths under
            # a fresh ordinary root. References use the same name index.
            if line.startswith(b'{"in":%d,' % private_root):
                line = b'{"in":%d,"str":{"pre":0,"str":"CheckedPrivateOAI"}}\n' % private_root
            if b'"ie":' in line:
                include = keep[index]
                index += 1
            elif b'"in":' in line or b'"il":' in line:
                include = True
            else:
                include = declaration(json.loads(line))[0][0] in used
            if include:
                out.write(line)
        if index != len(keep):
            raise ValueError("expression count changed between passes")


if __name__ == "__main__":
    src, out, names_file, *roots = sys.argv[1:]
    if not roots:
        raise SystemExit("specify at least one target theorem")
    used, keep, private = select(Path(src), set(Path(names_file).read_text().splitlines()), roots)
    write_slice(Path(src), Path(out), used, keep, private)
    print(f"{len(used)} declarations, {sum(keep)} expressions for {', '.join(roots)}")
