module

public meta import Lean.Elab.Command
public meta import Parse

/-! Import a dependency slice of a Lean export through the checking kernel.
The exporter orders dependencies before uses and groups mutual inductives.
Only declarations already provided by the imports can be reused. -/

open Lean

namespace CheckedInputs

private meta def inductiveDecl (ex : LeanExport.ExportedEnv) (ind : InductiveVal) :
    Declaration :=
  let types := ind.all.map fun n ↦
    let t := ex.constMap[n]!.inductiveVal!
    let ctors := t.ctors.map fun k ↦ { name := k, type := ex.constMap[k]!.type : Constructor }
    { name := n, type := t.type, ctors : InductiveType }
  .inductDecl ind.levelParams ind.numParams types false

public meta def replay (file : System.FilePath) (target : Name) : Elab.Command.CommandElabM Unit := do
  let ex ← IO.FS.withFile file .read fun h ↦ LeanExport.parseStream (.ofHandle h)
  let mut env ← getEnv
  if env.contains target then throwError "target already imported: {target}"
  for n in ex.constOrder do
    if env.contains n then continue
    let ci := ex.constMap[n]!
    if ci.isUnsafe || ci.isPartial then throwError "unsupported declaration: {n}"
    let decl ← match ci with
      | .defnInfo v => pure (Declaration.defnDecl v)
      | .thmInfo v => pure (.thmDecl v)
      | .opaqueInfo v => pure (.opaqueDecl v)
      | .inductInfo v => pure (inductiveDecl ex v)
      | _ => throwError "unexpected declaration kind for {n}"
    match env.addDeclCore 0 0 decl none (doCheck := true) with
    | .ok next => env := next
    | .error e => throwError "kernel rejected {n}: {e.toMessageData {}}"
  unless env.contains target do throwError "export missing {target}"
  setEnv env

end CheckedInputs
