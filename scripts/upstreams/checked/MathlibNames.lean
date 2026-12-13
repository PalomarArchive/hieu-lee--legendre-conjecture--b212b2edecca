module

import Mathlib
meta import Lean.Elab.Command

/-! Names available to the proof importer before replay, on the upstream toolchain. -/

open Lean in
set_option maxHeartbeats 0 in
-- Enumerating Mathlib's public declarations visits several hundred thousand names.
run_cmd do
  let env ← getEnv
  let out ← IO.FS.Handle.mk "mathlib.names" .write
  for data in env.header.moduleData do
    for n in data.constNames do
      out.putStrLn (n.toString (escape := false))
