import Lean
import Arena

/- Independent inspection of elaborated Arena declarations, including local auxiliaries.
   This command is outside the library, and is never imported as a proof. -/
open Lean in
run_cmd do
  let env ← getEnv
  let own (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | none => false
    | some idx => (`Arena).isPrefixOf env.header.moduleNames[idx.toNat]!
  for (n, ci) in env.constants do
    if own n then
      let mut refs := #[]
      for m in ci.getUsedConstantsAsSet do
        if own m then refs := refs.push m.toString
      IO.println (String.intercalate "\t" (n.toString :: refs.toList))
