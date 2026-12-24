import Lean
import Arena.Answers

/-!
AUDIT FILE 4.  What exactly do the statement and the theorem depend on?
* axioms, by `#print axioms` and by a separate walk over the environment;
* the elaborated statement with all instance arguments;
* origin of every constant that the STATEMENT depends on.
-/
open Lean Arena.Questions

#check (Arena.Questions.pc90336 : Arena.Questions.PC90336)
#check @Arena.Questions.pc_correct
#check @Arena.Questions.decidePC_comp
#check @Arena.Questions.machines
#print axioms Arena.Questions.PC90336
#print axioms Arena.Questions.pc90336
#print axioms Arena.Questions.pc_correct
#print axioms Arena.Questions.decidePC_comp
#print axioms Arena.Questions.decidePC
#print axioms Arena.Questions.machines

set_option pp.explicit true in
#print Arena.Questions.PC90336

/-- The instances found by unification in the statement are Mathlib's structural ones. -/
example : (inferInstance : Primcodable Request) =
    @Primcodable.prod Rectangle (List (Point × Nat))
      (@Primcodable.prod Nat (Nat × List (List Nat)) (Primcodable.ofDenumerable Nat)
        (@Primcodable.prod Nat (List (List Nat)) (Primcodable.ofDenumerable Nat)
          (@Primcodable.list (List Nat) (@Primcodable.list Nat (Primcodable.ofDenumerable Nat)))))
      (@Primcodable.list (Point × Nat)
        (@Primcodable.prod Point Nat
          (@Primcodable.prod Int Int (Primcodable.ofDenumerable Int) (Primcodable.ofDenumerable Int))
          (Primcodable.ofDenumerable Nat))) := rfl
example : (inferInstance : Primcodable Bool) = Primcodable.bool := rfl
example : (inferInstance : Denumerable Int) = Denumerable.int := rfl

def usedBy (ci : ConstantInfo) : Array Name :=
  let v := match ci with
    | .defnInfo i => i.value.getUsedConstants
    | .thmInfo i => i.value.getUsedConstants
    | .opaqueInfo i => i.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray ++ i.all.toArray
    | .ctorInfo i => #[i.induct]
    | .recInfo i => i.all.toArray ++ (i.rules.toArray.map (·.ctor)) ++
        (i.rules.toArray.flatMap (·.rhs.getUsedConstants))
    | _ => #[]
  ci.type.getUsedConstants ++ v

def closureOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci => for m in usedBy ci do
        unless seen.contains m do todo := todo.push m
  return seen

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "<this file>"
  | some i => toString env.header.moduleNames[i.toNat]!

def report (root : Name) (listArena : Bool) : CoreM Unit := do
  let env ← getEnv
  let all := (closureOf env root).toArray
  let mut ax := #[]
  let mut opq := #[]
  let mut uns := #[]
  let mut missing := #[]
  let mut impl := #[]
  let mut arena := #[]
  let mut tops : Std.HashMap String Nat := {}
  for n in all do
    let md := moduleOf env n
    let top := (md.splitOn ".").head!
    tops := tops.insert top (tops.getD top 0 + 1)
    if md.startsWith "Arena" then
      arena := arena.push (n,md)
      if (Lean.Compiler.getImplementedBy? env n).isSome || isExtern env n then impl := impl.push n
    match env.find? n with
    | none => missing := missing.push n
    | some (.axiomInfo _) => ax := ax.push n
    | some (.opaqueInfo i) => opq := opq.push n; if i.isUnsafe then uns := uns.push n
    | some (.defnInfo i) => if i.safety != .safe then uns := uns.push n
    | some ci => if ci.isUnsafe then uns := uns.push n
  IO.println s!"== {root}: {all.size} constants in the transitive closure"
  IO.println s!"   by package: {tops.toList}"
  IO.println s!"   axioms: {ax}"
  IO.println s!"   opaque constants: {opq}"
  IO.println s!"   unsafe/partial constants: {uns}"
  IO.println s!"   names not found: {missing}"
  IO.println s!"   Arena constants with implemented_by/extern: {impl}"
  IO.println s!"   Arena constants: {arena.size}"
  if listArena then for (n,m) in arena do IO.println s!"     {n}  [{m}]"

run_meta report ``Arena.Questions.PC90336 true
run_meta report ``Arena.Questions.pc90336 false
run_meta report ``Arena.Questions.decidePC false
