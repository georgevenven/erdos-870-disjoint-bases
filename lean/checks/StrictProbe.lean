import StrictMain
import Lean

/-!
Additional checks adapted from the effective-construction referee. Read-only with respect to the
artifact: it only imports `StrictMain.olean` and elaborates examples.

1. Kernel evaluation (`decide +kernel`) of the definitions in degenerate cases,
   including the fallback branch of `select`.
2. A proof-erasing scan of the definitional closure of `member`: every subterm
   that is a proof, a type or a type former is skipped, all other constants are
   followed. Any axiom or opaque constant met in this computational fragment is
   reported. Two controls calibrate the scan.
-/

open Lean Meta Elab Command
open DisjointBasis DisjointBasis.Strict
open DisjointBasis.Effective (choices Many Safe Shield words)

/-! ## 1. Kernel evaluation -/

example : member 3 0 = false := by decide +kernel
example : member 4 1 = false := by decide +kernel
example : select 3 1 ∅ = (∅, ∅) := by decide +kernel
-- `(∅, ∅)` is both the first candidate and the fallback; separate the two cases.
example : ((choices 1).find? fun q => decide (Test 3 1 ∅ q)).isSome = true := by decide +kernel
example : ((choices 0).find? fun q => decide (Test 3 0 {{0}} q)).isSome = false := by decide +kernel
example : select 3 0 {{0}} = (∅, ∅) := by decide +kernel
example : (choices 1).length = 8 := by decide +kernel
example : Many {1} 1 1 1 := by decide +kernel
example : ¬ Many {1} 1 1 2 := by decide +kernel
example : ¬ Safe {1} 2 1 1 2 := by decide +kernel
example : Force {{1},{2}} 3 2 3 1 := by decide +kernel
example : ¬ Force {{1,2}} 3 2 3 1 := by decide +kernel
example : Shield {1} {1} 1 1 := by decide +kernel
example : ¬ Shield {1} {2} 1 1 := by decide +kernel
example : words 2 2 = {[], [0], [1], [2], [0,0], [0,1], [0,2], [1,0], [1,1], [1,2], [2,0], [2,1], [2,2]} := by
  decide +kernel

-- The original force test permits the unique tuple [1,1]. The new
-- test rejects it. It still accepts [0,1,2] from three singleton hits.
example : DisjointBasis.Effective.Force {{1}} 2 2 2 1 := by decide +kernel
example : ¬ Force {{1}} 2 2 2 1 := by decide +kernel
example : Force {{0},{1},{2}} 3 3 3 0 := by decide +kernel
example : ¬ Force {{0},{1}} 2 3 2 0 := by decide +kernel

-- Bit length of the prefilter bound (no element of the set lies below it), h = 3, 4, 5.
#eval [3, 4, 5].map fun h => Nat.log2 (floorAt h (jump (IntegerChoice.start h))) + 1

/-! ## 2. Proof-erasing scan -/

structure ScanState where
  seen : NameSet := {}
  todo : Array Name := #[]
  defs : Nat := 0
  axioms : Array Name := #[]
  opaques : Array Name := #[]
  theorems : Array Name := #[]
  noncomp : Array Name := #[]
  implBy : Array (Name × Name) := #[]
  externs : Array Name := #[]
  wf : Array Name := #[]

abbrev ScanM := StateRefT ScanState MetaM

def note (n : Name) : ScanM Unit := do
  let s ← get
  unless s.seen.contains n do
    set { s with seen := s.seen.insert n, todo := s.todo.push n }

partial def scanExpr (e : Expr) : ScanM Unit := do
  match e with
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. | .forallE .. => return
  | _ => pure ()
  let ty ← inferType e
  if (← isProp ty) then return            -- a proof: erased
  if (← isTypeFormerType ty) then return  -- a type or type former: erased
  match e with
  | .const n _ => note n
  | .app .. => e.withApp fun f args => do
      scanExpr f
      for a in args do scanExpr a
  | .lam .. => lambdaTelescope e fun _ b => scanExpr b
  | .letE n t v b _ => do
      scanExpr v
      withLetDecl n t v fun x => scanExpr (b.instantiate1 x)
  | .mdata _ b => scanExpr b
  | .proj _ _ b => scanExpr b
  | _ => return

partial def drain : ScanM Unit := do
  let s ← get
  if s.todo.isEmpty then return
  let n := s.todo.back!
  set { s with todo := s.todo.pop }
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown constant {n}"
  if isNoncomputable env n then modify fun s => { s with noncomp := s.noncomp.push n }
  if let some impl := Compiler.getImplementedBy? env n then
    modify fun s => { s with implBy := s.implBy.push (n, impl) }
  if isExtern env n then modify fun s => { s with externs := s.externs.push n }
  match ci with
  | .defnInfo v =>
      modify fun s => { s with defs := s.defs + 1 }
      if (v.value.find? (·.isConstOf ``WellFounded.fix)).isSome then
        modify fun s => { s with wf := s.wf.push n }
      scanExpr v.value
  | .axiomInfo _ => modify fun s => { s with axioms := s.axioms.push n }
  | .opaqueInfo _ => modify fun s => { s with opaques := s.opaques.push n }
  | .thmInfo _ => modify fun s => { s with theorems := s.theorems.push n }
  | _ => pure ()
  drain

def scan (root : Name) (control : Bool := false) : MetaM Unit := do
  let ((), s) ← (do note root; drain).run {}
  if control then
    unless s.axioms == #[`Classical.choice] do throwError "failed to detect computational choice"
  else
    unless s.axioms.isEmpty && s.opaques.isEmpty && s.theorems.isEmpty &&
      s.noncomp.isEmpty && s.wf.isEmpty do
      throwError "unexpected computational dependency for {root}"
    for (n,impl) in s.implBy do
      unless n == `List.sublists && impl == `List.sublistsFast do
        throwError "unexpected implementation substitution for {n}"
    for n in s.externs do
      unless #[`Nat.div, `Nat.add, `Nat.sub, `Nat.pred, `Nat.pow, `Nat.mul, `Nat.decLt,
        `Nat.decEq, `Nat.beq, `Nat.decLe, `Nat.ble].contains n do
        throwError "unexpected external implementation for {n}"
  logInfo m!"{root}: {s.seen.size} constants in the computational fragment, {s.defs} definitions unfolded\n\
    axioms: {s.axioms}\nopaque: {s.opaques}\ntheorems in relevant position: {s.theorems}\n\
    marked noncomputable: {s.noncomp}\nwell-founded recursion: {s.wf}\n\
    implemented_by: {s.implBy}\nextern: {s.externs}"

/-- Control: a decision through classical choice must be flagged. -/
noncomputable def classicalControl (p : Prop) : Bool := @decide p (Classical.propDecidable p)

/-- Control: choice only inside a proof must not be flagged. -/
def proofOnlyControl (n : ℕ) : {m : ℕ // m = n} :=
  ⟨n, Classical.byContradiction fun h => h rfl⟩

#print axioms proofOnlyControl
#print axioms DisjointBasis.Strict.member
run_meta scan ``classicalControl true
run_meta scan ``proofOnlyControl
run_meta scan ``DisjointBasis.Strict.member

run_meta logInfo "Member diagnostics passed"
