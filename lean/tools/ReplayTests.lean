import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
A second kernel pass. The initial environment imports only library modules.
The proof modules are read as declaration data. All new declarations are
submitted to Lean.Environment.replay. Check that each declaration is
present with its original type and value, and inspect the axiom closure
of the entire project. The two expanded statements use only library
names. The concrete statement may also use the specified function member.
Usage is shown in kernel-replay.
-/

open Lean

private def readConstants (path : System.FilePath) : IO (Array ConstantInfo) := do
  let (d, _) ← readModuleData path
  return d.constants

/- The closure check adapts the independent statement referee's replay.
   Start empty. Add Eq first, then the four quotient primitives in one
   kernel command. Lean normalizes private names, so consistently rename
   colliding private names throughout the closure. Compare the types and
   values after this renaming, then recompare the public types verbatim. -/
namespace FullCheck

def depClosure (env : Environment) (roots : Array Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    let some ci := env.find? c | throw <| IO.userError s!"unknown constant {c}"
    seen := seen.insert c
    for d in ci.getUsedConstantsAsSet do
      todo := todo.push d
    match ci with
    | .inductInfo iv => do
        for d in iv.all do todo := todo.push d
        for d in iv.ctors do todo := todo.push d
    | .ctorInfo cv => todo := todo.push cv.induct
    | .recInfo rv => for d in rv.all do todo := todo.push d
    | _ => pure ()
  return seen

def renameExpr (m : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (m.get? n).map fun n' => .const n' us
    | _ => none

def rn (m : Std.HashMap Name Name) (n : Name) : Name := m.getD n n

def renameCI (m : Std.HashMap Name Name) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with name := rn m v.name, type := renameExpr m v.type }
  | .defnInfo v => .defnInfo { v with name := rn m v.name, type := renameExpr m v.type, value := renameExpr m v.value, all := v.all.map (rn m) }
  | .thmInfo v => .thmInfo { v with name := rn m v.name, type := renameExpr m v.type, value := renameExpr m v.value, all := v.all.map (rn m) }
  | .opaqueInfo v => .opaqueInfo { v with name := rn m v.name, type := renameExpr m v.type, value := renameExpr m v.value, all := v.all.map (rn m) }
  | .quotInfo v => .quotInfo { v with name := rn m v.name, type := renameExpr m v.type }
  | .inductInfo v => .inductInfo { v with name := rn m v.name, type := renameExpr m v.type, all := v.all.map (rn m), ctors := v.ctors.map (rn m) }
  | .ctorInfo v => .ctorInfo { v with name := rn m v.name, type := renameExpr m v.type, induct := rn m v.induct }
  | .recInfo v => .recInfo { v with name := rn m v.name, type := renameExpr m v.type, all := v.all.map (rn m), rules := v.rules.map fun r => { r with ctor := rn m r.ctor, rhs := renameExpr m r.rhs } }

def run (env : Environment) (roots headlines : Array Name) : IO Unit := do
  let cl ← depClosure env roots
  -- 1. normalised-name collisions among the closure
  let mut groups : Std.HashMap Name (Array Name) := {}
  for n in cl do
    let key := (privateToUserName? n).getD n
    groups := groups.insert key ((groups.getD key #[]).push n)
  let mut ren : Std.HashMap Name Name := {}
  for (_, ns) in groups.toList do
    if ns.size > 1 then
      let ns := ns.qsort Name.lt
      for n in ns do
        if isPrivateName n then
          let fresh := Name.mkStr (Name.mkStr .anonymous "_auditRenamed") n.toString
          if (env.find? fresh).isSome || cl.contains fresh || ren.toList.any (fun p => p.2 == fresh) then
            throw <| IO.userError s!"fresh name clash {fresh}"
          ren := ren.insert n fresh
  for n in (ren.toList.map Prod.fst).toArray.qsort Name.lt do
    IO.println s!"renamed private constant {n} to {rn ren n}"
  -- 2. pending declarations, renamed; the quotient package is added once separately
  let mut pending : Std.HashMap Name ConstantInfo := {}
  let mut nAx := 0
  let mut nThm := 0
  let mut nDef := 0
  let mut nInd := 0
  let mut nQuot := 0
  let mut bad := 0
  for n in cl do
    let ci := (env.find? n).get!
    if ci.isUnsafe || ci.isPartial then bad := bad + 1
    match ci with
    | .axiomInfo _ => do
        unless #[`propext, `Classical.choice, `Quot.sound].contains n do
          throw <| IO.userError s!"Unexpected closure axiom {n}"
        nAx := nAx + 1
        IO.println s!"axiom in closure: {n}"
    | .thmInfo _ => nThm := nThm + 1
    | .defnInfo _ => nDef := nDef + 1
    | .inductInfo _ => nInd := nInd + 1
    | .quotInfo _ => nQuot := nQuot + 1
    | _ => pure ()
    unless ci matches .quotInfo _ do
      pending := pending.insert (rn ren n) (renameCI ren ci)
  IO.println s!"closure {cl.size} constants: {nThm} theorems, {nDef} definitions, {nInd} inductives, {nAx} axioms, {nQuot} quotient constants, {bad} unsafe/partial, {ren.size} renamed"
  if bad != 0 then throw <| IO.userError "unsafe or partial declaration in closure"
  unless nAx == 3 do throw <| IO.userError "Unexpected number of axioms"
  let fresh ← mkEmptyEnvironment 0
  unless fresh.constants.toList.isEmpty do throw <| IO.userError "Initial environment not empty"
  IO.println s!"empty environment: {fresh.constants.toList.length} constants"
  -- Phase 1: `Eq` (the kernel requires it before the quotient package), then `quotDecl` once.
  let eqNames ← depClosure env #[`Eq]
  let mut phase1 : Std.HashMap Name ConstantInfo := {}
  for n in eqNames do
    if let some ci := pending.get? n then phase1 := phase1.insert n ci
  let mut phase2 := pending
  for n in eqNames do phase2 := phase2.erase n
  IO.println s!"phase 1 (Eq block): {phase1.toList.map (·.1)}"
  let fresh ← fresh.replay phase1
  let fresh ← if nQuot > 0 then
      match fresh.addDeclCore 0 .quotDecl none with
      | .ok e => pure e
      | .error _ => throw <| IO.userError "quotDecl rejected"
    else pure fresh
  -- Phase 2: everything else in the closure.
  let checked ← fresh.replay phase2
  -- 3. everything present, with the same (renamed) type; definitions/theorems same value
  let mut missing := 0
  for n in cl do
    let ci := renameCI ren (env.find? n).get!
    match checked.find? (rn ren n) with
    | none => missing := missing + 1; IO.println s!"not replayed: {n}"
    | some ci' =>
      if ci'.type != ci.type then throw <| IO.userError s!"type changed for {n}"
      if ci'.value? != ci.value? then throw <| IO.userError s!"value changed for {n}"
  if missing != 0 then throw <| IO.userError s!"{missing} closure constants were not replayed"
  for r in headlines do
    let some (.thmInfo tv) := checked.find? r | throw <| IO.userError s!"root {r} is not a replayed theorem"
    let some (.thmInfo tv0) := env.find? r | throw <| IO.userError s!"root {r} missing"
    if tv.type != tv0.type then throw <| IO.userError s!"root {r} statement differs after replay"
    IO.println s!"replayed from empty environment: {r}"
  IO.println s!"Empty-environment replay passed. Matched {cl.size} constants"

end FullCheck

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (roots, files) := args.span (· != "--")
  if roots.isEmpty || files.length ≤ 1 then
    throw (IO.userError "Expected mathlib modules, --, then project olean paths")
  let imports : Array Import := roots.toArray.map fun m => {module := m.toName}
  if !(imports.all fun i => (`Mathlib).isPrefixOf i.module) then
    throw (IO.userError "Expected library roots only")
  let base ← importModules imports {} (trustLevel := 0)
  let headline := #[`DisjointBasis.counterexample, `DisjointBasis.many_disjoint_no_minimal,
                    `DisjointBasis.no_logarithmic_threshold, `DisjointBasis.Source.erdos_nathanson,
                    `DisjointBasis.Source.attained, `DisjointBasis.Source.maximal_quantitative,
                    `StatementAudit.disjoint_counterexample, `SourceCheck.no_threshold,
                    `SourceCheck.finite_fillers, `SourceCheck.finite_fillers_any_length,
                    `DisjointBasis.IntegerChoice.integer_counterexample,
                    `DisjointBasis.Effective.effective_counterexample,
                    `DisjointBasis.Effective.finite_changes,
                    `DisjointBasis.Effective.manuscript,
                    `DisjointBasis.Strict.controls,
                    `DisjointBasis.Strict.strong_step,
                    `DisjointBasis.Strict.test_iff,
                    `DisjointBasis.Strict.select_spec,
                    `DisjointBasis.Strict.membership,
                    `DisjointBasis.Strict.effective_counterexample,
                    `DisjointBasis.Strict.finite_changes,
                    `DisjointBasis.Strict.quantitative,
                    `DisjointBasis.Strict.every_rule,
                    `DisjointBasis.Strict.no_minimal_strict,
                    `StrictReview.strict_counts,
                    `StrictReview.ent95_strict,
                    `StrictReview.ent95_ordinary,
                    `StrictReview.one_set_all_rules,
                    `StrictReview.at_most_twice,
                    `StrictReview.growth_new,
                    `StrictReview.growth_frozen,
                    `StrictReview.old_force_accepts,
                    `StrictReview.new_force_rejects,
                    `StrictReview.new_force_accepts,
                    `StrictReview.member_small,
                    `StrictReview.stagger_example,
                    `StrictReview.positive_strict_rule,
                    `StrictReview.toy_test,
                    `StrictReview.toy_select,
                    `StrictReview.manuscript_frozen,
                    `StrictReview.manuscript_new,
                    `DeletionTest.retain,
                    `DeletionTest.hit_bound,
                    `DeletionTest.largest,
                    `DeletionTest.packing_after_deletions,
                    `DeletionTest.sparse_deletion,
                    `DeletionTest.marked_infinite,
                    `DeletionTest.dyadic_cost,
                    `DeletionTest.arbitrary_subsets,
                    `OrderCheck.odd_protection,
                    `OrderCheck.stage_gap,
                    `OrderCheck.big_gaps,
                    `OrderCheck.true_order]
  for n in headline do
    if (base.find? n).isSome then throw (IO.userError s!"pre-existing theorem {n}")
  let mut pending : Std.HashMap Name ConstantInfo := {}
  let mut theoremCount := 0
  let mut unsafeCount := 0
  for file in files.drop 1 do
    let constants ← readConstants file
    if constants.isEmpty then throw (IO.userError s!"Empty project olean {file}")
    for c in constants do
      if c.isUnsafe then unsafeCount := unsafeCount + 1
      if c.isPartial then throw (IO.userError s!"Partial declaration {c.name}")
      if (base.find? c.name).isSome then throw (IO.userError s!"Already in library {c.name}")
      if let .thmInfo _ := c then theoremCount := theoremCount + 1
      if let .axiomInfo _ := c then throw (IO.userError s!"Unexpected project axiom {c.name}")
      if let some old := pending[c.name]? then
        if old.type != c.type || old.value? != c.value? then
          throw (IO.userError s!"Conflicting declarations for {c.name}")
      pending := pending.insert c.name c
  IO.println s!"Read {pending.size} project declarations from {files.length-1} files"
  IO.println s!"Theorem entries {theoremCount}, unsafe entries {unsafeCount}"
  if unsafeCount != 0 then throw (IO.userError "Unsafe project declarations")
  let checked ← Environment.replay pending base
  let mut deps : CollectAxioms.State := {}
  for (n, original) in pending.toList do
    let some c := checked.checked.get.find? n | throw (IO.userError s!"Missing declaration {n}")
    if c.type != original.type || c.value? != original.value? then
      throw (IO.userError s!"Changed declaration {n}")
    deps := (((CollectAxioms.collect n).run checked).run deps).2
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in deps.axioms do
    unless allowed.contains n do throw (IO.userError s!"Unexpected dependency axiom {n}")
  IO.println s!"Matched {pending.size} declaration types and values against the kernel environment"
  IO.println s!"Axioms used across all project declarations {deps.axioms}"
  for goal in #[`StatementAudit.disjoint_counterexample, `SourceCheck.no_threshold] do
    let some statement := checked.checked.get.find? goal
      | throw (IO.userError s!"Missing expanded statement {goal}")
    let names := statement.type.getUsedConstants
    for n in names do
      unless (base.checked.get.find? n).isSome do
        throw (IO.userError s!"Non-library name in {goal} statement {n}")
    IO.println s!"{goal} uses only library constants in its type ({names.size} distinct names)"
  let witness := `DisjointBasis.Effective.member
  let some cert := checked.checked.get.find? `DisjointBasis.Effective.manuscript
    | throw (IO.userError "Missing concrete statement")
  let names := cert.type.getUsedConstants
  unless names.contains witness do throw (IO.userError "Missing membership function")
  for n in names do
    unless n == witness || (base.checked.get.find? n).isSome do
      throw (IO.userError s!"Unexpected name in the manuscript statement {n}")
  IO.println s!"The only project constant in the manuscript statement is {witness}"
  for goal in #[`DisjointBasis.Strict.quantitative, `DisjointBasis.Strict.every_rule,
                `DisjointBasis.Strict.no_minimal_strict] do
    let witness := `DisjointBasis.Strict.member
    let some cert := checked.checked.get.find? goal
      | throw (IO.userError "Missing concrete statement")
    let names := cert.type.getUsedConstants
    unless names.contains witness do throw (IO.userError "Missing membership function")
    for n in names do
      unless n == witness || (base.checked.get.find? n).isSome do
        throw (IO.userError s!"Unexpected name in {goal} {n}")
    IO.println s!"The only project constant in {goal} is {witness}"
  for (goal, allowedNames) in #[
      (`OrderCheck.true_order, #[`DisjointBasis.Effective.member, `DisjointBasis.Strict.member]),
      (`DeletionTest.sparse_deletion, #[`DisjointBasis.Strict.member]),
      (`DeletionTest.arbitrary_subsets, #[`DisjointBasis.Strict.member, `DeletionTest.marked])] do
    let some c := checked.checked.get.find? goal | throw (IO.userError "Missing test theorem")
    let names := c.type.getUsedConstants
    for n in names do
      unless allowedNames.contains n || (base.checked.get.find? n).isSome do
        throw (IO.userError s!"Unexpected project name {n} in {goal}")
    for n in allowedNames do
      unless names.contains n do throw (IO.userError s!"Absent project name {n} in {goal}")
    IO.println s!"Only project names in the type of {goal}: {allowedNames}"
  for n in headline do
    let some c := checked.find? n | throw (IO.userError s!"missing replayed theorem {n}")
    if !(c matches .thmInfo _) || c.isUnsafe then throw (IO.userError s!"unexpected declaration kind {n}")
    IO.println s!"Replayed {n}"
  IO.println "Independent Lean kernel replay passed"
  FullCheck.run checked (pending.toList.toArray.map Prod.fst) headline
