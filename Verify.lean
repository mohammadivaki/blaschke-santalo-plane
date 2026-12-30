import Plane

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `Plane`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "Plane.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `Plane
  for path in (← System.FilePath.walkDir "Plane") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`Plane).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m || (`LpStability).isPrefixOf m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def routes : List (Name × List Name) := [
  (`Plane.stability, [
    `Plane.symmetric_case, `Plane.boroczky_meyer_pajor, `Plane.steiner_comparison,
    `Plane.Steiner.perpendicular, `Plane.Steiner.double_symm, `Plane.meyer_pajor,
    `Plane.steiner_volumes, `Plane.difference_distance, `Plane.difference_inradius,
    `Plane.pass_to_limit, `Plane.smooth_approx, `Plane.smooth_symmetric]),
  (`Plane.smooth_symmetric, [
    `Plane.john_position, `Plane.in_john_position, `Plane.exists_image,
    `Plane.mixed_image, `Plane.eq_2_2, `Plane.eq_2_3, `Plane.remark_2,
    `Plane.groemer, `Plane.eq32, `Plane.eq33_34, `Plane.eq35,
    `Plane.eq36, `Plane.eq37, `Plane.bm_mul, `Plane.multiplicative, `Plane.factors_bound]),
  (`Plane.eq36, [`Plane.corollary_four, `Plane.theorem_three, `Plane.ellipse_chart]),
  (`Plane.remark_two, [`Plane.ImageRegularity.chart_global, `Plane.image_of_charts]),
  (`Plane.theorem_one, [`Plane.groemer, `Plane.bonnesen]),
  (`Plane.boroczky, [`Plane.boroczky_meyer_pajor, `Plane.Steiner.perpendicular]),
  (`Plane.Λ_smooth, [`Plane.Λ_spec, `Plane.remark_two]),
  (`Plane.AffineSurface.hausdorff_stability, [
    `Plane.AffineSurface.stability, `Plane.AffineSurface.reduction,
    `Plane.AffineSurface.one, `Plane.AffineSurface.comparison,
    `Plane.centroid_product, `Plane.stability, `Plane.hausdorff])]

run_cmd do
  let env ← getEnv
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
      if used.contains step then logInfo m!"{result} uses {step}"
    for other in [`LpStability.Planar.ivaki_2015, `LpStability.Planar.planar_linear,
        `LpStability.Planar.planar_stability, `LpStability.Planar.corollary_4,
        `LpStability.theorem_1_5] do
      if used.contains other then logError m!"{result} depends on {other}"

open CurvatureImageIterations LpStability Metric

/- The theorem on p. 452. Neither the constants nor the smallness threshold
depend on the body. The symmetry assumption occurs only in the second claim. -/
example : ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
    ∀ {K : ConvexBody (E 2)} {s : E 2} {ε : ℝ} (hs : IsSantaloPoint K s),
      0 < ε → ε < δ →
      Real.pi^2 / (1+ε) ≤ vol K * vol (polarBody (translate K (-s))
        (hasOriginInInterior_translate_neg ((santalo_iff le_rfl).mp hs).1)) →
      BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/4 : ℝ) ∧
      (IsOriginSymmetric K → BanachMazur K (unitBall 2) ≤ 1 + γ * ε ^ (1/2 : ℝ)) :=
  Plane.stability
