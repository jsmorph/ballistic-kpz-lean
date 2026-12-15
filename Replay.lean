import Lean.Replay
import Lean.Util.Path

open Lean

private def targets : Array Name :=
  #[`KPZ.theorem_1_1, `KPZ.flat_asymptotics, `KPZ.flat_cdf, `KPZ.deviation_limit,
    `KPZ.theorem_39_1, `KPZ.height_coefficient, `KPZ.fixed_units, `KPZ.ClockPath.flat_process,
    `KPZ.ClockPath.count_independent, `KPZ.ClockPath.increment_law, `KPZ.ClockPath.count_increments,
    `KPZ.ClockPath.unique_ae, `KPZ.ClockPath.poisson_count, `KPZ.ClockPath.PoissonFamily.solves,
    `KPZ.ClockPath.PoissonFamily.unique_solution_ae, `KPZ.ClockPath.PoissonFamily.path_law,
    `KPZ.ClockPath.PoissonFamily.adapted, `KPZ.ClockPath.PoissonFamily.adapted_solves,
    `KPZ.ClockPath.flat_poisson, `KPZ.Profiles.stationary_limit, `KPZ.point_source,
    `KPZ.PointSource.kernel_ae, `KPZ.PointSource.fixed, `KPZ.Corner.position_passage,
    `KPZ.Corner.profile_cdf, `KPZ.AiryTwo.isAdmissible, `KPZ.AiryTwo.law_cdf,
    `KPZ.PointSource.airy_two, `KPZ.PointSource.airy_two_fixed, `KPZ.AiryTwo.extended_eq,
    `KPZ.ReferenceCompact.directed_landscape, `KPZ.ReferenceCompact.exists_directed_landscape,
    `KPZ.Transition.directed_landscape, `KPZ.Transition.compactness,
    `KPZ.Transition.Agreement.flat,
    `KPZ.FlatProfile.intrinsic, `KPZ.FlatProfile.compactness, `KPZ.FlatProfile.fixed, `KPZ.Stationary.unique,
    `KPZ.Horizon.output_limit, `KPZ.JointLaw.Branch.survival,
    `KPZ.Bracket.sandwich, `KPZ.Bracket.coupled, `KPZ.Transition.Agreement.output,
    `KPZ.Horizon.stationary, `KPZ.Horizon.marginal,
    `KPZ.ExchangeLimit.agreement, `KPZ.Reconstruction.equal,
    `KPZ.JointLaw.Branch.conditions_bound, `KPZ.JointLaw.branch_bound,
    `KPZ.Exchange.interior, `KPZ.Landscape.equal, `KPZ.Landscape.unique,
    `KPZ.Landscape.convergence, `KPZ.AiryOne.isAdmissible, `KPZ.AiryOne.law_cdf,
    `KPZ.AiryOne.flat_law, `KPZ.FlatProfile.joint_real_intrinsic,
    `KPZ.FlatProfile.joint_real_fixed, `KPZ.theorem_40_1, `KPZ.joint_fixed_units,
    `KPZ.Landscape.reach_joint, `KPZ.StationaryLimit.theorem_32_1, `KPZ.theorem_33_1, `KPZ.remark_36_2,
    `KPZ.Barrier.RealTime.signed_exponential, `KPZ.Barrier.RealTime.minimum_maximal_cost, `KPZ.EndpointMoments.pressure,
    `KPZ.Avoidance.visits, `KPZ.Avoidance.lemma_17_2,
    `KPZ.StationaryTests.proposition_20_3, `KPZ.StationaryTests.proposition_31_1, `KPZ.StationaryTests.mean_iff_martingale, `KPZ.ThreeJump.lemma_35_1, `KPZ.ThreeJump.formal_35_1,
    `KPZ.Delay.theorem_25_1, `KPZ.Delay.increment_law, `KPZ.Unpinned.reference, `KPZ.Unpinned.formal_reverse,
    `KPZ.Baseline.linear, `KPZ.Baseline.lemma_17_3, `KPZ.BoxBounds.saving, `KPZ.BoxBounds.rapid, `KPZ.BoxBounds.exponential, `KPZ.BoxBounds.clear,
    `KPZ.BoxBounds.continuity,
    `KPZ.Response.lemma_19_7, `KPZ.Response.lemma_19_7_envelope,
    `KPZ.CurrentDerivatives.derivatives,
    `KPZ.Barrier.RealTime.strip_minimum, `KPZ.Barrier.RealTime.lemma_18_2, `KPZ.Centered.DrawBudget.separate, `KPZ.GapMove.proposition_35_2, `KPZ.GapMove.lemma_35_3, `KPZ.GapMove.reference,
    `KPZ.Unpinned.lemma_34_1, `KPZ.Unpinned.proposition_36_1, `KPZ.Unpinned.subsequential, `KPZ.Fields.Contact.proposition_18_5,
    `KPZ.SlabGraph.slab, `KPZ.SlabGraph.gain_limit,
    `KPZ.EnvelopeBoxes.lemma_18_3, `KPZ.TimeDelay.lemma_18_4, `KPZ.RealMotion.fixed, `KPZ.RealMotion.slabs, `KPZ.RealMotion.scaled_motion,
    `KPZ.EnvelopeMarks.strong_tail, `KPZ.SharpMean.sharp_mean,
    `KPZ.Sharp.clip_frequent, `KPZ.EnvelopeMotion.proposition_19_2, `KPZ.EnvelopeMotion.lemmas_19_3_19_5,
    `KPZ.EnvelopeMarks.lemma_18_9, `KPZ.SelectedPaths.Abrupt.estimates, `KPZ.SelectedPaths.Estimates.clip,
    `KPZ.ObservedPaths.Outside.observation, `KPZ.ObservedPaths.Outside.lemma_22_1,
    `KPZ.FreeWindow.lemma_5_2, `KPZ.FreeWindow.length_ratio, `KPZ.FreeWindow.exists_records,
    `KPZ.FreeWindow.lemma_5_3, `KPZ.FreeWindow.measurable_bad, `KPZ.SelectedPaths.Arms.indexed,
    `KPZ.SelectedPaths.Arms.independent_columns, `KPZ.Response.Experiment.merger_sum,
    `KPZ.Response.Truncation.integrated,
    `KPZ.Offers.one_cut, `KPZ.Offers.theorem_23_1,
    `KPZ.Response.Experiment.response_sum, `KPZ.Response.Truncation.integrated_supported]

private def dependencies (env : Kernel.Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := targets
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if selected.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Nonlogical dependency {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Allowed axiom {n}"
    selected := selected.insert n ci
    for d in ci.getUsedConstantsAsSet do
      unless selected.contains d do todo := todo.push d
    if let .inductInfo info := ci then todo := todo ++ info.all.toArray
  return selected

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `KPZ}] {}
  let selected ← dependencies env.toKernelEnv
  IO.println s!"Replaying {selected.size} declarations in an empty environment"
  (← IO.getStdout).flush
  let mut checked := (← mkEmptyEnvironment).toKernelEnv
  let mut total : Nat := 0
  let mut remain := selected
  for mod in env.allImportedModuleNames do
    let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"No index for {mod}"
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := remain[name]? | continue
      remain := remain.erase name
      decls := decls.insert name ci
    if decls.isEmpty then continue
    if args.contains "--verbose" then
      IO.println s!"{total}/{selected.size} {mod} {decls.size}"
      (← IO.getStdout).flush
    checked ← checked.replay decls
    if (total + decls.size) / 10000 > total / 10000 then
      IO.println s!"Checked {total + decls.size} declarations through {mod}"
      (← IO.getStdout).flush
    total := total + decls.size
  if !remain.isEmpty then throw <| IO.userError s!"{remain.size} declarations missing"
  for (name,_) in selected do
    unless (checked.find? name).isSome do throw <| IO.userError s!"Missing {name}"
  for n in targets do
    let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Replayed {n}"
