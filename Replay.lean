import Lean

/-! Re-import the dependencies alone and replay project declarations with
the Lean kernel. Collect dependencies across all declarations, including
automatically generated lemmas, using the same traversal as #print axioms. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `UnitDistance}] {}
  let mut modules := 0
  let mut generated := 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut deps : Array Import := #[]
  for mod in full.header.modules, data in full.header.moduleData do
    if (`UnitDistance).isPrefixOf mod.module then
      modules := modules + 1
      for imp in data.imports do
        unless (`UnitDistance).isPrefixOf imp.module || deps.contains imp do
          deps := deps.push imp
      for c in data.constants do
        if c.isUnsafe || c.isPartial then
          if !c.name.toString.endsWith "._unsafe_rec" then
            throw <| IO.userError s!"Unexpected executable helper {c.name}"
          generated := generated + 1
          continue
        if let .axiomInfo _ := c then
          throw <| IO.userError s!"Project axiom {c.name}"
        decls := decls.insert c.name c
  unless decls.contains `UnitDistance.unitDistanceLowerBound do
    throw <| IO.userError "Main theorem missing"
  IO.println s!"Project modules {modules}, declarations {decls.size}"
  IO.println s!"Excluded compiler-generated ._unsafe_rec helpers {generated}"
  let base ← importModules deps {}
  for (n,_) in decls do
    if (base.find? n).isSome then throw <| IO.userError s!"Already present in dependencies {n}"
  let checked ← Environment.replay decls base
  let mut state : CollectAxioms.State := {}
  let mut thms := 0
  for (n,c) in decls do
    if let .thmInfo _ := c then thms := thms + 1
    if (checked.find? n).isNone then throw <| IO.userError s!"Declaration was skipped {n}"
    state := (((CollectAxioms.collect n).run checked).run state).2
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected dependency {n}"
  IO.println s!"Kernel replay passed, including {thms} theorem declarations"
  IO.println s!"Axioms across the entire project {state.axioms}"
  let publicName := `UnitDistance.unitDistanceLowerBound_unfolded
  let some statement := checked.find? publicName
    | throw <| IO.userError "Unfolded main theorem is missing"
  for name in statement.type.getUsedConstants do
    if decls.contains name || (`UnitDistance).isPrefixOf name then
      throw <| IO.userError s!"Unfolded statement uses project constant {name}"
  IO.println "Unfolded statement has no project constants"
  let verifyRoute := fun (root : Name) (required forbidden : Array Name) => do
    unless decls.contains root do throw <| IO.userError s!"Missing route {root}"
    let seen := (((CollectAxioms.collect root).run checked).run {}).2.visited
    for n in required do
      unless decls.contains n && seen.contains n do
        throw <| IO.userError s!"{root} has no dependency on {n}"
    for n in forbidden do
      unless decls.contains n do throw <| IO.userError s!"Unknown forbidden name {n}"
      if seen.contains n then throw <| IO.userError s!"{root} unexpectedly uses {n}"
    IO.println s!"{root} verified dependencies {required}, excluded {forbidden}"
  verifyRoute `UnitDistance.unitDistanceLowerBound
    #[`UnitDistance.finite_lower_bound, `UnitDistance.Model.exclude]
    #[`UnitDistance.Cases.paper_exclusion]
  verifyRoute publicName
    #[`UnitDistance.finite_lower_bound, `UnitDistance.Plane.edges_eq_once] #[]
  verifyRoute `UnitDistance.Cases.paper_exclusion
    #[`UnitDistance.Cases.Hyp.case_one, `UnitDistance.Cases.Hyp.case_two,
      `UnitDistance.Cases.Hyp.case_three, `UnitDistance.Cases.one_site_impossible,
      `UnitDistance.Cases.aligned_counts, `UnitDistance.Cleared.diagonal_counts,
      `UnitDistance.SpanModel.no_common_direction, `UnitDistance.SpanModel.letter_sums]
    #[`UnitDistance.Model.exclude, `UnitDistance.Model.Balanced.spread,
      `UnitDistance.Model.mask_class_exclusion, `UnitDistance.SpanModel.coset_exclusion]
  verifyRoute `UnitDistance.Full.exact_unit_graph
    #[`UnitDistance.Model.Spec.UnitIdentity.adj, `UnitDistance.Model.Spec.clear_cross,
      `UnitDistance.Enumeration.exact_realization, `UnitDistance.Full.line_count] #[]
  verifyRoute `UnitDistance.Full.full_sizes
    #[`UnitDistance.Full.exact_unit_graph, `UnitDistance.Full.ratio_error,
      `UnitDistance.Full.dimension_log] #[]
  verifyRoute `UnitDistance.SpanModel.rep_injective
    #[`UnitDistance.SpanModel.moment_injective, `UnitDistance.Cleared.detect] #[]

  let altName := `UnitDistance.Paper.unfolded
  let some alternate := checked.find? altName
    | throw <| IO.userError "Alternative route is missing"
  unless alternate.type == statement.type do
    throw <| IO.userError "The two public statements are not syntactically equal"
  IO.println "Paper.unfolded and unitDistanceLowerBound_unfolded have identical types"
  let oldRoute := #[`UnitDistance.Model.exclude, `UnitDistance.Model.no_heavy,
      `UnitDistance.Model.Scheme.absent_bound, `UnitDistance.Model.Scheme.missing_pair,
      `UnitDistance.Model.Balanced.spread, `UnitDistance.Model.mask_class_exclusion,
      `UnitDistance.SpanModel.coset_exclusion, `UnitDistance.Model.Spec.Draw.avoids,
      `UnitDistance.finite_lower_bound, `UnitDistance.unitDistanceLowerBound,
      publicName, `UnitDistance.Full.exact_unit_graph]
  let viaCases := #[`UnitDistance.Paper.realize, `UnitDistance.Paper.avoids_coset,
      `UnitDistance.Cases.paper_exclusion, `UnitDistance.SpanModel.Adj_coset,
      `UnitDistance.Cases.Hyp.case_one, `UnitDistance.Cases.Hyp.case_two,
      `UnitDistance.Cases.Hyp.case_three, `UnitDistance.Model.Spec.translate]
  verifyRoute altName (viaCases ++ #[`UnitDistance.Paper.interpolate,
      `UnitDistance.Paper.finite, `UnitDistance.Plane.edges_eq_once]) oldRoute
  verifyRoute `UnitDistance.Paper.ratio_diverges (viaCases ++ #[`UnitDistance.Paper.finite]) oldRoute
  verifyRoute `UnitDistance.Paper.complete_blocks (viaCases ++ #[`UnitDistance.Paper.exact_graph,
      `UnitDistance.Model.Spec.UnitIdentity.adj, `UnitDistance.Model.Spec.clear_cross,
      `UnitDistance.Full.line_count]) oldRoute
