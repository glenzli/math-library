import MathLibrary.NetworkFlow.ResidualCutCondensation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The original finite networks in exercises 9.2–9.4 -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open MathLibrary.NetworkFlow
open Network

namespace MathLibrary.NetworkFlow.MinimumCutNetworkExercises

private theorem vec5_at2 {A : Type*} (a b c d e : A) : ![a, b, c, d, e] (2 : Fin 5) = c := rfl
private theorem vec5_at3 {A : Type*} (a b c d e : A) : ![a, b, c, d, e] (3 : Fin 5) = d := rfl
private theorem vec5_at4 {A : Type*} (a b c d e : A) : ![a, b, c, d, e] (4 : Fin 5) = e := rfl
private theorem vec6_at2 {A : Type*} (a b c d e f : A) : ![a, b, c, d, e, f] (2 : Fin 6) = c := rfl
private theorem vec6_at3 {A : Type*} (a b c d e f : A) : ![a, b, c, d, e, f] (3 : Fin 6) = d := rfl
private theorem vec6_at4 {A : Type*} (a b c d e f : A) : ![a, b, c, d, e, f] (4 : Fin 6) = e := rfl
private theorem vec6_at5 {A : Type*} (a b c d e f : A) : ![a, b, c, d, e, f] (5 : Fin 6) = f := rfl
attribute [local simp] vec5_at2 vec5_at3 vec5_at4 vec6_at2 vec6_at3 vec6_at4 vec6_at5

private theorem sum_fin5 {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3 + f 4)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three]
  rfl

private theorem attained_cut {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)
    {cap f : E → ℝ} {s t : V} {S : Finset V} (feasible : G.FeasibleFlow s t cap f)
    (hs : s ∈ S) (ht : t ∉ S) (equal : G.flow_value s f = G.cut_capacity cap S) :
    G.IsMaximumFlow s t cap f ∧ G.IsMinimumCut s t cap S := by
  refine ⟨⟨feasible, fun g hg => ?_⟩, ⟨hs, ht, fun A ha hb => ?_⟩⟩
  · rw [equal]
    exact G.flow_value_le_cut_capacity hg hs ht
  · rw [← equal]
    exact G.flow_value_le_cut_capacity feasible ha hb

private theorem source_of_paths {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) {cap f : E → ℝ} {s t : V} {S : Finset V}
    (distinct : s ≠ t) (maximum : G.IsMaximumFlow s t cap f) (cut : G.IsMinimumCut s t cap S)
    (paths : ∀ v ∈ S, G.ResidualReachable cap f s v) :
    G.residual_source_set cap f s = S :=
  Finset.Subset.antisymm (G.residual_source_set_subset_minimum distinct maximum cut)
    (fun v inside => G.mem_residual_source_set.mpr (paths v inside))

private theorem sink_of_paths {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) {cap f : E → ℝ} {s t : V} {T : Finset V}
    (distinct : s ≠ t) (maximum : G.IsMaximumFlow s t cap f)
    (cut : G.IsMinimumCut s t cap (Finset.univ \ T))
    (paths : ∀ v ∈ T, G.ResidualReachable cap f v t) :
    G.residual_sink_set cap f t = T := by
  apply Finset.Subset.antisymm _ (fun v hv => G.mem_residual_sink_set.mpr (paths v hv))
  intro v reaches
  by_contra outside
  have inside : v ∈ Finset.univ \ T := by simpa using outside
  exact Finset.disjoint_left.mp ((G.minimum_cut_source_side_iff distinct maximum _).mp cut).2.1 inside reaches

/-! Exercise 9.2, with vertex order s, a, b, t, p, q. -/

/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
def coupledGraph : Network (Fin 6) (Fin 5) :=
  ⟨![0, 1, 2, 0, 5], ![1, 2, 3, 4, 3]⟩
/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
def coupledCapacity : Fin 5 → ℝ := ![2, 3, 2, 1, 1]
/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
def coupledFlow : Fin 5 → ℝ := ![2, 2, 2, 0, 0]
/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
def coupledLow : Finset (Fin 6) := {0, 4}
/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
def coupledHigh : Finset (Fin 6) := {0, 4, 1, 2}

/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
theorem coupled_feasible : coupledGraph.FeasibleFlow 0 3 coupledCapacity coupledFlow := by
  refine ⟨fun e => ?_, fun v hs ht => ?_⟩
  · fin_cases e <;> norm_num [coupledFlow, coupledCapacity]
  · fin_cases v
    · exact (hs rfl).elim
    · norm_num [coupledGraph, divergence, outflow, inflow, sum_fin5, coupledFlow, Fin.ext_iff]
    · norm_num [coupledGraph, divergence, outflow, inflow, sum_fin5, coupledFlow, Fin.ext_iff]
    · exact (ht rfl).elim
    · norm_num [coupledGraph, divergence, outflow, inflow, sum_fin5, coupledFlow, Fin.ext_iff]
    · norm_num [coupledGraph, divergence, outflow, inflow, sum_fin5, coupledFlow, Fin.ext_iff]

/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
theorem coupled_value_and_cuts :
    coupledGraph.flow_value 0 coupledFlow = 2 ∧
      coupledGraph.cut_capacity coupledCapacity coupledLow = 2 ∧
      coupledGraph.cut_capacity coupledCapacity coupledHigh = 2 := by
  have leavingLow : coupledGraph.leaving coupledLow = {0} := by decide
  have enteringLow : coupledGraph.entering coupledLow = ∅ := by decide
  have leavingHigh : coupledGraph.leaving coupledHigh = {2} := by decide
  have value := coupledGraph.cut_value_eq coupled_feasible
    (S := coupledLow) (by norm_num [coupledLow, Fin.ext_iff]) (by decide)
  rw [leavingLow, enteringLow] at value
  refine ⟨?_, ?_, ?_⟩
  · simpa [coupledFlow] using value
  · simp [cut_capacity, leavingLow, coupledCapacity]
  · simp [cut_capacity, leavingHigh, coupledCapacity]

/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
theorem coupled_maximum_and_minimum :
    coupledGraph.IsMaximumFlow 0 3 coupledCapacity coupledFlow ∧
      coupledGraph.IsMinimumCut 0 3 coupledCapacity coupledLow ∧
      coupledGraph.IsMinimumCut 0 3 coupledCapacity coupledHigh := by
  obtain ⟨value, low, high⟩ := coupled_value_and_cuts
  have both := attained_cut coupledGraph coupled_feasible (S := coupledLow) (by decide) (by decide)
    (value.trans low.symm)
  exact ⟨both.1, both.2, (attained_cut coupledGraph coupled_feasible (S := coupledHigh)
    (by decide) (by decide) (value.trans high.symm)).2⟩

/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
theorem coupled_residual_sets :
    coupledGraph.residual_source_set coupledCapacity coupledFlow 0 = coupledLow ∧
      coupledGraph.residual_sink_set coupledCapacity coupledFlow 3 = {5, 3} := by
  have h := coupled_maximum_and_minimum
  refine ⟨source_of_paths coupledGraph (by decide) h.1 h.2.1 ?_,
    sink_of_paths coupledGraph (by decide) h.1 ?_ ?_⟩
  · intro v inside
    rcases Finset.mem_insert.mp inside with rfl | other
    · exact .refl
    · obtain rfl := Finset.mem_singleton.mp other
      exact .single (.forward (G := coupledGraph) 3 (by norm_num [coupledCapacity, coupledFlow]))
  · have complement : Finset.univ \ ({5, 3} : Finset (Fin 6)) = coupledHigh := by decide
    rw [complement]
    exact h.2.2
  · intro v inside
    rcases Finset.mem_insert.mp inside with rfl | other
    · exact .single (.forward (G := coupledGraph) 4 (by norm_num [coupledCapacity, coupledFlow]))
    · obtain rfl := Finset.mem_singleton.mp other
      exact .refl

/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
theorem coupled_two_residual_arcs :
    coupledGraph.ResidualStep coupledCapacity coupledFlow 1 2 ∧
      coupledGraph.ResidualStep coupledCapacity coupledFlow 2 1 :=
  ⟨.forward (G := coupledGraph) 1 (by norm_num [coupledCapacity, coupledFlow]),
    .backward (G := coupledGraph) 1 (by norm_num [coupledFlow])⟩

/-- Math Workspace anchor: h-4852dbb178ef7f4f -/
theorem coupled_optional_component :
    let C := coupledGraph.residualComponentOf coupledCapacity coupledFlow 1
    coupledGraph.IsOptionalResidualComponent coupledCapacity coupledFlow 0 3 C ∧
      coupledGraph.residualComponentOf coupledCapacity coupledFlow 2 = C ∧
      ∀ D : coupledGraph.OptionalResidualComponent coupledCapacity coupledFlow 0 3, D.1 = C := by
  intro C
  have linked : coupledGraph.residualComponentOf coupledCapacity coupledFlow 2 = C :=
    (coupledGraph.residual_component_eq_iff _ _ _ _).mpr
      ⟨.single coupled_two_residual_arcs.2, .single coupled_two_residual_arcs.1⟩
  refine ⟨?_, linked, fun D => ?_⟩
  · apply (coupledGraph.residual_component_of_optional_iff _ _ _ _ _).mpr
    rw [coupled_residual_sets.1, coupled_residual_sets.2]
    decide
  · obtain ⟨v, representative⟩ := coupledGraph.residual_component_has_vertex D.1
    have optional : coupledGraph.IsOptionalResidualComponent coupledCapacity coupledFlow 0 3
        (coupledGraph.residualComponentOf coupledCapacity coupledFlow v) := representative.symm ▸ D.2
    have places := (coupledGraph.residual_component_of_optional_iff _ _ _ _ _).mp optional
    rw [coupled_residual_sets.1, coupled_residual_sets.2] at places
    have only (v : Fin 6) : v ∉ coupledLow ∧ v ∉ ({5, 3} : Finset (Fin 6)) → v = 1 ∨ v = 2 := by
      fin_cases v <;> norm_num [coupledLow, Fin.ext_iff]
    rcases only v places with rfl | rfl
    · exact representative.symm
    · exact representative.symm.trans linked

/-- Both original optional vertices move as one component.

Math Workspace anchor: h-4852dbb178ef7f4f -/
theorem exercise_92 (S : Finset (Fin 6)) :
    coupledGraph.IsMinimumCut 0 3 coupledCapacity S ↔ S = coupledLow ∨ S = coupledHigh := by
  have data := coupled_maximum_and_minimum
  constructor
  · intro h
    obtain ⟨contains, avoids, closed⟩ :=
      (coupledGraph.minimum_cut_source_side_iff (by decide) data.1 S).mp h
    rw [coupled_residual_sets.1] at contains
    rw [coupled_residual_sets.2] at avoids
    have bounds : S ⊆ coupledHigh := by
      have eq : coupledHigh = Finset.univ \ ({5, 3} : Finset (Fin 6)) := by decide
      rw [eq]
      intro v inside
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hT => Finset.disjoint_left.mp avoids inside hT⟩
    have coupled : (1 : Fin 6) ∈ S ↔ (2 : Fin 6) ∈ S :=
      ⟨fun h => closed h coupled_two_residual_arcs.1, fun h => closed h coupled_two_residual_arcs.2⟩
    have cases : ∀ U : Finset (Fin 6), coupledLow ⊆ U → U ⊆ coupledHigh →
        ((1 : Fin 6) ∈ U ↔ (2 : Fin 6) ∈ U) → U = coupledLow ∨ U = coupledHigh := by decide +kernel
    exact cases S contains bounds coupled
  · rintro (rfl | rfl)
    · exact data.2.1
    · exact data.2.2

/-! Exercise 9.3, with vertex order s, a, b, t. -/

/-- Math Workspace anchor: h-316edaba26a3ae84 -/
def crossingGraph : Network (Fin 4) (Fin 6) :=
  ⟨![0, 0, 1, 2, 1, 2], ![1, 2, 3, 3, 2, 1]⟩
/-- Math Workspace anchor: h-316edaba26a3ae84 -/
def crossingCapacity : Fin 6 → ℝ := ![1, 1, 1, 1, 2, 3]
/-- Math Workspace anchor: h-316edaba26a3ae84 -/
def crossingS : Finset (Fin 4) := {0, 1}
/-- Math Workspace anchor: h-316edaba26a3ae84 -/
def crossingU : Finset (Fin 4) := {0, 2}

/-- Math Workspace anchor: h-316edaba26a3ae84 -/
theorem crossing_cut_values :
    crossingGraph.leaving crossingS = {1, 2, 4} ∧ crossingGraph.leaving crossingU = {0, 3, 5} ∧
      crossingGraph.cut_capacity crossingCapacity crossingS = 4 ∧
      crossingGraph.cut_capacity crossingCapacity crossingU = 5 ∧
      crossingGraph.cut_capacity crossingCapacity (crossingS ∩ crossingU) = 2 ∧
      crossingGraph.cut_capacity crossingCapacity (crossingS ∪ crossingU) = 2 := by
  have left : crossingGraph.leaving crossingS = {1, 2, 4} := by decide
  have right : crossingGraph.leaving crossingU = {0, 3, 5} := by decide
  have intersect : crossingGraph.leaving (crossingS ∩ crossingU) = {0, 1} := by decide
  have combine : crossingGraph.leaving (crossingS ∪ crossingU) = {2, 3} := by decide
  refine ⟨left, right, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [cut_capacity, left, right, intersect, combine, Finset.sum_insert, crossingCapacity, Fin.ext_iff]

/-- Math Workspace anchor: h-316edaba26a3ae84 -/
theorem crossing_capacity_correction :
    crossingGraph.capacity_between crossingCapacity (crossingS \ crossingU) (crossingU \ crossingS) = 2 ∧
      crossingGraph.capacity_between crossingCapacity (crossingU \ crossingS) (crossingS \ crossingU) = 3 ∧
      crossingGraph.cut_capacity crossingCapacity crossingS + crossingGraph.cut_capacity crossingCapacity crossingU -
        crossingGraph.cut_capacity crossingCapacity (crossingS ∩ crossingU) -
          crossingGraph.cut_capacity crossingCapacity (crossingS ∪ crossingU) = 5 := by
  have forward :
      Finset.univ.filter (fun a => crossingGraph.tail a ∈ crossingS \ crossingU ∧
        crossingGraph.head a ∈ crossingU \ crossingS) = {4} := by decide
  have backward :
      Finset.univ.filter (fun a => crossingGraph.tail a ∈ crossingU \ crossingS ∧
        crossingGraph.head a ∈ crossingS \ crossingU) = {5} := by decide
  have first : crossingGraph.capacity_between crossingCapacity (crossingS \ crossingU) (crossingU \ crossingS) =
      2 := by
    rw [capacity_between, forward]
    simp [crossingCapacity]
  have second : crossingGraph.capacity_between crossingCapacity (crossingU \ crossingS) (crossingS \ crossingU) =
      3 := by
    rw [capacity_between, backward]
    simp [crossingCapacity]
  refine ⟨first, second, ?_⟩
  rw [crossingGraph.cut_capacity_uncrossing_identity crossingCapacity crossingS crossingU, first, second]
  norm_num

/-- The two crossed source sides cost strictly more than the intersection and
the union, which exhaust the optimal legal cuts.

Math Workspace anchor: h-316edaba26a3ae84 -/
theorem exercise_93 (A : Finset (Fin 4)) :
    crossingGraph.IsMinimumCut 0 3 crossingCapacity A ↔ A = {0} ∨ A = {0, 1, 2} := by
  obtain ⟨_, _, highS, highU, low, high⟩ := crossing_cut_values
  have inter : crossingS ∩ crossingU = {0} := by decide
  have union : crossingS ∪ crossingU = {0, 1, 2} := by decide
  rw [inter] at low
  rw [union] at high
  have legal (C : Finset (Fin 4)) :
      0 ∈ C → 3 ∉ C → C = {0} ∨ C = crossingS ∨ C = crossingU ∨ C = {0, 1, 2} := by
    revert C
    decide +kernel
  have lower {C : Finset (Fin 4)} (hs : 0 ∈ C) (ht : 3 ∉ C) :
      2 ≤ crossingGraph.cut_capacity crossingCapacity C := by
    rcases legal C hs ht with rfl | rfl | rfl | rfl
    · rw [low]
    · rw [highS]; norm_num
    · rw [highU]; norm_num
    · rw [high]
  constructor
  · intro minimal
    have upper := minimal.2.2 {0} (by decide) (by decide)
    rw [low] at upper
    rcases legal A minimal.1 minimal.2.1 with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · rw [highS] at upper
      norm_num at upper
    · rw [highU] at upper
      norm_num at upper
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide, fun C hs ht => low ▸ lower hs ht⟩
    · exact ⟨by decide, by decide, fun C hs ht => high ▸ lower hs ht⟩

/-! Exercise 9.4, with vertex order s, a, b, u, t. -/

/-- Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
def choiceGraph : Network (Fin 5) (Fin 5) :=
  ⟨![0, 0, 1, 2, 3], ![1, 2, 3, 3, 4]⟩
/-- Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
def choiceCapacity : Fin 5 → ℝ := fun _ => 1
/-- Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
def flowViaA : Fin 5 → ℝ := ![1, 0, 1, 0, 1]
/-- Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
def flowViaB : Fin 5 → ℝ := ![0, 1, 0, 1, 1]
/-- Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
def choiceSourceSide : Finset (Fin 5) := {0, 1, 2, 3}

private theorem viaA_feasible : choiceGraph.FeasibleFlow 0 4 choiceCapacity flowViaA := by
  refine ⟨fun a => ?_, fun v hs ht => ?_⟩
  · fin_cases a <;> norm_num [choiceCapacity, flowViaA]
  · fin_cases v
    · exact (hs rfl).elim
    · norm_num [choiceGraph, divergence, outflow, inflow, sum_fin5, flowViaA, Fin.ext_iff]
    · norm_num [choiceGraph, divergence, outflow, inflow, sum_fin5, flowViaA, Fin.ext_iff]
    · norm_num [choiceGraph, divergence, outflow, inflow, sum_fin5, flowViaA, Fin.ext_iff]
    · exact (ht rfl).elim

private theorem viaB_feasible : choiceGraph.FeasibleFlow 0 4 choiceCapacity flowViaB := by
  refine ⟨fun a => ?_, fun v hs ht => ?_⟩
  · fin_cases a <;> norm_num [choiceCapacity, flowViaB]
  · fin_cases v
    · exact (hs rfl).elim
    · norm_num [choiceGraph, divergence, outflow, inflow, sum_fin5, flowViaB, Fin.ext_iff]
    · norm_num [choiceGraph, divergence, outflow, inflow, sum_fin5, flowViaB, Fin.ext_iff]
    · norm_num [choiceGraph, divergence, outflow, inflow, sum_fin5, flowViaB, Fin.ext_iff]
    · exact (ht rfl).elim

/-- Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
theorem choice_value_and_maxima :
    choiceGraph.flow_value 0 flowViaA = 1 ∧ choiceGraph.flow_value 0 flowViaB = 1 ∧
      choiceGraph.cut_capacity choiceCapacity choiceSourceSide = 1 ∧
      choiceGraph.IsMaximumFlow 0 4 choiceCapacity flowViaA ∧
      choiceGraph.IsMaximumFlow 0 4 choiceCapacity flowViaB ∧
      choiceGraph.IsMinimumCut 0 4 choiceCapacity choiceSourceSide := by
  have leaves : choiceGraph.leaving choiceSourceSide = {4} := by decide
  have enters : choiceGraph.entering choiceSourceSide = ∅ := by decide
  have cut : choiceGraph.cut_capacity choiceCapacity choiceSourceSide = 1 := by
    simp [cut_capacity, leaves, choiceCapacity]
  have source : (0 : Fin 5) ∈ choiceSourceSide := by decide
  have sink : (4 : Fin 5) ∉ choiceSourceSide := by decide
  have aValue : choiceGraph.flow_value 0 flowViaA = 1 := by
    simpa [leaves, enters, flowViaA] using choiceGraph.cut_value_eq viaA_feasible source sink
  have bValue : choiceGraph.flow_value 0 flowViaB = 1 := by
    simpa [leaves, enters, flowViaB] using choiceGraph.cut_value_eq viaB_feasible source sink
  have a := attained_cut choiceGraph viaA_feasible source sink (aValue.trans cut.symm)
  have b := attained_cut choiceGraph viaB_feasible source sink (bValue.trans cut.symm)
  exact ⟨aValue, bValue, cut, a.1, b.1, a.2⟩

/-- Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
theorem choice_residual_paths :
    (choiceGraph.ResidualStep choiceCapacity flowViaA 0 2 ∧
      choiceGraph.ResidualStep choiceCapacity flowViaA 2 3 ∧
      choiceGraph.ResidualStep choiceCapacity flowViaA 3 1) ∧
    (choiceGraph.ResidualStep choiceCapacity flowViaB 0 1 ∧
      choiceGraph.ResidualStep choiceCapacity flowViaB 1 3 ∧
      choiceGraph.ResidualStep choiceCapacity flowViaB 3 2) :=
  ⟨⟨.forward (G := choiceGraph) 1 (by norm_num [choiceCapacity, flowViaA]),
    .forward (G := choiceGraph) 3 (by norm_num [choiceCapacity, flowViaA]),
    .backward (G := choiceGraph) 2 (by norm_num [flowViaA])⟩,
    ⟨.forward (G := choiceGraph) 0 (by norm_num [choiceCapacity, flowViaB]),
    .forward (G := choiceGraph) 2 (by norm_num [choiceCapacity, flowViaB]),
    .backward (G := choiceGraph) 3 (by norm_num [flowViaB])⟩⟩

/-- The original two maximum flows have identical extreme source sides, which
coincide with one another, so the original network has a unique minimum cut.

Math Workspace anchor: h-82d9ea9c3ac70bd8 -/
theorem exercise_94 :
    choiceGraph.residual_source_set choiceCapacity flowViaA 0 = choiceSourceSide ∧
      choiceGraph.residual_source_set choiceCapacity flowViaB 0 = choiceSourceSide ∧
      choiceGraph.residual_sink_set choiceCapacity flowViaA 4 = {4} ∧
      choiceGraph.residual_sink_set choiceCapacity flowViaB 4 = {4} ∧
      ∀ S, choiceGraph.IsMinimumCut 0 4 choiceCapacity S ↔ S = choiceSourceSide := by
  obtain ⟨_, _, _, aMax, bMax, cut⟩ := choice_value_and_maxima
  have paths := choice_residual_paths
  have aSource := source_of_paths choiceGraph (by decide) aMax cut (by
    intro v inside
    have sb : choiceGraph.ResidualReachable choiceCapacity flowViaA 0 2 := .single paths.1.1
    have su := sb.tail paths.1.2.1
    have sa := su.tail paths.1.2.2
    fin_cases v
    · exact .refl
    · exact sa
    · exact sb
    · exact su
    · norm_num [choiceSourceSide, Fin.ext_iff] at inside)
  have bSource := source_of_paths choiceGraph (by decide) bMax cut (by
    intro v inside
    have sa : choiceGraph.ResidualReachable choiceCapacity flowViaB 0 1 := .single paths.2.1
    have su := sa.tail paths.2.2.1
    have sb := su.tail paths.2.2.2
    fin_cases v
    · exact .refl
    · exact sa
    · exact sb
    · exact su
    · norm_num [choiceSourceSide, Fin.ext_iff] at inside)
  have complement : Finset.univ \ ({4} : Finset (Fin 5)) = choiceSourceSide := by decide
  have aSink : choiceGraph.residual_sink_set choiceCapacity flowViaA 4 = {4} := by
    apply sink_of_paths choiceGraph (by decide) aMax (complement.symm ▸ cut)
    rintro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact .refl
  have bSink : choiceGraph.residual_sink_set choiceCapacity flowViaB 4 = {4} := by
    apply sink_of_paths choiceGraph (by decide) bMax (complement.symm ▸ cut)
    rintro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact .refl
  refine ⟨aSource, bSource, aSink, bSink, fun S => ?_⟩
  constructor
  · intro minimal
    obtain ⟨first, last⟩ := (choiceGraph.minimum_cut_source_extremes (by decide) aMax).2.2 S minimal
    rw [aSource] at first
    rw [aSink, complement] at last
    exact Finset.Subset.antisymm last first
  · rintro rfl
    exact cut

end MathLibrary.NetworkFlow.MinimumCutNetworkExercises
