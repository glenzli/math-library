import MathLibrary.NetworkFlow.MinimumCutLattice

/-! # Parametric arcs at the terminals and nested minimum cuts -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Original arcs from the source to internal vertices.

Math Workspace anchor: h-0e72272a112e2a34 -/
def sourceParametricArc (s t : V) (e : E) : Prop :=
  G.tail e = s ∧ G.head e ≠ s ∧ G.head e ≠ t

/-- Original arcs from internal vertices to the sink.

Math Workspace anchor: h-0e72272a112e2a34 -/
def sinkParametricArc (s t : V) (e : E) : Prop :=
  G.head e = t ∧ G.tail e ≠ s ∧ G.tail e ≠ t

/-- The permitted slope of each actual arc, before parallel arc contributions
are summed at its internal endpoint.

Math Workspace anchor: h-0e72272a112e2a34 -/
structure TerminalSlopeProfile (s t : V) (slope : E → ℝ) : Prop where
  source_nonneg : ∀ e, G.sourceParametricArc s t e → 0 ≤ slope e
  sink_nonpos : ∀ e, G.sinkParametricArc s t e → slope e ≤ 0
  other_zero : ∀ e, ¬ G.sourceParametricArc s t e → ¬ G.sinkParametricArc s t e → slope e = 0

/-- Capacities at an arbitrary real parameter, with the supplied baseline at
the reference parameter.

Math Workspace anchor: h-0e72272a112e2a34 -/
def parametricCapacity (base slope : E → ℝ) (origin parameter : ℝ) : E → ℝ :=
  fun e => base e + (parameter - origin) * slope e

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
theorem parametricCapacity_at_origin (base slope : E → ℝ) (origin : ℝ) :
    parametricCapacity base slope origin origin = base := by
  funext e
  simp [parametricCapacity]

variable [Fintype E]

/-- The sum of all source slopes into the given internal vertex.

Math Workspace anchor: h-0e72272a112e2a34 -/
noncomputable def parametricP (s t : V) (slope : E → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ e, if G.sourceParametricArc s t e ∧ G.head e = v then slope e else 0

/-- The sum of the nonnegative decreases on arcs from the internal vertex to
the sink.

Math Workspace anchor: h-0e72272a112e2a34 -/
noncomputable def parametricQ (s t : V) (slope : E → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ e, if G.sinkParametricArc s t e ∧ G.tail e = v then -slope e else 0

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
noncomputable def parametricVertexWeight (s t : V) (slope : E → ℝ) (v : V) : ℝ :=
  G.parametricP s t slope v + G.parametricQ s t slope v

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
noncomputable def parametricCutWeight (s t : V) (slope : E → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, G.parametricVertexWeight s t slope v

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
noncomputable def totalParametricSourceWeight [Fintype V] (s t : V) (slope : E → ℝ) : ℝ :=
  ∑ v, G.parametricP s t slope v

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
theorem parametricVertexWeight_nonneg {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) (v : V) :
    0 ≤ G.parametricVertexWeight s t slope v := by
  classical
  unfold parametricVertexWeight parametricP parametricQ
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro e _
    split_ifs with h
    · exact profile.source_nonneg e h.1
    · exact le_rfl
  · apply Finset.sum_nonneg
    intro e _
    split_ifs with h
    · exact neg_nonneg.mpr (profile.sink_nonpos e h.1)
    · exact le_rfl

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
theorem parametricVertexWeight_terminals (s t : V) (slope : E → ℝ) :
    G.parametricVertexWeight s t slope s = 0 ∧ G.parametricVertexWeight s t slope t = 0 := by
  classical
  have headS (e : E) : ¬ (G.sourceParametricArc s t e ∧ G.head e = s) :=
    fun h => h.1.2.1 h.2
  have headT (e : E) : ¬ (G.sourceParametricArc s t e ∧ G.head e = t) :=
    fun h => h.1.2.2 h.2
  have tailS (e : E) : ¬ (G.sinkParametricArc s t e ∧ G.tail e = s) :=
    fun h => h.1.2.1 h.2
  have tailT (e : E) : ¬ (G.sinkParametricArc s t e ∧ G.tail e = t) :=
    fun h => h.1.2.2 h.2
  constructor
  · simp [parametricVertexWeight, parametricP, parametricQ, headS, tailS]
  · simp [parametricVertexWeight, parametricP, parametricQ, headT, tailT]

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
theorem parametricCutWeight_nonneg {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) (S : Finset V) :
    0 ≤ G.parametricCutWeight s t slope S :=
  Finset.sum_nonneg fun v _ => G.parametricVertexWeight_nonneg profile v

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
theorem parametricCutWeight_mono {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) :
    Monotone (G.parametricCutWeight s t slope) :=
  fun _ _ included =>
    Finset.sum_le_sum_of_subset_of_nonneg included
      (fun v _ _ => G.parametricVertexWeight_nonneg profile v)

open Classical in
private theorem sum_endpoint_weight (S : Finset V) (endPoint : E → V) (allowed : E → Prop)
    (weight : E → ℝ) :
    (∑ v ∈ S, ∑ e, if allowed e ∧ endPoint e = v then weight e else 0) =
      ∑ e, if allowed e ∧ endPoint e ∈ S then weight e else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases relevant : allowed e <;> simp [relevant, Finset.sum_ite_eq]

variable [DecidableEq V]

/-- Affinity holds for any fixed cut, directly on the actual original arcs.

Math Workspace anchor: h-0e72272a112e2a34 -/
theorem cut_capacity_parametric_affine (base slope : E → ℝ) (origin parameter : ℝ) (S : Finset V) :
    G.cut_capacity (parametricCapacity base slope origin parameter) S =
      G.cut_capacity base S + (parameter - origin) * G.cut_capacity slope S := by
  simp [cut_capacity, parametricCapacity, Finset.sum_add_distrib, Finset.mul_sum]

/-- Formula (10.1)'s slope identity for the original labelled cut.

Math Workspace anchor: h-0e72272a112e2a34 -/
theorem cut_capacity_slope_eq [Fintype V] {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.cut_capacity slope S = G.totalParametricSourceWeight s t slope - G.parametricCutWeight s t slope S := by
  classical
  simp only [totalParametricSourceWeight, parametricCutWeight, parametricVertexWeight,
    Finset.sum_add_distrib, parametricP, parametricQ]
  rw [sum_endpoint_weight Finset.univ G.head (G.sourceParametricArc s t) slope,
    sum_endpoint_weight S G.head (G.sourceParametricArc s t) slope,
    sum_endpoint_weight S G.tail (G.sinkParametricArc s t) (fun e => -slope e)]
  simp only [Finset.mem_univ, and_true, cut_capacity, leaving, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases starts : G.sourceParametricArc s t e
  · have notEnds : ¬ G.sinkParametricArc s t e := fun h => h.2.1 starts.1
    by_cases inside : G.head e ∈ S <;> simp [starts, notEnds, starts.1, hs, inside]
  · by_cases ends : G.sinkParametricArc s t e
    · by_cases inside : G.tail e ∈ S <;> simp [starts, ends, ends.1, ht, inside]
    · simp [starts, ends, profile.other_zero e starts ends]

/-- Math Workspace anchor: h-0e72272a112e2a34 -/
theorem terminal_parametric_cut_formula [Fintype V] {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) (base : E → ℝ) (origin parameter : ℝ)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.cut_capacity (parametricCapacity base slope origin parameter) S =
      G.cut_capacity base S + (parameter - origin) *
        (G.totalParametricSourceWeight s t slope - G.parametricCutWeight s t slope S) := by
  rw [G.cut_capacity_parametric_affine, G.cut_capacity_slope_eq profile hs ht]

private theorem parametricCutWeight_differences (s t : V) (slope : E → ℝ) (S U : Finset V) :
    let weight := G.parametricCutWeight s t slope
    weight S - weight (S ∩ U) = weight (S \ U) ∧
      weight (S ∪ U) - weight U = weight (S \ U) := by
  classical
  intro weight
  have union₁ : (S \ U) ∪ (S ∩ U) = S := by
    ext v
    simp
    tauto
  have union₂ : (S \ U) ∪ U = S ∪ U := by
    ext v
    simp
  have disjoint₁ : Disjoint (S \ U) (S ∩ U) := Finset.disjoint_left.mpr
    fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  have disjoint₂ : Disjoint (S \ U) U := Finset.disjoint_left.mpr
    fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 h₂
  have first := Finset.sum_union (f := G.parametricVertexWeight s t slope) disjoint₁
  have second := Finset.sum_union (f := G.parametricVertexWeight s t slope) disjoint₂
  rw [union₁] at first
  rw [union₂] at second
  change weight S = weight (S \ U) + weight (S ∩ U) at first
  change weight (S ∪ U) = weight (S \ U) + weight U at second
  constructor <;> linarith only [first, second]

/-- The exact mixed-parameter identity (10.2).

Math Workspace anchor: h-7b320798daf56776 -/
theorem terminal_parametric_uncrossing_identity [Fintype V] {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) (base : E → ℝ) (origin lowParam highParam : ℝ)
    {S U : Finset V} (hs : s ∈ S) (ht : t ∉ S) (hu : s ∈ U) (hv : t ∉ U) :
    let cut x := G.cut_capacity (parametricCapacity base slope origin x)
    cut lowParam S + cut highParam U - cut lowParam (S ∩ U) - cut highParam (S ∪ U) =
      G.cut_capacity base S + G.cut_capacity base U -
        G.cut_capacity base (S ∩ U) - G.cut_capacity base (S ∪ U) +
          (highParam - lowParam) * G.parametricCutWeight s t slope (S \ U) := by
  dsimp only
  have sInter : s ∈ S ∩ U := Finset.mem_inter.mpr ⟨hs, hu⟩
  have tInter : t ∉ S ∩ U := fun h => ht (Finset.mem_inter.mp h).1
  have sUnion : s ∈ S ∪ U := Finset.mem_union.mpr (.inl hs)
  have tUnion : t ∉ S ∪ U := fun h => (Finset.mem_union.mp h).elim ht hv
  rw [G.terminal_parametric_cut_formula profile base origin lowParam hs ht,
    G.terminal_parametric_cut_formula profile base origin highParam hu hv,
    G.terminal_parametric_cut_formula profile base origin lowParam sInter tInter,
    G.terminal_parametric_cut_formula profile base origin highParam sUnion tUnion]
  obtain ⟨first, second⟩ := G.parametricCutWeight_differences s t slope S U
  have inter := sub_eq_iff_eq_add.mp first
  have combine := sub_eq_iff_eq_add.mp second
  rw [inter, combine]
  ring

/-- Mixed uncrossing for minimum cuts, including the zero weight of the actual
labelled vertices lost when passing from the first source side to the second.

Math Workspace anchor: h-7b320798daf56776 -/
theorem terminal_parametric_minimum_uncross [Fintype V] {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) {base : E → ℝ} (nonnegative : ∀ e, 0 ≤ base e)
    {origin lowParam highParam : ℝ} (earlier : lowParam < highParam) {S U : Finset V}
    (first : G.IsMinimumCut s t (parametricCapacity base slope origin lowParam) S)
    (second : G.IsMinimumCut s t (parametricCapacity base slope origin highParam) U) :
    G.IsMinimumCut s t (parametricCapacity base slope origin lowParam) (S ∩ U) ∧
      G.IsMinimumCut s t (parametricCapacity base slope origin highParam) (S ∪ U) ∧
      G.parametricCutWeight s t slope (S \ U) = 0 := by
  let low := G.cut_capacity (parametricCapacity base slope origin lowParam)
  let high := G.cut_capacity (parametricCapacity base slope origin highParam)
  have here : s ∈ S ∩ U := Finset.mem_inter.mpr ⟨first.1, second.1⟩
  have outside : t ∉ S ∩ U := fun inside => first.2.1 (Finset.mem_inter.mp inside).1
  have there : s ∈ S ∪ U := Finset.mem_union.mpr (.inl first.1)
  have excludes : t ∉ S ∪ U := fun inside => (Finset.mem_union.mp inside).elim first.2.1 second.2.1
  have lowBound : low S ≤ low (S ∩ U) := first.2.2 _ here outside
  have highBound : high U ≤ high (S ∪ U) := second.2.2 _ there excludes
  have mixed := G.terminal_parametric_uncrossing_identity profile base origin lowParam highParam
    first.1 first.2.1 second.1 second.2.1
  change low S + high U - low (S ∩ U) - high (S ∪ U) = _ at mixed
  have submodular := G.cut_capacity_submodular nonnegative S U
  have weightNonnegative := G.parametricCutWeight_nonneg profile (S \ U)
  have productNonnegative : 0 ≤ (highParam - lowParam) * G.parametricCutWeight s t slope (S \ U) :=
    mul_nonneg (sub_nonneg.mpr earlier.le) weightNonnegative
  have meetValue : low (S ∩ U) = low S := by linarith
  have joinValue : high (S ∪ U) = high U := by linarith
  have productZero : (highParam - lowParam) * G.parametricCutWeight s t slope (S \ U) = 0 := by linarith
  refine ⟨⟨here, outside, fun W hW kW => ?_⟩, ⟨there, excludes, fun W hW kW => ?_⟩,
    (mul_eq_zero.mp productZero).resolve_left (sub_ne_zero.mpr earlier.ne')⟩
  · change low (S ∩ U) ≤ low W
    rw [meetValue]
    exact first.2.2 W hW kW
  · change high (S ∪ U) ≤ high W
    rw [joinValue]
    exact second.2.2 W hW kW

/-- Math Workspace anchor: h-7b320798daf56776 -/
theorem terminal_parametric_least_subset [Fintype V] {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) {base : E → ℝ} (nonnegative : ∀ e, 0 ≤ base e)
    {origin lowParam highParam : ℝ} (earlier : lowParam < highParam) {S U : Finset V}
    (least : IsLeast {A | G.IsMinimumCut s t (parametricCapacity base slope origin lowParam) A} S)
    (later : G.IsMinimumCut s t (parametricCapacity base slope origin highParam) U) :
    S ⊆ U := by
  have inter := (G.terminal_parametric_minimum_uncross profile nonnegative earlier least.1 later).1
  exact (least.2 inter).trans Finset.inter_subset_right

/-- Math Workspace anchor: h-7b320798daf56776 -/
theorem terminal_parametric_subset_greatest [Fintype V] {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) {base : E → ℝ} (nonnegative : ∀ e, 0 ≤ base e)
    {origin lowParam highParam : ℝ} (earlier : lowParam < highParam) {S U : Finset V}
    (first : G.IsMinimumCut s t (parametricCapacity base slope origin lowParam) S)
    (greatest : IsGreatest {A | G.IsMinimumCut s t (parametricCapacity base slope origin highParam) A} U) :
    S ⊆ U := by
  have combined := (G.terminal_parametric_minimum_uncross profile nonnegative earlier first greatest.1).2.1
  exact Finset.subset_union_left.trans (greatest.2 combined)

/-- Math Workspace anchor: h-7b320798daf56776 -/
theorem terminal_parametric_minimum_subset_of_pos [Fintype V] {s t : V} {slope : E → ℝ}
    (profile : G.TerminalSlopeProfile s t slope) {base : E → ℝ} (nonnegative : ∀ e, 0 ≤ base e)
    (positive : ∀ v, v ≠ s → v ≠ t → 0 < G.parametricVertexWeight s t slope v)
    {origin lowParam highParam : ℝ} (earlier : lowParam < highParam) {S U : Finset V}
    (first : G.IsMinimumCut s t (parametricCapacity base slope origin lowParam) S)
    (later : G.IsMinimumCut s t (parametricCapacity base slope origin highParam) U) :
    S ⊆ U := by
  intro v inside
  by_contra outside
  have absentS : v ≠ s := fun h => outside (h.symm ▸ later.1)
  have absentT : v ≠ t := fun h => first.2.1 (h ▸ inside)
  have zero := (G.terminal_parametric_minimum_uncross profile nonnegative earlier first later).2.2
  have atV := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => G.parametricVertexWeight_nonneg profile w)).mp
    zero v (Finset.mem_sdiff.mpr ⟨inside, outside⟩)
  exact (ne_of_gt (positive v absentS absentT)) atV

end MathLibrary.NetworkFlow.Network
