import MathLibrary.NetworkFlow.MinimumCutLattice
import Mathlib.Combinatorics.Quiver.ConnectedComponent

/-! # All minimum cuts via the genuine residual strongly connected components -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Every Mathlib quiver arrow is backed by a positive step of the actual
labelled residual graph.

Math Workspace anchor: h-fa1940dd7dc2c4bc -/
abbrev residualQuiver (cap flow : E → ℝ) : Quiver V where
  Hom u v := PLift (G.ResidualStep cap flow u v)

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem residual_reachable_iff_quiver_path (cap flow : E → ℝ) (u v : V) :
    letI : Quiver V := G.residualQuiver cap flow
    G.ResidualReachable cap flow u v ↔ Nonempty (Quiver.Path u v) := by
  letI : Quiver V := G.residualQuiver cap flow
  constructor
  · intro route
    induction route with
    | refl => exact ⟨.nil⟩
    | tail _ step previous => exact ⟨previous.some.cons ⟨step⟩⟩
  · rintro ⟨route⟩
    induction route with
    | nil => exact .refl
    | cons _ step previous => exact previous.tail step.down

/-- Use the Mathlib strongly connected component type of the residual quiver.

Math Workspace anchor: h-fa1940dd7dc2c4bc -/
abbrev ResidualComponent (cap flow : E → ℝ) :=
  @Quiver.StronglyConnectedComponent V (G.residualQuiver cap flow)

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
def residualComponentOf (cap flow : E → ℝ) (v : V) : G.ResidualComponent cap flow :=
  @Quiver.StronglyConnectedComponent.mk V (G.residualQuiver cap flow) v

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem residual_component_eq_iff (cap flow : E → ℝ) (u v : V) :
    G.residualComponentOf cap flow u = G.residualComponentOf cap flow v ↔
      G.ResidualReachable cap flow u v ∧ G.ResidualReachable cap flow v u := by
  letI : Quiver V := G.residualQuiver cap flow
  change Quiver.StronglyConnectedComponent.mk u = Quiver.StronglyConnectedComponent.mk v ↔ _
  rw [Quiver.StronglyConnectedComponent.mk_eq_mk]
  exact and_congr (G.residual_reachable_iff_quiver_path cap flow u v).symm
    (G.residual_reachable_iff_quiver_path cap flow v u).symm

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem residual_component_has_vertex {cap flow : E → ℝ} (C : G.ResidualComponent cap flow) :
    ∃ v : V, G.residualComponentOf cap flow v = C := by
  induction C using Quotient.inductionOn with
  | h v => exact ⟨v, rfl⟩

/-- Component reachability is represented by a real residual path, including
the length-zero path within a component.

Math Workspace anchor: h-fa1940dd7dc2c4bc -/
def ComponentReaches (cap flow : E → ℝ) (C D : G.ResidualComponent cap flow) : Prop :=
  ∃ u v, G.residualComponentOf cap flow u = C ∧ G.residualComponentOf cap flow v = D ∧
    G.ResidualReachable cap flow u v

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem component_reaches_vertices_iff (cap flow : E → ℝ) (u v : V) :
    G.ComponentReaches cap flow (G.residualComponentOf cap flow u) (G.residualComponentOf cap flow v) ↔
      G.ResidualReachable cap flow u v := by
  constructor
  · rintro ⟨a, b, ha, hb, route⟩
    have toA := ((G.residual_component_eq_iff cap flow a u).mp ha).2
    have fromB := ((G.residual_component_eq_iff cap flow b v).mp hb).1
    exact toA.trans (route.trans fromB)
  · exact fun route => ⟨u, v, rfl, rfl, route⟩

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem component_reaches_trans {cap flow : E → ℝ} {A B C : G.ResidualComponent cap flow}
    (ab : G.ComponentReaches cap flow A B) (bc : G.ComponentReaches cap flow B C) :
    G.ComponentReaches cap flow A C := by
  obtain ⟨u, v, hu, hv, first⟩ := ab
  obtain ⟨w, z, hw, hz, last⟩ := bc
  have middle := ((G.residual_component_eq_iff cap flow v w).mp (hv.trans hw.symm)).1
  exact ⟨u, z, hu, hz, first.trans (middle.trans last)⟩

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem component_reaches_antisymm {cap flow : E → ℝ} {A B : G.ResidualComponent cap flow}
    (ab : G.ComponentReaches cap flow A B) (ba : G.ComponentReaches cap flow B A) : A = B := by
  obtain ⟨u, v, hu, hv, forward⟩ := ab
  have back := (G.component_reaches_vertices_iff cap flow v u).mp (hv.symm ▸ hu.symm ▸ ba)
  exact hu.symm.trans (((G.residual_component_eq_iff cap flow u v).mpr ⟨forward, back⟩).trans hv)

/-- An actual arc of the condensation crosses between distinct components
and comes from an original labelled residual step.

Math Workspace anchor: h-fa1940dd7dc2c4bc -/
def ResidualCondensationArc (cap flow : E → ℝ) (C D : G.ResidualComponent cap flow) : Prop :=
  C ≠ D ∧ ∃ u v, G.residualComponentOf cap flow u = C ∧ G.residualComponentOf cap flow v = D ∧
    G.ResidualStep cap flow u v

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem residual_condensation_acyclic (cap flow : E → ℝ) (C : G.ResidualComponent cap flow) :
    ¬ Relation.TransGen (G.ResidualCondensationArc cap flow) C C := by
  have edge {A B : G.ResidualComponent cap flow} (step : G.ResidualCondensationArc cap flow A B) :
      G.ComponentReaches cap flow A B ∧ ¬ G.ComponentReaches cap flow B A := by
    obtain ⟨distinct, u, v, hu, hv, move⟩ := step
    have reach : G.ComponentReaches cap flow A B := ⟨u, v, hu, hv, .single move⟩
    exact ⟨reach, fun back => distinct (G.component_reaches_antisymm reach back)⟩
  have strict {A B : G.ResidualComponent cap flow}
      (walk : Relation.TransGen (G.ResidualCondensationArc cap flow) A B) :
      G.ComponentReaches cap flow A B ∧ ¬ G.ComponentReaches cap flow B A := by
    induction walk with
    | single step => exact edge step
    | tail _ last initial =>
        have final := edge last
        exact ⟨G.component_reaches_trans initial.1 final.1,
          fun back => initial.2 (G.component_reaches_trans final.1 back)⟩
  intro cycle
  exact (strict cycle).2 (strict cycle).1

variable [Fintype V]

omit [Fintype V] in
/-- A set closed in the actual residual graph contains a whole component
whenever it contains one representative.

Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem residual_closed_component_membership {cap flow : E → ℝ} {S : Finset V}
    (closed : G.ResidualClosed cap flow S) {u v : V}
    (same : G.residualComponentOf cap flow u = G.residualComponentOf cap flow v) :
    u ∈ S ↔ v ∈ S := by
  have paths := (G.residual_component_eq_iff cap flow u v).mp same
  exact ⟨fun h => G.residual_reachable_mem_of_closed closed h paths.1,
    fun h => G.residual_reachable_mem_of_closed closed h paths.2⟩

/-- Source-reachable and sink-reaching membership is constant on each component.

Math Workspace anchor: h-c017d7839165d474 -/
theorem residual_forced_component_membership {cap flow : E → ℝ} (s t : V) {u v : V}
    (same : G.residualComponentOf cap flow u = G.residualComponentOf cap flow v) :
    (u ∈ G.residual_source_set cap flow s ↔ v ∈ G.residual_source_set cap flow s) ∧
      (u ∈ G.residual_sink_set cap flow t ↔ v ∈ G.residual_sink_set cap flow t) := by
  have paths := (G.residual_component_eq_iff cap flow u v).mp same
  refine ⟨G.residual_closed_component_membership (G.residual_source_set_closed cap flow s) same, ?_⟩
  rw [G.mem_residual_sink_set, G.mem_residual_sink_set]
  exact ⟨paths.2.trans, paths.1.trans⟩

/-- An optional component is neither reachable from the source's component
nor able to reach the sink's component.

Math Workspace anchor: h-c017d7839165d474 -/
def IsOptionalResidualComponent (cap flow : E → ℝ) (s t : V)
    (C : G.ResidualComponent cap flow) : Prop :=
  ¬ G.ComponentReaches cap flow (G.residualComponentOf cap flow s) C ∧
    ¬ G.ComponentReaches cap flow C (G.residualComponentOf cap flow t)

/-- Math Workspace anchor: h-c017d7839165d474 -/
abbrev OptionalResidualComponent (cap flow : E → ℝ) (s t : V) :=
  {C : G.ResidualComponent cap flow // G.IsOptionalResidualComponent cap flow s t C}

/-- Math Workspace anchor: h-c017d7839165d474 -/
theorem residual_component_of_optional_iff (cap flow : E → ℝ) (s t v : V) :
    G.IsOptionalResidualComponent cap flow s t (G.residualComponentOf cap flow v) ↔
      v ∉ G.residual_source_set cap flow s ∧ v ∉ G.residual_sink_set cap flow t := by
  rw [IsOptionalResidualComponent, G.component_reaches_vertices_iff, G.component_reaches_vertices_iff,
    G.mem_residual_source_set, G.mem_residual_sink_set]

/-- The optional graph is the induced subgraph of the actual condensation.

Math Workspace anchor: h-c017d7839165d474 -/
def OptionalResidualArc (cap flow : E → ℝ) (s t : V)
    (C D : G.OptionalResidualComponent cap flow s t) : Prop :=
  G.ResidualCondensationArc cap flow C.1 D.1

omit [Fintype V] in
/-- Math Workspace anchor: h-c017d7839165d474 -/
theorem optional_residual_graph_acyclic (cap flow : E → ℝ) (s t : V)
    (C : G.OptionalResidualComponent cap flow s t) :
    ¬ Relation.TransGen (G.OptionalResidualArc cap flow s t) C C := by
  have forget {A B : G.OptionalResidualComponent cap flow s t}
      (walk : Relation.TransGen (G.OptionalResidualArc cap flow s t) A B) :
      Relation.TransGen (G.ResidualCondensationArc cap flow) A.1 B.1 := by
    induction walk with
    | single step => exact .single step
    | tail _ step previous => exact previous.tail step
  exact fun cycle => G.residual_condensation_acyclic cap flow C.1 (forget cycle)

/-- Math Workspace anchor: h-c017d7839165d474 -/
def OptionalSuccessorClosed (cap flow : E → ℝ) (s t : V)
    (U : Set (G.OptionalResidualComponent cap flow s t)) : Prop :=
  ∀ ⦃C D⦄, C ∈ U → G.OptionalResidualArc cap flow s t C D → D ∈ U

/-- The source side obtained by adjoining the vertices of selected optional
components to the actual residual source set.

Math Workspace anchor: h-c017d7839165d474 -/
noncomputable def sourceSideOfOptional (cap flow : E → ℝ) (s t : V)
    (U : Set (G.OptionalResidualComponent cap flow s t)) : Finset V := by
  classical
  exact G.residual_source_set cap flow s ∪
    Finset.univ.filter fun v => ∃ C ∈ U, G.residualComponentOf cap flow v = C.1

/-- Math Workspace anchor: h-c017d7839165d474 -/
theorem mem_sourceSideOfOptional {cap flow : E → ℝ} {s t v : V}
    {U : Set (G.OptionalResidualComponent cap flow s t)} :
    v ∈ G.sourceSideOfOptional cap flow s t U ↔
      v ∈ G.residual_source_set cap flow s ∨ ∃ C ∈ U, G.residualComponentOf cap flow v = C.1 := by
  classical
  simp [sourceSideOfOptional]

/-- Math Workspace anchor: h-c017d7839165d474 -/
theorem sourceSideOfOptional_injective (cap flow : E → ℝ) (s t : V) :
    Function.Injective (G.sourceSideOfOptional cap flow s t) := by
  intro U W equal
  ext C
  obtain ⟨v, representative⟩ := G.residual_component_has_vertex C.1
  have optional : G.IsOptionalResidualComponent cap flow s t (G.residualComponentOf cap flow v) :=
    representative.symm ▸ C.2
  have outside := ((G.residual_component_of_optional_iff cap flow s t v).mp optional).1
  have membership (A : Set (G.OptionalResidualComponent cap flow s t)) :
      v ∈ G.sourceSideOfOptional cap flow s t A ↔ C ∈ A := by
    rw [G.mem_sourceSideOfOptional, or_iff_right outside]
    constructor
    · rintro ⟨B, picked, coordinates⟩
      have same : B = C := Subtype.ext (coordinates.symm.trans representative)
      exact same ▸ picked
    · exact fun picked => ⟨C, picked, representative⟩
  rw [← membership U, ← membership W, equal]

variable [Fintype E] [DecidableEq V]

/-- Math Workspace anchor: h-fa1940dd7dc2c4bc -/
theorem minimum_cut_cannot_split_component {cap flow : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximal : G.IsMaximumFlow s t cap flow) {S : Finset V}
    (minimal : G.IsMinimumCut s t cap S) {u v : V}
    (same : G.residualComponentOf cap flow u = G.residualComponentOf cap flow v) :
    u ∈ S ↔ v ∈ S :=
  G.residual_closed_component_membership
    ((G.minimum_cut_source_side_iff distinct maximal S).mp minimal).2.2 same

/-- A successor-closed optional choice produces a minimum cut in the same
network, including when the optional choice is empty.

Math Workspace anchor: h-c017d7839165d474 -/
theorem sourceSideOfOptional_minimum {cap flow : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximal : G.IsMaximumFlow s t cap flow)
    {U : Set (G.OptionalResidualComponent cap flow s t)}
    (successors : G.OptionalSuccessorClosed cap flow s t U) :
    G.IsMinimumCut s t cap (G.sourceSideOfOptional cap flow s t U) := by
  apply (G.minimum_cut_source_side_iff distinct maximal _).mpr
  refine ⟨fun v reached => G.mem_sourceSideOfOptional.mpr (.inl reached), Finset.disjoint_left.mpr ?_, ?_⟩
  · intro v included reaches
    rcases G.mem_sourceSideOfOptional.mp included with forced | ⟨C, _, representative⟩
    · exact Finset.disjoint_left.mp (G.residual_source_sink_disjoint distinct maximal) forced reaches
    · have optional : G.IsOptionalResidualComponent cap flow s t (G.residualComponentOf cap flow v) :=
        representative.symm ▸ C.2
      exact ((G.residual_component_of_optional_iff cap flow s t v).mp optional).2 reaches
  · intro v w included move
    apply G.mem_sourceSideOfOptional.mpr
    rcases G.mem_sourceSideOfOptional.mp included with reached | ⟨C, selected, representative⟩
    · exact .inl (G.residual_source_set_closed cap flow s reached move)
    · by_cases source : w ∈ G.residual_source_set cap flow s
      · exact .inl source
      · have optionalV : G.IsOptionalResidualComponent cap flow s t (G.residualComponentOf cap flow v) :=
          representative.symm ▸ C.2
        have notSink : w ∉ G.residual_sink_set cap flow t := by
          intro sink
          have vSink := G.mem_residual_sink_set.mpr ((G.mem_residual_sink_set.mp sink).head move)
          exact ((G.residual_component_of_optional_iff cap flow s t v).mp optionalV).2 vSink
        let D : G.OptionalResidualComponent cap flow s t :=
          ⟨G.residualComponentOf cap flow w, (G.residual_component_of_optional_iff cap flow s t w).mpr
            ⟨source, notSink⟩⟩
        refine .inr ⟨D, ?_, rfl⟩
        by_cases same : C.1 = D.1
        · exact (Subtype.ext same : C = D) ▸ selected
        · exact successors selected ⟨same, v, w, representative, rfl, move⟩

/-- Theorem 9.2: the genuine optional condensation choices are in bijection
with all minimum cuts via their full vertex preimages.

Math Workspace anchor: h-c017d7839165d474 -/
theorem minimum_cut_iff_optional_choice {cap flow : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximal : G.IsMaximumFlow s t cap flow) (S : Finset V) :
    G.IsMinimumCut s t cap S ↔
      ∃! U : Set (G.OptionalResidualComponent cap flow s t),
        G.OptionalSuccessorClosed cap flow s t U ∧ G.sourceSideOfOptional cap flow s t U = S := by
  classical
  constructor
  · intro minimal
    obtain ⟨forced, avoids, closed⟩ := (G.minimum_cut_source_side_iff distinct maximal S).mp minimal
    let U : Set (G.OptionalResidualComponent cap flow s t) :=
      {C | ∃ v ∈ S, G.residualComponentOf cap flow v = C.1}
    have successorClosed : G.OptionalSuccessorClosed cap flow s t U := by
      intro C D selected arrow
      obtain ⟨r, hr, representative⟩ := selected
      obtain ⟨_, v, w, hv, hw, step⟩ := arrow
      have same := representative.trans hv.symm
      exact ⟨w, closed ((G.residual_closed_component_membership closed same).mp hr) step, hw⟩
    have reconstructed : G.sourceSideOfOptional cap flow s t U = S := by
      ext v
      rw [G.mem_sourceSideOfOptional]
      constructor
      · rintro (reached | ⟨C, selected, hv⟩)
        · exact forced reached
        · obtain ⟨w, hw, hw'⟩ := selected
          exact (G.residual_closed_component_membership closed (hw'.trans hv.symm)).mp hw
      · intro inside
        by_cases reached : v ∈ G.residual_source_set cap flow s
        · exact .inl reached
        · have avoidsV : v ∉ G.residual_sink_set cap flow t :=
            fun reaches => Finset.disjoint_left.mp avoids inside reaches
          let C : G.OptionalResidualComponent cap flow s t :=
            ⟨G.residualComponentOf cap flow v, (G.residual_component_of_optional_iff cap flow s t v).mpr
              ⟨reached, avoidsV⟩⟩
          exact .inr ⟨C, ⟨v, inside, rfl⟩, rfl⟩
    exact ⟨U, ⟨successorClosed, reconstructed⟩, fun W h =>
      G.sourceSideOfOptional_injective cap flow s t (h.2.trans reconstructed.symm)⟩
  · rintro ⟨U, ⟨successors, equal⟩, _⟩
    exact equal ▸ G.sourceSideOfOptional_minimum distinct maximal successors

end MathLibrary.NetworkFlow.Network
