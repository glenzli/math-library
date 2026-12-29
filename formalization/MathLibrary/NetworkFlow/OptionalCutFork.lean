import MathLibrary.NetworkFlow.ResidualCutCondensation
import Mathlib.Tactic.FinCases

/-! # Exercise 9.5: the optional component fork and the actual minimum cuts -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Optional labels 0 and 1 each have one outgoing optional arrow, to label 2.

Math Workspace anchor: h-48869f27ee3c8d50 -/
def optionalForkArc (a b : Fin 3) : Prop := (a = 0 ∨ a = 1) ∧ b = 2

/-- Math Workspace anchor: h-48869f27ee3c8d50 -/
def OptionalForkClosed (A : Set (Fin 3)) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → optionalForkArc a b → b ∈ A

private theorem finset_fork_closed (A : Finset (Fin 3)) :
    (∀ a b, a ∈ A → optionalForkArc a b → b ∈ A) ↔
      A = ∅ ∨ A = {2} ∨ A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by
  unfold optionalForkArc
  revert A
  decide +kernel

/-- Exactly the five choices in the supplied optional graph are closed.

Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem optional_fork_closed_iff (A : Set (Fin 3)) :
    OptionalForkClosed A ↔ A = ∅ ∨ A = {2} ∨ A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by
  classical
  let cards := A.toFinset
  have asSet : (↑cards : Set (Fin 3)) = A := by simp [cards]
  rw [← asSet]
  change (∀ a b : Fin 3, a ∈ cards → optionalForkArc a b → b ∈ cards) ↔ _
  have casted : (∀ a b : Fin 3, a ∈ cards → optionalForkArc a b → b ∈ cards) ↔
      (↑cards : Set (Fin 3)) = ↑(∅ : Finset (Fin 3)) ∨
      (↑cards : Set (Fin 3)) = ↑({2} : Finset (Fin 3)) ∨
      (↑cards : Set (Fin 3)) = ↑({0, 2} : Finset (Fin 3)) ∨
      (↑cards : Set (Fin 3)) = ↑({1, 2} : Finset (Fin 3)) ∨
      (↑cards : Set (Fin 3)) = ↑({0, 1, 2} : Finset (Fin 3)) := by
    simpa only [Finset.coe_inj] using finset_fork_closed cards
  simpa only [Finset.coe_empty, Finset.coe_singleton, Finset.coe_insert] using casted

/-- Decode the labelled choice as a subset of the actual optional components.

Math Workspace anchor: h-48869f27ee3c8d50 -/
def forkNamedChoice {C : Type*} (names : Fin 3 ≃ C) (A : Set (Fin 3)) : Set C :=
  names.symm ⁻¹' A

/-- Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem fork_named_choice_closed_iff {cap flow : E → ℝ} {s t : V}
    (names : Fin 3 ≃ G.OptionalResidualComponent cap flow s t)
    (arcs : ∀ a b, G.OptionalResidualArc cap flow s t (names a) (names b) ↔ optionalForkArc a b)
    (A : Set (Fin 3)) :
    G.OptionalSuccessorClosed cap flow s t (forkNamedChoice names A) ↔ OptionalForkClosed A := by
  constructor
  · intro closed a b chosen move
    have selected : names a ∈ forkNamedChoice names A := by simpa [forkNamedChoice] using chosen
    have next := closed selected ((arcs a b).mpr move)
    simpa [forkNamedChoice] using next
  · intro closed C D chosen move
    have relabelled := (arcs (names.symm C) (names.symm D)).mp
      (by simpa only [Equiv.apply_symm_apply] using move)
    exact closed chosen relabelled

variable [Fintype V] [DecidableEq V]

/-- Source-side reconstruction sends intersection of choices to intersection
of the corresponding actual cuts.

Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem sourceSideOfOptional_inter {cap flow : E → ℝ} {s t : V}
    (A B : Set (G.OptionalResidualComponent cap flow s t)) :
    G.sourceSideOfOptional cap flow s t (A ∩ B) =
      G.sourceSideOfOptional cap flow s t A ∩ G.sourceSideOfOptional cap flow s t B := by
  classical
  ext v
  simp only [Finset.mem_inter, G.mem_sourceSideOfOptional]
  constructor
  · rintro (forced | ⟨C, chosen, component⟩)
    · exact ⟨.inl forced, .inl forced⟩
    · exact ⟨.inr ⟨C, chosen.1, component⟩, .inr ⟨C, chosen.2, component⟩⟩
  · rintro ⟨ha, hb⟩
    rcases ha with forced | ⟨C, chosenA, componentA⟩
    · exact .inl forced
    · rcases hb with forced | ⟨D, chosenB, componentB⟩
      · exact .inl forced
      · have same : D = C := Subtype.ext (componentB.symm.trans componentA)
        exact .inr ⟨C, ⟨chosenA, same ▸ chosenB⟩, componentA⟩

/-- Source-side reconstruction also commutes with union of choices.

Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem sourceSideOfOptional_union {cap flow : E → ℝ} {s t : V}
    (A B : Set (G.OptionalResidualComponent cap flow s t)) :
    G.sourceSideOfOptional cap flow s t (A ∪ B) =
      G.sourceSideOfOptional cap flow s t A ∪ G.sourceSideOfOptional cap flow s t B := by
  classical
  ext v
  simp only [Finset.mem_union, G.mem_sourceSideOfOptional]
  constructor
  · rintro (forced | ⟨C, (left | right), component⟩)
    · exact .inl (.inl forced)
    · exact .inl (.inr ⟨C, left, component⟩)
    · exact .inr (.inr ⟨C, right, component⟩)
  · rintro ((forced | ⟨C, left, component⟩) | (forced | ⟨C, right, component⟩))
    · exact .inl forced
    · exact .inr ⟨C, .inl left, component⟩
    · exact .inl forced
    · exact .inr ⟨C, .inr right, component⟩

/-- Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem sourceSideOfOptional_subset_iff {cap flow : E → ℝ} {s t : V}
    (A B : Set (G.OptionalResidualComponent cap flow s t)) :
    G.sourceSideOfOptional cap flow s t A ⊆ G.sourceSideOfOptional cap flow s t B ↔ A ⊆ B := by
  classical
  constructor
  · intro included
    have cutEqual : G.sourceSideOfOptional cap flow s t (A ∩ B) =
        G.sourceSideOfOptional cap flow s t A := by
      rw [G.sourceSideOfOptional_inter, Finset.inter_eq_left.mpr included]
    have same := G.sourceSideOfOptional_injective cap flow s t cutEqual
    exact Set.inter_eq_left.mp same
  · intro included v member
    rcases G.mem_sourceSideOfOptional.mp member with forced | ⟨C, chosen, component⟩
    · exact G.mem_sourceSideOfOptional.mpr (.inl forced)
    · exact G.mem_sourceSideOfOptional.mpr (.inr ⟨C, included chosen, component⟩)

/-- Math Workspace anchor: h-48869f27ee3c8d50 -/
noncomputable def optionalForkSide {cap flow : E → ℝ} {s t : V}
    (names : Fin 3 ≃ G.OptionalResidualComponent cap flow s t) (A : Set (Fin 3)) : Finset V :=
  G.sourceSideOfOptional cap flow s t (forkNamedChoice names A)


/-- With singleton optional classes the side formula is literally the source
set united with the specified individual vertices.

Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem optionalForkSide_singletons {cap flow : E → ℝ} {s t : V}
    (names : Fin 3 ≃ G.OptionalResidualComponent cap flow s t) (vertices : Fin 3 → V)
    (singletons : ∀ a v, G.residualComponentOf cap flow v = (names a).1 ↔ v = vertices a)
    (A : Finset (Fin 3)) :
    G.optionalForkSide names (↑A : Set (Fin 3)) = G.residual_source_set cap flow s ∪ A.image vertices := by
  classical
  ext v
  simp only [optionalForkSide, G.mem_sourceSideOfOptional, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (forced | ⟨C, selected, component⟩)
    · exact .inl forced
    · let a := names.symm C
      have chosen : a ∈ A := selected
      have position : v = vertices a :=
        (singletons a v).mp (component.trans (congrArg Subtype.val (names.apply_symm_apply C)).symm)
      exact .inr ⟨a, chosen, position.symm⟩
  · rintro (forced | ⟨a, chosen, position⟩)
    · exact .inl forced
    · exact .inr ⟨names a, by simpa [forkNamedChoice] using chosen, (singletons a v).mpr position.symm⟩

variable [Fintype E]

/-- The exhaustive list of minimum source sides for the supplied optional graph,
expressed on any real residual network with exactly those named optional classes.

Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem optionalFork_all_minimum_cuts {cap flow : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximum : G.IsMaximumFlow s t cap flow)
    (names : Fin 3 ≃ G.OptionalResidualComponent cap flow s t)
    (arcs : ∀ a b, G.OptionalResidualArc cap flow s t (names a) (names b) ↔ optionalForkArc a b)
    (S : Finset V) :
    G.IsMinimumCut s t cap S ↔
      S = G.optionalForkSide names ∅ ∨ S = G.optionalForkSide names {2} ∨
      S = G.optionalForkSide names {0, 2} ∨ S = G.optionalForkSide names {1, 2} ∨
      S = G.optionalForkSide names {0, 1, 2} := by
  constructor
  · intro minimal
    obtain ⟨U, ⟨closed, reconstructed⟩, _⟩ :=
      (G.minimum_cut_iff_optional_choice distinct maximum S).mp minimal
    let labels : Set (Fin 3) := {a | names a ∈ U}
    have all : forkNamedChoice names labels = U := by
      ext C
      simp [forkNamedChoice, labels]
    have labelsClosed : OptionalForkClosed labels :=
      (G.fork_named_choice_closed_iff names arcs labels).mp (all.symm ▸ closed)
    have side : S = G.optionalForkSide names labels := by
      simpa [optionalForkSide, all] using reconstructed.symm
    rcases (optional_fork_closed_iff labels).mp labelsClosed with empty | d | ad | bd | allThree
    · exact .inl (empty ▸ side)
    · exact .inr (.inl (d ▸ side))
    · exact .inr (.inr (.inl (ad ▸ side)))
    · exact .inr (.inr (.inr (.inl (bd ▸ side))))
    · exact .inr (.inr (.inr (.inr (allThree ▸ side))))
  · have chosen (A : Set (Fin 3)) (closed : OptionalForkClosed A) :
        G.IsMinimumCut s t cap (G.optionalForkSide names A) :=
      G.sourceSideOfOptional_minimum distinct maximum ((G.fork_named_choice_closed_iff names arcs A).mpr closed)
    rintro (rfl | rfl | rfl | rfl | rfl)
    all_goals exact chosen _ ((optional_fork_closed_iff _).mpr (by simp))

/-- The two incomparable source sides of exercise 9.5 have exactly the stated
minimum-cut intersection and union.

Math Workspace anchor: h-48869f27ee3c8d50 -/
theorem optionalFork_incomparable_cuts {cap flow : E → ℝ} {s t : V}
    (distinct : s ≠ t) (maximum : G.IsMaximumFlow s t cap flow)
    (names : Fin 3 ≃ G.OptionalResidualComponent cap flow s t)
    (arcs : ∀ a b, G.OptionalResidualArc cap flow s t (names a) (names b) ↔ optionalForkArc a b) :
    let A := G.optionalForkSide names {0, 2}
    let B := G.optionalForkSide names {1, 2}
    let both := G.optionalForkSide names {2}
    let either := G.optionalForkSide names {0, 1, 2}
    G.IsMinimumCut s t cap A ∧ G.IsMinimumCut s t cap B ∧ ¬ (A ⊆ B) ∧ ¬ (B ⊆ A) ∧
      A ∩ B = both ∧ A ∪ B = either ∧ G.IsMinimumCut s t cap both ∧ G.IsMinimumCut s t cap either := by
  classical
  let A : Set (Fin 3) := {0, 2}
  let B : Set (Fin 3) := {1, 2}
  have chosen (X : Set (Fin 3)) (closed : OptionalForkClosed X) :
      G.IsMinimumCut s t cap (G.optionalForkSide names X) :=
    G.sourceSideOfOptional_minimum distinct maximum ((G.fork_named_choice_closed_iff names arcs X).mpr closed)
  have noAB : ¬ (G.optionalForkSide names A ⊆ G.optionalForkSide names B) := by
    intro included
    have confined := (G.sourceSideOfOptional_subset_iff _ _).mp included
    have included₀ : names 0 ∈ forkNamedChoice names A := by simp [forkNamedChoice, A]
    have contradiction' := confined included₀
    norm_num [forkNamedChoice, B, Fin.ext_iff] at contradiction'
  have noBA : ¬ (G.optionalForkSide names B ⊆ G.optionalForkSide names A) := by
    intro included
    have confined := (G.sourceSideOfOptional_subset_iff _ _).mp included
    have included₁ : names 1 ∈ forkNamedChoice names B := by simp [forkNamedChoice, B]
    have contradiction' := confined included₁
    norm_num [forkNamedChoice, A, Fin.ext_iff] at contradiction'
  have meet : A ∩ B = ({2} : Set (Fin 3)) := by
    ext a
    fin_cases a <;> norm_num [A, B, Fin.ext_iff]
  have join : A ∪ B = ({0, 1, 2} : Set (Fin 3)) := by
    ext a
    fin_cases a <;> norm_num [A, B, Fin.ext_iff]
  have meetSides : G.optionalForkSide names (A ∩ B) =
      G.optionalForkSide names A ∩ G.optionalForkSide names B :=
    G.sourceSideOfOptional_inter (forkNamedChoice names A) (forkNamedChoice names B)
  have joinSides : G.optionalForkSide names (A ∪ B) =
      G.optionalForkSide names A ∪ G.optionalForkSide names B :=
    G.sourceSideOfOptional_union (forkNamedChoice names A) (forkNamedChoice names B)
  refine ⟨chosen _ ((optional_fork_closed_iff _).mpr (by simp)),
    chosen _ ((optional_fork_closed_iff _).mpr (by simp)), noAB, noBA, ?_, ?_,
    chosen _ ((optional_fork_closed_iff _).mpr (by simp)),
    chosen _ ((optional_fork_closed_iff _).mpr (by simp))⟩
  · exact meetSides.symm.trans (congrArg (G.optionalForkSide names) meet)
  · exact joinSides.symm.trans (congrArg (G.optionalForkSide names) join)

end MathLibrary.NetworkFlow.Network
