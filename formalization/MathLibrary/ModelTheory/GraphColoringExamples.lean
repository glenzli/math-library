import MathLibrary.ModelTheory.ColoringTheory
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite palettes and coloring examples

The distance graph on the reals is colored by the residue of the floor.
Finite greedy coloring gives the degree bound, and complete graphs give
the sharp examples.
-/

set_option autoImplicit false

namespace MathLibrary.ModelTheory

universe u

/-- Real vertices are adjacent when their distance is one or two. -/
def unitOrDoubleDistance (x y : ℝ) : Prop :=
  |x-y| = 1 ∨ |x-y| = 2

private noncomputable def floorResidue (x : ℝ) : Fin 3 :=
  ⟨(⌊x⌋ % 3).toNat, by have := Int.emod_lt_of_pos ⌊x⌋ (show (0 : ℤ) < 3 by decide); omega⟩

private theorem distance_splits_as_integer_step {x y : ℝ}
    (adjacent : unitOrDoubleDistance x y) :
    ∃ t : ℤ, (t = 1 ∨ t = 2 ∨ t = -1 ∨ t = -2) ∧ x = y + (t : ℝ) := by
  unfold unitOrDoubleDistance at adjacent
  rcases le_total y x with higher | lower
  · rw [abs_of_nonneg (sub_nonneg.mpr higher)] at adjacent
    rcases adjacent with one | two
    · exact ⟨1, Or.inl rfl, by push_cast; linarith⟩
    · exact ⟨2, Or.inr (Or.inl rfl), by push_cast; linarith⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr lower)] at adjacent
    rcases adjacent with one | two
    · exact ⟨-1, Or.inr (Or.inr (Or.inl rfl)), by push_cast; linarith⟩
    · exact ⟨-2, Or.inr (Or.inr (Or.inr rfl)), by push_cast; linarith⟩

/-- Math Workspace anchor: h-5fec798d811b193c (The chromatic number is three).
The real distance graph has a three-coloring and requires all three colors. -/
theorem real_unit_double_distance_three_not_two :
    VertexColorable unitOrDoubleDistance 3 ∧ ¬ VertexColorable unitOrDoubleDistance 2 := by
  constructor
  · refine ⟨floorResidue, fun {x y} adjacent same => ?_⟩
    obtain ⟨t,step,equal⟩ := distance_splits_as_integer_step adjacent
    have translate : ⌊x⌋ = ⌊y⌋ + t := by rw [equal, Int.floor_add_intCast]
    have values := congrArg Fin.val same
    change (⌊x⌋ % 3).toNat = (⌊y⌋ % 3).toNat at values
    omega
  · rintro ⟨χ,proper⟩
    have edge01 : unitOrDoubleDistance 0 1 := by norm_num [unitOrDoubleDistance]
    have edge02 : unitOrDoubleDistance 0 2 := by norm_num [unitOrDoubleDistance]
    have edge12 : unitOrDoubleDistance 1 2 := by norm_num [unitOrDoubleDistance]
    have different01 : (χ 0).val ≠ (χ 1).val := fun e => proper edge01 (Fin.ext e)
    have different02 : (χ 0).val ≠ (χ 2).val := fun e => proper edge02 (Fin.ext e)
    have different12 : (χ 1).val ≠ (χ 2).val := fun e => proper edge12 (Fin.ext e)
    have b₀ := (χ 0).isLt
    have b₁ := (χ 1).isLt
    have b₂ := (χ 2).isLt
    omega

/-- Math Workspace anchor: h-5fec798d811b193c (The explicit four-point example).
On the four sample vertices the colors zero, one, two, zero satisfy every induced edge. -/
theorem four_sample_vertices_properly_colored :
    let points : Fin 4 → ℝ := ![0,1,2,4]
    let colors : Fin 4 → Fin 3 := ![0,1,2,0]
    ProperVertexColoring (fun v w => unitOrDoubleDistance (points v) (points w)) colors := by
  dsimp
  intro v w edge
  fin_cases v <;> fin_cases w
  all_goals norm_num [unitOrDoubleDistance] at edge
  all_goals decide

/-- Math Workspace anchor: h-7466da96b387ae48 (Each finite induced subgraph).
Each finite part of the complete graph is colored by assigning each vertex its own color. -/
theorem finite_complete_graph_vertexColorable {V : Type u} (F : Finset V) :
    VertexColorable (fun v w : F => v.val ≠ w.val) F.card := by
  classical
  let rename : F ≃ Fin F.card := Fintype.equivFinOfCardEq (by simp)
  refine ⟨rename, fun {v w} edge same => ?_⟩
  exact edge (congrArg Subtype.val (rename.injective same))

/-- Math Workspace anchor: h-7466da96b387ae48 (No common palette).
The complete graph on the naturals has no finite coloring. -/
theorem infinite_complete_graph_not_vertexColorable (k : ℕ) :
    ¬ VertexColorable ((· ≠ ·) : ℕ → ℕ → Prop) k := by
  rintro ⟨χ, proper⟩
  let restricted (v : Fin (k+1)) := χ v.val
  have inj : Function.Injective restricted := by
    intro x y same
    apply Fin.ext
    by_contra different
    exact proper different same
  have bounds : k+1 ≤ k := by simpa [restricted] using Fintype.card_le_of_injective restricted inj
  omega

/-- A degree bound expresses that every finite family of neighbors has at most d elements. -/
def HasNeighborBound {V : Type u} (E : V → V → Prop) (d : ℕ) : Prop :=
  ∀ (v : V) (F : Finset V), (∀ w ∈ F, E v w) → F.card ≤ d

/-- The finite-neighbor test is exactly the usual bounded-cardinality condition. -/
theorem neighbor_bound_iff_encard {V : Type u} (E : V → V → Prop) (d : ℕ) :
    HasNeighborBound E d ↔ ∀ v : V, ({w | E v w} : Set V).encard ≤ d := by
  classical
  constructor
  · intro bounded v
    by_contra! larger
    have enough : ((d+1 : ℕ) : ℕ∞) ≤ ({w | E v w} : Set V).encard := by
      exact_mod_cast (ENat.add_one_le_iff (ENat.coe_ne_top d)).mpr larger
    obtain ⟨S, subset, size⟩ := Set.exists_subset_encard_eq enough
    have finite : S.Finite := Set.encard_ne_top_iff.mp (by rw [size]; exact ENat.coe_ne_top _)
    have card : finite.toFinset.card = d+1 := by
      apply ENat.coe_inj.mp
      rw [← Set.encard_coe_eq_coe_finsetCard, finite.coe_toFinset, size]
    have atMost := bounded v finite.toFinset (fun w hw => subset (finite.mem_toFinset.mp hw))
    omega
  · intro bounded v F inside
    have smaller : (↑F : Set V).encard ≤ ({w | E v w} : Set V).encard :=
      Set.encard_mono inside
    exact_mod_cast smaller.trans (bounded v)

private theorem greedy_color_on_finite_vertices {V : Type u} {E : V → V → Prop}
    (symmetric : Symmetric E) (loopless : ∀ v, ¬ E v v) {d : ℕ}
    (degree : HasNeighborBound E d) (F : Finset V) :
    ∃ χ : V → Fin (d+1), ∀ v ∈ F, ∀ w ∈ F, E v w → χ v ≠ χ w := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, Nat.zero_lt_succ d⟩, by simp⟩
  | @insert v F absent ih =>
    obtain ⟨old, valid⟩ := ih
    let neighbors := F.filter (E v)
    let forbidden := neighbors.image old
    have few : forbidden.card ≤ d := Finset.card_image_le.trans
      (degree v neighbors (fun w hw => (Finset.mem_filter.mp hw).2))
    have allowed : ∃ c : Fin (d+1), c ∉ forbidden := by
      by_contra! all
      rw [Finset.eq_univ_of_forall all, Finset.card_univ, Fintype.card_fin] at few
      omega
    obtain ⟨c, fresh⟩ := allowed
    let new (w : V) := if w = v then c else old w
    have avoids (w : V) (hw : w ∈ F) (adj : E v w) : c ≠ old w := by
      intro equal
      exact fresh (equal ▸ Finset.mem_image_of_mem old (Finset.mem_filter.mpr ⟨hw,adj⟩))
    refine ⟨new, fun a ha b hb edge => ?_⟩
    by_cases equalA : a = v
    · subst a
      by_cases equalB : b = v
      · subst b
        exact (loopless v edge).elim
      · have hbF := (Finset.mem_insert.mp hb).resolve_left equalB
        simpa [new,equalB] using avoids b hbF edge
    · have haF := (Finset.mem_insert.mp ha).resolve_left equalA
      by_cases equalB : b = v
      · subst b
        simpa [new,equalA] using (avoids a haF (symmetric edge)).symm
      · have hbF := (Finset.mem_insert.mp hb).resolve_left equalB
        simpa [new,equalA,equalB] using valid a haF b hbF edge

/-- Math Workspace anchor: h-4b2056902349b956 (Finite and arbitrary vertex sets).
The finite greedy bound extends to arbitrary vertex sets by compactness. -/
theorem vertexColorable_of_neighbor_bound {V : Type u} {E : V → V → Prop}
    (symmetric : Symmetric E) (loopless : ∀ v, ¬ E v v) {d : ℕ}
    (degree : HasNeighborBound E d) :
    VertexColorable E (d+1) := by
  apply (vertexColorable_iff_all_finite_induced E (Nat.zero_lt_succ d)).mpr
  intro F
  obtain ⟨χ, valid⟩ := greedy_color_on_finite_vertices symmetric loopless degree F
  exact ⟨fun x => χ x.val, fun {x y} => valid x.val x.property y.val y.property⟩

/-- The complete graph on the first d+1 naturals, with all other vertices isolated. -/
def finiteCliqueWithIsolatedPoints (d u v : ℕ) : Prop := u ≤ d ∧ v ≤ d ∧ u ≠ v

/-- Math Workspace anchor: h-4b2056902349b956 (The sharp infinite example).
Degree d requires d+1 colors even for a countably infinite graph. -/
theorem neighbor_bound_sharp_on_countable_graph (d : ℕ) :
    Symmetric (finiteCliqueWithIsolatedPoints d) ∧
      (∀ v, ¬ finiteCliqueWithIsolatedPoints d v v) ∧
      HasNeighborBound (finiteCliqueWithIsolatedPoints d) d ∧
      ¬ VertexColorable (finiteCliqueWithIsolatedPoints d) d := by
  refine ⟨fun {u v} ⟨hu,hv,ne⟩ => ⟨hv,hu,ne.symm⟩, fun _ h => h.2.2 rfl, ?_, ?_⟩
  · intro v F all
    by_cases empty : F = ∅
    · simp [empty]
    · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      have vBound : v ≤ d := (all w hw).1
      have part : F ⊆ (Finset.range (d+1)).erase v := by
        intro x hx
        obtain ⟨_, xBound, diff⟩ := all x hx
        exact Finset.mem_erase.mpr ⟨diff.symm, Finset.mem_range.mpr (Nat.lt_succ_of_le xBound)⟩
      have le := Finset.card_le_card part
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le vBound)), Finset.card_range] at le
      simpa using le
  · rintro ⟨χ, proper⟩
    let restricted (v : Fin (d+1)) := χ v.val
    have inj : Function.Injective restricted := by
      intro x y same
      apply Fin.ext
      by_contra diff
      exact proper ⟨Nat.le_of_lt_succ x.isLt, Nat.le_of_lt_succ y.isLt, diff⟩ same
    have le : d+1 ≤ d := by simpa using Fintype.card_le_of_injective restricted inj
    omega

end MathLibrary.ModelTheory
