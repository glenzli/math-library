import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-! # Maximum matching, left deficiency, and minimum vertex covers in a bipartite graph -/

namespace MathLibrary.NetworkFlow.Bipartite

open Finset Function
open scoped Classical

noncomputable section

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

/-- The right neighbors of a set of left vertices. The family `adj` lists all legal edges. -/
def neighbors (adj : L → Finset R) (S : Finset L) : Finset R := S.biUnion adj

/-- The shortfall in a left subset, with nonpositive shortfalls counted as zero. -/
def leftDeficit (adj : L → Finset R) (S : Finset L) : ℕ := S.card - (neighbors adj S).card

/-- At least the deficit of `U` left vertices of `U` are missed by any matching. -/
theorem leftDeficit_le_unmatched {adj : L → Finset R} {S : Finset L}
    (hmatch : Nonempty (hallMatchingsOn adj S)) (U : Finset L) :
    leftDeficit adj U ≤ (U \ S).card := by
  obtain ⟨m⟩ := hmatch
  let dst (x : ↑(U ∩ S)) : R := m.val ⟨x.val, (Finset.mem_inter.mp x.prop).2⟩
  have hinj : Injective dst := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : S => (z : L)) (m.prop.1 h))
  have hsub : (Finset.univ.image dst) ⊆ neighbors adj U := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨x.val, (Finset.mem_inter.mp x.prop).1, m.prop.2 _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hc
  have hsplit := Finset.card_sdiff_add_card_inter U S
  unfold leftDeficit
  omega

variable [Fintype L]

/-- The largest deficiency over all subsets of the left part. -/
def maxLeftDeficit (adj : L → Finset R) : ℕ := (Finset.univ : Finset (Finset L)).sup (leftDeficit adj)

/-- The largest number of left vertices that can be matched by an injective choice of neighbors. -/
def matchingNumber (adj : L → Finset R) : ℕ :=
  ((Finset.univ : Finset (Finset L)).filter fun S => Nonempty (hallMatchingsOn adj S)).sup Finset.card

omit [DecidableEq L] in
theorem leftDeficit_le_maxLeftDeficit (adj : L → Finset R) (U : Finset L) :
    leftDeficit adj U ≤ maxLeftDeficit adj := Finset.le_sup (Finset.mem_univ U)

omit [DecidableEq L] [DecidableEq R] in
theorem card_le_matchingNumber {adj : L → Finset R} {S : Finset L}
    (hmatch : Nonempty (hallMatchingsOn adj S)) : S.card ≤ matchingNumber adj := by
  unfold matchingNumber
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hmatch⟩)

private theorem maxLeftDeficit_le_card_sub_of_matching {adj : L → Finset R} {S : Finset L}
    (hmatch : Nonempty (hallMatchingsOn adj S)) : maxLeftDeficit adj ≤ Fintype.card L - S.card := by
  unfold maxLeftDeficit
  refine Finset.sup_le fun U _ => (leftDeficit_le_unmatched hmatch U).trans ?_
  have hs : U \ S ⊆ Finset.univ \ S := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] using
    Finset.card_le_card hs

/-- Padding each neighborhood by the same dummy vertices lets Mathlib's Hall theorem construct
an optimal partial matching. -/
private theorem exists_matchable_card_ge_card_sub_deficit (adj : L → Finset R) :
    ∃ S : Finset L, Nonempty (hallMatchingsOn adj S) ∧ Fintype.card L - maxLeftDeficit adj ≤ S.card := by
  let d := maxLeftDeficit adj
  let padded (x : L) : Finset (R ⊕ Fin d) := (adj x).disjSum Finset.univ
  have hall (U : Finset L) : U.card ≤ (U.biUnion padded).card := by
    rcases U.eq_empty_or_nonempty with hU | ⟨x, hx⟩
    · simp [hU]
    have he : U.biUnion padded = (neighbors adj U).disjSum (Finset.univ : Finset (Fin d)) := by
      ext y
      cases y with
      | inl y => simp [padded, neighbors]
      | inr y =>
        simp [padded, Finset.mem_biUnion]
        exact ⟨x, hx⟩
    rw [he, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    have hd : U.card - (neighbors adj U).card ≤ d := leftDeficit_le_maxLeftDeficit adj U
    omega
  obtain ⟨f, hf, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' padded).mp hall
  let S : Finset L := Finset.univ.filter fun x => ∃ y : R, f x = Sum.inl y
  have hr (x : S) : ∃ y : R, f x.val = Sum.inl y := (Finset.mem_filter.mp x.prop).2
  let g (x : S) : R := (hr x).choose
  have hg (x : S) : f x.val = Sum.inl (g x) := (hr x).choose_spec
  have hmatch : Nonempty (hallMatchingsOn adj S) := by
    refine ⟨⟨g, ?_, ?_⟩⟩
    · intro x y hh
      exact Subtype.ext (hf ((hg x).trans ((congrArg Sum.inl hh).trans (hg y).symm)))
    · intro x
      have h := hfmem x.val
      rw [hg x] at h
      simpa [padded] using h
  have hleftover (x : ↑(Finset.univ \ S)) : ∃ y : Fin d, f x.val = Sum.inr y := by
    cases hx : f x.val with
    | inl y =>
      exact ((Finset.mem_sdiff.mp x.prop).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hx⟩)).elim
    | inr y => exact ⟨y, rfl⟩
  let dummy (x : ↑(Finset.univ \ S)) : Fin d := (hleftover x).choose
  have hdummy : Injective dummy := by
    intro x y hh
    exact Subtype.ext (hf ((hleftover x).choose_spec.trans
      ((congrArg Sum.inr hh).trans (hleftover y).choose_spec.symm)))
  have hc : (Finset.univ \ S).card ≤ d := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective dummy hdummy
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hc
  exact ⟨S, hmatch, by omega⟩

/-- The maximum matching size is the size of the left part minus its largest deficiency.

Math Workspace anchor: h-241860952fba1244 -/
theorem matchingNumber_eq_card_sub_maxLeftDeficit (adj : L → Finset R) :
    matchingNumber adj = Fintype.card L - maxLeftDeficit adj := by
  apply le_antisymm
  · unfold matchingNumber
    refine Finset.sup_le fun S hS => ?_
    have h := maxLeftDeficit_le_card_sub_of_matching (Finset.mem_filter.mp hS).2
    have hs := Finset.card_le_univ S
    omega
  · obtain ⟨S, hm, hS⟩ := exists_matchable_card_ge_card_sub_deficit adj
    exact hS.trans (card_le_matchingNumber hm)

theorem exists_matching_with_matchingNumber (adj : L → Finset R) :
    ∃ S : Finset L, Nonempty (hallMatchingsOn adj S) ∧ S.card = matchingNumber adj := by
  obtain ⟨S, hm, hS⟩ := exists_matchable_card_ge_card_sub_deficit adj
  exact ⟨S, hm, le_antisymm (card_le_matchingNumber hm)
    (by simpa only [matchingNumber_eq_card_sub_maxLeftDeficit] using hS)⟩

omit [DecidableEq L] in
private theorem exists_deficit_witness (adj : L → Finset R) :
    ∃ U : Finset L, (neighbors adj U).card ≤ U.card ∧ leftDeficit adj U = maxLeftDeficit adj := by
  by_cases hz : maxLeftDeficit adj = 0
  · exact ⟨∅, by simp [neighbors], by simp [leftDeficit, neighbors, hz]⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset L)) (leftDeficit adj)
    ⟨∅, Finset.mem_univ _⟩
  have he : leftDeficit adj U = maxLeftDeficit adj :=
    le_antisymm (leftDeficit_le_maxLeftDeficit adj U) (Finset.sup_le hmax)
  refine ⟨U, ?_, he⟩
  unfold leftDeficit at he
  omega

omit [DecidableEq L] in
/-- The natural-valued maximum equals the maximum of the signed cardinality differences. -/
theorem maxLeftDeficit_is_signed_max (adj : L → Finset R) :
    (∀ U : Finset L, (U.card : ℤ) - (neighbors adj U).card ≤ (maxLeftDeficit adj : ℤ)) ∧
      ∃ U : Finset L, (U.card : ℤ) - (neighbors adj U).card = (maxLeftDeficit adj : ℤ) := by
  constructor
  · intro U
    have h := leftDeficit_le_maxLeftDeficit adj U
    unfold leftDeficit at h
    omega
  · obtain ⟨U, hu, he⟩ := exists_deficit_witness adj
    refine ⟨U, ?_⟩
    unfold leftDeficit at he
    omega

/-- A pair of subsets covers all edges if it contains at least one endpoint of each edge. -/
def IsVertexCover (adj : L → Finset R) (X : Finset L) (Y : Finset R) : Prop :=
  ∀ x y, y ∈ adj x → x ∈ X ∨ y ∈ Y

theorem neighbor_cover (adj : L → Finset R) (U : Finset L) :
    IsVertexCover adj (Finset.univ \ U) (neighbors adj U) := by
  intro x y hy
  by_cases hx : x ∈ U
  · exact Or.inr (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)

theorem matchingNumber_le_card_of_cover {adj : L → Finset R} {X : Finset L} {Y : Finset R}
    (hcover : IsVertexCover adj X Y) : matchingNumber adj ≤ X.card + Y.card := by
  let U := Finset.univ \ X
  have hY : neighbors adj U ⊆ Y := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hy
    exact (hcover x y hxy).resolve_left (Finset.mem_sdiff.mp hx).2
  have hcard := Finset.card_le_card hY
  have hDU := leftDeficit_le_maxLeftDeficit adj U
  have hU : U.card = Fintype.card L - X.card := by simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ X)]
  have hX := Finset.card_le_univ X
  rw [matchingNumber_eq_card_sub_maxLeftDeficit]
  unfold leftDeficit at hDU
  omega

/-- A subset attaining the maximum deficiency gives a vertex cover of minimum size.

Math Workspace anchor: h-872938032f68aefc -/
theorem exists_minimum_neighbor_cover (adj : L → Finset R) :
    ∃ U : Finset L, IsVertexCover adj (Finset.univ \ U) (neighbors adj U) ∧
      (Finset.univ \ U).card + (neighbors adj U).card = matchingNumber adj := by
  obtain ⟨U, hU, he⟩ := exists_deficit_witness adj
  refine ⟨U, neighbor_cover adj U, ?_⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
    matchingNumber_eq_card_sub_maxLeftDeficit]
  have hcard := Finset.card_le_univ U
  unfold leftDeficit at he
  omega

omit [DecidableEq L] in
/-- Count the edges between `U` and its neighbors using left and right degree bounds. -/
theorem card_mul_le_neighbor_card_mul_of_degree_bounds (adj : L → Finset R) (d : ℕ)
    (hleft : ∀ x, d ≤ (adj x).card)
    (hright : ∀ y, ((Finset.univ : Finset L).filter (fun x => y ∈ adj x)).card ≤ d)
    (U : Finset L) : U.card * d ≤ (neighbors adj U).card * d := by
  let edge (x : L) (y : R) := y ∈ adj x
  refine Finset.card_mul_le_card_mul edge (s := U) (t := neighbors adj U) ?_ ?_
  · intro x hx
    have he : (neighbors adj U).bipartiteAbove edge x = adj x := by
      ext y
      change y ∈ (neighbors adj U).filter (fun z => edge x z) ↔ y ∈ adj x
      rw [Finset.mem_filter]
      exact ⟨And.right, fun hy => ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, hy⟩⟩
    rw [he]
    exact hleft x
  · intro y _
    refine (Finset.card_le_card (t := (Finset.univ : Finset L).filter (fun x => y ∈ adj x)) ?_).trans (hright y)
    intro x hx
    change x ∈ U.filter (fun z => edge z y) at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩

omit [DecidableEq L] in
/-- Positive lower left degrees and upper right degrees with the same bound imply a full matching.

Math Workspace anchor: h-57c278dcf9e3be55 -/
theorem exists_full_matching_of_degree_bounds (adj : L → Finset R) {d : ℕ} (hd : 0 < d)
    (hleft : ∀ x, d ≤ (adj x).card)
    (hright : ∀ y, ((Finset.univ : Finset L).filter (fun x => y ∈ adj x)).card ≤ d) :
    ∃ f : L → R, Injective f ∧ ∀ x, f x ∈ adj x := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp
  intro U
  exact Nat.le_of_mul_le_mul_right (card_mul_le_neighbor_card_mul_of_degree_bounds adj d hleft hright U) hd

end

end MathLibrary.NetworkFlow.Bipartite
