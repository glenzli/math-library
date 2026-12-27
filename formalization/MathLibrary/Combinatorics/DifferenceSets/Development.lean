import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Tactic.Abel

/-!
# Difference sets and their development

An ordered difference in a finite additive group is counted by a pair in a finite subset.
Developing that subset means taking its translates under Mathlib's pointwise action.
-/

open scoped BigOperators Pointwise

namespace MathLibrary.Combinatorics.DifferenceSets

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of ordered pairs of points of `D` whose first entry minus the second is `t`. -/
def differenceCount (D : Finset G) (t : G) : ℕ :=
  ((D ×ˢ D).filter (fun p => p.1 - p.2 = t)).card

/-- A difference set of size `k` with common multiplicity `lam` for nonzero differences. -/
def IsDifferenceSet (D : Finset G) (k lam : ℕ) : Prop :=
  D.card = k ∧ ∀ t : G, t ≠ 0 → differenceCount D t = lam

private theorem mem_translate_iff (D : Finset G) (s x : G) :
    x ∈ s +ᵥ D ↔ x - s ∈ D := by
  rw [← Finset.neg_vadd_mem_iff]
  simp [vadd_eq_add, sub_eq_add_neg, add_comm]

/-- Projection to the first entry identifies ordered difference pairs with an intersection. -/
theorem difference_count_eq_card_inter (D : Finset G) (t : G) :
    differenceCount D t = (D ∩ (t +ᵥ D)).card := by
  unfold differenceCount
  refine Finset.card_bij' (fun p _ => p.1) (fun a _ => (a, a - t)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_inter, mem_translate_iff]
    exact ⟨hp.1.1, by simpa [← hp.2] using hp.1.2⟩
  · intro a ha
    simp only [Finset.mem_inter, mem_translate_iff] at ha
    simp [ha.1, ha.2]
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact Prod.ext rfl (by simp [← hp.2])
  · intro a _
    rfl

/-- Zero differences are precisely the diagonal pairs. -/
theorem difference_count_zero (D : Finset G) : differenceCount D 0 = D.card := by
  simpa using difference_count_eq_card_inter D 0

/-- Counting the off-diagonal pairs by their nonzero differences gives the parameter equation. -/
theorem parameters [Fintype G] {D : Finset G} {k lam : ℕ}
    (hD : IsDifferenceSet D k lam) :
    k * (k - 1) = lam * (Fintype.card G - 1) := by
  let nonzero : Finset G := Finset.univ.erase 0
  have fibers (t : G) (ht : t ∈ nonzero) :
      ((D.offDiag).filter (fun p => p.1 - p.2 = t)).card = lam := by
    have ht₀ := (Finset.mem_erase.mp ht).1
    have fiber_eq :
        (D.offDiag).filter (fun p => p.1 - p.2 = t) =
          (D ×ˢ D).filter (fun p => p.1 - p.2 = t) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
      constructor
      · rintro ⟨⟨hp₁, hp₂, _⟩, hd⟩
        exact ⟨⟨hp₁, hp₂⟩, hd⟩
      · rintro ⟨⟨hp₁, hp₂⟩, hd⟩
        exact ⟨⟨hp₁, hp₂, sub_ne_zero.mp (hd.symm ▸ ht₀)⟩, hd⟩
    rw [fiber_eq]
    exact hD.2 t ht₀
  have card_nonzero : nonzero.card = Fintype.card G - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ 0)
  calc
    k * (k - 1) = D.offDiag.card := by
      rw [Finset.offDiag_card, hD.1, Nat.mul_sub_left_distrib, Nat.mul_one]
    _ = ∑ t ∈ nonzero, ((D.offDiag).filter (fun p => p.1 - p.2 = t)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      exact Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2, Finset.mem_univ _⟩
    _ = nonzero.card * lam := Finset.sum_const_nat fibers
    _ = lam * (Fintype.card G - 1) := by rw [card_nonzero, mul_comm]

/-- A nonempty proper difference set has multiplicity strictly below its size. -/
theorem multiplicity_lt_size [Fintype G] {D : Finset G} {k lam : ℕ}
    (hD : IsDifferenceSet D k lam) (hk : 0 < k) (hproper : k < Fintype.card G) :
    lam < k := by
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_pos_left
    (show k - 1 < Fintype.card G - 1 by omega) hk
  rw [parameters hD] at hlt
  exact (not_lt_of_ge (Nat.mul_le_mul_right (Fintype.card G - 1) h)) hlt

/-- A nonzero period would give an ordered difference multiplicity of `k`. -/
theorem translate_injective {D : Finset G} {k lam : ℕ}
    (hD : IsDifferenceSet D k lam) (hlam : lam < k) :
    Function.Injective (fun s : G => s +ᵥ D) := by
  intro s t hst
  by_contra hne
  have period : (t - s) +ᵥ D = D := by
    calc
      (t - s) +ᵥ D = (-s) +ᵥ (t +ᵥ D) := by
        rw [vadd_vadd]
        congr 1
        abel
      _ = (-s) +ᵥ (s +ᵥ D) := congrArg (fun B : Finset G => (-s) +ᵥ B) hst.symm
      _ = D := by simp [vadd_vadd]
  have count := hD.2 (t - s) (sub_ne_zero.mpr (Ne.symm hne))
  rw [difference_count_eq_card_inter, period, Finset.inter_self, hD.1] at count
  exact (ne_of_lt hlam) count.symm

/-- Moving two translates together to the original coordinates counts their common points. -/
theorem block_intersection (D : Finset G) (s t : G) :
    ((s +ᵥ D) ∩ (t +ᵥ D)).card = differenceCount D (t - s) := by
  have hsum : s + (t - s) = t := by abel
  calc
    ((s +ᵥ D) ∩ (t +ᵥ D)).card = (s +ᵥ (D ∩ ((t - s) +ᵥ D))).card := by
      rw [Finset.vadd_finset_inter, vadd_vadd, hsum]
    _ = (D ∩ ((t - s) +ᵥ D)).card := Finset.card_vadd_finset _ _
    _ = differenceCount D (t - s) := (difference_count_eq_card_inter _ _).symm

variable [Fintype G]

/-- The actual family of translated subsets, with no multiplicity attached to a block. -/
def development (D : Finset G) : Finset (Finset G) :=
  Finset.univ.image (fun s : G => s +ᵥ D)

/-- Pointwise translation restricts to an action on the developed block family. -/
theorem vadd_mem_development {D B : Finset G} (hB : B ∈ development D) (s : G) :
    s +ᵥ B ∈ development D := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hB
  exact Finset.mem_image.mpr ⟨s + t, Finset.mem_univ _, (vadd_vadd s t D).symm⟩

/-- A simple symmetric design on `G` has as many distinct blocks as points, each of
size `k`, with exactly `lam` blocks through any distinct pair of points. -/
structure IsSimpleSymmetricDesign (blocks : Finset (Finset G)) (k lam : ℕ) : Prop where
  blocks_card : blocks.card = Fintype.card G
  block_size : ∀ B ∈ blocks, B.card = k
  size_lower_bound : 2 ≤ k
  size_proper : k < Fintype.card G
  pair_degree : ∀ x y : G, x ≠ y →
    (blocks.filter (fun B => x ∈ B ∧ y ∈ B)).card = lam

private theorem filtered_development_card (D : Finset G)
    (hinj : Function.Injective (fun s : G => s +ᵥ D))
    (p : Finset G → Prop) [DecidablePred p] :
    ((development D).filter p).card =
      (Finset.univ.filter (fun s : G => p (s +ᵥ D))).card := by
  rw [development, Finset.filter_image, Finset.card_image_of_injective _ hinj]

/-- The shifts through a point `x` are in bijection with `D` by `s ↦ x - s`. -/
theorem point_degree (D : Finset G)
    (hinj : Function.Injective (fun s : G => s +ᵥ D)) (x : G) :
    ((development D).filter (fun B => x ∈ B)).card = D.card := by
  rw [filtered_development_card D hinj]
  refine Finset.card_bij' (fun s _ => x - s) (fun d _ => x - d) ?_ ?_ ?_ ?_
  · intro s hs
    exact (mem_translate_iff D s x).mp (Finset.mem_filter.mp hs).2
  · intro d hd
    simp [mem_translate_iff, hd]
  · intro s _
    simp
  · intro d _
    simp

/-- The shifts through two points correspond to the first entries of their ordered difference
representations in `D`. Injectivity of translation passes the count to the actual blocks. -/
theorem point_pair_degree (D : Finset G)
    (hinj : Function.Injective (fun s : G => s +ᵥ D)) (x y : G) :
    ((development D).filter (fun B => x ∈ B ∧ y ∈ B)).card =
      differenceCount D (x - y) := by
  rw [filtered_development_card D hinj, difference_count_eq_card_inter]
  refine Finset.card_bij' (fun s _ => x - s) (fun a _ => x - a) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, mem_translate_iff] at hs
    rw [Finset.mem_inter, mem_translate_iff]
    rw [show x - s - (x - y) = y - s by abel]
    exact hs.2
  · intro a ha
    simp only [Finset.mem_inter, mem_translate_iff] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_translate_iff, sub_sub_cancel]
    rw [show y - (x - a) = a - (x - y) by abel]
    exact ha
  · intro s _
    simp
  · intro a _
    simp

/-- Development of a nontrivial difference set yields a simple symmetric design.
The theorem also gives the point degree, block intersections, and regularity of both actions. -/
theorem development_is_symmetric_design {D : Finset G} {k lam : ℕ}
    (hD : IsDifferenceSet D k lam) (hk : 2 ≤ k) (hproper : k < Fintype.card G) :
    IsSimpleSymmetricDesign (development D) k lam ∧
      (∀ x : G, ((development D).filter (fun B => x ∈ B)).card = k) ∧
      (∀ B ∈ development D, ∀ C ∈ development D, B ≠ C → (B ∩ C).card = lam) ∧
      (∀ x y : G, ∃! s : G, s + x = y) ∧
      (∀ B ∈ development D, ∀ C ∈ development D, ∃! s : G, s +ᵥ B = C) := by
  have hinj := translate_injective hD (multiplicity_lt_size hD (by omega) hproper)
  refine ⟨⟨?_, ?_, hk, hproper, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [development, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro B hB
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.card_vadd_finset, hD.1]
  · intro x y hxy
    exact (point_pair_degree D hinj x y).trans (hD.2 _ (sub_ne_zero.mpr hxy))
  · intro x
    exact (point_degree D hinj x).trans hD.1
  · intro B hB C hC hBC
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hC
    exact (block_intersection D s t).trans (hD.2 _ (sub_ne_zero.mpr
      (fun hts => hBC (by rw [hts]))))
  · intro x y
    exact ⟨y - x, sub_add_cancel _ _, fun s hs => (eq_sub_iff_add_eq).mpr hs⟩
  · intro B hB C hC
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨t - s, ?_, ?_⟩
    · change (t - s) +ᵥ (s +ᵥ D) = t +ᵥ D
      rw [vadd_vadd, sub_add_cancel]
    · intro z hz
      change z +ᵥ (s +ᵥ D) = t +ᵥ D at hz
      rw [vadd_vadd] at hz
      exact (eq_sub_iff_add_eq).mpr (hinj hz)

end MathLibrary.Combinatorics.DifferenceSets
