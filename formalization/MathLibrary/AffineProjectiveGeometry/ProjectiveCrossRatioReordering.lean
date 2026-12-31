import MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioClassification
import Mathlib.GroupTheory.Perm.Sign

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioReordering

open ProjectiveCrossRatio ProjectiveNormalization ProjectiveCrossRatioClassification

noncomputable section

/-- For an indexed ordered quadruple, injectivity says that its four points are pairwise distinct. -/
theorem injective_fourDistinct {P : Fin 4 → Point} (h : Function.Injective P) :
    FourDistinct (P 0) (P 1) (P 2) (P 3) :=
  ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩

/-- The cross ratio of the points in index order. -/
def orderedCrossRatio (P : Fin 4 → Point) (h : Function.Injective P) : ℝ :=
  crossRatio (P 0) (P 1) (P 2) (P 3) (injective_fourDistinct h)

/-- The cross ratio after applying a permutation to the four positions. -/
def reorderedCrossRatio (P : Fin 4 → Point) (h : Function.Injective P) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  orderedCrossRatio (P ∘ σ) (h.comp σ.injective)

private def standardQuadruple (r : ℝ) : Fin 4 → Point := ![infinity, finite 0, finite 1, finite r]

private theorem normalized_reorders (P : Fin 4 → Point) (hp : Function.Injective P) :
    ∃ hn : Function.Injective (standardQuadruple (orderedCrossRatio P hp)), ∀ σ : Equiv.Perm (Fin 4),
      reorderedCrossRatio P hp σ = reorderedCrossRatio (standardQuadruple (orderedCrossRatio P hp)) hn σ := by
  have ht : TripleDistinct (P 0) (P 1) (P 2) := ⟨hp.ne (by decide), hp.ne (by decide), hp.ne (by decide)⟩
  let M := normalizationMatrix (P 0) (P 1) (P 2) ht
  have hs := normalization_standard ht
  have hpStd : ∀ i, transform M (P i) = standardQuadruple (orderedCrossRatio P hp) i := by
    intro i
    fin_cases i
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
    · exact normalization_crossRatio ht (injective_fourDistinct hp)
  have hn : Function.Injective (standardQuadruple (orderedCrossRatio P hp)) := by
    intro i j h
    apply hp
    apply transform_injective M
    simpa only [hpStd] using h
  refine ⟨hn, fun σ => ?_⟩
  have he := (crossRatio_transform (injective_fourDistinct (hp.comp σ.injective)) M).symm
  simpa only [reorderedCrossRatio, orderedCrossRatio, Function.comp_apply, hpStd] using he

/-- The six single transpositions give the three formulas in the textbook table. -/
theorem reorderedCrossRatio_swaps (P : Fin 4 → Point) (hp : Function.Injective P) :
    let r := orderedCrossRatio P hp
    reorderedCrossRatio P hp (Equiv.swap 0 1) = 1 / r ∧
    reorderedCrossRatio P hp (Equiv.swap 2 3) = 1 / r ∧
    reorderedCrossRatio P hp (Equiv.swap 0 2) = r / (r - 1) ∧
    reorderedCrossRatio P hp (Equiv.swap 1 3) = r / (r - 1) ∧
    reorderedCrossRatio P hp (Equiv.swap 0 3) = 1 - r ∧
    reorderedCrossRatio P hp (Equiv.swap 1 2) = 1 - r := by
  obtain ⟨hn, he⟩ := normalized_reorders P hp
  let r := orderedCrossRatio P hp
  dsimp only
  simp only [he]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change crossRatio (finite 0) infinity (finite 1) (finite r)
      (injective_fourDistinct (hn.comp (Equiv.swap 0 1).injective)) = 1 / r
    rw [crossRatio_infinity_second]
    simp
  · change crossRatio infinity (finite 0) (finite r) (finite 1)
      (injective_fourDistinct (hn.comp (Equiv.swap 2 3).injective)) = 1 / r
    rw [crossRatio_infinity_first]
    simp
  · change crossRatio (finite 1) (finite 0) infinity (finite r)
      (injective_fourDistinct (hn.comp (Equiv.swap 0 2).injective)) = r / (r - 1)
    rw [crossRatio_infinity_third, zero_sub, ← neg_sub r 1, neg_div_neg_eq]
  · change crossRatio infinity (finite r) (finite 1) (finite 0)
      (injective_fourDistinct (hn.comp (Equiv.swap 1 3).injective)) = r / (r - 1)
    rw [crossRatio_infinity_first, sub_zero]
  · change crossRatio (finite r) (finite 0) (finite 1) infinity
      (injective_fourDistinct (hn.comp (Equiv.swap 0 3).injective)) = 1 - r
    rw [crossRatio_infinity_fourth, zero_sub, div_neg, div_one, neg_sub]
  · change crossRatio infinity (finite 1) (finite 0) (finite r)
      (injective_fourDistinct (hn.comp (Equiv.swap 1 2).injective)) = 1 - r
    rw [crossRatio_infinity_first, sub_zero, div_one]

/-- The six expressions that can occur under reordering; as a set they may coincide. -/
def sixCrossRatios (r : ℝ) : Set ℝ :=
  {x | x = r ∨ x = 1 / r ∨ x = 1 - r ∨ x = 1 / (1 - r) ∨ x = (r - 1) / r ∨ x = r / (r - 1)}

private theorem inverse_mem_six {r x : ℝ} (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) (hx : x ∈ sixCrossRatios r) :
    1 / x ∈ sixCrossRatios r := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr₁
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by simp [one_div])
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (by simp [one_div])))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by field_simp)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by field_simp)))))

private theorem one_sub_mem_six {r x : ℝ} (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) (hx : x ∈ sixCrossRatios r) :
    1 - x ∈ sixCrossRatios r := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr₁
  have hsub' : 1 - r ≠ 0 := sub_ne_zero.mpr hr₁.symm
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by field_simp)))))
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      field_simp
      ring)))))
  · exact Or.inr (Or.inl (by
      field_simp
      ring))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by
      field_simp
      ring))))

private theorem quotient_mem_six {r x : ℝ} (hr₀ : r ≠ 0) (hr₁ : r ≠ 1)
    (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (hx : x ∈ sixCrossRatios r) : x / (x - 1) ∈ sixCrossRatios r := by
  have hxsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx₁
  have hne : 1 - 1 / x ≠ 0 := by
    intro he
    have hm := (eq_div_iff hx₀).mp (sub_eq_zero.mp he)
    exact hx₁ (by linarith only [hm])
  have he : 1 / (1 - 1 / x) = x / (x - 1) := by field_simp
  rw [← he]
  exact inverse_mem_six hr₀ hr₁ (one_sub_mem_six hr₀ hr₁ (inverse_mem_six hr₀ hr₁ hx))

private theorem reordered_mem_six (P : Fin 4 → Point) (hp : Function.Injective P) (σ : Equiv.Perm (Fin 4)) :
    reorderedCrossRatio P hp σ ∈ sixCrossRatios (orderedCrossRatio P hp) := by
  obtain ⟨hr₀, hr₁⟩ := crossRatio_ne_zero_one (injective_fourDistinct hp)
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact Or.inl rfl
  | mul_swap τ i j hij ih =>
    let Q := P ∘ τ
    have hQ := hp.comp τ.injective
    obtain ⟨h₀, h₁⟩ := crossRatio_ne_zero_one (injective_fourDistinct hQ)
    have hs := reorderedCrossRatio_swaps Q hQ
    have hInv := inverse_mem_six hr₀ hr₁ ih
    have hSub := one_sub_mem_six hr₀ hr₁ ih
    have hQuot := quotient_mem_six hr₀ hr₁ h₀ h₁ ih
    change reorderedCrossRatio Q hQ (Equiv.swap i j) ∈ sixCrossRatios (orderedCrossRatio P hp)
    have h01 := hs.1.symm ▸ hInv
    have h23 := hs.2.1.symm ▸ hInv
    have h02 := hs.2.2.1.symm ▸ hQuot
    have h13 := hs.2.2.2.1.symm ▸ hQuot
    have h03 := hs.2.2.2.2.1.symm ▸ hSub
    have h12 := hs.2.2.2.2.2.symm ▸ hSub
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      first | exact h01 | exact h23 | exact h02 | exact h13 | exact h03 | exact h12

/-- Math Workspace anchor: h-0b0f2fa9424cc581. The range of all reorderings is the set of six expressions. -/
theorem reorderedCrossRatio_range (P : Fin 4 → Point) (hp : Function.Injective P) :
    Set.range (reorderedCrossRatio P hp) = sixCrossRatios (orderedCrossRatio P hp) := by
  ext x
  constructor
  · rintro ⟨σ, rfl⟩
    exact reordered_mem_six P hp σ
  · intro hx
    have hs := reorderedCrossRatio_swaps P hp
    have hr₀ : orderedCrossRatio P hp ≠ 0 := (crossRatio_ne_zero_one (injective_fourDistinct hp)).1
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨Equiv.swap 0 1, hs.1⟩
    · exact ⟨Equiv.swap 0 3, hs.2.2.2.2.1⟩
    · refine ⟨Equiv.swap 0 3 * Equiv.swap 0 1, ?_⟩
      change reorderedCrossRatio (P ∘ Equiv.swap 0 3) (hp.comp (Equiv.swap 0 3).injective) (Equiv.swap 0 1) = _
      rw [(reorderedCrossRatio_swaps _ _).1]
      change 1 / reorderedCrossRatio P hp (Equiv.swap 0 3) = _
      rw [hs.2.2.2.2.1]
    · refine ⟨Equiv.swap 0 1 * Equiv.swap 0 3, ?_⟩
      change reorderedCrossRatio (P ∘ Equiv.swap 0 1) (hp.comp (Equiv.swap 0 1).injective) (Equiv.swap 0 3) = _
      rw [(reorderedCrossRatio_swaps _ _).2.2.2.2.1]
      change 1 - reorderedCrossRatio P hp (Equiv.swap 0 1) = _
      rw [hs.1]
      field_simp [hr₀]
    · exact ⟨Equiv.swap 0 2, hs.2.2.1⟩

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioReordering
