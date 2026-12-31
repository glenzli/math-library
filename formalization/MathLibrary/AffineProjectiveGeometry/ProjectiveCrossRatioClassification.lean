import MathLibrary.AffineProjectiveGeometry.ProjectiveNormalization

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioClassification

open ProjectiveCrossRatio ProjectiveNormalization

noncomputable section

/-- Normalizing the first three points sends the fourth to the finite point with coordinate equal to the cross ratio. -/
theorem normalization_crossRatio {A B C D : Point} (h : TripleDistinct A B C) (h₄ : FourDistinct A B C D) :
    transform (normalizationMatrix A B C h) D = finite (crossRatio A B C D h₄) := by
  obtain ⟨hn, hval⟩ := normalization_formula h A.rep_nonzero B.rep_nonzero C.rep_nonzero D.rep_nonzero
    (Projectivization.mk_rep A) (Projectivization.mk_rep B) (Projectivization.mk_rep C)
  rw [Projectivization.mk_rep] at hval
  have hden : (![bracket A.rep C.rep * bracket B.rep D.rep, bracket B.rep C.rep * bracket A.rep D.rep] : Coordinates) 1 ≠ 0 := by
    change bracket B.rep C.rep * bracket A.rep D.rep ≠ 0
    rw [mul_comm]
    exact crossRatio_denominator_ne_zero h₄
  rw [hval, mk_eq_finite hn hden]
  congr 1
  exact congrArg (fun x : ℝ => bracket A.rep C.rep * bracket B.rep D.rep / x)
    (mul_comm (bracket B.rep C.rep) (bracket A.rep D.rep))

/-- A cross ratio of four distinct points differs from both zero and one. -/
theorem crossRatio_ne_zero_one {A B C D : Point} (h₄ : FourDistinct A B C D) :
    crossRatio A B C D h₄ ≠ 0 ∧ crossRatio A B C D h₄ ≠ 1 := by
  let h : TripleDistinct A B C := ⟨h₄.1, h₄.2.1, h₄.2.2.2.1⟩
  let M := normalizationMatrix A B C h
  have hn : transform M D = finite (crossRatio A B C D h₄) := normalization_crossRatio h h₄
  have hs := normalization_standard h
  refine ⟨fun hzero => h₄.2.2.2.2.1 (transform_injective M ?_),
    fun hone => h₄.2.2.2.2.2 (transform_injective M ?_)⟩
  · rw [hn, hzero]
    exact hs.2.1
  · rw [hn, hone]
    exact hs.2.2

private theorem distinct_with_fourth {A B C D : Point} (h : TripleDistinct A B C)
    (hD : D ≠ A ∧ D ≠ B ∧ D ≠ C) : FourDistinct A B C D :=
  ⟨h.1, h.2.1, hD.1.symm, h.2.2, hD.2.1.symm, hD.2.2.symm⟩

/-- Math Workspace anchor: h-d4230634249ca3ab. Cross ratio identifies the complement of the triple with `ℝ \ {0,1}`. -/
def crossRatioEquiv (A B C : Point) (h : TripleDistinct A B C) :
    {D : Point // D ≠ A ∧ D ≠ B ∧ D ≠ C} ≃ {r : ℝ // r ≠ 0 ∧ r ≠ 1} := by
  let M := normalizationMatrix A B C h
  have hstd := normalization_standard h
  refine Equiv.ofBijective
    (fun D => ⟨crossRatio A B C D.val (distinct_with_fourth h D.property), crossRatio_ne_zero_one _⟩) ⟨?_, ?_⟩
  · intro D E hDE
    apply Subtype.ext
    apply transform_injective M
    change transform (normalizationMatrix A B C h) D.val = transform (normalizationMatrix A B C h) E.val
    rw [normalization_crossRatio h (distinct_with_fourth h D.property),
      normalization_crossRatio h (distinct_with_fourth h E.property)]
    exact congrArg finite (congrArg Subtype.val hDE)
  · rintro ⟨r, hr₀, hr₁⟩
    let D := transform M⁻¹ (finite r)
    have hD : transform M D = finite r := by
      change transform M (transform M⁻¹ (finite r)) = finite r
      rw [← transform_mul, mul_inv_cancel, transform_one]
    have hn : D ≠ A ∧ D ≠ B ∧ D ≠ C := by
      refine ⟨fun he => finite_ne_infinity r ?_, fun he => hr₀ ?_, fun he => hr₁ ?_⟩
      · exact hD.symm.trans ((congrArg (transform M) he).trans hstd.1)
      · exact (finite_eq_finite_iff r 0).mp (hD.symm.trans ((congrArg (transform M) he).trans hstd.2.1))
      · exact (finite_eq_finite_iff r 1).mp (hD.symm.trans ((congrArg (transform M) he).trans hstd.2.2))
    exact ⟨⟨D, hn⟩, Subtype.ext ((finite_eq_finite_iff _ r).mp
      ((normalization_crossRatio h (distinct_with_fourth h hn)).symm.trans hD))⟩

@[simp] theorem crossRatioEquiv_apply_val (A B C : Point) (h : TripleDistinct A B C)
    (D : {D : Point // D ≠ A ∧ D ≠ B ∧ D ≠ C}) :
    (crossRatioEquiv A B C h D).val = crossRatio A B C D.val (distinct_with_fourth h D.property) := rfl

/-- A projective map that sends one ordered quadruple to another preserves the cross ratio. -/
theorem crossRatio_eq_of_correspondence {A B C D E F G H : Point} (h₁ : FourDistinct A B C D)
    (h₂ : FourDistinct E F G H) (M : ProjectiveMatrix) (hA : transform M A = E) (hB : transform M B = F)
    (hC : transform M C = G) (hD : transform M D = H) : crossRatio A B C D h₁ = crossRatio E F G H h₂ := by
  simpa only [hA, hB, hC, hD] using (crossRatio_transform h₁ M).symm

/-- A projective correspondence between ordered quadruples exists exactly when their cross ratios agree.
The point map is then unique. -/
theorem exists_unique_correspondence_iff {A B C D E F G H : Point} (h₁ : FourDistinct A B C D)
    (h₂ : FourDistinct E F G H) :
    (∃! T : Point → Point, (∃ M : ProjectiveMatrix, T = transform M) ∧ T A = E ∧ T B = F ∧ T C = G ∧ T D = H) ↔
      crossRatio A B C D h₁ = crossRatio E F G H h₂ := by
  constructor
  · rintro ⟨_, ⟨⟨M, rfl⟩, hA, hB, hC, hD⟩, _⟩
    exact crossRatio_eq_of_correspondence h₁ h₂ M hA hB hC hD
  · intro heq
    let ht₁ : TripleDistinct A B C := ⟨h₁.1, h₁.2.1, h₁.2.2.2.1⟩
    let ht₂ : TripleDistinct E F G := ⟨h₂.1, h₂.2.1, h₂.2.2.2.1⟩
    let N₁ := normalizationMatrix A B C ht₁
    let N₂ := normalizationMatrix E F G ht₂
    let M := N₂⁻¹ * N₁
    have s₁ := normalization_standard ht₁
    have s₂ := normalization_standard ht₂
    have transport {P Q : Point} (he : transform N₁ P = transform N₂ Q) : transform M P = Q := by
      change transform (N₂⁻¹ * N₁) P = Q
      rw [transform_mul, he, transform_inv_left]
    have hA := transport (s₁.1.trans s₂.1.symm)
    have hB := transport (s₁.2.1.trans s₂.2.1.symm)
    have hC := transport (s₁.2.2.trans s₂.2.2.symm)
    have hD := transport ((normalization_crossRatio ht₁ h₁).trans
      ((congrArg finite heq).trans (normalization_crossRatio ht₂ h₂).symm))
    refine ⟨transform M, ⟨⟨M, rfl⟩, hA, hB, hC, hD⟩, ?_⟩
    rintro _ ⟨⟨N, rfl⟩, hN_A, hN_B, hN_C, _⟩
    have hstdN : transform (N₂ * N) A = infinity ∧ transform (N₂ * N) B = finite 0 ∧ transform (N₂ * N) C = finite 1 := by
      simp only [transform_mul, hN_A, hN_B, hN_C]
      exact s₂
    have hstdM : transform (N₂ * M) A = infinity ∧ transform (N₂ * M) B = finite 0 ∧ transform (N₂ * M) C = finite 1 := by
      simp only [transform_mul, hA, hB, hC]
      exact s₂
    have hNM := transforms_eq_of_same_standard (N₂ * N) (N₂ * M) hstdN hstdM
    funext P
    apply transform_injective N₂
    simpa only [transform_mul] using congrFun hNM P

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCrossRatioClassification
