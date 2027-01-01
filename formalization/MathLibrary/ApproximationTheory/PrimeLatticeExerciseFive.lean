import MathLibrary.ApproximationTheory.PrimeLatticeFractionalCertificate

namespace MathLibrary.ApproximationTheory.PrimeLatticeExerciseFive
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalRepeat
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalTail
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalCertificate
open scoped Classical BigOperators
noncomputable section

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_other_coords_nonneg {d : ℕ} {s : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (j : Fin d) :
    0≤∏ i∈Finset.univ \ {j},(1+2*(riemannZeta ((2*s i:ℝ):ℂ)).re) := by
  apply Finset.prod_nonneg
  intro i _
  rw [←l_factorInv_tsum (hs i)]
  exact tsum_nonneg (fun m=>inv_nonneg.mpr (l_factor_nonneg (s i) m))

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_coordinate_tail {s : ℝ} (hs : 1/2<s) {K : ℕ} (hK : 1≤K) :
    (∑' k : ℤ,lFracCoordMask s K k)≤2*(K:ℝ)^(1-2*s)/(2*s-1) :=
  l_frac_coord_mask_tsum hs hK

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_full_tail {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {K : ℕ} (hK : 1≤K) : lFracFullTail s K≤lFracCertificateBound s K := by
  refine (l_frac_tail_union_sum hs K).trans ?_
  unfold lFracCertificateBound
  apply Finset.sum_le_sum
  intro j _
  rw [l_frac_coord_weight_sum hs j K]
  exact mul_le_mul_of_nonneg_right (l_ex80_5_coordinate_tail (hs j) hK)
    (l_ex80_5_other_coords_nonneg hs j)

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_bound_nonneg {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {K : ℕ} (hK : 1≤K) : 0≤lFracCertificateBound s K := by
  have h : 0≤lFracFullTail s K := by
    unfold lFracFullTail
    exact tsum_nonneg (fun k=>inv_nonneg.mpr (l_weight_pos s k.val).le)
  exact h.trans (l_ex80_5_full_tail hs hK)

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_square_interval {d N : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) {K : ℕ} (hK : 1≤K) :
    lFracFiniteMass s N z K≤lEDet s N z θ^2 ∧
      lEDet s N z θ^2≤lFracFiniteMass s N z K+lFracCertificateBound s K :=
  l_frac_certificate_squared_error hd hs hN z θ hK

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_strict_squared_order {d N : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hN : 0<N)
    (z₁ z₂ : lFrequency d) (θ₁ θ₂ : lTorus d) {K : ℕ} (hK : 1≤K)
    (hgap : lFracCertificateBound s K < lFracFiniteMass s N z₁ K-lFracFiniteMass s N z₂ K) :
    lEDet s N z₂ θ₂^2<lEDet s N z₁ θ₁^2 := by
  have h1 := (l_ex80_5_square_interval hd hs hN z₁ θ₁ hK).1
  have h2 := (l_ex80_5_square_interval hd hs hN z₂ θ₂ hK).2
  linarith

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_strict_order {d N : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hN : 0<N)
    (z₁ z₂ : lFrequency d) (θ₁ θ₂ : lTorus d) {K : ℕ} (hK : 1≤K)
    (hgap : lFracCertificateBound s K < lFracFiniteMass s N z₁ K-lFracFiniteMass s N z₂ K) :
    lEDet s N z₂ θ₂<lEDet s N z₁ θ₁ := by
  have hn (z : lFrequency d) (θ : lTorus d) : 0≤lEDet s N z θ := by
    rw [(l_det_exact_square hd hs hN z θ).1]
    exact Real.sqrt_nonneg _
  exact (sq_lt_sq₀ (hn z₂ θ₂) (hn z₁ θ₁)).1
    (l_ex80_5_strict_squared_order hd hs hN z₁ z₂ θ₁ θ₂ hK hgap)

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_interval_overlap {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (N : ℕ) (z₁ z₂ : lFrequency d) {K : ℕ} (hK : 1≤K)
    (hgap : |lFracFiniteMass s N z₁ K-lFracFiniteMass s N z₂ K|≤lFracCertificateBound s K) :
    ∃ x : ℝ, x∈Set.Icc (lFracFiniteMass s N z₁ K)
        (lFracFiniteMass s N z₁ K+lFracCertificateBound s K) ∧
      x∈Set.Icc (lFracFiniteMass s N z₂ K)
        (lFracFiniteMass s N z₂ K+lFracCertificateBound s K) := by
  have hD := l_ex80_5_bound_nonneg hs hK
  obtain ⟨ha,hb⟩:=abs_le.mp hgap
  refine ⟨max (lFracFiniteMass s N z₁ K) (lFracFiniteMass s N z₂ K),⟨le_max_left _ _,?_⟩,⟨le_max_right _ _,?_⟩⟩
  · exact max_le (by linarith) (by linarith)
  · exact max_le (by linarith) (by linarith)

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_kept_monotone {d : ℕ} (s : Fin d → ℝ)
    (N : ℕ) (z : lFrequency d) {K L : ℕ} (hKL : K≤L) :
    lFracFiniteMass s N z K≤lFracFiniteMass s N z L := by
  unfold lFracFiniteMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨ha,hb⟩:=(l_frac_finite_kept_mem N z k K).1 hk
    exact (l_frac_finite_kept_mem N z k L).2 ⟨ha,fun i=>(hb i).trans hKL⟩
  · intro k _ _
    exact inv_nonneg.mpr (l_weight_pos s k).le

/-- Math Workspace anchor: h-4b56eca3d877a292 -/
theorem l_ex80_5_tail_antitone {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {K L : ℕ} (hK : 1≤K) (hKL : K≤L) : lFracCertificateBound s L≤lFracCertificateBound s K := by
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have hle : (K:ℝ)≤L := by exact_mod_cast hKL
  unfold lFracCertificateBound
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (l_ex80_5_other_coords_nonneg hs j)
  apply div_le_div_of_nonneg_right _ (by linarith [hs j])
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hK0 hle (by linarith [hs j] : 1-2*s j≤0)) (by norm_num)

end
end MathLibrary.ApproximationTheory.PrimeLatticeExerciseFive
