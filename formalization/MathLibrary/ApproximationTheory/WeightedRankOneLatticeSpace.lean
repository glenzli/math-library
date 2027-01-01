import MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators Classical Topology ENNReal
noncomputable section

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
def lWeightedInvFactor (s γ : ℝ) (k : ℤ) : ℝ :=
  if k=0 then 1 else γ*|(k:ℝ)|^(-(2*s))

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_inv_zero (s γ : ℝ) : lWeightedInvFactor s γ 0=1 := by
  simp [lWeightedInvFactor]

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_inv_nonzero (s γ : ℝ) {k : ℤ} (hk : k≠0) :
    lWeightedInvFactor s γ k=γ*|(k:ℝ)|^(-(2*s)) := by
  rw [lWeightedInvFactor,if_neg hk]

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_inv_pos (s : ℝ) {γ : ℝ} (hg : 0<γ) (k : ℤ) :
    0<lWeightedInvFactor s γ k := by
  by_cases hk : k=0
  · subst k
    rw [l_weighted_inv_zero]
    norm_num
  · rw [l_weighted_inv_nonzero s γ hk]
    exact mul_pos hg (Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast hk)) _)

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_inv_decompose (s γ : ℝ) (k : ℤ) :
    lWeightedInvFactor s γ k=γ*lFactorInv s k+(if k=0 then 1-γ else 0) := by
  by_cases hk : k=0
  · subst k
    rw [l_weighted_inv_zero,l_factorInv_zero,if_pos rfl,mul_one]
    ring
  · rw [l_weighted_inv_nonzero s γ hk,l_factorInv_nonzero s hk,if_neg hk,add_zero]

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_inv_factor_sum {s : ℝ} (hs : 1/2<s) (γ : ℝ) :
    Summable (lWeightedInvFactor s γ) ∧
      (∑' k : ℤ,lWeightedInvFactor s γ k)=1+2*γ*(riemannZeta ((2*s:ℝ):ℂ)).re := by
  have H1 := (l_factorInv_summable hs).mul_left γ
  have H2 := hasSum_ite_eq (0:ℤ) (1-γ)
  refine ⟨(H1.add H2.summable).congr (fun k=>(l_weighted_inv_decompose s γ k).symm),?_⟩
  calc
    _ = ∑' k : ℤ,(γ*lFactorInv s k+(if k=0 then 1-γ else 0)) := tsum_congr (l_weighted_inv_decompose s γ)
    _ = (∑' k : ℤ,γ*lFactorInv s k)+(∑' k : ℤ,if k=0 then 1-γ else 0) := H1.tsum_add H2.summable
    _ = _ := by rw [tsum_mul_left,l_factorInv_tsum hs,H2.tsum_eq]; ring

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
def lWeightedInvWeight {d : ℕ} (s γ : Fin d → ℝ) (k : lFrequency d) : ℝ :=
  ∏ i,lWeightedInvFactor (s i) (γ i) (k i)

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_product_pos {d : ℕ} (s : Fin d → ℝ) {γ : Fin d → ℝ}
    (hg : ∀ i,0<γ i) (k : lFrequency d) : 0<lWeightedInvWeight s γ k := by
  unfold lWeightedInvWeight
  exact Finset.prod_pos (fun i _=>l_weighted_inv_pos (s i) (hg i) (k i))

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_product_zero {d : ℕ} (s γ : Fin d → ℝ) :
    lWeightedInvWeight s γ 0=1 := by
  simp [lWeightedInvWeight,l_weighted_inv_zero]

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_product_sum {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) :
    Summable (lWeightedInvWeight s γ) ∧
      (∑' k : lFrequency d,lWeightedInvWeight s γ k)=
        ∏ i,(1+2*γ i*(riemannZeta ((2*s i:ℝ):ℂ)).re) := by
  obtain ⟨h,H⟩:=l_finite_product_sum d (fun i=>lWeightedInvFactor (s i) (γ i))
    (fun i m=>(l_weighted_inv_pos (s i) (hg i) m).le)
    (fun i=>(l_weighted_inv_factor_sum (hs i) (γ i)).1)
  refine ⟨h,?_⟩
  exact H.trans (Finset.prod_congr rfl (fun i _=>(l_weighted_inv_factor_sum (hs i) (γ i)).2))

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
def lWeightedNormSq {d : ℕ} (s γ : Fin d → ℝ) (c : lFrequency d → ℂ) : ℝ :=
  ∑' k,‖c k‖^2/lWeightedInvWeight s γ k

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_cauchy_term {d : ℕ} (s : Fin d → ℝ) {γ : Fin d → ℝ}
    (hg : ∀ i,0<γ i) (c : lFrequency d → ℂ) (k : lFrequency d) :
    Real.sqrt (‖c k‖^2/lWeightedInvWeight s γ k)*Real.sqrt (lWeightedInvWeight s γ k)=‖c k‖ := by
  have hp := l_weighted_product_pos s hg k
  rw [←Real.sqrt_mul (div_nonneg (sq_nonneg ‖c k‖) hp.le),
    div_mul_cancel₀ _ hp.ne',Real.sqrt_sq (norm_nonneg _)]

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_absolute_coeff {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k=>‖c k‖^2/lWeightedInvWeight s γ k)) :
    Summable (fun k=>‖c k‖) ∧
      (∑' k,‖c k‖)≤Real.sqrt (lWeightedNormSq s γ c)*
        Real.sqrt (∑' k,lWeightedInvWeight s γ k) := by
  have hi := (l_weighted_product_sum hs hg).1
  have ha (k : lFrequency d) : 0≤‖c k‖^2/lWeightedInvWeight s γ k :=
    div_nonneg (sq_nonneg _) (l_weighted_product_pos s hg k).le
  have hb (k : lFrequency d) : 0≤lWeightedInvWeight s γ k := (l_weighted_product_pos s hg k).le
  have hbound (J : Finset (lFrequency d)) : ∑ k∈J,‖c k‖ ≤
      Real.sqrt (lWeightedNormSq s γ c)*Real.sqrt (∑' k,lWeightedInvWeight s γ k) := by
    calc
      _ = ∑ k∈J,Real.sqrt (‖c k‖^2/lWeightedInvWeight s γ k)*Real.sqrt (lWeightedInvWeight s γ k) :=
        Finset.sum_congr rfl (fun k _=>(l_weighted_cauchy_term s hg c k).symm)
      _ ≤ Real.sqrt (∑ k∈J,‖c k‖^2/lWeightedInvWeight s γ k)*
          Real.sqrt (∑ k∈J,lWeightedInvWeight s γ k) := Real.sum_sqrt_mul_sqrt_le J ha hb
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (hc.sum_le_tsum J (fun k _=>ha k)))
        (Real.sqrt_le_sqrt (hi.sum_le_tsum J (fun k _=>hb k))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have H := summable_of_sum_le (fun k=>norm_nonneg (c k)) hbound
  exact ⟨H,H.tsum_le_of_sum_le hbound⟩

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_unweighted_square {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k=>‖c k‖^2/lWeightedInvWeight s γ k)) :
    Summable (fun k=>‖c k‖^2) := by
  let W := ∑' k,lWeightedInvWeight s γ k
  have hi := (l_weighted_product_sum hs hg).1
  apply (hc.mul_left W).of_nonneg_of_le (fun k=>sq_nonneg _) _
  intro k
  have hp := l_weighted_product_pos s hg k
  have hW : lWeightedInvWeight s γ k≤W := by
    simpa only [Finset.sum_singleton] using hi.sum_le_tsum {k}
      (fun j _=>(l_weighted_product_pos s hg j).le)
  have hmul := mul_le_mul_of_nonneg_right hW (div_nonneg (sq_nonneg ‖c k‖) hp.le)
  have he : lWeightedInvWeight s γ k*(‖c k‖^2/lWeightedInvWeight s γ k)=‖c k‖^2 := by field_simp [hp.ne']
  rw [he] at hmul
  exact hmul

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_series_hasSum {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k=>‖c k‖^2/lWeightedInvWeight s γ k)) :
    Summable (fun k=>‖c k • mFourier k‖) ∧
      HasSum (fun k=>c k • mFourier k) (lSeries c) := by
  have h := (l_weighted_absolute_coeff hs hg hc).1
  exact ⟨l_series_absolute h,l_series_hasSum h⟩

/-- Math Workspace anchor: h-1dea04c900bc9a57 -/
theorem l_weighted_series_fourier {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k=>‖c k‖^2/lWeightedInvWeight s γ k)) (k : lFrequency d) :
    mFourierCoeff (lSeries c) k=c k := by
  have hsq := l_weighted_unweighted_square hs hg hc
  let y : lLp d := ⟨c,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hsq)⟩
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  let F : Lp ℂ 2 (lMeasure d) := ContinuousMap.toLp 2 (lMeasure d) ℂ (lSeries c)
  let B := mFourierBasis (d := Fin d)
  have h1 : HasSum (fun i=>c i • mFourierLp 2 i) F := by
    simpa only [map_smul] using
      (ContinuousMap.toLp 2 (lMeasure d) ℂ).hasSum (l_weighted_series_hasSum hs hg hc).2
  have h2 : HasSum (fun i=>c i • mFourierLp 2 i) (B.repr.symm y) := by
    simpa only [B,coe_mFourierBasis] using B.hasSum_repr_symm y
  have hF : F=B.repr.symm y := h1.unique h2
  rw [←mFourierCoeff_toLp,←mFourierBasis_repr]
  change B.repr F k=c k
  rw [hF,B.repr.apply_symm_apply]

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
