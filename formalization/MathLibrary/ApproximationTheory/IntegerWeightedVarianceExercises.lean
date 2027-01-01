import MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveLimits

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceExercises
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVariance
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
open MathLibrary.ApproximationTheory.IntegerWeightedVariancePositive
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveSums
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveLimits
open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology ProbabilityTheory
noncomputable section

/-- Math Workspace anchor: h-7d130df406d5f64d -/
theorem i_ex78_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (L : ℕ)
    (f : (Fin d → ℝ) → ℝ) (ξ : (Fin d → ℝ) → Ω → ℝ) (σ : ℝ)
    (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hind : ∀ x ∈ iGrid w L, ∀ y ∈ iGrid w L, x≠y → IndepFun (ξ x) (ξ y) μ)
    (hv : ∀ x ∈ iGrid w L, variance (ξ x) μ=σ^2) :
    variance (iVarianceObserved w L f ξ) μ=σ^2*iS w L ∧
    (∀ j : Fin d → ℕ, (rHGrid j).card=∏ i,rHn (j i)) ∧
    (∀ j : Fin d → ℕ, iCost w j ≤ L → ∀ x ∈ rHGrid j,
      (iWeight w L x)^2=((1/2 : ℝ)^mLevel j)^2*(iCoeff w (L-iCost w j))^2) ∧
    iS w L=(∑ j ∈ iIndex w L, (∏ i,(1/2 : ℝ)^(2*j i)*(rHn (j i) : ℝ))*(iCoeff w (L-iCost w j))^2) ∧
    (∀ j : Fin d → ℕ, iCost w j=iLowCost w (iLowProj w j)+iMax w*mLevel (iHighProj w j)) ∧
    (∀ q : ℕ, (∑ v ∈ mExact (iMCount w) q, iSquareDensity v)=(1/2 : ℝ)^q*pB (iMCount w) q) ∧
    iS w L=∑ u ∈ iLowIndex w L, iLowDensity w u*
      (∑ q ∈ Finset.range (iHighBudget w L u+1), (1/2 : ℝ)^q*pB (iMCount w) q*
        (iCoeff w (L-iLowCost w u-iMax w*q))^2) :=
  ⟨i_observed_variance f σ hLp hind hv,r_HGrid_card,fun _ hj _ hx => i_square_cell hw L hj hx,
    i_S_index hw L,i_cost_group w,i_high_density_sum (iMCount w),i_S_grouped hw (i_max_pos hd hw) L⟩

/-- Math Workspace anchor: h-ebb1237cf1a79820 -/
theorem i_ex78_radius_choice {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i,0 < w i) :
    ∃ R : ℝ, 1 < R ∧ R < iRadius w ∧ iRadius w < R^2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |iCoeff w n| ≤ C*(R⁻¹)^n := by
  let R : ℝ := (1+iRadius w)/2
  have hb := i_radius_gt_one hd hw
  have hR : 1 < R := by dsimp [R]; linarith
  have hRb : R < iRadius w := by dsimp [R]; linarith
  have hBR : iRadius w < R^2 := by dsimp [R]; nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]
  exact ⟨R,hR,hRb,hBR,i_coeff_exp_bound hd hw hR hRb⟩

/-- Math Workspace anchor: h-ebb1237cf1a79820 -/
theorem i_ex78_2 {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i,0 < w i) (L : ℕ) :
    (∀ u : ↥(iLow w) → ℕ, ∀ t, t ∈ iResidIndex (iMax w) L (iLowCost w u) ↔
      iLowCost w u+t ≤ L ∧ iLowCost w u+t ≡ L [MOD iMax w]) ∧
    (∀ u : ↥(iLow w) → ℕ, ∀ t ∈ iResidIndex (iMax w) L (iLowCost w u),
      iLowCost w u+t+iMax w*iResidQ (iMax w) L (iLowCost w u) t=L) ∧
    (∀ u : ↥(iLow w) → ℕ, iLowCost w u ≤ L → ∀ q ≤ (L-iLowCost w u)/iMax w,
      iLowCost w u+iResidT (iMax w) L (iLowCost w u) q+iMax w*q=L ∧
      iResidT (iMax w) L (iLowCost w u) q ∈ iResidIndex (iMax w) L (iLowCost w u)) ∧
    (∀ u : ↥(iLow w) → ℕ, iResidE w u=(2 : ℝ)^((iLowCost w u : ℝ)/(iMax w : ℝ))*iLowDensity w u) ∧
    (∀ t, iResidF w t=(2 : ℝ)^((t : ℝ)/(iMax w : ℝ))*(iCoeff w t)^2) ∧
    (∀ i : ↥(iLow w), iResidCoordinate (iMax w) (w i) 0=1 ∧
      (∀ n>0, iResidCoordinate (iMax w) (w i) n=(1/2 : ℝ)*(2 : ℝ)^(-(1-(w i : ℝ)/(iMax w : ℝ))*(n : ℝ))) ∧
      Summable (iResidCoordinate (iMax w) (w i))) ∧
    (∀ u : ↥(iLow w) → ℕ, iResidE w u=∏ i : ↥(iLow w), iResidCoordinate (iMax w) (w i) (u i)) ∧
    (∃ R : ℝ, 1 < R ∧ R < iRadius w ∧ iRadius w < R^2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |iCoeff w n| ≤ C*(R⁻¹)^n) ∧
    Summable (iResidE w) ∧ Summable (iResidF w) ∧
    Summable (fun p : iResidPair w => iResidE w p.1*iResidF w p.2) ∧
    (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iS w L/(L : ℝ)^(iMCount w-1) =
      ∑ u ∈ iLowIndex w L, ∑ t ∈ iResidIndex (iMax w) L (iLowCost w u),
        iResidE w u*iResidF w t*(pB (iMCount w) (iResidQ (iMax w) L (iLowCost w u) t)/(L : ℝ)^(iMCount w-1)) := by
  have hM := i_max_pos hd hw
  exact ⟨fun u t => i_resid_mem (iMax w) L (iLowCost w u) t,
    fun _ _ ht => (i_resid_Q_spec hM ht).1,fun _ ha _ hq => i_resid_T_spec hM ha hq,fun _ => rfl,fun _ => rfl,
    fun i => ⟨i_resid_coord_zero _ _,fun _ hn => i_resid_coord_exact hn,i_resid_coord_summable hM (i_low_less_max w i)⟩,
    i_residual_E_product w,i_ex78_radius_choice hd hw,i_residual_E_summable hd hw,i_residual_F_summable hd hw,
    i_residual_EF_summable hd hw,i_scaled_S_residues hw hM L⟩

/-- Math Workspace anchor: h-5d1d8d2295b99524 -/
theorem i_ex78_q_bound {M L a t : ℕ} (hM : 0 < M) (ht : t ∈ iResidIndex M L a) :
    iResidQ M L a t ≤ L/M :=
  (i_resid_Q_spec hM ht).2.trans (Nat.div_le_div_right (Nat.sub_le L a))

/-- Math Workspace anchor: h-5d1d8d2295b99524 -/
theorem i_ex78_3 {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i,0 < w i) (hg : iGCD w=1) :
    (∀ r, NeBot (iResidAtTop (iMax w) r)) ∧
    (∀ r, ∀ u : ↥(iLow w) → ℕ, ∀ t : ℕ, iLowCost w u+t ≡ r [MOD iMax w] →
      (∀ᶠ L in iResidAtTop (iMax w) r, t ∈ iResidIndex (iMax w) L (iLowCost w u)) ∧
      Tendsto (fun L : ℕ => (iResidQ (iMax w) L (iLowCost w u) t : ℝ)/(L : ℝ))
        (iResidAtTop (iMax w) r) (𝓝 (1/(iMax w : ℝ)))) ∧
    (∀ r, ∀ u : ↥(iLow w) → ℕ, ∀ t : ℕ,
      Tendsto (fun L : ℕ => iResidQTerm (iMCount w) (iMax w) L (iLowCost w u) t)
        (iResidAtTop (iMax w) r)
        (𝓝 (if iLowCost w u+t ≡ r [MOD iMax w] then iResidK (iMCount w) (iMax w) else 0))) ∧
    (∀ L,∀ u : ↥(iLow w) → ℕ,∀ t ∈ iResidIndex (iMax w) L (iLowCost w u),
      iResidQ (iMax w) L (iLowCost w u) t ≤ L/iMax w) ∧
    (∀ L≥1,∀ p : iResidPair w, ‖iResidTerm w L p‖ ≤ iResidDom (iMCount w)*(iResidE w p.1*iResidF w p.2)) ∧
    iResidK (iMCount w) (iMax w) = (1/2 : ℝ)^(iMCount w)/
      (((iMCount w-1).factorial : ℝ)*(iMax w : ℝ)^(iMCount w-1)) ∧
    Nat.gcd (iMax w) ((iLow w).gcd w)=1 ∧
    (∀ r, ∃ u : ↥(iLow w) → ℕ, iLowCost w u ≡ r [MOD iMax w]) ∧
    (∀ r, Summable (iResidWeight w r) ∧ 0 < iResidC w r ∧
      iResidC w r = iResidK (iMCount w) (iMax w)*
        ∑' p : iResidPair w, if iLowCost w p.1+p.2 ≡ r [MOD iMax w] then iResidE w p.1*iResidF w p.2 else 0) ∧
    (∀ r,Tendsto (iResidScaled w) (iResidAtTop (iMax w) r) (𝓝 (iResidC w r))) ∧
    (iLow w=∅ → ∀ u : ↥(iLow w) → ℕ, iMax w=1 ∧ iLowCost w u=0 ∧ iResidE w u=1 ∧ iResidWeight w 0 (u,0)=1) ∧
    (∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ᶠ L : ℕ in atTop, a*iResidScale w L ≤ iS w L ∧ iS w L ≤ b*iResidScale w L) := by
  have hM := i_max_pos hd hw
  exact ⟨i_resid_filter_neBot hM,
    fun _ _ _ hr => ⟨i_resid_eventually_allowed hr,i_resid_q_ratio hM hr⟩,
    fun _ _ _ => i_resid_qterm_limit (i_M_count_pos hd hw) hM,
    fun _ _ _ ht => i_ex78_q_bound hM ht,fun L hL p => i_resid_term_bound hM L hL p,
    rfl,i_low_gcd_one w hg,i_low_residue_repr w hg hM,
    fun r => ⟨i_resid_weight_summable hd hw r,i_resid_C_pos hd hw hg r,rfl⟩,
    i_resid_S_limit hd w hw,i_resid_empty_case hw hg,i_resid_order hd w hw hg⟩

/-- Math Workspace anchor: h-a995c8ce3ed224ab -/
theorem i_ex78_4 :
    iMax iW12=2 ∧ iMCount iW12=1 ∧ iResidK (iMCount iW12) (iMax iW12)=1/2 ∧
    iE12 0=1 ∧ (∀ n>0,iE12 n=(1/2 : ℝ)*(2 : ℝ)^(-((n : ℝ)/2))) ∧
    (∑' k : ℕ,iE12 (2*k))=3/2 ∧ (∑' k : ℕ,iE12 (2*k+1))=1/Real.sqrt 2 ∧
    (∀ k : ℕ,iCoeff iW12 (2*k)=3*(1/4 : ℝ)^k-2*(1/2 : ℝ)^k) ∧
    (∀ k : ℕ,iCoeff iW12 (2*k+1)=(1/2 : ℝ)*iCoeff iW12 (2*k)) ∧
    (∀ k : ℕ,iF12 (2*k)=9*(1/8 : ℝ)^k-12*(1/4 : ℝ)^k+4*(1/2 : ℝ)^k) ∧
    (∑' k : ℕ,iF12 (2*k))=16/7 ∧ (∑' k : ℕ,iF12 (2*k+1))=Real.sqrt 2/4*(∑' k : ℕ,iF12 (2*k)) ∧
    iResidC iW12 0=(1/2 : ℝ)*((∑' k : ℕ,iE12 (2*k))*(∑' k : ℕ,iF12 (2*k))+
      (∑' k : ℕ,iE12 (2*k+1))*(∑' k : ℕ,iF12 (2*k+1))) ∧
    iResidC iW12 1=(1/2 : ℝ)*((∑' k : ℕ,iE12 (2*k))*(∑' k : ℕ,iF12 (2*k+1))+
      (∑' k : ℕ,iE12 (2*k+1))*(∑' k : ℕ,iF12 (2*k))) ∧
    iResidC iW12 0=2 ∧ iResidC iW12 1=Real.sqrt 2 ∧
    ((fun L : ℕ => iS iW12 L) ~[iResidAtTop 2 0] (fun L : ℕ => (2 : ℝ)*(2 : ℝ)^(-((L : ℝ)/2)))) ∧
    ((fun L : ℕ => iS iW12 L) ~[iResidAtTop 2 1] (fun L : ℕ => Real.sqrt 2*(2 : ℝ)^(-((L : ℝ)/2)))) :=
  ⟨i_w12_M,i_w12_m,i_w12_K,i_e12_zero,fun _ hn => i_e12_pos_exact hn,i_e12_even_sum,i_e12_odd_sum,
    i_c12_even,i_c12_odd,i_f12_even_expand,i_f12_even_sum,i_f12_odd_sum,i_twelve_C0_formula,i_twelve_C1_formula,
    i_twelve_C0,i_twelve_C1,i_twelve_S_even,i_twelve_S_odd⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceExercises
