import MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveLimits
import MathLibrary.ApproximationTheory.IndependentNoiseExactVariance

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceExerciseFive
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVariance
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
open MathLibrary.ApproximationTheory.IntegerWeightedVariancePositive
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveLimits
open MathLibrary.ApproximationTheory.IndependentNoiseMoments
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
open MathLibrary.ApproximationTheory.IndependentNoiseParseval
open MathLibrary.ApproximationTheory.IndependentNoiseExactVariance
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseLimit
open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped BigOperators Classical Topology ProbabilityTheory
noncomputable section

/-- Math Workspace anchor: h-fb9833d421158f3a -/
def iUnitW (d : ℕ) : Fin d → ℕ := fun _ => 1

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_pos (d : ℕ) : ∀ i, 0 < iUnitW d i := fun _ => Nat.zero_lt_one

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_gcd {d : ℕ} (hd : 0 < d) : iGCD (iUnitW d)=1 :=
  Nat.dvd_one.mp (i_gcd_dvd (iUnitW d) ⟨0,hd⟩)

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_M {d : ℕ} (hd : 0 < d) : iMax (iUnitW d)=1 := by
  unfold iMax
  apply le_antisymm
  · exact Finset.sup_le (fun _ _ => le_rfl)
  · exact Finset.le_sup (f := iUnitW d) (Finset.mem_univ (⟨0,hd⟩ : Fin d))

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_low {d : ℕ} (hd : 0 < d) : iLow (iUnitW d)=∅ := by
  ext i
  rw [i_low_mem,i_unit_M hd]
  simp [iUnitW]

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_m {d : ℕ} (hd : 0 < d) : iMCount (iUnitW d)=d :=
  i_low_empty_m (i_unit_low hd)

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_S {d : ℕ} (hd : 0 < d) (L : ℕ) : iS (iUnitW d) L=wS d L := by
  rw [i_low_empty_equal_weight (i_unit_pos d) (i_unit_low hd) (i_unit_gcd hd),x_S_convolution]

/-- Math Workspace anchor: h-fb9833d421158f3a -/
def iUnitPairEquiv {d : ℕ} (hd : 0 < d) : iResidPair (iUnitW d) ≃ ℕ where
  toFun p := p.2
  invFun t := (fun _=>0,t)
  left_inv p := by
    apply Prod.ext
    · funext i
      exact False.elim (by simpa [i_unit_low hd] using i.property)
    · rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_weight {d : ℕ} (hd : 0 < d) (p : iResidPair (iUnitW d)) :
    iResidWeight (iUnitW d) 0 p=ySquare d p.2 := by
  have hE := (i_resid_empty_case (i_unit_pos d) (i_unit_gcd hd) (i_unit_low hd) p.1).2.2.1
  have ht : p.2 ≡ 0 [MOD 1] := Nat.modEq_zero_iff_dvd.mpr (one_dvd _)
  unfold iResidWeight
  rw [i_low_empty_cost (i_unit_low hd),zero_add,i_unit_M hd,if_pos ht,hE,one_mul,
    iResidF,i_unit_M hd,Nat.cast_one,div_one,Real.rpow_natCast,i_low_empty_coeff (i_unit_pos d) (i_unit_low hd) (i_unit_gcd hd),ySquare]

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_C_formula {d : ℕ} (hd : 0 < d) :
    iResidC (iUnitW d) 0=(1/2 : ℝ)^d/((d-1).factorial : ℝ)*yJ d := by
  rw [iResidC,i_unit_M hd,i_unit_m hd,iResidK,Nat.cast_one,one_pow,mul_one]
  congr 1
  calc
    _ = ∑' p : iResidPair (iUnitW d), ySquare d (iUnitPairEquiv hd p) := tsum_congr (i_unit_weight hd)
    _ = _ := (iUnitPairEquiv hd).tsum_eq _

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_C_exact {d : ℕ} (hd : 0 < d) :
    iResidC (iUnitW d) 0=1/((d-1).factorial : ℝ) := by
  rw [i_unit_C_formula hd,J_exact hd,div_mul_eq_mul_div,← mul_pow]
  norm_num

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_filter : iResidAtTop 1 0 = atTop := by
  have h : {L : ℕ | L ≡ 0 [MOD 1]} = Set.univ := by
    ext L
    simp [Nat.ModEq,Nat.mod_one]
  rw [iResidAtTop,h,Filter.principal_univ,inf_top_eq]

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_unit_asympt {d : ℕ} (hd : 0 < d) :
    (fun L : ℕ => iS (iUnitW d) L) ~[atTop]
      (fun L : ℕ => (1/2 : ℝ)^L*(L : ℝ)^(d-1)/((d-1).factorial : ℝ)) := by
  simpa only [i_unit_S hd] using (actual_variance_asymptotic hd)

/-- Math Workspace anchor: h-fb9833d421158f3a -/
def iGeneralStd {d : ℕ} (w : Fin d → ℕ) (σ : ℝ) (L : ℕ) : ℝ := σ*Real.sqrt (iS w L)

/-- Math Workspace anchor: h-fb9833d421158f3a -/
def iGeneralStdScale {d : ℕ} (w : Fin d → ℕ) (σ : ℝ) (L : ℕ) : ℝ :=
  σ*(2 : ℝ)^(-(L : ℝ)/(2*(iMax w : ℝ)))*(1+(L : ℝ))^(((iMCount w-1 : ℕ) : ℝ)/2)

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_general_sqrt_scale {d : ℕ} (w : Fin d → ℕ) (L : ℕ) :
    Real.sqrt (iResidScale w L) =
      (2 : ℝ)^(-(L : ℝ)/(2*(iMax w : ℝ)))*(1+(L : ℝ))^(((iMCount w-1 : ℕ) : ℝ)/2) := by
  unfold iResidScale
  rw [Real.sqrt_mul (by positivity)]
  congr 1
  · rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity : 0 ≤ 1+(L : ℝ))]
    congr 1
    ring

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_general_std_order {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i,0 < w i)
    (hg : iGCD w=1) {σ : ℝ} (hσ : 0<σ) :
    ∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ᶠ L : ℕ in atTop,
      a*iGeneralStdScale w σ L ≤ iGeneralStd w σ L ∧ iGeneralStd w σ L ≤ b*iGeneralStdScale w σ L := by
  obtain ⟨a,b,ha,hb,h⟩ := i_resid_order hd w hw hg
  refine ⟨Real.sqrt a,Real.sqrt b,Real.sqrt_pos.2 ha,Real.sqrt_pos.2 hb,?_⟩
  filter_upwards [h] with L hL
  have hlow := Real.sqrt_le_sqrt hL.1
  have hupp := Real.sqrt_le_sqrt hL.2
  rw [Real.sqrt_mul ha.le,i_general_sqrt_scale] at hlow
  rw [Real.sqrt_mul hb.le,i_general_sqrt_scale] at hupp
  unfold iGeneralStd iGeneralStdScale
  constructor
  · calc
      _ = σ*(Real.sqrt a*((2 : ℝ)^(-(L : ℝ)/(2*(iMax w : ℝ)))*(1+(L : ℝ))^(((iMCount w-1 : ℕ) : ℝ)/2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hσ.le
  · calc
      _ ≤ σ*(Real.sqrt b*((2 : ℝ)^(-(L : ℝ)/(2*(iMax w : ℝ)))*(1+(L : ℝ))^(((iMCount w-1 : ℕ) : ℝ)/2))) :=
        mul_le_mul_of_nonneg_left hupp hσ.le
      _ = _ := by ring

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_general_scale_limit {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i,0 < w i) :
    Tendsto (iResidScale w) atTop (𝓝 0) := by
  let k := iMCount w-1
  let r : ℝ := (2 : ℝ)^(-(1/(iMax w : ℝ)))
  have hM := i_max_pos hd hw
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by
    unfold r
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (neg_neg_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hM)))
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hr0]; exact hr1
  have hs := summable_pow_mul_geometric_of_norm_lt_one k hrn
  have hs' : Summable (fun L : ℕ => r⁻¹*(((L+1 : ℕ) : ℝ)^k*r^(L+1))) :=
    (hs.comp_injective (show Function.Injective (fun n : ℕ => n+1) from fun _ _ h => Nat.add_right_cancel h)).mul_left r⁻¹
  have H : Summable (iResidScale w) := by
    apply hs'.congr
    intro L
    have hpow : (2 : ℝ)^(-((L : ℝ)/(iMax w : ℝ))) = r^L := by
      unfold r
      rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      simp only [div_eq_mul_inv]
      ring
    change r⁻¹*(((L+1 : ℕ) : ℝ)^k*r^(L+1)) =
      (2 : ℝ)^(-((L : ℝ)/(iMax w : ℝ)))*(1+(L : ℝ))^k
    rw [hpow,Nat.cast_add,Nat.cast_one,pow_succ,add_comm (L : ℝ) 1]
    field_simp [hr0.ne']
  exact H.tendsto_atTop_zero

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_general_std_limit {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i,0 < w i)
    (hg : iGCD w=1) (σ : ℝ) : Tendsto (iGeneralStd w σ) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,h⟩ := i_resid_order hd w hw hg
  have hS : Tendsto (iS w) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (i_S_nonneg w)) (h.mono (fun _ hL => hL.2))
    simpa only [mul_zero] using (i_general_scale_limit hd hw).const_mul b
  simpa only [iGeneralStd,Real.sqrt_zero,mul_zero] using hS.sqrt.const_mul σ

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_general_deterministic_order {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i,0 < w i)
    (hg : iGCD w=1) {δ : ℝ} (hδ : 0<δ) :
    ∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ᶠ L : ℕ in atTop,
      a*(δ*(1+(L : ℝ))^(d-1)) ≤ δ*iT w L ∧ δ*iT w L ≤ b*(δ*(1+(L : ℝ))^(d-1)) := by
  let c := iLimit w
  have hc : 0 < c := i_limit_positive hd hw
  let k := d-1
  have H := i_T_limit hd w hw hg
  refine ⟨(c/2)/(2 : ℝ)^k,2*c,by positivity,by positivity,?_⟩
  have hl : c/2 < c := by linarith
  have hu : c < 2*c := by linarith
  filter_upwards [(tendsto_order.mp H).1 _ hl,(tendsto_order.mp H).2 _ hu,eventually_ge_atTop (1 : ℕ)] with L hlL huL hL
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hp : 0 < (L : ℝ)^k := pow_pos (by linarith) _
  have hlow : c/2*(L : ℝ)^k ≤ iT w L := (le_div_iff₀ hp).mp hlL.le
  have hupp : iT w L ≤ 2*c*(L : ℝ)^k := (div_le_iff₀ hp).mp huL.le
  have hpow : (1+(L : ℝ))^k ≤ (2*(L : ℝ))^k := pow_le_pow_left₀ (by positivity) (by linarith) _
  constructor
  · calc
      _ = δ*((c/2)/(2 : ℝ)^k*(1+(L : ℝ))^k) := by ring
      _ ≤ δ*((c/2)/(2 : ℝ)^k*(2*(L : ℝ))^k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hδ.le
      _ = δ*(c/2*(L : ℝ)^k) := by rw [mul_pow]; field_simp [pow_ne_zero k (by norm_num : (2 : ℝ)≠0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hδ.le
  · calc
      _ ≤ δ*(2*c*(L : ℝ)^k) := mul_le_mul_of_nonneg_left hupp hδ.le
      _ ≤ δ*(2*c*(1+(L : ℝ))^k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)) hδ.le
      _ = _ := by ring

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_ex78_5 {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i,0 < w i) (hg : iGCD w=1) {σ δ : ℝ}
    (hσ : 0<σ) (hδ : 0<δ) :
    iMax (iUnitW d)=1 ∧ iMCount (iUnitW d)=d ∧ iLow (iUnitW d)=∅ ∧
    (∀ L,iS (iUnitW d) L=wS d L) ∧
    iResidAtTop 1 0=atTop ∧
    iResidC (iUnitW d) 0=(1/2 : ℝ)^d/((d-1).factorial : ℝ)*yJ d ∧
    yJ d=(2 : ℝ)^d ∧ iResidC (iUnitW d) 0=1/((d-1).factorial : ℝ) ∧
    ((fun L : ℕ => iS (iUnitW d) L) ~[atTop] (fun L : ℕ => (1/2 : ℝ)^L*(L : ℝ)^(d-1)/((d-1).factorial : ℝ))) ∧
    (∀ r,0 < iResidC w r ∧ Summable (iResidWeight w r)) ∧
    (∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ᶠ L : ℕ in atTop,
      a*iGeneralStdScale w σ L ≤ iGeneralStd w σ L ∧ iGeneralStd w σ L ≤ b*iGeneralStdScale w σ L) ∧
    Tendsto (iGeneralStd w σ) atTop (𝓝 0) ∧
    (∃ a b : ℝ,0 < a ∧ 0 < b ∧ ∀ᶠ L : ℕ in atTop,
      a*(δ*(1+(L : ℝ))^(d-1)) ≤ δ*iT w L ∧ δ*iT w L ≤ b*(δ*(1+(L : ℝ))^(d-1))) ∧
    (∀ L : ℕ, ∀ f : (Fin d → ℝ) → ℂ,
      (∀ x ∈ iGrid w L, |iRealNoise w L δ x|=δ) ∧
      ‖iRule w L (fun x => f x+(iRealNoise w L δ x : ℂ))-iRule w L f‖=δ*iT w L ∧
      IsGreatest (iRealErrors w L f δ) (δ*iT w L)) :=
  ⟨i_unit_M hd,i_unit_m hd,i_unit_low hd,i_unit_S hd,i_unit_filter,i_unit_C_formula hd,J_exact hd,i_unit_C_exact hd,
    i_unit_asympt hd,fun r => ⟨i_resid_C_pos hd hw hg r,i_resid_weight_summable hd hw r⟩,
    i_general_std_order hd w hw hg hσ,i_general_std_limit hd w hw hg σ,i_general_deterministic_order hd w hw hg hδ,
    fun L f => ⟨fun x _ => i_noise_sign w L hδ.le x,i_noise_attained w L f hδ.le,i_noise_maximum w L f hδ.le⟩⟩

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-fb9833d421158f3a -/
theorem i_ex78_5_std_actual {d : ℕ} {w : Fin d → ℕ} {L : ℕ} {ξ : (Fin d → ℝ) → Ω → ℝ}
    (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hind : ∀ x ∈ iGrid w L, ∀ y ∈ iGrid w L, x ≠ y → IndepFun (ξ x) (ξ y) μ)
    (hv : ∀ x ∈ iGrid w L, variance (ξ x) μ=σ^2) :
    Real.sqrt (variance (iVarianceObserved w L f ξ) μ)=iGeneralStd w σ L :=
  i_weighted_stddev_actual f σ hσ hLp hind hv

end Probability
end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceExerciseFive
