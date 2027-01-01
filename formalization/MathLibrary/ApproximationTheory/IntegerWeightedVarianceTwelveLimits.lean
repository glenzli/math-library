import MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveSums
import MathLibrary.ApproximationTheory.IntegerWeightedVariancePositive
import MathLibrary.ApproximationTheory.IntegerWeightedTwelveNoise

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveLimits
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVariance
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
open MathLibrary.ApproximationTheory.IntegerWeightedVariancePositive
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveSums
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveNoise
open Filter Asymptotics Set MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology ProbabilityTheory
noncomputable section

def iTwelvePairEquiv : iResidPair iW12 ≃ ℕ × ℕ :=
  Equiv.prodCongr iW12LowEquiv (Equiv.refl ℕ)

def iTwelveResidProduct (r : ℕ) (p : ℕ × ℕ) : ℝ :=
  if p.1+p.2 ≡ r [MOD 2] then iE12 p.1*iF12 p.2 else 0

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_actual_pair (r : ℕ) (p : iResidPair iW12) :
    iResidWeight iW12 r p=iTwelveResidProduct r (iTwelvePairEquiv p) := by
  unfold iResidWeight iTwelveResidProduct
  change (if iLowCost iW12 p.1+p.2 ≡ r [MOD iMax iW12] then iResidE iW12 p.1*iResidF iW12 p.2 else 0) =
    (if iW12LowEquiv p.1+p.2 ≡ r [MOD 2] then iE12 (iW12LowEquiv p.1)*iF12 p.2 else 0)
  rw [i_w12_M,i_e12_actual_cost,i_e12_actual,iF12]

theorem i_e12_nonneg (u : ℕ) : 0 ≤ iE12 u :=
  (i_residual_E_pos iW12 (fun _ => u)).le

theorem i_f12_nonneg (t : ℕ) : 0 ≤ iF12 t :=
  i_residual_F_nonneg iW12 t

theorem i_twelve_product_nonneg (r : ℕ) (p : ℕ × ℕ) : 0 ≤ iTwelveResidProduct r p := by
  unfold iTwelveResidProduct
  split_ifs
  · exact mul_nonneg (i_e12_nonneg _) (i_f12_nonneg _)
  · exact le_rfl

theorem i_twelve_product_summable (r : ℕ) : Summable (iTwelveResidProduct r) := by
  refine Summable.of_nonneg_of_le (i_twelve_product_nonneg r) ?_
    (i_e12_summable.mul_of_nonneg i_f12_summable i_e12_nonneg i_f12_nonneg)
  intro p
  unfold iTwelveResidProduct
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (i_e12_nonneg _) (i_f12_nonneg _)

def iTwelveRow (r n : ℕ) : ℝ := ∑' k : ℕ, iTwelveResidProduct r (n,k)

theorem i_twelve_row_summable (r : ℕ) : Summable (iTwelveRow r) :=
  ((summable_prod_of_nonneg (i_twelve_product_nonneg r)).mp (i_twelve_product_summable r)).2

theorem i_twelve_row_split (r n : ℕ) :
    (∑' k : ℕ, iTwelveResidProduct r (n,2*k)) + (∑' k : ℕ, iTwelveResidProduct r (n,2*k+1))=iTwelveRow r n := by
  have hs := (i_twelve_product_summable r).prod_factor n
  exact tsum_even_add_odd (f := fun k : ℕ => iTwelveResidProduct r (n,k))
    (hs.comp_injective (fun a b h => by omega)) (hs.comp_injective (fun a b h => by omega))

theorem i_twelve_ee (j k r : ℕ) :
    iTwelveResidProduct r (2*j,2*k) =
      if 0 ≡ r [MOD 2] then iE12 (2*j)*iF12 (2*k) else 0 := by
  have h : 2*j+2*k ≡ r [MOD 2] ↔ 0 ≡ r [MOD 2] := by unfold Nat.ModEq; omega
  simp only [iTwelveResidProduct,h]

theorem i_twelve_eo (j k r : ℕ) :
    iTwelveResidProduct r (2*j,2*k+1) =
      if 1 ≡ r [MOD 2] then iE12 (2*j)*iF12 (2*k+1) else 0 := by
  have h : 2*j+(2*k+1) ≡ r [MOD 2] ↔ 1 ≡ r [MOD 2] := by unfold Nat.ModEq; omega
  simp only [iTwelveResidProduct,h]

theorem i_twelve_oe (j k r : ℕ) :
    iTwelveResidProduct r (2*j+1,2*k) =
      if 1 ≡ r [MOD 2] then iE12 (2*j+1)*iF12 (2*k) else 0 := by
  have h : 2*j+1+2*k ≡ r [MOD 2] ↔ 1 ≡ r [MOD 2] := by unfold Nat.ModEq; omega
  simp only [iTwelveResidProduct,h]

theorem i_twelve_oo (j k r : ℕ) :
    iTwelveResidProduct r (2*j+1,2*k+1) =
      if 0 ≡ r [MOD 2] then iE12 (2*j+1)*iF12 (2*k+1) else 0 := by
  have h : 2*j+1+(2*k+1) ≡ r [MOD 2] ↔ 0 ≡ r [MOD 2] := by unfold Nat.ModEq; omega
  simp only [iTwelveResidProduct,h]

theorem i_twelve_evenrow0 (j : ℕ) :
    iTwelveRow 0 (2*j)=iE12 (2*j)*(∑' k : ℕ, iF12 (2*k)) := by
  rw [← i_twelve_row_split 0 (2*j)]
  simp_rw [i_twelve_ee,i_twelve_eo, if_pos (Nat.ModEq.refl 0), if_neg (by decide : ¬1 ≡ 0 [MOD 2])]
  rw [tsum_mul_left,tsum_zero,add_zero]

theorem i_twelve_oddrow0 (j : ℕ) :
    iTwelveRow 0 (2*j+1)=iE12 (2*j+1)*(∑' k : ℕ, iF12 (2*k+1)) := by
  rw [← i_twelve_row_split 0 (2*j+1)]
  simp_rw [i_twelve_oe,i_twelve_oo, if_pos (Nat.ModEq.refl 0), if_neg (by decide : ¬1 ≡ 0 [MOD 2])]
  rw [tsum_zero,tsum_mul_left,zero_add]

theorem i_twelve_evenrow1 (j : ℕ) :
    iTwelveRow 1 (2*j)=iE12 (2*j)*(∑' k : ℕ, iF12 (2*k+1)) := by
  rw [← i_twelve_row_split 1 (2*j)]
  simp_rw [i_twelve_ee,i_twelve_eo, if_neg (by decide : ¬0 ≡ 1 [MOD 2]), if_pos (Nat.ModEq.refl 1)]
  rw [tsum_zero,tsum_mul_left,zero_add]

theorem i_twelve_oddrow1 (j : ℕ) :
    iTwelveRow 1 (2*j+1)=iE12 (2*j+1)*(∑' k : ℕ, iF12 (2*k)) := by
  rw [← i_twelve_row_split 1 (2*j+1)]
  simp_rw [i_twelve_oe,i_twelve_oo, if_neg (by decide : ¬0 ≡ 1 [MOD 2]), if_pos (Nat.ModEq.refl 1)]
  rw [tsum_mul_left,tsum_zero,add_zero]

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_C_rows (r : ℕ) :
    iResidC iW12 r=(1/2 : ℝ)*(∑' n : ℕ, iTwelveRow r n) := by
  unfold iResidC
  rw [i_w12_K]
  congr 1
  calc
    _ = ∑' p : iResidPair iW12, iTwelveResidProduct r (iTwelvePairEquiv p) := tsum_congr (i_twelve_actual_pair r)
    _ = ∑' p : ℕ × ℕ, iTwelveResidProduct r p := iTwelvePairEquiv.tsum_eq _
    _ = _ := (i_twelve_product_summable r).tsum_prod

theorem i_twelve_rows_split (r : ℕ) :
    (∑' j : ℕ, iTwelveRow r (2*j)) + (∑' j : ℕ, iTwelveRow r (2*j+1)) = ∑' n : ℕ, iTwelveRow r n :=
  tsum_even_add_odd (f := iTwelveRow r)
    ((i_twelve_row_summable r).comp_injective (fun a b h => by omega))
    ((i_twelve_row_summable r).comp_injective (fun a b h => by omega))

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_C0_formula :
    iResidC iW12 0 = (1/2 : ℝ)*((∑' k : ℕ, iE12 (2*k))*(∑' k : ℕ, iF12 (2*k))+
      (∑' k : ℕ, iE12 (2*k+1))*(∑' k : ℕ, iF12 (2*k+1))) := by
  rw [i_twelve_C_rows,← i_twelve_rows_split 0]
  simp_rw [i_twelve_evenrow0,i_twelve_oddrow0,tsum_mul_right]

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_C1_formula :
    iResidC iW12 1 = (1/2 : ℝ)*((∑' k : ℕ, iE12 (2*k))*(∑' k : ℕ, iF12 (2*k+1))+
      (∑' k : ℕ, iE12 (2*k+1))*(∑' k : ℕ, iF12 (2*k))) := by
  rw [i_twelve_C_rows,← i_twelve_rows_split 1]
  simp_rw [i_twelve_evenrow1,i_twelve_oddrow1,tsum_mul_right]

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_C0 : iResidC iW12 0=2 := by
  rw [i_twelve_C0_formula,i_e12_even_sum,i_e12_odd_sum,i_f12_odd_sum,i_f12_even_sum]
  have h : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  field_simp [h.ne']
  norm_num

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_C1 : iResidC iW12 1=Real.sqrt 2 := by
  rw [i_twelve_C1_formula,i_e12_even_sum,i_e12_odd_sum,i_f12_odd_sum,i_f12_even_sum]
  have h : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  field_simp [h.ne']
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_C_distinct : iResidC iW12 0 ≠ iResidC iW12 1 := by
  rw [i_twelve_C0,i_twelve_C1]
  intro h
  have H := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  rw [← h] at H
  norm_num at H

theorem i_twelve_scaled_limit (r : ℕ) :
    Tendsto (fun L : ℕ => (2 : ℝ)^((L : ℝ)/2)*iS iW12 L) (iResidAtTop 2 r) (𝓝 (iResidC iW12 r)) := by
  have H := i_resid_S_limit (by decide : 0<2) iW12 i_w12_pos r
  rw [i_w12_m,i_w12_M] at H
  simpa using H

theorem i_twelve_S_equiv (r : ℕ) :
    (fun L : ℕ => iS iW12 L) ~[iResidAtTop 2 r]
      (fun L : ℕ => iResidC iW12 r*(2 : ℝ)^(-((L : ℝ)/2))) := by
  have hC := i_resid_C_pos (by decide : 0<2) i_w12_pos i_w12_primitive r
  have hn : ∀ᶠ L : ℕ in iResidAtTop 2 r, iResidC iW12 r*(2 : ℝ)^(-((L : ℝ)/2))≠0 :=
    Eventually.of_forall (fun _ => by positivity)
  rw [isEquivalent_iff_tendsto_one hn]
  have H : Tendsto (fun L : ℕ => (2 : ℝ)^((L : ℝ)/2)*iS iW12 L/iResidC iW12 r) (iResidAtTop 2 r) (𝓝 1) := by
    simpa [hC.ne'] using (i_twelve_scaled_limit r).div_const (iResidC iW12 r)
  apply H.congr'
  exact Eventually.of_forall (fun L => by
    simp only [Pi.div_apply,Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring)

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_S_even :
    (fun L : ℕ => iS iW12 L) ~[iResidAtTop 2 0] (fun L : ℕ => (2 : ℝ)*(2 : ℝ)^(-((L : ℝ)/2))) := by
  simpa only [i_twelve_C0] using i_twelve_S_equiv 0

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_S_odd :
    (fun L : ℕ => iS iW12 L) ~[iResidAtTop 2 1] (fun L : ℕ => Real.sqrt 2*(2 : ℝ)^(-((L : ℝ)/2))) := by
  simpa only [i_twelve_C1] using i_twelve_S_equiv 1

theorem i_twelve_S_zero_limit : Tendsto (fun L : ℕ => iS iW12 L) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,h⟩ := i_resid_order (by decide : 0<2) iW12 i_w12_pos i_w12_primitive
  have hr : (2 : ℝ)^(-(1/2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr0 : 0 ≤ (2 : ℝ)^(-(1/2 : ℝ)) := by positivity
  have hd : Tendsto (fun L : ℕ => (2 : ℝ)^(-((L : ℝ)/2))) atTop (𝓝 0) := by
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).congr'
    exact Eventually.of_forall (fun L => by
      change ((2 : ℝ)^(-(1/2 : ℝ)))^L = (2 : ℝ)^(-((L : ℝ)/2))
      rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring)
  have H : Tendsto (fun L : ℕ => b*(2 : ℝ)^(-((L : ℝ)/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul b
  apply squeeze_zero' (Eventually.of_forall (i_S_nonneg iW12)) ?_ H
  filter_upwards [h] with L hL
  simpa [iResidScale,i_w12_m,i_w12_M] using hL.2

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_T_distinct_std : ¬ (∀ᶠ L : ℕ in atTop, iT iW12 L=Real.sqrt (iS iW12 L)) := by
  intro h
  have hs : Tendsto (fun L : ℕ => Real.sqrt (iS iW12 L)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp i_twelve_S_zero_limit)
  have hh : Tendsto (fun L : ℕ => Real.sqrt (iS iW12 L)/(L : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hs.mul tendsto_inv_atTop_nhds_zero_nat
  have ht : Tendsto (fun L : ℕ => iT iW12 L/(L : ℝ)) atTop (𝓝 0) :=
    hh.congr' (h.mono (fun L hL => by
      change Real.sqrt (iS iW12 L)/(L : ℝ) = iT iW12 L/(L : ℝ)
      rw [hL]))
  exact (by norm_num : (3/8 : ℝ) ≠ 0) (tendsto_nhds_unique i_T12_limit ht)

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_twelve_variance_limits_complete :
    iResidC iW12 0=2 ∧ iResidC iW12 1=Real.sqrt 2 ∧ iResidC iW12 0 ≠ iResidC iW12 1 ∧
    ((fun L : ℕ => iS iW12 L) ~[iResidAtTop 2 0] (fun L : ℕ => (2 : ℝ)*(2 : ℝ)^(-((L : ℝ)/2)))) ∧
    ((fun L : ℕ => iS iW12 L) ~[iResidAtTop 2 1] (fun L : ℕ => Real.sqrt 2*(2 : ℝ)^(-((L : ℝ)/2)))) ∧
    (¬ (∀ᶠ L : ℕ in atTop, iT iW12 L=Real.sqrt (iS iW12 L))) :=
  ⟨i_twelve_C0,i_twelve_C1,i_twelve_C_distinct,i_twelve_S_even,i_twelve_S_odd,i_twelve_T_distinct_std⟩

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-8eea604bd1e440e4 -/
theorem i_weighted_stddev_actual {d : ℕ} {w : Fin d → ℕ} {L : ℕ} {ξ : (Fin d → ℝ) → Ω → ℝ}
    (f : (Fin d → ℝ) → ℝ) (σ : ℝ) (hσ : 0≤σ)
    (hLp : ∀ x ∈ iGrid w L, MemLp (ξ x) 2 μ)
    (hind : ∀ x ∈ iGrid w L, ∀ y ∈ iGrid w L, x ≠ y → IndepFun (ξ x) (ξ y) μ)
    (hv : ∀ x ∈ iGrid w L, variance (ξ x) μ=σ^2) :
    Real.sqrt (variance (iVarianceObserved w L f ξ) μ)=σ*Real.sqrt (iS w L) := by
  rw [i_observed_variance f σ hLp hind hv,Real.sqrt_mul (sq_nonneg σ),Real.sqrt_sq hσ]

end Probability
end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveLimits
