import MathLibrary.ApproximationTheory.RankOneLatticeRMS
import Mathlib.Analysis.Complex.Trigonometric

namespace MathLibrary.ApproximationTheory.RankOneLatticeRealAttainer
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MathLibrary.ApproximationTheory.RankOneLatticeRMS
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-54e3f625f8508882 -/
def lRealAttainer {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) : C(lTorus d,ℂ) :=
  lSeries (lRmsPairCoeff s k)

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_amplitude {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) :
    2*(Real.sqrt (2*lWeight s k))⁻¹ = Real.sqrt (2/lWeight s k) := by
  have hp := l_weight_pos s k
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp [hp.ne']

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_fourier {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) :
    mFourierCoeff (lRealAttainer s k)=lRmsPairCoeff s k :=
  funext (l_series_fourier hs (l_pair_coeff_moments s hk).1.summable)

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_exact_coeff {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) (j : lFrequency d) :
    mFourierCoeff (lRealAttainer s k) j=
      if j=k ∨ j=-k then ((1/Real.sqrt (2*lWeight s k):ℝ):ℂ) else 0 := by
  rw [l_attainer_fourier hs hk]
  simp [lRmsPairCoeff,one_div]

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_weighted {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) :
    Summable (fun j=>lWeight s j*‖mFourierCoeff (lRealAttainer s k) j‖^2) := by
  rw [l_attainer_fourier hs hk]
  exact (l_pair_coeff_moments s hk).1.summable

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_unit_norm {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) :
    lNormSq s (mFourierCoeff (lRealAttainer s k))=1 := by
  rw [l_attainer_fourier hs hk,lNormSq]
  exact (l_pair_coeff_moments s hk).1.tsum_eq

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_cosine_torus {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) (x : lTorus d) :
    lRealAttainer s k x=((Real.sqrt (2/lWeight s k)*(mFourier k x).re : ℝ):ℂ) := by
  rw [lRealAttainer,l_pair_series_cosine hs hk,l_attainer_amplitude]

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_cosine_formula {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) (x : Fin d → ℝ) :
    lRealAttainer s k (fun i=>(x i:UnitAddCircle)) =
      ((Real.sqrt (2/lWeight s k)*Real.cos (2*Real.pi*∑ i,(k i:ℝ)*x i) : ℝ):ℂ) := by
  rw [l_attainer_cosine_torus hs hk,l_mode_exp]
  have he : ((2:ℂ)*(Real.pi:ℂ)*Complex.I*(∑ i,(k i:ℂ)*(x i:ℂ))) =
      ((2*Real.pi*∑ i,(k i:ℝ)*x i:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_re]

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_real {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) (x : lTorus d) :
    (lRealAttainer s k x).im=0 := by
  rw [l_attainer_cosine_torus hs hk,Complex.ofReal_im]

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_integral_zero {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {k : lFrequency d} (hk : k≠0) :
    (∫ x : lTorus d,lRealAttainer s k x ∂lMeasure d)=0 := by
  rw [lRealAttainer,l_integral_coeff_zero hs (l_pair_coeff_moments s hk).1.summable]
  simp [lRmsPairCoeff,Ne.symm hk,hk]

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_rule {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) (k : ↥(lDualNonzero N z)) (θ : lTorus d) :
    lRule N z θ (lRealAttainer s k.val)=lRealAttainer s k.val θ := by
  have H := l_shift_series_pointwise hs hN z (lRealAttainer s k.val) (l_attainer_weighted hs k.property.2) θ
  rw [l_attainer_integral_zero hs k.property.2,sub_zero,l_attainer_fourier hs k.property.2,l_pair_mask] at H
  exact H

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_rule_cosine {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) (k : ↥(lDualNonzero N z)) (θ : Fin d → ℝ) :
    lRule N z (fun i=>(θ i:UnitAddCircle)) (lRealAttainer s k.val)=
      ((Real.sqrt (2/lWeight s k.val)*Real.cos (2*Real.pi*∑ i,(k.val i:ℝ)*θ i) : ℝ):ℂ) := by
  rw [l_attainer_rule hs hN z k,l_attainer_cosine_formula hs k.property.2]

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_risk {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) (k : ↥(lDualNonzero N z)) :
    lShiftRisk N z (lRealAttainer s k.val)=(lWeight s k.val)⁻¹ := by
  unfold lShiftRisk
  simp_rw [l_attainer_rule hs hN z k,l_attainer_integral_zero hs k.property.2,sub_zero]
  rw [lRealAttainer,l_series_parseval hs (l_pair_coeff_moments s k.property.2).1.summable,
    (l_pair_coeff_moments s k.property.2).2.tsum_eq]

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_greatest {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) (k : ↥(lDualNonzero N z))
    (hmin : ∀ j∈lDualNonzero N z,lWeight s k.val≤lWeight s j) :
    IsGreatest (lRMSRealErrors s N z) (Real.sqrt (lShiftRisk N z (lRealAttainer s k.val))) ∧
      IsGreatest (lRMSErrors s N z) (Real.sqrt (lShiftRisk N z (lRealAttainer s k.val))) := by
  let f := lRealAttainer s k.val
  have hM : 0≤(lWeight s k.val)⁻¹ := inv_nonneg.mpr (l_weight_pos s k.val).le
  have hmax : ∀ j∈lDualNonzero N z,(lWeight s j)⁻¹≤(lWeight s k.val)⁻¹ :=
    fun j hj=>inv_anti₀ (l_weight_pos s k.val) (hmin j hj)
  have hm : Real.sqrt (lShiftRisk N z f)∈lRMSRealErrors s N z :=
    ⟨f,l_attainer_real hs k.property.2,l_attainer_weighted hs k.property.2,
      (l_attainer_unit_norm hs k.property.2).le,rfl⟩
  have hb : ∀ r∈lRMSErrors s N z,r≤Real.sqrt (lShiftRisk N z f) := by
    rintro r ⟨g,hc,hu,rfl⟩
    rw [show f=lRealAttainer s k.val from rfl,l_attainer_risk hs hN z k]
    apply Real.sqrt_le_sqrt
    exact (l_shift_risk_upper hs hN z g hc hM hmax).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hM)
  have hsub := l_rms_real_subset s N z
  exact ⟨⟨hm,fun r hr=>hb r (hsub hr)⟩,⟨hsub hm,hb⟩⟩

/-- Math Workspace anchor: h-54e3f625f8508882 -/
theorem l_attainer_fixed_before_shift {d : ℕ} (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {N : ℕ} (hN : 0<N) (z : lFrequency d) :
    ∃ k : ↥(lDualNonzero N z), ∃ f : C(lTorus d,ℂ),
      (∀ j∈lDualNonzero N z,lWeight s k.val≤lWeight s j) ∧
      f=lRealAttainer s k.val ∧ (∀ x,(f x).im=0) ∧
      Summable (fun j=>lWeight s j*‖mFourierCoeff f j‖^2) ∧
      lNormSq s (mFourierCoeff f)=1 ∧
      (∫ x : lTorus d,f x ∂lMeasure d)=0 ∧
      (∀ θ : Fin d → ℝ,lRule N z (fun i=>(θ i:UnitAddCircle)) f=
        ((Real.sqrt (2/lWeight s k.val)*Real.cos (2*Real.pi*∑ i,(k.val i:ℝ)*θ i) : ℝ):ℂ)) ∧
      lShiftRisk N z f=(lWeight s k.val)⁻¹ ∧
      Real.sqrt (lShiftRisk N z f)=lERms s N z ∧
      sSup (lRMSRealErrors s N z)=lERms s N z := by
  obtain ⟨k,hk,hmin⟩:=l_dual_weight_minimum hd (fun i=>by linarith [hs i]) hN z
  let K : ↥(lDualNonzero N z) := ⟨k,hk⟩
  have hg := l_attainer_greatest hs hN z K hmin
  have hE : lERms s N z=Real.sqrt (lShiftRisk N z (lRealAttainer s k)) := hg.2.csSup_eq
  exact ⟨K,lRealAttainer s k,hmin,rfl,l_attainer_real hs hk.2,l_attainer_weighted hs hk.2,
    l_attainer_unit_norm hs hk.2,l_attainer_integral_zero hs hk.2,
    l_attainer_rule_cosine hs hN z K,l_attainer_risk hs hN z K,hE.symm,hg.1.csSup_eq.trans hE.symm⟩

end
end MathLibrary.ApproximationTheory.RankOneLatticeRealAttainer
