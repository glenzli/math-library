import MathLibrary.ApproximationTheory.RankOneLatticeDeterministicOneDimensional
import MathLibrary.ApproximationTheory.RankOneLatticeRandomRepeat
import Mathlib.Analysis.Complex.Trigonometric

namespace MathLibrary.ApproximationTheory.RankOneLatticeTrigExample
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministicOneDimensional
open MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MathLibrary.ApproximationTheory.RankOneLatticeRandomRepeat
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
def lTrigFrequency (m : ℤ) : lFrequency 1 := fun _ => m

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
def lTrigFrequencyEquiv : ℤ ≃ lFrequency 1 where
  toFun := lTrigFrequency
  invFun := fun k => k 0
  left_inv := fun _ => rfl
  right_inv := fun k => funext fun i => by
    change k 0=k i
    rw [Fin.eq_zero i]

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
def lTrigSupport : Finset ℤ := {4,-4,8,-8,3,-3}

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
def lTrigCoeff (k : lFrequency 1) : ℂ :=
  if k 0=4 ∨ k 0= -4 then 1
  else if k 0=8 then -(((3/2:ℝ):ℂ))*Complex.I
  else if k 0= -8 then (((3/2:ℝ):ℂ))*Complex.I
  else if k 0=3 ∨ k 0= -3 then ((1/2:ℝ):ℂ)
  else 0

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
def lTrigFunction : C(lTorus 1,ℂ) := lSeries lTrigCoeff

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_coeff_off (k : lFrequency 1) (hk : k ∉ lTrigSupport.map lTrigFrequencyEquiv.toEmbedding) :
    lTrigCoeff k=0 := by
  have hh : k 0∉lTrigSupport := by
    intro h
    exact hk (Finset.mem_map.mpr ⟨k 0,h,lTrigFrequencyEquiv.apply_symm_apply k⟩)
  simp only [lTrigSupport,Finset.mem_insert,Finset.mem_singleton,not_or] at hh
  simp [lTrigCoeff,hh]

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_weighted (s : Fin 1 → ℝ) :
    Summable (fun k => lWeight s k*‖lTrigCoeff k‖^2) := by
  apply summable_of_ne_finset_zero (s:=lTrigSupport.map lTrigFrequencyEquiv.toEmbedding)
  intro k hk
  rw [l_trig_coeff_off k hk]
  simp

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_fourier (k : lFrequency 1) : mFourierCoeff lTrigFunction k=lTrigCoeff k :=
  l_series_fourier (s:=fun _=>1) (fun _=>by norm_num) (l_trig_weighted _) k

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_integral_zero : (∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1)=0 := by
  rw [lTrigFunction,l_integral_coeff_zero (s:=fun _=>1) (fun _=>by norm_num) (l_trig_weighted _)]
  norm_num [lTrigCoeff,Pi.zero_apply]

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_mask_iff (k : lFrequency 1) :
    k∈lDualNonzero 4 (lTrigFrequency 1) ↔ (4:ℤ)∣k 0 ∧ k 0≠0 := by
  apply l_1d_nonzero_iff
  rw [l_1d_generator_gcd]
  norm_num [lTrigFrequency]

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_actual_weighted : Summable (fun k => lWeight (fun _ : Fin 1=>1) k*‖mFourierCoeff lTrigFunction k‖^2) := by
  simp_rw [l_trig_fourier]
  exact l_trig_weighted _

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_series_raw (x : lTorus 1) :
    lTrigFunction x =
      mFourier (lTrigFrequency 4) x+mFourier (lTrigFrequency (-4)) x+
      (-(((3/2:ℝ):ℂ))*Complex.I)*mFourier (lTrigFrequency 8) x+
      (((3/2:ℝ):ℂ)*Complex.I)*mFourier (lTrigFrequency (-8)) x+
      ((1/2:ℝ):ℂ)*mFourier (lTrigFrequency 3) x+
      ((1/2:ℝ):ℂ)*mFourier (lTrigFrequency (-3)) x := by
  rw [lTrigFunction,←(l_series_pointwise (l_absolute_coeff (s:=fun _=>1) (fun _=>by norm_num) (l_trig_weighted _)).1 x).tsum_eq,
      tsum_eq_sum (s:=lTrigSupport.map lTrigFrequencyEquiv.toEmbedding)
        (fun k hk=>by rw [l_trig_coeff_off k hk,zero_mul]),Finset.sum_map]
  norm_num [lTrigSupport,Finset.sum_insert,lTrigFrequencyEquiv,lTrigFrequency,lTrigCoeff]
  ring

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_error_raw (θ : lTorus 1) :
    lRule 4 (lTrigFrequency 1) θ lTrigFunction-(∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1)=
      mFourier (lTrigFrequency 4) θ+mFourier (lTrigFrequency (-4)) θ+
      (-(((3/2:ℝ):ℂ))*Complex.I)*mFourier (lTrigFrequency 8) θ+
      (((3/2:ℝ):ℂ)*Complex.I)*mFourier (lTrigFrequency (-8)) θ := by
  rw [l_shift_series_pointwise (s:=fun _=>1) (fun _=>by norm_num) (by decide) (lTrigFrequency 1) lTrigFunction l_trig_actual_weighted θ]
  rw [show mFourierCoeff lTrigFunction=lTrigCoeff from funext l_trig_fourier]
  rw [←(l_series_pointwise (l_absolute_coeff (s:=fun _=>1) (fun _=>by norm_num)
    (l_shift_coeff_weighted _ 4 (lTrigFrequency 1) (l_trig_weighted _))).1 θ).tsum_eq,
    tsum_eq_sum (s:=lTrigSupport.map lTrigFrequencyEquiv.toEmbedding)
      (fun k hk=>by simp [lShiftCoeff,l_trig_coeff_off k hk]),Finset.sum_map]
  norm_num [lTrigSupport,Finset.sum_insert,lTrigFrequencyEquiv,lTrigFrequency,lTrigCoeff,lShiftCoeff,l_trig_mask_iff]
  ring

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_mode_neg (m : ℤ) (x : lTorus 1) :
    mFourier (lTrigFrequency (-m)) x = conj (mFourier (lTrigFrequency m) x) := by
  change mFourier (-(lTrigFrequency m)) x=_
  rw [mFourier_neg]

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_mode_real (m : ℤ) (t : ℝ) :
    mFourier (lTrigFrequency m) (fun _ => (t:UnitAddCircle)) =
      (Real.cos (2*Real.pi*(m:ℝ)*t):ℂ)+(Real.sin (2*Real.pi*(m:ℝ)*t):ℂ)*Complex.I := by
  rw [l_mode_exp (lTrigFrequency m) (fun _=>t),Fin.sum_univ_one]
  rw [←Complex.exp_ofReal_mul_I]
  congr 1
  simp only [lTrigFrequency]
  push_cast
  ring

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_function_real (x : lTorus 1) :
    lTrigFunction x=
      ((2*(mFourier (lTrigFrequency 4) x).re+3*(mFourier (lTrigFrequency 8) x).im+
        (mFourier (lTrigFrequency 3) x).re : ℝ):ℂ) := by
  rw [l_trig_series_raw]
  simp only [l_trig_mode_neg]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]
  ring

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_error_real (θ : lTorus 1) :
    lRule 4 (lTrigFrequency 1) θ lTrigFunction-(∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1)=
      ((2*(mFourier (lTrigFrequency 4) θ).re+3*(mFourier (lTrigFrequency 8) θ).im : ℝ):ℂ) := by
  rw [l_trig_error_raw]
  simp only [l_trig_mode_neg]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]
  ring

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_original_formula (t : ℝ) :
    lTrigFunction (fun _ => (t:UnitAddCircle)) =
      ((2*Real.cos (8*Real.pi*t)+3*Real.sin (16*Real.pi*t)+Real.cos (6*Real.pi*t) : ℝ):ℂ) := by
  rw [l_trig_function_real]
  simp only [l_trig_mode_real,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add,sub_zero]
  norm_num
  ring_nf

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_fixed_shift_formula (t : ℝ) :
    lRule 4 (lTrigFrequency 1) (fun _ => (t:UnitAddCircle)) lTrigFunction-
      (∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1)=
      ((2*Real.cos (8*Real.pi*t)+3*Real.sin (16*Real.pi*t) : ℝ):ℂ) := by
  rw [l_trig_error_real]
  simp only [l_trig_mode_real,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add,sub_zero]
  norm_num
  ring_nf

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_shift_mean_zero :
    (∫ θ : lTorus 1,lRule 4 (lTrigFrequency 1) θ lTrigFunction-(∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1) ∂lMeasure 1)=0 :=
  l_shift_error_mean_zero (s:=fun _=>1) (fun _=>by norm_num) (by decide) (lTrigFrequency 1) lTrigFunction l_trig_actual_weighted

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_shift_mse :
    (∫ θ : lTorus 1,‖lRule 4 (lTrigFrequency 1) θ lTrigFunction-(∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1)‖^2 ∂lMeasure 1)=13/2 := by
  simp_rw [l_shift_series_pointwise (s:=fun _=>1) (N:=4) (fun _=>by norm_num) (by decide) (lTrigFrequency 1) lTrigFunction l_trig_actual_weighted]
  rw [show mFourierCoeff lTrigFunction=lTrigCoeff from funext l_trig_fourier]
  rw [l_series_parseval (s:=fun _=>1) (fun _=>by norm_num) (l_shift_coeff_weighted _ 4 (lTrigFrequency 1) (l_trig_weighted _)),
    tsum_eq_sum (s:=lTrigSupport.map lTrigFrequencyEquiv.toEmbedding)
      (fun k hk => by simp [lShiftCoeff,l_trig_coeff_off k hk]),Finset.sum_map]
  norm_num [lTrigSupport,Finset.sum_insert,lTrigFrequencyEquiv,lTrigFrequency,lTrigCoeff,lShiftCoeff,l_trig_mask_iff,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_repeat_mean_zero {R : ℕ} (hR : 0<R) :
    (∫ θ : Fin R → lTorus 1,lRepeatRule 4 (lTrigFrequency 1) θ lTrigFunction ∂lRepeatMeasure 1 R)=0 := by
  rw [l_repeat_unbiased (s:=fun _=>1) (fun _=>by norm_num) hR (by decide) (lTrigFrequency 1) lTrigFunction l_trig_actual_weighted,l_trig_integral_zero]

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_repeat_variance {R : ℕ} (hR : 0<R) :
    (∫ θ : Fin R → lTorus 1,‖lRepeatRule 4 (lTrigFrequency 1) θ lTrigFunction-
      (∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1)‖^2 ∂lRepeatMeasure 1 R)=13/(2*(R:ℝ)) := by
  rw [l_repeat_mse (s:=fun _=>1) (fun _=>by norm_num) hR (by decide) (lTrigFrequency 1) lTrigFunction l_trig_actual_weighted,l_trig_shift_mse]
  ring

/-- Math Workspace anchor: h-6edf39ec170ebc61 -/
theorem l_trig_repeat_rms {R : ℕ} (hR : 0<R) :
    Real.sqrt (∫ θ : Fin R → lTorus 1,‖lRepeatRule 4 (lTrigFrequency 1) θ lTrigFunction-
      (∫ x : lTorus 1,lTrigFunction x ∂lMeasure 1)‖^2 ∂lRepeatMeasure 1 R)=Real.sqrt (13/(2*(R:ℝ))) := by
  rw [l_trig_repeat_variance hR]

end
end MathLibrary.ApproximationTheory.RankOneLatticeTrigExample
