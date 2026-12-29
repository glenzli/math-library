import MathLibrary.OpticalCoherence.CountableBernoulliGenerating
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliCumulantFactor (l s:ℝ) : ℝ := 1-l+l*Real.exp s
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliCumulantTerm (l s:ℝ) : ℝ := Real.log (bernoulliCumulantFactor l s)
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltProb (l s:ℝ) : ℝ := l*Real.exp s/bernoulliCumulantFactor l s
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltVariance (l s:ℝ) : ℝ := bernoulliTiltProb l s*(1-bernoulliTiltProb l s)
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltThird (l s:ℝ) : ℝ := bernoulliTiltVariance l s*(1-2*bernoulliTiltProb l s)
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltFourth (l s:ℝ) : ℝ := bernoulliTiltVariance l s*(1-6*bernoulliTiltVariance l s)

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_factor_pos (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    0<bernoulliCumulantFactor l s := by
  unfold bernoulliCumulantFactor
  rcases hl.eq_or_lt with he|he
  · rw [←he];norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu) (mul_pos he (Real.exp_pos s))

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_prob_nonneg (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    0≤bernoulliTiltProb l s :=
  div_nonneg (mul_nonneg hl (Real.exp_nonneg s)) (bernoulli_cumulant_factor_pos l s hl hu).le

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_prob_le_one (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    bernoulliTiltProb l s≤1 := by
  unfold bernoulliTiltProb
  apply (div_le_iff₀ (bernoulli_cumulant_factor_pos l s hl hu)).mpr
  unfold bernoulliCumulantFactor
  linarith

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_variance_nonneg (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    0≤bernoulliTiltVariance l s :=
  mul_nonneg (bernoulli_tilt_prob_nonneg l s hl hu) (sub_nonneg.mpr (bernoulli_tilt_prob_le_one l s hl hu))

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_variance_le_prob (l s:ℝ) :
    bernoulliTiltVariance l s≤bernoulliTiltProb l s := by
  unfold bernoulliTiltVariance
  nlinarith [sq_nonneg (bernoulliTiltProb l s)]

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_variance_le_quarter (l s:ℝ) :
    bernoulliTiltVariance l s≤1/4 := by
  unfold bernoulliTiltVariance
  nlinarith [sq_nonneg (bernoulliTiltProb l s-1/2)]

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_third_abs_le_variance (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    |bernoulliTiltThird l s|≤bernoulliTiltVariance l s := by
  unfold bernoulliTiltThird
  rw [abs_mul,abs_of_nonneg (bernoulli_tilt_variance_nonneg l s hl hu)]
  have hb:|1-2*bernoulliTiltProb l s|≤1:=abs_le.mpr
    ⟨by linarith [bernoulli_tilt_prob_le_one l s hl hu],by linarith [bernoulli_tilt_prob_nonneg l s hl hu]⟩
  simpa using mul_le_mul_of_nonneg_left hb (bernoulli_tilt_variance_nonneg l s hl hu)

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_fourth_abs_le_variance (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    |bernoulliTiltFourth l s|≤bernoulliTiltVariance l s := by
  unfold bernoulliTiltFourth
  rw [abs_mul,abs_of_nonneg (bernoulli_tilt_variance_nonneg l s hl hu)]
  have hb:|1-6*bernoulliTiltVariance l s|≤1:=abs_le.mpr
    ⟨by linarith [bernoulli_tilt_variance_le_quarter l s],by linarith [bernoulli_tilt_variance_nonneg l s hl hu]⟩
  simpa using mul_le_mul_of_nonneg_left hb (bernoulli_tilt_variance_nonneg l s hl hu)

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_prob_compact_bound (l s B:ℝ) (hl:0≤l) (hu:l≤1)
    (hB:0≤B) (hlo:-B≤s) (hhi:s≤B) :
    bernoulliTiltProb l s≤Real.exp (2*B)*l := by
  have he1:Real.exp (-B)≤1:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
  have he2:Real.exp (-B)≤Real.exp s:=Real.exp_le_exp.mpr hlo
  have he3:Real.exp s≤Real.exp B:=Real.exp_le_exp.mpr hhi
  have hd:Real.exp (-B)≤bernoulliCumulantFactor l s:=by
    unfold bernoulliCumulantFactor
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he1),
      mul_nonneg hl (sub_nonneg.mpr he2)]
  have hp:0≤Real.exp (2*B)*l:=mul_nonneg (Real.exp_nonneg _) hl
  unfold bernoulliTiltProb
  apply (div_le_iff₀ (bernoulli_cumulant_factor_pos l s hl hu)).mpr
  calc
    l*Real.exp s≤l*Real.exp B:=mul_le_mul_of_nonneg_left he3 hl
    _=(Real.exp (2*B)*l)*Real.exp (-B):=by
      rw [mul_comm (Real.exp (2*B)) l,mul_assoc,←Real.exp_add]
      ring_nf
    _≤_:=mul_le_mul_of_nonneg_left hd hp

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_factor_hasDerivAt (l s:ℝ) :
    HasDerivAt (bernoulliCumulantFactor l) (l*Real.exp s) s := by
  unfold bernoulliCumulantFactor
  simpa using ((Real.hasDerivAt_exp s).const_mul l).const_add (1-l)

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_log_hasDerivAt (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    HasDerivAt (bernoulliCumulantTerm l) (bernoulliTiltProb l s) s := by
  unfold bernoulliCumulantTerm bernoulliTiltProb
  convert (Real.hasDerivAt_log (bernoulli_cumulant_factor_pos l s hl hu).ne').comp s
    (bernoulli_factor_hasDerivAt l s) using 1
  ring

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_prob_hasDerivAt (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    HasDerivAt (bernoulliTiltProb l) (bernoulliTiltVariance l s) s := by
  unfold bernoulliTiltVariance bernoulliTiltProb
  convert ((Real.hasDerivAt_exp s).const_mul l).div (bernoulli_factor_hasDerivAt l s)
    (bernoulli_cumulant_factor_pos l s hl hu).ne' using 1
  field_simp [(bernoulli_cumulant_factor_pos l s hl hu).ne']

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_variance_hasDerivAt (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    HasDerivAt (bernoulliTiltVariance l) (bernoulliTiltThird l s) s := by
  unfold bernoulliTiltThird
  have hd:=bernoulli_tilt_prob_hasDerivAt l s hl hu
  have he:=hd.mul ((hasDerivAt_const s (1:ℝ)).sub hd)
  convert he using 1
  simp only [Pi.sub_apply]
  ring

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_third_hasDerivAt (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    HasDerivAt (bernoulliTiltThird l) (bernoulliTiltFourth l s) s := by
  have hd:=bernoulli_tilt_prob_hasDerivAt l s hl hu
  have he:=bernoulli_tilt_variance_hasDerivAt l s hl hu
  have hh:=he.mul ((hasDerivAt_const s (1:ℝ)).sub (hd.const_mul 2))
  unfold bernoulliTiltFourth
  convert hh using 1
  simp only [Pi.sub_apply]
  unfold bernoulliTiltThird bernoulliTiltVariance
  ring

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_tilt_at_zero (l:ℝ) :
    bernoulliCumulantTerm l 0=0 ∧ bernoulliTiltProb l 0=l ∧
      bernoulliTiltVariance l 0=l*(1-l) ∧
      bernoulliTiltThird l 0=l*(1-l)*(1-2*l) ∧
      bernoulliTiltFourth l 0=l*(1-l)*(1-6*(l*(1-l))) := by
  have he:bernoulliCumulantFactor l 0=1:=by simp [bernoulliCumulantFactor]
  simp [bernoulliCumulantTerm,bernoulliTiltProb,bernoulliTiltVariance,bernoulliTiltThird,
    bernoulliTiltFourth,he]

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_factor_log_summable (p:ℕ→ℝ) (hp:Summable p) (s:ℝ) :
    Summable (fun j=>bernoulliCumulantTerm (p j) s) := by
  have hs:=Real.summable_log_one_add_of_summable (hp.mul_right (Real.exp s-1))
  refine hs.congr ?_
  intro j
  unfold bernoulliCumulantTerm bernoulliCumulantFactor
  congr 1
  ring


/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliCumulantSeries (p:ℕ→ℝ) (s:ℝ) : ℝ := ∑' j,bernoulliCumulantTerm (p j) s
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltSeries1 (p:ℕ→ℝ) (s:ℝ) : ℝ := ∑' j,bernoulliTiltProb (p j) s
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltSeries2 (p:ℕ→ℝ) (s:ℝ) : ℝ := ∑' j,bernoulliTiltVariance (p j) s
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltSeries3 (p:ℕ→ℝ) (s:ℝ) : ℝ := ∑' j,bernoulliTiltThird (p j) s
/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliTiltSeries4 (p:ℕ→ℝ) (s:ℝ) : ℝ := ∑' j,bernoulliTiltFourth (p j) s

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_series_derivative_from_compact_bound (p:ℕ→ℝ) (hp:Summable p)
    (f g:ℕ→ℝ→ℝ) (hf:∀ j s,HasDerivAt (f j) (g j s) s)
    (h0:Summable (fun j=>f j 0))
    (hbound:∀ j s B,0≤B→ -B≤s→s≤B→‖g j s‖≤Real.exp (2*B)*p j)
    (s:ℝ) : HasDerivAt (fun t=>∑' j,f j t) (∑' j,g j s) s := by
  let B:=|s|+1
  have hB:0<B:=by dsimp [B];positivity
  have hs:s∈Ioo (-B) B:=⟨by dsimp [B];linarith [neg_le_abs s],by dsimp [B];linarith [le_abs_self s]⟩
  have hzero:(0:ℝ)∈Ioo (-B) B:=⟨by linarith,hB⟩
  exact hasDerivAt_tsum_of_isPreconnected (hp.mul_left (Real.exp (2*B))) isOpen_Ioo
    isPreconnected_Ioo (fun j t _=>hf j t) (fun j t ht=>hbound j t B hB.le ht.1.le ht.2.le) hzero h0 hs

section Series
variable (p:ℕ→ℝ) (hp:Summable p) (hl:∀ j,0≤p j) (hu:∀ j,p j≤1)
include hp hl hu

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_series_hasDerivAt1 (s:ℝ) :
    HasDerivAt (bernoulliCumulantSeries p) (bernoulliTiltSeries1 p s) s := by
  apply bernoulli_series_derivative_from_compact_bound p hp
  · exact fun j t=>bernoulli_log_hasDerivAt (p j) t (hl j) (hu j)
  · simp_rw [(bernoulli_tilt_at_zero _).1]
    exact summable_zero
  · intro j t B hB hlo hhi
    rw [Real.norm_of_nonneg (bernoulli_tilt_prob_nonneg _ _ (hl j) (hu j))]
    exact bernoulli_tilt_prob_compact_bound _ _ _ (hl j) (hu j) hB hlo hhi

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_series_hasDerivAt2 (s:ℝ) :
    HasDerivAt (bernoulliTiltSeries1 p) (bernoulliTiltSeries2 p s) s := by
  apply bernoulli_series_derivative_from_compact_bound p hp
  · exact fun j t=>bernoulli_tilt_prob_hasDerivAt (p j) t (hl j) (hu j)
  · simp_rw [(bernoulli_tilt_at_zero _).2.1]
    exact hp
  · intro j t B hB hlo hhi
    rw [Real.norm_of_nonneg (bernoulli_tilt_variance_nonneg _ _ (hl j) (hu j))]
    exact (bernoulli_tilt_variance_le_prob _ _).trans
      (bernoulli_tilt_prob_compact_bound _ _ _ (hl j) (hu j) hB hlo hhi)

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_series_hasDerivAt3 (s:ℝ) :
    HasDerivAt (bernoulliTiltSeries2 p) (bernoulliTiltSeries3 p s) s := by
  apply bernoulli_series_derivative_from_compact_bound p hp
  · exact fun j t=>bernoulli_tilt_variance_hasDerivAt (p j) t (hl j) (hu j)
  · apply Summable.of_nonneg_of_le (fun j=>bernoulli_tilt_variance_nonneg _ _ (hl j) (hu j)) _ hp
    intro j
    exact (bernoulli_tilt_variance_le_prob _ _).trans_eq (bernoulli_tilt_at_zero _).2.1
  · intro j t B hB hlo hhi
    rw [Real.norm_eq_abs]
    exact ((bernoulli_tilt_third_abs_le_variance _ _ (hl j) (hu j)).trans
      (bernoulli_tilt_variance_le_prob _ _)).trans
      (bernoulli_tilt_prob_compact_bound _ _ _ (hl j) (hu j) hB hlo hhi)

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_series_hasDerivAt4 (s:ℝ) :
    HasDerivAt (bernoulliTiltSeries3 p) (bernoulliTiltSeries4 p s) s := by
  apply bernoulli_series_derivative_from_compact_bound p hp
  · exact fun j t=>bernoulli_tilt_third_hasDerivAt (p j) t (hl j) (hu j)
  · apply hp.of_norm_bounded
    intro j
    rw [Real.norm_eq_abs]
    exact ((bernoulli_tilt_third_abs_le_variance _ _ (hl j) (hu j)).trans
      (bernoulli_tilt_variance_le_prob _ _)).trans_eq (bernoulli_tilt_at_zero _).2.1
  · intro j t B hB hlo hhi
    rw [Real.norm_eq_abs]
    exact ((bernoulli_tilt_fourth_abs_le_variance _ _ (hl j) (hu j)).trans
      (bernoulli_tilt_variance_le_prob _ _)).trans
      (bernoulli_tilt_prob_compact_bound _ _ _ (hl j) (hu j) hB hlo hhi)

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_series_iteratedDeriv :
    iteratedDeriv 1 (bernoulliCumulantSeries p)=bernoulliTiltSeries1 p ∧
    iteratedDeriv 2 (bernoulliCumulantSeries p)=bernoulliTiltSeries2 p ∧
    iteratedDeriv 3 (bernoulliCumulantSeries p)=bernoulliTiltSeries3 p ∧
    iteratedDeriv 4 (bernoulliCumulantSeries p)=bernoulliTiltSeries4 p := by
  have h1:iteratedDeriv 1 (bernoulliCumulantSeries p)=bernoulliTiltSeries1 p:=by
    rw [show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
    funext s
    exact (bernoulli_cumulant_series_hasDerivAt1 p hp hl hu s).deriv
  have h2:iteratedDeriv 2 (bernoulliCumulantSeries p)=bernoulliTiltSeries2 p:=by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,h1]
    funext s
    exact (bernoulli_cumulant_series_hasDerivAt2 p hp hl hu s).deriv
  have h3:iteratedDeriv 3 (bernoulliCumulantSeries p)=bernoulliTiltSeries3 p:=by
    rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,h2]
    funext s
    exact (bernoulli_cumulant_series_hasDerivAt3 p hp hl hu s).deriv
  refine ⟨h1,h2,h3,?_⟩
  rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,h3]
  funext s
  exact (bernoulli_cumulant_series_hasDerivAt4 p hp hl hu s).deriv

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_series_zero_derivatives :
    iteratedDeriv 1 (bernoulliCumulantSeries p) 0=∑' j,p j ∧
    iteratedDeriv 2 (bernoulliCumulantSeries p) 0=∑' j,bernoulliSpectralVariance p j ∧
    iteratedDeriv 3 (bernoulliCumulantSeries p) 0=
      ∑' j,bernoulliSpectralVariance p j*(1-2*p j) ∧
    iteratedDeriv 4 (bernoulliCumulantSeries p) 0=
      ∑' j,bernoulliSpectralVariance p j*(1-6*bernoulliSpectralVariance p j) := by
  obtain ⟨h1,h2,h3,h4⟩:=bernoulli_cumulant_series_iteratedDeriv p hp hl hu
  rw [h1,h2,h3,h4]
  unfold bernoulliTiltSeries1 bernoulliTiltSeries2 bernoulliTiltSeries3 bernoulliTiltSeries4 bernoulliSpectralVariance
  simp_rw [(bernoulli_tilt_at_zero _).2.1,(bernoulli_tilt_at_zero _).2.2.1,
    (bernoulli_tilt_at_zero _).2.2.2.1,(bernoulli_tilt_at_zero _).2.2.2.2]
  simp

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_cumulant_series_zero_bounds :
    |iteratedDeriv 3 (bernoulliCumulantSeries p) 0|≤∑' j,bernoulliSpectralVariance p j ∧
    |iteratedDeriv 4 (bernoulliCumulantSeries p) 0|≤∑' j,bernoulliSpectralVariance p j := by
  obtain ⟨_,_,h3,h4⟩:=bernoulli_cumulant_series_iteratedDeriv p hp hl hu
  rw [h3,h4]
  have hv:Summable (bernoulliSpectralVariance p):=by
    apply Summable.of_nonneg_of_le (fun j=>mul_nonneg (hl j) (sub_nonneg.mpr (hu j))) _ hp
    intro j
    change p j*(1-p j)≤p j
    nlinarith [sq_nonneg (p j)]
  have h3b(j:ℕ):‖bernoulliTiltThird (p j) 0‖≤bernoulliSpectralVariance p j:=by
    rw [Real.norm_eq_abs]
    exact (bernoulli_tilt_third_abs_le_variance _ _ (hl j) (hu j)).trans_eq (bernoulli_tilt_at_zero _).2.2.1
  have h4b(j:ℕ):‖bernoulliTiltFourth (p j) 0‖≤bernoulliSpectralVariance p j:=by
    rw [Real.norm_eq_abs]
    exact (bernoulli_tilt_fourth_abs_le_variance _ _ (hl j) (hu j)).trans_eq (bernoulli_tilt_at_zero _).2.2.1
  have h3s:Summable (fun j=>‖bernoulliTiltThird (p j) 0‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) h3b hv
  have h4s:Summable (fun j=>‖bernoulliTiltFourth (p j) 0‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) h4b hv
  unfold bernoulliTiltSeries3 bernoulliTiltSeries4
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact ⟨(norm_tsum_le_tsum_norm h3s).trans (h3s.tsum_le_tsum h3b hv),
    (norm_tsum_le_tsum_norm h4s).trans (h4s.tsum_le_tsum h4b hv)⟩

end Series


/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
def bernoulliActualCumulant {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ) (s:ℝ) : ℝ :=
  Real.log (∫ ω,Real.exp (s*(bernoulliSpectralTotalNat X ω:ℝ)) ∂μ)

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_total_real_power_integrable_nonneg (hp:Summable p) (R:ℝ) (hR:0≤R) :
    Integrable (fun ω=>R^bernoulliSpectralTotalNat X ω) μ := by
  let B:=max 1 R
  apply (bernoulli_total_real_power_integrable h hp B (le_max_left _ _)).mono'
    ((measurable_of_countable (fun n:ℕ=>R^n)).comp_aemeasurable
      (bernoulli_total_nat_aemeasurable h hp)).aestronglyMeasurable
  exact Eventually.of_forall fun ω=>by
    change ‖R^bernoulliSpectralTotalNat X ω‖≤B^bernoulliSpectralTotalNat X ω
    rw [Real.norm_of_nonneg (pow_nonneg hR _)]
    exact pow_le_pow_left₀ hR (le_max_right 1 R) _

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_actual_mgf_eq_exp_series (hp:Summable p) (s:ℝ) :
    (∫ ω,Real.exp (s*(bernoulliSpectralTotalNat X ω:ℝ)) ∂μ)=
      Real.exp (bernoulliCumulantSeries p s) := by
  let R:=Real.exp s
  have hR:0<R:=Real.exp_pos s
  have hi:Integrable (fun ω=>R^bernoulliSpectralTotalNat X ω) μ:=
    bernoulli_total_real_power_integrable_nonneg h hp R hR.le
  have hreal:Tendsto (fun J=>∏ j∈Finset.range J,bernoulliCumulantFactor (p j) s) atTop
       (𝓝 (Real.exp (bernoulliCumulantSeries p s))) :=
    (Real.hasProd_of_hasSum_log (fun j=>bernoulli_cumulant_factor_pos (p j) s (h.p_nonneg j) (h.p_le_one j))
      (bernoulli_factor_log_summable p hp s).hasSum).tendsto_prod_nat
  have hc: Tendsto (fun J=>((∏ j∈Finset.range J,bernoulliCumulantFactor (p j) s:ℝ):ℂ)) atTop
      (𝓝 ((Real.exp (bernoulliCumulantSeries p s):ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hreal
  have he(J:ℕ):((∏ j∈Finset.range J,bernoulliCumulantFactor (p j) s:ℝ):ℂ)=
      ∏ j∈Finset.range J,(1+((R:ℂ)-1)*(p j:ℂ)):=by
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    unfold bernoulliCumulantFactor R
    push_cast
    ring
  simp_rw [he] at hc
  have hpgf:=bernoulli_partial_pgf_tendsto h hp (R:ℂ)
  simp_rw [bernoulli_partial_pgf h] at hpgf
  have hlimit:=tendsto_nhds_unique hpgf hc
  unfold bernoulliSpectralPGF at hlimit
  have hz:(fun ω=>(R:ℂ)^bernoulliSpectralTotalNat X ω)=fun ω=>Complex.ofRealCLM (R^bernoulliSpectralTotalNat X ω):=by
    funext ω
    simp
  rw [hz,Complex.ofRealCLM.integral_comp_comm hi] at hlimit
  have hpow:(∫ ω,R^bernoulliSpectralTotalNat X ω ∂μ)=Real.exp (bernoulliCumulantSeries p s):=
    Complex.ofReal_inj.mp hlimit
  rw [←hpow]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω=>by
    change Real.exp (s*(bernoulliSpectralTotalNat X ω:ℝ))=Real.exp s^bernoulliSpectralTotalNat X ω
    rw [mul_comm,Real.exp_nat_mul]

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_actual_cumulant_eq_series (hp:Summable p) :
    bernoulliActualCumulant μ X=bernoulliCumulantSeries p := by
  funext s
  unfold bernoulliActualCumulant
  rw [bernoulli_actual_mgf_eq_exp_series h hp s,Real.log_exp]

/-- Math Workspace anchor: h-905c6ac5f3b835d5。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem bernoulli_actual_source_prop333 (hp:Summable p) :
    iteratedDeriv 1 (bernoulliActualCumulant μ X) 0=∑' j,p j ∧
    iteratedDeriv 2 (bernoulliActualCumulant μ X) 0=∑' j,bernoulliSpectralVariance p j ∧
    iteratedDeriv 3 (bernoulliActualCumulant μ X) 0=
      ∑' j,bernoulliSpectralVariance p j*(1-2*p j) ∧
    iteratedDeriv 4 (bernoulliActualCumulant μ X) 0=
      ∑' j,bernoulliSpectralVariance p j*(1-6*bernoulliSpectralVariance p j) ∧
    |iteratedDeriv 3 (bernoulliActualCumulant μ X) 0|≤∑' j,bernoulliSpectralVariance p j ∧
    |iteratedDeriv 4 (bernoulliActualCumulant μ X) 0|≤∑' j,bernoulliSpectralVariance p j := by
  rw [bernoulli_actual_cumulant_eq_series h hp]
  obtain ⟨h1,h2,h3,h4⟩:=bernoulli_cumulant_series_zero_derivatives p hp h.p_nonneg h.p_le_one
  obtain ⟨h3b,h4b⟩:=bernoulli_cumulant_series_zero_bounds p hp h.p_nonneg h.p_le_one
  exact ⟨h1,h2,h3,h4,h3b,h4b⟩

end Actual

open unitInterval
open scoped unitInterval

/-- Math Workspace anchor: h-a7a2a273a15d2798。真实 Bernoulli 累积母函数与四阶导数。 -/
def quarterBernoulliProbReal (j:ℕ) : ℝ := if j=0 then 1/4 else 0
/-- Math Workspace anchor: h-a7a2a273a15d2798。真实 Bernoulli 累积母函数与四阶导数。 -/
def quarterBernoulliProb (j:ℕ) : I :=
  ⟨quarterBernoulliProbReal j,by unfold quarterBernoulliProbReal;split <;> norm_num⟩

/-- Math Workspace anchor: h-a7a2a273a15d2798。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem quarter_bernoulli_family :
    IndependentBernoulliSpectrum (spectralBernoulliProduct quarterBernoulliProb)
      spectralBernoulliCoordinate quarterBernoulliProbReal :=
  spectral_bernoulli_actual_family quarterBernoulliProb

/-- Math Workspace anchor: h-a7a2a273a15d2798。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem quarter_bernoulli_prob_summable : Summable quarterBernoulliProbReal :=
  summable_of_ne_finset_zero (s:={0}) (fun j hj=>by
    have hz:j≠0:=by simpa using hj
    simp [quarterBernoulliProbReal,hz])

/-- Math Workspace anchor: h-a7a2a273a15d2798。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem quarter_bernoulli_actual_cumulant :
    bernoulliActualCumulant (spectralBernoulliProduct quarterBernoulliProb) spectralBernoulliCoordinate=
      fun s=>Real.log (3/4+Real.exp s/4) := by
  rw [bernoulli_actual_cumulant_eq_series quarter_bernoulli_family quarter_bernoulli_prob_summable]
  funext s
  unfold bernoulliCumulantSeries
  rw [tsum_eq_sum (s:={0}) (fun j hj=>by
    have he:quarterBernoulliProbReal j=0:=by
      have hz:j≠0:=by simpa using hj
      simp [quarterBernoulliProbReal,hz]
    simp [he,bernoulliCumulantTerm,bernoulliCumulantFactor])]
  simp [quarterBernoulliProbReal,bernoulliCumulantTerm,bernoulliCumulantFactor]
  congr 1
  ring

/-- Math Workspace anchor: h-a7a2a273a15d2798。真实 Bernoulli 累积母函数与四阶导数。 -/
theorem quarter_bernoulli_source_ex333 :
    iteratedDeriv 1 (fun s:ℝ=>Real.log (3/4+Real.exp s/4)) 0=1/4 ∧
    iteratedDeriv 2 (fun s:ℝ=>Real.log (3/4+Real.exp s/4)) 0=3/16 ∧
    iteratedDeriv 3 (fun s:ℝ=>Real.log (3/4+Real.exp s/4)) 0=3/32 ∧
    iteratedDeriv 4 (fun s:ℝ=>Real.log (3/4+Real.exp s/4)) 0= -3/128 := by
  have ha:=bernoulli_actual_source_prop333 quarter_bernoulli_family quarter_bernoulli_prob_summable
  rw [quarter_bernoulli_actual_cumulant] at ha
  obtain ⟨h1,h2,h3,h4,_,_⟩:=ha
  have ez(j:ℕ) (hj:j∉({0}:Finset ℕ)):quarterBernoulliProbReal j=0:=by
    have hne:j≠0:=by simpa using hj
    simp [quarterBernoulliProbReal,hne]
  rw [h1,h2,h3,h4]
  rw [tsum_eq_sum (s:={0}) (fun j hj=>ez j hj),
    tsum_eq_sum (s:={0}) (f:=bernoulliSpectralVariance quarterBernoulliProbReal)
      (fun j hj=>by simp [bernoulliSpectralVariance,ez j hj]),
    tsum_eq_sum (s:={0}) (f:=fun j=>bernoulliSpectralVariance quarterBernoulliProbReal j*(1-2*quarterBernoulliProbReal j))
      (fun j hj=>by simp [bernoulliSpectralVariance,ez j hj]),
    tsum_eq_sum (s:={0}) (f:=fun j=>bernoulliSpectralVariance quarterBernoulliProbReal j*(1-6*bernoulliSpectralVariance quarterBernoulliProbReal j))
      (fun j hj=>by simp [bernoulliSpectralVariance,ez j hj])]
  norm_num [quarterBernoulliProbReal,bernoulliSpectralVariance]

end MathLibrary.OpticalCoherence
