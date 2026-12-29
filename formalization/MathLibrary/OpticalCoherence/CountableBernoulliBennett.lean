import MathLibrary.OpticalCoherence.CountableBernoulliTiltVariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
def bennettRate (x:ℝ) : ℝ := (1+x)*Real.log (1+x)-x

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem real_second_derivative_nonneg_from_zero
    (F F1 F2:ℝ→ℝ) (hF:∀ t,HasDerivAt F (F1 t) t)
    (hF1:∀ t,HasDerivAt F1 (F2 t) t)
    (hF0:F 0=0) (hF10:F1 0=0) (hn:∀ t,0≤t→0≤F2 t)
    (s:ℝ) (hs:0≤s) : 0≤F s := by
  have hdf:Differentiable ℝ F:=fun x=>(hF x).differentiableAt
  have hdf1:Differentiable ℝ F1:=fun x=>(hF1 x).differentiableAt
  have hm1:MonotoneOn F1 (Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hdf1.continuous.continuousOn hdf1.differentiableOn
    intro x hx
    rw [(hF1 x).deriv]
    exact hn x (interior_subset hx)
  have hnonneg(t:ℝ) (ht:0≤t):0≤F1 t:=by
    rw [←hF10]
    exact hm1 (show (0:ℝ)∈Ici 0 by simp) ht ht
  have hm:MonotoneOn F (Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hdf.continuous.continuousOn hdf.differentiableOn
    intro x hx
    rw [(hF x).deriv]
    exact hnonneg x (interior_subset hx)
  rw [←hF0]
  exact hm (show (0:ℝ)∈Ici 0 by simp) hs hs

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
def bernoulliCenteredCount {Ω:Type*} (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (ω:Ω) : ℝ :=
  (bernoulliSpectralTotalNat X ω:ℝ)-(∑' j,p j)

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_cumulant_hasDerivAt (hp:Summable p) (s:ℝ) :
    HasDerivAt (bernoulliActualCenteredCumulant μ X p) (bernoulliTiltSeries1 p s-(∑' j,p j)) s := by
  rw [bernoulli_actual_centered_cumulant_eq h hp]
  simpa only [id_eq,one_mul] using ((bernoulli_cumulant_series_hasDerivAt1 p hp h.p_nonneg h.p_le_one s).sub
    ((hasDerivAt_id s).mul_const (∑' j,p j)))

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_cumulant_first_hasDerivAt (hp:Summable p) (s:ℝ) :
    HasDerivAt (fun t=>bernoulliTiltSeries1 p t-(∑' j,p j)) (bernoulliTiltSeries2 p s) s :=
  (bernoulli_cumulant_series_hasDerivAt2 p hp h.p_nonneg h.p_le_one s).sub_const _

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_cumulant_zero (hp:Summable p) :
    bernoulliActualCenteredCumulant μ X p 0=0 := by
  rw [bernoulli_actual_centered_cumulant_eq h hp]
  unfold bernoulliCumulantSeries
  simp_rw [(bernoulli_tilt_at_zero _).1]
  simp

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] h in
/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_cumulant_first_zero :
    bernoulliTiltSeries1 p 0-(∑' j,p j)=0 := by
  unfold bernoulliTiltSeries1
  simp_rw [(bernoulli_tilt_at_zero _).2.1]
  exact sub_self _

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_cumulant_bennett_sign (hp:Summable p) (e s:ℝ)
    (he:|e|=1) (he2:e^2=1) (hs:0≤s) :
    bernoulliActualCenteredCumulant μ X p (e*s)≤
      (∑' j,bernoulliSpectralVariance p j)*(Real.exp s-1-s) := by
  let G:=bernoulliActualCenteredCumulant μ X p
  let G1:=fun t=>bernoulliTiltSeries1 p t-(∑' j,p j)
  let G2:=bernoulliTiltSeries2 p
  let D:=∑' j,bernoulliSpectralVariance p j
  let F:=fun t=>D*(Real.exp t-1-t)-G (e*t)
  let F1:=fun t=>D*(Real.exp t-1)-e*G1 (e*t)
  let F2:=fun t=>D*Real.exp t-G2 (e*t)
  have hF(t:ℝ):HasDerivAt F (F1 t) t:=by
    have ha:HasDerivAt (fun t=>D*(Real.exp t-1-t)) (D*(Real.exp t-1)) t:=by
      simpa only [id_eq,sub_zero] using (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).const_mul D
    have hb:HasDerivAt (fun t=>G (e*t)) (e*G1 (e*t)) t:=by
      have hc:HasDerivAt (fun x:ℝ=>e*x) e t:=by
        simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul e
      convert (bernoulli_centered_cumulant_hasDerivAt h hp (e*t)).comp t hc using 1
      unfold G1
      ring_nf
    exact ha.sub hb
  have hF1(t:ℝ):HasDerivAt F1 (F2 t) t:=by
    have ha:HasDerivAt (fun t=>D*(Real.exp t-1)) (D*Real.exp t) t:=
      ((Real.hasDerivAt_exp t).sub_const 1).const_mul D
    have hc:HasDerivAt (fun x:ℝ=>e*x) e t:=by
      simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul e
    have hb:HasDerivAt (fun t=>e*G1 (e*t)) (G2 (e*t)) t:=by
      convert ((bernoulli_centered_cumulant_first_hasDerivAt h hp (e*t)).comp t hc).const_mul e using 1
      change G2 (e*t)=e*(G2 (e*t)*e)
      rw [show e*(G2 (e*t)*e)=e^2*G2 (e*t) by ring_nf,he2,one_mul]
    exact ha.sub hb
  have hF0:F 0=0:=by
    unfold F G
    simp [bernoulli_centered_cumulant_zero h hp]
  have hF10:F1 0=0:=by
    unfold F1 G1
    simp [bernoulli_centered_cumulant_first_zero (p:=p)]
  have hnon(t:ℝ) (ht:0≤t):0≤F2 t:=by
    have hb: G2 (e*t)≤Real.exp |e*t| * D:=
      (bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one (e*t)).2
    have habs:|e*t|=t:=by rw [abs_mul,he,abs_of_nonneg ht,one_mul]
    rw [habs] at hb
    unfold F2
    linarith
  have hf:=real_second_derivative_nonneg_from_zero F F1 F2 hF hF1 hF0 hF10 hnon s hs
  exact sub_nonneg.mp hf

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_cumulant_bennett_bound (hp:Summable p) (s:ℝ) :
    bernoulliActualCenteredCumulant μ X p s≤
      (∑' j,bernoulliSpectralVariance p j)*(Real.exp |s|-1-|s|) := by
  by_cases hs:0≤s
  · rw [abs_of_nonneg hs]
    simpa using bernoulli_centered_cumulant_bennett_sign h hp 1 s (by norm_num) (by norm_num) hs
  · have hneg:s≤0:=le_of_not_ge hs
    rw [abs_of_nonpos hneg]
    have he:=bernoulli_centered_cumulant_bennett_sign h hp (-1) (-s) (by norm_num) (by norm_num) (by linarith)
    simpa using he

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_exp_integrable (hp:Summable p) (s:ℝ) :
    Integrable (fun ω=>Real.exp (s*bernoulliCenteredCount X p ω)) μ := by
  have he:(fun ω=>Real.exp (s*bernoulliCenteredCount X p ω))=
    fun ω=>Real.exp (-s*(∑' j,p j))*(Real.exp s)^bernoulliSpectralTotalNat X ω:=by
    funext ω
    unfold bernoulliCenteredCount
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    ring_nf
  rw [he]
  exact (bernoulli_total_real_power_integrable_nonneg h hp _ (Real.exp_nonneg s)).const_mul _

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_exp_integral (hp:Summable p) (s:ℝ) :
    (∫ ω,Real.exp (s*bernoulliCenteredCount X p ω) ∂μ)=Real.exp (bernoulliActualCenteredCumulant μ X p s) := by
  have he:(fun ω=>Real.exp (s*bernoulliCenteredCount X p ω))=
    fun ω=>Real.exp (-s*(∑' j,p j))*Real.exp (s*(bernoulliSpectralTotalNat X ω:ℝ)):=by
    funext ω
    unfold bernoulliCenteredCount
    rw [←Real.exp_add]
    congr 1
    ring_nf
  rw [he,integral_const_mul,bernoulli_actual_mgf_eq_exp_series h hp s,
    bernoulli_actual_centered_cumulant_eq h hp,←Real.exp_add]
  congr 1
  ring_nf

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_tail_markov (hp:Summable p) (e s z:ℝ) (hs:0<s) :
    μ.real {ω|z≤e*bernoulliCenteredCount X p ω}≤
      Real.exp (bernoulliActualCenteredCumulant μ X p (s*e)-s*z) := by
  have hm:=mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (f:=fun ω=>Real.exp ((s*e)*bernoulliCenteredCount X p ω))
    (Eventually.of_forall fun ω=>Real.exp_nonneg _) (bernoulli_centered_exp_integrable h hp (s*e))
    (Real.exp (s*z))
  have he:{ω|Real.exp (s*z)≤Real.exp ((s*e)*bernoulliCenteredCount X p ω)}=
    {ω|z≤e*bernoulliCenteredCount X p ω}:=by
    ext ω
    simp only [Set.mem_setOf_eq,Real.exp_le_exp,mul_assoc]
    constructor
    · intro hh
      exact le_of_mul_le_mul_left hh hs
    · intro hh
      exact mul_le_mul_of_nonneg_left hh hs.le
  rw [he,bernoulli_centered_exp_integral h hp (s*e)] at hm
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  simpa [mul_comm] using hm

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_tail_bennett_sign (hp:Summable p) (e z:ℝ)
    (he:|e|=1) (he2:e^2=1) (hz:0<z) (hD:0<∑' j,bernoulliSpectralVariance p j) :
    μ.real {ω|z≤e*bernoulliCenteredCount X p ω}≤
      Real.exp (-(∑' j,bernoulliSpectralVariance p j)*bennettRate (z/(∑' j,bernoulliSpectralVariance p j))) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let s:=Real.log (1+z/D)
  have hD':0<D:=hD
  have hpos:0<1+z/D:=by positivity
  have hs:0<s:=Real.log_pos (by have hh:=div_pos hz hD';linarith)
  have hG:=bernoulli_centered_cumulant_bennett_sign h hp e s he he2 hs.le
  have hm:=bernoulli_centered_tail_markov h hp e s z hs
  refine hm.trans (Real.exp_le_exp.mpr ?_)
  rw [mul_comm s e]
  calc
    _≤D*(Real.exp s-1-s)-s*z:=sub_le_sub_right hG _
    _= -D*bennettRate (z/D):=by
      unfold s bennettRate
      rw [Real.exp_log hpos]
      field_simp [hD'.ne']
      ring_nf

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_source_prop343 (hp:Summable p) (z:ℝ)
    (hz:0<z) (hD:0<∑' j,bernoulliSpectralVariance p j) :
    μ.real {ω|z≤|bernoulliCenteredCount X p ω|}≤
      2*Real.exp (-(∑' j,bernoulliSpectralVariance p j)*bennettRate (z/(∑' j,bernoulliSpectralVariance p j))) := by
  have hpos:=bernoulli_centered_tail_bennett_sign h hp 1 z (by norm_num) (by norm_num) hz hD
  have hneg:=bernoulli_centered_tail_bennett_sign h hp (-1) z (by norm_num) (by norm_num) hz hD
  simp only [one_mul] at hpos
  simp only [neg_one_mul] at hneg
  have he:{ω|z≤|bernoulliCenteredCount X p ω|}=
    {ω|z≤bernoulliCenteredCount X p ω}∪{ω|z≤ -bernoulliCenteredCount X p ω}:=by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union]
    by_cases hs:0≤bernoulliCenteredCount X p ω
    · rw [abs_of_nonneg hs]
      constructor
      · exact Or.inl
      · intro h'
        rcases h' with h'|h' <;> linarith
    · have hs':bernoulliCenteredCount X p ω≤0:=le_of_not_ge hs
      rw [abs_of_nonpos hs']
      constructor
      · exact Or.inr
      · intro h'
        rcases h' with h'|h' <;> linarith
  rw [he]
  exact (measureReal_union_le _ _).trans (by linarith [hpos,hneg])

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_spectral_total_variance_pos (hp:Summable p) (j:ℕ)
    (hj:0<p j) (hj':p j<1) : 0<∑' i,bernoulliSpectralVariance p i := by
  have hv:=bernoulli_spectral_variance_summable h hp
  have he:bernoulliSpectralVariance p j≤∑' i,bernoulliSpectralVariance p i:=by
    simpa using hv.sum_le_tsum ({j}:Finset ℕ) (fun i _=>bernoulli_spectral_variance_nonneg h i)
  exact (mul_pos hj (sub_pos.mpr hj')).trans_le he

/-- Math Workspace anchor: h-bbf87f53c6879262。实际可数 Bernoulli 全尺度 Bennett 浓缩。 -/
theorem bernoulli_centered_source_prop343_nontrivial (hp:Summable p) (z:ℝ)
    (hz:0<z) (j:ℕ) (hj:0<p j) (hj':p j<1) :
    μ.real {ω|z≤|bernoulliCenteredCount X p ω|}≤
      2*Real.exp (-(∑' j,bernoulliSpectralVariance p j)*bennettRate (z/(∑' j,bernoulliSpectralVariance p j))) :=
  bernoulli_centered_source_prop343 h hp z hz (bernoulli_spectral_total_variance_pos h hp j hj hj')

end Actual
end MathLibrary.OpticalCoherence
