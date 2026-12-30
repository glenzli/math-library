import MathLibrary.AnalyticCombinatorics.InvolutionParityGaussianLimit

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- The genuine probability of the exact centered one-deviation
event, summed over actual finite fixed-count masses. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
def involutionCentralEvent (u : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ f∈range (n+1),if |(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|≤ involutionSaddleDeviation u n
    then involutionFixedCountMass n f u else 0

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
def involutionCentralGrid (u : ℝ≥0) (n : ℕ) : Finset ℕ :=
  (involutionSaddleGridSupport n).filter (fun f=>|involutionSaddleZ u n f|≤1)

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralGrid_iff (u : ℝ≥0) (n f : ℕ) :
    f∈involutionCentralGrid u n ↔ f∈involutionSaddleGridSupport n ∧ |involutionSaddleZ u n f|≤1 := by
  simp [involutionCentralGrid]

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralGrid_window (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) (f : ℕ) :
    |involutionSaddleZ u n f|≤1 ↔
    |(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|≤ involutionSaddleDeviation u n := by
  have hs:=involutionSaddleDeviation_pos u hu n hn
  change |((f:ℝ)-(involutionSaddleAlpha u n:ℝ))/involutionSaddleDeviation u n|≤1 ↔ _
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul]

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralEvent_sum (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) :
    involutionCentralEvent u n=∑ f∈involutionCentralGrid u n,involutionFixedCountMass n f u := by
  unfold involutionCentralEvent involutionCentralGrid involutionSaddleGridSupport
  rw [Finset.filter_filter,Finset.sum_filter]
  apply sum_congr rfl
  intro f hf
  simp only [involutionCentralGrid_window u hu n hn f]
  by_cases hp : f%2=n%2
  · simp [hp]
  · rw [involutionSaddleMass_outside u hu n hn f (by omega)]
    simp [hp]

/-- Step interpolation for arbitrary sampled weights on the actual
central parity grid. Only this bounded interval is used in the exercise. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
def involutionCentralStepFunction (u : ℝ≥0) (n : ℕ) (g : ℝ→ℝ) (x : ℝ) : ℝ :=
  ∑ f∈involutionCentralGrid u n,(involutionSaddleCell u n f).indicator
    (fun _=>g (involutionSaddleZ u n f)) x

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralStep_measurable (u : ℝ≥0) (n : ℕ) (g : ℝ→ℝ) :
    Measurable (involutionCentralStepFunction u n g) := by
  unfold involutionCentralStepFunction
  exact Finset.measurable_sum _ (fun _ _=>measurable_const.indicator measurableSet_Ico)

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralStep_integrable (u : ℝ≥0) (n : ℕ) (g : ℝ→ℝ) :
    Integrable (involutionCentralStepFunction u n g) := by
  unfold involutionCentralStepFunction
  exact integrable_finset_sum _ (fun f _=>involutionSaddleIndicator_integrable u n f _)

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralStep_integral (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) (g : ℝ→ℝ) :
    (∫ x,involutionCentralStepFunction u n g x)=
      ∑ f∈involutionCentralGrid u n,involutionSaddleStep u n*g (involutionSaddleZ u n f) := by
  have hs : 0< involutionSaddleStep u n:=div_pos (by norm_num) (involutionSaddleDeviation_pos u hu n hn)
  unfold involutionCentralStepFunction
  rw [integral_finset_sum _ (fun f _=>involutionSaddleIndicator_integrable u n f _)]
  apply sum_congr rfl
  intro f hf
  rw [integral_indicator_const _ (show MeasurableSet (involutionSaddleCell u n f) from measurableSet_Ico),
    involutionSaddleCell,Real.volume_real_Ico_of_le (by linarith : involutionSaddleZ u n f≤
      involutionSaddleZ u n f+involutionSaddleStep u n),smul_eq_mul,add_sub_cancel_left]

/-- Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralStep_eval (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) (g : ℝ→ℝ) (x : ℝ) :
    involutionCentralStepFunction u n g x=
      if involutionSaddleGridIndex u n x∈involutionCentralGrid u n ∧
        x∈involutionSaddleCell u n (involutionSaddleGridIndex u n x)
      then g (involutionSaddleRound u n x) else 0 := by
  let f:=involutionSaddleGridIndex u n x
  unfold involutionCentralStepFunction
  by_cases h : f∈involutionCentralGrid u n ∧ x∈involutionSaddleCell u n f
  · rw [if_pos h,sum_eq_single f]
    · rw [indicator_of_mem h.2]
      rfl
    · intro k hk hne
      rw [indicator_of_notMem]
      intro hcell
      have hp := ((involutionSaddleGridSupport_iff n k).1 ((involutionCentralGrid_iff u n k).1 hk).1).2
      exact hne (involutionSaddleCell_index u hu n hn k hp x hcell).symm
    · exact fun hnf=>False.elim (hnf h.1)
  · rw [if_neg h]
    apply sum_eq_zero
    intro k hk
    rw [indicator_of_notMem]
    intro hcell
    have hp := ((involutionSaddleGridSupport_iff n k).1 ((involutionCentralGrid_iff u n k).1 hk).1).2
    have he := involutionSaddleCell_index u hu n hn k hp x hcell
    apply h
    rw [show f=k from he]
    exact ⟨hk,hcell⟩

/-- All central cells are disjoint and lie in [-1,1+mesh]; hence
the number of correct-parity counts is at most sqrt(alpha)+1. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralGrid_card (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) :
    ((involutionCentralGrid u n).card:ℝ)≤ involutionSaddleDeviation u n+1 := by
  let s:=involutionSaddleStep u n
  let v:=involutionSaddleDeviation u n
  have hv : 0< v:=involutionSaddleDeviation_pos u hu n hn
  have hs : 0< s:=div_pos (by norm_num) hv
  let J:=Icc (-1:ℝ) (1+s)
  have hJ : MeasurableSet J:=measurableSet_Icc
  have hbound (x : ℝ) : involutionCentralStepFunction u n (fun _=>1) x≤ J.indicator (fun _=>1) x := by
    rw [involutionCentralStep_eval u hu n hn]
    split
    · rename_i h
      have hwin:=abs_le.mp ((involutionCentralGrid_iff u n _).1 h.1).2
      have hc:=h.2
      change involutionSaddleRound u n x≤ x ∧ x< involutionSaddleRound u n x+s at hc
      change -1≤ involutionSaddleRound u n x ∧ involutionSaddleRound u n x≤1 at hwin
      have hx : x∈J:=by change -1≤ x ∧ x≤1+s; constructor <;> linarith [hc.1,hc.2,hwin.1,hwin.2]
      rw [indicator_of_mem hx]
    · exact indicator_nonneg (fun _ _=>(show (0:ℝ)≤1 by norm_num)) _
  have hI : Integrable (J.indicator (fun _=>(1:ℝ))) := by
    rw [integrable_indicator_iff hJ]
    exact integrableOn_const (by unfold J; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hi:=integral_mono (involutionCentralStep_integrable u n (fun _=>1)) hI hbound
  rw [involutionCentralStep_integral u hu n hn,integral_indicator_const _ hJ] at hi
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul,smul_eq_mul] at hi
  change ((involutionCentralGrid u n).card:ℝ)*s≤ volume.real J at hi
  rw [show J=Icc (-1:ℝ) (1+s) by rfl,Real.volume_real_Icc_of_le (by linarith : (-1:ℝ)≤1+s)] at hi
  change ((involutionCentralGrid u n).card:ℝ)*(2/v)≤1+2/v-(-1) at hi
  have hh := mul_le_mul_of_nonneg_right hi hv.le
  field_simp [hv.ne'] at hh
  linarith

/-- The factor 2 is exactly the step of the feasible lattice, not an
extra multiplier on the limiting integral. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentral_local_error (u : ℝ≥0) (hu : 0< u) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ f∈involutionCentralGrid u n,
      |involutionFixedCountMass n f u-involutionSaddleStep u n*
        gaussianPDFReal 0 1 (involutionSaddleZ u n f)|<ε/involutionSaddleDeviation u n := by
  have h := involutionSaddle_localUniform u hu 1 ε (by norm_num) hε
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro f hf
  have hp:=(involutionSaddleGridSupport_iff n f).1 ((involutionCentralGrid_iff u n f).1 hf).1
  have hwin:=(involutionCentralGrid_window u hu n (by omega) f).1 ((involutionCentralGrid_iff u n f).1 hf).2
  have he:=hn f hp.2 (by simpa only [one_mul] using hwin)
  let v:=involutionSaddleDeviation u n
  have hv : 0< v:=involutionSaddleDeviation_pos u hu n (by omega)
  have hE : |v*involutionFixedCountMass n f u-2*gaussianPDFReal 0 1 (involutionSaddleZ u n f)|<ε:=he
  change |involutionFixedCountMass n f u-(2/v)*gaussianPDFReal 0 1 (involutionSaddleZ u n f)|<ε/v
  rw [show involutionFixedCountMass n f u-2/v*gaussianPDFReal 0 1 (involutionSaddleZ u n f)=
    (v*involutionFixedCountMass n f u-2*gaussianPDFReal 0 1 (involutionSaddleZ u n f))/v by field_simp [hv.ne']]
  rw [abs_div,abs_of_pos hv]
  exact div_lt_div_of_pos_right hE hv

/-- Actual Riemann main sum with mesh 2/sqrt(alpha). Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
def involutionCentralRiemann (u : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ f∈involutionCentralGrid u n,involutionSaddleStep u n*gaussianPDFReal 0 1 (involutionSaddleZ u n f)

/-- Uniform local error times O(sqrt(alpha)) feasible points is o(1).
This never invokes weak convergence or moments of F. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentral_error_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (fun n=>involutionCentralEvent u n-involutionCentralRiemann u n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL:=involutionCentral_local_error u hu (ε/3) (by positivity)
  filter_upwards [hL,(involutionSaddleDeviation_atTop u hu).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℕ)] with n hn hv hn1
  let v:=involutionSaddleDeviation u n
  have hv0 : 0< v:=by linarith
  have hcard:=involutionCentralGrid_card u hu n (by omega)
  rw [Real.dist_eq,sub_zero,involutionCentralEvent_sum u hu n (by omega),involutionCentralRiemann,←sum_sub_distrib]
  calc
    _ ≤ (∑ f∈involutionCentralGrid u n,|involutionFixedCountMass n f u-involutionSaddleStep u n*
        gaussianPDFReal 0 1 (involutionSaddleZ u n f)|) := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (involutionCentralGrid u n)
        (fun f=>involutionFixedCountMass n f u-involutionSaddleStep u n*
          gaussianPDFReal 0 1 (involutionSaddleZ u n f))
    _ ≤ (∑ _∈involutionCentralGrid u n,ε/3/v) :=
      sum_le_sum (fun f hf=>(hn f hf).le)
    _ = ((involutionCentralGrid u n).card:ℝ)*(ε/3/v) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*(ε/3) :=by
      have h1 : ((involutionCentralGrid u n).card:ℝ)≤2*v:=by linarith [hcard]
      calc
        _ ≤ (2*v)*(ε/3/v):=mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _:=by field_simp [hv0.ne']
    _ < ε :=by linarith

/-- Directly on the fixed bounded interval, the parity Riemann sums
converge to the true Gaussian integral. No tail/CLT theorem is used. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralRiemann_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (involutionCentralRiemann u) atTop (𝓝 (∫ x in Icc (-1:ℝ) 1,gaussianPDFReal 0 1 x)) := by
  let p:=gaussianPDFReal 0 1
  let J:=Icc (-1:ℝ) 2
  let J₀:=Icc (-1:ℝ) 1
  let F:=fun n : ℕ=>involutionCentralStepFunction u n p
  let b:=J.indicator (fun _=>(1:ℝ))
  have hI : Integrable b:=by
    rw [show b=J.indicator (fun _=>(1:ℝ)) by rfl,integrable_indicator_iff (show MeasurableSet J from measurableSet_Icc)]
    exact integrableOn_const (by unfold J; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hBound : ∀ᶠ n in atTop,∀ᵐ x ∂volume,‖F n x‖≤ b x :=by
    filter_upwards [(involutionSaddleStep_zero u hu).eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)),
      eventually_ge_atTop (1:ℕ)] with n hn hn1
    exact ae_of_all _ (fun x=>by
      rw [show F n x=involutionCentralStepFunction u n p x by rfl,involutionCentralStep_eval u hu n (by omega)]
      split
      · rename_i h
        have hx:=abs_le.mp ((involutionCentralGrid_iff u n _).1 h.1).2
        have hc:=h.2
        change involutionSaddleRound u n x≤ x ∧ x< involutionSaddleRound u n x+involutionSaddleStep u n at hc
        change -1≤ involutionSaddleRound u n x ∧ involutionSaddleRound u n x≤1 at hx
        have hb : x∈J:=by change -1≤ x ∧ x≤2; constructor <;> linarith [hc.1,hc.2,hx.1,hx.2]
        have hp:=involutionGaussian_phi_bound (involutionSaddleRound u n x)
        have hbx : b x=1:=by unfold b; rw [indicator_of_mem hb]
        change ‖p (involutionSaddleRound u n x)‖≤b x
        rw [Real.norm_eq_abs,abs_of_nonneg hp.1,hbx]
        exact hp.2
      · rw [norm_zero]
        exact indicator_nonneg (fun _ _=>(show (0:ℝ)≤1 by norm_num)) _)
  have hLim : ∀ᵐ x ∂volume,Tendsto (fun n=>F n x) atTop (𝓝 (J₀.indicator p x)) :=by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (-1),Measure.ae_ne (volume : Measure ℝ) 1] with x hx1 hx2
    have hφ : Continuous p:=by
      rw [show p=(fun x=>Real.exp (-x^2/2)/Real.sqrt (2*Real.pi)) from funext involutionGaussian_phi]
      fun_prop
    have hz:=involutionSaddleRound_limit u hu x
    have hAbs:=continuous_abs.continuousAt.tendsto.comp hz
    have ha : |x|≠1:=by
      intro hh
      by_cases h : 0≤ x
      · exact hx2 (by simpa [abs_of_nonneg h] using hh)
      · exact hx1 (by rw [abs_of_neg (lt_of_not_ge h)] at hh; linarith)
    rcases lt_or_gt_of_ne ha with h | h
    · have hx : x∈J₀:=by change -1≤ x ∧ x≤1; exact abs_le.mp h.le
      rw [indicator_of_mem hx]
      have he : ∀ᶠ n in atTop,F n x=p (involutionSaddleRound u n x):=by
        filter_upwards [involutionSaddleGrid_eventually_cell u hu x,hAbs.eventually (eventually_lt_nhds h)] with n hn hA
        have hf : involutionSaddleGridIndex u n x∈involutionCentralGrid u n :=
          (involutionCentralGrid_iff u n _).2 ⟨hn.2.1,hA.le⟩
        rw [show F n x=involutionCentralStepFunction u n p x by rfl,involutionCentralStep_eval u hu n hn.1,
          if_pos ⟨hf,hn.2.2.1⟩]
      exact (hφ.continuousAt.tendsto.comp hz).congr' (he.mono (fun _ hh=>hh.symm))
    · have hx : x∉J₀:=by intro hx; exact (not_le.mpr h) (abs_le.mpr hx)
      rw [indicator_of_notMem hx]
      have he : ∀ᶠ n in atTop,F n x=0:=by
        filter_upwards [eventually_ge_atTop (1:ℕ),hAbs.eventually (eventually_gt_nhds h)] with n hn hA
        rw [show F n x=involutionCentralStepFunction u n p x by rfl,involutionCentralStep_eval u hu n (by omega)]
        apply if_neg
        intro hh
        exact (not_le.mpr hA) ((involutionCentralGrid_iff u n _).1 hh.1).2
      exact tendsto_const_nhds.congr' (he.mono (fun _ hh=>hh.symm))
  have h := tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall (fun n=>(involutionCentralStep_measurable u n p).aestronglyMeasurable)) hBound hI hLim
  rw [integral_indicator (show MeasurableSet J₀ from measurableSet_Icc)] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact involutionCentralStep_integral u hu n (by omega) p

/-- The exact exercise: only the already established pointwise local
estimate and the correct lattice Riemann mesh have been used. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralEvent_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (involutionCentralEvent u) atTop (𝓝 (∫ x in Icc (-1:ℝ) 1,gaussianPDFReal 0 1 x)) := by
  simpa only [sub_add_cancel,zero_add] using
    (involutionCentral_error_limit u hu).add (involutionCentralRiemann_limit u hu)


/-- The displayed integral in precisely its original interval and density notation. Math Workspace anchor: h-b89a9ab9a1caa3d4 -/
theorem involutionCentralEvent_source_limit (u : ℝ≥0) (hu : 0<u) :
    Tendsto (involutionCentralEvent u) atTop
      (𝓝 (∫ x in (-1:ℝ)..1,Real.exp (-x^2/2)/Real.sqrt (2*Real.pi))) := by
  have h:=involutionCentralEvent_limit u hu
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)] at h
  simpa only [involutionGaussian_phi] using h

end
end MathLibrary.AnalyticCombinatorics
