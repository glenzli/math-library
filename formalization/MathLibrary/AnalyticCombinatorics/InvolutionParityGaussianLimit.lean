import MathLibrary.AnalyticCombinatorics.InvolutionParityUniformLocal
import Mathlib.MeasureTheory.Function.Floor

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleDeviation (u : ℝ≥0) (n : ℕ) : ℝ :=
  Real.sqrt (involutionSaddleAlpha u n:ℝ)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDeviation_pos (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) :
    0 < involutionSaddleDeviation u n := by
  unfold involutionSaddleDeviation involutionSaddleAlpha
  push_cast
  have hr : 0<(involutionSaddleRadius u n:ℝ):=by exact_mod_cast involutionSaddleRadius_pos u n hn
  have huR : 0<(u:ℝ):=by exact_mod_cast hu
  positivity

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDeviation_atTop (u : ℝ≥0) (hu : 0<u) :
    Tendsto (involutionSaddleDeviation u) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (involutionSaddleAlpha_atTop u hu)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleStep (u : ℝ≥0) (n : ℕ) : ℝ := 2/involutionSaddleDeviation u n

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleStep_zero (u : ℝ≥0) (hu : 0<u) :
    Tendsto (involutionSaddleStep u) atTop (𝓝 0) := by
  simpa only [involutionSaddleStep,div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero.comp (involutionSaddleDeviation_atTop u hu)).const_mul (2:ℝ)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleGridSupport (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun f=>f%2=n%2)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleGridSupport_iff (n f : ℕ) :
    f∈involutionSaddleGridSupport n ↔ f≤n ∧ f%2=n%2 := by
  simp [involutionSaddleGridSupport]

/-- Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleCell (u : ℝ≥0) (n f : ℕ) : Set ℝ :=
  Ico (involutionSaddleZ u n f) (involutionSaddleZ u n f+involutionSaddleStep u n)

/-- The count whose affine parity cell contains x; the lower tail is
clamped only where the nonnegative parity lattice has no cell. Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleGridIndex (u : ℝ≥0) (n : ℕ) (x : ℝ) : ℕ :=
  2*⌊((involutionSaddleAlpha u n:ℝ)+x*involutionSaddleDeviation u n-((n%2:ℕ):ℝ))/2⌋₊+n%2

/-- Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleRound (u : ℝ≥0) (n : ℕ) (x : ℝ) : ℝ :=
  involutionSaddleZ u n (involutionSaddleGridIndex u n x)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleGridIndex_measurable (u : ℝ≥0) (n : ℕ) :
    Measurable (involutionSaddleGridIndex u n) := by
  unfold involutionSaddleGridIndex
  fun_prop

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleRound_measurable (u : ℝ≥0) (n : ℕ) :
    Measurable (involutionSaddleRound u n) :=
  (measurable_of_countable (involutionSaddleZ u n)).comp (involutionSaddleGridIndex_measurable u n)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleGridIndex_parity (u : ℝ≥0) (n : ℕ) (x : ℝ) :
    involutionSaddleGridIndex u n x%2=n%2 := by unfold involutionSaddleGridIndex; omega

/-- Exact cell identity for every genuinely feasible parity index. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleCell_index (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n)
    (f : ℕ) (hp : f%2=n%2) (x : ℝ) (hx : x∈involutionSaddleCell u n f) :
    involutionSaddleGridIndex u n x=f := by
  let a:ℝ:=involutionSaddleAlpha u n
  let v:=involutionSaddleDeviation u n
  let p:ℝ:=(n%2:ℕ)
  let t:ℝ:=(a+x*v-p)/2
  have hv:=involutionSaddleDeviation_pos u hu n hn
  have hf : f=2*(f/2)+n%2:=by omega
  have hfR : (f:ℝ)=2*((f/2:ℕ):ℝ)+p:=by
    change (f:ℝ)=(2:ℝ)*((f/2:ℕ):ℝ)+((n%2:ℕ):ℝ)
    exact_mod_cast hf
  change ((f:ℝ)-a)/v≤ x ∧ x<((f:ℝ)-a)/v+2/v at hx
  have h1:= (div_le_iff₀ hv).mp hx.1
  rw [←add_div] at hx
  have h2:=(lt_div_iff₀ hv).mp hx.2
  have hj1 : ((f/2:ℕ):ℝ)≤ t:=by dsimp [t]; linarith
  have hj2 : t<((f/2:ℕ):ℝ)+1:=by dsimp [t]; linarith
  have ht : 0≤ t:= (by positivity : (0:ℝ)≤((f/2:ℕ):ℝ)).trans hj1
  have he : ⌊t⌋₊=f/2:=(Nat.floor_eq_iff ht).2 ⟨hj1,hj2⟩
  change 2*⌊t⌋₊+n%2=f
  rw [he]
  omega

/-- Eventually every fixed real x belongs to a genuine feasible cell;
the mesh distance is at most 2/sqrt(alpha). Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleGrid_eventually_cell (u : ℝ≥0) (hu : 0<u) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0<n ∧
      involutionSaddleGridIndex u n x∈involutionSaddleGridSupport n ∧
      x∈involutionSaddleCell u n (involutionSaddleGridIndex u n x) ∧
      |(involutionSaddleGridIndex u n x:ℝ)-(involutionSaddleAlpha u n:ℝ)|≤
        (|x|+2)*involutionSaddleDeviation u n := by
  rcases involutionSaddleCompanion_window u hu with ⟨C,hC,hB⟩
  have hvlim:=involutionSaddleDeviation_atTop u hu
  have hwlim:=involutionSaddle_centralWindow u hu (|x|+2)
  filter_upwards [hvlim.eventually (eventually_ge_atTop (|x|+2)),hB,hwlim,
    eventually_ge_atTop (1:ℕ)] with n hvn hb hw hn
  let a:ℝ:=involutionSaddleAlpha u n
  let v:=involutionSaddleDeviation u n
  let p:ℝ:=(n%2:ℕ)
  let t:ℝ:=(a+x*v-p)/2
  let f:=involutionSaddleGridIndex u n x
  have hv : 0< v:=by linarith [abs_nonneg x]
  have hv1 : 1≤ v:=by linarith [abs_nonneg x]
  have hvsq : v^2=a:=Real.sq_sqrt (by positivity)
  have hp0 : 0≤ p:=by positivity
  have hp1 : p≤1:=by
    change ((n%2:ℕ):ℝ)≤1
    exact_mod_cast (show n%2≤1 by omega)
  have ht : 0≤ t:=by
    dsimp [t]
    have hx : 0≤ v+x-2:=by linarith [(abs_le.mp (le_refl |x|)).1]
    nlinarith [mul_nonneg hv.le hx]
  have hfR : (f:ℝ)=2*(⌊t⌋₊:ℝ)+p:=by unfold f involutionSaddleGridIndex t p; push_cast; rfl
  have hl:=Nat.floor_le ht
  have hr:=Nat.lt_floor_add_one t
  have he1 : (f:ℝ)≤ a+x*v:=by dsimp [t] at hl; linarith
  have he2 : a+x*v<(f:ℝ)+2:=by dsimp [t] at hr; linarith
  have hcell : x∈involutionSaddleCell u n f:=by
    change ((f:ℝ)-a)/v≤ x ∧ x<((f:ℝ)-a)/v+2/v
    constructor
    · exact (div_le_iff₀ hv).mpr (by linarith)
    · rw [←add_div]
      exact (lt_div_iff₀ hv).mpr (by linarith)
  have hfwin : |(f:ℝ)-a|≤(|x|+2)*v :=by
    rw [abs_le]
    have hx1 := mul_le_mul_of_nonneg_right (le_abs_self x) hv.le
    have hx2 := mul_le_mul_of_nonneg_right (neg_abs_le x) hv.le
    constructor <;> nlinarith
  have hpF:=involutionSaddleGridIndex_parity u n x
  have hfn:=(hb f hpF (hfwin.trans hw)).1
  exact ⟨by omega,(involutionSaddleGridSupport_iff n f).2 ⟨hfn,hpF⟩,hcell,hfwin⟩

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleRound_limit (u : ℝ≥0) (hu : 0<u) (x : ℝ) :
    Tendsto (fun n=>involutionSaddleRound u n x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (involutionSaddleStep_zero u hu)
  filter_upwards [involutionSaddleGrid_eventually_cell u hu x] with n hn
  have hc:=hn.2.2.1
  change involutionSaddleRound u n x≤ x ∧ x< involutionSaddleRound u n x+involutionSaddleStep u n at hc
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith : involutionSaddleRound u n x-x≤0)]
  linarith

/-- Uniformly spreading each true atom over its own parity cell gives
a real probability density, with actual mesh length 2/sqrt(alpha). Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleDensity (u : ℝ≥0) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ f∈involutionSaddleGridSupport n,(involutionSaddleCell u n f).indicator
      (fun _=>involutionFixedCountMass n f u/involutionSaddleStep u n) x

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDensity_measurable (u : ℝ≥0) (n : ℕ) :
    Measurable (involutionSaddleDensity u n) := by
  unfold involutionSaddleDensity
  exact Finset.measurable_sum _ (fun _ _=>measurable_const.indicator measurableSet_Ico)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleIndicator_integrable (u : ℝ≥0) (n f : ℕ) (c : ℝ) :
    Integrable ((involutionSaddleCell u n f).indicator (fun _=>c)) := by
  rw [integrable_indicator_iff (show MeasurableSet (involutionSaddleCell u n f) from measurableSet_Ico)]
  apply integrableOn_const
  · rw [involutionSaddleCell,Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  · finiteness

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDensity_integrable (u : ℝ≥0) (n : ℕ) :
    Integrable (involutionSaddleDensity u n) := by
  unfold involutionSaddleDensity
  exact integrable_finset_sum _ (fun f _=>involutionSaddleIndicator_integrable u n f _)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDensity_nonneg (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) (x : ℝ) :
    0≤ involutionSaddleDensity u n x := by
  unfold involutionSaddleDensity
  apply sum_nonneg
  intro f hf
  rw [indicator_apply]
  split
  · exact div_nonneg (involutionSaddleMass_nonneg u hu n hn f)
      (div_nonneg (by norm_num) (involutionSaddleDeviation_pos u hu n hn).le)
  · exact le_rfl

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDensity_eval (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n)
    (x : ℝ) (f : ℕ) (hf : f∈involutionSaddleGridSupport n)
    (hx : x∈involutionSaddleCell u n f) :
    involutionSaddleDensity u n x=involutionFixedCountMass n f u/involutionSaddleStep u n := by
  have he:=involutionSaddleCell_index u hu n hn f ((involutionSaddleGridSupport_iff n f).1 hf).2 x hx
  unfold involutionSaddleDensity
  rw [sum_eq_single f]
  · rw [indicator_of_mem hx]
  · intro g hg hne
    rw [indicator_of_notMem]
    intro hmem
    have hh:=involutionSaddleCell_index u hu n hn g ((involutionSaddleGridSupport_iff n g).1 hg).2 x hmem
    exact hne (hh.symm.trans he)
  · exact fun h=>False.elim (h hf)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDensity_pointwise (u : ℝ≥0) (hu : 0<u) (x : ℝ) :
    Tendsto (fun n=>involutionSaddleDensity u n x) atTop (𝓝 (gaussianPDFReal 0 1 x)) := by
  let g:=fun n : ℕ=>gaussianPDFReal 0 1 (involutionSaddleRound u n x)
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    rw [show gaussianPDFReal 0 1=(fun x=>Real.exp (-x^2/2)/Real.sqrt (2*Real.pi)) from funext involutionGaussian_phi]
    fun_prop
  have hg : Tendsto g atTop (𝓝 (gaussianPDFReal 0 1 x)) :=
    hcont.continuousAt.tendsto.comp (involutionSaddleRound_limit u hu x)
  have herr : Tendsto (fun n : ℕ=>involutionSaddleDensity u n x-g n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have huL:=involutionSaddle_localUniform u hu (|x|+2) (2*ε) (by positivity) (by positivity)
    filter_upwards [involutionSaddleGrid_eventually_cell u hu x,huL] with n hn hU
    rcases hn with ⟨hn,hf,hcell,hwin⟩
    let f:=involutionSaddleGridIndex u n x
    have hU' := hU f ((involutionSaddleGridSupport_iff n f).1 hf).2 hwin
    rw [Real.dist_eq,sub_zero,involutionSaddleDensity_eval u hu n hn x f hf hcell]
    change |involutionFixedCountMass n f u/(2/involutionSaddleDeviation u n)-
      gaussianPDFReal 0 1 (involutionSaddleZ u n f)|< ε
    rw [div_div_eq_mul_div]
    have he : involutionFixedCountMass n f u*involutionSaddleDeviation u n/2-
        gaussianPDFReal 0 1 (involutionSaddleZ u n f)=
        (involutionSaddleDeviation u n*involutionFixedCountMass n f u-
          2*gaussianPDFReal 0 1 (involutionSaddleZ u n f))/2:=by ring
    rw [he,abs_div,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)]
    change |involutionSaddleDeviation u n*involutionFixedCountMass n f u-2*gaussianPDFReal 0 1 (involutionSaddleZ u n f)|<2*ε at hU'
    exact (div_lt_iff₀ (by norm_num : 0<(2:ℝ))).mpr (by linarith [hU'])
  simpa only [sub_add_cancel,zero_add] using herr.add hg

/-- Any test function of the actual normalized count has this finite
mass expectation, keeping the zero-outside support exact. Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleTest (u : ℝ≥0) (n : ℕ) (g : ℝ→ℝ) : ℝ :=
  ∑ f∈range (n+1),involutionFixedCountMass n f u*g (involutionSaddleZ u n f)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleTest_support (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) (g : ℝ→ℝ) :
    involutionSaddleTest u n g=
      ∑ f∈involutionSaddleGridSupport n,involutionFixedCountMass n f u*g (involutionSaddleZ u n f) := by
  unfold involutionSaddleTest involutionSaddleGridSupport
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro f hf
  split
  · rfl
  · rw [involutionSaddleMass_outside u hu n hn f (by omega),zero_mul]

/-- Integrating the real grid density against the rounded test exactly
recovers the original discrete expectation; this is the actual Riemann sum. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleTest_integral (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) (g : ℝ→ℝ) :
    ∫ x, involutionSaddleDensity u n x*g (involutionSaddleRound u n x) =
      involutionSaddleTest u n g := by
  have hs : 0< involutionSaddleStep u n:=div_pos (by norm_num) (involutionSaddleDeviation_pos u hu n hn)
  rw [involutionSaddleTest_support u hu n hn]
  let s:=involutionSaddleStep u n
  let T:=involutionSaddleGridSupport n
  have he : (fun x=>involutionSaddleDensity u n x*g (involutionSaddleRound u n x))=
      fun x=>∑ f∈T,(involutionSaddleCell u n f).indicator
        (fun _=>involutionFixedCountMass n f u*g (involutionSaddleZ u n f)/s) x :=by
    funext x
    unfold involutionSaddleDensity
    rw [sum_mul]
    apply sum_congr rfl
    intro f hf
    by_cases h : x∈involutionSaddleCell u n f
    · rw [indicator_of_mem h,indicator_of_mem h]
      have hi:=involutionSaddleCell_index u hu n hn f ((involutionSaddleGridSupport_iff n f).1 hf).2 x h
      rw [involutionSaddleRound,hi]
      ring
    · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  rw [he,integral_finset_sum _ (fun f _=>involutionSaddleIndicator_integrable u n f _)]
  apply sum_congr rfl
  intro f hf
  rw [integral_indicator_const _ (show MeasurableSet (involutionSaddleCell u n f) from measurableSet_Ico),
    involutionSaddleCell,Real.volume_real_Ico_of_le (by linarith : involutionSaddleZ u n f≤
        involutionSaddleZ u n f+involutionSaddleStep u n),smul_eq_mul]
  change (involutionSaddleZ u n f+s-involutionSaddleZ u n f)*
    (involutionFixedCountMass n f u*g (involutionSaddleZ u n f)/s)=_
  rw [add_sub_cancel_left]
  have hs' : s≠0:=hs.ne'
  field_simp [hs']

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDensity_integral (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) :
    (∫ x,involutionSaddleDensity u n x)=1 := by
  have h:=involutionSaddleTest_integral u hu n hn (fun _=>1)
  simpa only [involutionSaddleTest,mul_one,involutionSaddleMass_sum u hu n hn] using h

/-- Scheffé's argument with the genuine, normalized finite-grid densities:
the full L1 distance to the standard Gaussian density tends to zero. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleDensity_L1 (u : ℝ≥0) (hu : 0<u) :
    Tendsto (fun n : ℕ=>∫ x,|involutionSaddleDensity u n x-gaussianPDFReal 0 1 x|) atTop (𝓝 0) := by
  let p:=gaussianPDFReal 0 1
  let q:=involutionSaddleDensity u
  have hP := integrable_gaussianPDFReal 0 1
  have hM : Tendsto (fun n : ℕ=>∫ x,min (q n x) (p x)) atTop (𝓝 (∫ x,p x)) := by
    apply tendsto_integral_filter_of_dominated_convergence p
    · exact Eventually.of_forall (fun n=>
        ((involutionSaddleDensity_measurable u n).min (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      exact ae_of_all _ (fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (involutionSaddleDensity_nonneg u hu n (by omega) x)
          (gaussianPDFReal_nonneg 0 1 x))]
        exact min_le_right _ _)
    · exact hP
    · exact ae_of_all _ (fun x=>by
        have h := (involutionSaddleDensity_pointwise u hu x).min
          (tendsto_const_nhds : Tendsto (fun _ : ℕ=>p x) atTop (𝓝 (p x)))
        change Tendsto (fun n=>min (q n x) (p x)) atTop (𝓝 (min (p x) (p x))) at h
        simpa only [min_self] using h)
  have hp1 : (∫ x,p x)=1 := integral_gaussianPDFReal_eq_one 0 (by norm_num)
  rw [hp1] at hM
  have h := (tendsto_const_nhds (x:=(2:ℝ))).sub (hM.const_mul 2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hQ:=involutionSaddleDensity_integrable u n
  have hmin : Integrable (fun x=>min (q n x) (p x)) := hP.mono'
    (((involutionSaddleDensity_measurable u n).min (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable)
    (ae_of_all _ (fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (involutionSaddleDensity_nonneg u hu n (by omega) x)
        (gaussianPDFReal_nonneg 0 1 x))]
      exact min_le_right _ _))
  have he : (fun x=>|q n x-p x|)=fun x=>q n x+p x-2*min (q n x) (p x) :=by
    funext x
    rcases le_total (q n x) (p x) with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hQ' : Integrable (q n) := hQ
  have hP' : Integrable p := hP
  have hsum : Integrable (fun x=>q n x+p x) := hQ'.add hP'
  have htw : Integrable (fun x=>2*min (q n x) (p x)) := hmin.const_mul 2
  rw [he,integral_sub hsum htw,integral_add hQ' hP',integral_const_mul]
  change 2-2*(∫ x,min (q n x) (p x))=(∫ x,involutionSaddleDensity u n x)+(∫ x,p x)-2*(∫ x,min (q n x) (p x))
  rw [involutionSaddleDensity_integral u hu n (by omega),hp1]
  norm_num

/-- The actual finite test expectation converges for bounded measurable
tests whose values are continuous along the mesh almost everywhere.
This includes all bounded continuous tests and interval indicators. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleTest_limit (u : ℝ≥0) (hu : 0<u) (g : ℝ→ℝ)
    (hg : Measurable g) (B : ℝ) (hB : ∀ x,|g x|≤ B)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun n=>g (involutionSaddleRound u n x)) atTop (𝓝 (g x))) :
    Tendsto (fun n=>involutionSaddleTest u n g) atTop (𝓝 (∫ x,gaussianPDFReal 0 1 x*g x)) := by
  let p:=gaussianPDFReal 0 1
  let q:=involutionSaddleDensity u
  let h:=fun n : ℕ=>fun x=>g (involutionSaddleRound u n x)
  have hP := integrable_gaussianPDFReal 0 1
  have h0 : 0≤ B := (abs_nonneg (g 0)).trans (hB 0)
  have hm (n : ℕ) : Measurable (h n) := hg.comp (involutionSaddleRound_measurable u n)
  have hGp : Tendsto (fun n : ℕ=>∫ x,p x*h n x) atTop (𝓝 (∫ x,p x*g x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x=>B*p x)
    · exact fun n=> ((measurable_gaussianPDFReal 0 1).mul (hm n)).aestronglyMeasurable
    · exact hP.const_mul B
    · intro n
      exact ae_of_all _ (fun x=>by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB _) (gaussianPDFReal_nonneg 0 1 x))
    · filter_upwards [hlim] with x hx
      exact hx.const_mul (p x)
  have hE : Tendsto (fun n=>involutionSaddleTest u n g-(∫ x,p x*h n x)) atTop (𝓝 0) := by
    have hL := (involutionSaddleDensity_L1 u hu).const_mul B
    rw [mul_zero] at hL
    -- use the norm bound directly at zero
    apply squeeze_zero_norm' _ hL
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hQ:=involutionSaddleDensity_integrable u n
    have hDp : Integrable (fun x=>p x*h n x) := (hP.const_mul B).mono'
      (((measurable_gaussianPDFReal 0 1).mul (hm n)).aestronglyMeasurable)
      (ae_of_all _ (fun x=>by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB _) (gaussianPDFReal_nonneg 0 1 x)))
    have hDq : Integrable (fun x=>q n x*h n x) := (hQ.const_mul B).mono'
      (((involutionSaddleDensity_measurable u n).mul (hm n)).aestronglyMeasurable)
      (ae_of_all _ (fun x=>by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (involutionSaddleDensity_nonneg u hu n (by omega) x),mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB _) (involutionSaddleDensity_nonneg u hu n (by omega) x)))
    rw [←involutionSaddleTest_integral u hu n (by omega) g,←integral_sub hDq hDp,Real.norm_eq_abs]
    calc
      _ ≤ ∫ x,|q n x*h n x-p x*h n x| := abs_integral_le_integral_abs
      _ ≤ ∫ x,B*|q n x-p x| := by
        apply integral_mono (hDq.sub hDp).abs ((hQ.sub hP).abs.const_mul B)
        intro x
        change |q n x*h n x-p x*h n x|≤B*|q n x-p x|
        rw [←sub_mul,abs_mul,mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
      _ = _ := integral_const_mul B _
  simpa only [add_zero,sub_add_cancel,zero_add] using hE.add hGp

/-- Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleCDF (u : ℝ≥0) (n : ℕ) (t : ℝ) : ℝ :=
  involutionSaddleTest u n (fun x=>if x≤ t then 1 else 0)

/-- Standardized actual fixed-count CDF converges at every real t to
the actual standard normal CDF, including both parities of n. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddle_normalCDF (u : ℝ≥0) (hu : 0<u) (t : ℝ) :
    Tendsto (fun n=>involutionSaddleCDF u n t) atTop
      (𝓝 ((gaussianReal 0 1 (Iic t)).toReal)) := by
  let g:=fun x : ℝ=>if x≤ t then (1:ℝ) else 0
  have hg : Measurable g:=measurable_const.piecewise measurableSet_Iic measurable_const
  have hB (x : ℝ) : |g x|≤1:=by unfold g; split <;> norm_num
  have hlim : ∀ᵐ x ∂volume,Tendsto (fun n=>g (involutionSaddleRound u n x)) atTop (𝓝 (g x)) :=by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) t] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have he: ∀ᶠ n in atTop,g (involutionSaddleRound u n x)=1 :=by
        filter_upwards [(involutionSaddleRound_limit u hu x).eventually (eventually_lt_nhds h)] with n hn
        simp [g,hn.le]
      have hgx:g x=1:=by simp [g,h.le]
      rw [hgx]
      exact tendsto_const_nhds.congr' (he.mono (fun _ hh=>hh.symm))
    · have he: ∀ᶠ n in atTop,g (involutionSaddleRound u n x)=0 :=by
        filter_upwards [(involutionSaddleRound_limit u hu x).eventually (eventually_gt_nhds h)] with n hn
        simp [g,not_le.mpr hn]
      have hgx:g x=0:=by simp [g,not_le.mpr h]
      rw [hgx]
      exact tendsto_const_nhds.congr' (he.mono (fun _ hh=>hh.symm))
  have h:=involutionSaddleTest_limit u hu g hg 1 hB hlim
  have he : (∫ x,gaussianPDFReal 0 1 x*g x)=(gaussianReal 0 1 (Iic t)).toReal :=by
    rw [gaussianReal_apply_eq_integral 0 (by norm_num) _,
      ENNReal.toReal_ofReal (integral_nonneg (fun x=>gaussianPDFReal_nonneg 0 1 x))]
    rw [←integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by by_cases hx:x≤ t <;> simp [g,hx])
  rw [he] at h
  exact h


/-- Truncate at a true standardized magnitude R; changing the boundary
value has no effect on the continuous limiting law. Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleTruncatedPower (R : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if |x|≤ R then x^j else 0

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleTruncatedPower_measurable (R : ℝ) (j : ℕ) :
    Measurable (involutionSaddleTruncatedPower R j) := by
  unfold involutionSaddleTruncatedPower
  exact (measurable_id.pow_const j).piecewise (measurableSet_le measurable_abs measurable_const) measurable_const

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleTruncatedPower_bound (R : ℝ) (hR : 0≤ R) (j : ℕ) (x : ℝ) :
    |involutionSaddleTruncatedPower R j x|≤ R^j := by
  unfold involutionSaddleTruncatedPower
  split
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ‹|x|≤ R› _
  · rw [abs_zero]
    positivity

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleTruncatedPower_limit (u : ℝ≥0) (hu : 0<u) (R : ℝ) (hR : 0≤ R) (j : ℕ) :
    Tendsto (fun n=>involutionSaddleTest u n (involutionSaddleTruncatedPower R j)) atTop
      (𝓝 (∫ x,gaussianPDFReal 0 1 x*involutionSaddleTruncatedPower R j x)) := by
  apply involutionSaddleTest_limit u hu _ (involutionSaddleTruncatedPower_measurable R j) (R^j)
    (involutionSaddleTruncatedPower_bound R hR j)
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) R,Measure.ae_ne (volume : Measure ℝ) (-R)] with x hx1 hx2
  have hx : |x|≠R:=by
    intro hh
    by_cases h : 0≤ x
    · exact hx1 (by simpa [abs_of_nonneg h] using hh)
    · exact hx2 (by rw [abs_of_neg (lt_of_not_ge h)] at hh; linarith)
  have hz:=involutionSaddleRound_limit u hu x
  have hAbs:=continuous_abs.continuousAt.tendsto.comp hz
  rcases lt_or_gt_of_ne hx with h | h
  · have he : ∀ᶠ n in atTop,involutionSaddleTruncatedPower R j (involutionSaddleRound u n x)=
        (involutionSaddleRound u n x)^j:=by
      filter_upwards [hAbs.eventually (eventually_lt_nhds h)] with n hn
      exact if_pos hn.le
    rw [involutionSaddleTruncatedPower,if_pos h.le]
    exact (hz.pow j).congr' (he.mono (fun _ hh=>hh.symm))
  · have he : ∀ᶠ n in atTop,involutionSaddleTruncatedPower R j (involutionSaddleRound u n x)=0:=by
      filter_upwards [hAbs.eventually (eventually_gt_nhds h)] with n hn
      exact if_neg (not_le.mpr hn)
    rw [involutionSaddleTruncatedPower,if_neg (not_le.mpr h)]
    exact tendsto_const_nhds.congr' (he.mono (fun _ hh=>hh.symm))

/-- A common fourth-moment tail bound for powers one and two. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleTruncation_error (R : ℝ) (hR : 1≤ R) (j : ℕ)
    (hj : j=1∨j=2) (x : ℝ) :
    |x^j-involutionSaddleTruncatedPower R j x|≤ x^4/R^2 := by
  unfold involutionSaddleTruncatedPower
  split
  · rw [sub_self,abs_zero]
    positivity
  · have hx : R < |x|:=lt_of_not_ge ‹¬|x|≤ R›
    have hR0 : 0< R:=by linarith
    have hx1 : 1≤ |x|:=by linarith
    have hs : R^2≤ x^2:=by
      have hh:=pow_le_pow_left₀ hR0.le hx.le 2
      rwa [sq_abs] at hh
    have hax : |x|≤ x^2:=by
      nlinarith [mul_nonneg (abs_nonneg x) (show 0≤ |x|-1 by linarith),sq_abs x]
    rw [sub_zero,abs_pow]
    apply (le_div_iff₀ (by positivity : 0< R^2)).mpr
    have hxs : |x|^j≤ x^2:=by
      rcases hj with rfl | rfl
      · simpa only [pow_one] using hax
      · rw [sq_abs]
    calc
      _ ≤ x^2*R^2:=mul_le_mul_of_nonneg_right hxs (sq_nonneg _)
      _ ≤ x^2*x^2:=mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _:=by ring

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleMoment_truncation (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n)
    (R : ℝ) (hR : 1≤ R) (j : ℕ) (hj : j=1∨j=2) :
    |involutionSaddleStandardMoment u n j-involutionSaddleTest u n (involutionSaddleTruncatedPower R j)|≤
      involutionSaddleStandardMoment u n 4/R^2 := by
  unfold involutionSaddleStandardMoment involutionSaddleTest
  rw [←sum_sub_distrib,sum_div]
  calc
    _ ≤ (∑ f∈range (n+1),|involutionFixedCountMass n f u*(involutionSaddleZ u n f)^j-
          involutionFixedCountMass n f u*involutionSaddleTruncatedPower R j (involutionSaddleZ u n f)|) := by
      simpa only [Real.norm_eq_abs] using (norm_sum_le (range (n+1))
        (fun f=>involutionFixedCountMass n f u*(involutionSaddleZ u n f)^j-
          involutionFixedCountMass n f u*involutionSaddleTruncatedPower R j (involutionSaddleZ u n f)))
    _ ≤ _ := by
      apply sum_le_sum
      intro f hf
      rw [←mul_sub,abs_mul,abs_of_nonneg (involutionSaddleMass_nonneg u hu n hn f),mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (involutionSaddleTruncation_error R hR j hj _) (involutionSaddleMass_nonneg u hu n hn f)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionGaussian_power_integrable (j : ℕ) :
    Integrable (fun x : ℝ=>gaussianPDFReal 0 1 x*x^j) := by
  have h:=integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=(j:ℝ)) (by norm_num) (by
    have hj : 0≤(j:ℝ) := by positivity
    linarith)
  simp only [Real.rpow_natCast] at h
  have h' := h.div_const (Real.sqrt (2*Real.pi))
  convert h' using 1
  funext x
  rw [involutionGaussian_phi]
  rw [show -(1/2:ℝ)*x^2= -x^2/2 by ring]
  ring

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionGaussian_truncated_limit (j : ℕ) :
    Tendsto (fun R : ℕ=>∫ x,gaussianPDFReal 0 1 x*involutionSaddleTruncatedPower R j x)
      atTop (𝓝 (∫ x,gaussianPDFReal 0 1 x*x^j)) := by
  let p:=gaussianPDFReal 0 1
  apply tendsto_integral_of_dominated_convergence (fun x=>|p x*x^j|)
  · exact fun n=> ((measurable_gaussianPDFReal 0 1).mul
      (involutionSaddleTruncatedPower_measurable n j)).aestronglyMeasurable
  · exact (involutionGaussian_power_integrable j).abs
  · intro n
    exact ae_of_all _ (fun x=>by
      rw [Real.norm_eq_abs,involutionSaddleTruncatedPower]
      split
      · exact le_rfl
      · simp only [mul_zero,abs_zero]; exact abs_nonneg _)
  · exact ae_of_all _ (fun x=>by
      have he : ∀ᶠ n : ℕ in atTop,p x*involutionSaddleTruncatedPower n j x=p x*x^j :=by
        filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |x|)] with n hn
        rw [involutionSaddleTruncatedPower,if_pos hn]
      exact tendsto_const_nhds.congr' (he.mono (fun _ hh=>hh.symm)))

/-- Exact real standardized moments converge; the discarded tails are
bounded by the previously verified genuine fourth moment. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleMoment_limit (u : ℝ≥0) (hu : 0<u) (j : ℕ) (hj : j=1∨j=2) :
    Tendsto (fun n=>involutionSaddleStandardMoment u n j) atTop (𝓝 (∫ x,gaussianPDFReal 0 1 x*x^j)) := by
  rcases involutionSaddle_momentBounds u hu with ⟨M,hM,hMom⟩
  let L:=∫ x,gaussianPDFReal 0 1 x*x^j
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hi : Tendsto (fun R : ℕ=>4*M/(R:ℝ)^2) atTop (𝓝 0) :=by
    have ht:=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [div_eq_mul_inv,←inv_pow,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using
      (ht.pow 2).const_mul (4*M)
  have hF : ∀ᶠ R : ℕ in atTop, 4*M/(R:ℝ)^2< ε/3 :=
    hi.eventually (eventually_lt_nhds (by positivity))
  have hG : ∀ᶠ R : ℕ in atTop, |(∫ x,gaussianPDFReal 0 1 x*involutionSaddleTruncatedPower R j x)-L|< ε/3 :=by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (involutionGaussian_truncated_limit j)) (ε/3) (by positivity)
  have hex : ∀ᶠ R : ℕ in atTop, 1≤ R ∧ 4*M/(R:ℝ)^2< ε/3 ∧
      |(∫ x,gaussianPDFReal 0 1 x*involutionSaddleTruncatedPower R j x)-L|< ε/3 :=by
    filter_upwards [eventually_ge_atTop (1:ℕ),hF,hG] with R h1 h2 h3
    exact ⟨h1,h2,h3⟩
  rcases hex.exists with ⟨R,hR1,hR2,hR3⟩
  have hR : (1:ℝ)≤ R:=by exact_mod_cast hR1
  let g:=involutionSaddleTruncatedPower (R:ℝ) j
  let Lg:=∫ x,gaussianPDFReal 0 1 x*g x
  have hT : ∀ᶠ n : ℕ in atTop, |involutionSaddleTest u n g-Lg|< ε/3:=by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp
      (involutionSaddleTruncatedPower_limit u hu R (by linarith) j)) (ε/3) (by positivity)
  filter_upwards [hT,hMom,eventually_ge_atTop (1:ℕ)] with n hn hm hn1
  have htr := involutionSaddleMoment_truncation u hu n (by omega) R hR j hj
  have htr2:=htr.trans (div_le_div_of_nonneg_right hm.2 (sq_nonneg (R:ℝ)))
  change |involutionSaddleStandardMoment u n j-L|< ε
  calc
    _ = |(involutionSaddleStandardMoment u n j-involutionSaddleTest u n g)+
        (involutionSaddleTest u n g-Lg)+(Lg-L)|:=by congr 1; ring
    _ ≤ |involutionSaddleStandardMoment u n j-involutionSaddleTest u n g|+
        |involutionSaddleTest u n g-Lg|+|Lg-L|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε :=by
      change |Lg-L|< ε/3 at hR3
      change |involutionSaddleStandardMoment u n j-involutionSaddleTest u n g|≤4*M/(R:ℝ)^2 at htr2
      linarith

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionGaussian_first : (∫ x,gaussianPDFReal 0 1 x*x)=0 := by
  have h:=integral_gaussianReal_eq_integral_smul (μ:=0) (v:=1) (f:=fun x : ℝ=>x) (by norm_num)
  rw [integral_id_gaussianReal] at h
  simpa only [smul_eq_mul] using h.symm

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionGaussian_second : (∫ x,gaussianPDFReal 0 1 x*x^2)=1 := by
  have h:=integral_gaussianReal_eq_integral_smul (μ:=0) (v:=1) (f:=fun x : ℝ=>x^2) (by norm_num)
  have hV:=variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at hV
  simp only [sub_zero,NNReal.coe_one] at hV
  rw [hV] at h
  simpa only [smul_eq_mul] using h.symm

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleFirst_limit (u : ℝ≥0) (hu : 0<u) :
    Tendsto (fun n=>involutionSaddleStandardMoment u n 1) atTop (𝓝 0) := by
  simpa only [pow_one,involutionGaussian_first] using involutionSaddleMoment_limit u hu 1 (Or.inl rfl)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleSecond_limit (u : ℝ≥0) (hu : 0<u) :
    Tendsto (fun n=>involutionSaddleStandardMoment u n 2) atTop (𝓝 1) := by
  simpa only [involutionGaussian_second] using involutionSaddleMoment_limit u hu 2 (Or.inr rfl)

/-- The real mean and variance of the genuine finite fixed-count law. Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleActualMean (u : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ f∈range (n+1),involutionFixedCountMass n f u*(f:ℝ)

/-- Math Workspace anchor: h-dd96f6f117908cee -/
def involutionSaddleActualVariance (u : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ f∈range (n+1),involutionFixedCountMass n f u*((f:ℝ)-involutionSaddleActualMean u n)^2

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleFirst_identity (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) :
    involutionSaddleStandardMoment u n 1=
      (involutionSaddleActualMean u n-(involutionSaddleAlpha u n:ℝ))/involutionSaddleDeviation u n := by
  unfold involutionSaddleStandardMoment involutionSaddleActualMean
  simp_rw [pow_one,involutionSaddleZ,←mul_div_assoc,mul_sub]
  rw [←sum_div,sum_sub_distrib,←sum_mul,involutionSaddleMass_sum u hu n hn,one_mul]; rfl

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddleVariance_identity (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) :
    involutionSaddleActualVariance u n/(involutionSaddleAlpha u n:ℝ)=
      involutionSaddleStandardMoment u n 2-(involutionSaddleStandardMoment u n 1)^2 := by
  let a:ℝ:=involutionSaddleAlpha u n
  let m:=involutionSaddleActualMean u n
  let p:=fun f : ℕ=>involutionFixedCountMass n f u
  let S:=range (n+1)
  let Q:=∑ f∈S,p f*(f:ℝ)^2
  let v:=involutionSaddleDeviation u n
  have hv : 0< v:=involutionSaddleDeviation_pos u hu n hn
  have hva : v^2=a:=Real.sq_sqrt (by positivity)
  have ha : 0< a:=by rw [←hva]; positivity
  have hsum : (∑ f∈S,p f)=1:=involutionSaddleMass_sum u hu n hn
  have hm : (∑ f∈S,p f*(f:ℝ))=m:=rfl
  have hcenter (c : ℝ) : (∑ f∈S,p f*((f:ℝ)-c)^2)=Q-2*c*m+c^2 :=by
    have he (f : ℕ) : p f*((f:ℝ)-c)^2=p f*(f:ℝ)^2-2*c*(p f*(f:ℝ))+p f*c^2:=by ring
    simp_rw [he]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,hm,←sum_mul,hsum,one_mul]
  have hV : involutionSaddleActualVariance u n=Q-m^2:=by
    change (∑ f∈S,p f*((f:ℝ)-m)^2)=_
    rw [hcenter]
    ring
  have h2 : involutionSaddleStandardMoment u n 2=(Q-2*a*m+a^2)/a:=by
    change (∑ f∈S,p f*(((f:ℝ)-a)/v)^2)=_
    simp_rw [div_pow,hva,←mul_div_assoc]
    rw [←sum_div,hcenter]
  rw [hV,h2,involutionSaddleFirst_identity u hu n hn]
  change (Q-m^2)/a=(Q-2*a*m+a^2)/a-((m-a)/v)^2
  rw [div_pow,hva]
  field_simp [ha.ne']; ring

/-- The source's genuine mean asymptotic and variance equivalence. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddle_meanVariance (u : ℝ≥0) (hu : 0<u) :
    (Tendsto (fun n : ℕ=>(involutionSaddleActualMean u n-(involutionSaddleAlpha u n:ℝ))/
        involutionSaddleDeviation u n) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ=>involutionSaddleActualVariance u n/(involutionSaddleAlpha u n:ℝ)) atTop (𝓝 1)) := by
  constructor
  · apply (involutionSaddleFirst_limit u hu).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact involutionSaddleFirst_identity u hu n (by omega)
  · have h:=(involutionSaddleSecond_limit u hu).sub ((involutionSaddleFirst_limit u hu).pow 2)
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (involutionSaddleVariance_identity u hu n (by omega)).symm


/-- The exact source little-o and equivalence notation for the actual
finite weighted law, obtained from the two normalized moment limits. Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddle_meanLittleO (u : ℝ≥0) (hu : 0<u) :
    (fun n : ℕ=>involutionSaddleActualMean u n-(involutionSaddleAlpha u n:ℝ)) =o[atTop]
      involutionSaddleDeviation u := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    intro hzero
    exact False.elim ((involutionSaddleDeviation_pos u hu n (by omega)).ne' hzero)
  · exact (involutionSaddle_meanVariance u hu).1

/-- Math Workspace anchor: h-dd96f6f117908cee -/
theorem involutionSaddle_varianceEquivalent (u : ℝ≥0) (hu : 0<u) :
    involutionSaddleActualVariance u ~[atTop] (fun n : ℕ=>(involutionSaddleAlpha u n:ℝ)) :=
  isEquivalent_of_tendsto_one (involutionSaddle_meanVariance u hu).2

end
end MathLibrary.AnalyticCombinatorics
