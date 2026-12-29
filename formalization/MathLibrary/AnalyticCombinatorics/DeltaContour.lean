import MathLibrary.AnalyticCombinatorics.RootedTreeCritical
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.AnalyticCombinatorics
open Set Filter Metric Asymptotics MeasureTheory Finset
open scoped Topology NNReal ENNReal Interval

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
def deltaRegion (eta theta : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1+eta ∧ z ≠ 1 ∧ theta < |Complex.arg (z-1)|}

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
def deltaSlopeRegion (eta k : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1+eta ∧ k*(z.re-1) < |z.im|}

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem delta_arg_slope {theta : ℝ} (ht0 : 0 < theta) (ht : theta < Real.pi/2)
    {w : ℂ} (hw : w ≠ 0) :
    theta < |Complex.arg w| ↔ Real.tan theta * w.re < |w.im| := by
  have hcos : 0 < Real.cos theta := Real.cos_pos_of_mem_Ioo ⟨by linarith,ht⟩
  have ha := Complex.abs_arg_le_pi w
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hre : w.re = ‖w‖ * Real.cos |Complex.arg w| := by
    rw [Real.cos_abs,Complex.norm_mul_cos_arg]
  have him : |w.im| = ‖w‖ * Real.sin |Complex.arg w| := by
    rw [← Complex.norm_mul_sin_arg,abs_mul,abs_of_pos hnorm,Real.abs_sin_eq_sin_abs_of_abs_le_pi ha]
  rw [hre,him,Real.tan_eq_sin_div_cos]
  have he : (Real.sin theta / Real.cos theta) * (‖w‖ * Real.cos |Complex.arg w|) <
      ‖w‖ * Real.sin |Complex.arg w| ↔
      Real.sin theta * Real.cos |Complex.arg w| < Real.cos theta * Real.sin |Complex.arg w| := by
    rw [show Real.sin theta / Real.cos theta * (‖w‖ * Real.cos |Complex.arg w|) =
      ‖w‖ * (Real.sin theta * Real.cos |Complex.arg w| / Real.cos theta) by ring,
      mul_lt_mul_iff_of_pos_left hnorm,div_lt_iff₀ hcos,mul_comm (Real.sin |Complex.arg w|)]
  rw [he]
  have hsin : Real.sin theta * Real.cos |w.arg| < Real.cos theta * Real.sin |w.arg| ↔
      0 < Real.sin (|w.arg|-theta) := by rw [Real.sin_sub]; constructor <;> intro h <;> linarith
  rw [hsin]
  constructor
  · intro hh
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hh) (by linarith)
  · intro hh
    by_contra! hn
    have h := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hn)
      (show -Real.pi ≤ |w.arg|-theta by linarith [abs_nonneg w.arg,Real.pi_pos])
    linarith

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaRegion_eq_slope (eta theta : ℝ) (ht0 : 0 < theta) (ht : theta < Real.pi/2) :
    deltaRegion eta theta = deltaSlopeRegion eta (Real.tan theta) := by
  ext z
  unfold deltaRegion deltaSlopeRegion
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨hz,hne,harg⟩
    have h := (delta_arg_slope ht0 ht (sub_ne_zero.mpr hne)).mp harg
    exact ⟨hz,by simpa using h⟩
  · rintro ⟨hz,hs⟩
    have hne : z ≠ 1 := by intro h; simp [h] at hs
    refine ⟨hz,hne,(delta_arg_slope ht0 ht (sub_ne_zero.mpr hne)).mpr ?_⟩
    simpa using hs

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaSlope_open (eta k : ℝ) : IsOpen (deltaSlopeRegion eta k) := by
  change IsOpen ({z : ℂ | ‖z‖ < 1+eta} ∩ {z : ℂ | k*(z.re-1) < |z.im|})
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (f:=fun z : ℂ => k*(z.re-1)) (g:=fun z : ℂ => |z.im|) (by fun_prop) (by fun_prop))

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaSlope_unitBall {eta k : ℝ} (he : 0 < eta) (hk : 0 < k) :
    Metric.ball (0:ℂ) 1 ⊆ deltaSlopeRegion eta k := by
  intro z hz
  have hz' : ‖z‖<1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
  have hre : z.re<1 := (Complex.re_le_norm _).trans_lt hz'
  exact ⟨by linarith,mul_neg_of_pos_of_neg hk (sub_neg.mpr hre) |>.trans_le (abs_nonneg _)⟩

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaSlope_starConvex {eta k : ℝ} (hk : 0 < k) :
    StarConvex ℝ (0:ℂ) (deltaSlopeRegion eta k) := by
  intro z hz a b ha hb hab
  change a • (0:ℂ) + b • z ∈ deltaSlopeRegion eta k
  change ‖a • (0:ℂ) + b • z‖ < 1+eta ∧ k*((a • (0:ℂ) + b • z).re-1) < |(a • (0:ℂ) + b • z).im|
  simp only [Complex.real_smul,mul_zero,zero_add]
  have hb1 : b ≤ 1 := by linarith
  rcases hz with ⟨hz,hs⟩
  constructor
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)).trans_lt (by simpa using hz)
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_nonneg hb]
    by_cases hb0 : b=0
    · simp [hb0,hk]
    · nlinarith [mul_lt_mul_of_pos_left hs (lt_of_le_of_ne hb (Ne.symm hb0)),
        mul_nonneg hk.le (sub_nonneg.mpr hb1)]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def radialPrimitive (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0:ℝ)..1, z * f ((t:ℂ)*z)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem radialPrimitive_hasDeriv {U : Set ℂ} (ho : IsOpen U)
    (hst : StarConvex ℝ (0:ℂ) U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (radialPrimitive f) (f z) z := by
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let s := Metric.closedBall z (r/2)
  have hs : s ∈ 𝓝 z := Metric.closedBall_mem_nhds _ (by positivity)
  have hsU : s ⊆ U := (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hrU
  have hsz : z ∈ s := by simp [s,show 0≤r/2 by positivity]
  let F : ℂ → ℝ → ℂ := fun x t => x * f ((t:ℂ)*x)
  let F' : ℂ → ℝ → ℂ := fun x t => f ((t:ℂ)*x) + x*deriv f ((t:ℂ)*x)*(t:ℂ)
  have htu : ∀ x ∈ U, ∀ t ∈ Set.Icc (0:ℝ) 1, (t:ℂ)*x ∈ U := by
    intro x hx t ht
    exact hst.smul_mem hx ht.1 ht.2
  have hcF : ∀ x ∈ U, ContinuousOn (F x) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    exact continuousOn_const.mul (hf.continuousOn.comp (by fun_prop) (htu x hx))
  have hcF' : ∀ x ∈ U, ContinuousOn (F' x) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    have hcf := hf.continuousOn.comp (show ContinuousOn (fun t : ℝ => (t:ℂ)*x) (Set.Icc 0 1) by fun_prop) (htu x hx)
    have hcd := hf.deriv.continuousOn.comp (show ContinuousOn (fun t : ℝ => (t:ℂ)*x) (Set.Icc 0 1) by fun_prop) (htu x hx)
    exact hcf.add (continuousOn_const.mul hcd |>.mul Complex.continuous_ofReal.continuousOn)
  have hcProd : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (s ×ˢ Set.Icc (0:ℝ) 1) := by
    have hmap : MapsTo (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) (s ×ˢ Set.Icc (0:ℝ) 1) U :=
      fun p hp => htu p.1 (hsU hp.1) p.2 hp.2
    have hc := hf.continuousOn.comp (show ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) _ by fun_prop) hmap
    have hd := hf.deriv.continuousOn.comp (show ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ)*p.1) _ by fun_prop) hmap
    exact hc.add (continuous_fst.continuousOn.mul hd |>.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z (r/2)).prod isCompact_Icc).exists_bound_of_continuousOn hcProd
  have hDiff (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : ℂ) (hx : x ∈ s) :
      HasDerivAt (fun x => F x t) (F' x t) x := by
    have h := (hf _ (htu x (hsU hx) t ht)).differentiableAt.hasDerivAt
    have hd := (hasDerivAt_id x).mul (h.comp x ((hasDerivAt_id x).const_mul (t:ℂ)))
    convert hd using 1
    simp [F']
    ring
  have hFmeas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
    filter_upwards [hs] with x hx
    apply ((hcF x (hsU hx)).mono _).aestronglyMeasurable measurableSet_uIoc
    rw [← uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Set.uIoc_subset_uIcc
  have hFint := (hcF z hz).intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1) (μ:=volume)
  have hFpmeas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
    apply ((hcF' z hz).mono _).aestronglyMeasurable measurableSet_uIoc
    rw [← uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact Set.uIoc_subset_uIcc
  have hB : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0:ℝ) 1 → ∀ x ∈ s, ‖F' x t‖ ≤ (fun _ : ℝ => C) t :=
    Filter.Eventually.of_forall fun t ht x hx =>
      hC (x,t) ⟨hx,by
        have hh := Set.uIoc_subset_uIcc ht
        rwa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hh⟩
  have hD : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0:ℝ) 1 → ∀ x ∈ s, HasDerivAt (fun x => F x t) (F' x t) x :=
    Filter.Eventually.of_forall fun t ht x hx => hDiff t (by
      have hh := Set.uIoc_subset_uIcc ht
      rwa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hh) x hx
  have hP := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFmeas hFint hFpmeas hB
    intervalIntegrable_const hD
  have hFTC : (∫ t : ℝ in (0:ℝ)..1, F' z t) = f z := by
    have hh : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (t:ℂ) * f ((t:ℂ)*z)) (F' z t) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      have hfz := (hf _ (htu z hz t ht)).differentiableAt.hasDerivAt
      have hcomplex := (hasDerivAt_id (t:ℂ)).mul (hfz.comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const z))
      have hreal := hcomplex.comp_ofReal
      convert hreal using 1
      simp [F']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh hP.1]
    simp
  rw [hFTC] at hP
  exact hP.2

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def deltaCoeff (g : ℂ → ℂ) (j : ℕ) : ℂ := PowerSeries.coeff j (poleTaylor g)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaTaylorRemainder {U : Set ℂ} {g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ g U) (h0 : (0:ℂ) ∈ U) (n : ℕ) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧ ∀ z : ℂ,
      g z = (∑ j ∈ range (n+1), deltaCoeff g j * z^j) + z^(n+1)*R z := by
  obtain ⟨R,hR,hr⟩ := (hf 0 h0).exists_eq_sum_add_pow_mul (n+1)
  have he (z : ℂ) : g z = (∑ j ∈ range (n+1), deltaCoeff g j*z^j) + z^(n+1)*R z := by
    rw [hr z]
    simp only [smul_eq_mul,deltaCoeff,poleTaylor_coeff]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  refine ⟨R,?_,he⟩
  intro z hz
  by_cases h : z=0
  · simpa [h] using hR
  · have hpoly : AnalyticAt ℂ (fun w : ℂ => ∑ j ∈ range (n+1), deltaCoeff g j*w^j) z := by
      apply Finset.analyticAt_fun_sum
      intro j hj
      fun_prop
    have han : AnalyticAt ℂ (fun w : ℂ => (g w - ∑ j ∈ range (n+1), deltaCoeff g j*w^j)/w^(n+1)) z :=
      ((hf z hz).sub hpoly).div (by fun_prop) (pow_ne_zero _ h)
    apply han.congr
    filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
    have hw0 : w ≠ 0 := hw
    rw [he w]
    field_simp
    ring

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def logIntegrand (g : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  g (Complex.exp w) * Complex.exp (-(n:ℂ)*w)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def logPrimitive (g R : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  radialPrimitive R (Complex.exp w) +
    (∑ j ∈ range n, (deltaCoeff g j / ((j:ℂ)-(n:ℂ))) * Complex.exp (((j:ℂ)-(n:ℂ))*w)) +
    deltaCoeff g n * w

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem logPrimitive_hasDeriv {U : Set ℂ} {g R : ℂ → ℂ} (ho : IsOpen U)
    (hst : StarConvex ℝ (0:ℂ) U) (hR : AnalyticOnNhd ℂ R U) (n : ℕ)
    (hg : ∀ z, g z = (∑ j ∈ range (n+1), deltaCoeff g j*z^j)+z^(n+1)*R z)
    {w : ℂ} (hw : Complex.exp w ∈ U) :
    HasDerivAt (logPrimitive g R n) (logIntegrand g n w) w := by
  have h₁ := (radialPrimitive_hasDeriv ho hst hR hw).comp w (Complex.hasDerivAt_exp w)
  have h₂ : HasDerivAt (fun w : ℂ => ∑ j ∈ range n,
      (deltaCoeff g j / ((j:ℂ)-(n:ℂ))) * Complex.exp (((j:ℂ)-(n:ℂ))*w))
      (∑ j ∈ range n, deltaCoeff g j * Complex.exp (((j:ℂ)-(n:ℂ))*w)) w := by
    apply HasDerivAt.fun_sum
    intro j hj
    have hjn : j < n := mem_range.mp hj
    have hne : (j:ℂ)-(n:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjn.ne)
    have h := ((Complex.hasDerivAt_exp (((j:ℂ)-(n:ℂ))*w)).comp w
      ((hasDerivAt_id w).const_mul ((j:ℂ)-(n:ℂ)))).const_mul (deltaCoeff g j / ((j:ℂ)-(n:ℂ)))
    convert h using 1
    dsimp
    field_simp
  have h₃ := (hasDerivAt_id w).const_mul (deltaCoeff g n)
  have h := (h₁.add h₂).add h₃
  unfold logPrimitive logIntegrand
  convert h using 1
  simp only [mul_one]
  rw [hg (Complex.exp w),Finset.sum_range_succ,add_mul,add_mul,Finset.sum_mul,
    pow_succ]
  have hexp : Complex.exp (-(n:ℂ)*w) = (Complex.exp w^n)⁻¹ := by
    rw [neg_mul,Complex.exp_neg,Complex.exp_nat_mul]
  rw [hexp]
  have he (j : ℕ) : Complex.exp w^j * (Complex.exp w^n)⁻¹ =
      Complex.exp (((j:ℂ)-(n:ℂ))*w) := by
    rw [sub_mul,Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_nat_mul,div_eq_mul_inv]
  have hsum : (∑ j ∈ range n, deltaCoeff g j * Complex.exp w^j * (Complex.exp w^n)⁻¹) =
      ∑ j ∈ range n, deltaCoeff g j * Complex.exp (((j:ℂ)-(n:ℂ))*w) := by
    apply sum_congr rfl
    intro j hj
    rw [mul_assoc,he]
  rw [hsum]
  have hnz : Complex.exp w^n ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [show deltaCoeff g n * Complex.exp w ^ n * (Complex.exp w ^ n)⁻¹ = deltaCoeff g n by
    rw [mul_assoc,mul_inv_cancel₀ hnz,mul_one],
    show Complex.exp w ^ n * Complex.exp w * R (Complex.exp w) * (Complex.exp w ^ n)⁻¹ =
      R (Complex.exp w) * Complex.exp w by
    calc
      _ = (Complex.exp w ^ n * (Complex.exp w ^ n)⁻¹) * (R (Complex.exp w)*Complex.exp w) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hnz,one_mul] ]
  ring

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem logPrimitive_periodic_difference (g R : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    logPrimitive g R n (w+2*(Real.pi:ℂ)*Complex.I) - logPrimitive g R n w =
      (2*(Real.pi:ℂ)*Complex.I)*deltaCoeff g n := by
  unfold logPrimitive
  rw [Complex.exp_periodic w]
  have hs : (∑ j ∈ range n, deltaCoeff g j / ((j:ℂ)-(n:ℂ)) *
      Complex.exp (((j:ℂ)-(n:ℂ))*(w+2*(Real.pi:ℂ)*Complex.I))) =
      ∑ j ∈ range n, deltaCoeff g j / ((j:ℂ)-(n:ℂ)) *
      Complex.exp (((j:ℂ)-(n:ℂ))*w) := by
    apply sum_congr rfl
    intro j hj
    congr 1
    simp only [sub_mul,Complex.exp_sub,Complex.exp_nat_mul]
    rw [Complex.exp_periodic w]
  rw [hs]
  ring

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def logSegmentIntegral (g : ℂ → ℂ) (n : ℕ) (a b : ℂ) (u v : ℝ) :=
  ∫ t : ℝ in u..v, logIntegrand g n (a+(t:ℂ)*b)*b

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem logSegmentIntegral_eq {U : Set ℂ} {g R : ℂ → ℂ} (ho : IsOpen U)
    (hst : StarConvex ℝ (0:ℂ) U) (hR : AnalyticOnNhd ℂ R U) (n : ℕ)
    (hg : ∀ z, g z = (∑ j ∈ range (n+1), deltaCoeff g j*z^j)+z^(n+1)*R z)
    (hga : AnalyticOnNhd ℂ g U) {a b : ℂ} {u v : ℝ}
    (hpath : ∀ t ∈ Set.uIcc u v, Complex.exp (a+(t:ℂ)*b) ∈ U) :
    logSegmentIntegral g n a b u v =
      logPrimitive g R n (a+(v:ℂ)*b)-logPrimitive g R n (a+(u:ℂ)*b) := by
  unfold logSegmentIntegral
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have h := logPrimitive_hasDeriv ho hst hR n hg (hpath t ht)
    have h' := h.comp (t:ℂ) (((hasDerivAt_id (t:ℂ)).mul_const b).const_add a)
    simpa only [one_mul] using h'.comp_ofReal
  · have hc : ContinuousOn (fun t : ℝ => Complex.exp (a+(t:ℂ)*b)) (Set.uIcc u v) := by fun_prop
    have hg' := hga.continuousOn.comp hc hpath
    unfold logIntegrand
    exact (hg'.mul (by fun_prop) |>.mul continuousOn_const).intervalIntegrable

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem logSegment_actual_cauchy_integral (g : ℂ → ℂ) (n : ℕ) (a b : ℂ) (u v : ℝ) :
    logSegmentIntegral g n a b u v =
      ∫ t : ℝ in u..v, (g (Complex.exp (a+(t:ℂ)*b)) /
        Complex.exp (a+(t:ℂ)*b)^(n+1)) * deriv (fun t : ℝ => Complex.exp (a+(t:ℂ)*b)) t := by
  unfold logSegmentIntegral logIntegrand
  apply intervalIntegral.integral_congr
  intro t ht
  have h := ((Complex.hasDerivAt_exp (a+(t:ℂ)*b)).comp (t:ℂ)
    (((hasDerivAt_id (t:ℂ)).mul_const b).const_add a)).comp_ofReal
  change HasDerivAt (fun t : ℝ => Complex.exp (a+(t:ℂ)*b)) _ t at h
  change g (Complex.exp (a+(t:ℂ)*b)) * Complex.exp (-(n:ℂ)*(a+(t:ℂ)*b))*b =
    g (Complex.exp (a+(t:ℂ)*b))/Complex.exp (a+(t:ℂ)*b)^(n+1)*deriv (fun t : ℝ => Complex.exp (a+(t:ℂ)*b)) t
  rw [h.deriv]
  rw [neg_mul,Complex.exp_neg,Complex.exp_nat_mul,pow_succ]
  field_simp [Complex.exp_ne_zero]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem delta_log_mem {eta k c a x y : ℝ} (hk : 0 < k)
    (hkc : k*c < 1/2) (ha : Real.exp a < 1+eta)
    (hx : x ≤ a) (hy : |y| ≤ Real.pi) (hxy : x ≤ c*|y|) (hy0 : y=0 → x<0) :
    Complex.exp ((x:ℂ)+(y:ℂ)*Complex.I) ∈ deltaSlopeRegion eta k := by
  have hre : (((x:ℂ)+(y:ℂ)*Complex.I)).re = x := by simp [Complex.mul_re]
  have him : (((x:ℂ)+(y:ℂ)*Complex.I)).im = y := by simp [Complex.mul_im]
  change ‖Complex.exp ((x:ℂ)+(y:ℂ)*Complex.I)‖ < 1+eta ∧
    k*((Complex.exp ((x:ℂ)+(y:ℂ)*Complex.I)).re-1) <
      |(Complex.exp ((x:ℂ)+(y:ℂ)*Complex.I)).im|
  rw [Complex.norm_exp,Complex.exp_re,Complex.exp_im,hre,him,abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine ⟨(Real.exp_le_exp.mpr hx).trans_lt ha,?_⟩
  have hex : Real.exp x ≠ 0 := Real.exp_ne_zero _
  have ht : k*(Real.cos y - Real.exp (-x)) < |Real.sin y| := by
    by_cases hz : y=0
    · subst y
      have he : 1 < Real.exp (-x) := by
        simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0:ℝ) < -x by linarith [hy0 rfl])
      simp only [Real.cos_zero,Real.sin_zero,abs_zero]
      exact mul_neg_of_pos_of_neg hk (sub_neg.mpr he)
    · by_cases hsmall : |y| ≤ Real.pi/2
      · have h1 : Real.cos y - Real.exp (-x) ≤ x := by
          linarith [Real.cos_le_one y,Real.one_sub_le_exp_neg x]
        have h2 : 0 < |y| := abs_pos.mpr hz
        have h3 : (1/2:ℝ) ≤ 2/Real.pi := by
          exact (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
        calc
          _ ≤ k*x := mul_le_mul_of_nonneg_left h1 hk.le
          _ ≤ k*(c*|y|) := mul_le_mul_of_nonneg_left hxy hk.le
          _ < (1/2:ℝ)*|y| := by nlinarith [mul_lt_mul_of_pos_right hkc h2]
          _ ≤ (2/Real.pi)*|y| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
          _ ≤ _ := Real.mul_abs_le_abs_sin hsmall
      · have hcos : Real.cos y ≤ 0 := by
          rw [← Real.cos_abs]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hsmall) (by linarith [Real.pi_pos])
        exact (mul_neg_of_pos_of_neg hk (sub_neg.mpr (hcos.trans_lt (Real.exp_pos _)))).trans_le (abs_nonneg _)
  calc
    _ = Real.exp x * (k*(Real.cos y - Real.exp (-x))) := by
      rw [Real.exp_neg]
      field_simp
    _ < _ := mul_lt_mul_of_pos_left ht (Real.exp_pos _)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def deltaContourIntegral (g : ℂ → ℂ) (n : ℕ) (a c d b : ℝ) : ℂ :=
  logSegmentIntegral g n (a:ℂ) Complex.I (-Real.pi) (-b) +
  logSegmentIntegral g n (-d:ℂ) (-(c:ℂ)+Complex.I) (-b) 0 +
  logSegmentIntegral g n (-d:ℂ) ((c:ℂ)+Complex.I) 0 b +
  logSegmentIntegral g n (a:ℂ) Complex.I b Real.pi

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaContour_identity {eta k c a d b : ℝ} (he : 0<eta) (hk : 0<k)
    (hc : 0<c) (hkc : k*c<1/2) (hd : 0<d) (hb : 0<b) (hbpi : b≤Real.pi)
    (hab : a+d=c*b) (ha : Real.exp a<1+eta)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (deltaSlopeRegion eta k)) (n : ℕ) :
    deltaContourIntegral g n a c d b = (2*(Real.pi:ℂ)*Complex.I)*deltaCoeff g n := by
  let U := deltaSlopeRegion eta k
  have h0 : (0:ℂ) ∈ U := deltaSlope_unitBall he hk (by simp)
  obtain ⟨R,hR,hgR⟩ := deltaTaylorRemainder hg h0 n
  have h1 : ∀ t ∈ Set.uIcc (-Real.pi) (-b), Complex.exp ((a:ℂ)+(t:ℂ)*Complex.I) ∈ U := by
    intro t ht
    rw [uIcc_of_le (by linarith : -Real.pi≤ -b)] at ht
    apply delta_log_mem hk hkc ha le_rfl
    · rw [abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1]
    · rw [abs_of_nonpos (by linarith [ht.2])]
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hc.le]
    · intro h
      linarith [ht.2]
  have h2 : ∀ t ∈ Set.uIcc (-b) 0, Complex.exp ((-d:ℂ)+(t:ℂ)*(-(c:ℂ)+Complex.I)) ∈ U := by
    intro t ht
    rw [uIcc_of_le (by linarith : -b≤0)] at ht
    have heq : (-d:ℂ)+(t:ℂ)*(-(c:ℂ)+Complex.I) = ((-d-c*t:ℝ):ℂ)+(t:ℂ)*Complex.I := by
      push_cast
      ring
    rw [heq]
    apply delta_log_mem hk hkc ha
    · nlinarith [mul_le_mul_of_nonneg_left ht.1 hc.le]
    · rw [abs_of_nonpos ht.2]
      linarith [ht.1]
    · rw [abs_of_nonpos ht.2]
      linarith
    · intro h
      simp [h,hd]
  have h3 : ∀ t ∈ Set.uIcc 0 b, Complex.exp ((-d:ℂ)+(t:ℂ)*((c:ℂ)+Complex.I)) ∈ U := by
    intro t ht
    rw [uIcc_of_le hb.le] at ht
    have heq : (-d:ℂ)+(t:ℂ)*((c:ℂ)+Complex.I) = ((-d+c*t:ℝ):ℂ)+(t:ℂ)*Complex.I := by
      push_cast
      ring
    rw [heq]
    apply delta_log_mem hk hkc ha
    · nlinarith [mul_le_mul_of_nonneg_left ht.2 hc.le]
    · rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    · rw [abs_of_nonneg ht.1]
      linarith
    · intro h
      simp [h,hd]
  have h4 : ∀ t ∈ Set.uIcc b Real.pi, Complex.exp ((a:ℂ)+(t:ℂ)*Complex.I) ∈ U := by
    intro t ht
    rw [uIcc_of_le hbpi] at ht
    apply delta_log_mem hk hkc ha le_rfl
    · rw [abs_of_nonneg (hb.le.trans ht.1)]
      exact ht.2
    · rw [abs_of_nonneg (hb.le.trans ht.1)]
      nlinarith [mul_le_mul_of_nonneg_left ht.1 hc.le]
    · intro h
      linarith [ht.1]
  have he1 := logSegmentIntegral_eq (deltaSlope_open eta k) (deltaSlope_starConvex hk) hR n hgR hg h1
  have he2 := logSegmentIntegral_eq (deltaSlope_open eta k) (deltaSlope_starConvex hk) hR n hgR hg h2
  have he3 := logSegmentIntegral_eq (deltaSlope_open eta k) (deltaSlope_starConvex hk) hR n hgR hg h3
  have he4 := logSegmentIntegral_eq (deltaSlope_open eta k) (deltaSlope_starConvex hk) hR n hgR hg h4
  unfold deltaContourIntegral
  rw [he1,he2,he3,he4]
  have hab' : (a:ℂ)+(d:ℂ) = (c:ℂ)*(b:ℂ) := by exact_mod_cast hab
  push_cast
  have hex2 : -(d:ℂ) + -(b:ℂ) * (-(c:ℂ)+Complex.I) = (a:ℂ) + -(b:ℂ)*Complex.I := by
    linear_combination -hab'
  have hex3 : -(d:ℂ) + (b:ℂ) * ((c:ℂ)+Complex.I) = (a:ℂ) + (b:ℂ)*Complex.I := by
    linear_combination -hab'
  rw [hex2,hex3]
  have htel : (a:ℂ)+(Real.pi:ℂ)*Complex.I =
      ((a:ℂ)-(Real.pi:ℂ)*Complex.I)+2*(Real.pi:ℂ)*Complex.I := by ring
  simp only [zero_mul,add_zero,neg_mul]
  calc
    _ = logPrimitive g R n ((a:ℂ)+(Real.pi:ℂ)*Complex.I) -
        logPrimitive g R n ((a:ℂ)-(Real.pi:ℂ)*Complex.I) := by ring_nf
    _ = _ := by rw [htel,logPrimitive_periodic_difference]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaContour_true_deformation {eta k c a d b : ℝ} (he : 0<eta) (hk : 0<k)
    (hc : 0<c) (hkc : k*c<1/2) (hd : 0<d) (hb : 0<b) (hbpi : b≤Real.pi)
    (hab : a+d=c*b) (ha : Real.exp a<1+eta)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (deltaSlopeRegion eta k)) (n : ℕ) :
    deltaContourIntegral g n a c d b =
      logSegmentIntegral g n (-1:ℂ) Complex.I (-Real.pi) Real.pi := by
  rw [deltaContour_identity he hk hc hkc hd hb hbpi hab ha hg]
  have h0 : (0:ℂ) ∈ deltaSlopeRegion eta k := deltaSlope_unitBall he hk (by simp)
  obtain ⟨R,hR,hgR⟩ := deltaTaylorRemainder hg h0 n
  have hp : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      Complex.exp (-1+(t:ℂ)*Complex.I) ∈ deltaSlopeRegion eta k := by
    intro t ht
    apply deltaSlope_unitBall he hk
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_exp]
    simp [Complex.add_re,Complex.mul_re]
  rw [logSegmentIntegral_eq (deltaSlope_open eta k) (deltaSlope_starConvex hk) hR n hgR hg hp]
  push_cast
  have htel : -1+(Real.pi:ℂ)*Complex.I =
      (-1+-(Real.pi:ℂ)*Complex.I)+2*(Real.pi:ℂ)*Complex.I := by ring
  rw [htel,logPrimitive_periodic_difference]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem shifted_power_bounded_by_exp (beta c : ℝ) (hc : 0<c) :
    ∃ K : ℝ, 0≤K ∧ ∀ t : ℝ, 0≤t →
      (1+t)^beta ≤ K * Real.exp (c*t/2) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop beta (show 0<c/2 by positivity)).isBigO
  obtain ⟨B,hB⟩ := isBigO_iff.mp h
  obtain ⟨L,hL⟩ := eventually_atTop.mp hB
  let L' := max L 1
  have hcont : ContinuousOn (fun x : ℝ => x^beta) (Set.Icc 1 L') := by
    apply continuous_id.continuousOn.rpow_const
    intro x hx
    left
    change x ≠ 0
    linarith [hx.1]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let Q := max |B| |M|
  have hQ : 0≤Q := (abs_nonneg B).trans (le_max_left _ _)
  refine ⟨Q*Real.exp (c/2),mul_nonneg hQ (Real.exp_pos _).le,fun t ht => ?_⟩
  have hx : 1≤1+t := by linarith
  have hx0 : 0≤1+t := by linarith
  have hin : (1+t)^beta ≤ Q*Real.exp (c/2*(1+t)) := by
    by_cases hge : L'≤1+t
    · have hh := hL (1+t) ((le_max_left L 1).trans hge)
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx0 _),
        abs_of_pos (Real.exp_pos _)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (le_max_left _ _))
        (Real.exp_pos _).le)
    · have hh := hM (1+t) ⟨hx,(le_of_not_ge hge)⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx0 _)] at hh
      calc
        _ ≤ Q := hh.trans ((le_abs_self M).trans (le_max_right _ _))
        _ ≤ Q*Real.exp (c/2*(1+t)) := by
          have he : 1≤Real.exp (c/2*(1+t)) := Real.one_le_exp (by positivity)
          nlinarith [mul_nonneg hQ (sub_nonneg.mpr he)]
  convert hin using 1
  rw [show c/2*(1+t)=c/2+c*t/2 by ring,Real.exp_add]
  ring

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def spiralLog (c d s t : ℝ) : ℂ :=
  ((c*t-d:ℝ):ℂ)+((s*t:ℝ):ℂ)*Complex.I

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem spiralLog_norms {c d s t : ℝ} (hc : 0≤c) (hc1 : c≤1)
    (hd : 0<d) (ht : 0≤t) (hs : |s|=1) :
    (d+t)/3 ≤ ‖spiralLog c d s t‖ ∧ ‖spiralLog c d s t‖ ≤ 2*t+d := by
  have hre : (spiralLog c d s t).re = c*t-d := by simp [spiralLog,Complex.mul_re]
  have him : (spiralLog c d s t).im = s*t := by simp [spiralLog,Complex.mul_im]
  have h1 := Complex.abs_re_le_norm (spiralLog c d s t)
  rw [hre] at h1
  have h2 := Complex.abs_im_le_norm (spiralLog c d s t)
  rw [him,abs_mul,hs,abs_of_nonneg ht,one_mul] at h2
  have hct : c*t ≤ t := (mul_le_mul_of_nonneg_right hc1 ht).trans_eq (one_mul _)
  have hD : d ≤ 2*‖spiralLog c d s t‖ := by
    linarith [neg_abs_le (c*t-d),h2,hct]
  constructor
  · linarith
  · calc
      _ ≤ ‖((c*t-d:ℝ):ℂ)‖ + ‖((s*t:ℝ):ℂ)*Complex.I‖ := norm_add_le _ _
      _ ≤ 2*t+d := by
        rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,hs,
          abs_of_nonneg ht,one_mul]
        have habs : |c*t-d| ≤ c*t+d := by
          exact abs_le.mpr ⟨by linarith [mul_nonneg hc ht],by linarith⟩
        linarith

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem spiral_distance {c d s t : ℝ} (hc : 0≤c) (hc1 : c≤1) (hd : 0<d) (ht : 0≤t)
    (hs : |s|=1) (hsmall : 2*t+d≤1/2) :
    (d+t)/6 ≤ ‖Complex.exp (spiralLog c d s t)-1‖ ∧
      ‖Complex.exp (spiralLog c d s t)-1‖ ≤ 4*(d+t) := by
  obtain ⟨hlo,hhi⟩ := spiralLog_norms hc hc1 hd ht hs
  have hw : ‖spiralLog c d s t‖ ≤ 1/2 := hhi.trans hsmall
  have hsmall1 : ‖spiralLog c d s t‖ ≤ 1 := by linarith
  have he := Complex.norm_exp_sub_one_sub_id_le hsmall1
  have htri : ‖spiralLog c d s t‖ ≤ ‖Complex.exp (spiralLog c d s t)-1‖ +
      ‖Complex.exp (spiralLog c d s t)-1-spiralLog c d s t‖ := by
    have h := norm_sub_le (Complex.exp (spiralLog c d s t)-1)
      (Complex.exp (spiralLog c d s t)-1-spiralLog c d s t)
    rw [show (Complex.exp (spiralLog c d s t)-1) -
      (Complex.exp (spiralLog c d s t)-1-spiralLog c d s t) = spiralLog c d s t by ring] at h
    exact h
  have hprod : ‖spiralLog c d s t‖^2 ≤ ‖spiralLog c d s t‖/2 := by
    nlinarith [mul_nonneg (norm_nonneg (spiralLog c d s t)) (sub_nonneg.mpr hw)]
  have hs2 := Complex.norm_exp_sub_one_le hsmall1
  constructor <;> linarith

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem spiral_power_bound {beta t d r : ℝ} (hd : 0<d) (ht : 0≤t)
    (hlo : (d+t)/6≤r) (hhi : r≤4*(d+t)) :
    r^beta ≤ max ((1/6:ℝ)^beta) ((4:ℝ)^beta) * (d+t)^beta := by
  have hx : 0<d+t := by linarith
  have hr : 0<r := (by positivity : 0<(d+t)/6).trans_le hlo
  by_cases hb : 0≤beta
  · calc
      _ ≤ (4*(d+t))^beta := Real.rpow_le_rpow hr.le hhi hb
      _ = (4:ℝ)^beta*(d+t)^beta := Real.mul_rpow (by norm_num) hx.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · calc
      _ ≤ ((d+t)/6)^beta := Real.rpow_le_rpow_of_nonpos (by positivity) hlo (le_of_not_ge hb)
      _ = (1/6:ℝ)^beta*(d+t)^beta := by
        rw [show (d+t)/6 = (1/6)*(d+t) by ring,Real.mul_rpow (by norm_num) hx.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem scaled_spiral_power {beta c K N t : ℝ}
    (hbound : ∀ u : ℝ, 0≤u → (1+u)^beta ≤ K*Real.exp (c*u/2))
    (hN : 0<N) (ht : 0≤t) :
    (N⁻¹+t)^beta * Real.exp (-N*c*t) ≤
      K*N^(-beta)*Real.exp (-(c*N/2)*t) := by
  have hu := hbound (N*t) (mul_nonneg hN.le ht)
  have he : N⁻¹+t=(1+N*t)/N := by field_simp
  rw [he,Real.div_rpow (by positivity) hN.le,div_eq_mul_inv,← Real.rpow_neg hN.le]
  calc
    _ ≤ (K*Real.exp (c*(N*t)/2)*N^(-beta))*Real.exp (-N*c*t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
    _ = _ := by
      rw [show (K*Real.exp (c*(N*t)/2)*N^(-beta))*Real.exp (-N*c*t) =
        K*N^(-beta)*(Real.exp (c*(N*t)/2)*Real.exp (-N*c*t)) by ring,
        ← Real.exp_add,show c*(N*t)/2 + -N*c*t = -(c*N/2)*t by ring]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem exp_decay_integral_bound {lambda b : ℝ} (hl : 0<lambda) :
    (∫ t : ℝ in (0:ℝ)..b, Real.exp (-lambda*t)) ≤ lambda⁻¹ := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hl.ne'),integral_exp]
  simp only [mul_zero,Real.exp_zero,smul_eq_mul]
  rw [inv_neg]
  have h := Real.exp_pos (-lambda*b)
  nlinarith [mul_nonneg (inv_nonneg.mpr hl.le) h.le]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def spiralPowerConstant (beta : ℝ) : ℝ :=
  max ((1/6:ℝ)^beta) ((4:ℝ)^beta)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem spiralPowerConstant_nonneg (beta : ℝ) : 0 ≤ spiralPowerConstant beta :=
  (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/6) _).trans (le_max_left _ _)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem spiral_integrand_bound {g : ℂ → ℂ} {beta c A K s t : ℝ} {n : ℕ}
    (hn : 0<n) (hc : 0<c) (hc1 : c≤1)
    (hA : 0≤A) (hs : |s|=1) (ht : 0≤t)
    (hsmall : 2*t+(n:ℝ)⁻¹≤1/2)
    (hbound : ∀ u : ℝ, 0≤u → (1+u)^beta ≤ K*Real.exp (c*u/2))
    (hg : ‖g (Complex.exp (spiralLog c (n:ℝ)⁻¹ s t))‖ ≤
      A * ‖Complex.exp (spiralLog c (n:ℝ)⁻¹ s t)-1‖^beta) :
    ‖logIntegrand g n (spiralLog c (n:ℝ)⁻¹ s t) * (((s*c:ℝ):ℂ)+Complex.I)‖ ≤
      2*A*spiralPowerConstant beta*K*Real.exp 1*(n:ℝ)^(-beta)*Real.exp (-(c*(n:ℝ)/2)*t) := by
  let N : ℝ := n
  have hN : 0<N := by change 0<(n:ℝ); exact_mod_cast hn
  obtain ⟨hlo,hhi⟩ := spiral_distance hc.le hc1 (inv_pos.mpr hN) ht hs hsmall
  have hβ := spiral_power_bound (beta:=beta) (inv_pos.mpr hN) ht hlo hhi
  have hscale := scaled_spiral_power hbound hN ht
  let w := spiralLog c N⁻¹ s t
  have hExp : ‖Complex.exp (-(n:ℂ)*w)‖ = Real.exp (1-N*c*t) := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.natCast_re,Complex.natCast_im,
      neg_zero,zero_mul,sub_zero]
    have hre : w.re=c*t-N⁻¹ := by simp [w,spiralLog,Complex.mul_re]
    rw [hre]
    congr 1
    change -N*(c*t-N⁻¹) = _
    have hmul := mul_inv_cancel₀ hN.ne'
    linear_combination hmul
  have hb : ‖((s*c:ℝ):ℂ)+Complex.I‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_mul,hs,abs_of_nonneg hc.le,one_mul]
    linarith
  change ‖logIntegrand g n w * (((s*c:ℝ):ℂ)+Complex.I)‖ ≤ _
  rw [logIntegrand,norm_mul,norm_mul,hExp]
  calc
    _ ≤ (A * ‖Complex.exp w-1‖^beta * Real.exp (1-N*c*t))*2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hg (by positivity)) hb (norm_nonneg _) (by positivity)
    _ ≤ 2*A*spiralPowerConstant beta*(N⁻¹+t)^beta*Real.exp (1-N*c*t) := by
      change A * ‖Complex.exp (spiralLog c N⁻¹ s t)-1‖^beta * Real.exp (1-N*c*t) * 2 ≤ _
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hA) (Real.exp_pos (1-N*c*t)).le)
        (by norm_num : 0≤(2:ℝ))
      unfold spiralPowerConstant
      calc
        _ ≤ A*(max ((1/6:ℝ)^beta) (4^beta)*(N⁻¹+t)^beta)*Real.exp (1-N*c*t)*2 := h
        _ = _ := by ring
    _ = 2*A*spiralPowerConstant beta*Real.exp 1*((N⁻¹+t)^beta*Real.exp (-N*c*t)) := by
      rw [show 1-N*c*t = 1+(-N*c*t) by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hscale (show 0≤2*A*spiralPowerConstant beta*Real.exp 1 from
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) (spiralPowerConstant_nonneg _)) (Real.exp_pos _).le)
      convert h using 1
      ring

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
noncomputable def spiralIntegralConstant (beta c A K : ℝ) : ℝ :=
  (2*A*spiralPowerConstant beta*K*Real.exp 1) * (2/c)

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem spiralIntegral_bound {g : ℂ → ℂ} {beta c A K s b : ℝ} {n : ℕ}
    (hn : 0<n) (hc : 0<c) (hc1 : c≤1) (hA : 0≤A) (hK : 0≤K)
    (hs : |s|=1) (hb : 0≤b) (hsmall : 2*b+(n:ℝ)⁻¹≤1/2)
    (hbound : ∀ u : ℝ, 0≤u → (1+u)^beta ≤ K*Real.exp (c*u/2))
    (hg : ∀ t ∈ Set.Icc (0:ℝ) b, ‖g (Complex.exp (spiralLog c (n:ℝ)⁻¹ s t))‖ ≤
      A * ‖Complex.exp (spiralLog c (n:ℝ)⁻¹ s t)-1‖^beta) :
    ‖∫ t : ℝ in (0:ℝ)..b, logIntegrand g n (spiralLog c (n:ℝ)⁻¹ s t) *
        (((s*c:ℝ):ℂ)+Complex.I)‖ ≤ spiralIntegralConstant beta c A K*(n:ℝ)^(-beta-1) := by
  let N : ℝ := n
  let D := 2*A*spiralPowerConstant beta*K*Real.exp 1
  have hN : 0<N := by change 0<(n:ℝ); exact_mod_cast hn
  have hD : 0≤D := by unfold D; positivity [spiralPowerConstant_nonneg beta]
  have hDN : 0≤D*N^(-beta) := mul_nonneg hD (by positivity)
  have hpt : ∀ t ∈ Set.Ioc (0:ℝ) b, ‖logIntegrand g n (spiralLog c N⁻¹ s t) *
      (((s*c:ℝ):ℂ)+Complex.I)‖ ≤
      D*N^(-beta)*Real.exp (-(c*N/2)*t) := by
    intro t ht
    exact spiral_integrand_bound hn hc hc1 hA hs ht.1.le (by linarith [ht.2]) hbound (hg t ⟨ht.1.le,ht.2⟩)
  have hi : IntervalIntegrable (fun t : ℝ => D*N^(-beta)*Real.exp (-(c*N/2)*t)) volume 0 b :=
    (show Continuous (fun t : ℝ => D*N^(-beta)*Real.exp (-(c*N/2)*t)) by fun_prop).intervalIntegrable _ _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall hpt) hi
  change ‖∫ t : ℝ in (0:ℝ)..b, logIntegrand g n (spiralLog c N⁻¹ s t) *
      (((s*c:ℝ):ℂ)+Complex.I)‖ ≤ _
  calc
    _ ≤ ∫ t : ℝ in (0:ℝ)..b, D*N^(-beta)*Real.exp (-(c*N/2)*t) := hnorm
    _ = D*N^(-beta)*(∫ t : ℝ in (0:ℝ)..b, Real.exp (-(c*N/2)*t)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ D*N^(-beta)*(c*N/2)⁻¹ :=
      mul_le_mul_of_nonneg_left (exp_decay_integral_bound (by positivity : 0<c*N/2)) hDN
    _ = _ := by
      unfold spiralIntegralConstant
      change D*N^(-beta)*(c*N/2)⁻¹ = D*(2/c)*N^(-beta-1)
      rw [show -beta-1 = -beta+(-1) by ring,Real.rpow_add hN,Real.rpow_neg_one]
      field_simp

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem upperSpiralIntegral_eq (g : ℂ → ℂ) (n : ℕ) (c b : ℝ) :
    logSegmentIntegral g n (-(n:ℂ)⁻¹) ((c:ℂ)+Complex.I) 0 b =
      ∫ t : ℝ in (0:ℝ)..b, logIntegrand g n (spiralLog c (n:ℝ)⁻¹ 1 t)*(((1*c:ℝ):ℂ)+Complex.I) := by
  unfold logSegmentIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have h : -(n:ℂ)⁻¹ + (t:ℂ)*((c:ℂ)+Complex.I) =
      spiralLog c (n:ℝ)⁻¹ 1 t := by unfold spiralLog; push_cast; ring
  change logIntegrand g n (-(n:ℂ)⁻¹ + (t:ℂ)*((c:ℂ)+Complex.I))*((c:ℂ)+Complex.I) =
    logIntegrand g n (spiralLog c (n:ℝ)⁻¹ 1 t)*(((1*c:ℝ):ℂ)+Complex.I)
  rw [h,one_mul]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem lowerSpiralIntegral_eq (g : ℂ → ℂ) (n : ℕ) (c b : ℝ) :
    logSegmentIntegral g n (-(n:ℂ)⁻¹) (-(c:ℂ)+Complex.I) (-b) 0 =
      ∫ t : ℝ in (0:ℝ)..b, logIntegrand g n (spiralLog c (n:ℝ)⁻¹ (-1) t)*((((-1)*c:ℝ):ℂ)+Complex.I) := by
  unfold logSegmentIntegral
  have hneg := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=b)
    (fun t : ℝ => logIntegrand g n (-(n:ℂ)⁻¹+(t:ℂ)*(-(c:ℂ)+Complex.I)) * (-(c:ℂ)+Complex.I))
  rw [neg_zero] at hneg
  rw [← hneg]
  apply intervalIntegral.integral_congr
  intro t ht
  have h : -(n:ℂ)⁻¹ + ((-t:ℝ):ℂ)*(-(c:ℂ)+Complex.I) =
      spiralLog c (n:ℝ)⁻¹ (-1) t := by unfold spiralLog; push_cast; ring
  change logIntegrand g n (-(n:ℂ)⁻¹ + ((-t:ℝ):ℂ)*(-(c:ℂ)+Complex.I))*(-(c:ℂ)+Complex.I) =
    logIntegrand g n (spiralLog c (n:ℝ)⁻¹ (-1) t)*((((-1)*c:ℝ):ℂ)+Complex.I)
  rw [h,neg_one_mul,Complex.ofReal_neg]

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaOuter_uniform_bound {eta k c a : ℝ} (hk : 0<k)
    (hc : 0<c) (hkc : k*c<1/2) (ha0 : 0<a) (ha : Real.exp a<1+eta)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (deltaSlopeRegion eta k)) :
    ∃ M : ℝ, 0≤M ∧ ∀ t : ℝ, a/c≤|t| → |t|≤Real.pi →
      ‖g (Complex.exp ((a:ℂ)+(t:ℂ)*Complex.I))‖ ≤ M := by
  let K : Set ℝ := {t | a/c≤|t| ∧ |t|≤Real.pi}
  have hK : IsCompact K := by
    have hcl : IsClosed K :=
      (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
    apply isCompact_Icc.of_isClosed_subset hcl
    intro t ht
    exact abs_le.mp ht.2
  have hmap : MapsTo (fun t : ℝ => Complex.exp ((a:ℂ)+(t:ℂ)*Complex.I)) K (deltaSlopeRegion eta k) := by
    intro t ht
    have hxy : a≤c*|t| := by
      have h := (div_le_iff₀ hc).mp ht.1
      linarith
    apply delta_log_mem hk hkc ha le_rfl ht.2 hxy
    intro h
    rw [h,abs_zero] at hxy
    linarith
  have hcont := hg.continuousOn.comp (show ContinuousOn (fun t : ℝ => Complex.exp ((a:ℂ)+(t:ℂ)*Complex.I)) K by fun_prop) hmap
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨|M|,abs_nonneg _,fun t ht1 ht2 => (hM t ⟨ht1,ht2⟩).trans (le_abs_self _)⟩

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaOuter_segment_bound {g : ℂ → ℂ} {a b0 u v M : ℝ} {n : ℕ}
    (hM : 0≤M) (huv : u≤v) (hlen : v-u≤2*Real.pi)
    (hparam : ∀ t ∈ Set.Icc u v, b0≤|t| ∧ |t|≤Real.pi)
    (hbound : ∀ t : ℝ, b0≤|t| → |t|≤Real.pi →
      ‖g (Complex.exp ((a:ℂ)+(t:ℂ)*Complex.I))‖ ≤ M) :
    ‖logSegmentIntegral g n (a:ℂ) Complex.I u v‖ ≤ 2*Real.pi*M*Real.exp (-(n:ℝ)*a) := by
  unfold logSegmentIntegral
  have hpt : ∀ t ∈ Set.uIoc u v, ‖logIntegrand g n ((a:ℂ)+(t:ℂ)*Complex.I)*Complex.I‖ ≤
      M*Real.exp (-(n:ℝ)*a) := by
    intro t ht
    have ht' := Set.uIoc_subset_uIcc ht
    rw [uIcc_of_le huv] at ht'
    obtain ⟨ht1,ht2⟩ := hparam t ht'
    rw [logIntegrand,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_exp,Complex.mul_re,
      Complex.neg_re,Complex.neg_im,Complex.natCast_re,Complex.natCast_im,neg_zero,zero_mul,sub_zero]
    have hre : (((a:ℂ)+(t:ℂ)*Complex.I)).re = a := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hbound t ht1 ht2) (Real.exp_pos _).le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
  apply h.trans
  calc
    _ ≤ M*Real.exp (-(n:ℝ)*a)*(2*Real.pi) :=
      mul_le_mul_of_nonneg_left hlen (mul_nonneg hM (Real.exp_pos _).le)
    _ = _ := by ring

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem deltaSlope_transfer {eta k beta : ℝ} (he : 0<eta) (hk : 0<k)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (deltaSlopeRegion eta k))
    (hlocal : ∃ A r : ℝ, 0≤A ∧ 0<r ∧ ∀ z ∈ deltaSlopeRegion eta k,
      ‖z-1‖<r → ‖g z‖ ≤ A*‖z-1‖^beta) :
    deltaCoeff g =O[atTop] (fun n : ℕ => (n:ℝ)^(-beta-1)) := by
  obtain ⟨A,r,hA,hr,hlocal⟩ := hlocal
  let c := 1/(2*(1+k))
  have hc : 0<c := by unfold c; positivity
  have hc1 : c≤1 := by
    unfold c
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+k))).mpr
    linarith
  have hkc : k*c<1/2 := by
    unfold c
    rw [← mul_div_assoc,mul_one]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(1+k))).mpr
    linarith
  let delta := min (1/2:ℝ) (r/4)
  have hdelta : 0<delta := lt_min (by norm_num) (by positivity)
  have hdelta1 : delta≤1/2 := min_le_left _ _
  have hdeltar : delta≤r/4 := min_le_right _ _
  let a := min (Real.log (1+eta)/2) (c*delta/10)
  have hlog : 0<Real.log (1+eta) := Real.log_pos (by linarith)
  have ha0 : 0<a := lt_min (by positivity) (by positivity)
  have haδ : a≤c*delta/10 := min_le_right _ _
  have haδ' : a≤delta/10 := by
    exact haδ.trans (by nlinarith [mul_le_mul_of_nonneg_right hc1 hdelta.le])
  have ha : Real.exp a < 1+eta := by
    rw [← Real.exp_log (show 0<1+eta by linarith),Real.exp_lt_exp]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨K,hK,hKbound⟩ := shifted_power_bounded_by_exp beta c hc
  obtain ⟨M,hM,hMbound⟩ := deltaOuter_uniform_bound hk hc hkc ha0 ha hg
  have hE := (isLittleO_exp_neg_mul_rpow_atTop ha0 (-beta-1)).isBigO.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨B,hB⟩ := isBigO_iff.mp hE
  let S := spiralIntegralConstant beta c A K
  let O := 2*Real.pi*M*|B|
  have hS : 0≤S := by unfold S spiralIntegralConstant; positivity [spiralPowerConstant_nonneg beta]
  have hO : 0≤O := by unfold O; positivity
  have hn_event : ∀ᶠ n : ℕ in atTop, 0<n ∧ (n:ℝ)⁻¹≤a := by
    filter_upwards [eventually_ge_atTop (1:ℕ),
      (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (Iic_mem_nhds ha0)] with n hn hd
    exact ⟨hn,hd⟩
  refine IsBigO.of_bound (2*S+2*O) ?_
  filter_upwards [hn_event,hB] with n hn hBn
  let N : ℝ := n
  let d := N⁻¹
  let b := (a+d)/c
  have hN : 0<N := by change 0<(n:ℝ); exact_mod_cast hn.1
  have hd : 0<d := inv_pos.mpr hN
  have hda : d≤a := hn.2
  have hb : 0<b := by unfold b; positivity
  have hab : a+d=c*b := by unfold b; field_simp
  have hbδ : b≤delta/5 := by
    apply (div_le_iff₀ hc).mpr
    nlinarith
  have hbpi : b≤Real.pi := by linarith [Real.two_le_pi]
  have hsmall : 2*b+d≤1/2 := by linarith
  have hnear (s : ℝ) (hs : |s|=1) (t : ℝ) (ht : t∈Set.Icc 0 b) :
      ‖g (Complex.exp (spiralLog c d s t))‖ ≤
        A*‖Complex.exp (spiralLog c d s t)-1‖^beta := by
    have hy : |s*t|=t := by rw [abs_mul,hs,abs_of_nonneg ht.1,one_mul]
    have hz : Complex.exp (spiralLog c d s t) ∈ deltaSlopeRegion eta k := by
      unfold spiralLog
      apply delta_log_mem hk hkc ha
      · nlinarith [mul_le_mul_of_nonneg_left ht.2 hc.le]
      · rw [hy]; exact ht.2.trans hbpi
      · rw [hy]; linarith
      · intro h
        rw [h,abs_zero] at hy
        rw [← hy,mul_zero]
        simpa only [zero_sub] using neg_lt_zero.mpr hd
    apply hlocal _ hz
    obtain ⟨hlo,hhi⟩ := spiral_distance hc.le hc1 hd ht.1 hs (by linarith [ht.2])
    exact hhi.trans_lt (by linarith [ht.2])
  have hupper := spiralIntegral_bound (n:=n) (s:=1) hn.1 hc hc1 hA hK
    (by norm_num) hb.le hsmall hKbound (hnear 1 (by norm_num))
  have hlower := spiralIntegral_bound (n:=n) (s:=(-1)) hn.1 hc hc1 hA hK
    (by norm_num) hb.le hsmall hKbound (hnear (-1) (by norm_num))
  rw [← upperSpiralIntegral_eq g n c b] at hupper
  rw [← lowerSpiralIntegral_eq g n c b] at hlower
  have hb0 : a/c≤b := by unfold b; exact div_le_div_of_nonneg_right (by linarith) hc.le
  have houterL := deltaOuter_segment_bound (n:=n) (a:=a) (b0:=a/c) (u:=-Real.pi) (v:=-b) hM
    (by linarith) (by linarith [Real.pi_pos]) (fun t ht => by
      rw [abs_of_nonpos (by linarith [ht.2])]
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩) hMbound
  have houterR := deltaOuter_segment_bound (n:=n) (a:=a) (b0:=a/c) (u:=b) (v:=Real.pi) hM
    hbpi (by linarith [Real.pi_pos]) (fun t ht => by
      rw [abs_of_nonneg (by linarith [ht.1])]
      exact ⟨by linarith [ht.1],ht.2⟩) hMbound
  have hExp : Real.exp (-N*a) ≤ |B| *N^(-beta-1) := by
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hBn
    have hrew : -a*(n:ℝ) = -N*a := by dsimp [N]; ring
    rw [hrew] at hBn
    exact hBn.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have houterO : 2*Real.pi*M*Real.exp (-N*a) ≤ O*N^(-beta-1) := by
    unfold O
    calc
      _ ≤ (2*Real.pi*M)*(|B| *N^(-beta-1)) := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by ring
  have hId := deltaContour_identity he hk hc hkc hd hb hbpi hab ha hg n
  have hprefix : (-(d:ℂ)) = -(n:ℂ)⁻¹ := by dsimp [d,N]; push_cast; rfl
  have hcont : ‖deltaContourIntegral g n a c d b‖ ≤ (2*S+2*O)*N^(-beta-1) := by
    unfold deltaContourIntegral
    rw [hprefix]
    calc
      _ ≤ ‖logSegmentIntegral g n (a:ℂ) Complex.I (-Real.pi) (-b)‖ +
          ‖logSegmentIntegral g n (-(n:ℂ)⁻¹) (-(c:ℂ)+Complex.I) (-b) 0‖ +
          ‖logSegmentIntegral g n (-(n:ℂ)⁻¹) ((c:ℂ)+Complex.I) 0 b‖ +
          ‖logSegmentIntegral g n (a:ℂ) Complex.I b Real.pi‖ := by
        exact (norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ O*N^(-beta-1)+S*N^(-beta-1)+S*N^(-beta-1)+O*N^(-beta-1) :=
        add_le_add (add_le_add (add_le_add (houterL.trans houterO) hlower) hupper)
          (houterR.trans houterO)
      _ = _ := by ring
  have hcoef : ‖deltaCoeff g n‖ ≤ ‖deltaContourIntegral g n a c d b‖ := by
    rw [hId,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have htwo : 1≤‖(2:ℂ)‖*Real.pi := by
      norm_num
      linarith [Real.two_le_pi]
    exact le_mul_of_one_le_left (norm_nonneg _) htwo
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hcoef.trans hcont

/-- Math Workspace anchor: h-0d92f7584c0b4d8d -/
theorem delta_contour_transfer {eta theta beta : ℝ} (he : 0<eta)
    (ht0 : 0<theta) (ht : theta<Real.pi/2)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (deltaRegion eta theta))
    (hlocal : ∃ A r : ℝ, 0≤A ∧ 0<r ∧ ∀ z ∈ deltaRegion eta theta,
      ‖z-1‖<r → ‖g z‖ ≤ A*‖z-1‖^beta) :
    deltaCoeff g =O[atTop] (fun n : ℕ => (n:ℝ)^(-beta-1)) := by
  rw [deltaRegion_eq_slope eta theta ht0 ht] at hg hlocal
  exact deltaSlope_transfer he (Real.tan_pos_of_pos_of_lt_pi_div_two ht0 ht) hg hlocal

end MathLibrary.AnalyticCombinatorics
