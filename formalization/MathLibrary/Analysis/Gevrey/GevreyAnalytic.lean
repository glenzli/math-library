import MathLibrary.Analysis.Gevrey.Defs
import MathLibrary.Analysis.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

namespace MathLibrary.Analysis

open Filter Metric Set
open scoped ContDiff ENat ENNReal NNReal Topology

/-- A first-order Gevrey bound makes the genuine Taylor series converge to the
function on a neighborhood of every point of its open domain. -/
theorem analyticOnNhd_of_gevrey_one {f : ℝ → ℝ} {I : Set ℝ}
    (hG : GevreyOn 1 f I) (hI : IsOpen I) : AnalyticOnNhd ℝ f I := by
  intro x₀ hx₀
  obtain ⟨hf, hBound⟩ := hG
  obtain ⟨R, hR, hBall⟩ := Metric.isOpen_iff.mp hI x₀ hx₀
  let δ : ℝ := R / 2
  have hδ : 0 < δ := half_pos hR
  let K := Icc (x₀ - δ) (x₀ + δ)
  have hSub : K ⊆ I := by
    intro x hx
    apply hBall
    rw [mem_ball, Real.dist_eq, abs_lt]
    change x₀ - δ ≤ x ∧ x ≤ x₀ + δ at hx
    have hδR : δ < R := by dsimp [δ]; linarith
    exact ⟨by linarith only [hx.1, hδR], by linarith only [hx.2, hδR]⟩
  have hK : x₀ - δ < x₀ + δ := by linarith
  have hxK : x₀ ∈ K := ⟨sub_le_self _ hδ.le, le_add_of_nonneg_right hδ.le⟩
  have hSmoothOnK : ContDiffOn ℝ ∞ f K := hf.mono hSub
  have hFinite (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨C, A, hC, hA, hCA⟩ := hBound hSub
  simp only [Real.rpow_one] at hCA
  let r : ℝ≥0 := ⟨min δ A⁻¹, (lt_min hδ (inv_pos.mpr hA)).le⟩
  have hr : 0 < (r : ℝ) := lt_min hδ (inv_pos.mpr hA)
  have hrδ : (r : ℝ) ≤ δ := min_le_left _ _
  have hAr : A * (r : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right δ A⁻¹) hA.le).trans_eq (mul_inv_cancel₀ hA.ne')
  let c (n : ℕ) := iteratedDeriv n f x₀ / (n.factorial : ℝ)
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hRadius : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    have hFact : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc
      ‖p n‖ * (r : ℝ) ^ n = |iteratedDeriv n f x₀| / (n.factorial : ℝ) * (r : ℝ) ^ n := by
        simp [p, c, Real.norm_eq_abs]
      _ ≤ (C * A ^ n * (n.factorial : ℝ)) / (n.factorial : ℝ) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hCA n x₀ hxK) hFact.le)
          (pow_nonneg hr.le n)
      _ = C * (A * (r : ℝ)) ^ n := by rw [mul_div_cancel_right₀ _ hFact.ne', mul_pow, mul_assoc]
      _ ≤ C := mul_le_of_le_one_right hC.le (pow_le_one₀ (by positivity) hAr)
  refine ⟨p, r, ⟨hRadius, by exact_mod_cast hr, ?_⟩⟩
  intro y hy
  have hyReal : |y| < (r : ℝ) := by
    have h := hy
    rw [mem_eball, edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_coe_nnreal] at h
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp h
  have hyK : x₀ + y ∈ K := by
    have hn := (abs_lt.mp (hyReal.trans_le hrδ))
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hAby : A * |y| < 1 := (mul_lt_mul_of_pos_left hyReal hA).trans_le hAr
  have hWithin (n : ℕ) : iteratedDerivWithin n f K x₀ = iteratedDeriv n f x₀ :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hK)
      ((hf.of_le (hFinite n)).contDiffAt (hI.mem_nhds hx₀)) hxK
  have hTaylor (n : ℕ) : taylorWithinEval f n K x₀ (x₀ + y) =
      ∑ k ∈ Finset.range (n + 1), p k (fun _ => y) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hWithin k, add_sub_cancel_left]
    simp only [p, c, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_mul_inv]
    ring
  have hRemainder (n : ℕ) : ‖(∑ k ∈ Finset.range (n + 1), p k (fun _ => y)) - f (x₀ + y)‖ ≤
      C * (A * |y|) ^ (n + 1) := by
    have hSmooth : ContDiffOn ℝ (n + 1) f K := by
      simpa only [Nat.cast_add, Nat.cast_one] using hSmoothOnK.of_le (hFinite (n + 1))
    obtain ⟨⟨z, hz, _, hRemainder⟩, _⟩ := taylor_sharp_remainder_on_Icc hK hxK hyK hSmooth
    have hzK : z ∈ K := uIcc_subset_Icc hxK hyK hz
    have hzI := hSub hzK
    have hDeriv : iteratedDerivWithin (n + 1) f K z = iteratedDeriv (n + 1) f z :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hK)
        ((hf.of_le (hFinite (n + 1))).contDiffAt (hI.mem_nhds hzI)) hzK
    change |f (x₀ + y) - taylorWithinEval f n K x₀ (x₀ + y)| ≤
      |iteratedDerivWithin (n + 1) f K z| * |x₀ + y - x₀| ^ (n + 1) /
        ((n + 1).factorial : ℝ) at hRemainder
    have hFact : 0 < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc
      ‖(∑ k ∈ Finset.range (n + 1), p k (fun _ => y)) - f (x₀ + y)‖ =
          |f (x₀ + y) - taylorWithinEval f n K x₀ (x₀ + y)| := by
        rw [← hTaylor, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ |iteratedDeriv (n + 1) f z| * |y| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        simpa only [add_sub_cancel_left, hDeriv] using hRemainder
      _ ≤ C * A ^ (n + 1) * ((n + 1).factorial : ℝ) * |y| ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hCA (n + 1) z hzK)
          (pow_nonneg (abs_nonneg _) _)) hFact.le
      _ = _ := by
        rw [mul_pow]
        field_simp [hFact.ne']
  have hUpper : Tendsto (fun n : ℕ => C * (A * |y|) ^ (n + 1)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hA.le (abs_nonneg y)) hAby
    simpa only [mul_zero] using (tendsto_const_nhds.mul h).comp (tendsto_add_atTop_nat 1)
  have hLimit : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), p k (fun _ => y)) atTop (𝓝 (f (x₀ + y))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => norm_nonneg _) hRemainder)
  have hs := p.hasSum (Metric.eball_subset_eball hRadius hy)
  have ht := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht hLimit ▸ hs

private theorem exists_complex_disc_extension {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ R > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball (x₀ : ℂ) R) ∧
      EqOn f (fun x : ℝ => (F x).re) (ball x₀ R) := by
  let c (n : ℕ) := iteratedDeriv n f x₀ / (n.factorial : ℝ)
  let p := FormalMultilinearSeries.ofScalars ℝ c
  let q := FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))
  have hp : HasFPowerSeriesAt f p x₀ := hf.hasFPowerSeriesAt
  obtain ⟨r, hp⟩ := hp
  obtain ⟨R, hR, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hNorm (n : ℕ) : ‖q n‖ = ‖p n‖ := by
    simp [p, q]
  obtain ⟨M, _, hM⟩ := p.norm_mul_pow_le_of_lt_radius (hRr.trans_le hp.r_le)
  have hRadius : (R : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound M fun n => by
    rw [hNorm]
    exact hM n
  let F (z : ℂ) := q.sum (z - (x₀ : ℂ))
  have hF : HasFPowerSeriesOnBall F q (x₀ : ℂ) R := by
    simpa only [F, zero_add] using
      ((q.hasFPowerSeriesOnBall (hR.trans_le hRadius)).mono hR hRadius).comp_sub (x₀ : ℂ)
  refine ⟨R, hRp, F, ?_, ?_⟩
  · apply hF.analyticOnNhd.mono
    intro z hz
    rw [mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hRp).mpr hz
  · intro y hy
    have hDist : |y - x₀| < R := by simpa only [mem_ball, Real.dist_eq] using hy
    have hMemR : y - x₀ ∈ eball (0 : ℝ) R := by
      rw [mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hRp).mpr hDist
    have hMemC : ((y - x₀ : ℝ) : ℂ) ∈ eball (0 : ℂ) R := by
      rw [mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hRp).mpr hDist
    have hTranslate : x₀ + (y - x₀) = y := by ring
    have hTranslateC : (x₀ : ℂ) + ((y - x₀ : ℝ) : ℂ) = (y : ℂ) := by exact_mod_cast hTranslate
    have hRealSum : HasSum (fun n => c n * (y - x₀) ^ n) (f y) := by
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hTranslate] using
        hp.hasSum (Metric.eball_subset_eball hRr.le hMemR)
    have hComplexSum : HasSum (fun n => (c n : ℂ) * (((y - x₀ : ℝ) : ℂ)) ^ n) (F y) := by
      simpa only [q, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        hTranslateC] using hF.hasSum hMemC
    have hLift : HasSum (fun n => (c n : ℂ) * (((y - x₀ : ℝ) : ℂ)) ^ n) (f y : ℂ) := by
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using
        Complex.ofRealCLM.hasSum hRealSum
    exact congrArg Complex.re (hLift.unique hComplexSum)

private theorem iterated_deriv_re_of_eqOn {f : ℝ → ℝ} {F : ℂ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hF : ∀ x ∈ U, AnalyticAt ℂ F (x : ℂ))
    (hEq : EqOn f (fun x : ℝ => (F x).re) U) (n : ℕ) :
    EqOn (iteratedDeriv n f) (fun x : ℝ => (iteratedDeriv n F x).re) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hEq
  | succ n ih =>
    intro x hx
    have hD : HasDerivAt (fun y : ℝ => (iteratedDeriv n F y).re)
        ((deriv (iteratedDeriv n F) (x : ℂ)).re) x := by
      simpa only [iteratedDeriv_eq_iterate] using
        ((hF x hx).iterated_deriv n).differentiableAt.hasDerivAt.real_of_complex
    have hNear : iteratedDeriv n f =ᶠ[𝓝 x] (fun y : ℝ => (iteratedDeriv n F y).re) :=
      eventually_of_mem (hU.mem_nhds hx) (fun _ hy => ih hy)
    have hReal := (hD.congr_of_eventuallyEq hNear).deriv
    simpa only [Nat.succ_eq_add_one, iteratedDeriv_succ] using hReal

private theorem local_factorial_bounds_of_analyticAt {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ δ C A : ℝ, 0 < δ ∧ 0 < C ∧ 0 < A ∧
      ∀ (n : ℕ) (x : ℝ), x ∈ ball x₀ δ → |iteratedDeriv n f x| ≤ C * A ^ n * (n.factorial : ℝ) := by
  obtain ⟨R, hR, F, hF, hEq⟩ := exists_complex_disc_extension hf
  let δ := R / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδR : 2 * δ < R := by dsimp [δ]; linarith
  let K := closedBall (x₀ : ℂ) (2 * δ)
  have hK : K ⊆ ball (x₀ : ℂ) R := fun _ hx => hx.trans_lt hδR
  have hCont : ContinuousOn (fun z => ‖F z‖) K := (hF.continuousOn.mono hK).norm
  obtain ⟨z, _, hMax⟩ := (isCompact_closedBall (x₀ : ℂ) (2 * δ)).exists_isMaxOn
    ⟨(x₀ : ℂ), mem_closedBall_self (by positivity)⟩ hCont
  let C := ‖F z‖ + 1
  let A := δ⁻¹
  have hSmall {x : ℝ} (hx : x ∈ ball x₀ δ) : closedBall (x : ℂ) δ ⊆ K := by
    intro q hq
    have hxDist : dist (x : ℂ) (x₀ : ℂ) < δ := by
      simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using (mem_ball.mp hx)
    apply mem_closedBall.mpr
    calc
      dist q (x₀ : ℂ) ≤ dist q (x : ℂ) + dist (x : ℂ) (x₀ : ℂ) := dist_triangle ..
      _ ≤ δ + δ := add_le_add (mem_closedBall.mp hq) hxDist.le
      _ = 2 * δ := by ring
  have hAnalytic (x : ℝ) (hx : x ∈ ball x₀ δ) : AnalyticAt ℂ F (x : ℂ) :=
    hF _ (hK (hSmall hx (mem_closedBall_self hδ.le)))
  have hEqSmall : EqOn f (fun x : ℝ => (F x).re) (ball x₀ δ) := hEq.mono
    (ball_subset_ball (by linarith only [hδ, hδR]))
  refine ⟨δ, C, A, hδ, by positivity, inv_pos.mpr hδ, ?_⟩
  intro n x hx
  have hDisc : DiffContOnCl ℂ F (ball (x : ℂ) δ) :=
    ((hF.differentiableOn.mono ((hSmall hx).trans hK)).mono closure_ball_subset_closedBall).diffContOnCl
  have hSphere (q : ℂ) (hq : q ∈ sphere (x : ℂ) δ) : ‖F q‖ ≤ C :=
    (hMax (hSmall hx (sphere_subset_closedBall hq))).trans (le_add_of_nonneg_right zero_le_one)
  have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hδ hDisc hSphere
  have hDerivative := iterated_deriv_re_of_eqOn isOpen_ball hAnalytic hEqSmall n hx
  calc
    |iteratedDeriv n f x| = |(iteratedDeriv n F (x : ℂ)).re| := congrArg abs hDerivative
    _ ≤ ‖iteratedDeriv n F (x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ (n.factorial : ℝ) * C / δ ^ n := hCauchy
    _ = C * A ^ n * (n.factorial : ℝ) := by
      simp only [A, inv_pow, div_eq_mul_inv]
      ring

/-- Real-analytic functions have a single pair of Gevrey-1 constants on each
compact subinterval of their analytic domain. -/
theorem gevrey_one_of_analyticOnNhd {f : ℝ → ℝ} {I : Set ℝ}
    (h : AnalyticOnNhd ℝ f I) : GevreyOn 1 f I := by
  refine ⟨h.contDiffOn_of_completeSpace.of_le le_top, ?_⟩
  intro a b hKI
  let K := Icc a b
  have hLocal (x : K) := local_factorial_bounds_of_analyticAt (h x.val (hKI x.property))
  choose δ C A hδ hC hA hEst using hLocal
  have hCover : K ⊆ ⋃ y : K, ball y.val (δ y) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ ⟨x, hx⟩)⟩
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover (fun y : K => ball y.val (δ y))
    (fun _ => isOpen_ball) hCover
  let C₀ := 1 + ∑ y ∈ T, C y
  let A₀ := 1 + ∑ y ∈ T, A y
  have hC₀ : 0 < C₀ := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun y _ => (hC y).le)
  have hA₀ : 0 < A₀ := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun y _ => (hA y).le)
  refine ⟨C₀, A₀, hC₀, hA₀, ?_⟩
  intro n x hx
  rw [Real.rpow_one]
  obtain ⟨y, hyT, hy⟩ := mem_iUnion₂.mp (hT hx)
  have hC_le : C y ≤ C₀ :=
    (Finset.single_le_sum (fun z _ => (hC z).le) hyT).trans (le_add_of_nonneg_left zero_le_one)
  have hA_le : A y ≤ A₀ :=
    (Finset.single_le_sum (fun z _ => (hA z).le) hyT).trans (le_add_of_nonneg_left zero_le_one)
  exact (hEst y n x hy).trans (by
    have hAn : 0 ≤ A y ^ n := pow_nonneg (hA y).le n
    have hA_nonneg : 0 ≤ A y := (hA y).le
    gcongr)

/-- Gevrey order one on an open real domain is equivalent to real analyticity.

Math Workspace anchor: h-fe8c55dbf74a802e
-/
theorem gevrey_one_iff_analytic {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) :
    GevreyOn 1 f I ↔ AnalyticOnNhd ℝ f I :=
  ⟨fun h => analyticOnNhd_of_gevrey_one h hI, gevrey_one_of_analyticOnNhd⟩

end MathLibrary.Analysis
