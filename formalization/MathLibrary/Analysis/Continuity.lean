import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- Cancelling the common factor determines the punctured limit of the given
quotient. The value assigned at `1` is zero. -/
theorem removable_quadratic_quotient :
    let f := fun x : ℝ ↦ if x = 1 then 0 else (x ^ 2 - 1) / (x - 1)
    f 1 = 0 ∧ Tendsto f (𝓝[≠] 1) (𝓝 2) := by
  intro f
  refine ⟨by simp [f], Metric.tendsto_nhdsWithin_nhds.mpr ?_⟩
  intro ε hε
  refine ⟨ε, hε, fun x hx hdist ↦ ?_⟩
  have hne : x ≠ 1 := by simpa using hx
  have hval : f x = x + 1 := by
    simp only [f, if_neg hne]
    apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
    ring
  rw [Real.dist_eq, hval, show x + 1 - 2 = x - 1 by ring]
  exact hdist

/-- Uniform continuity on a real set is equivalent to preserving the vanishing
distance between every pair of sequences in the set. -/
theorem uniformContinuousOn_iff_seq_tendsto_abs_sub {f : ℝ → ℝ} {s : Set ℝ} :
    UniformContinuousOn f s ↔
      ∀ (x y : ℕ → ℝ), (∀ n, x n ∈ s) → (∀ n, y n ∈ s) →
        Tendsto (fun n ↦ |x n - y n|) atTop (𝓝 0) →
        Tendsto (fun n ↦ |f (x n) - f (y n)|) atTop (𝓝 0) := by
  constructor
  · intro hf x y hx hy hxy
    rw [Metric.tendsto_atTop] at hxy ⊢
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
    obtain ⟨N, hN⟩ := hxy δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : dist (x n) (y n) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_abs] using hN n hn
    simpa only [Real.dist_eq, sub_zero, abs_abs] using
      hcontrol (x n) (hx n) (y n) (hy n) hdist
  · intro hseq
    by_contra h
    rw [Metric.uniformContinuousOn_iff] at h
    push Not at h
    obtain ⟨ε, hε, hbad⟩ := h
    have hscale (n : ℕ) : 0 < (1 : ℝ) / (n + 1) := by positivity
    choose x hx y hy hclose hfar using fun n : ℕ ↦ hbad _ (hscale n)
    have hlimit : Tendsto (fun n ↦ |x n - y n|) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ ↦ abs_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
      intro n
      simpa only [Real.dist_eq] using (hclose n).le
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq x y hx hy hlimit) ε hε
    have hlt : |f (x N) - f (y N)| < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_abs] using hN N le_rfl
    exact (not_lt_of_ge (hfar N)) (by simpa only [Real.dist_eq] using hlt)

/-- Near `a`, the output error for squaring is bounded by `(2 * |a| + 1)`
times the input error. -/
theorem square_error_near {a x : ℝ} (hx : |x - a| < 1) :
    |x ^ 2 - a ^ 2| ≤ (2 * |a| + 1) * |x - a| := by
  have hsum : |x + a| ≤ 2 * |a| + 1 := by
    calc
      |x + a| = |(x - a) + 2 * a| := by congr 1; ring
      _ ≤ |x - a| + |2 * a| := abs_add_le _ _
      _ ≤ 2 * |a| + 1 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  rw [show x ^ 2 - a ^ 2 = (x + a) * (x - a) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- Squaring has a common Lipschitz bound for any two inputs in `[-M,M]`. -/
theorem square_error_of_abs_le {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x ^ 2 - y ^ 2| ≤ (2 * M) * |x - y| := by
  have hsum := (abs_add_le x y).trans (by linarith : |x| + |y| ≤ 2 * M)
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- Squaring fails to be uniformly continuous on the real line, already on
the nonnegative half-line. -/
theorem not_uniformContinuousOn_square_nonneg :
    ¬ UniformContinuousOn (fun x : ℝ ↦ x ^ 2) (Ici 0) := by
  intro hu
  let x (n : ℕ) : ℝ := (n : ℝ) + 1
  let y (n : ℕ) : ℝ := x n + 1 / x n
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hy (n : ℕ) : 0 < y n := add_pos (hx n) (one_div_pos.mpr (hx n))
  have hdist (n : ℕ) : |x n - y n| = 1 / x n := by
    change |x n - (x n + 1 / x n)| = 1 / x n
    rw [show x n - (x n + 1 / x n) = -(1 / x n) by ring, abs_neg,
      abs_of_nonneg (one_div_pos.mpr (hx n)).le]
  have hzero : Tendsto (fun n ↦ |x n - y n|) atTop (𝓝 0) := by
    simpa only [hdist] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have himage := uniformContinuousOn_iff_seq_tendsto_abs_sub.mp hu x y
    (fun n ↦ (hx n).le) (fun n ↦ (hy n).le) hzero
  have hlarge (n : ℕ) : 2 ≤ |x n ^ 2 - y n ^ 2| := by
    have hcalc : y n ^ 2 - x n ^ 2 = 2 + (1 / x n) ^ 2 := by
      dsimp only [y]
      field_simp [(hx n).ne']
      ring
    rw [abs_sub_comm, hcalc, abs_of_nonneg (by positivity)]
    linarith [sq_nonneg (1 / x n)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp himage 1 zero_lt_one
  have hlt : |x N ^ 2 - y N ^ 2| < 1 := by
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hN N le_rfl
  linarith [hlarge N]

/-- The square-root quotient on `(0,1]`, extended with arbitrary point values
at `0` and at the isolated point `2`. -/
theorem sqrt_quotient_with_isolated_point {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioc (0 : ℝ) 1, f x = (Real.sqrt (1 + x) - 1) / x) :
    let D := Icc (0 : ℝ) 1 ∪ {2}
    AccPt (0 : ℝ) (𝓟 D) ∧
      Tendsto f (𝓝[D \ {0}] 0) (𝓝 (1 / 2)) ∧
      (ContinuousWithinAt f D 0 ↔ f 0 = 1 / 2) ∧
      ContinuousWithinAt f D 2 ∧ ¬ AccPt (2 : ℝ) (𝓟 D) := by
  intro D
  have hsub : Ioc (0 : ℝ) 1 ⊆ D \ {0} := by
    intro x hx
    exact ⟨Or.inl ⟨hx.1.le, hx.2⟩, by simpa using hx.1.ne'⟩
  have hnebot : (𝓝[D \ {0}] (0 : ℝ)).NeBot :=
    (left_nhdsWithin_Ioc_neBot zero_lt_one).mono (nhdsWithin_mono 0 hsub)
  have hlimit : Tendsto f (𝓝[D \ {0}] 0) (𝓝 (1 / 2)) := by
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε hε
    refine ⟨min 1 (8 * ε), lt_min zero_lt_one (by positivity), fun x hx hdist ↦ ?_⟩
    have hxδ : |x| < min 1 (8 * ε) := by simpa [Real.dist_eq] using hdist
    have hxi : x ∈ Ioc (0 : ℝ) 1 := by
      have hne : x ≠ 0 := by simpa using hx.2
      rcases (show x ∈ Icc (0 : ℝ) 1 ∨ x ∈ ({2} : Set ℝ) from hx.1) with h | h
      · exact ⟨lt_of_le_of_ne h.1 hne.symm, h.2⟩
      · have hx2 : x = 2 := by simpa using h
        have hx1 := hxδ.trans_le (min_le_left _ _)
        norm_num [hx2] at hx1
    let u := Real.sqrt (1 + x)
    have hu : 1 ≤ u := calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ u := Real.sqrt_le_sqrt (by linarith [hxi.1])
    have hfactor : (u - 1) * (u + 1) = x := by
      have hs := Real.sq_sqrt (show 0 ≤ 1 + x by linarith [hxi.1])
      change u ^ 2 = 1 + x at hs
      nlinarith
    have huplus : 0 < u + 1 := by linarith
    have hval : f x = 1 / (u + 1) := by
      rw [hf x hxi]
      exact (div_eq_div_iff hxi.1.ne' huplus.ne').mpr (by simpa using hfactor)
    have herror : 1 / 2 - f x = x / (2 * (u + 1) ^ 2) := calc
      _ = (u - 1) / (2 * (u + 1)) := by rw [hval]; field_simp; ring
      _ = _ := by rw [← hfactor]; field_simp
    rw [Real.dist_eq, abs_sub_comm, herror, abs_of_nonneg (div_nonneg hxi.1.le (by positivity))]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hxε : x < 8 * ε := (le_abs_self x).trans_lt (hxδ.trans_le (min_le_right _ _))
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show 2 ≤ u + 1 by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2 * ε by positivity)]
  have htwo : ¬ AccPt (2 : ℝ) (𝓟 D) := by
    intro h
    obtain ⟨x, hx, hne⟩ := accPt_iff_nhds.mp h (Metric.ball 2 (1 / 2))
      (Metric.ball_mem_nhds _ (by norm_num))
    rcases (show x ∈ Icc (0 : ℝ) 1 ∨ x ∈ ({2} : Set ℝ) from hx.2) with hxI | hx2
    · have hdist : |x - 2| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx.1
      linarith [hxI.2, (abs_lt.mp hdist).1]
    · exact hne (by simpa using hx2)
  refine ⟨accPt_principal_iff_nhdsWithin.mpr hnebot, hlimit, ?_,
    continuousWithinAt_of_not_accPt htwo, htwo⟩
  rw [← continuousWithinAt_diff_self, ContinuousWithinAt]
  letI := hnebot
  exact ⟨fun h ↦ tendsto_nhds_unique h hlimit, fun h ↦ h.symm ▸ hlimit⟩

/-- On the nonnegative half-line the square root admits the modulus `ε ^ 2`. -/
theorem sqrt_modulus {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : |x - y| < ε ^ 2) : |Real.sqrt x - Real.sqrt y| < ε := by
  have hsx := Real.sqrt_nonneg x
  have hsy := Real.sqrt_nonneg y
  have habs : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt x + Real.sqrt y :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hfactor : |x - y| = |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) := by
    rw [← abs_of_nonneg (add_nonneg hsx hsy), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hsq : |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
    rw [hfactor, pow_two]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  by_contra! hle
  exact (not_le_of_gt hxy) ((pow_le_pow_left₀ hε.le hle 2).trans hsq)

/-- The square root has no positive global Lipschitz constant on the nonnegative half-line. -/
theorem not_exists_sqrt_lipschitz_bound :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |Real.sqrt x - Real.sqrt y| ≤ C * |x - y| := by
  rintro ⟨C, hC, h⟩
  let t : ℝ := (2 * C)⁻¹
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hCt : C * t = 1 / 2 := by
    dsimp [t]
    field_simp
  have hle := h (t ^ 2) 0 (sq_nonneg _) le_rfl
  rw [Real.sqrt_sq ht.le, Real.sqrt_zero, sub_zero, abs_of_nonneg ht.le,
    sub_zero, abs_of_nonneg (sq_nonneg _)] at hle
  have heq : C * t ^ 2 = t / 2 := by linear_combination t * hCt
  linarith

/-- The bounded and continuous function `x ↦ cos (π / x)` on `(0, 1]` has
no right limit at zero and fails to be uniformly continuous on its domain. -/
theorem cos_pi_div_on_Ioc :
    (∀ x ∈ Ioc (0 : ℝ) 1, |Real.cos (Real.pi / x)| ≤ 1) ∧
    ContinuousOn (fun x : ℝ ↦ Real.cos (Real.pi / x)) (Ioc 0 1) ∧
    (¬ ∃ L, Tendsto (fun x : ℝ ↦ Real.cos (Real.pi / x)) (𝓝[Ioc 0 1] 0) (𝓝 L)) ∧
    ¬ UniformContinuousOn (fun x : ℝ ↦ Real.cos (Real.pi / x)) (Ioc 0 1) := by
  refine ⟨fun x _ ↦ Real.abs_cos_le_one _, ?_, ?_⟩
  · intro x hx
    exact (Real.continuous_cos.continuousAt.comp
      (continuousAt_const.div continuousAt_id hx.1.ne')).continuousWithinAt
  let d (n : ℕ) : ℝ := (n : ℝ) + 1
  let x (n : ℕ) : ℝ := 1 / (2 * d n)
  let y (n : ℕ) : ℝ := 1 / (2 * d n + 1)
  have hd (n : ℕ) : 1 ≤ d n := by
    dsimp [d]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx_mem (n : ℕ) : x n ∈ Ioc (0 : ℝ) 1 := by
    have hn := hd n
    change 0 < 1 / (2 * d n) ∧ 1 / (2 * d n) ≤ 1
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  have hy_mem (n : ℕ) : y n ∈ Ioc (0 : ℝ) 1 := by
    have hn := hd n
    change 0 < 1 / (2 * d n + 1) ∧ 1 / (2 * d n + 1) ≤ 1
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩
  have hd_limit : Tendsto (fun n ↦ 1 / d n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_limit : Tendsto x atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hx_mem n).1.le) (fun n ↦ ?_) hd_limit
    have hn := hd n
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hy_limit : Tendsto y atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hy_mem n).1.le) (fun n ↦ ?_) hd_limit
    have hn := hd n
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hx_cos (n : ℕ) : Real.cos (Real.pi / x n) = 1 := by
    have harg : Real.pi / x n = (n + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [x, d]
      rw [one_div, div_inv_eq_mul, Nat.cast_succ]
      ring
    rw [harg, Real.cos_nat_mul_two_pi]
  have hy_cos (n : ℕ) : Real.cos (Real.pi / y n) = -1 := by
    have harg : Real.pi / y n = (n + 1 : ℕ) * (2 * Real.pi) + Real.pi := by
      dsimp [y, d]
      rw [one_div, div_inv_eq_mul, Nat.cast_succ]
      ring
    rw [harg, Real.cos_nat_mul_two_pi_add_pi]
  constructor
  · rintro ⟨L, hL⟩
    have hx_to_zero := tendsto_nhdsWithin_iff.mpr ⟨hx_limit, Eventually.of_forall hx_mem⟩
    have hy_to_zero := tendsto_nhdsWithin_iff.mpr ⟨hy_limit, Eventually.of_forall hy_mem⟩
    have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) := by
      simpa only [Function.comp_def, hx_cos] using hL.comp hx_to_zero
    have hneg_one : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 L) := by
      simpa only [Function.comp_def, hy_cos] using hL.comp hy_to_zero
    have hLone : L = 1 := tendsto_nhds_unique hone tendsto_const_nhds
    have hLneg : L = -1 := tendsto_nhds_unique hneg_one tendsto_const_nhds
    linarith
  · intro hu
    have hxy_limit : Tendsto (fun n ↦ |x n - y n|) atTop (𝓝 0) := by
      simpa only [sub_zero, abs_zero] using (hx_limit.sub hy_limit).abs
    have himage := uniformContinuousOn_iff_seq_tendsto_abs_sub.mp hu x y hx_mem hy_mem hxy_limit
    have hdist (n : ℕ) : |Real.cos (Real.pi / x n) - Real.cos (Real.pi / y n)| = 2 := by
      rw [hx_cos, hy_cos]
      norm_num
    have htwo : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) := by
      simpa only [hdist] using himage
    have heq : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htwo
    norm_num at heq

/-- A continuous function with equal endpoint values takes an equal pair of
values at two points of `[0, 1]` separated by `1 / 2`. -/
theorem exists_eq_add_half_of_eq_endpoints {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hend : f 0 = f 1) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 2), f c = f (c + 1 / 2) := by
  let g := fun x : ℝ ↦ f (x + 1 / 2) - f x
  have hshift : MapsTo (fun x : ℝ ↦ x + 1 / 2) (Icc 0 (1 / 2)) (Icc 0 1) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hinterval : uIcc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) :=
    uIcc_of_le (by norm_num)
  have hg : ContinuousOn g (uIcc 0 (1 / 2)) := by
    rw [hinterval]
    exact (hf.comp (by fun_prop) hshift).sub (hf.mono hsub)
  have hg_ends : g (1 / 2) = -g 0 := by
    dsimp [g]
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, zero_add, hend]
    ring
  have hz : (0 : ℝ) ∈ uIcc (g 0) (g (1 / 2)) := by
    rw [hg_ends]
    rcases le_total (g 0) 0 with h | h
    · rw [uIcc_of_le (by linarith)]
      exact ⟨h, by linarith⟩
    · rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith, h⟩
  obtain ⟨c, hc, hc'⟩ := intermediate_value_uIcc hg hz
  rw [hinterval] at hc
  exact ⟨c, hc, (sub_eq_zero.mp hc').symm⟩

end MathLibrary.Analysis
