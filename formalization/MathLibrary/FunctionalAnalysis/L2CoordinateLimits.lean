import MathLibrary.FunctionalAnalysis.WeakSequences
import Mathlib.Analysis.PSeries

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology ENNReal BigOperators InnerProductSpace

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2

/-- The first N actual coordinates, used as test-vector truncations. -/
def l2Prefix (x : ℓ₂) (N : ℕ) : ℓ₂ :=
  ∑ j ∈ Finset.range N, lp.single 2 j (x j)

theorem l2Prefix_tendsto (x : ℓ₂) :
    Tendsto (l2Prefix x) atTop (𝓝 x) :=
  (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat

/-- Pointwise convergence of a bounded sequence in l2 gives the actual l2 limit,
its norm bound, and convergence against every fixed dual functional.
Math Workspace anchor: h-65eb78d13cbc0072 坐标极限与共同上界 -/
theorem l2_bounded_coordinate_limit_weak (u : ℕ → ℓ₂) (a : ℕ → 𝕜) (R : ℝ)
    (hR : ∀ n, ‖u n‖ ≤ R)
    (ha : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (a j))) :
    ∃ x : ℓ₂, (∀ j, x j = a j) ∧ ‖x‖ ≤ R ∧
      Tendsto (fun n => toWeakSpace 𝕜 ℓ₂ (u n)) atTop (𝓝 (toWeakSpace 𝕜 ℓ₂ x)) := by
  have hb : Bornology.IsBounded (Set.range u) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨R, by rintro _ ⟨n,rfl⟩; exact hR n⟩
  have hpoint : Tendsto (fun n => (u n : ℕ → 𝕜)) atTop (𝓝 a) :=
    tendsto_pi_nhds.mpr ha
  let x : ℓ₂ := ⟨a, lp.memℓp_of_tendsto hb hpoint⟩
  have hx : ‖x‖ ≤ R :=
    lp.norm_le_of_tendsto (Eventually.of_forall hR) hpoint
  have hR0 : 0 ≤ R := (norm_nonneg (u 0)).trans (hR 0)
  refine ⟨x, fun _ => rfl, hx, ?_⟩
  apply (hilbert_weakSeq_iff_inner u x).mpr
  intro h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [← inner_sub_right]
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let d : ℝ := ε/(4*(R+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hdR : d*(2*R) ≤ ε/2 := by
    have he : d * (R+1) = ε/4 := by dsimp [d]; field_simp
    nlinarith
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (l2Prefix_tendsto h) d hd
  have htail : ‖h-l2Prefix h N‖ ≤ d := by
    have he := (hN N le_rfl).le
    rwa [dist_comm, dist_eq_norm] at he
  have hdiff (j : ℕ) : Tendsto (fun n => (u n-x) j) atTop (𝓝 (0 : 𝕜)) := by
    have h := (ha j).sub (tendsto_const_nhds (x := x j))
    change Tendsto (fun n => (u n-x) j) atTop (𝓝 (a j - x j)) at h
    simpa [x] using h
  have hh : Tendsto (fun n => ⟪l2Prefix h N, u n-x⟫_𝕜) atTop (𝓝 0) := by
    have hf := tendsto_finset_sum (Finset.range N) (fun j _ =>
      (tendsto_const_nhds (x := starRingEnd 𝕜 (h j))).mul (hdiff j))
    simpa only [l2Prefix, sum_inner, lp.inner_single_left, RCLike.inner_apply', mul_zero,
      Finset.sum_const_zero] using hf
  obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp hh (ε/2) (half_pos hε)
  refine ⟨L, fun n hn => ?_⟩
  have hHead : ‖⟪l2Prefix h N, u n-x⟫_𝕜‖ < ε/2 := by
    simpa only [dist_zero_right] using hL n hn
  have hdiffnorm : ‖u n-x‖ ≤ 2*R := by linarith [norm_sub_le (u n) x, hR n]
  have hTailNorm : ‖⟪h-l2Prefix h N, u n-x⟫_𝕜‖ ≤ ε/2 :=
    (norm_inner_le_norm (𝕜 := 𝕜) _ _).trans
      ((mul_le_mul htail hdiffnorm (norm_nonneg _) hd.le).trans hdR)
  have he : h = l2Prefix h N + (h-l2Prefix h N) := by abel
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc
    ‖⟪h,u n-x⟫_𝕜‖ = ‖⟪l2Prefix h N,u n-x⟫_𝕜 + ⟪h-l2Prefix h N,u n-x⟫_𝕜‖ := by
      rw [← inner_add_left, ← he]
    _ ≤ ‖⟪l2Prefix h N,u n-x⟫_𝕜‖ + ‖⟪h-l2Prefix h N,u n-x⟫_𝕜‖ := norm_add_le _ _
    _ < ε := by linarith

/-- The original test vector h_j=1/j, using zero-based indexing. -/
def l2ReciprocalTest : ℓ₂ := by
  refine ⟨fun j => ((1 / ((j : ℝ)+1) : ℝ) : 𝕜), memℓp_gen ?_⟩
  have h : Summable (fun j : ℕ => 1 / ((j : ℝ)+1)^2) := by
    have h0 : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  convert h using 1
  ext j
  rw [ENNReal.toReal_ofNat, Real.rpow_two, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity), div_pow, one_pow]

theorem l2ReciprocalTest_apply (j : ℕ) :
    l2ReciprocalTest (𝕜 := 𝕜) j = ((1 / ((j : ℝ)+1) : ℝ) : 𝕜) := rfl

/-- Original (n e_n) after changing indexing from positive integers to naturals. -/
def l2ScaledCoordinate (n : ℕ) : ℓ₂ :=
  ((((n : ℝ)+1) : ℝ) : 𝕜) • l2CoordinateVector n

theorem l2ScaledCoordinate_fixed_readout (n : ℕ) :
    ⟪l2ReciprocalTest (𝕜 := 𝕜), l2ScaledCoordinate n⟫_𝕜 = 1 := by
  rw [l2ScaledCoordinate, inner_smul_right, l2CoordinateVector, lp.inner_single_right,
    l2ReciprocalTest_apply, RCLike.inner_apply, RCLike.conj_ofReal, one_mul]
  rw [← RCLike.ofReal_mul, mul_one_div_cancel (by positivity), RCLike.ofReal_one]

theorem l2ScaledCoordinate_coordinate_eventually_zero (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (j : ℕ) :
    Tendsto (fun n => l2ScaledCoordinate (𝕜 := 𝕜) (φ n) j) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop j] with n hn
  symm
  rw [l2ScaledCoordinate, lp.coeFn_smul, Pi.smul_apply, l2CoordinateVector,
    lp.single_apply_ne _ _ _ hn.ne, smul_zero]

/-- The original unbounded scaled unit vectors have pointwise coordinate limit
zero but no weakly convergent subsequence; the exact reciprocal test is fixed.
Math Workspace anchor: h-65eb78d13cbc0072 坐标极限与共同上界
Math Workspace anchor: h-b50869e12213e926 截断估计与固定倒数测试向量 -/
theorem l2ScaledCoordinate_no_weak_subsequence :
    (∀ j, Tendsto (fun n => l2ScaledCoordinate (𝕜 := 𝕜) n j) atTop (𝓝 0)) ∧
      (∀ n, ⟪l2ReciprocalTest (𝕜 := 𝕜), l2ScaledCoordinate n⟫_𝕜 = 1) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ x : ℓ₂,
      Tendsto (fun n => toWeakSpace 𝕜 ℓ₂ (l2ScaledCoordinate (φ n))) atTop
        (𝓝 (toWeakSpace 𝕜 ℓ₂ x)) := by
  refine ⟨fun j => l2ScaledCoordinate_coordinate_eventually_zero id strictMono_id j,
    l2ScaledCoordinate_fixed_readout, ?_⟩
  intro φ hφ
  rintro ⟨x,hx⟩
  have h := (hilbert_weakSeq_iff_inner _ x).mp hx
  have hx0 : x = 0 := by
    apply lp.ext
    funext j
    have hj := h (l2CoordinateVector j)
    simp only [l2CoordinateVector, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul] at hj
    exact tendsto_nhds_unique hj (l2ScaledCoordinate_coordinate_eventually_zero φ hφ j)
  have hfixed := h l2ReciprocalTest
  rw [hx0, inner_zero_right] at hfixed
  have h1 : Tendsto (fun _ : ℕ => (1 : 𝕜)) atTop (𝓝 0) := by
    simpa only [l2ScaledCoordinate_fixed_readout] using hfixed
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
end MathLibrary.FunctionalAnalysis
