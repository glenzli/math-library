import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Summation by parts and ordered convergence at a power-series endpoint

Finite partial sums count terms from index zero. Boundary convergence uses
these ordered partial sums.
-/

open Filter Finset
open scoped Topology BigOperators

namespace MathLibrary.Analysis

/-- Nonnegative decreasing weights bound a finite weighted tail by its first
weight times a bound for the unweighted tail partial sums. -/
theorem abs_sum_Ico_mul_le_of_tail_partial_sums {a b : ℕ → ℝ} {m n : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hb₀ : ∀ k, 0 ≤ b k) (hb : Antitone b)
    (hbound : ∀ t, m ≤ t → t ≤ n → |∑ k ∈ Finset.Ico m t, a k| ≤ M) :
    |∑ k ∈ Finset.Ico m n, a k * b k| ≤ b m * M := by
  by_cases hmn : n ≤ m
  · simp [Finset.Ico_eq_empty_of_le hmn, mul_nonneg (hb₀ m) hM]
  let A (j : ℕ) : ℝ := ∑ i ∈ range j, a (m + i)
  let B (j : ℕ) : ℝ := b (m + j)
  let N := n - m
  have hA (j : ℕ) (hj : j ≤ N) : |A j| ≤ M := by
    have hmj : m + j ≤ n := by dsimp [N] at hj; omega
    have hh := hbound (m + j) (Nat.le_add_right m j) hmj
    rwa [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hh
  have hB (j : ℕ) : 0 ≤ B j := hb₀ (m + j)
  have hBsub (j : ℕ) : 0 ≤ B j - B (j + 1) := sub_nonneg.mpr (hb (Nat.add_le_add_left (Nat.le_succ _) _))
  have hparts : (∑ j ∈ range N, a (m + j) * B j) = B (N - 1) * A N +
      ∑ j ∈ range (N - 1), (B j - B (j + 1)) * A (j + 1) := by
    calc
      _ = B (N - 1) * A N - ∑ j ∈ range (N - 1), (B (j + 1) - B j) * A (j + 1) := by
        simpa only [A, smul_eq_mul, mul_comm (a _) (B _)] using
          (Finset.sum_range_by_parts B (fun j ↦ a (m + j)) N)
      _ = _ := by
        rw [sub_eq_add_neg, ← sum_neg_distrib]
        congr 1
        apply sum_congr rfl
        intro j _
        ring
  have htel : (∑ j ∈ range (N - 1), (B j - B (j + 1))) = B 0 - B (N - 1) :=
    Finset.sum_range_sub' B _
  rw [sum_Ico_eq_sum_range]
  change |∑ j ∈ range N, a (m + j) * B j| ≤ B 0 * M
  rw [hparts]
  calc
    _ ≤ |B (N - 1) * A N| + |∑ j ∈ range (N - 1), (B j - B (j + 1)) * A (j + 1)| :=
      abs_add_le _ _
    _ ≤ B (N - 1) * M + ∑ j ∈ range (N - 1), (B j - B (j + 1)) * M := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (hB _)]
        exact mul_le_mul_of_nonneg_left (hA N le_rfl) (hB _)
      · apply (abs_sum_le_sum_abs ..).trans
        apply sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (hBsub j)]
        exact mul_le_mul_of_nonneg_left (hA _ (by have := mem_range.mp hj; omega)) (hBsub j)
    _ = B 0 * M := by rw [← sum_mul, htel]; ring

private theorem exists_uniform_limit_of_uniformCauchy_real {X : Type*}
    {F : ℕ → X → ℝ} {E : Set X} (h : UniformCauchySeqOn F atTop E) :
    ∃ L : X → ℝ, TendstoUniformlyOn F L atTop E := by
  classical
  let L (x : X) : ℝ := limUnder atTop (fun N ↦ F N x)
  exact ⟨L, h.tendstoUniformlyOn_of_tendsto (fun x hx ↦ (h.cauchySeq hx).tendsto_limUnder)⟩

/-- Uniform Dirichlet test for ordered partial sums of real-valued functions on a set. -/
theorem tendstoUniformlyOn_dirichlet_series {X : Type*} {E : Set X}
    {a b : ℕ → X → ℝ} {C : ℝ}
    (hpartial : ∀ N x, x ∈ E → |∑ k ∈ range N, a k x| ≤ C)
    (hb₀ : ∀ x ∈ E, ∀ k, 0 ≤ b k x)
    (hb : ∀ x ∈ E, Antitone fun k ↦ b k x)
    (hbzero : TendstoUniformlyOn b (fun _ ↦ 0) atTop E) :
    ∃ F : X → ℝ, TendstoUniformlyOn (fun N x ↦ ∑ k ∈ range N, a k x * b k x) F atTop E := by
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have htail (m n : ℕ) (hmn : m ≤ n) (x : X) (hx : x ∈ E) :
      |∑ k ∈ Finset.Ico m n, a k x * b k x| ≤ b m x * (2 * C') := by
    apply abs_sum_Ico_mul_le_of_tail_partial_sums (by positivity) (hb₀ x hx) (hb x hx)
    intro t hmt _
    rw [sum_Ico_eq_sub _ hmt]
    exact (abs_sub_le _ 0 _).trans (by
      simpa only [sub_zero, zero_sub, abs_neg, two_mul] using
        add_le_add ((hpartial t x hx).trans (le_max_left C 0))
          ((hpartial m x hx).trans (le_max_left C 0)))
  apply exists_uniform_limit_of_uniformCauchy_real
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let δ := ε / (2 * C' + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbsmall := (Metric.tendstoUniformlyOn_iff.mp hbzero) δ hδ
  rcases (eventually_atTop.mp hbsmall) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hsep (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) (x : X) (hx : x ∈ E) :
      dist (∑ k ∈ range n, a k x * b k x) (∑ k ∈ range m, a k x * b k x) < ε := by
    have hbx := hN m hm x hx
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hb₀ x hx m)] at hbx
    rw [Real.dist_eq, ← sum_Ico_eq_sub _ hmn]
    apply (htail m n hmn x hx).trans_lt
    calc
      b m x * (2 * C') ≤ b m x * (2 * C' + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (hb₀ x hx m)
      _ < ε := (lt_div_iff₀ (by positivity)).mp hbx
  intro m hm n hn x hx
  rcases le_total m n with hmn | hnm
  · rw [dist_comm]
    exact hsep m n hm hmn x hx
  · exact hsep n m hn hnm x hx

/-- A power series whose ordered partial sums converge at one converges
uniformly on the entire closed interval from zero to one. Its continuous
limit equals the usual absolutely convergent sum in the interior and the
ordered sum at one. -/
theorem tendstoUniformlyOn_powerSeries_closed_of_ordered_endpoint {a : ℕ → ℝ} {S : ℝ}
    (hS : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, a n) atTop (𝓝 S)) :
    ∃ F : ℝ → ℝ,
      TendstoUniformlyOn (fun N r ↦ ∑ n ∈ range N, a n * r ^ n) F atTop (Set.Icc 0 1) ∧
      ContinuousOn F (Set.Icc 0 1) ∧ F 1 = S ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, Summable (fun n ↦ |a n * r ^ n|) ∧
        F r = ∑' n, a n * r ^ n) := by
  let p (N : ℕ) := ∑ n ∈ range N, a n
  let P (N : ℕ) (r : ℝ) := ∑ n ∈ range N, a n * r ^ n
  have hp : CauchySeq p := hS.cauchySeq
  have hc : UniformCauchySeqOn P atTop (Set.Icc 0 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hp) (ε / 2) (by positivity)
    refine ⟨N, ?_⟩
    have hsep (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
        dist (P n r) (P m r) < ε := by
      have htail (t : ℕ) (hmt : m ≤ t) (_ht : t ≤ n) :
          |∑ k ∈ Finset.Ico m t, a k| ≤ ε / 2 := by
        rw [sum_Ico_eq_sub _ hmt]
        have h := hN t (hm.trans hmt) m hm
        rw [Real.dist_eq] at h
        exact h.le
      have hb₀ (k : ℕ) : 0 ≤ r ^ k := pow_nonneg hr.1 _
      have hb : Antitone fun k : ℕ ↦ r ^ k := pow_right_anti₀ hr.1 hr.2
      have h := abs_sum_Ico_mul_le_of_tail_partial_sums (show 0 ≤ ε / 2 by positivity) hb₀ hb htail
      change dist (∑ k ∈ range n, a k * r ^ k) (∑ k ∈ range m, a k * r ^ k) < ε
      rw [Real.dist_eq, ← sum_Ico_eq_sub _ hmn]
      exact h.trans_lt ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.1 hr.2)).trans_lt (by linarith))
    intro m hm n hn r hr
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]
      exact hsep m n hm hmn r hr
    · exact hsep n m hn hnm r hr
  obtain ⟨F, hF⟩ := exists_uniform_limit_of_uniformCauchy_real hc
  have hcontinuous (N : ℕ) : Continuous (P N) :=
    continuous_finset_sum _ (fun i _ ↦ continuous_const.mul (continuous_id.pow i))
  have hFone := hF.tendsto_at (show (1 : ℝ) ∈ Set.Icc 0 1 by simp)
  have hPone : Tendsto (fun N ↦ P N 1) atTop (𝓝 S) := by simpa only [P, one_pow, mul_one] using hS
  refine ⟨F, hF, hF.continuousOn (Eventually.of_forall fun N ↦ (hcontinuous N).continuousOn).frequently,
    tendsto_nhds_unique hFone hPone, ?_⟩
  intro r hr
  have hrnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
  have hsum := summable_powerSeries_of_norm_lt_one hp hrnorm
  have htsum : Tendsto (fun N ↦ P N r) atTop (𝓝 (∑' n, a n * r ^ n)) :=
    hsum.hasSum.tendsto_sum_nat
  exact ⟨hsum.abs, tendsto_nhds_unique (hF.tendsto_at ⟨hr.1, hr.2.le⟩) htsum⟩

/-- Bounded ordered partial sums give the Abel transform on the inner
radial interval. Both series in the transform are absolutely convergent. -/
theorem powerSeries_eq_one_sub_mul_tsum_partial_sums {a : ℕ → ℝ} {C r : ℝ}
    (hC : ∀ N, |∑ k ∈ range (N + 1), a k| ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (Summable fun n ↦ |a n * r ^ n|) ∧
      (Summable fun n ↦ |(∑ k ∈ range (n + 1), a k) * r ^ n|) ∧
      (∑' n, a n * r ^ n) = (1 - r) * ∑' n, (∑ k ∈ range (n + 1), a k) * r ^ n := by
  let p (N : ℕ) := ∑ k ∈ range N, a k
  let A (n : ℕ) := p (n + 1) * r ^ n
  let B (n : ℕ) := p n * r ^ n
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hp (N : ℕ) : |p N| ≤ C := by
    cases N with
    | zero => simpa [p] using hC₀
    | succ N => exact hC N
  have hgeom := (summable_geometric_of_lt_one hr₀ hr₁).mul_left C
  have habs (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ C) : Summable (fun n ↦ |u n * r ^ n|) := by
    apply hgeom.of_nonneg_of_le (fun n ↦ abs_nonneg _)
    intro n
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr₀ _)]
    exact mul_le_mul_of_nonneg_right (hu n) (pow_nonneg hr₀ _)
  have hA := habs (fun n ↦ p (n + 1)) (fun n ↦ hp (n + 1))
  have hB := habs p hp
  have hdiff (n : ℕ) : a n * r ^ n = A n - B n := by
    rw [show A n - B n = (p (n + 1) - p n) * r ^ n by dsimp [A, B]; ring]
    simp [p, sum_range_succ]
  have hshift (n : ℕ) : B (n + 1) = r * A n := by dsimp [A, B]; rw [pow_succ]; ring
  have hsumB : (∑' n, B n) = r * ∑' n, A n := by
    have hs : HasSum (fun n ↦ B (n + 1)) (r * ∑' n, A n) := by
      simpa only [hshift] using hA.of_abs.hasSum.mul_left r
    have hs' : HasSum (fun n ↦ B (n + 1))
        ((r * ∑' n, A n) - ∑ i ∈ range 1, B i) := by
      simpa only [sum_range_one, B, p, range_zero, sum_empty, zero_mul, sub_zero] using hs
    exact ((hasSum_nat_add_iff' 1).mp hs').tsum_eq
  refine ⟨?_, hA, ?_⟩
  · simpa only [hdiff] using (hA.of_abs.sub hB.of_abs).abs
  · simp_rw [hdiff]
    rw [hA.of_abs.tsum_sub hB.of_abs, hsumB]
    ring

/-- A reciprocal rate for the ordered partial sums gives an explicit
logarithmic bound for the Abel approximation. -/
theorem abs_abel_error_le_log_of_partial_sums {a : ℕ → ℝ} {S C r : ℝ}
    (h : ∀ n, |(∑ k ∈ range (n + 1), a k) - S| ≤ C / ((n : ℝ) + 1))
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    |(∑' n, a n * r ^ n) - S| ≤ C * (1 - r) / r * (-Real.log (1 - r)) := by
  let p (n : ℕ) := ∑ k ∈ range (n + 1), a k
  have hC : 0 ≤ C := by simpa only [Nat.cast_zero, zero_add, div_one] using (abs_nonneg _).trans (h 0)
  have hrecip (n : ℕ) : C / ((n : ℝ) + 1) ≤ C := div_le_self hC (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hp (n : ℕ) : |p n| ≤ C + |S| := by
    have hh := abs_sub_le (p n) S 0
    rw [sub_zero, sub_zero] at hh
    exact hh.trans (add_le_add ((h n).trans (hrecip n)) le_rfl)
  obtain ⟨_, hw, heq⟩ := powerSeries_eq_one_sub_mul_tsum_partial_sums hp hr₀.le hr₁
  change Summable (fun n ↦ |p n * r ^ n|) at hw
  change (∑' n, a n * r ^ n) = (1 - r) * ∑' n, p n * r ^ n at heq
  have hrabs : |r| < 1 := by simpa only [abs_of_pos hr₀] using hr₁
  have hm := (Real.hasSum_pow_div_log_of_abs_lt_one hrabs).div_const r
  have hlog : HasSum (fun n : ℕ ↦ r ^ n / ((n : ℝ) + 1)) (-Real.log (1 - r) / r) := by
    convert hm using 1
    funext n
    rw [pow_succ]
    field_simp [hr₀.ne']
  have hg := summable_geometric_of_lt_one hr₀.le hr₁
  have hconstant : (1 - r) * (∑' n : ℕ, S * r ^ n) = S := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀.le hr₁]
    field_simp [(sub_pos.mpr hr₁).ne']
  have hwsub := hw.of_abs.sub (hg.mul_left S)
  have hf (n : ℕ) : p n * r ^ n - S * r ^ n = (p n - S) * r ^ n := by ring
  have heq' : (∑' n, a n * r ^ n) - S = (1 - r) * ∑' n, (p n - S) * r ^ n := by
    calc
      _ = (1 - r) * (∑' n, p n * r ^ n) - (1 - r) * (∑' n : ℕ, S * r ^ n) :=
        congrArg₂ (· - ·) heq hconstant.symm
      _ = _ := by
        rw [← mul_sub, ← hw.of_abs.tsum_sub (hg.mul_left S)]
        simp_rw [hf]
  have hs : Summable (fun n ↦ |(p n - S) * r ^ n|) := by simpa only [hf] using hwsub.abs
  have hnorm : |∑' n, (p n - S) * r ^ n| ≤ ∑' n, |(p n - S) * r ^ n| := by
    simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm (by
      simpa only [Real.norm_eq_abs] using hs : Summable fun n ↦ ‖(p n - S) * r ^ n‖))
  rw [heq', abs_mul, abs_of_pos (sub_pos.mpr hr₁)]
  calc
    _ ≤ (1 - r) * ∑' n, |(p n - S) * r ^ n| :=
      mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hr₁.le)
    _ ≤ (1 - r) * ∑' n : ℕ, C * (r ^ n / ((n : ℝ) + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr₁.le)
      apply hs.tsum_le_tsum _ (hlog.summable.mul_left C)
      intro n
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr₀.le _), show C * (r ^ n / ((n : ℝ) + 1)) =
        (C / ((n : ℝ) + 1)) * r ^ n by ring]
      exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr₀.le _)
    _ = _ := by rw [tsum_mul_left, hlog.tsum_eq]; ring

/-- The explicit logarithmic bound tends to zero at the Abel endpoint. -/
theorem tendsto_abel_log_error_bound_left (C : ℝ) :
    Tendsto (fun r : ℝ ↦ C * (1 - r) / r * (-Real.log (1 - r))) (𝓝[<] 1) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
    have hone : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[<] 1) (𝓝 1) := tendsto_const_nhds
    simpa only [sub_self] using hone.sub hid
  have hlog : Tendsto (fun r : ℝ ↦ (1 - r) * Real.log (1 - r)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [zero_mul] using (Real.continuous_mul_log.tendsto 0).comp hsub
  have hdiv : Tendsto (fun r : ℝ ↦ C / r) (𝓝[<] 1) (𝓝 C) := by
    simpa only [div_one] using tendsto_const_nhds.div hid one_ne_zero
  convert hdiv.mul hlog.neg using 1
  · funext r
    dsimp
    ring
  · simp

end MathLibrary.Analysis
