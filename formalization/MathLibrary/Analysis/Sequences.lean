import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Order.PartialSups
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Real sequence estimates

Index `n : ℕ` in this file denotes textbook index `n + 1`.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-! ## Limits and running maxima -/

/-- The rational sequence with numerator `2n² + n` and denominator `n² + 1`
converges to `2`, with the textbook's direct reciprocal error estimate. -/
theorem tendsto_quadratic_ratio :
    Tendsto (fun n : ℕ ↦
      (2 * ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) / (((n : ℝ) + 1) ^ 2 + 1))
      atTop (𝓝 (2 : ℝ)) := by
  let reciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hreciprocal : Tendsto reciprocal atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hreciprocal ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hindex : (1 : ℕ) ≤ n := (le_max_right N 1).trans hn
  have htail : dist (reciprocal n) 0 < ε := hN n ((le_max_left N 1).trans hn)
  let t : ℝ := (n : ℝ) + 1
  have ht : 2 ≤ t := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hindex
    dsimp [t]
    linarith
  have htpos : 0 < t := by linarith
  have hden : 0 < t ^ 2 + 1 := by positivity
  have herr : (2 * t ^ 2 + t) / (t ^ 2 + 1) - 2 = (t - 2) / (t ^ 2 + 1) := by
    field_simp
    ring
  have hrecip : 1 / t < ε := by
    change dist (1 / t) 0 < ε at htail
    rwa [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr htpos)] at htail
  change dist ((2 * t ^ 2 + t) / (t ^ 2 + 1)) 2 < ε
  rw [Real.dist_eq, herr, abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht) hden.le)]
  calc
    (t - 2) / (t ^ 2 + 1) ≤ t / (t ^ 2 + 1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) hden.le
    _ ≤ 1 / t := (div_le_div_iff₀ hden htpos).mpr (by nlinarith)
    _ < ε := hrecip

/-- The linear ratio converges to `2`. Its first tail with errors strictly below
`1/5` begins at textbook index `17`. -/
theorem linear_ratio_limit_and_least_tail :
    let a (n : ℕ) : ℝ := (4 * ((n : ℝ) + 1) - 1) / (2 * ((n : ℝ) + 1) + 3)
    Tendsto a atTop (𝓝 2) ∧
      IsLeast {N : ℕ | ∀ n ≥ N, |a n - 2| < 1 / 5} 16 := by
  intro a
  have error (n : ℕ) : |a n - 2| = 7 / (2 * ((n : ℝ) + 1) + 3) := by
    have hden : 0 < 2 * ((n : ℝ) + 1) + 3 := by positivity
    have heq : a n - 2 = -(7 / (2 * ((n : ℝ) + 1) + 3)) := by
      dsimp [a]
      field_simp
      ring
    rw [heq, abs_neg, abs_of_pos (div_pos (by norm_num) hden)]
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((7 / ε - 3) / 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < 2 * ((n : ℝ) + 1) + 3 := by positivity
    rw [Real.dist_eq, error]
    have hlarge : 7 / ε < 2 * ((n : ℝ) + 1) + 3 := by linarith
    exact (div_lt_iff₀ hden).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hlarge)
  · refine ⟨?_, ?_⟩
    · intro n hn
      have hn' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden : 0 < 2 * ((n : ℝ) + 1) + 3 := by positivity
      rw [error, div_lt_iff₀ hden]
      linarith
    · intro N hN
      by_contra! h
      have hbefore := hN 15 (by omega)
      rw [error] at hbefore
      norm_num at hbefore

/-- The sequence of running maxima converges to the supremum of the original values. -/
theorem tendsto_running_maximum {a : ℕ → ℝ} (ha : BddAbove (range a)) :
    Tendsto (partialSups a) atTop (𝓝 (sSup (range a))) := by
  have hmax : BddAbove (range (partialSups a)) := bddAbove_range_partialSups.mpr ha
  simpa only [ciSup_partialSups_eq ha] using
    tendsto_atTop_ciSup (partialSups a).monotone hmax

/-- If the original sequence converges to `L`, its running maxima converge to
`L` exactly when every original term is at most `L`. -/
theorem tendsto_running_maximum_iff {a : ℕ → ℝ} {L : ℝ}
    (hbounded : BddAbove (range a)) (hlimit : Tendsto a atTop (𝓝 L)) :
    Tendsto (partialSups a) atTop (𝓝 L) ↔ ∀ n, a n ≤ L := by
  have hmax := tendsto_running_maximum hbounded
  constructor
  · intro h n
    rw [tendsto_nhds_unique h hmax]
    exact le_csSup hbounded (mem_range_self n)
  · intro h
    have hs : sSup (range a) ≤ L := csSup_le (range_nonempty a) (by simpa using h)
    have hL : L ≤ sSup (range a) :=
      le_of_tendsto hlimit (Eventually.of_forall fun n ↦ le_csSup hbounded (mem_range_self n))
    simpa only [le_antisymm hs hL] using hmax

/-- The sequence starting at zero and increasing by half the squared distance to one. -/
noncomputable def quadratic_approach : ℕ → ℝ
  | 0 => 0
  | n + 1 => quadratic_approach n + (1 - quadratic_approach n) ^ 2 / 2

/-- The sequence stays below one, is strictly increasing, and converges to one. -/
theorem quadratic_approach_tendsto :
    StrictMono quadratic_approach ∧ (∀ n, quadratic_approach n < 1) ∧
      Tendsto quadratic_approach atTop (𝓝 1) := by
  have hb (n : ℕ) : 0 ≤ quadratic_approach n ∧ quadratic_approach n < 1 := by
    induction n with
    | zero => norm_num [quadratic_approach]
    | succ n ih =>
      rw [quadratic_approach]
      have hstep := sq_nonneg (1 - quadratic_approach n)
      have hgap : 0 <
          (1 - quadratic_approach n) * (1 - (1 - quadratic_approach n) / 2) :=
        mul_pos (by linarith [ih.2]) (by linarith [ih.1])
      constructor <;> nlinarith [ih.1]
  have hm : StrictMono quadratic_approach := strictMono_nat_of_lt_succ fun n ↦ by
    rw [quadratic_approach]
    have hgap : 0 < (1 - quadratic_approach n) ^ 2 := by
      have : 0 < 1 - quadratic_approach n := sub_pos.mpr (hb n).2
      positivity
    linarith
  let L := sSup (range quadratic_approach)
  have hbounded : BddAbove (range quadratic_approach) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hb n).2.le⟩
  have hL : Tendsto quadratic_approach atTop (𝓝 L) :=
    tendsto_atTop_ciSup hm.monotone hbounded
  have hshift : Tendsto (fun n ↦ quadratic_approach (n + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hrec : Tendsto (fun n ↦ quadratic_approach (n + 1)) atTop
      (𝓝 (L + (1 - L) ^ 2 / 2)) := by
    simpa only [quadratic_approach] using
      hL.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hL).pow 2 |>.div_const 2)
  have hfixed := tendsto_nhds_unique hshift hrec
  have hzero : (1 - L) ^ 2 = 0 := by linarith
  have hvalue : L = 1 := by linarith [eq_zero_of_pow_eq_zero hzero]
  exact ⟨hm, fun n ↦ (hb n).2, hvalue ▸ hL⟩

/-- Newton's sequence for the positive square root of four, starting at three. -/
noncomputable def sqrt_four_iteration : ℕ → ℝ
  | 0 => 3
  | n + 1 => (sqrt_four_iteration n + 4 / sqrt_four_iteration n) / 2

/-- The recursion is defined at every step, decreases to two, has infimum two,
and does not attain this infimum. -/
theorem sqrt_four_iteration_tendsto :
    (∀ n, 2 < sqrt_four_iteration n) ∧ StrictAnti sqrt_four_iteration ∧
      Tendsto sqrt_four_iteration atTop (𝓝 2) ∧
      IsGLB (range sqrt_four_iteration) 2 ∧
      ¬ ∃ m, IsLeast (range sqrt_four_iteration) m := by
  have hb (n : ℕ) : 2 < sqrt_four_iteration n := by
    induction n with
    | zero => norm_num [sqrt_four_iteration]
    | succ n ih =>
      rw [sqrt_four_iteration]
      let x := sqrt_four_iteration n
      have hx : 0 < x := by dsimp [x]; linarith
      have hid : (x + 4 / x) / 2 - 2 = (x - 2) ^ 2 / (2 * x) := by
        field_simp
        ring
      have hnum : 0 < (x - 2) ^ 2 :=
        pow_pos (sub_pos.mpr ih) 2
      have hstep := div_pos hnum (by positivity : 0 < 2 * x)
      change 2 < (x + 4 / x) / 2
      linarith
  have hm : StrictAnti sqrt_four_iteration := strictAnti_nat_of_succ_lt fun n ↦ by
    rw [sqrt_four_iteration]
    let x := sqrt_four_iteration n
    have hx : 2 < x := hb n
    have hxpos : 0 < x := by linarith
    have hdiv : 4 / x < x := (div_lt_iff₀ hxpos).mpr (by nlinarith)
    change (x + 4 / x) / 2 < x
    linarith
  let L := sInf (range sqrt_four_iteration)
  have htwo : (2 : ℝ) ∈ lowerBounds (range sqrt_four_iteration) := by
    rintro _ ⟨n, rfl⟩
    exact (hb n).le
  have hbounded : BddBelow (range sqrt_four_iteration) := ⟨2, htwo⟩
  have hL_glb : IsGLB (range sqrt_four_iteration) L :=
    isGLB_csInf (range_nonempty _) hbounded
  have hL_lower : 2 ≤ L := hL_glb.2 htwo
  have hL : Tendsto sqrt_four_iteration atTop (𝓝 L) :=
    tendsto_atTop_ciInf hm.antitone hbounded
  have hshift : Tendsto (fun n ↦ sqrt_four_iteration (n + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hne : L ≠ 0 := by linarith
  have hrec : Tendsto (fun n ↦ sqrt_four_iteration (n + 1)) atTop
      (𝓝 ((L + 4 / L) / 2)) := by
    simpa only [sqrt_four_iteration] using
      (hL.add ((tendsto_const_nhds (x := (4 : ℝ))).div hL hne)).div_const 2
  have hfixed := tendsto_nhds_unique hshift hrec
  have hsq : L ^ 2 = 4 := by
    have hdiv : L = 4 / L := by linarith [hfixed]
    have hmul := (eq_div_iff hne).mp hdiv
    nlinarith
  have hvalue : L = 2 := by nlinarith
  rw [hvalue] at hL hL_glb
  refine ⟨hb, hm, hL, hL_glb, ?_⟩
  rintro ⟨m, hm_min⟩
  have hm_glb := hm_min.isGLB
  have hmb : m = 2 := hm_glb.unique hL_glb
  obtain ⟨n, hn⟩ := hm_min.1
  exact (hb n).ne' (hn.trans hmb)

/-- Two sequences with the same bounded-above range and no greatest value can
have different convergence behavior. The second inserts zero at each odd
textbook index. -/
theorem same_range_different_convergence :
    let u (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
    let v (n : ℕ) : ℝ := if n % 2 = 0 then 0 else u (n / 2)
    range u = range v ∧ BddAbove (range u) ∧ (¬ ∃ m, IsGreatest (range u) m) ∧
      Tendsto u atTop (𝓝 1) ∧ ¬ ∃ L : ℝ, Tendsto v atTop (𝓝 L) := by
  intro u v
  have heven (n : ℕ) : v (2 * n) = 0 := by
    have h : 2 * n % 2 = 0 := by omega
    simp [v, h]
  have hodd (n : ℕ) : v (2 * n + 1) = u n := by
    have hd : (2 * n + 1) / 2 = n := by omega
    simp [v, hd]
  have hu0 : u 0 = 0 := by norm_num [u]
  constructor
  · ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨2 * n + 1, hodd n⟩
    · rintro ⟨n, rfl⟩
      by_cases hn : n % 2 = 0
      · exact ⟨0, by simpa [v, hn] using hu0⟩
      · exact ⟨n / 2, by simp [v, hn]⟩
  have hu_upper : BddAbove (range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sub_le_self _ (by positivity)
  have hu_no_max : ¬ ∃ m, IsGreatest (range u) m := by
    rintro ⟨m, hm⟩
    obtain ⟨n, rfl⟩ := hm.1
    have hrecip : (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) < 1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast
      linarith
    have hincrease : u n < u (n + 1) := by
      dsimp [u]
      linarith
    exact (not_le_of_gt hincrease) (hm.2 (mem_range_self (n + 1)))
  have hreciprocal :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_limit : Tendsto u atTop (𝓝 1) := by
    simpa [u] using (tendsto_const_nhds (x := (1 : ℝ))).sub hreciprocal
  refine ⟨hu_upper, hu_no_max, hu_limit, ?_⟩
  rintro ⟨L, hL⟩
  have heven_mono : StrictMono (fun n : ℕ ↦ 2 * n) := by
    intro a b hab
    change 2 * a < 2 * b
    omega
  have hodd_mono : StrictMono (fun n : ℕ ↦ 2 * n + 1) := by
    intro a b hab
    change 2 * a + 1 < 2 * b + 1
    omega
  have hzero : Tendsto (fun n : ℕ ↦ v (2 * n)) atTop (𝓝 0) := by
    simp only [heven]
    exact tendsto_const_nhds
  have hone : Tendsto (fun n : ℕ ↦ v (2 * n + 1)) atTop (𝓝 1) := by
    simpa only [hodd] using hu_limit
  have hL0 := tendsto_nhds_unique (hL.comp heven_mono.tendsto_atTop) hzero
  have hL1 := tendsto_nhds_unique (hL.comp hodd_mono.tendsto_atTop) hone
  linarith

/-- Harmonic partial sums increase and have successive increments tending to
zero, while the partial sums themselves have no finite limit. -/
theorem harmonic_successive_difference_counterexample :
    let h (n : ℕ) : ℝ := harmonic (n + 1)
    StrictMono h ∧ Tendsto (fun n ↦ h (n + 1) - h n) atTop (𝓝 0) ∧
      (¬ BddAbove (range h)) ∧ ¬ ∃ L : ℝ, Tendsto h atTop (𝓝 L) := by
  intro h
  have hinc (n : ℕ) : h (n + 1) - h n = 1 / ((n : ℝ) + 2) := by
    have hsucc := harmonic_succ (n + 1)
    dsimp [h]
    rw [hsucc]
    push_cast
    simp [one_div, Nat.cast_add, add_assoc, one_add_one_eq_two]
  have hm : StrictMono h := strictMono_nat_of_lt_succ fun n ↦ by
    have hp : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    linarith only [hinc n, hp]
  have hdifference : Tendsto (fun n ↦ h (n + 1) - h n) atTop (𝓝 0) := by
    have hreciprocal :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [hinc, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      using hreciprocal.comp (tendsto_add_atTop_nat 1)
  have hdiverges : ¬ ∃ L : ℝ, Tendsto h atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hpartial : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mp hL
    have hnonneg (n : ℕ) : 0 ≤ (1 : ℝ) / (↑(n + 1) : ℝ) := by positivity
    have hsum : HasSum (fun n : ℕ ↦ (1 : ℝ) / (↑(n + 1) : ℝ)) L := by
      apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg L).mpr
      simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using hpartial
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hsum.summable)
  refine ⟨hm, hdifference, fun hbounded ↦ ?_, hdiverges⟩
  exact hdiverges ⟨_, tendsto_atTop_ciSup hm.monotone hbounded⟩

/-! ## Cauchy convergence and tail estimates -/

/-- A tail error bound tending to zero gives a real limit and bounds the error
to that limit at every index. -/
theorem tendsto_of_tail_error_bound {x r : ℕ → ℝ}
    (_hr_nonneg : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    (htail : ∀ n m, n ≤ m → |x m - x n| ≤ r n) :
    ∃ L : ℝ, Tendsto x atTop (𝓝 L) ∧ ∀ n, |x n - L| ≤ r n := by
  have hdist (n m : ℕ) (hnm : n ≤ m) : dist (x n) (x m) ≤ r n := by
    rw [dist_comm, Real.dist_eq]
    exact htail n m hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' r hdist hr)
  refine ⟨L, hL, fun n ↦ ?_⟩
  have hdist_limit : Tendsto (fun m ↦ dist (x n) (x m)) atTop (𝓝 (dist (x n) L)) :=
    tendsto_const_nhds.dist hL
  rw [← Real.dist_eq]
  exact le_of_tendsto hdist_limit ((eventually_ge_atTop n).mono fun m hm ↦ hdist n m hm)

private theorem reciprocal_step (A : ℝ) (n : ℕ) :
    A / ((n : ℝ) + 1) - A / ((n : ℝ) + 2) =
      A / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h₁ : 0 < (n : ℝ) + 1 := by positivity
  have h₂ : 0 < (n : ℝ) + 2 := by positivity
  field_simp
  ring

/-- Successive errors bounded by `A/(n(n+1))` imply convergence with error at
most `A/n` at textbook index `n`. -/
theorem tendsto_of_reciprocal_step_bound {x : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hstep : ∀ n, |x (n + 1) - x n| ≤ A / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :
    ∃ L : ℝ, Tendsto x atTop (𝓝 L) ∧ ∀ n, |x n - L| ≤ A / ((n : ℝ) + 1) := by
  let r (n : ℕ) : ℝ := A / ((n : ℝ) + 1)
  have hr_nonneg (n : ℕ) : 0 ≤ r n := by dsimp [r]; positivity
  have hreciprocal :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r, mul_one_div] using hreciprocal.const_mul A
  refine tendsto_of_tail_error_bound hr_nonneg hr fun n m hnm ↦ ?_
  have htelescoping : |x m - x n| ≤ r n - r m := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hrec : r m - r (m + 1) = A / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        simpa [r, Nat.cast_add, add_assoc, one_add_one_eq_two] using reciprocal_step A m
      calc
        |x (m + 1) - x n| = |(x (m + 1) - x m) + (x m - x n)| := by
          congr 1
          ring
        _ ≤ |x (m + 1) - x m| + |x m - x n| := abs_add_le _ _
        _ ≤ (r m - r (m + 1)) + (r n - r m) := by
          exact add_le_add (hrec.symm ▸ hstep m) ih
        _ = r n - r (m + 1) := by ring
  exact htelescoping.trans (sub_le_self _ (hr_nonneg m))

/-- The sequence `xₙ = A/n` satisfies the successive-error hypothesis and
attains its error bound at every index, with limit zero. -/
theorem reciprocal_step_bound_attained (A : ℝ) (hA : 0 < A) :
    let x (n : ℕ) : ℝ := A / ((n : ℝ) + 1)
    Tendsto x atTop (𝓝 0) ∧
      (∀ n, |x (n + 1) - x n| = A / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ∧
      (∀ n, |x n - 0| = A / ((n : ℝ) + 1)) := by
  intro x
  have hreciprocal :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · simpa [x, mul_one_div] using hreciprocal.const_mul A
  · intro n
    have heq : x n - x (n + 1) = A / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simpa [x, Nat.cast_add, add_assoc, one_add_one_eq_two] using reciprocal_step A n
    rw [abs_sub_comm, heq, abs_of_pos (by positivity)]
  · simp only [sub_zero]
    exact abs_of_pos (by dsimp [x]; positivity)

/-- The reciprocal sequence starting at one with update `x ↦ 1 / (2 + x)`. -/
noncomputable def reciprocal_iteration : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 / (2 + reciprocal_iteration n)

/-- The recurrence has positive terms, converges, and its sixth term differs
from the limit by less than one thousandth. -/
theorem reciprocal_iteration_tendsto_and_sixth_error :
    (∀ n, 0 < reciprocal_iteration n) ∧
      ∃ L : ℝ, Tendsto reciprocal_iteration atTop (𝓝 L) ∧
        (∀ n, |reciprocal_iteration n - L| ≤ (8 / 9 : ℝ) * (1 / 4 : ℝ) ^ n) ∧
        reciprocal_iteration 5 = 41 / 99 ∧ |reciprocal_iteration 5 - L| < 1 / 1000 := by
  have hxpos (n : ℕ) : 0 < reciprocal_iteration n := by
    induction n with
    | zero => norm_num [reciprocal_iteration]
    | succ n ih => rw [reciprocal_iteration]; positivity
  have hlocal (n : ℕ) :
      dist (reciprocal_iteration (n + 1)) (reciprocal_iteration (n + 2)) ≤
      (1 / 4 : ℝ) * dist (reciprocal_iteration n) (reciprocal_iteration (n + 1)) := by
    have ha : 0 < 2 + reciprocal_iteration n := by linarith [hxpos n]
    have hb : 0 < 2 + reciprocal_iteration (n + 1) := by linarith [hxpos (n + 1)]
    have hdenom : 4 ≤ (2 + reciprocal_iteration n) * (2 + reciprocal_iteration (n + 1)) := by
      nlinarith [hxpos n, hxpos (n + 1), mul_nonneg (hxpos n).le (hxpos (n + 1)).le]
    have hformula :
        reciprocal_iteration (n + 1) - reciprocal_iteration (n + 2) =
          (reciprocal_iteration (n + 1) - reciprocal_iteration n) /
            ((2 + reciprocal_iteration n) * (2 + reciprocal_iteration (n + 1))) := by
      calc
        _ = 1 / (2 + reciprocal_iteration n) - 1 / (2 + reciprocal_iteration (n + 1)) :=
          congrArg₂ Sub.sub (reciprocal_iteration.eq_2 n) (reciprocal_iteration.eq_2 (n + 1))
        _ = _ := by
          field_simp
          ring
    rw [Real.dist_eq, Real.dist_eq, hformula, abs_div, abs_of_pos (mul_pos ha hb), abs_sub_comm
      (reciprocal_iteration (n + 1)) (reciprocal_iteration n)]
    calc
      _ ≤ |reciprocal_iteration n - reciprocal_iteration (n + 1)| / 4 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hdenom
      _ = _ := by ring
  have hsteps (n : ℕ) :
      dist (reciprocal_iteration n) (reciprocal_iteration (n + 1)) ≤
        (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
    induction n with
    | zero => norm_num [reciprocal_iteration, Real.dist_eq, abs_of_pos]
    | succ n ih =>
      calc
        _ ≤ (1 / 4 : ℝ) * dist (reciprocal_iteration n) (reciprocal_iteration (n + 1)) :=
          hlocal n
        _ ≤ (1 / 4 : ℝ) * ((2 / 3 : ℝ) * (1 / 4 : ℝ) ^ n) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have hratio : (1 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 4 : ℝ) (2 / 3 : ℝ) hratio hsteps)
  have herror (n : ℕ) : |reciprocal_iteration n - L| ≤ (8 / 9 : ℝ) * (1 / 4 : ℝ) ^ n := by
    have hb := dist_le_of_le_geometric_of_tendsto (1 / 4 : ℝ) (2 / 3 : ℝ) hratio hsteps hL n
    rw [Real.dist_eq] at hb
    calc
      _ ≤ _ := hb
      _ = _ := by ring
  refine ⟨hxpos, L, hL, herror, ?_, (herror 5).trans_lt ?_⟩
  · norm_num [reciprocal_iteration]
  · norm_num

/-- Without boundedness, a real sequence can have exactly one subsequential
limit and fail to converge. The odd textbook terms are `1, 2, 3, …` and the
even textbook terms are zero. -/
theorem unbounded_unique_subsequence_limit :
    let u (n : ℕ) : ℝ := if n % 2 = 0 then (n / 2 : ℕ) + (1 : ℝ) else 0
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 0)) ∧
      (∀ L : ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 L)) → L = 0) ∧
      (¬ BddAbove (range u)) ∧ ¬ ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  intro u
  have heven (n : ℕ) : u (2 * n + 1) = 0 := by
    simp [u]
  have hodd (n : ℕ) : u (2 * n) = (n : ℝ) + 1 := by
    have hr : 2 * n % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    simp [u, hr, hd]
  have hunbounded : ¬ BddAbove (range u) := by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    have hle := hb (mem_range_self (2 * n))
    change u (2 * n) ≤ b at hle
    rw [hodd] at hle
    linarith
  refine ⟨?_, ?_, hunbounded, ?_⟩
  · refine ⟨fun n ↦ 2 * n + 1, ?_, ?_⟩
    · intro a b hab
      change 2 * a + 1 < 2 * b + 1
      omega
    · simpa only [Function.comp_def, heven] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  · rintro L ⟨φ, hφ, hL⟩
    obtain ⟨b, hb⟩ := (Metric.isBounded_range_of_tendsto (u ∘ φ) hL).bddAbove
    obtain ⟨B, hB⟩ := exists_nat_gt b
    have hevent : (u ∘ φ) =ᶠ[atTop] (fun _ : ℕ ↦ (0 : ℝ)) := by
      refine (eventually_ge_atTop (2 * B)).mono fun n hn ↦ ?_
      change u (φ n) = 0
      have hφn : n ≤ φ n := hφ.id_le n
      by_cases hr : φ n % 2 = 0
      · have hq : B ≤ φ n / 2 := by omega
        have hcast : (B : ℝ) ≤ (↑(φ n / 2) : ℝ) := by exact_mod_cast hq
        have hub := hb (mem_range_self n)
        change (if φ n % 2 = 0 then (↑(φ n / 2) : ℝ) + 1 else 0) ≤ b at hub
        rw [if_pos hr] at hub
        linarith
      · exact if_neg hr
    exact tendsto_nhds_unique hL ((tendsto_congr' hevent).mpr tendsto_const_nhds)
  · rintro ⟨L, hL⟩
    exact hunbounded (Metric.isBounded_range_of_tendsto u hL).bddAbove

/-! ## Subsequential limit and Cauchy counterexamples -/

/-- The three interleaved sequences are `1/k`, `2+1/k`, and `k`, respectively. -/
noncomputable def three_residue_sequence (n : ℕ) : ℝ :=
  let k : ℝ := (n / 3 : ℕ) + 1
  if n % 3 = 0 then 1 / k else if n % 3 = 1 then 2 + 1 / k else k

/-- Zero and two are the only real subsequential limits of the three interleaved
sequences, and the full sequence is not Cauchy. -/
theorem three_residue_subsequence_limits :
    {L : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (three_residue_sequence ∘ φ) atTop (𝓝 L)} =
      ({0, 2} : Set ℝ) ∧ ¬ CauchySeq three_residue_sequence := by
  have hx0 (k : ℕ) : three_residue_sequence (3 * k) = 1 / ((k : ℝ) + 1) := by
    have hmod : 3 * k % 3 = 0 := by omega
    have hdiv : 3 * k / 3 = k := by omega
    simp [three_residue_sequence, hmod, hdiv]
  have hx1 (k : ℕ) : three_residue_sequence (3 * k + 1) = 2 + 1 / ((k : ℝ) + 1) := by
    have hmod : (3 * k + 1) % 3 = 1 := by omega
    have hdiv : (3 * k + 1) / 3 = k := by omega
    simp [three_residue_sequence, hmod, hdiv]
  have hx2 (k : ℕ) : three_residue_sequence (3 * k + 2) = (k : ℝ) + 1 := by
    have hmod : (3 * k + 2) % 3 = 2 := by omega
    have hdiv : (3 * k + 2) / 3 = k := by omega
    simp [three_residue_sequence, hmod, hdiv]
  have hrecip : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx0lim : Tendsto (fun k : ℕ ↦ three_residue_sequence (3 * k)) atTop (𝓝 0) := by
    simpa only [hx0] using hrecip
  have hx1lim : Tendsto (fun k : ℕ ↦ three_residue_sequence (3 * k + 1)) atTop (𝓝 2) := by
    simpa only [hx1, add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add hrecip
  have hindex (r : ℕ) : StrictMono (fun k : ℕ ↦ 3 * k + r) := by
    intro i j hij
    change 3 * i + r < 3 * j + r
    omega
  have hunbounded {q : ℕ → ℕ} (hq : StrictMono q) :
      ¬ BddAbove (range (fun n : ℕ ↦ three_residue_sequence (3 * q n + 2))) := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have hqcast : (n : ℝ) ≤ (q n : ℝ) := by exact_mod_cast (hq.id_le n)
    have hbound := hB (mem_range_self n)
    change three_residue_sequence (3 * q n + 2) ≤ B at hbound
    rw [hx2] at hbound
    linarith
  constructor
  · ext L
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ, hφ, hL⟩
      have hbranch (r : ℕ) (hr : ∃ᶠ n in atTop, φ n % 3 = r) :
          ∃ q : ℕ → ℕ, StrictMono q ∧
            Tendsto (fun n : ℕ ↦ three_residue_sequence (3 * q n + r)) atTop (𝓝 L) := by
        obtain ⟨ψ, hψ, hresidue⟩ := extraction_of_frequently_atTop hr
        let q (n : ℕ) := φ (ψ n) / 3
        have hq : StrictMono q := by
          intro i j hij
          change φ (ψ i) / 3 < φ (ψ j) / 3
          have hφij := hφ (hψ hij)
          have hi := hresidue i
          have hj := hresidue j
          omega
        have hform (n : ℕ) : 3 * q n + r = φ (ψ n) := by
          have h := hresidue n
          dsimp [q]
          omega
        exact ⟨q, hq, by simpa only [hform, Function.comp_def] using hL.comp hψ.tendsto_atTop⟩
      have hfreq : ∃ᶠ n in atTop, φ n % 3 = 0 ∨ φ n % 3 = 1 ∨ φ n % 3 = 2 :=
        Frequently.of_forall fun n ↦ by omega
      simp only [frequently_or_distrib] at hfreq
      rcases hfreq with h0 | h1 | h2
      · obtain ⟨q, hq, hl⟩ := hbranch 0 h0
        have hzero : Tendsto (fun n : ℕ ↦ three_residue_sequence (3 * q n + 0)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, add_zero] using hx0lim.comp hq.tendsto_atTop
        exact Or.inl (tendsto_nhds_unique hl hzero)
      · obtain ⟨q, hq, hl⟩ := hbranch 1 h1
        exact Or.inr (tendsto_nhds_unique hl (hx1lim.comp hq.tendsto_atTop))
      · obtain ⟨q, hq, hl⟩ := hbranch 2 h2
        exact (hunbounded hq (Metric.isBounded_range_of_tendsto _ hl).bddAbove).elim
    · rintro (rfl | rfl)
      · exact ⟨_, hindex 0, by simpa only [Function.comp_def, add_zero] using hx0lim⟩
      · exact ⟨_, hindex 1, hx1lim⟩
  · intro hc
    have hlast : CauchySeq (fun n : ℕ ↦ three_residue_sequence (3 * n + 2)) :=
      hc.comp_tendsto (hindex 2).tendsto_atTop
    exact hunbounded (q := id) strictMono_id hlast.isBounded_range.bddAbove

/-- Concatenate the textbook's triangular blocks. Block `k` begins at
zero-based index `k²-1` and has positions `0, …, 2k`. -/
noncomputable def triangular_blocks (n : ℕ) : ℝ :=
  let k := Nat.sqrt (n + 1)
  let j := n + 1 - k * k
  (min j (2 * k - j) : ℕ) / (k : ℝ)

theorem triangular_blocks_at {k j : ℕ} (hk : 0 < k) (hj : j ≤ 2 * k) :
    triangular_blocks (k * k - 1 + j) = (min j (2 * k - j) : ℕ) / (k : ℝ) := by
  have hk2 := Nat.mul_pos hk hk
  have hindex : k * k - 1 + j + 1 = k * k + j := by omega
  have hsqrt : Nat.sqrt (k * k + j) = k := Nat.sqrt_add_eq k (by omega)
  simp [triangular_blocks, hindex, hsqrt]

private theorem triangular_blocks_index (n : ℕ) :
    let k := Nat.sqrt (n + 1)
    let j := n + 1 - k * k
    0 < k ∧ j ≤ 2 * k ∧ n = k * k - 1 + j := by
  intro k j
  have hk : 0 < k := Nat.sqrt_pos.mpr (Nat.succ_pos n)
  have hlo : k * k ≤ n + 1 := Nat.sqrt_le _
  have hhi : n + 1 ≤ k * k + k + k := Nat.sqrt_le_add _
  have hpos := Nat.mul_pos hk hk
  exact ⟨hk, by dsimp [j]; omega, by dsimp [j]; omega⟩

/-- Inside each block every successive distance equals its step size. -/
theorem triangular_blocks_internal_step {k j : ℕ} (hk : 0 < k) (hj : j < 2 * k) :
    |triangular_blocks (k * k - 1 + (j + 1)) - triangular_blocks (k * k - 1 + j)| =
      1 / (k : ℝ) := by
  rw [triangular_blocks_at hk (by omega : j + 1 ≤ 2 * k), triangular_blocks_at hk hj.le, ← sub_div]
  have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [abs_div, abs_of_pos hkReal]
  by_cases hhalf : j < k
  · have hjMin : min j (2 * k - j) = j := min_eq_left (by omega)
    have hsMin : min (j + 1) (2 * k - (j + 1)) = j + 1 := min_eq_left (by omega)
    rw [hjMin, hsMin, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    simp
  · have hjMin : min j (2 * k - j) = 2 * k - j := min_eq_right (by omega)
    have hsMin : min (j + 1) (2 * k - (j + 1)) = 2 * k - (j + 1) := min_eq_right (by omega)
    have hstep : 2 * k - j = (2 * k - (j + 1)) + 1 := by omega
    rw [hjMin, hsMin, hstep, Nat.cast_add, Nat.cast_one, sub_add_cancel_left]
    simp

/-- The last term of each block and the first term of the next block are both zero. -/
theorem triangular_blocks_boundary {k : ℕ} (hk : 0 < k) :
    triangular_blocks (k * k - 1 + 2 * k) = 0 ∧
      triangular_blocks (k * k - 1 + 2 * k + 1) = 0 := by
  constructor
  · simp [triangular_blocks_at hk (le_refl (2 * k))]
  · have hk2 := Nat.mul_pos hk hk
    have hnext : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have hjoin : k * k - 1 + 2 * k + 1 = (k + 1) * (k + 1) - 1 + 0 := by omega
    rw [hjoin, triangular_blocks_at (Nat.succ_pos k) (Nat.zero_le _)]
    simp

/-- The concatenated triangular blocks lie in `[0,1]`, have successive
distances tending to zero, and fail the Cauchy criterion. -/
theorem triangular_blocks_counterexample :
    (∀ n, triangular_blocks n ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n : ℕ ↦ |triangular_blocks (n + 1) - triangular_blocks n|) atTop (𝓝 0) ∧
      ¬ CauchySeq triangular_blocks := by
  have hstep (n : ℕ) :
      |triangular_blocks (n + 1) - triangular_blocks n| ≤ 1 / (Nat.sqrt (n + 1) : ℝ) := by
    let k := Nat.sqrt (n + 1)
    let j := n + 1 - k * k
    obtain ⟨hk, hj, hn⟩ := triangular_blocks_index n
    change 0 < k at hk
    change j ≤ 2 * k at hj
    change n = k * k - 1 + j at hn
    change _ ≤ 1 / (k : ℝ)
    rw [hn]
    rcases hj.lt_or_eq with hlt | heq
    · exact (triangular_blocks_internal_step hk hlt).le
    · rw [heq, (triangular_blocks_boundary hk).1, (triangular_blocks_boundary hk).2]
      simpa only [sub_self, abs_zero] using
        (one_div_nonneg.mpr (Nat.cast_nonneg k) : 0 ≤ 1 / (k : ℝ))
  refine ⟨?_, ?_, ?_⟩
  · intro n
    let k := Nat.sqrt (n + 1)
    let j := n + 1 - k * k
    obtain ⟨hk, hj, hn⟩ := triangular_blocks_index n
    change 0 < k at hk
    change j ≤ 2 * k at hj
    change n = k * k - 1 + j at hn
    rw [hn, triangular_blocks_at hk hj]
    have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
    have hmin : min j (2 * k - j) ≤ k := by omega
    exact ⟨by positivity, (div_le_one₀ hkReal).mpr (by exact_mod_cast hmin)⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    let k := K + 1
    have hk : 0 < k := Nat.succ_pos K
    have hk2 := Nat.mul_pos hk hk
    refine ⟨k * k - 1, fun n hn ↦ ?_⟩
    have hsqrt : k ≤ Nat.sqrt (n + 1) := Nat.le_sqrt.mpr (by omega)
    have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
    have hcast : (k : ℝ) ≤ (Nat.sqrt (n + 1) : ℝ) := by exact_mod_cast hsqrt
    have hlt : 1 / (k : ℝ) < ε := by
      have hbig : 1 / ε < (k : ℝ) := by
        dsimp [k]
        push_cast
        linarith
      exact (div_lt_iff₀ hkReal).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hbig)
    rw [Real.dist_eq, sub_zero, abs_abs]
    exact ((hstep n).trans (one_div_le_one_div_of_le hkReal hcast)).trans_lt hlt
  · intro hc
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (1 / 2) (by norm_num)
    let k := N + 1
    have hk : 0 < k := Nat.succ_pos N
    have hstart : N ≤ k * k - 1 := by
      have hkk : k ≤ k * k := by
        simpa using Nat.mul_le_mul_left k (Nat.succ_le_of_lt hk)
      change N + 1 ≤ k * k at hkk
      omega
    have hmid : triangular_blocks (k * k - 1 + k) = 1 := by
      rw [triangular_blocks_at hk (by omega : k ≤ 2 * k)]
      have hsub : 2 * k - k = k := by omega
      rw [hsub, min_self, div_self (by positivity : (k : ℝ) ≠ 0)]
    have hfirst : triangular_blocks (k * k - 1) = 0 := by
      simpa using triangular_blocks_at hk (Nat.zero_le (2 * k))
    have hnear := hN (k * k - 1 + k) (by omega) (k * k - 1) hstart
    rw [Real.dist_eq, hmid, hfirst] at hnear
    norm_num at hnear

end MathLibrary.Analysis
