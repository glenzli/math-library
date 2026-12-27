import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- The probability generating function, evaluated by its series of masses.
The probability-law assumptions accompany the theorems below. -/
noncomputable def pgf (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' k, p k * s ^ k

private theorem pgf_term_nonneg {p : ℕ → ℝ} {s : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hs : 0 ≤ s) (k : ℕ) : 0 ≤ p k * s ^ k :=
  mul_nonneg (hp k) (pow_nonneg hs k)

private theorem pgf_term_le_mass {p : ℕ → ℝ} {s : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hs : s ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    p k * s ^ k ≤ p k := by
  calc
    p k * s ^ k ≤ p k * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1 hs.2) (hp k)
    _ = p k := mul_one _

theorem pgf_summable {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hsum : Summable p) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Summable (fun k => p k * s ^ k) :=
  Summable.of_nonneg_of_le (pgf_term_nonneg hp hs.1) (pgf_term_le_mass hp hs) hsum


/-- The series is the expectation of the power of the count under its PMF law,
including the convention that the zeroth power is one at zero. -/
theorem pmf_pgf_eq_integral (P : PMF ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    pgf (fun k => (P k).toReal) s = ∫ k : ℕ, s ^ k ∂P.toMeasure := by
  have hi : Integrable (fun k : ℕ => s ^ k) P.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]
        exact pow_le_one₀ hs.1 hs.2)
  rw [PMF.integral_eq_tsum P _ hi]
  rfl

/-- A normalized nonnegative mass sequence gives a generating function mapping
the closed unit interval to itself; it is increasing in the weak sense,
continuous there, and its values at zero and one are the zero mass and one. -/
theorem pgf_properties {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) :
    MapsTo (pgf p) (Icc 0 1) (Icc 0 1) ∧
    MonotoneOn (pgf p) (Icc 0 1) ∧
    ContinuousOn (pgf p) (Icc 0 1) ∧
    pgf p 0 = p 0 ∧ pgf p 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨tsum_nonneg (pgf_term_nonneg hp hs.1), ?_⟩
    rw [← hsum.tsum_eq]
    exact (pgf_summable hp hsum.summable hs).tsum_le_tsum
      (pgf_term_le_mass hp hs) hsum.summable
  · intro s hs t ht hst
    exact (pgf_summable hp hsum.summable hs).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hst k) (hp k))
      (pgf_summable hp hsum.summable ht)
  · apply continuousOn_tsum (u := p) (f := fun k s => p k * s ^ k)
    · intro k
      exact (continuous_const.mul (continuous_id.pow k)).continuousOn
    · exact hsum.summable
    · intro k s hs
      rw [Real.norm_of_nonneg (pgf_term_nonneg hp hs.1 k)]
      exact pgf_term_le_mass hp hs k
  · unfold pgf
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  · simpa [pgf] using hsum.tsum_eq


/-- Mathlib's normalized count law supplies exactly the real mass sequence
assumptions; no finite support bound or finite first moment is required. -/
theorem pmf_pgf_properties (P : PMF ℕ) :
    MapsTo (pgf (fun k => (P k).toReal)) (Icc 0 1) (Icc 0 1) ∧
    MonotoneOn (pgf (fun k => (P k).toReal)) (Icc 0 1) ∧
    ContinuousOn (pgf (fun k => (P k).toReal)) (Icc 0 1) ∧
    pgf (fun k => (P k).toReal) 0 = (P 0).toReal ∧
    pgf (fun k => (P k).toReal) 1 = 1 := by
  have hnorm := ENNReal.hasSum_toReal P.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one] at hnorm
  exact pgf_properties (fun k => ENNReal.toReal_nonneg) hnorm

/-- Iterate a generating function from the extinction probability of generation
zero, which is zero for a single ancestor. This models the numerical recurrence,
not a construction of independent labelled random offspring. -/
noncomputable def extinction_iterates (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => pgf p (extinction_iterates p n)

theorem extinction_iterates_mem_Icc {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1) (n : ℕ) : extinction_iterates p n ∈ Icc 0 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih => exact (pgf_properties hp hsum).1 ih

theorem extinction_iterates_mono {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1) : Monotone (extinction_iterates p) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact (extinction_iterates_mem_Icc hp hsum 1).1
  | succ n ih =>
    exact (pgf_properties hp hsum).2.1
      (extinction_iterates_mem_Icc hp hsum n)
      (extinction_iterates_mem_Icc hp hsum (n + 1)) ih

/-- Every point with f(a) ≤ a in the closed unit interval bounds every iterate. -/
theorem extinction_iterates_le_of_pgf_le {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {a : ℝ} (ha : a ∈ Icc 0 1)
    (hle : pgf p a ≤ a) (n : ℕ) : extinction_iterates p n ≤ a := by
  induction n with
  | zero => exact ha.1
  | succ n ih =>
    exact ((pgf_properties hp hsum).2.1
      (extinction_iterates_mem_Icc hp hsum n) ha ih).trans hle

/-- The limit of the numerical extinction iterates exists, lies in the unit
interval, is a fixed point, and is bounded by every point a there satisfying f(a) ≤ a.
The connection of this limit to an actual branching event uses the stochastic
recurrence and continuity of probability from below separately. -/
theorem extinction_iterates_least_fixed_point {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) :
    ∃ q : ℝ, Tendsto (extinction_iterates p) atTop (𝓝 q) ∧
      q ∈ Icc 0 1 ∧ pgf p q = q ∧
      ∀ a ∈ Icc (0 : ℝ) 1, pgf p a ≤ a → q ≤ a := by
  let q := ⨆ n, extinction_iterates p n
  have hbdd : BddAbove (range (extinction_iterates p)) :=
    ⟨1, fun b ⟨n, hn⟩ => hn ▸ (extinction_iterates_mem_Icc hp hsum n).2⟩
  have hq : Tendsto (extinction_iterates p) atTop (𝓝 q) :=
    tendsto_atTop_ciSup (extinction_iterates_mono hp hsum) hbdd
  have hmem : q ∈ Icc 0 1 := isClosed_Icc.mem_of_tendsto hq
    (Eventually.of_forall (extinction_iterates_mem_Icc hp hsum))
  have hqwithin : Tendsto (extinction_iterates p) atTop (𝓝[Icc 0 1] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hq, Eventually.of_forall (extinction_iterates_mem_Icc hp hsum)⟩
  have hc : Tendsto (fun n => pgf p (extinction_iterates p n)) atTop (𝓝 (pgf p q)) :=
    ((pgf_properties hp hsum).2.2.1 q hmem).tendsto.comp hqwithin
  have hnext : Tendsto (fun n => extinction_iterates p (n + 1)) atTop (𝓝 q) :=
    hq.comp (tendsto_add_atTop_nat 1)
  refine ⟨q, hq, hmem, tendsto_nhds_unique hc hnext, ?_⟩
  intro a ha hle
  exact le_of_tendsto' hq (extinction_iterates_le_of_pgf_le hp hsum ha hle)


/-- The recursive extinction probabilities are the iterates of the generating
function applied to zero. This verifies the numerical consequence of the
branching recurrence. -/
theorem extinction_iterates_eq_iterate (p : ℕ → ℝ) (n : ℕ) :
    extinction_iterates p n = (pgf p)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (pgf p) ih


/-- The probability of extinction at generation n equals the n-th numerical
iterate provided the initial and recurrence identities have been proved for
the stochastic model. -/
theorem extinction_event_probability_eq_iterates
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ → ℝ) (A : ℕ → Set Ω) (hzero : μ.real (A 0) = 0)
    (hrec : ∀ n, μ.real (A (n+1)) = pgf p (μ.real (A n))) (n : ℕ) :
    μ.real (A n) = extinction_iterates p n := by
  induction n with
  | zero => exact hzero
  | succ n ih => rw [hrec, ih]; rfl

/-- Given the zero-generation and recursive probability identities, increasing
extinction events have eventual extinction probability equal to the least fixed
point. The event continuity step uses the actual finite measure, not an
assumed limit; the identities are precisely the separate branching recurrence. -/
theorem extinction_probability_least_fixed_point
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (A : ℕ → Set Ω) (hmono : Monotone A) (hzero : μ.real (A 0) = 0)
    (hrec : ∀ n, μ.real (A (n+1)) = pgf p (μ.real (A n))) :
    IsLeast {a : ℝ | a ∈ Icc 0 1 ∧ pgf p a = a} (μ.real (⋃ n, A n)) ∧
    ∀ a ∈ Icc (0 : ℝ) 1, pgf p a ≤ a → μ.real (⋃ n, A n) ≤ a := by
  obtain ⟨q, hlim, hmem, hfixed, hbound⟩ := extinction_iterates_least_fixed_point hp hsum
  have eq_iterates := extinction_event_probability_eq_iterates μ p A hzero hrec
  have hμ : Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, A n))).comp
      (tendsto_measure_iUnion_atTop hmono)
  have heq : μ.real (⋃ n, A n) = q :=
    tendsto_nhds_unique (hμ.congr eq_iterates) hlim
  rw [heq]
  exact ⟨⟨⟨hmem,hfixed⟩, fun a ha => hbound a ha.1 ha.2.le⟩, hbound⟩


/-- Under the same separate recurrence, every bound satisfying f(a) ≤ a controls both
the probabilities at finite generations and the eventual extinction event. -/
theorem extinction_event_probability_le_of_pgf_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    (A : ℕ → Set Ω) (hmono : Monotone A) (hzero : μ.real (A 0) = 0)
    (hrec : ∀ n, μ.real (A (n+1)) = pgf p (μ.real (A n)))
    {a : ℝ} (ha : a ∈ Icc 0 1) (hle : pgf p a ≤ a) :
    (∀ n, μ.real (A n) ≤ a) ∧ μ.real (⋃ n, A n) ≤ a := by
  constructor
  · intro n
    rw [extinction_event_probability_eq_iterates μ p A hzero hrec]
    exact extinction_iterates_le_of_pgf_le hp hsum ha hle n
  · exact (extinction_probability_least_fixed_point μ hp hsum A hmono hzero hrec).2 a ha hle

/-- A two-point mass law supported on zero and a positive count. -/
noncomputable def zero_or_count_mass (r : ℝ) (m : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then r else if k = m then 1 - r else 0

theorem zero_or_count_mass_hasSum (r : ℝ) {m : ℕ} (hm : m ≠ 0) :
    HasSum (zero_or_count_mass r m) 1 := by
  have h : HasSum (zero_or_count_mass r m) (∑ k ∈ ({0, m} : Finset ℕ), zero_or_count_mass r m k) :=
    hasSum_sum_of_ne_finset_zero (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [zero_or_count_mass, hk.1, hk.2])
  rw [Finset.sum_insert (by simpa using Ne.symm hm), Finset.sum_singleton] at h
  simpa [zero_or_count_mass, hm] using h

theorem zero_or_count_mass_nonneg {r : ℝ} (hr : r ∈ Icc 0 1) (m k : ℕ) :
    0 ≤ zero_or_count_mass r m k := by
  unfold zero_or_count_mass
  split
  · exact hr.1
  · split
    · linarith [hr.2]
    · exact le_rfl

theorem pgf_zero_or_count_mass (r s : ℝ) {m : ℕ} (hm : m ≠ 0) :
    pgf (zero_or_count_mass r m) s = r + (1 - r) * s ^ m := by
  unfold pgf
  rw [tsum_eq_sum (s := ({0, m} : Finset ℕ)) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [zero_or_count_mass, hk.1, hk.2])]
  rw [Finset.sum_insert (by simpa using Ne.symm hm), Finset.sum_singleton]
  simp [zero_or_count_mass, hm]

/-- For the zero-or-two mass law with mass one third at zero, the roots on the
unit interval are exactly one half and one. -/
theorem zero_or_two_pgf_fixed_roots (s : ℝ) :
    pgf (zero_or_count_mass (1/3) 2) s = s ↔ s = 1/2 ∨ s = 1 := by
  rw [pgf_zero_or_count_mass (hm := by decide)]
  constructor
  · intro h
    have h' : (2*s-1)*(s-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h' | h'
    · left; linarith
    · right; linarith
  · rintro (hs | hs) <;> rw [hs] <;> norm_num

theorem zero_or_two_extinction_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (hmono : Monotone A) (hzero : μ.real (A 0) = 0)
    (hrec : ∀ n, μ.real (A (n+1)) =
      pgf (zero_or_count_mass (1/3) 2) (μ.real (A n))) :
    μ.real (⋃ n, A n) = 1/2 := by
  obtain ⟨hmin, hbound⟩ := extinction_probability_least_fixed_point μ
    (zero_or_count_mass_nonneg (by constructor <;> norm_num : (1/3:ℝ) ∈ Icc 0 1) 2)
    (zero_or_count_mass_hasSum (1/3) (m := 2) (by decide)) A hmono hzero hrec
  rcases (zero_or_two_pgf_fixed_roots _).mp hmin.1.2 with h | h
  · exact h
  · have hw := hbound (1/2) (by constructor <;> norm_num) (le_of_eq
      ((zero_or_two_pgf_fixed_roots _).mpr (Or.inl rfl)))
    linarith

/-- The cubic law of the exercise gives strict extinction bounds without solving
its fixed point equation, using the upper bound satisfying f(a) ≤ a and the second iterate. -/
theorem zero_or_three_extinction_bounds
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (hmono : Monotone A) (hzero : μ.real (A 0) = 0)
    (hrec : ∀ n, μ.real (A (n+1)) =
      pgf (zero_or_count_mass (1/5) 3) (μ.real (A n))) :
    1/5 < μ.real (⋃ n, A n) ∧ μ.real (⋃ n, A n) < 1/4 := by
  let p := zero_or_count_mass (1/5) 3
  have hp := zero_or_count_mass_nonneg (by constructor <;> norm_num : (1/5:ℝ) ∈ Icc 0 1) 3
  have hsum := zero_or_count_mass_hasSum (1/5) (m := 3) (by decide)
  obtain ⟨hmin, hupper⟩ := extinction_probability_least_fixed_point μ hp hsum A hmono hzero hrec
  have hA1 : μ.real (A 1) = 1/5 := by
    rw [show (1:ℕ) = 0+1 by rfl, hrec, hzero, pgf_zero_or_count_mass (hm := by decide)]
    norm_num
  have hA2 : μ.real (A 2) = 1/5 + 4/625 := by
    change μ.real (A (1+1)) = 1/5 + 4/625
    rw [hrec, hA1, pgf_zero_or_count_mass (hm := by decide)]
    norm_num
  have hpoint : pgf p (1/4) < 1/4 := by
    change pgf (zero_or_count_mass (1/5) 3) (1/4) < 1/4
    rw [pgf_zero_or_count_mass (hm := by decide)]
    norm_num
  have hqle := hupper (1/4) (by constructor <;> norm_num) hpoint.le
  refine ⟨?_, ?_⟩
  · have hA2le : μ.real (A 2) ≤ μ.real (⋃ n, A n) :=
      measureReal_mono (subset_iUnion A 2)
    linarith
  · calc
      μ.real (⋃ n, A n) = pgf p (μ.real (⋃ n, A n)) := hmin.1.2.symm
      _ ≤ pgf p (1/4) := (pgf_properties hp hsum).2.1 hmin.1.1
        (by constructor <;> norm_num) hqle
      _ < 1/4 := hpoint

end MathLibrary.Probability.BranchingProcesses
