import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.Series
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

/-!
# Uniform convergence of real functions

Use an extended nonnegative supremum for errors before boundedness is known.
Once the functions are Darboux integrable, the errors have finite suprema.
-/

open Filter Finset Set
open scoped Topology BigOperators ENNReal

namespace MathLibrary.Analysis

/-- Uniform convergence on a nonempty set is equivalent to eventual strict
bounds on the supremum of the errors. An unbounded error has supremum infinity. -/
theorem tendstoUniformlyOn_iff_eventually_sup_error {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {E : Set ℝ} (_hE : E.Nonempty) :
    TendstoUniformlyOn F f atTop E ↔
      ∀ ε > (0 : ℝ≥0∞), ∀ᶠ n in atTop, (⨆ x : E, edist (F n x) (f x)) < ε := by
  rw [EMetric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    filter_upwards [h δ hδ] with n hn
    exact (iSup_le fun x ↦ (by simpa only [edist_comm] using (hn x x.2).le)).trans_lt hδε
  · intro h ε hε
    filter_upwards [h ε hε] with n hn x hx
    rw [edist_comm]
    exact (le_iSup (fun y : E ↦ edist (F n y) (f y)) ⟨x, hx⟩).trans_lt hn

private theorem darboux_lowerSum_error {f g : ℝ → ℝ} {a b δ : ℝ}
    (P : Darboux.Partition a b)
    (hf : BddBelow (f '' Icc a b))
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x + δ) :
    Darboux.lowerSum f P ≤ Darboux.lowerSum g P + δ * (b - a) := by
  unfold Darboux.lowerSum
  rw [← P.sum_width, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  rw [← add_mul]
  have hcell := P.closedCell_subset hJ
  have hbelow : BddBelow (f '' Darboux.closedCell J) := hf.mono (Set.image_mono hcell)
  have hne : (g '' Darboux.closedCell J).Nonempty :=
    (Set.nonempty_Icc.mpr (J.lower_le_upper 0)).image g
  have hInf : Darboux.cellInf f J - δ ≤ Darboux.cellInf g J := by
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hfx := Darboux.cellInf_le hbelow hx
    have hbound := hfg x (hcell hx)
    linarith only [hfx, hbound]
  exact mul_le_mul_of_nonneg_right (by linarith only [hInf]) (Darboux.width_nonneg J)

private theorem darboux_upperSum_error {f g : ℝ → ℝ} {a b δ : ℝ}
    (P : Darboux.Partition a b)
    (hg : BddAbove (g '' Icc a b))
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x + δ) :
    Darboux.upperSum f P ≤ Darboux.upperSum g P + δ * (b - a) := by
  unfold Darboux.upperSum
  rw [← P.sum_width, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  rw [← add_mul]
  have hcell := P.closedCell_subset hJ
  have habove : BddAbove (g '' Darboux.closedCell J) := hg.mono (Set.image_mono hcell)
  have hne : (f '' Darboux.closedCell J).Nonempty :=
    (Set.nonempty_Icc.mpr (J.lower_le_upper 0)).image f
  have hSup : Darboux.cellSup f J ≤ Darboux.cellSup g J + δ := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hgx := Darboux.le_cellSup habove hx
    have hbound := hfg x (hcell hx)
    linarith only [hgx, hbound]
  exact mul_le_mul_of_nonneg_right hSup (Darboux.width_nonneg J)

private theorem darboux_lowerIntegral_error {f g : ℝ → ℝ} {a b δ : ℝ}
    (hab : a ≤ b) (hf : BddBelow (f '' Icc a b)) (hg : Darboux.IntegrableOn g a b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x + δ) :
    Darboux.lowerIntegral f a b ≤ Darboux.lowerIntegral g a b + δ * (b - a) := by
  haveI : Nonempty (Darboux.Partition a b) := Darboux.Partition.nonempty_of_le hab
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨P, rfl⟩
  have hP := darboux_lowerSum_error P hf hfg
  have hG := (Darboux.integrals_between_sums P hg.2.1 hg.2.2.1).1
  linarith only [hP, hG]

/-- A uniform limit on a closed interval of Darboux integrable real functions
is Darboux integrable. The integral error is bounded by the interval length
times the exact supremum of the pointwise error. -/
theorem darboux_integral_uniform_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ n, Darboux.IntegrableOn (F n) a b)
    (hlim : TendstoUniformlyOn F f atTop (Icc a b)) :
    let error (n : ℕ) := sSup (Set.range (fun x : Icc a b ↦ |F n x - f x|))
    Darboux.IntegrableOn f a b ∧
      (∀ n, |Darboux.lowerIntegral (F n) a b - Darboux.lowerIntegral f a b| ≤ (b - a) * error n) ∧
      Tendsto (fun n ↦ Darboux.lowerIntegral (F n) a b) atTop (𝓝 (Darboux.lowerIntegral f a b)) := by
  intro error
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdpos : 0 < b - a + 1 := by linarith
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ x ∈ Icc a b, |F n x - f x| < δ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn x hx
    rw [abs_sub_comm, ← Real.dist_eq]
    exact hn x hx
  obtain ⟨n₀, hn₀⟩ := (hsmall 1 zero_lt_one).exists
  obtain ⟨lo, hlo⟩ := (hF n₀).2.1
  obtain ⟨hi, hhi⟩ := (hF n₀).2.2.1
  have hflo : BddBelow (f '' Icc a b) := by
    refine ⟨lo - 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact le_of_lt (by linarith only [hlo (mem_image_of_mem _ hx), (abs_lt.mp (hn₀ x hx)).2])
  have hfhi : BddAbove (f '' Icc a b) := by
    refine ⟨hi + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact le_of_lt (by linarith only [hhi (mem_image_of_mem _ hx), (abs_lt.mp (hn₀ x hx)).1])
  have hf : Darboux.IntegrableOn f a b := by
    apply (Darboux.integrableOn_iff_exists_partition hab hflo hfhi).mpr
    intro ε hε
    let δ := (ε / 4) / (b - a + 1)
    have hδ : 0 < δ := div_pos (by positivity) hdpos
    have hprod : δ * (b - a + 1) = ε / 4 := div_mul_cancel₀ _ hdpos.ne'
    have hεδ : δ * (b - a) < ε / 4 := by nlinarith only [hprod, hδ]
    obtain ⟨n, hn⟩ := (hsmall δ hδ).exists
    have hg := hF n
    obtain ⟨P, hP⟩ := (Darboux.integrableOn_iff_exists_partition hab hg.2.1 hg.2.2.1).mp
      hg (ε / 2) (by positivity)
    have hU := darboux_upperSum_error (f := f) (g := F n) (δ := δ) P hg.2.2.1
      (fun x hx ↦ by linarith only [(abs_lt.mp (hn x hx)).1])
    have hL := darboux_lowerSum_error (f := F n) (g := f) (δ := δ) P hg.2.1
      (fun x hx ↦ by linarith only [(abs_lt.mp (hn x hx)).2])
    exact ⟨P, by linarith only [hU, hL, hP, hεδ]⟩
  have herror_bounded (n : ℕ) :
      BddAbove (Set.range (fun x : Icc a b ↦ |F n x - f x|)) := by
    obtain ⟨fmin, hfmin⟩ := hflo
    obtain ⟨fmax, hfmax⟩ := hfhi
    obtain ⟨gmin, hgmin⟩ := (hF n).2.1
    obtain ⟨gmax, hgmax⟩ := (hF n).2.2.1
    refine ⟨max (gmax - fmin) (fmax - gmin), ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := x
    apply abs_le.mpr
    constructor
    · have hmax := le_max_right (gmax - fmin) (fmax - gmin)
      linarith only [hmax, hgmin (mem_image_of_mem _ hx), hfmax (mem_image_of_mem _ hx)]
    · have hmax := le_max_left (gmax - fmin) (fmax - gmin)
      linarith only [hmax, hgmax (mem_image_of_mem _ hx), hfmin (mem_image_of_mem _ hx)]
  have hpoint (n : ℕ) (x : ℝ) (hx : x ∈ Icc a b) : |F n x - f x| ≤ error n :=
    le_csSup (herror_bounded n) (mem_range_self (⟨x, hx⟩ : Icc a b))
  have herror (n : ℕ) :
      |Darboux.lowerIntegral (F n) a b - Darboux.lowerIntegral f a b| ≤ (b - a) * error n := by
    have h₁ := darboux_lowerIntegral_error (δ := error n) hab (hF n).2.1 hf
      (fun x hx ↦ by linarith only [(abs_le.mp (hpoint n x hx)).2])
    have h₂ := darboux_lowerIntegral_error (δ := error n) hab hflo (hF n)
      (fun x hx ↦ by linarith only [(abs_le.mp (hpoint n x hx)).1])
    rw [mul_comm]
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  refine ⟨hf, herror, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (b - a + 1)
  have hδ : 0 < δ := div_pos hε hdpos
  have hprod : δ * (b - a + 1) = ε := div_mul_cancel₀ _ hdpos.ne'
  have hε₀ : (b - a) * δ < ε := by nlinarith only [hprod, hδ]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall δ hδ)
  haveI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hδn : error n ≤ δ := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact (hN n hn x x.2).le
  rw [Real.dist_eq]
  exact ((herror n).trans (mul_le_mul_of_nonneg_left hδn hd)).trans_lt hε₀

/-- The functions `gₙ(x) = nx/(1+nx)`, with zero-based sequence indices. -/
noncomputable def saturating_ratio (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * x / (1 + ((n : ℝ) + 1) * x)

private theorem saturating_ratio_step (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |saturating_ratio (n + 1) x - saturating_ratio n x| ≤ 1 / ((n : ℝ) + 1) := by
  let t : ℝ := (n : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hfirst : 0 < 1 + t * x := by positivity
  have hsecond : 0 < 1 + (t + 1) * x := by positivity
  have hfactor : 1 ≤ 1 + (t + 1) * x := le_add_of_nonneg_right (by positivity)
  have hdiff : saturating_ratio (n + 1) x - saturating_ratio n x =
      x / ((1 + t * x) * (1 + (t + 1) * x)) := by
    unfold saturating_ratio
    push_cast
    change (t + 1) * x / (1 + (t + 1) * x) - t * x / (1 + t * x) = _
    field_simp
    ring
  rw [hdiff, abs_of_nonneg (by positivity), ← div_div]
  calc
    _ ≤ x / (1 + t * x) := div_le_self (by positivity) hfactor
    _ ≤ 1 / t := (div_le_div_iff₀ hfirst ht).mpr (by nlinarith only [hx, ht])

/-- Successive differences of the saturating ratios tend to zero uniformly
on the unit interval. Their values at the common point `1/(N+1)` for indices
`N` and `2N+1` still differ by `1/6`, so the sequence is not uniformly Cauchy. -/
theorem saturating_ratio_successive_errors :
    Tendsto (fun n ↦ sSup (Set.range (fun x : Icc (0 : ℝ) 1 ↦
      |saturating_ratio (n + 1) x - saturating_ratio n x|))) atTop (𝓝 0) ∧
      ¬ UniformCauchySeqOn saturating_ratio atTop (Icc (0 : ℝ) 1) := by
  let E := Icc (0 : ℝ) 1
  let error (n : ℕ) := sSup (Set.range (fun x : E ↦
    |saturating_ratio (n + 1) x - saturating_ratio n x|))
  haveI : Nonempty E := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hupper (n : ℕ) :
      (1 / ((n : ℝ) + 1)) ∈ upperBounds
        (Set.range (fun x : E ↦ |saturating_ratio (n + 1) x - saturating_ratio n x|)) := by
    rintro _ ⟨x, rfl⟩
    exact saturating_ratio_step n x.2.1
  have hup (n : ℕ) : error n ≤ 1 / ((n : ℝ) + 1) :=
    csSup_le (range_nonempty _) (hupper n)
  have hlow (n : ℕ) : 0 ≤ error n :=
    (abs_nonneg _).trans (le_csSup ⟨_, hupper n⟩ (mem_range_self (⟨0, le_rfl, zero_le_one⟩ : E)))
  constructor
  · exact squeeze_zero hlow hup
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  · intro hc
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc (1 / 7) (by norm_num)
    let t : ℝ := (N : ℝ) + 1
    let x := 1 / t
    have ht : 0 < t := by dsimp [t]; positivity
    have ht₁ : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hx : x ∈ E := ⟨by positivity, (div_le_one₀ ht).mpr ht₁⟩
    have htx : t * x = 1 := by dsimp [x]; field_simp
    have hg₁ : saturating_ratio N x = 1 / 2 := by
      change t * x / (1 + t * x) = _
      rw [htx]
      norm_num
    have hscale : (↑(2 * N + 1) : ℝ) + 1 = 2 * t := by dsimp [t]; push_cast; ring
    have hg₂ : saturating_ratio (2 * N + 1) x = 2 / 3 := by
      unfold saturating_ratio
      rw [hscale, mul_assoc, htx]
      norm_num
    have hnear := hN (2 * N + 1) (by omega) N le_rfl x hx
    rw [Real.dist_eq, hg₂, hg₁] at hnear
    norm_num at hnear

/-- Uniform convergence on the punctured interval commutes with its right
endpoint limit when every member of the sequence has a finite limit there. -/
theorem tendsto_right_limit_of_uniform_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {a : ℕ → ℝ}
    (hF : TendstoUniformlyOn F f atTop (Ioc (0 : ℝ) 1))
    (ha : ∀ n, Tendsto (F n) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (a n))) :
    ∃ A : ℝ, Tendsto a atTop (𝓝 A) ∧ Tendsto f (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 A) := by
  let E := Ioc (0 : ℝ) 1
  have hcl : (0 : ℝ) ∈ closure E := by
    dsimp [E]
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  haveI : NeBot (𝓝[E] (0 : ℝ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hac : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hF.uniformCauchySeqOn (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : Tendsto (fun x ↦ dist (F m x) (F n x)) (𝓝[E] (0 : ℝ)) (𝓝 (dist (a m) (a n))) :=
      (ha m).dist (ha n)
    have hevent : ∀ᶠ x in 𝓝[E] (0 : ℝ), x ∈ E := self_mem_nhdsWithin
    have hclose : ∀ᶠ x in 𝓝[E] (0 : ℝ), dist (F m x) (F n x) ≤ ε / 2 :=
      hevent.mono fun x hx ↦ (hN m hm n hn x hx).le
    exact (le_of_tendsto hd hclose).trans_lt (by linarith)
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hac
  refine ⟨A, hA, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  have hFn : ∀ᶠ n in atTop, ∀ x ∈ E, dist (f x) (F n x) < ε / 3 :=
    Metric.tendstoUniformlyOn_iff.mp hF _ hthird
  have hAn : ∀ᶠ n in atTop, dist (a n) A < ε / 3 := Metric.tendsto_nhds.mp hA _ hthird
  obtain ⟨n, hnF, hnA⟩ := (hFn.and hAn).exists
  filter_upwards [self_mem_nhdsWithin (s := E) (a := (0 : ℝ)),
    Metric.tendsto_nhds.mp (ha n) _ hthird] with x hx hxa
  have ht₁ := dist_triangle (f x) (F n x) A
  have ht₂ := dist_triangle (F n x) (a n) A
  linarith only [ht₁, ht₂, hxa, hnA, hnF x hx]

/-- Pointwise convergence alone does not commute with the right endpoint
limit. Each saturating ratio tends to zero at the endpoint, while their
pointwise limit on the punctured interval is one. -/
theorem saturating_ratio_endpoint_counterexample :
    (∀ n, Tendsto (saturating_ratio n) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 0)) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, Tendsto (fun n ↦ saturating_ratio n x) atTop (𝓝 1)) ∧
      Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 1) := by
  refine ⟨fun n ↦ ?_, fun x hx ↦ ?_, tendsto_const_nhds⟩
  · have hprod : Continuous fun x : ℝ ↦ ((n : ℝ) + 1) * x := continuous_const.mul continuous_id
    have hden : Continuous fun x : ℝ ↦ 1 + ((n : ℝ) + 1) * x := continuous_const.add hprod
    have hc : ContinuousAt (saturating_ratio n) 0 :=
      hprod.continuousAt.div hden.continuousAt (by simp)
    have hvalue : saturating_ratio n 0 = 0 := by simp [saturating_ratio]
    simpa only [ContinuousWithinAt, hvalue] using
      (hc.continuousWithinAt (s := Ioc (0 : ℝ) 1))
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * x))
    refine ⟨N, fun n hn ↦ ?_⟩
    let t : ℝ := (n : ℝ) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hxpos : 0 < x := hx.1
    have hden : 0 < 1 + t * x := by positivity
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbig : 1 / (ε * x) < t := by dsimp [t]; linarith
    have hεx : 0 < ε * x := mul_pos hε hx.1
    have hnear : 1 < t * (ε * x) := (div_lt_iff₀ hεx).mp hbig
    have hinv : 1 / (1 + t * x) < ε := (div_lt_iff₀ hden).mpr (by nlinarith only [hnear, hε])
    have hid : saturating_ratio n x - 1 = -(1 / (1 + t * x)) := by
      change t * x / (1 + t * x) - 1 = _
      field_simp
      ring
    rw [Real.dist_eq, hid, abs_neg, abs_of_pos (by positivity)]
    exact hinv

/-- The alternating power series converges uniformly on the unit interval
even though no summable sequence of pointwise majorants exists there. -/
theorem alternating_power_series_without_majorant :
    let b (x : ℝ) (k : ℕ) : ℝ := x ^ (k + 1) / ((k : ℝ) + 1)
    let u (k : ℕ) (x : ℝ) : ℝ := (-1 : ℝ) ^ k * b x k
    (∃ F : ℝ → ℝ, TendstoUniformlyOn (fun N x ↦ ∑ k ∈ range N, u k x) F atTop (Icc (0 : ℝ) 1)) ∧
      ¬ ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ Summable M ∧
        ∀ k x, x ∈ Icc (0 : ℝ) 1 → |u k x| ≤ M k := by
  intro b u
  have hrec : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbn {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (k : ℕ) : 0 ≤ b x k := by
    unfold b
    exact div_nonneg (pow_nonneg hx.1 _) (by positivity)
  have hbound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
      b x k ≤ 1 / ((k : ℝ) + 1) := by
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (by positivity)
  have hdec {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Antitone (b x) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hp : x ^ (k + 1 + 1) ≤ x ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2
      have hn : 0 < (k : ℝ) + 1 := by positivity
      have hden : (k : ℝ) + 1 ≤ (↑(k + 1) : ℝ) + 1 := by push_cast; linarith
      exact (div_le_div_of_nonneg_right hp (by positivity)).trans
        (div_le_div_of_nonneg_left (pow_nonneg hx.1 _) hn hden)
  have hlim (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :=
    alternating_series_signed_remainder (hbn hx) (hdec hx) (squeeze_zero (hbn hx) (hbound hx) hrec)
  constructor
  · classical
    let F (x : ℝ) := if hx : x ∈ Icc (0 : ℝ) 1 then Classical.choose (hlim x hx) else 0
    refine ⟨F, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    filter_upwards [hrec.eventually (gt_mem_nhds hε)] with N hN x hx
    have he := (Classical.choose_spec (hlim x hx)).2 N
    have hval : F x = Classical.choose (hlim x hx) := dif_pos hx
    have hsgn : 0 ≤ (-1 : ℝ) ^ N * (F x - ∑ k ∈ range N, u k x) := by
      simpa only [hval, u] using he.1
    have hm : (-1 : ℝ) ^ N * (F x - ∑ k ∈ range N, u k x) ≤ b x N := by
      simpa only [hval, u] using he.2
    rw [Real.dist_eq]
    calc
      |F x - ∑ k ∈ range N, u k x| =
          |(-1 : ℝ) ^ N * (F x - ∑ k ∈ range N, u k x)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = _ := abs_of_nonneg hsgn
      _ ≤ b x N := hm
      _ ≤ 1 / ((N : ℝ) + 1) := hbound hx N
      _ < ε := hN
  · rintro ⟨M, _, hM, hdom⟩
    have hup (k : ℕ) : (1 : ℝ) / ((k : ℝ) + 1) ≤ M k := by
      have hh := hdom k 1 (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
      have hbpos : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      simpa only [u, b, one_pow, abs_mul, abs_pow, abs_neg, abs_one, one_mul,
        abs_of_pos hbpos] using hh
    have hs := Summable.of_nonneg_of_le (g := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
      (fun k ↦ by positivity) hup hM
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hs))

end MathLibrary.Analysis
