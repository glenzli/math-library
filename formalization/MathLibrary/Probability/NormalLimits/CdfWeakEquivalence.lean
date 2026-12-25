import MathLibrary.Probability.WeakConvergence.CdfLimits
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.Algebra.Module.Cardinality

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.WeakConvergence
open MathLibrary.Probability.ContinuousDistributions

private theorem dense_cdf_continuity (μ ν : Measure ℝ) :
    Dense {t | ContinuousAt (cdf μ) t ∧ ContinuousAt (cdf ν) t} := by
  have hCount := (monotone_cdf μ).countable_not_continuousAt.union
    (monotone_cdf ν).countable_not_continuousAt
  refine (hCount.dense_compl ℝ).mono ?_
  intro t ht
  simpa only [mem_compl_iff, mem_union, mem_setOf_eq, not_or, not_not] using ht

private theorem stieltjes_le_of_dense_eq {F G : StieltjesFunction ℝ}
    (hDense : Dense {t | F t = G t}) (t : ℝ) : F t ≤ G t := by
  by_contra! hLt
  have hε : 0 < F t - G t := sub_pos.mpr hLt
  obtain ⟨δ,hδ,hClose⟩ := Metric.continuousWithinAt_iff.mp (G.right_continuous t) _ hε
  obtain ⟨u,hu,hInterval⟩ := hDense.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_add_of_pos_right t hδ))
  have hdist : dist u t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hInterval.1)]
    linarith [hInterval.2]
  have hClose' := hClose (show u ∈ Ici t from hInterval.1.le) hdist
  rw [Real.dist_eq] at hClose'
  have hMono : F t ≤ F u := F.mono hInterval.1.le
  change F u = G u at hu
  linarith [(abs_lt.mp hClose').2]

private theorem stieltjes_eq_of_dense_eq {F G : StieltjesFunction ℝ}
    (hDense : Dense {t | F t = G t}) : F = G := by
  have hSymm : Dense {t | G t = F t} := by
    simpa only [eq_comm] using hDense
  ext t
  exact le_antisymm (stieltjes_le_of_dense_eq hDense t) (stieltjes_le_of_dense_eq hSymm t)

private theorem tight_of_cdfConverges {laws : ℕ → ProbabilityMeasure ℝ} {law : ProbabilityMeasure ℝ}
    (h : CdfConverges laws atTop law) : IsTightMeasureSet (range fun n => (laws n : Measure ℝ)) := by
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases hTop : ε = ∞
  · simp [hTop]
  let δ := ε.toReal / 8
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let F := cdf (law : Measure ℝ)
  obtain ⟨a₀,ha₀⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot (law : Measure ℝ)).eventually (Iio_mem_nhds hδ))
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (law : Measure ℝ)).eventually
      (Ioi_mem_nhds (show (1 : ℝ)-δ < 1 by linarith)))
  have hDense := dense_cdf_continuity (law : Measure ℝ) (law : Measure ℝ)
  obtain ⟨a,hac,hLeft⟩ := hDense.exists_mem_open isOpen_Iio
    (nonempty_Iio : (Iio (min a₀ 0)).Nonempty)
  obtain ⟨b,hbc,hRight⟩ := hDense.exists_mem_open isOpen_Ioi
    (nonempty_Ioi : (Ioi (max b₀ 0)).Nonempty)
  have hab : a ≤ b := (hLeft.trans_le (min_le_right _ _)).le.trans
    ((le_max_right b₀ 0).trans hRight.le)
  have ha : F a < δ := ha₀ a (hLeft.le.trans (min_le_left _ _))
  have hb : 1-δ < F b := hb₀ b ((le_max_left _ _).trans hRight.le)
  have hInterval : Tendsto (fun n => (laws n : Measure ℝ).real (Ioc a b)) atTop
      (𝓝 ((law : Measure ℝ).real (Ioc a b))) := by
    simp_rw [cdf_real_Ioc _ hab]
    exact (h b hbc.1).sub (h a hac.1)
  have hBig : 1 - ε.toReal/2 < (law : Measure ℝ).real (Ioc a b) := by
    rw [cdf_real_Ioc _ hab]
    change 1-ε.toReal/2 < F b-F a
    dsimp [δ] at ha hb
    linarith
  have hEventually : ∀ᶠ n in atTop,
      (laws n : Measure ℝ) ((Ioc a b)ᶜ) ≤ ENNReal.ofReal (ε.toReal/2) := by
    filter_upwards [hInterval.eventually (Ioi_mem_nhds hBig)] with n hn
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    change (laws n : Measure ℝ).real (Ioc a b)ᶜ ≤ ε.toReal/2
    rw [measureReal_compl measurableSet_Ioc, probReal_univ]
    have hn' : 1-ε.toReal/2 < (laws n : Measure ℝ).real (Ioc a b) := hn
    linarith
  filter_upwards [eventually_ge_atTop (|a|+|b|)] with r hr
  have hSet : {x : ℝ | r < ‖x‖} ⊆ (Ioc a b)ᶜ := by
    intro x hx hIn
    change r < ‖x‖ at hx
    rw [Real.norm_eq_abs] at hx
    have hxA : -r ≤ x := by linarith [neg_abs_le a, abs_nonneg b, hIn.1]
    have hxB : x ≤ r := by linarith [le_abs_self b, abs_nonneg a, hIn.2]
    exact not_lt_of_ge (abs_le.mpr ⟨hxA,hxB⟩) hx
  have hEventually' : ∀ᶠ n in atTop,
      (laws n : Measure ℝ) {x : ℝ | r < ‖x‖} ≤ ENNReal.ofReal (ε.toReal/2) :=
    hEventually.mono fun n hn => (measure_mono hSet).trans hn
  calc
    _ ≤ ENNReal.ofReal (ε.toReal/2) := limsup_le_of_le (h := hEventually')
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ε := ENNReal.ofReal_toReal hTop

/-- On the real line, convergence at the limit CDF's continuity points gives weak convergence.
The threshold estimates imply tightness; a subsequential limit agrees on the common dense set of
continuity points, and right continuity identifies both CDFs everywhere. -/
theorem weak_of_cdfConverges {laws : ℕ → ProbabilityMeasure ℝ} {law : ProbabilityMeasure ℝ}
    (h : CdfConverges laws atTop law) : Tendsto laws atTop (𝓝 law) := by
  have hTight := tight_of_cdfConverges h
  have hTight' : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range laws} := by
    convert hTight using 1
    ext μ
    constructor
    · rintro ⟨ν,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨laws n,mem_range_self n,rfl⟩
  have hCompact := isCompact_closure_of_isTightMeasureSet hTight'
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ν,_,k,hk,hν⟩ := hCompact.tendsto_subseq (x := laws ∘ ns)
    (fun n => subset_closure (mem_range_self (ns n)))
  have hCDF := cdfConverges_of_weak hν
  have hd := dense_cdf_continuity (ν : Measure ℝ) (law : Measure ℝ)
  have hEq : cdf (ν : Measure ℝ) = cdf (law : Measure ℝ) := by
    apply stieltjes_eq_of_dense_eq
    apply hd.mono
    intro t ht
    exact tendsto_nhds_unique (hCDF t ht.1) ((h t ht.2).comp (hns.comp hk.tendsto_atTop))
  have he : ν = law := ProbabilityMeasure.toMeasure_injective ((Measure.cdf_eq_iff _ _).mp hEq)
  exact ⟨k, he ▸ hν⟩

end MathLibrary.Probability.NormalLimits
