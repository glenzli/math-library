import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- Spatial monotonicity turns pointwise convergence to a continuous limit on a
closed interval into uniform convergence. The approximating functions may jump.

Math Workspace anchor: h-6242784e2f20931d
-/
theorem tendstoUniformlyOn_Icc_of_monotoneOn_of_pointwise
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hMono : ∀ n, MonotoneOn (F n) (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hPoint : ∀ x ∈ Icc a b, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hLimit⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
      (ε / 2) (by linarith)
  obtain ⟨centers, hCenters, hCover⟩ := (isCompact_Icc : IsCompact (Icc a b)).elim_nhds_subcover
    (fun c => Metric.ball c (δ / 2)) (fun _ _ => Metric.ball_mem_nhds _ (by linarith))
  let left (c : ℝ) := max a (c - δ / 2)
  let right (c : ℝ) := min b (c + δ / 2)
  have hEnds (c : ℝ) (hc : c ∈ Icc a b) : left c ∈ Icc a b ∧ right c ∈ Icc a b := by
    exact ⟨⟨le_max_left _ _, max_le (hc.1.trans hc.2) (by linarith [hc.2])⟩,
      ⟨le_min (hc.1.trans hc.2) (by linarith [hc.1]), min_le_left _ _⟩⟩
  have hEventually : ∀ᶠ n in atTop, ∀ c ∈ centers,
      dist (F n (left c)) (f (left c)) < ε / 2 ∧ dist (F n (right c)) (f (right c)) < ε / 2 := by
    apply centers.eventually_all.mpr
    intro c hc
    have h := hEnds c (hCenters c hc)
    exact (Metric.tendsto_nhds.mp (hPoint (left c) h.1) _ (by linarith)).and
      (Metric.tendsto_nhds.mp (hPoint (right c) h.2) _ (by linarith))
  filter_upwards [hEventually] with n hn x hx
  obtain ⟨c, hc, hNear⟩ := mem_iUnion₂.mp (hCover hx)
  have hEndsC := hEnds c (hCenters c hc)
  change dist x c < δ / 2 at hNear
  rw [Real.dist_eq, abs_lt] at hNear
  have hLeft : left c ≤ x := max_le hx.1 (by linarith [hNear.1])
  have hRight : x ≤ right c := le_min hx.2 (by linarith [hNear.2])
  have hNearL : dist x (left c) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hLeft)]
    have hLow : c - δ / 2 ≤ left c := le_max_right _ _
    linarith [hNear.2]
  have hNearR : dist x (right c) < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hRight)]
    have hHigh : right c ≤ c + δ / 2 := min_le_right _ _
    linarith [hNear.1]
  have hFL := hLimit x hx (left c) hEndsC.1 hNearL
  have hFR := hLimit x hx (right c) hEndsC.2 hNearR
  obtain ⟨hNL, hNR⟩ := hn c hc
  have hML := hMono n hEndsC.1 hx hLeft
  have hMR := hMono n hx hEndsC.2 hRight
  rw [Real.dist_eq, abs_lt] at hFL hFR hNL hNR ⊢
  constructor
  · linarith [hFR.1, hNR.2]
  · linarith [hFL.2, hNL.1]

/-- Pólya's criterion from the common probability bounds and the two tails of
 the continuous limit. Pointwise convergence then controls both tails uniformly.

Math Workspace anchor: h-6f998efe9ff4221f
-/
theorem tendstoUniformly_of_monotone_unitInterval_of_tails
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hMono : ∀ n, Monotone (F n)) (hRange : ∀ n x, F n x ∈ Icc (0 : ℝ) 1)
    (hfMono : Monotone f) (hfRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hf : Continuous f)
    (hBot : Tendsto f atBot (𝓝 0)) (hTop : Tendsto f atTop (𝓝 1))
    (hPoint : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    TendstoUniformly F f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨a, ha, ha0⟩ := ((hBot.eventually (eventually_lt_nhds (show 0 < ε / 2 by linarith))).and
    (eventually_le_atBot (0 : ℝ))).exists
  obtain ⟨b, hb, hb0⟩ := ((hTop.eventually (eventually_gt_nhds (show 1 - ε / 2 < 1 by linarith))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hFa : f a < ε := ha.trans (by linarith)
  have hFb : 1 - ε < f b := lt_trans (by linarith) hb
  have hLeft : ∀ᶠ n in atTop, F n a < ε := (hPoint a).eventually (eventually_lt_nhds hFa)
  have hRight : ∀ᶠ n in atTop, 1 - ε < F n b := (hPoint b).eventually (eventually_gt_nhds hFb)
  have hMiddle : TendstoUniformlyOn F f atTop (Icc a b) :=
    tendstoUniformlyOn_Icc_of_monotoneOn_of_pointwise (fun n => (hMono n).monotoneOn _)
      hf.continuousOn (fun x _ => hPoint x)
  filter_upwards [hLeft, hRight, Metric.tendstoUniformlyOn_iff.mp hMiddle ε hε]
    with n hNa hNb hNear x
  by_cases hxa : x < a
  · have hfx := (hfMono hxa.le).trans_lt hFa
    have hnx := (hMono n hxa.le).trans_lt hNa
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hfRange x).1, (hRange n x).1]
  · by_cases hbx : b < x
    · have hfx := hFb.trans_le (hfMono hbx.le)
      have hnx := hNb.trans_le (hMono n hbx.le)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(hfRange x).2, (hRange n x).2]
    · exact hNear x ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩

/-- In the probability-range setting Pólya's criterion controls the actual real
supremum of the absolute error.

Math Workspace anchor: h-6f998efe9ff4221f
-/
theorem tendsto_sSup_abs_sub_of_monotone_unitInterval_of_tails
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hMono : ∀ n, Monotone (F n)) (hRange : ∀ n x, F n x ∈ Icc (0 : ℝ) 1)
    (hfMono : Monotone f) (hfRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hf : Continuous f)
    (hBot : Tendsto f atBot (𝓝 0)) (hTop : Tendsto f atTop (𝓝 1))
    (hPoint : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => sSup (range fun x => |F n x - f x|)) atTop (𝓝 0) := by
  have hUni := tendstoUniformly_of_monotone_unitInterval_of_tails
    hMono hRange hfMono hfRange hf hBot hTop hPoint
  have hBdd (n : ℕ) : BddAbove (range fun x => |F n x - f x|) := by
    refine ⟨1, ?_⟩
    rintro y ⟨x, rfl⟩
    rw [abs_le]
    constructor <;> linarith [(hRange n x).1, (hRange n x).2, (hfRange x).1, (hfRange x).2]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hUni (ε / 2) (by linarith)] with n hn
  have hNonneg : 0 ≤ sSup (range fun x => |F n x - f x|) :=
    (abs_nonneg (F n 0 - f 0)).trans (le_csSup (hBdd n) ⟨0, rfl⟩)
  have hLe : sSup (range fun x => |F n x - f x|) ≤ ε / 2 := by
    apply csSup_le (range_nonempty _)
    rintro y ⟨x, rfl⟩
    have h := hn x
    rw [dist_comm, Real.dist_eq] at h
    exact h.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
  exact hLe.trans_lt (by linarith)

end MathLibrary.Analysis
