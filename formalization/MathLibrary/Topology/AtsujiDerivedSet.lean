import MathLibrary.Topology.AtsujiSpace
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Atsuji spaces via the derived set and uniform isolation away from it
-/

open Set Filter Topology Metric TopologicalSpace
open MathLibrary.Topology.AtsujiSpace

namespace MathLibrary.Topology.AtsujiDerivedSet

variable {X : Type*} [MetricSpace X]

/-- Points at least ε away from every non-isolated point of X are uniformly
isolated relative to the entire ambient space. The universal condition on
non-isolated points is vacuous if the derived set is empty, as required by
the infinite-distance convention in that case. -/
def UniformlyIsolatedAway (X : Type*) [MetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ x y : X, (∀ z ∈ derivedSet (univ : Set X), ε ≤ dist x z) →
      x ≠ y → η ≤ dist x y

private theorem mem_nonisolated_iff (x : X) :
    x ∈ derivedSet (univ : Set X) ↔
      ∀ ε > 0, ∃ y : X, y ≠ x ∧ dist x y < ε := by
  rw [mem_derivedSet, accPt_iff_nhds]
  constructor
  · intro h ε hε
    obtain ⟨y, hy, hne⟩ := h (ball x ε) (ball_mem_nhds x hε)
    exact ⟨y, hne, by simpa only [dist_comm x y] using hy.1⟩
  · intro h U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, hne, hd⟩ := h ε hε
    exact ⟨y, ⟨hball (mem_ball.mpr (by rw [dist_comm]; exact hd)), mem_univ y⟩, hne⟩

private theorem limit_nonisolated {u v : ℕ → X} {x : X}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x))
    (hne : ∀ n, u n ≠ v n) : x ∈ derivedSet (univ : Set X) := by
  apply (mem_nonisolated_iff x).mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hv ε hε
  let k := max N M
  by_cases he : u k = x
  · refine ⟨v k, ?_, ?_⟩
    · intro hvx
      exact hne k (he.trans hvx.symm)
    · rw [dist_comm]
      exact hM k (le_max_right _ _)
  · refine ⟨u k, he, ?_⟩
    rw [dist_comm]
    exact hN k (le_max_left _ _)

private theorem compact_derived_of_pairs (h : ClosePairCompact X) :
    IsCompact (derivedSet (univ : Set X)) := by
  apply IsSeqCompact.isCompact
  intro u hu
  have hpick (n : ℕ) : ∃ y : X, y ≠ u n ∧ dist (u n) y < 1 / ((n : ℝ)+1) :=
    (mem_nonisolated_iff (u n)).mp (hu n) _ (by positivity)
  choose v hvne hvdist using hpick
  have hd : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hvdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, φ, hφ, hx, hy⟩ := h u v (fun n => (hvne n).symm) hd
  exact ⟨x, (isClosed_derivedSet _).mem_of_tendsto hx (Eventually.of_forall fun n => hu (φ n)),
    φ, hφ, hx⟩

private theorem isolation_of_pairs (h : ClosePairCompact X) : UniformlyIsolatedAway X := by
  intro ε hε
  by_contra! hbad
  have hpick (n : ℕ) : ∃ x y : X,
      (∀ z ∈ derivedSet (univ : Set X), ε ≤ dist x z) ∧
      x ≠ y ∧ dist x y < 1 / ((n : ℝ)+1) :=
    hbad _ (by positivity)
  choose u v haway hne hclose using hpick
  have hd : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hclose n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z, φ, hφ, hz, hv⟩ := h u v hne hd
  have hzmem := limit_nonisolated hz hv (fun n => hne (φ n))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
  exact (not_lt_of_ge (haway (φ N) z hzmem)) (hN N le_rfl)

private theorem pairs_of_compact_isolation
    (hc : IsCompact (derivedSet (univ : Set X))) (hi : UniformlyIsolatedAway X) :
    ClosePairCompact X := by
  intro u v hne hd
  have near (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ z ∈ derivedSet (univ : Set X), dist (u n) z < ε := by
    obtain ⟨η, hη, hisol⟩ := hi ε hε
    have hsmall : ∀ᶠ n in atTop, dist (u n) (v n) < η :=
      hd.eventually (gt_mem_nhds hη)
    filter_upwards [hsmall] with n hn
    by_contra! hbad
    exact (not_lt_of_ge (hisol (u n) (v n) hbad (hne n))) hn
  obtain ⟨n, z, hz, _⟩ := (near 1 zero_lt_one).exists
  have hDne : (derivedSet (univ : Set X)).Nonempty := ⟨z,hz⟩
  choose w hw hdist using fun n => hc.exists_infDist_eq_dist hDne (u n)
  have hlim : Tendsto (fun n => dist (w n) (u n)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (near ε hε)
    refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨p, hp, hdp⟩ := hN n hn
    have hle := infDist_le_dist_of_mem (x := u n) hp
    rw [hdist n] at hle
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm (w n)]
    exact hle.trans_lt hdp
  obtain ⟨x, hx, φ, hφ, ht⟩ := hc.tendsto_subseq hw
  have hu : Tendsto (u ∘ φ) atTop (𝓝 x) := ht.congr_dist (hlim.comp hφ.tendsto_atTop)
  exact ⟨x, φ, hφ, hu, hu.congr_dist (hd.comp hφ.tendsto_atTop)⟩

/-- Math Workspace anchor: h-8d8f5e1581d5abe6
An Atsuji space has a compact set of non-isolated points, and the remaining
points are uniformly isolated at every fixed positive distance from that set;
conversely these properties imply the Atsuji condition. -/
theorem atsuji_iff_compact_derived_isolation :
    Atsuji X ↔ IsCompact (derivedSet (univ : Set X)) ∧ UniformlyIsolatedAway X := by
  rw [atsuji_characterization.2]
  exact ⟨fun h => ⟨compact_derived_of_pairs h, isolation_of_pairs h⟩,
    fun ⟨hc, hi⟩ => pairs_of_compact_isolation hc hi⟩

end MathLibrary.Topology.AtsujiDerivedSet
