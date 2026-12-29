import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! # Finite Borel quantization on a compact metric carrier -/

open Metric Set

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]

private theorem exists_measurable_ball_selector (centers : Finset K) (r : ℝ) :
    ∃ p : K → K, Measurable p ∧
      ∀ x, (∃ y ∈ centers, x ∈ ball y r) → p x ∈ centers ∧ x ∈ ball (p x) r := by
  classical
  induction centers using Finset.induction_on with
  | empty =>
      exact ⟨id, measurable_id, by simp⟩
  | @insert a centers ha ih =>
      obtain ⟨p, hp, hChoice⟩ := ih
      let q := (ball a r).piecewise (fun _ : K => a) p
      have hMeasurable : Measurable q :=
        measurable_const.piecewise isOpen_ball.measurableSet hp
      refine ⟨q, hMeasurable, fun x hx => ?_⟩
      by_cases hBall : x ∈ ball a r
      · have hq : q x = a := by simp [q, hBall]
        rw [hq]
        exact ⟨Finset.mem_insert_self _ _, hBall⟩
      · have hq : q x = p x := by simp [q, hBall]
        rw [hq]
        obtain ⟨y, hy, hxy⟩ := hx
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hBall hxy).elim
        · obtain ⟨hCenter, hWithin⟩ := hChoice x ⟨y, hy, hxy⟩
          exact ⟨Finset.mem_insert_of_mem hCenter, hWithin⟩

/-- A compact metric carrier has a finite Borel partition into fibers of
a measurable idempotent map. Each nonempty fiber contains its own
representative, with displacement at most half the prescribed diameter. -/
theorem exists_compact_transport_finite_quantization [CompactSpace K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : K → K, Measurable q ∧ (range q).Finite ∧ (∀ x, q (q x) = q x) ∧
      (∀ x, dist x (q x) ≤ ε / 2) ∧
      ∀ y : K, MeasurableSet (q ⁻¹' {y}) ∧ Metric.diam (q ⁻¹' {y}) ≤ ε := by
  classical
  have hRadius : 0 < ε / 2 := half_pos hε
  obtain ⟨centers, _, hFinite, hCover⟩ :=
    (isCompact_univ : IsCompact (univ : Set K)).finite_cover_balls hRadius
  obtain ⟨p, hp, hChoice⟩ := exists_measurable_ball_selector hFinite.toFinset (ε / 2)
  have hBall (x : K) : p x ∈ centers ∧ x ∈ ball (p x) (ε / 2) := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCover (mem_univ x))
    obtain ⟨hpy, hpx⟩ := hChoice x ⟨y, hFinite.mem_toFinset.mpr hy, hxy⟩
    exact ⟨hFinite.mem_toFinset.mp hpy, hpx⟩
  let q := centers.piecewise id p
  have hMeasurable : Measurable q :=
    measurable_id.piecewise hFinite.measurableSet hp
  have hCenter (x : K) : q x ∈ centers := by
    by_cases hx : x ∈ centers
    · simpa only [q, piecewise_eq_of_mem _ _ _ hx, id_eq] using hx
    · simpa only [q, piecewise_eq_of_notMem _ _ _ hx] using (hBall x).1
  have hRange : (range q).Finite := hFinite.subset (by
    rintro _ ⟨x, rfl⟩
    exact hCenter x)
  have hIdempotent (x : K) : q (q x) = q x :=
    piecewise_eq_of_mem centers id p (hCenter x)
  have hDisplacement (x : K) : dist x (q x) ≤ ε / 2 := by
    by_cases hx : x ∈ centers
    · simpa only [q, piecewise_eq_of_mem _ _ _ hx, id_eq, dist_self] using hRadius.le
    · simpa only [q, piecewise_eq_of_notMem _ _ _ hx] using (mem_ball.mp (hBall x).2).le
  refine ⟨q, hMeasurable, hRange, hIdempotent, hDisplacement, fun y => ?_⟩
  refine ⟨hMeasurable (measurableSet_singleton y), Metric.diam_le_of_forall_dist_le hε.le ?_⟩
  intro a ha b hb
  have hqa : q a = y := ha
  have hqb : q b = y := hb
  calc
    dist a b ≤ dist a y + dist y b := dist_triangle _ _ _
    _ = dist a (q a) + dist b (q b) := by rw [hqa, hqb, dist_comm y b]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hDisplacement a) (hDisplacement b)
    _ = ε := add_halves ε

end MathLibrary.GeometricMeasureTheory
