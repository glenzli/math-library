import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.PartitionOfUnity

/-! # Continuous weights with support in small balls on a compact carrier -/

open Metric Set

namespace MathLibrary.GeometricMeasureTheory

/-- Compactness and the finite open-cover partition of unity yield finitely
many actual ambient continuous tests with nearby centers. -/
theorem exists_compact_transport_continuous_weights {E : Type*} [MetricSpace E]
    [LocallyCompactSpace E] {s : Set E} (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (p : Fin n → s) (w : Fin n → C(E, ℝ)),
      (∀ i x, 0 ≤ w i x) ∧ (∀ x : s, ∑ i, w i (x : E) = 1) ∧
      ∀ (i) (x : s), w i (x : E) ≠ 0 → dist x (p i) ≤ ε := by
  classical
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun x : s => ball (x : E) ε)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hε⟩)
  let e := Fintype.equivFin ↥t
  let p : Fin (Fintype.card ↥t) → s := fun i => (e.symm i).val
  have hCover : s ⊆ ⋃ i, ball (p i : E) ε := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
    simpa only [p, Equiv.symm_apply_apply] using hxy
  obtain ⟨w, hSupport, hSum, hBound, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun _ => isOpen_ball) hs hCover
  refine ⟨_, p, w, fun i x => (hBound i x).1, ?_, ?_⟩
  · intro x
    simpa using hSum x.property
  · intro i x hx
    exact (hSupport i (subset_tsupport _ hx)).le

end MathLibrary.GeometricMeasureTheory
