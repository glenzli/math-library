import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

namespace MathLibrary.GeometricMeasureTheory

open Set Metric
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- A cover by a finite family of arbitrary nonempty sets whose diameters are
at most the given scale. Extended diameter detects unbounded pieces.

Math Workspace anchor: h-a519f3c7941ac03f
-/
def DiameterCover (r : ℝ) (E : Set X) {n : ℕ} (U : Fin n → Set X) : Prop :=
  E ⊆ ⋃ j, U j ∧ ∀ j, (U j).Nonempty ∧ ediam (U j) ≤ ENNReal.ofReal r

/-- The least size of a finite diameter cover whenever one exists.

Math Workspace anchor: h-a519f3c7941ac03f
-/
noncomputable def diameterCoveringNumber (r : ℝ) (E : Set X) : ℕ :=
  sInf {n | ∃ U : Fin n → Set X, DiameterCover r E U}

theorem diameterCover_iff {r : ℝ} (hr : 0 ≤ r) {E : Set X} {n : ℕ} {U : Fin n → Set X} :
    DiameterCover r E U ↔
      E ⊆ ⋃ j, U j ∧ ∀ j, (U j).Nonempty ∧ ∀ x ∈ U j, ∀ y ∈ U j, dist x y ≤ r := by
  simp only [DiameterCover, Metric.ediam_le_iff, edist_dist, ENNReal.ofReal_le_ofReal_iff hr]

theorem diameterCoveringNumber_le_of_cover {r : ℝ} {E : Set X} {n : ℕ}
    {U : Fin n → Set X} (hU : DiameterCover r E U) :
    diameterCoveringNumber r E ≤ n :=
  Nat.sInf_le ⟨U, hU⟩

theorem exists_diameterCover_of_totallyBounded {r : ℝ} (hr : 0 < r) {E : Set X}
    (hE : TotallyBounded E) :
    ∃ (n : ℕ) (U : Fin n → Set X), DiameterCover r E U := by
  classical
  obtain ⟨T, hT, hCover⟩ := Metric.totallyBounded_iff.1 hE (r / 2) (by positivity)
  letI : Fintype T := hT.fintype
  let e := (Fintype.equivFin T).symm
  let U (j : Fin (Fintype.card T)) := ball ((e j : T) : X) (r / 2)
  refine ⟨_, U, (diameterCover_iff hr.le).2 ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hCover hx)
    obtain ⟨hyT, hxy⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨e.symm ⟨y, hyT⟩, by simpa [U] using hxy⟩
  · intro j
    refine ⟨⟨_, mem_ball_self (by positivity)⟩, ?_⟩
    intro x hx y hy
    have hx' := Metric.mem_ball.1 hx
    have hy' := Metric.mem_ball.1 hy
    exact (dist_triangle_right x y (e j : X)).trans (by linarith)

/-- A totally bounded set admits a minimizing cover at every positive scale.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem exists_minimal_diameterCover {r : ℝ} (hr : 0 < r) {E : Set X} (hE : TotallyBounded E) :
    ∃ U : Fin (diameterCoveringNumber r E) → Set X, DiameterCover r E U := by
  obtain ⟨n, U, hU⟩ := exists_diameterCover_of_totallyBounded hr hE
  exact Nat.sInf_mem (s := {n | ∃ U : Fin n → Set X, DiameterCover r E U}) ⟨n, U, hU⟩

/-- A minimizing cover of a nonempty set requires at least one piece.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem diameterCoveringNumber_pos {r : ℝ} (hr : 0 < r) {E : Set X}
    (hE : TotallyBounded E) (hne : E.Nonempty) : 0 < diameterCoveringNumber r E := by
  apply Nat.zero_lt_of_ne_zero
  intro hZero
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hr hE
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, _⟩ := mem_iUnion.1 (hU.1 hx)
  haveI : IsEmpty (Fin (diameterCoveringNumber r E)) := by
    rw [hZero]
    infer_instance
  exact isEmptyElim j

theorem diameterCoveringNumber_mono_set {r : ℝ} (hr : 0 < r) {E F : Set X}
    (hEF : E ⊆ F) (hF : TotallyBounded F) :
    diameterCoveringNumber r E ≤ diameterCoveringNumber r F := by
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hr hF
  exact diameterCoveringNumber_le_of_cover (U := U) ⟨hEF.trans hU.1, hU.2⟩

/-- At larger diameter cutoffs one needs weakly fewer pieces.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem diameterCoveringNumber_antitone_scale {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    {E : Set X} (hE : TotallyBounded E) :
    diameterCoveringNumber t E ≤ diameterCoveringNumber r E := by
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hr hE
  exact diameterCoveringNumber_le_of_cover (U := U)
    ⟨hU.1, fun j => ⟨(hU.2 j).1, (hU.2 j).2.trans (ENNReal.ofReal_le_ofReal hrt)⟩⟩

/-- Singleton pieces furnish the point-cardinality bound for any finite set.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem diameterCoveringNumber_le_ncard {r : ℝ} {E : Set X} (hE : E.Finite) :
    diameterCoveringNumber r E ≤ E.ncard := by
  classical
  letI : Fintype E := hE.fintype
  let e := (Fintype.equivFin E).symm
  let U (j : Fin (Fintype.card E)) := ({(e j : X)} : Set X)
  have hCover : DiameterCover r E U := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact mem_iUnion.2 ⟨e.symm ⟨x, hx⟩, by simp [U]⟩
    · intro j
      simp [U]
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
    diameterCoveringNumber_le_of_cover hCover

/-- Taking the closure preserves the exact covering number at each positive
scale because finitely many closed cover pieces still cover the closure.

Math Workspace anchor: h-ee7f3b02257a3e42
-/
theorem diameterCoveringNumber_closure {r : ℝ} (hr : 0 < r) {E : Set X}
    (hE : TotallyBounded E) : diameterCoveringNumber r E = diameterCoveringNumber r (closure E) := by
  refine le_antisymm (diameterCoveringNumber_mono_set hr subset_closure hE.closure) ?_
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hr hE
  apply diameterCoveringNumber_le_of_cover (U := fun j => closure (U j))
  refine ⟨closure_minimal (hU.1.trans (iUnion_mono fun _ => subset_closure))
    (isClosed_iUnion_of_finite fun _ => isClosed_closure), ?_⟩
  intro j
  exact ⟨(hU.2 j).1.mono subset_closure, by simpa only [Metric.ediam_closure] using (hU.2 j).2⟩

end MathLibrary.GeometricMeasureTheory
