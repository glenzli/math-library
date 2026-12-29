import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UnitInterval

/-!
# Vanishing subspaces of continuous functions

Exercise 1.3 compares vanishing at the left endpoint with vanishing on an
initial interval of positive length.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- Continuous functions on the unit interval that vanish at zero.

Math Workspace anchor: h-61eed5b17f58bf60
-/
noncomputable def vanishingAtZero : Submodule ℝ C(unitInterval, ℝ) :=
  (ContinuousMap.evalCLM (R := ℝ) (M := ℝ) (0 : unitInterval)).ker

@[simp]
theorem mem_vanishingAtZero_iff (f : C(unitInterval, ℝ)) :
    f ∈ vanishingAtZero ↔ f 0 = 0 := Iff.rfl

/-- Continuous functions vanishing on some closed initial subinterval of positive length.

Math Workspace anchor: h-61eed5b17f58bf60
-/
noncomputable def vanishingNearZero : Submodule ℝ C(unitInterval, ℝ) where
  carrier := {f | ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : unitInterval, (t : ℝ) ≤ δ → f t = 0}
  zero_mem' := ⟨1, zero_lt_one, le_rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨δ, hδ, hδ₁, hf⟩ ⟨η, hη, _, hg⟩
    refine ⟨min δ η, lt_min hδ hη, (min_le_left δ η).trans hδ₁, fun t ht => ?_⟩
    simp only [ContinuousMap.add_apply, hf t (ht.trans (min_le_left δ η)),
      hg t (ht.trans (min_le_right δ η)), add_zero]
  smul_mem' := by
    rintro a f ⟨δ, hδ, hδ₁, hf⟩
    refine ⟨δ, hδ, hδ₁, fun t ht => ?_⟩
    simp only [ContinuousMap.smul_apply, hf t ht, smul_zero]

theorem vanishingNearZero_le_vanishingAtZero : vanishingNearZero ≤ vanishingAtZero := by
  rintro f ⟨δ, hδ, _, hf⟩
  exact (mem_vanishingAtZero_iff f).2 (hf 0 hδ.le)

theorem isClosed_vanishingAtZero : IsClosed (vanishingAtZero : Set C(unitInterval, ℝ)) :=
  (ContinuousMap.evalCLM (R := ℝ) (M := ℝ) (0 : unitInterval)).isClosed_ker

/-- The kernel of endpoint evaluation is complete in the supremum norm.

Math Workspace anchor: h-338be793a7fd5a04
-/
instance instCompleteSpaceVanishingAtZero : CompleteSpace vanishingAtZero :=
  isClosed_vanishingAtZero.isComplete.completeSpace_coe

private noncomputable def cutoffRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n := by
  unfold cutoffRadius
  positivity

private theorem cutoffRadius_le_one (n : ℕ) : cutoffRadius n ≤ 1 := by
  unfold cutoffRadius
  exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])

private noncomputable def cutoffPoint (n : ℕ) : C(unitInterval, unitInterval) :=
  ⟨fun t => ⟨min (t : ℝ) (cutoffRadius n), le_min t.property.1 (cutoffRadius_pos n).le,
      (min_le_left (t : ℝ) (cutoffRadius n)).trans t.property.2⟩,
    (continuous_subtype_val.min continuous_const).subtype_mk _⟩

/-- At index `n`, subtract the value of `f` at `min (t, 1 / (n + 1))`.

Math Workspace anchor: h-338be793a7fd5a04
-/
noncomputable def vanishingApproximation (f : C(unitInterval, ℝ)) (n : ℕ) :
    C(unitInterval, ℝ) :=
  f - f.comp (cutoffPoint n)

theorem vanishingApproximation_apply (f : C(unitInterval, ℝ)) (n : ℕ) (t : unitInterval) :
    vanishingApproximation f n t =
      f t - f ⟨min (t : ℝ) (1 / ((n : ℝ) + 1)),
        le_min t.property.1 (by positivity), (min_le_left _ _).trans t.property.2⟩ := rfl

theorem vanishingApproximation_mem (f : C(unitInterval, ℝ)) (n : ℕ) :
    vanishingApproximation f n ∈ vanishingNearZero := by
  refine ⟨cutoffRadius n, cutoffRadius_pos n, cutoffRadius_le_one n, fun t ht => ?_⟩
  have hpoint : cutoffPoint n t = t := Subtype.ext (min_eq_left ht)
  change f t - f (cutoffPoint n t) = 0
  rw [hpoint, sub_self]

/-- The approximation error is bounded by the largest absolute value
of the original function on the initial subinterval.

Math Workspace anchor: h-338be793a7fd5a04
-/
theorem vanishingApproximation_error_le (f : C(unitInterval, ℝ)) (n : ℕ) :
    ‖vanishingApproximation f n - f‖ ≤
      sSup ((fun t : unitInterval => |f t|) '' {t : unitInterval | (t : ℝ) ≤ cutoffRadius n}) := by
  let values := (fun t : unitInterval => |f t|) '' {t : unitInterval | (t : ℝ) ≤ cutoffRadius n}
  have hbounded : BddAbove values := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t
  have hnonneg : 0 ≤ sSup values :=
    (abs_nonneg (f 0)).trans (le_csSup hbounded ⟨0, (cutoffRadius_pos n).le, rfl⟩)
  change ‖vanishingApproximation f n - f‖ ≤ sSup values
  refine (ContinuousMap.norm_le _ hnonneg).2 fun t => ?_
  change |f t - f (cutoffPoint n t) - f t| ≤ sSup values
  rw [show f t - f (cutoffPoint n t) - f t = -f (cutoffPoint n t) by ring, abs_neg]
  refine le_csSup hbounded ⟨cutoffPoint n t, ?_, rfl⟩
  change min (t : ℝ) (cutoffRadius n) ≤ cutoffRadius n
  exact min_le_right _ _

/-- If the original function vanishes at zero, the approximations converge in norm.

Math Workspace anchor: h-338be793a7fd5a04
-/
theorem vanishingApproximation_tendsto {f : C(unitInterval, ℝ)} (hf : f ∈ vanishingAtZero) :
    Tendsto (vanishingApproximation f) atTop (𝓝 f) := by
  have hfzero := (mem_vanishingAtZero_iff f).1 hf
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hbound⟩ :=
    (Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := (0 : unitInterval))))
      (ε / 2) (by positivity)
  have hlim : Tendsto cutoffRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hradius : cutoffRadius n < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (cutoffRadius_pos n).le] using hN n hn
  have hsmall :
      sSup ((fun t : unitInterval => |f t|) '' {t : unitInterval | (t : ℝ) ≤ cutoffRadius n}) ≤
        ε / 2 := by
    apply csSup_le
    · exact ⟨|f 0|, ⟨0, (cutoffRadius_pos n).le, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      have htdist : dist t (0 : unitInterval) < δ := by
        change dist (t : ℝ) 0 < δ
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1] using ht.trans_lt hradius
      simpa only [Real.dist_eq, hfzero, sub_zero] using (hbound htdist).le
  rw [dist_eq_norm]
  exact (vanishingApproximation_error_le f n).trans_lt (hsmall.trans_lt (by linarith))

/-- The uniform limits are exactly the continuous functions that vanish at zero.

Math Workspace anchor: h-61eed5b17f58bf60
-/
theorem uniformLimit_of_vanishingNearZero_iff (f : unitInterval → ℝ) :
    (∃ g : ℕ → C(unitInterval, ℝ), (∀ n, g n ∈ vanishingNearZero) ∧
      TendstoUniformly (fun n t => g n t) f atTop) ↔ Continuous f ∧ f 0 = 0 := by
  constructor
  · rintro ⟨g, hg, hlim⟩
    refine ⟨hlim.continuous (Eventually.of_forall fun n => (g n).continuous).frequently, ?_⟩
    have heq : (fun n => g n (0 : unitInterval)) =ᶠ[atTop] fun _ : ℕ => (0 : ℝ) :=
      Eventually.of_forall fun n =>
        (mem_vanishingAtZero_iff (g n)).1 (vanishingNearZero_le_vanishingAtZero (hg n))
    exact tendsto_nhds_unique ((tendsto_congr' heq).mp (hlim.tendsto_at 0)) tendsto_const_nhds
  · rintro ⟨hcont, hzero⟩
    let g : C(unitInterval, ℝ) := ⟨f, hcont⟩
    exact ⟨vanishingApproximation g, vanishingApproximation_mem g,
      ContinuousMap.tendsto_iff_tendstoUniformly.mp
        (vanishingApproximation_tendsto ((mem_vanishingAtZero_iff g).2 hzero))⟩

/-- The closure of the subspace of functions vanishing near zero is the endpoint kernel.

Math Workspace anchor: h-338be793a7fd5a04
-/
theorem closure_vanishingNearZero :
    closure (vanishingNearZero : Set C(unitInterval, ℝ)) = (vanishingAtZero : Set C(unitInterval, ℝ)) := by
  apply le_antisymm (closure_minimal vanishingNearZero_le_vanishingAtZero isClosed_vanishingAtZero)
  intro f hf
  exact mem_closure_of_tendsto (vanishingApproximation_tendsto hf)
    (Eventually.of_forall (vanishingApproximation_mem f))

/-- The coordinate function witnesses the strict inclusion of the two subspaces.

Math Workspace anchor: h-338be793a7fd5a04
-/
theorem unitInterval_coordinate_vanishing :
    let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    f ∈ vanishingAtZero ∧ f ∉ vanishingNearZero := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rintro ⟨δ, hδ, hδ₁, hf⟩
  exact hδ.ne' (hf ⟨δ, hδ.le, hδ₁⟩ le_rfl)

/-- The smaller subspace is neither closed nor complete.

Math Workspace anchor: h-338be793a7fd5a04
-/
theorem vanishingNearZero_not_closed_and_not_complete :
    ¬ IsClosed (vanishingNearZero : Set C(unitInterval, ℝ)) ∧ ¬ CompleteSpace vanishingNearZero := by
  have hnotClosed : ¬ IsClosed (vanishingNearZero : Set C(unitInterval, ℝ)) := by
    intro hclosed
    have heq := closure_vanishingNearZero
    rw [hclosed.closure_eq] at heq
    have hf := unitInterval_coordinate_vanishing
    apply hf.2
    change _ ∈ (vanishingNearZero : Set C(unitInterval, ℝ))
    rw [heq]
    exact hf.1
  exact ⟨hnotClosed, fun hcomplete =>
    hnotClosed (completeSpace_coe_iff_isComplete.mp hcomplete).isClosed⟩

end MathLibrary.FunctionalAnalysis
