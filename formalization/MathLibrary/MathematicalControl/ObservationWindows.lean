import MathLibrary.MathematicalControl.NullControllability
import MathLibrary.MathematicalControl.ObservabilityExamples
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MathLibrary.MathematicalControl

open Matrix
open scoped BigOperators

noncomputable section

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)

/-- Restarting the unforced dynamics at time d gives the same output at every subsequent time.
Math Workspace anchor: h-f5dbdaf09d19ac92 -/
theorem outputAt_time_shift (x : Fin n → ℝ) (d k : ℕ) :
    outputAt A C x (d + k) = outputAt A C (A ^ d *ᵥ x) k := by
  simp only [outputAt_eq_power, Matrix.mulVec_mulVec]
  rw [Nat.add_comm d k, pow_add]

private theorem exists_next_output_map (m : ℕ)
    (h : ∀ x y, observationRecord A C x m = observationRecord A C y m →
      outputAt A C x m = outputAt A C y m) :
    ∃ D : (Fin m × Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ),
      ∀ x, D (observationRecord A C x m) = outputAt A C x m := by
  let O := observationLinearMap A C m
  let F := (C * A ^ m).mulVecLin
  have hker : LinearMap.ker O ≤ LinearMap.ker F := by
    intro x hx
    change O x = 0 at hx
    change F x = 0
    have hrecord : observationRecord A C x m = observationRecord A C 0 m := by
      rw [observationRecord_eq_linearMap, observationRecord_eq_linearMap]
      change O x = O 0
      rw [hx, map_zero]
    simpa [F, outputAt_eq_power] using h x 0 hrecord
  let L : LinearMap.range O →ₗ[ℝ] (Fin p → ℝ) :=
    ((LinearMap.ker O).liftQ F hker).comp O.quotKerEquivRange.symm.toLinearMap
  obtain ⟨D, hD⟩ := L.exists_extend
  refine ⟨D, fun x => ?_⟩
  let w : LinearMap.range O := ⟨O x, ⟨x, rfl⟩⟩
  calc
    D (observationRecord A C x m) = D (O x) := by rw [observationRecord_eq_linearMap]
    _ = L w := DFunLike.congr_fun hD w
    _ = F x := by
      change (LinearMap.ker O).liftQ F hker (O.quotKerEquivRange.symm w) = F x
      simp [w]
    _ = outputAt A C x m := by simp [F, outputAt_eq_power]

/-- The next reading is determined by the record exactly when fixed output recurrence blocks
recover it at every time along every trajectory.
Math Workspace anchor: h-f5dbdaf09d19ac92 -/
theorem output_recurrence_iff_next_determined (m : ℕ) :
    (∀ x y, observationRecord A C x m = observationRecord A C y m →
      outputAt A C x m = outputAt A C y m) ↔
    ∃ B : Fin m → Matrix (Fin p) (Fin p) ℝ, ∀ x (k : ℕ),
      outputAt A C x (k + m) = ∑ j : Fin m, B j *ᵥ outputAt A C x (k + (j : ℕ)) := by
  constructor
  · intro h
    obtain ⟨D, hD⟩ := exists_next_output_map A C m h
    let M := LinearMap.toMatrix' D
    let B : Fin m → Matrix (Fin p) (Fin p) ℝ := fun j => Matrix.of fun i l => M i (j, l)
    have hblock (v : Fin m × Fin p → ℝ) :
        M *ᵥ v = ∑ j : Fin m, B j *ᵥ (fun i => v (j, i)) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, B, Matrix.of_apply]
    have hzero (x : Fin n → ℝ) :
        outputAt A C x m = ∑ j : Fin m, B j *ᵥ outputAt A C x j := by
      calc
        outputAt A C x m = D (observationRecord A C x m) := (hD x).symm
        _ = M *ᵥ observationRecord A C x m := (LinearMap.toMatrix'_mulVec D _).symm
        _ = _ := hblock (observationRecord A C x m)
    refine ⟨B, fun x k => ?_⟩
    simpa only [← outputAt_time_shift] using hzero (A ^ k *ᵥ x)
  · rintro ⟨B, hB⟩ x y h
    have hrecord (j : Fin m) : outputAt A C x j = outputAt A C y j := by
      funext i
      exact congrFun h (j, i)
    calc
      outputAt A C x m = ∑ j : Fin m, B j *ᵥ outputAt A C x j := by simpa using hB x 0
      _ = ∑ j : Fin m, B j *ᵥ outputAt A C y j :=
        Finset.sum_congr rfl (fun j _ => congrArg (fun y => B j *ᵥ y) (hrecord j))
      _ = outputAt A C y m := by simpa using (hB y 0).symm

/-- The m output vectors read beginning at time d.
Math Workspace anchor: h-d0cd8158f863987e -/
def delayedObservationRecord (x : Fin n → ℝ) (d m : ℕ) : Fin m × Fin p → ℝ :=
  fun row => outputAt A C x (d + row.1) row.2

/-- The delayed record is the ordinary record of the state reached at the delay.
Math Workspace anchor: h-d0cd8158f863987e -/
theorem delayedObservationRecord_eq_shift (x : Fin n → ℝ) (d m : ℕ) :
    delayedObservationRecord A C x d m = observationRecord A C (A ^ d *ᵥ x) m := by
  funext row
  exact congrFun (outputAt_time_shift A C x d row.1) row.2

/-- The delayed record matrix is the usual observation matrix times the delay power of A.
Math Workspace anchor: h-d0cd8158f863987e -/
theorem delayedObservationRecord_eq_matrix (x : Fin n → ℝ) (d m : ℕ) :
    delayedObservationRecord A C x d m = (observationMatrix A C m * A ^ d) *ᵥ x := by
  rw [delayedObservationRecord_eq_shift, observationRecord_eq_mulVec, Matrix.mulVec_mulVec]

/-- Two delayed records are equal precisely for state differences in the delayed matrix kernel.
Math Workspace anchor: h-d0cd8158f863987e -/
theorem delayedObservationRecord_eq_iff_sub_mem_kernel (x y : Fin n → ℝ) (d m : ℕ) :
    delayedObservationRecord A C x d m = delayedObservationRecord A C y d m ↔
      x - y ∈ LinearMap.ker (observationMatrix A C m * A ^ d).mulVecLin := by
  rw [delayedObservationRecord_eq_matrix, delayedObservationRecord_eq_matrix]
  change _ ↔ (observationMatrix A C m * A ^ d) *ᵥ (x - y) = 0
  rw [Matrix.mulVec_sub, sub_eq_zero]

/-- A positive delay preserves identification exactly for invertible state evolution and an
identifying ordinary record of the same length.
Math Workspace anchor: h-d0cd8158f863987e -/
theorem delayedObservationRecord_injective_iff (d m : ℕ) (hd : 0 < d) :
    Function.Injective (fun x => delayedObservationRecord A C x d m) ↔
      IsUnit A ∧ observableWithin A C m := by
  constructor
  · intro h
    have hpow : Function.Injective (fun x => A ^ d *ᵥ x) := by
      intro x y hxy
      apply h
      simp only [delayedObservationRecord_eq_shift, hxy]
    have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (by
      intro x y hxy
      apply hpow
      have hp : A ^ (d - 1) * A = A ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hd)]
      rw [← hp]
      simp only [← Matrix.mulVec_mulVec, hxy])
    refine ⟨hu, ?_⟩
    have hsurj : Function.Surjective (fun x => A ^ d *ᵥ x) :=
      Matrix.mulVec_surjective_iff_isUnit.mpr (hu.pow d)
    intro x y heq
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    have huv : delayedObservationRecord A C u d m = delayedObservationRecord A C v d m := by
      simpa only [delayedObservationRecord_eq_shift] using heq
    rw [h huv]
  · rintro ⟨hu, hobs⟩ x y heq
    have hxy : observationRecord A C (A ^ d *ᵥ x) m =
        observationRecord A C (A ^ d *ᵥ y) m := by
      simpa only [delayedObservationRecord_eq_shift] using heq
    exact Matrix.mulVec_injective_iff_isUnit.mpr (hu.pow d) (hobs hxy)

/-- The example's two initial states coalesce at (1, 0) after the first update.
Math Workspace anchor: h-d0cd8158f863987e -/
theorem delayed_example_first_update :
    nullReachabilityExampleA *ᵥ ![1, 0] = ![1, 0] ∧
    nullReachabilityExampleA *ᵥ ![0, 1] = ![1, 0] := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [nullReachabilityExampleA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The example's first readings differ, and the readings from time one onward agree.
Math Workspace anchor: h-d0cd8158f863987e -/
theorem delayed_example_outputs :
    outputAt nullReachabilityExampleA firstCoordinateOutput ![1, 0] 0 = ![1] ∧
    outputAt nullReachabilityExampleA firstCoordinateOutput ![0, 1] 0 = ![0] ∧
    ∀ k, outputAt nullReachabilityExampleA firstCoordinateOutput ![1, 0] (1 + k) =
      outputAt nullReachabilityExampleA firstCoordinateOutput ![0, 1] (1 + k) := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · ext i
    fin_cases i
    norm_num [outputAt_eq_power, firstCoordinateOutput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i
    norm_num [outputAt_eq_power, firstCoordinateOutput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [outputAt_time_shift, outputAt_time_shift, pow_one, delayed_example_first_update.1,
      delayed_example_first_update.2]

end

end MathLibrary.MathematicalControl
