import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-! # Reinstating the endpoint phases of a finite double sweep -/

namespace MathLibrary.AsymptoticModelReduction

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Remove the phases at the two ends of a finite window. -/
def removeSweepEndpointPhases (U : Matrix n n ℂ) (entryPhase exitPhase : n → ℂ) : Matrix n n ℂ :=
  diagonal (fun i => star (exitPhase i)) * U * diagonal entryPhase

/-- The middle stage carries the ideal diagonal phase into the laboratory basis. -/
def sweepLaboratoryGap (minusEnter gap plusLeave : n → ℂ) : Matrix n n ℂ :=
  diagonal minusEnter * diagonal gap * diagonal (fun i => star (plusLeave i))

/-- The laboratory product has the first window on the right. -/
def sweepLaboratoryTransfer (Uminus Uplus : Matrix n n ℂ)
    (minusEnter gap plusLeave : n → ℂ) : Matrix n n ℂ :=
  Uminus * sweepLaboratoryGap minusEnter gap plusLeave * Uplus

/-- The physical middle stage is itself diagonal, with the specified phase entries. -/
theorem sweep_laboratory_gap_entries (minusEnter gap plusLeave : n → ℂ) :
    sweepLaboratoryGap minusEnter gap plusLeave =
      diagonal (fun i => minusEnter i * gap i * star (plusLeave i)) := by
  simp only [sweepLaboratoryGap, diagonal_mul_diagonal']

/-- Math Workspace anchor: h-514a7024e3f7bb21

Multiplying the laboratory product by the outer end phases recovers the ideal split. -/
theorem remove_sweep_outer_phases (Uminus Uplus : Matrix n n ℂ)
    (minusEnter minusLeave plusEnter plusLeave gap : n → ℂ) :
    removeSweepEndpointPhases (sweepLaboratoryTransfer Uminus Uplus minusEnter gap plusLeave)
        plusEnter minusLeave =
      removeSweepEndpointPhases Uminus minusEnter minusLeave * diagonal gap *
        removeSweepEndpointPhases Uplus plusEnter plusLeave := by
  simp only [removeSweepEndpointPhases, sweepLaboratoryTransfer, sweepLaboratoryGap, mul_assoc]

/-- At a specified input and output basis state, endpoint phases multiply only the amplitude. -/
theorem remove_sweep_endpoint_phase_entry (U : Matrix n n ℂ)
    (entryPhase exitPhase : n → ℂ) (i j : n) :
    removeSweepEndpointPhases U entryPhase exitPhase i j =
      star (exitPhase i) * U i j * entryPhase j := by
  rw [removeSweepEndpointPhases, mul_diagonal, diagonal_mul]

/-- Unit-modulus outer phases preserve the actual squared modulus at a fixed channel. -/
theorem remove_sweep_endpoint_phase_probability (U : Matrix n n ℂ) (entryPhase exitPhase : n → ℂ)
    (i j : n) (he : Complex.normSq (entryPhase j) = 1) (hl : Complex.normSq (exitPhase i) = 1) :
    Complex.normSq (removeSweepEndpointPhases U entryPhase exitPhase i j) = Complex.normSq (U i j) := by
  rw [remove_sweep_endpoint_phase_entry, Complex.normSq_mul, Complex.normSq_mul]
  have hstar : Complex.normSq (star (exitPhase i)) = 1 := (Complex.normSq_conj (exitPhase i)).trans hl
  rw [hstar, he, one_mul, mul_one]

/-- Math Workspace anchor: h-6950aafc27d5562b

The fixed-channel probability of the laboratory and phase-stripped products agrees. -/
theorem sweep_laboratory_probability (Uminus Uplus : Matrix n n ℂ)
    (minusEnter minusLeave plusEnter plusLeave gap : n → ℂ) (i j : n)
    (he : Complex.normSq (plusEnter j) = 1) (hl : Complex.normSq (minusLeave i) = 1) :
    Complex.normSq
        ((removeSweepEndpointPhases Uminus minusEnter minusLeave * diagonal gap *
          removeSweepEndpointPhases Uplus plusEnter plusLeave) i j) =
      Complex.normSq ((sweepLaboratoryTransfer Uminus Uplus minusEnter gap plusLeave) i j) := by
  rw [← remove_sweep_outer_phases]
  exact remove_sweep_endpoint_phase_probability _ _ _ i j he hl

end MathLibrary.AsymptoticModelReduction
