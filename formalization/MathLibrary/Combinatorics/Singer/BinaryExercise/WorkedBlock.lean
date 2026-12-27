import MathLibrary.Combinatorics.DifferenceSets.Development
import MathLibrary.Combinatorics.Singer.BinaryExample.Cubic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two

/-!
# Binary Singer exercise

Compute the three specified powers and their traces in the cubic quotient.
Identify the unique member of the actual Singer development through 6 and 0.
-/

namespace MathLibrary.Combinatorics.Singer.BinaryExercise

open BinaryExample DifferenceSets
open scoped Pointwise

theorem theta_fifth : theta ^ 5 = theta ^ 2 + theta + 1 := by
  calc
    theta ^ 5 = theta ^ 4 * theta := pow_succ theta 4
    _ = theta ^ 3 + theta ^ 2 := by rw [theta_fourth, add_mul, ← pow_succ, ← pow_two]
    _ = theta ^ 2 + theta + 1 := by
      rw [theta_cube]
      ac_rfl

theorem theta_sixth : theta ^ 6 = theta ^ 2 + 1 := by
  letI : CharP BinaryCubic 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) BinaryCubic).injective 2
  calc
    theta ^ 6 = theta ^ 5 * theta := pow_succ theta 5
    _ = theta ^ 3 + theta ^ 2 + theta := by
      rw [theta_fifth, add_mul, add_mul, one_mul, ← pow_succ, ← pow_two]
    _ = theta ^ 2 + 1 := by
      rw [theta_cube]
      calc
        theta + 1 + theta ^ 2 + theta = (theta + theta) + (theta ^ 2 + 1) := by ac_rfl
        _ = theta ^ 2 + 1 := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- The trace of the embedded unit is the extension degree reduced modulo two. -/
theorem trace_unit_one : Algebra.trace (ZMod 2) BinaryCubic 1 = 1 := by
  calc
    Algebra.trace (ZMod 2) BinaryCubic 1 =
        Algebra.trace (ZMod 2) BinaryCubic (algebraMap (ZMod 2) BinaryCubic 1) :=
      congrArg (Algebra.trace (ZMod 2) BinaryCubic) (map_one (algebraMap (ZMod 2) BinaryCubic)).symm
    _ = 1 := by
      rw [Algebra.trace_algebraMap, binary_cubic_degree]
      decide

theorem theta_cubed_trace_one : Algebra.trace (ZMod 2) BinaryCubic (theta ^ 3) = 1 := by
  rw [theta_cube, map_add, theta_trace_zero, trace_unit_one, zero_add]

theorem theta_fifth_trace_one : Algebra.trace (ZMod 2) BinaryCubic (theta ^ 5) = 1 := by
  rw [theta_fifth, map_add, map_add, theta_squared_trace_zero, theta_trace_zero, trace_unit_one,
    zero_add, zero_add]

theorem theta_sixth_trace_one : Algebra.trace (ZMod 2) BinaryCubic (theta ^ 6) = 1 := by
  rw [theta_sixth, map_add, theta_squared_trace_zero, trace_unit_one, zero_add]

/-- The ordered representation of the difference 6 in the actual Singer set. -/
theorem difference_six_iff {a b : ZMod 7}
    (ha : a ∈ binary_trace_labels) (hb : b ∈ binary_trace_labels) :
    a - b = 6 ↔ a = 1 ∧ b = 2 := by
  simp only [binary_trace_labels_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

theorem shift_five_eq :
    (5 : ZMod 7) +ᵥ binary_trace_labels = ({6, 0, 2} : Finset (ZMod 7)) := by
  rw [binary_trace_labels_eq]
  decide

/-- A shift carries both specified points exactly when its amount is 5. -/
theorem shift_through_six_and_zero_iff (s : ZMod 7) :
    ((6 : ZMod 7) ∈ s +ᵥ binary_trace_labels ∧ 0 ∈ s +ᵥ binary_trace_labels) ↔ s = 5 := by
  constructor
  · rintro ⟨h6, h0⟩
    have original (x : ZMod 7) (hx : x ∈ s +ᵥ binary_trace_labels) :
        x - s ∈ binary_trace_labels := by
      apply (Finset.vadd_mem_vadd_finset_iff s).mp
      change s + (x - s) ∈ s +ᵥ binary_trace_labels
      rwa [show s + (x - s) = x by abel]
    have hdiff : ((6 : ZMod 7) - s) - (0 - s) = 6 := by abel
    have h := ((difference_six_iff (original 6 h6) (original 0 h0)).mp hdiff).2
    rw [zero_sub] at h
    calc
      s = -(-s) := by simp
      _ = -(2 : ZMod 7) := congrArg Neg.neg h
      _ = 5 := by decide
  · rintro rfl
    rw [shift_five_eq]
    decide

/-- The actual block family has exactly this block through the specified pair. -/
theorem blocks_through_six_and_zero :
    ((development binary_trace_labels).filter (fun B => (6 : ZMod 7) ∈ B ∧ 0 ∈ B)) =
      {({6, 0, 2} : Finset (ZMod 7))} := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hB, h6, h0⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    rw [(shift_through_six_and_zero_iff s).mp ⟨h6, h0⟩, shift_five_eq]
  · rintro rfl
    exact ⟨Finset.mem_image.mpr ⟨5, Finset.mem_univ 5, shift_five_eq⟩, by decide, by decide⟩

end MathLibrary.Combinatorics.Singer.BinaryExercise
