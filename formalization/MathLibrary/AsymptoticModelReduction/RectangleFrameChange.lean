import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Base-point frame changes for rectangle transport and curvature -/

namespace MathLibrary.AsymptoticModelReduction

open Matrix
open scoped Matrix

variable {R n k : Type*} [CommRing R] [StarRing R] [Fintype n] [Fintype k]

/-- The matrix of an intrinsic operator in an orthonormal frame. -/
def frameCompression (F : Matrix n k R) (A : Matrix n n R) : Matrix k k R := Fᴴ * A * F

/-- Changing the columns of the frame conjugates its compressed operator. -/
theorem frame_compression_change (F : Matrix n k R) (G : Matrix k k R) (A : Matrix n n R) :
    frameCompression (F * G) A = Gᴴ * frameCompression F A * G := by
  simp only [frameCompression, conjTranspose_mul, Matrix.mul_assoc]

variable [DecidableEq k]

/-- A unitary frame change preserves the Euclidean squared length of each vector. -/
theorem frame_change_preserves_length (G : Matrix k k R) (hG : Gᴴ * G = 1) (v : k → R) :
    star (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hG, one_mulVec]

/-- Math Workspace anchor: h-8ff8f39aa11e5852

Trace is preserved when the change of frame is unitary. -/
theorem frame_conjugate_trace (G M : Matrix k k R) (hG : G * Gᴴ = 1) :
    Matrix.trace (Gᴴ * M * G) = Matrix.trace M := by
  rw [Matrix.trace_mul_comm (Gᴴ * M) G, ← mul_assoc, hG, one_mul]

/-- A nonzero eigenvector is carried to a nonzero eigenvector of the same eigenvalue. -/
theorem frame_conjugate_eigenvector (G M : Matrix k k R) (hG : G * Gᴴ = 1)
    {a : R} {v : k → R} (hv : v ≠ 0) (he : M *ᵥ v = a • v) :
    Gᴴ *ᵥ v ≠ 0 ∧ (Gᴴ * M * G) *ᵥ (Gᴴ *ᵥ v) = a • (Gᴴ *ᵥ v) := by
  have hrecover : G *ᵥ (Gᴴ *ᵥ v) = v := by rw [mulVec_mulVec, hG, one_mulVec]
  constructor
  · intro hzero
    apply hv
    simpa [hzero] using hrecover.symm
  · calc
      (Gᴴ * M * G) *ᵥ (Gᴴ *ᵥ v) = Gᴴ *ᵥ (M *ᵥ (G *ᵥ (Gᴴ *ᵥ v))) := by
        simp only [mulVec_mulVec, mul_assoc]
      _ = a • (Gᴴ *ᵥ v) := by rw [hrecover, he, mulVec_smul]

/-- Math Workspace anchor: h-8ff8f39aa11e5852

Both directions of the change of coordinates preserve the eigenvalues. -/
theorem frame_conjugate_eigenvalues (G M : Matrix k k R)
    (hG₁ : Gᴴ * G = 1) (hG₂ : G * Gᴴ = 1) (a : R) :
    (∃ v : k → R, v ≠ 0 ∧ (Gᴴ * M * G) *ᵥ v = a • v) ↔
      ∃ v : k → R, v ≠ 0 ∧ M *ᵥ v = a • v := by
  constructor
  · rintro ⟨v, hv, he⟩
    have hu : Gᴴ * (Gᴴ)ᴴ = 1 := by simpa using hG₁
    have hcancel : (Gᴴ)ᴴ * (Gᴴ * M * G) * Gᴴ = M := by
      simp only [conjTranspose_conjTranspose]
      calc
        G * (Gᴴ * M * G) * Gᴴ = (G * Gᴴ) * M * (G * Gᴴ) := by simp only [mul_assoc]
        _ = M := by simp [hG₂]
    obtain ⟨hv', he'⟩ := frame_conjugate_eigenvector Gᴴ _ hu hv he
    rw [hcancel] at he'
    exact ⟨(Gᴴ)ᴴ *ᵥ v, hv', he'⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨Gᴴ *ᵥ v, frame_conjugate_eigenvector G M hG₂ hv he⟩

/-- An exact remainder in the rectangle expansion changes by the same conjugation. -/
theorem frame_conjugate_rectangle_expansion (G Ω E : Matrix k k R)
    (hG : Gᴴ * G = 1) (h : R) :
    Gᴴ * (1 - h ^ 2 • Ω + E) * G = 1 - h ^ 2 • (Gᴴ * Ω * G) + Gᴴ * E * G := by
  rw [mul_add, mul_sub, mul_one, add_mul, sub_mul, hG, mul_smul_comm, smul_mul_assoc]

omit [DecidableEq k] in
/-- Math Workspace anchor: h-e220bc000d4b7c76

The closed-loop return and the curvature operator have the same covariant change of frame. -/
theorem rectangle_transport_and_curvature_change (F : Matrix n k R) (G : Matrix k k R)
    (T P Px Py : Matrix n n R) :
    frameCompression (F * G) T = Gᴴ * frameCompression F T * G ∧
    frameCompression (F * G) (P * (Px * Py - Py * Px) * P) =
      Gᴴ * frameCompression F (P * (Px * Py - Py * Px) * P) * G :=
  ⟨frame_compression_change F G T, frame_compression_change F G _⟩

end MathLibrary.AsymptoticModelReduction
