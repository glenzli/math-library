import MathLibrary.MathematicalRelativity.MinkowskiPlane
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp

/-! # Orthogonal lines in the Minkowski plane -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- The actual orthogonal subspace is the kernel of the pairing with the fixed vector.
Math Workspace anchor: h-79c6eeff635f3cc5 -/
def minkowskiOrthogonal (u : MinkowskiPlane) : Submodule ℝ MinkowskiPlane :=
  LinearMap.ker (pairing u)

/-- For a nonzero vector, every orthogonal vector is a scalar multiple of its coordinate swap.
Math Workspace anchor: h-79c6eeff635f3cc5 -/
theorem pairing_eq_zero_iff_smul_swap (u v : MinkowskiPlane) (hu : u ≠ 0) :
    pairing u v = 0 ↔ ∃ r : ℝ, r • (u.2, u.1) = v := by
  rcases u with ⟨t, x⟩
  rcases v with ⟨s, y⟩
  rw [pairing_apply]
  constructor
  · intro h
    change t * s - x * y = 0 at h
    by_cases ht : t = 0
    · have hx : x ≠ 0 := by
        intro he
        exact hu (Prod.ext ht he)
      have hxy : x * y = 0 := by
        rw [ht, zero_mul] at h
        linarith
      have hy : y = 0 := (mul_eq_zero.mp hxy).resolve_left hx
      refine ⟨s / x, Prod.ext ?_ ?_⟩
      · change s / x * x = s
        exact div_mul_cancel₀ s hx
      · change s / x * t = y
        rw [ht, hy, mul_zero]
    · refine ⟨y / t, Prod.ext ?_ ?_⟩
      · change y / t * x = s
        field_simp [ht]
        linarith
      · change y / t * t = y
        exact div_mul_cancel₀ y ht
  · rintro ⟨r, hr⟩
    rw [← hr]
    simp [Prod.smul_def, smul_eq_mul]
    ring

/-- The orthogonal subspace is the line spanned by the coordinate swap.
Math Workspace anchor: h-79c6eeff635f3cc5 -/
theorem minkowskiOrthogonal_eq_span (u : MinkowskiPlane) (hu : u ≠ 0) :
    minkowskiOrthogonal u = Submodule.span ℝ {(u.2, u.1)} := by
  ext v
  rw [minkowskiOrthogonal, LinearMap.mem_ker, Submodule.mem_span_singleton]
  exact pairing_eq_zero_iff_smul_swap u v hu

/-- Nonzero orthogonal pairs have opposite timelike and spacelike types, and share the null type.
Math Workspace anchor: h-79c6eeff635f3cc5 -/
theorem minkowskiOrthogonal_causal_types {u v : MinkowskiPlane}
    (hu : u ≠ 0) (hv : v ≠ 0) (horth : v ∈ minkowskiOrthogonal u) :
    (IsTimelike u ↔ IsSpacelike v) ∧
    (IsSpacelike u ↔ IsTimelike v) ∧
    (IsLightlike u ↔ IsLightlike v) := by
  obtain ⟨r, hr⟩ := (pairing_eq_zero_iff_smul_swap u v hu).1 horth
  have hrne : r ≠ 0 := by
    intro he
    rw [he, zero_smul] at hr
    exact hv hr.symm
  have hrsq : 0 < r ^ 2 := sq_pos_of_ne_zero hrne
  have hq : quadraticForm v = -(r ^ 2 * quadraticForm u) := by
    rw [← hr, quadraticForm_apply, quadraticForm_apply]
    simp [Prod.smul_def, smul_eq_mul]
    ring
  have hnegative : -(r ^ 2 * quadraticForm u) < 0 ↔ 0 < quadraticForm u := by
    rw [neg_lt_zero, mul_pos_iff_of_pos_left hrsq]
  have hpositive : 0 < -(r ^ 2 * quadraticForm u) ↔ quadraticForm u < 0 := by
    rw [neg_pos]
    simpa only [mul_zero] using mul_lt_mul_iff_right₀ (c := 0) hrsq
  have hzero : -(r ^ 2 * quadraticForm u) = 0 ↔ quadraticForm u = 0 := by
    simp [mul_eq_zero, hrsq.ne']
  simp only [IsTimelike, IsSpacelike, IsLightlike, ne_eq, hu, hv, not_false_eq_true, true_and, hq,
    hnegative, hpositive, hzero, iff_self, and_self]

/-- A nonzero vector spans its own orthogonal line exactly when it is lightlike.
Math Workspace anchor: h-79c6eeff635f3cc5 -/
theorem minkowskiOrthogonal_eq_span_self_iff (u : MinkowskiPlane) (hu : u ≠ 0) :
    minkowskiOrthogonal u = Submodule.span ℝ {u} ↔ IsLightlike u := by
  constructor
  · intro h
    have hm : u ∈ minkowskiOrthogonal u := by
      rw [h]
      exact Submodule.mem_span_singleton_self u
    exact ⟨hu, hm⟩
  · intro h
    obtain ⟨r, hr⟩ := (pairing_eq_zero_iff_smul_swap u u hu).1 h.2
    have hrne : r ≠ 0 := by
      intro he
      rw [he, zero_smul] at hr
      exact hu hr.symm
    calc
      minkowskiOrthogonal u = Submodule.span ℝ {(u.2, u.1)} := minkowskiOrthogonal_eq_span u hu
      _ = Submodule.span ℝ {r • (u.2, u.1)} :=
        (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hrne) _).symm
      _ = Submodule.span ℝ {u} := by rw [hr]

end

end MathLibrary.MathematicalRelativity
