import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped Polynomial
open Polynomial

namespace MathLibrary.Topology.KTheoryInterpolation

/-- Math Workspace anchor: h-6315e82d7ae6a752 共享因子使边同余失去充分性.
At the Laurent weights `1, z, z²`, edge divisibility need not imply interpolation. -/
theorem shared_factor_edge_counterexample :
    let z : LaurentPolynomial ℤ := LaurentPolynomial.T 1
    let w : Fin 3 → LaurentPolynomial ℤ := ![1, z, z ^ 2]
    let u : Fin 3 → LaurentPolynomial ℤ := ![0, 0, z ^ 2 - 1]
    (∀ i j, w j - w i ∣ u j - u i) ∧
      ¬ ∃ p : (LaurentPolynomial ℤ)[X], ∀ i, p.eval (w i) = u i := by
  let z : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  let w : Fin 3 → LaurentPolynomial ℤ := ![1, z, z ^ 2]
  let u : Fin 3 → LaurentPolynomial ℤ := ![0, 0, z ^ 2 - 1]
  change (∀ i j, w j - w i ∣ u j - u i) ∧
    ¬ ∃ p : (LaurentPolynomial ℤ)[X], ∀ i, p.eval (w i) = u i
  have h_square : z ^ 2 ≠ 1 := by
    intro h
    have h_coeff := congrArg (fun f : LaurentPolynomial ℤ => f 2) h
    have h_pow : z ^ 2 = LaurentPolynomial.T 2 := by simp [z]
    have h_one_coeff : (1 : LaurentPolynomial ℤ) 2 = 0 := by
      change (LaurentPolynomial.T 0 : LaurentPolynomial ℤ) 2 = 0
      rw [LaurentPolynomial.T_apply]
      decide
    norm_num [h_pow, h_one_coeff] at h_coeff
  have h_z : z ≠ 1 := by
    intro h
    exact h_square (by simp [h])
  have h_inv : z * LaurentPolynomial.T (-1) = 1 := by
    change LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1) = (1 : LaurentPolynomial ℤ)
    rw [← LaurentPolynomial.T_add]
    norm_num
  have h_edge : z ^ 2 - z ∣ z ^ 2 - 1 := by
    refine ⟨LaurentPolynomial.T (-1) * (z + 1), ?_⟩
    calc
      z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
      _ = (z * LaurentPolynomial.T (-1)) * ((z - 1) * (z + 1)) := by
        rw [h_inv, one_mul]
      _ = (z ^ 2 - z) * (LaurentPolynomial.T (-1) * (z + 1)) := by ring
  have h_edge_rev : z - z ^ 2 ∣ 1 - z ^ 2 := by
    simpa only [neg_sub] using h_edge.neg_left.neg_right
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [w, u, neg_sub, h_edge, h_edge_rev]
  · rintro ⟨p, hp⟩
    have h_p0 : p.eval 1 = 0 := hp 0
    have h_p1 : p.eval z = 0 := hp 1
    have h_p2 : p.eval (z ^ 2) = z ^ 2 - 1 := hp 2
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr h_p0 : X - C 1 ∣ p)
    have h_q : q.eval z = 0 := by
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at h_p1
      exact (mul_eq_zero.mp h_p1).resolve_left (sub_ne_zero.mpr h_z)
    obtain ⟨r, hr⟩ := (dvd_iff_isRoot.mpr h_q : X - C z ∣ q)
    have h_factor : z ^ 2 - 1 = (z ^ 2 - 1) * ((z ^ 2 - z) * r.eval (z ^ 2)) := by
      calc
        z ^ 2 - 1 = p.eval (z ^ 2) := h_p2.symm
        _ = (z ^ 2 - 1) * ((z ^ 2 - z) * r.eval (z ^ 2)) := by simp [hq, hr]
    have h_cancel : 1 = (z ^ 2 - z) * r.eval (z ^ 2) :=
      mul_left_cancel₀ (sub_ne_zero.mpr h_square) (by simpa only [mul_one] using h_factor)
    have h_dvd : (z - 1) ∣ (1 : LaurentPolynomial ℤ) := by
      refine ⟨z * r.eval (z ^ 2), ?_⟩
      calc
        1 = (z ^ 2 - z) * r.eval (z ^ 2) := h_cancel
        _ = (z - 1) * (z * r.eval (z ^ 2)) := by ring
    let at_one : LaurentPolynomial ℤ →+* ℤ :=
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
    have h_z_at_one : at_one z = 1 := by simp [at_one, z]
    have h_contradiction := map_dvd at_one h_dvd
    simp [h_z_at_one] at h_contradiction

end MathLibrary.Topology.KTheoryInterpolation
