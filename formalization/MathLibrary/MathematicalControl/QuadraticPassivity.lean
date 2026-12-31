import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The algebraic test for a quadratic passive storage

The storage is differentiated along the prescribed linear velocity. The input
coefficient in the resulting supply inequality must vanish for each state.
-/

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

variable {n m : ℕ}

/-- The storage V(x) = xᵀ P x / 2.
Math Workspace anchor: h-41c628a14c2f75c6. -/
def quadraticPassiveStorage (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (x ⬝ᵥ (P *ᵥ x)) / 2

/-- The rate of the storage at a state and input for a symmetric storage matrix.
Math Workspace anchor: h-41c628a14c2f75c6. -/
def quadraticPassiveRate (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))

/-- The symmetric dissipation matrix appearing in the storage rate.
Math Workspace anchor: h-41c628a14c2f75c6. -/
def quadraticPassiveDissipation (A P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (-(1 / 2) : ℝ) • (Aᵀ * P + P * A)

/-- The supply inequality at every state and input, with the Euclidean output square.
Math Workspace anchor: h-41c628a14c2f75c6. -/
def QuadraticPassivityInequality (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) : Prop :=
  ∀ x u, quadraticPassiveRate A P B x u ≤ u ⬝ᵥ (C *ᵥ x) - α * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x))

private theorem mulVec_dotProduct_transpose (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm (M *ᵥ x), dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private theorem symmetric_storage_pair (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (x y : Fin n → ℝ) : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
  rw [dotProduct_comm x, mulVec_dotProduct_transpose, hP]

/-- Along the prescribed linear dynamics the quadratic storage has the stated derivative.
Math Workspace anchor: h-41c628a14c2f75c6. -/
theorem quadratic_passive_storage_hasDerivAt (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ)
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) :
    HasDerivAt (fun s => quadraticPassiveStorage P (x s)) (quadraticPassiveRate A P B (x t) (u t)) t := by
  let v := A *ᵥ x t + B *ᵥ u t
  have hp (i : Fin n) : HasDerivAt (fun s => (P *ᵥ x s) i) ((P *ᵥ v) i) t := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hasDerivAt_pi.mp hx) j).const_mul (P i j)
  have hd : HasDerivAt (fun s => x s ⬝ᵥ (P *ᵥ x s))
      (v ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ v)) t := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hasDerivAt_pi.mp hx) i).mul (hp i)
  unfold quadraticPassiveStorage quadraticPassiveRate
  convert hd.div_const 2 using 1
  change x t ⬝ᵥ (P *ᵥ v) = (v ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ v)) / 2
  rw [symmetric_storage_pair P hP v (x t)]
  ring

private theorem quadratic_passive_dissipation_form (A P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (x : Fin n → ℝ) :
    x ⬝ᵥ (quadraticPassiveDissipation A P *ᵥ x) = -(x ⬝ᵥ (P *ᵥ (A *ᵥ x))) := by
  have hfirst : x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
    rw [← mulVec_dotProduct_transpose, symmetric_storage_pair P hP]
  simp only [quadraticPassiveDissipation, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add,
    ← mulVec_mulVec, hfirst, smul_eq_mul]
  ring

/-- Differentiating the storage separates state dissipation from the input term.
Math Workspace anchor: h-41c628a14c2f75c6. -/
theorem quadratic_passive_rate_balance (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    quadraticPassiveRate A P B x u =
      -(x ⬝ᵥ (quadraticPassiveDissipation A P *ᵥ x)) + u ⬝ᵥ ((Bᵀ * P) *ᵥ x) := by
  have hinput : u ⬝ᵥ ((Bᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (B *ᵥ u)) := by
    rw [← mulVec_mulVec, ← mulVec_dotProduct_transpose, symmetric_storage_pair P hP]
  simp only [quadraticPassiveRate, mulVec_add, dotProduct_add, quadratic_passive_dissipation_form A P hP,
    neg_neg, hinput]

private theorem passive_output_square (C : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_dotProduct_transpose]

private theorem passive_inequality_residual (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    quadraticPassiveRate A P B x u - (u ⬝ᵥ (C *ᵥ x) - α * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x))) =
      u ⬝ᵥ ((Bᵀ * P - C) *ᵥ x) - x ⬝ᵥ ((quadraticPassiveDissipation A P - α • (Cᵀ * C)) *ᵥ x) := by
  simp only [quadratic_passive_rate_balance A P hP, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    passive_output_square, smul_eq_mul]
  ring

private theorem passive_residual_isHermitian (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (C : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    (quadraticPassiveDissipation A P - α • (Cᵀ * C)).IsHermitian := by
  change (quadraticPassiveDissipation A P - α • (Cᵀ * C))ᴴ = _
  simp only [conjTranspose_eq_transpose_of_trivial, quadraticPassiveDissipation, transpose_sub, transpose_smul,
    transpose_add, transpose_mul, transpose_transpose, hP, add_comm]

/-- A positive quadratic storage satisfies the supply inequality exactly under the two matrix conditions.
Math Workspace anchor: h-41c628a14c2f75c6. -/
theorem quadratic_passivity_iff (A P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    QuadraticPassivityInequality A P B C α ↔
      P * B = Cᵀ ∧ (quadraticPassiveDissipation A P - α • (Cᵀ * C)).PosSemidef := by
  have hsym : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.1
  let D := Bᵀ * P - C
  let S := quadraticPassiveDissipation A P - α • (Cᵀ * C)
  have residual (x : Fin n → ℝ) (u : Fin m → ℝ) :
      quadraticPassiveRate A P B x u ≤ u ⬝ᵥ (C *ᵥ x) - α * ((C *ᵥ x) ⬝ᵥ (C *ᵥ x)) ↔
        u ⬝ᵥ (D *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
    rw [← sub_nonpos, ← sub_nonpos (a := u ⬝ᵥ (D *ᵥ x)), passive_inequality_residual A P hsym]
  constructor
  · intro h
    have hres (x : Fin n → ℝ) (u : Fin m → ℝ) := (residual x u).1 (h x u)
    have hvec (x : Fin n → ℝ) : D *ᵥ x = 0 := by
      let v := D *ᵥ x
      let q := x ⬝ᵥ (S *ᵥ x)
      change v = 0
      by_contra hv
      have hpos : 0 < v ⬝ᵥ v := by simpa using (dotProduct_self_star_pos_iff (v := v)).2 hv
      have hlarge := hres x (((q + 1) / (v ⬝ᵥ v)) • v)
      change ((q + 1) / (v ⬝ᵥ v)) • v ⬝ᵥ v ≤ q at hlarge
      rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlarge
      linarith
    have hzero : D = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [hvec, zero_mulVec]
    have heq : Bᵀ * P = C := sub_eq_zero.mp hzero
    refine ⟨?_, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (passive_residual_isHermitian A P hsym C α) ?_⟩
    · simpa only [transpose_mul, transpose_transpose, hsym] using congrArg Matrix.transpose heq
    · intro x
      simpa using hres x 0
  · rintro ⟨hPB, hS⟩ x u
    have heq : Bᵀ * P = C := by
      simpa only [transpose_mul, transpose_transpose, hsym] using congrArg Matrix.transpose hPB
    apply (residual x u).2
    have hbound : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa using hS.dotProduct_mulVec_nonneg x
    simpa [D, heq] using hbound

end

end MathLibrary.MathematicalControl
