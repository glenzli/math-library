import MathLibrary.LinearAlgebra.MatrixSignSpectralProjection
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial Submodule
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem matrix_sign_minpoly_toLin (A : Matrix ι ι ℂ) :
    minpoly ℂ A.mulVecLin = minpoly ℂ A :=
  minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A

private theorem matrix_sign_minpoly_ne_zero (A : Matrix ι ι ℂ) : minpoly ℂ A ≠ 0 :=
  minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)

/-- The finite root set of the actual matrix minimal polynomial.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
noncomputable def matrix_sign_minpoly_roots (A : Matrix ι ι ℂ) : Finset ℂ := by
  classical
  exact (minpoly ℂ A).roots.toFinset

private theorem matrix_sign_minpoly_mem_roots (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ matrix_sign_minpoly_roots A ↔ (minpoly ℂ A).IsRoot z := by
  classical
  exact Multiset.mem_toFinset.trans (Polynomial.mem_roots (matrix_sign_minpoly_ne_zero A))

/-- The primary factor of the actual matrix minimal polynomial at a root.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
noncomputable def matrix_sign_minpoly_factor (A : Matrix ι ι ℂ) (z : ℂ) : ℂ[X] :=
  (X - C z) ^ (minpoly ℂ A).rootMultiplicity z

/-- Distinct eigenvalues index the powers in the actual matrix minimal polynomial.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
theorem matrix_sign_minpoly_factorization (A : Matrix ι ι ℂ) :
    minpoly ℂ A = ∏ z ∈ matrix_sign_minpoly_roots A, matrix_sign_minpoly_factor A z := by
  classical
  calc
    minpoly ℂ A = ((minpoly ℂ A).roots.map fun z => X - C z).prod :=
      (IsAlgClosed.splits (minpoly ℂ A)).eq_prod_roots_of_monic
        (minpoly.monic (Algebra.IsIntegral.isIntegral A))
    _ = _ := Polynomial.prod_multiset_root_eq_finset_root

private theorem matrix_sign_minpoly_factors_coprime (A : Matrix ι ι ℂ) {z w : ℂ} (h : z ≠ w) :
    IsCoprime (matrix_sign_minpoly_factor A z) (matrix_sign_minpoly_factor A w) :=
  (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne h).isUnit).pow

/-- The two signs prescribed at roots, as complex scalar coefficients.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
noncomputable def matrix_sign_polynomial_value (z : ℂ) : ℂ :=
  if 0 < z.re then 1 else -1

/-- The polynomial congruences at the actual roots, with their minimal-polynomial multiplicities.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
def MatrixSignMinpolyResidues (A : Matrix ι ι ℂ) (p : ℂ[X]) : Prop :=
  ∀ z, (minpoly ℂ A).IsRoot z →
    matrix_sign_minpoly_factor A z ∣ p - C (matrix_sign_polynomial_value z)

/-- Chinese remainder provides a representative with the prescribed signs.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
theorem matrix_sign_polynomial_exists (A : Matrix ι ι ℂ) :
    ∃ p, MatrixSignMinpolyResidues A p := by
  classical
  let S := matrix_sign_minpoly_roots A
  let I (z : S) : Ideal ℂ[X] := Ideal.span {matrix_sign_minpoly_factor A z}
  have hI : Pairwise fun z w => IsCoprime (I z) (I w) := by
    intro z w h
    exact (Ideal.isCoprime_span_singleton_iff _ _).2
      (matrix_sign_minpoly_factors_coprime A (Subtype.val_injective.ne h))
  obtain ⟨p,hp⟩ := Ideal.exists_forall_sub_mem_ideal hI
    (fun z : S => C (matrix_sign_polynomial_value z))
  refine ⟨p, fun z hz => ?_⟩
  let root : S := ⟨z,(matrix_sign_minpoly_mem_roots A z).2 hz⟩
  exact Ideal.mem_span_singleton.1 (hp root)

/-- The representatives form only one congruence class modulo the actual minimal polynomial.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
theorem matrix_sign_polynomial_unique_mod_minpoly (A : Matrix ι ι ℂ) {p q : ℂ[X]}
    (hp : MatrixSignMinpolyResidues A p) (hq : MatrixSignMinpolyResidues A q) :
    minpoly ℂ A ∣ p - q := by
  classical
  rw [matrix_sign_minpoly_factorization A]
  refine Finset.prod_dvd_of_coprime (fun z _ w _ hzw => matrix_sign_minpoly_factors_coprime A hzw) ?_
  intro z hz
  have hr := (matrix_sign_minpoly_mem_roots A z).1 hz
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (hp z hr) (hq z hr)

private theorem matrix_sign_minpoly_factor_kills_maxGen (A : Matrix ι ι ℂ) (z : ℂ) :
    Module.End.maxGenEigenspace A.mulVecLin z ≤
      LinearMap.ker (aeval A.mulVecLin (matrix_sign_minpoly_factor A z)) := by
  let T := A.mulVecLin
  let q := matrix_sign_minpoly_factor A z
  let s : ℂ[X] := (X - C z) ^ Fintype.card ι
  obtain ⟨r,hr,hn⟩ := (minpoly ℂ A).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (matrix_sign_minpoly_ne_zero A) z
  have hcop : IsCoprime s r :=
    ((Polynomial.irreducible_X_sub_C z).coprime_iff_not_dvd.2 hn).pow_left
  have hm : aeval T (q * r) = 0 := by
    rw [← show minpoly ℂ A = q * r from hr, ← matrix_sign_minpoly_toLin A]
    exact minpoly.aeval ℂ T
  intro x hx
  rw [matrix_sign_maxGenEigenspace_eq_ker A z, LinearMap.mem_ker] at hx
  have hs : aeval T s x = 0 := by
    simpa only [s, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using hx
  apply LinearMap.mem_ker.2
  apply (Submodule.disjoint_def.1 (Polynomial.disjoint_ker_aeval_of_isCoprime T hcop)) (aeval T q x)
  · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul,
      Module.End.mul_apply, hs, map_zero]
  · rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, mul_comm r q, hm]
    rfl

private theorem matrix_sign_polynomial_apply_maxGen (A : Matrix ι ι ℂ) {p : ℂ[X]}
    (hp : MatrixSignMinpolyResidues A p) (z : ℂ) (x : ι → ℂ)
    (hx : x ∈ Module.End.maxGenEigenspace A.mulVecLin z) :
    aeval A.mulVecLin p x = matrix_sign_polynomial_value z • x := by
  by_cases h0 : x = 0
  · simp [h0]
  have hg : Module.End.HasGenEigenvalue A.mulVecLin z (Module.finrank ℂ (ι → ℂ)) := by
    change Module.End.genEigenspace A.mulVecLin z (Module.finrank ℂ (ι → ℂ)) ≠ ⊥
    rw [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
    exact (Submodule.ne_bot_iff _).2 ⟨x,hx,h0⟩
  have hroot : (minpoly ℂ A).IsRoot z := by
    rw [← matrix_sign_minpoly_toLin A]
    exact Module.End.isRoot_of_hasEigenvalue (Module.End.hasEigenvalue_of_hasGenEigenvalue hg)
  obtain ⟨r,hr⟩ := hp z hroot
  have hxq : aeval A.mulVecLin (matrix_sign_minpoly_factor A z) x = 0 :=
    LinearMap.mem_ker.1 (matrix_sign_minpoly_factor_kills_maxGen A z hx)
  have hzero : aeval A.mulVecLin (p - C (matrix_sign_polynomial_value z)) x = 0 := by
    rw [hr, mul_comm, map_mul, Module.End.mul_apply, hxq, map_zero]
  simpa only [map_sub, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] using hzero

/-- Evaluating any representative at the original matrix gives its spectral sign.
Math Workspace anchor: h-7d2c1718e8a3c820 -/
theorem matrix_sign_aeval_eq_of_minpoly_residues (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0)
    {p : ℂ[X]} (hp : MatrixSignMinpolyResidues A p) : aeval A p = matrix_sign A hA := by
  let T := A.mulVecLin
  have hker (c : ℂ) (P : ℂ → Prop) (hc : ∀ z, P z → matrix_sign_polynomial_value z = c) :
      (⨆ z : ℂ, ⨆ (_ : P z), Module.End.maxGenEigenspace T z) ≤
        LinearMap.ker (aeval T p - c • 1) := by
    refine iSup_le fun z => iSup_le fun hz => ?_
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero]
    rw [matrix_sign_polynomial_apply_maxGen A hp z x hx, hc z hz]
  have hp' := hker 1 (fun z => 0 < z.re) fun z hz => by simp [matrix_sign_polynomial_value,hz]
  have hq' := hker (-1) (fun z => z.re < 0) fun z hz => by
    simp [matrix_sign_polynomial_value, not_lt_of_gt hz]
  have hT : aeval T p = matrix_sign_operator A hA := by
    refine matrix_sign_operator_unique A hA (aeval T p) (fun x hx => ?_) (fun x hx => ?_)
    · have he : aeval T p x - (1 : ℂ) • x = 0 := LinearMap.mem_ker.1 (hp' hx)
      simpa only [one_smul] using sub_eq_zero.mp he
    · have he : aeval T p x - (-1 : ℂ) • x = 0 := LinearMap.mem_ker.1 (hq' hx)
      simpa only [neg_smul, one_smul] using sub_eq_zero.mp he
  apply Matrix.toLinAlgEquiv'.injective
  change Matrix.toLinAlgEquiv' (aeval A p) = Matrix.toLinAlgEquiv' (matrix_sign A hA)
  rw [← aeval_algHom_apply, matrix_sign, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  exact hT

end MathLibrary.LinearAlgebra
