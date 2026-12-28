import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial Module End

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "V₂" => Fin 2 → ℂ

private theorem hasEigenvalue_of_charpoly_one_square (M : M₂)
    (hM : M.charpoly = (X - 1) ^ 2) (μ : ℂ) :
    End.HasEigenvalue M.toLin' μ ↔ μ = 1 := by
  rw [End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hM]
  simp [Polynomial.IsRoot.def, sub_eq_zero]

/-- Math Workspace anchor: h-7e51e9a4cde98a47
The identity and its nontrivial Jordan perturbation have the same power traces
and repeated eigenvalue. Their actual eigenspaces distinguish their eigenbases. -/
theorem equal_power_trace_jordan_example :
    let A : M₂ := 1
    let N : M₂ := Matrix.single 0 1 1
    let B := A + N
    let f : End ℂ V₂ := A.toLin'
    let g : End ℂ V₂ := B.toLin'
    N ≠ 0 ∧ N ^ 2 = 0 ∧
      (∀ k : ℕ, A ^ k = 1 ∧ B ^ k = 1 + (k : ℂ) • N ∧
        (A ^ k).trace = 2 ∧ (B ^ k).trace = 2) ∧
      A.charpoly = (X - 1) ^ 2 ∧ B.charpoly = (X - 1) ^ 2 ∧
      A.charpoly.rootMultiplicity 1 = 2 ∧ B.charpoly.rootMultiplicity 1 = 2 ∧
      (∀ μ : ℂ, (f.HasEigenvalue μ ↔ μ = 1) ∧ (g.HasEigenvalue μ ↔ μ = 1)) ∧
      g.eigenspace 1 = LinearMap.ker N.toLin' ∧ finrank ℂ (g.eigenspace 1) = 1 ∧
      (∃ b : Basis (Fin 2) ℂ V₂, ∀ j, ∃ μ : ℂ, f.HasEigenvector μ (b j)) ∧
      ¬ (∃ b : Basis (Fin 2) ℂ V₂, ∀ j, ∃ μ : ℂ, g.HasEigenvector μ (b j)) := by
  intro A N B f g
  have hN : N ≠ 0 := by
    intro h
    have hEntry := congrArg (fun M : M₂ => M 0 1) h
    simp [N, Matrix.single_apply_same] at hEntry
  have hNN : N * N = 0 := by
    change Matrix.single (0 : Fin 2) 1 (1 : ℂ) * Matrix.single (0 : Fin 2) 1 (1 : ℂ) = 0
    apply Matrix.single_mul_single_of_ne
    decide
  have hPower (k : ℕ) : B ^ k = 1 + (k : ℂ) • N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      change ((1 : M₂) + (k : ℂ) • N) * (1 + N) = 1 + (Nat.succ k : ℂ) • N
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, hNN, smul_zero,
        add_zero, Nat.cast_succ, add_smul, one_smul]
      abel
  have hTrN : N.trace = 0 := Matrix.trace_single_eq_of_ne (0 : Fin 2) 1 (1 : ℂ) (by decide)
  have hTrA : A.trace = 2 := by simp [A, Matrix.trace_one]
  have hTrB : B.trace = 2 := by rw [show B = A + N by rfl, Matrix.trace_add, hTrA, hTrN, add_zero]
  have hDetB : B.det = 1 := by
    norm_num [B, A, N, Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Fin.ext_iff]
  have hCharA : A.charpoly = (X - 1) ^ 2 := by simp [A, Matrix.charpoly_one]
  have hCharB : B.charpoly = (X - 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two, hTrB, hDetB, map_ofNat, map_one]
    ring
  have hShift : g - 1 = N.toLin' := by
    change Matrix.toLin' (A + N) - 1 = _
    rw [map_add, show A.toLin' = 1 from Matrix.toLin'_one, add_sub_cancel_left]
  have hKer : g.eigenspace 1 = LinearMap.ker N.toLin' := by
    rw [End.eigenspace_def, one_smul, hShift]
  have hCoord (v : V₂) : v ∈ g.eigenspace 1 ↔ v 1 = 0 := by
    rw [hKer, LinearMap.mem_ker, Matrix.toLin'_apply]
    change Matrix.mulVec (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) v = 0 ↔ _
    rw [Matrix.single_mulVec, one_mul]
    constructor
    · intro h
      simpa using congrFun h (0 : Fin 2)
    · intro h
      simp [h]
  let e : V₂ := Pi.single (0 : Fin 2) 1
  have hSpace : g.eigenspace 1 = Submodule.span ℂ {e} := by
    ext v
    rw [hCoord, Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i <;> simp [e, h]
    · rintro ⟨c, rfl⟩
      simp [e]
  have hDim : finrank ℂ (g.eigenspace 1) = 1 := by
    rw [hSpace]
    apply finrank_span_singleton
    intro h
    simpa [e] using congrFun h (0 : Fin 2)
  have hMultiplicity :
      A.charpoly.rootMultiplicity 1 = 2 ∧ B.charpoly.rootMultiplicity 1 = 2 := by
    rw [hCharA, hCharB]
    have h := rootMultiplicity_X_sub_C_pow (1 : ℂ) 2
    simpa only [C_1] using And.intro h h
  refine ⟨hN, by simpa only [pow_two] using hNN, ?_, hCharA, hCharB,
    hMultiplicity.1, hMultiplicity.2, ?_, hKer, hDim, ?_, ?_⟩
  · intro k
    refine ⟨one_pow k, hPower k, ?_, ?_⟩
    · simpa only [A, one_pow] using hTrA
    · rw [hPower, Matrix.trace_add, Matrix.trace_smul, hTrN, smul_zero, add_zero]
      exact hTrA
  · intro μ
    exact ⟨hasEigenvalue_of_charpoly_one_square A hCharA μ,
      hasEigenvalue_of_charpoly_one_square B hCharB μ⟩
  · have hDiag : A = Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) := Matrix.diagonal_one.symm
    refine ⟨Pi.basisFun ℂ (Fin 2), fun j => ⟨1, ?_⟩⟩
    change End.HasEigenvector A.toLin' 1 (Pi.basisFun ℂ (Fin 2) j)
    rw [hDiag]
    exact hasEigenvector_toLin'_diagonal (fun _ : Fin 2 => (1 : ℂ)) j
  · rintro ⟨b, hb⟩
    have hTop : g.eigenspace 1 = ⊤ := (Submodule.eq_top_iff_forall_basis_mem b).mpr fun j => by
      obtain ⟨μ, hj⟩ := hb j
      have hμ : μ = 1 := (hasEigenvalue_of_charpoly_one_square B hCharB μ).mp
        (End.hasEigenvalue_of_hasEigenvector hj)
      exact hμ ▸ hj.1
    rw [hTop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hDim
    omega

end MathLibrary.LinearAlgebra
