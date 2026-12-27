import MathLibrary.LinearAlgebra.SchurForms
import MathLibrary.LinearAlgebra.MatrixFunctionDerivatives
import Mathlib.Analysis.Convex.Birkhoff

namespace MathLibrary.LinearAlgebra

open Finset Matrix Polynomial
open MatrixFunctionDerivatives PolarDecomposition
open scoped BigOperators Matrix Matrix.Norms.Frobenius

private theorem charpoly_factorization_of_root_enumeration {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {a : Fin n → ℂ} (ha : A.charpoly.roots = (List.ofFn a : Multiset ℂ)) :
    A.charpoly = ∏ i, (X - C (a i)) := by
  calc
    A.charpoly = (A.charpoly.roots.map (fun z => X - C z)).prod :=
      (IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic
    _ = _ := by
      rw [ha, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, Fin.prod_ofFn]
      rfl

private theorem roots_of_charpoly_factorization {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {a : Fin n → ℂ} (h : A.charpoly = ∏ i, (X - C (a i))) :
    A.charpoly.roots = (List.ofFn a : Multiset ℂ) := by
  rw [h, Polynomial.roots_prod]
  · simp [Fin.univ_val_map]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Any enumeration of the actual characteristic roots of a normal complex matrix, with
multiplicity, can be realized in a unitary diagonalization.
Math Workspace anchor: h-06ce44e0c8c5b589 -/
theorem exists_unitary_diagonalization_of_charpoly_roots {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ * A = A * Aᴴ)
    {a : Fin n → ℂ} (ha : A.charpoly.roots = (List.ofFn a : Multiset ℂ)) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, A = U.val * Matrix.diagonal a * U.valᴴ := by
  let hPoly := charpoly_factorization_of_root_enumeration ha
  obtain ⟨U, T, hU, hAT, hT, hTri, hDiag⟩ := ordered_complex_schur A a hPoly
  obtain ⟨_, hDefNormal, hDefMass⟩ := complex_schur_frobenius_deficit A a hPoly
  let f (i j : Fin n) : ℝ := if i < j then ‖T i j‖ ^ 2 else 0
  have hf (i j : Fin n) : 0 ≤ f i j := by
    dsimp only [f]
    split_ifs <;> positivity
  have hZero : (∑ i, ∑ j, f i j) = 0 :=
    (hDefMass U T hU hT hTri hDiag).symm.trans (hDefNormal.mpr hA)
  have hEq : T = Matrix.diagonal a := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hRow := (sum_eq_zero_iff_of_nonneg
        (fun k (_ : k ∈ Finset.univ) => sum_nonneg fun l _ => hf k l)).mp hZero i (Finset.mem_univ i)
      have hj := (sum_eq_zero_iff_of_nonneg (fun l (_ : l ∈ Finset.univ) => hf i l)).mp
        hRow j (Finset.mem_univ j)
      rw [Matrix.diagonal_apply_ne _ h.ne]
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by simpa only [f, if_pos h] using hj))
    · rw [Matrix.diagonal_apply_eq, hDiag]
    · rw [Matrix.diagonal_apply_ne _ h.ne', hTri h]
  exact ⟨⟨U, hU⟩, hAT.trans (by rw [hEq])⟩

/-- Squared coordinate overlaps between two unitary bases. -/
noncomputable def unitary_overlap_weights {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ‖(U.valᴴ * V.val) i j‖ ^ 2

/-- The overlap of two complete unitary bases is doubly stochastic.
Math Workspace anchor: h-06ce44e0c8c5b589 -/
theorem unitary_overlap_weights_doubly_stochastic {n : ℕ}
    (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    unitary_overlap_weights U V ∈ doublyStochastic ℝ (Fin n) := by
  let W := U.valᴴ * V.val
  have hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ := mul_mem (Unitary.star_mem U.property) V.property
  have hRow : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hCol : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => sq_nonneg _, ?_, ?_⟩
  · intro i
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i i).re) hRow
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq,
      Complex.one_re, unitary_overlap_weights, W] using h
  · intro j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M j j).re) hCol
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Matrix.one_apply_eq,
      Complex.one_re, unitary_overlap_weights, W] using h

/-- The Frobenius difference of two unitary spectral decompositions equals their weighted
spectral cost. Math Workspace anchor: h-06ce44e0c8c5b589 -/
theorem normal_spectral_overlap_frobenius_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (U V : Matrix.unitaryGroup (Fin n) ℂ) {a b : Fin n → ℂ}
    (hA : A = U.val * Matrix.diagonal a * U.valᴴ)
    (hB : B = V.val * Matrix.diagonal b * V.valᴴ) :
    ‖A - B‖ ^ 2 = ∑ i, ∑ j, unitary_overlap_weights U V i j * ‖a i - b j‖ ^ 2 := by
  let W := U.valᴴ * V.val
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hV : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have hLeft : U.valᴴ * A * V.val = Matrix.diagonal a * W := by
    rw [hA]
    calc
      _ = (U.valᴴ * U.val) * Matrix.diagonal a * W := by simp only [W, Matrix.mul_assoc]
      _ = _ := by rw [hU, one_mul]
  have hRight : U.valᴴ * B * V.val = W * Matrix.diagonal b := by
    rw [hB]
    calc
      _ = W * Matrix.diagonal b * (V.valᴴ * V.val) := by simp only [W, Matrix.mul_assoc]
      _ = _ := by rw [hV, mul_one]
  have hMix : U.valᴴ * (A - B) * V.val = Matrix.diagonal a * W - W * Matrix.diagonal b := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hLeft, hRight]
  calc
    _ = ‖U.valᴴ * (A - B) * V.val‖ ^ 2 := by
      simpa only [frobeniusSq_eq_norm_sq] using (frobeniusSq_unitary_coordinates U V (A - B)).symm
    _ = _ := by
      rw [(complex_frobenius_sq _).1]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hMix, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (W i j) (b j),
        ← sub_mul, norm_mul, mul_pow, mul_comm]
      rfl

private def spectral_cost {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun P := ∑ i, ∑ j, P i j * C i j
  map_add' P Q := by simp only [Matrix.add_apply, add_mul, sum_add_distrib]
  map_smul' r P := by
    simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

private theorem spectral_cost_permutation {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : spectral_cost C (σ.permMatrix ℝ) = ∑ i, C i (σ i) := by
  change (∑ i, ∑ j, (σ.permMatrix ℝ) i j * C i j) = _
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro j _ h
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm h]
  · exact fun hi => (hi (mem_univ _)).elim

private theorem exists_permutation_cost_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ doublyStochastic ℝ (Fin n)) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ : Equiv.Perm (Fin n), (∑ i, C i (σ i)) ≤ ∑ i, ∑ j, P i j * C i j := by
  classical
  by_contra! h
  let f := spectral_cost C
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := f ⁻¹' Set.Ioi (f P)
  have hConv : Convex ℝ S := (convex_Ioi (f P)).linear_preimage f
  have hPerm : {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} ⊆ S := by
    rintro _ ⟨σ, rfl⟩
    change f P < f (σ.permMatrix ℝ)
    rw [spectral_cost_permutation C σ]
    exact h σ
  have hHull : P ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} := by
    rwa [← doublyStochastic_eq_convexHull_permMatrix]
  exact (lt_irrefl (f P)) ((convexHull_min hPerm hConv) hHull)

/-- The Hoffman–Wielandt inequality holds for every enumeration of the actual characteristic
roots of the two normal matrices, with algebraic multiplicities.
Math Workspace anchor: h-06c9597aa42975ab -/
theorem hoffman_wielandt {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ * A = A * Aᴴ) (hB : Bᴴ * B = B * Bᴴ) {a b : Fin n → ℂ}
    (ha : A.charpoly.roots = (List.ofFn a : Multiset ℂ))
    (hb : B.charpoly.roots = (List.ofFn b : Multiset ℂ)) :
    ∃ σ : Equiv.Perm (Fin n), (∑ i, ‖a i - b (σ i)‖ ^ 2) ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨U, hU⟩ := exists_unitary_diagonalization_of_charpoly_roots hA ha
  obtain ⟨V, hV⟩ := exists_unitary_diagonalization_of_charpoly_roots hB hb
  rw [normal_spectral_overlap_frobenius_eq U V hU hV]
  exact exists_permutation_cost_le (unitary_overlap_weights_doubly_stochastic U V)
    (fun i j => ‖a i - b j‖ ^ 2)

/-- A matching exists between actual full characteristic-root enumerations of any two normal
complex matrices. Math Workspace anchor: h-06c9597aa42975ab -/
theorem exists_hoffman_wielandt_matching {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ * A = A * Aᴴ) (hB : Bᴴ * B = B * Bᴴ) :
    ∃ (a b : Fin n → ℂ) (σ : Equiv.Perm (Fin n)),
      A.charpoly.roots = (List.ofFn a : Multiset ℂ) ∧
      B.charpoly.roots = (List.ofFn b : Multiset ℂ) ∧
      (∑ i, ‖a i - b (σ i)‖ ^ 2) ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨_, T, _, _, _, _, hPolyA⟩ := complex_schur A
  obtain ⟨_, S, _, _, _, _, hPolyB⟩ := complex_schur B
  have ha := roots_of_charpoly_factorization hPolyA
  have hb := roots_of_charpoly_factorization hPolyB
  obtain ⟨σ, hσ⟩ := hoffman_wielandt hA hB ha hb
  exact ⟨fun i => T i i, fun i => S i i, σ, ha, hb, hσ⟩

end MathLibrary.LinearAlgebra
