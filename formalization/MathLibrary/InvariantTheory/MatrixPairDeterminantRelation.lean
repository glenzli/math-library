import MathLibrary.InvariantTheory.MatrixPairPolarization
import MathLibrary.InvariantTheory.PairingZariskiClosedOrbit
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace MathLibrary.InvariantTheory

open MvPolynomial Matrix Module

variable {K : Type*} [Field K] {p n q : ℕ}

/-- Math Workspace anchor: h-1f24c91bc65c8470

The determinant of the square matrix whose entries are independent coordinate variables. -/
noncomputable def genericSquareDeterminant (K : Type*) [Field K] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) K :=
  Matrix.det (Matrix.of fun i j : Fin m => X (i, j))

/-- Math Workspace anchor: h-1f24c91bc65c8470

Evaluation of the generic determinant gives the determinant of the matrix of coordinates. -/
theorem eval_genericSquareDeterminant (m : ℕ) (A : Matrix (Fin m) (Fin m) K) :
    eval (fun ij : Fin m × Fin m => A ij.1 ij.2) (genericSquareDeterminant K m) = A.det := by
  rw [genericSquareDeterminant, RingHom.map_det]
  congr 1
  ext i j
  exact eval_X (i, j)

/-- Math Workspace anchor: h-1f24c91bc65c8470

Evaluation at the identity matrix witnesses that the determinant polynomial is nonzero. -/
theorem genericSquareDeterminant_ne_zero (K : Type*) [Field K] (m : ℕ) :
    genericSquareDeterminant K m ≠ 0 := by
  intro h
  have H := eval_genericSquareDeterminant m (1 : Matrix (Fin m) (Fin m) K)
  simp [h] at H

/-- Math Workspace anchor: h-1f24c91bc65c8470

Every variable in the generic determinant has degree at most one. -/
theorem genericSquareDeterminant_degreeOf_le_one (K : Type*) [Field K] (m : ℕ)
    (x : Fin m × Fin m) : (genericSquareDeterminant K m).degreeOf x ≤ 1 := by
  classical
  rw [genericSquareDeterminant, Matrix.det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro σ _
  let c : ℤ := Equiv.Perm.sign σ
  change degreeOf x ((c : MvPolynomial (Fin m × Fin m) K) *
    ∏ i : Fin m, X (σ i, i)) ≤ 1
  have hc : (c : MvPolynomial (Fin m × Fin m) K) = C (c : K) :=
    (map_intCast (C : K →+* MvPolynomial (Fin m × Fin m) K) c).symm
  rw [hc, mul_comm]
  apply (degreeOf_mul_C_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  calc
    (∑ i : Fin m, degreeOf x (X (σ i, i) : MvPolynomial (Fin m × Fin m) K)) ≤
        ∑ i : Fin m, if x.2 = i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [degreeOf_X]
      by_cases h : x = (σ i, i)
      · simp [h]
      · simp [h]
    _ = 1 := by simp [Finset.sum_ite_eq]

private theorem squarefree_of_separate_degrees {σ : Type*} {F : MvPolynomial σ K}
    (hF : F ≠ 0) (hdeg : ∀ i : σ, F.degreeOf i ≤ 1) : Squarefree F := by
  intro Q hQ
  obtain ⟨R, heq⟩ := hQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hF (by simpa using heq)
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact hF (by simpa using heq)
  have hQdeg (i : σ) : Q.degreeOf i = 0 := by
    have hi := hdeg i
    rw [heq, degreeOf_mul_eq (mul_ne_zero hQ0 hQ0) hR0, degreeOf_mul_eq hQ0 hQ0] at hi
    omega
  have htotal : Q.totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro e he
    change (∑ i ∈ e.support, e i) ≤ 0
    calc
      (∑ i ∈ e.support, e i) ≤ ∑ _i ∈ e.support, 0 := by
        apply Finset.sum_le_sum
        intro i _
        simpa [hQdeg i] using monomial_le_degreeOf i he
      _ = 0 := by simp
  have hconst : Q = C (coeff 0 Q) := totalDegree_eq_zero_iff_eq_C.mp htotal
  rw [hconst]
  apply IsUnit.map C
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact hQ0 (hconst.trans ((congrArg C h).trans (map_zero C)))

/-- Math Workspace anchor: h-1f24c91bc65c8470

The generic determinant is squarefree, including the size-zero case where it is 1. -/
theorem genericSquareDeterminant_squarefree (K : Type*) [Field K] (m : ℕ) :
    Squarefree (genericSquareDeterminant K m) :=
  squarefree_of_separate_degrees (genericSquareDeterminant_ne_zero K m)
    (genericSquareDeterminant_degreeOf_le_one K m)

/-- Math Workspace anchor: h-1f24c91bc65c8470

Square matrices of size one larger than the inner dimension factor through that
inner dimension exactly when their determinant vanishes. -/
theorem square_matrix_factors_iff_det_eq_zero (C : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (∃ (A : Matrix (Fin n) (Fin (n + 1)) K) (B : Matrix (Fin (n + 1)) (Fin n) K),
      B * A = C) ↔ C.det = 0 := by
  constructor
  · rintro ⟨A, B, rfl⟩
    have h : (B * A).rank ≤ n := (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_width B)
    have hm := (matrix_rank_le_iff_vanishing_minors (B * A) n).mp h
      (Function.Embedding.refl _) (Function.Embedding.refl _)
    exact hm
  · intro hdet
    have hr : C.rank ≤ n := by
      apply (matrix_rank_le_iff_vanishing_minors C n).mpr
      intro r c
      let e := Equiv.ofBijective r ⟨r.injective, Finite.injective_iff_surjective.mp r.injective⟩
      let f := Equiv.ofBijective c ⟨c.injective, Finite.injective_iff_surjective.mp c.injective⟩
      change (C.submatrix e f).det = 0
      change ((C.submatrix e id).submatrix id f).det = 0
      rw [Matrix.det_permute', Matrix.det_permute, hdet, mul_zero, mul_zero]
    have hC : finrank K (Matrix.toLin' C).range ≤ finrank K (Fin n → K) := by
      simpa only [Matrix.toLin'_apply', Matrix.rank, Module.finrank_pi, Fintype.card_fin] using hr
    obtain ⟨A, B, hBA, _, _⟩ :=
      exists_rank_minimal_pairing_factorization (V := Fin n → K) (Matrix.toLin' C) hC
    refine ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' B, ?_⟩
    rw [← LinearMap.toMatrix'_comp B A, hBA, LinearMap.toMatrix'_toLin']

private theorem eval_pullback_at_matrix_pair (A : Matrix (Fin n) (Fin p) K)
    (B : Matrix (Fin q) (Fin n) K) (F : MvPolynomial (Fin q × Fin p) K) :
    eval (pairing_matrix_coordinates (A, B)) (pairing_polynomial_pullback K p n q F) =
      eval (fun ij => (B * A) ij.1 ij.2) F := by
  let z := pairing_matrix_coordinates (A, B)
  change (eval z) (eval₂ C _ F) = _
  rw [MvPolynomial.eval_eval₂]
  have hc : (eval z).comp C = RingHom.id K := by
    ext c
    simp
  rw [hc]
  congr 1
  funext ij
  simp only [map_sum, map_mul, eval_X, Matrix.mul_apply]
  rfl

/-- Math Workspace anchor: h-1f24c91bc65c8470

The coordinate map of all actual products of a square matrix pair with inner
dimension one smaller than the square size. -/
def squarePairingImage (K : Type*) [Field K] (n : ℕ) : Set (Fin (n + 1) × Fin (n + 1) → K) :=
  Set.range fun z : Matrix (Fin n) (Fin (n + 1)) K × Matrix (Fin (n + 1)) (Fin n) K =>
    fun ij => (z.2 * z.1) ij.1 ij.2

/-- Math Workspace anchor: h-1f24c91bc65c8470

The product image in square size `n+1` is the zero set of the generic determinant. -/
theorem squarePairingImage_eq_zeroLocus (K : Type*) [Field K] (n : ℕ) :
    squarePairingImage K n =
      zeroLocus K (Ideal.span {genericSquareDeterminant K (n + 1)}) := by
  rw [zeroLocus_span]
  ext z
  change _ ↔ ∀ P ∈ ({genericSquareDeterminant K (n + 1)} : Set _), aeval z P = 0
  simp only [Set.mem_singleton_iff, forall_eq]
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => z (i, j)
  change z ∈ squarePairingImage K n ↔ eval (fun ij => C ij.1 ij.2)
    (genericSquareDeterminant K (n + 1)) = 0
  rw [eval_genericSquareDeterminant, ← square_matrix_factors_iff_det_eq_zero]
  constructor
  · rintro ⟨⟨A, B⟩, h⟩
    refine ⟨A, B, ?_⟩
    ext i j
    exact congrFun h (i, j)
  · rintro ⟨A, B, h⟩
    exact ⟨(A, B), funext fun ij => congrArg (fun M : Matrix _ _ K => M ij.1 ij.2) h⟩

/-- Math Workspace anchor: h-1f24c91bc65c8470

The kernel of the square-pair polynomial pullback is the vanishing ideal
of its actual product image. -/
theorem square_pairing_pullback_ker_eq_vanishingIdeal (K : Type*) [Field K] [Infinite K]
    (n : ℕ) :
    RingHom.ker (pairing_polynomial_pullback K (n + 1) n (n + 1)) =
      vanishingIdeal K (squarePairingImage K n) := by
  ext F
  rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
  constructor
  · rintro h _ ⟨⟨A, B⟩, rfl⟩
    change eval (fun ij => (B * A) ij.1 ij.2) F = 0
    rw [← eval_pullback_at_matrix_pair, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro z
    obtain ⟨⟨A, B⟩, rfl⟩ := pairing_matrix_coordinates.surjective z
    rw [eval_pullback_at_matrix_pair, map_zero]
    exact h _ ⟨(A, B), rfl⟩

/-- Math Workspace anchor: h-1f24c91bc65c8470

In square size `n+1`, the determinant generates the kernel of polynomial
substitution along the product with inner dimension `n`. -/
theorem square_pairing_pullback_ker_eq_det_span (K : Type*) [Field K] [IsAlgClosed K] [Infinite K]
    (n : ℕ) :
    RingHom.ker (pairing_polynomial_pullback K (n + 1) n (n + 1)) =
      Ideal.span {genericSquareDeterminant K (n + 1)} := by
  rw [square_pairing_pullback_ker_eq_vanishingIdeal, squarePairingImage_eq_zeroLocus,
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  exact (isRadical_iff_span_singleton.mp (genericSquareDeterminant_squarefree K (n + 1)).isRadical).radical

/-- Math Workspace anchor: h-1f24c91bc65c8470

In positive square size over an algebraically closed field, the generic
determinant is prime. -/
theorem genericSquareDeterminant_prime (K : Type*) [Field K] [IsAlgClosed K] [Infinite K] (n : ℕ) :
    Prime (genericSquareDeterminant K (n + 1)) := by
  apply (Ideal.span_singleton_prime (genericSquareDeterminant_ne_zero K (n + 1))).mp
  rw [← square_pairing_pullback_ker_eq_det_span K n]
  exact RingHom.ker_isPrime _

/-- Math Workspace anchor: h-1f24c91bc65c8470

The coordinate invariant ring, regarded as a subalgebra with its usual coefficients. -/
noncomputable def pairingPolynomialInvariantAlgebra (K : Type*) [Field K] (p n q : ℕ) :
    Subalgebra K (PairingPolynomial K p n q) :=
  { pairing_polynomial_invariants K p n q with
    algebraMap_mem' := by
      intro c
      change C c ∈ pairing_polynomial_invariants K p n q
      intro A B g
      change eval (pairing_matrix_coordinates
          ((g : Matrix (Fin n) (Fin n) K) * A, B * (↑(g⁻¹) : Matrix (Fin n) (Fin n) K))) (C c) =
        eval (pairing_matrix_coordinates (A, B)) (C c)
      simp }

private noncomputable def invariantPullback (p n q : ℕ) :
    MvPolynomial (Fin q × Fin p) ℂ →ₐ[ℂ] pairingPolynomialInvariantAlgebra ℂ p n q :=
  let f : MvPolynomial (Fin q × Fin p) ℂ →ₐ[ℂ] PairingPolynomial ℂ p n q :=
    { toRingHom := pairing_polynomial_pullback ℂ p n q
      commutes' r := by simp [pairing_polynomial_pullback, algebraMap_eq] }
  f.codRestrict (pairingPolynomialInvariantAlgebra ℂ p n q) pairing_pullback_mem_polynomial_invariants

private theorem invariantPullback_surjective (p n q : ℕ) :
    Function.Surjective (invariantPullback p n q) := by
  intro F
  have h : (F : PairingPolynomial ℂ p n q) ∈ pairing_polynomial_invariants ℂ p n q := F.property
  obtain ⟨Q, hQ⟩ := (pairing_polynomial_invariant_iff_exists_pullback _).mp h
  exact ⟨Q, Subtype.ext hQ⟩

private theorem invariantPullback_ker (p n q : ℕ) :
    RingHom.ker (invariantPullback p n q).toRingHom =
      RingHom.ker (pairing_polynomial_pullback ℂ p n q) := by
  ext F
  simp only [RingHom.mem_ker]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- Math Workspace anchor: h-1f24c91bc65c8470

Equation (11.1). In square size `n+1`, the invariant algebra is the
polynomial algebra on the pairings modulo the single determinant relation. -/
noncomputable def pairingDeterminantQuotientAlgEquiv (n : ℕ) :
    (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ ⧸
      Ideal.span {genericSquareDeterminant ℂ (n + 1)}) ≃ₐ[ℂ]
      pairingPolynomialInvariantAlgebra ℂ (n + 1) n (n + 1) :=
  (Ideal.quotientEquivAlgOfEq ℂ
    ((invariantPullback_ker (n + 1) n (n + 1)).trans
      (square_pairing_pullback_ker_eq_det_span ℂ n)).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (invariantPullback_surjective (n + 1) n (n + 1)))

/-- Math Workspace anchor: h-1f24c91bc65c8470

The quotient algebra equivalence sends polynomial classes to their actual
pullbacks by matrix composition. -/
theorem pairingDeterminantQuotientAlgEquiv_mk (n : ℕ)
    (F : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) :
    (pairingDeterminantQuotientAlgEquiv n (Ideal.Quotient.mk _ F) :
      PairingPolynomial ℂ (n + 1) n (n + 1)) =
      pairing_polynomial_pullback ℂ (n + 1) n (n + 1) F := by
  rw [pairingDeterminantQuotientAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  have h := Ideal.quotientKerAlgEquivOfSurjective_mk
    (invariantPullback_surjective (n + 1) n (n + 1)) F
  exact congrArg Subtype.val h

/-- Math Workspace anchor: h-1f24c91bc65c8470

The class of the output coordinate `(i,j)` goes to the corresponding entry of
the product of the two generic matrices. -/
theorem pairingDeterminantQuotientAlgEquiv_X (n : ℕ) (i j : Fin (n + 1)) :
    (pairingDeterminantQuotientAlgEquiv n (Ideal.Quotient.mk _ (X (i, j))) :
      PairingPolynomial ℂ (n + 1) n (n + 1)) =
        ∑ k : Fin n, X (Sum.inr (i, k)) * X (Sum.inl (k, j)) := by
  rw [pairingDeterminantQuotientAlgEquiv_mk, pairing_polynomial_pullback, eval₂Hom_X']

end MathLibrary.InvariantTheory
