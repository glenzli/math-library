import MathLibrary.InvariantTheory.BinaryQuadraticOrbits
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Basic

open scoped Matrix

namespace MathLibrary.InvariantTheory

open Matrix MvPolynomial

noncomputable section

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The polynomial algebra in the three ordinary coefficients of a binary quadratic form. -/
abbrev BinaryQuadraticCoefficientRing (K : Type*) [Field K] := MvPolynomial (Fin 3) K

private def binaryQuadraticSubstituteLinearMap (g : SpecialLinearGroup (Fin 2) K) :
    BinaryQuadraticForm K →ₗ[K] BinaryQuadraticForm K where
  toFun f := binaryQuadraticSubstitute f g
  map_add' f h := by
    ext z
    rfl
  map_smul' a f := by
    ext z
    rfl

private def binaryQuadraticCoefficientLinearMap (g : SpecialLinearGroup (Fin 2) K) :
    (Fin 3 → K) →ₗ[K] Fin 3 → K :=
  (binaryQuadraticCoefficients (K := K)).toLinearMap.comp
    ((binaryQuadraticSubstituteLinearMap g).comp (binaryQuadraticCoefficients (K := K)).symm.toLinearMap)

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Polynomial substitution by the actual coefficient transformation induced by the right action. -/
def binaryQuadraticPolynomialSubstitution (g : SpecialLinearGroup (Fin 2) K) :
    BinaryQuadraticCoefficientRing K →ₐ[K] BinaryQuadraticCoefficientRing K :=
  MvPolynomial.aeval (fun i : Fin 3 =>
    ∑ j : Fin 3, C (LinearMap.toMatrix' (binaryQuadraticCoefficientLinearMap g) i j) * X j)

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Evaluating a substituted coordinate polynomial is evaluating on the actually transformed form. -/
theorem eval_binaryQuadraticPolynomialSubstitution (g : SpecialLinearGroup (Fin 2) K)
    (f : BinaryQuadraticForm K) (F : BinaryQuadraticCoefficientRing K) :
    eval (binaryQuadraticCoefficients f) (binaryQuadraticPolynomialSubstitution g F) =
      eval (binaryQuadraticCoefficients (binaryQuadraticSubstitute f g)) F := by
  have h : (MvPolynomial.aeval (binaryQuadraticCoefficients f)).comp (binaryQuadraticPolynomialSubstitution g) =
      MvPolynomial.aeval (binaryQuadraticCoefficients (binaryQuadraticSubstitute f g)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, binaryQuadraticPolynomialSubstitution, MvPolynomial.aeval_X,
      MvPolynomial.aeval_eq_eval, map_sum, map_mul, eval_C]
    change (LinearMap.toMatrix' (binaryQuadraticCoefficientLinearMap g) *ᵥ binaryQuadraticCoefficients f) i =
      binaryQuadraticCoefficients (binaryQuadraticSubstitute f g) i
    rw [LinearMap.toMatrix'_mulVec]
    simp [binaryQuadraticCoefficientLinearMap, binaryQuadraticSubstituteLinearMap]
  exact DFunLike.congr_fun h F

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The polynomial pullback of the right substitution gives the corresponding left action law. -/
theorem binaryQuadraticPolynomialSubstitution_mul [Infinite K]
    (g h : SpecialLinearGroup (Fin 2) K) :
    binaryQuadraticPolynomialSubstitution (g * h) =
      (binaryQuadraticPolynomialSubstitution g).comp (binaryQuadraticPolynomialSubstitution h) := by
  apply AlgHom.ext
  intro F
  apply MvPolynomial.funext
  intro c
  obtain ⟨f, rfl⟩ := (binaryQuadraticCoefficients (K := K)).surjective c
  simp only [AlgHom.comp_apply, eval_binaryQuadraticPolynomialSubstitution, binaryQuadraticSubstitute_mul]

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Polynomial substitution by the identity matrix is the identity map. -/
theorem binaryQuadraticPolynomialSubstitution_one [Infinite K] :
    binaryQuadraticPolynomialSubstitution (1 : SpecialLinearGroup (Fin 2) K) =
      AlgHom.id K (BinaryQuadraticCoefficientRing K) := by
  apply AlgHom.ext
  intro F
  apply MvPolynomial.funext
  intro c
  obtain ⟨f, rfl⟩ := (binaryQuadraticCoefficients (K := K)).surjective c
  have hf : binaryQuadraticSubstitute f 1 = f := by
    ext z
    simp [binaryQuadraticSubstitute_apply]
  rw [eval_binaryQuadraticPolynomialSubstitution, hf]
  rfl

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The invariants are a subalgebra of the actual polynomial ring on the form coefficients. -/
def binaryQuadraticPolynomialInvariants (K : Type*) [Field K] [NeZero (2 : K)] :
    Subalgebra K (BinaryQuadraticCoefficientRing K) where
  carrier := {F | ∀ g : SpecialLinearGroup (Fin 2) K, binaryQuadraticPolynomialSubstitution g F = F}
  zero_mem' g := map_zero _
  one_mem' g := map_one _
  add_mem' hF hH g := by rw [map_add, hF g, hH g]
  mul_mem' hF hH g := by rw [map_mul, hF g, hH g]
  algebraMap_mem' r g := (binaryQuadraticPolynomialSubstitution g).commutes r

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Over an infinite field, polynomial invariance and invariance on every actual form agree. -/
theorem mem_binaryQuadraticPolynomialInvariants_iff [Infinite K] (F : BinaryQuadraticCoefficientRing K) :
    F ∈ binaryQuadraticPolynomialInvariants K ↔
      ∀ (g : SpecialLinearGroup (Fin 2) K) (f : BinaryQuadraticForm K),
        eval (binaryQuadraticCoefficients (binaryQuadraticSubstitute f g)) F =
          eval (binaryQuadraticCoefficients f) F := by
  constructor
  · intro h g f
    rw [← eval_binaryQuadraticPolynomialSubstitution, h g]
  · intro h g
    apply MvPolynomial.funext
    intro c
    obtain ⟨f, rfl⟩ := (binaryQuadraticCoefficients (K := K)).surjective c
    rw [eval_binaryQuadraticPolynomialSubstitution, h g f]

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The actual discriminant polynomial B² − 4AC in the ordinary coefficient chart. -/
def binaryQuadraticDiscriminantPolynomial (K : Type*) [Field K] :
    BinaryQuadraticCoefficientRing K :=
  X 1 ^ 2 - C 4 * X 0 * X 2

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The coordinate polynomial evaluates to the discriminant of the actual quadratic form. -/
theorem eval_binaryQuadraticDiscriminantPolynomial (f : BinaryQuadraticForm K) :
    eval (binaryQuadraticCoefficients f) (binaryQuadraticDiscriminantPolynomial K) =
      binaryQuadraticDiscriminant f := by
  simp only [binaryQuadraticDiscriminantPolynomial, binaryQuadraticDiscriminant, map_sub,
    map_pow, map_mul, eval_X, eval_C]

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Pullback of a univariate polynomial by the actual discriminant. -/
def binaryQuadraticDiscriminantPullback (K : Type*) [Field K] :
    Polynomial K →ₐ[K] BinaryQuadraticCoefficientRing K :=
  Polynomial.aeval (binaryQuadraticDiscriminantPolynomial K)

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The discriminant pullback evaluates by first taking the form's discriminant. -/
theorem eval_binaryQuadraticDiscriminantPullback (f : BinaryQuadraticForm K) (p : Polynomial K) :
    eval (binaryQuadraticCoefficients f) (binaryQuadraticDiscriminantPullback K p) =
      p.eval (binaryQuadraticDiscriminant f) := by
  change MvPolynomial.aeval (binaryQuadraticCoefficients f) (binaryQuadraticDiscriminantPullback K p) = _
  rw [binaryQuadraticDiscriminantPullback, ← AlgHom.comp_apply, ← Polynomial.aeval_algHom,
    MvPolynomial.aeval_eq_eval, eval_binaryQuadraticDiscriminantPolynomial]
  rfl

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Every polynomial expression in the discriminant is an invariant polynomial. -/
theorem binaryQuadraticDiscriminantPullback_mem_invariants [Infinite K] (p : Polynomial K) :
    binaryQuadraticDiscriminantPullback K p ∈ binaryQuadraticPolynomialInvariants K := by
  apply (mem_binaryQuadraticPolynomialInvariants_iff _).mpr
  intro g f
  rw [eval_binaryQuadraticDiscriminantPullback, eval_binaryQuadraticDiscriminantPullback,
    binaryQuadraticDiscriminant_substitute]

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Restriction of a coefficient polynomial to the actual line of forms txy. -/
def binaryQuadraticRestrictXY (K : Type*) [Field K] :
    BinaryQuadraticCoefficientRing K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (![0, Polynomial.X, 0] : Fin 3 → Polynomial K)

private theorem binaryQuadraticCoefficients_XY (t : K) :
    binaryQuadraticCoefficients (binaryQuadraticXY t) = ![0, t, 0] :=
  (binaryQuadraticCoefficients (K := K)).apply_symm_apply ![0, t, 0]

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Evaluation of the restriction is evaluation at the form txy, with its actual coefficients. -/
theorem eval_binaryQuadraticRestrictXY (t : K) (F : BinaryQuadraticCoefficientRing K) :
    (binaryQuadraticRestrictXY K F).eval t = eval (binaryQuadraticCoefficients (binaryQuadraticXY t)) F := by
  rw [binaryQuadraticCoefficients_XY]
  have h : (Polynomial.aeval t).comp (binaryQuadraticRestrictXY K) =
      MvPolynomial.aeval (![0, t, 0] : Fin 3 → K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, binaryQuadraticRestrictXY, MvPolynomial.aeval_X]
    fin_cases i <;> simp
  exact DFunLike.congr_fun h F

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-53b9aa2593f3af9f

On the line txy the discriminant pullback is exactly polynomial expansion by two. -/
theorem binaryQuadraticRestrictXY_comp_discriminantPullback :
    (binaryQuadraticRestrictXY K).comp (binaryQuadraticDiscriminantPullback K) =
      Polynomial.expand K 2 := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, binaryQuadraticDiscriminantPullback, Polynomial.aeval_X,
    Polynomial.expand_X, binaryQuadraticDiscriminantPolynomial, binaryQuadraticRestrictXY, map_sub,
    map_pow, map_mul, MvPolynomial.aeval_X]
  simp

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-53b9aa2593f3af9f

The discriminant is algebraically independent: its univariate pullback is injective. -/
theorem binaryQuadraticDiscriminantPullback_injective :
    Function.Injective (binaryQuadraticDiscriminantPullback K) := by
  intro p q h
  have h' := congrArg (binaryQuadraticRestrictXY K) h
  change ((binaryQuadraticRestrictXY K).comp (binaryQuadraticDiscriminantPullback K)) p =
    ((binaryQuadraticRestrictXY K).comp (binaryQuadraticDiscriminantPullback K)) q at h'
  rw [binaryQuadraticRestrictXY_comp_discriminantPullback] at h'
  exact (Polynomial.expand_injective (by decide : 0 < 2)) h'

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-53b9aa2593f3af9f

No nonzero univariate polynomial over the coefficient field vanishes at the discriminant. -/
theorem binaryQuadraticDiscriminant_transcendental :
    Transcendental K (binaryQuadraticDiscriminantPolynomial K) :=
  (transcendental_iff_injective (R := K)).mpr binaryQuadraticDiscriminantPullback_injective

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The matrix J, regarded as a determinant-one element for variable substitution. -/
def binaryQuadraticSLJ (K : Type*) [Field K] : SpecialLinearGroup (Fin 2) K :=
  ⟨binaryQuadraticJ K, by norm_num [binaryQuadraticJ, Matrix.det_fin_two]⟩

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The determinant-one element J takes the form txy to -txy. -/
theorem binaryQuadraticXY_substitute_J (t : K) :
    binaryQuadraticSubstitute (binaryQuadraticXY t) (binaryQuadraticSLJ K) =
      binaryQuadraticXY (-t) := by
  ext z
  simp [binaryQuadraticSubstitute_apply, binaryQuadraticXY, binaryQuadraticOfCoefficients_apply,
    binaryQuadraticSLJ, binaryQuadraticJ, dotProduct, Fin.sum_univ_two]
  ring

private theorem polynomial_expand_contract_two_of_eval_even [Infinite K] {h : Polynomial K}
    (he : ∀ t, h.eval (-t) = h.eval t) :
    Polynomial.expand K 2 (Polynomial.contract 2 h) = h := by
  have hp : h.comp (-Polynomial.X) = h := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] using he t
  ext n
  rw [Polynomial.coeff_expand (by decide : 0 < 2), Polynomial.coeff_contract (by decide : 2 ≠ 0)]
  by_cases hn : 2 ∣ n
  · simp [hn, Nat.div_mul_cancel hn]
  · have ho : Odd n := Nat.not_even_iff_odd.mp (fun h => hn (even_iff_two_dvd.mp h))
    have hcoeff := congrArg (fun f : Polynomial K => f.coeff n) hp
    change (h.comp (-Polynomial.X)).coeff n = h.coeff n at hcoeff
    rw [show (-Polynomial.X : Polynomial K) = Polynomial.C (-1) * Polynomial.X by simp,
      Polynomial.comp_C_mul_X_coeff, ho.neg_one_pow, mul_neg_one] at hcoeff
    have hzero : (2 : K) * h.coeff n = 0 := by linear_combination -hcoeff
    rw [if_neg hn]
    exact ((mul_eq_zero.mp hzero).resolve_left (NeZero.ne _)).symm

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The restriction of an invariant has a unique polynomial expression in the square of t. -/
theorem binaryQuadraticInvariant_restrictXY_existsUnique [Infinite K]
    {F : BinaryQuadraticCoefficientRing K} (hF : F ∈ binaryQuadraticPolynomialInvariants K) :
    ∃! p : Polynomial K, Polynomial.expand K 2 p = binaryQuadraticRestrictXY K F := by
  let h := binaryQuadraticRestrictXY K F
  have he (t : K) : h.eval (-t) = h.eval t := by
    change (binaryQuadraticRestrictXY K F).eval (-t) = (binaryQuadraticRestrictXY K F).eval t
    rw [eval_binaryQuadraticRestrictXY, eval_binaryQuadraticRestrictXY,
      ← binaryQuadraticXY_substitute_J]
    exact (mem_binaryQuadraticPolynomialInvariants_iff F).mp hF _ _
  have hp := polynomial_expand_contract_two_of_eval_even he
  exact ⟨Polynomial.contract 2 h, hp, fun q hq =>
    Polynomial.expand_injective (by decide : 0 < 2) (hq.trans hp.symm)⟩

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-53b9aa2593f3af9f

Agreement off the discriminant zero locus is enough for equality of coordinate polynomials. -/
theorem binaryQuadraticPolynomial_eq_of_eval_eq_on_nonzero_discriminant [Infinite K]
    {F H : BinaryQuadraticCoefficientRing K}
    (h : ∀ c, eval c (binaryQuadraticDiscriminantPolynomial K) ≠ 0 → eval c F = eval c H) :
    F = H := by
  let Δ := binaryQuadraticDiscriminantPolynomial K
  have hΔ : Δ ≠ 0 := by
    intro hz
    have hh := congrArg (eval (![0, 1, 0] : Fin 3 → K)) hz
    simp [Δ, binaryQuadraticDiscriminantPolynomial] at hh
  have hprod : Δ * (F - H) = 0 := by
    apply MvPolynomial.funext
    intro c
    rw [map_mul, map_sub, map_zero]
    by_cases hz : eval c Δ = 0
    · rw [hz, zero_mul]
    · rw [h c hz, sub_self, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hΔ)

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Each actual binary quadratic invariant polynomial has a unique discriminant representation. -/
theorem binaryQuadraticInvariant_existsUnique_discriminantPullback [IsAlgClosed K]
    {F : BinaryQuadraticCoefficientRing K} (hF : F ∈ binaryQuadraticPolynomialInvariants K) :
    ∃! p : Polynomial K, binaryQuadraticDiscriminantPullback K p = F := by
  obtain ⟨p, hp, _⟩ := binaryQuadraticInvariant_restrictXY_existsUnique hF
  have heval (t : K) : (binaryQuadraticRestrictXY K F).eval t = p.eval (t ^ 2) := by
    rw [← hp, Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
  have hEq : F = binaryQuadraticDiscriminantPullback K p := by
    apply binaryQuadraticPolynomial_eq_of_eval_eq_on_nonzero_discriminant
    intro c hc
    obtain ⟨f, rfl⟩ := (binaryQuadraticCoefficients (K := K)).surjective c
    rw [eval_binaryQuadraticDiscriminantPolynomial] at hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (binaryQuadraticDiscriminant f) (by decide : 0 < 2)
    have hf : f ∈ binaryQuadraticDiscriminantFiber (binaryQuadraticDiscriminant f) := rfl
    rw [binaryQuadraticDiscriminantFiber_nonzero_eq_orbit hc ht] at hf
    obtain ⟨g, rfl⟩ := hf
    rw [(mem_binaryQuadraticPolynomialInvariants_iff F).mp hF g (binaryQuadraticXY t),
      ← eval_binaryQuadraticRestrictXY t, heval, eval_binaryQuadraticDiscriminantPullback,
      binaryQuadraticDiscriminant_substitute, binaryQuadraticXY, binaryQuadraticDiscriminant_ofCoefficients]
    simp
  exact ⟨p, hEq.symm, fun q hq => binaryQuadraticDiscriminantPullback_injective (hq.trans hEq)⟩

/-- Math Workspace anchor: h-53b9aa2593f3af9f

Theorem 16.3. The invariant subalgebra is exactly the subalgebra generated by the discriminant. -/
theorem binaryQuadraticPolynomialInvariants_eq_adjoin_discriminant [IsAlgClosed K] :
    binaryQuadraticPolynomialInvariants K =
      Algebra.adjoin K ({binaryQuadraticDiscriminantPolynomial K} : Set (BinaryQuadraticCoefficientRing K)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  apply le_antisymm
  · intro F hF
    obtain ⟨p, hp, _⟩ := binaryQuadraticInvariant_existsUnique_discriminantPullback hF
    exact ⟨p, hp⟩
  · rintro _ ⟨p, rfl⟩
    exact binaryQuadraticDiscriminantPullback_mem_invariants p

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The invariant algebra itself is a polynomial algebra in the actual discriminant. -/
def binaryQuadraticInvariantAlgEquiv [IsAlgClosed K] :
    Polynomial K ≃ₐ[K] binaryQuadraticPolynomialInvariants K :=
  AlgEquiv.ofBijective
    ((binaryQuadraticDiscriminantPullback K).codRestrict _ binaryQuadraticDiscriminantPullback_mem_invariants)
    ⟨fun p q h => binaryQuadraticDiscriminantPullback_injective (congrArg Subtype.val h),
      fun F => by
        obtain ⟨p, h, _⟩ := binaryQuadraticInvariant_existsUnique_discriminantPullback F.property
        exact ⟨p, Subtype.ext h⟩⟩

/-- Math Workspace anchor: h-53b9aa2593f3af9f

The free polynomial generator is sent to the actual ordinary discriminant. -/
theorem binaryQuadraticInvariantAlgEquiv_X [IsAlgClosed K] :
    (binaryQuadraticInvariantAlgEquiv (K := K) Polynomial.X : BinaryQuadraticCoefficientRing K) =
      binaryQuadraticDiscriminantPolynomial K :=
  Polynomial.aeval_X _

end

end MathLibrary.InvariantTheory
