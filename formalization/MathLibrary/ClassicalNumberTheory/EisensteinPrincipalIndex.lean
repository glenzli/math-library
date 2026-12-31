import MathLibrary.ClassicalNumberTheory.EisensteinProductExample
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open scoped Matrix QuadraticAlgebra

private theorem eisenstein_norm_pos (z : EisensteinInteger) (hz : z≠0) :
    0<QuadraticAlgebra.norm z := by
  rcases z with ⟨a,b⟩
  change 0<a*a+(-1)*a*b-(-1)*b*b
  by_contra! hn
  have ha : a=0 := by
    by_contra ha
    nlinarith [sq_pos_of_ne_zero ha,sq_nonneg b,sq_nonneg (a-b)]
  have hb : b=0 := by
    by_contra hb
    nlinarith [sq_pos_of_ne_zero hb,sq_nonneg a,sq_nonneg (a-b)]
  subst a; subst b
  exact hz rfl

/-- Literal matrix of multiplication in the integer basis (1, omega),
specified by its action on every coordinate pair, and its determinant.
Math Workspace anchor: h-c2dc5876da6790d1 -/
theorem eisenstein_multiplication_matrix (z : EisensteinInteger) :
    (∀ w : EisensteinInteger,
      (![ (z*w).re,(z*w).im] : Fin 2 → ℤ) =
        (!![z.re,-z.im;z.im,z.re-z.im] : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![w.re,w.im]) ∧
      (!![z.re,-z.im;z.im,z.re-z.im] : Matrix (Fin 2) (Fin 2) ℤ).det =
        QuadraticAlgebra.norm z := by
  constructor
  · intro w
    ext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    all_goals ring
  · simp [Matrix.det_fin_two_of,QuadraticAlgebra.norm_def]
    ring

/-- Cardinality of the actual principal-ideal quotient, by the Smith
determinant-index theorem on the underlying integer module, and the
positive norm from the real integer coordinate formula.
Math Workspace anchor: h-c2dc5876da6790d1 -/
theorem eisenstein_principal_ideal_index (z : EisensteinInteger) (hz : z≠0) :
    0<QuadraticAlgebra.norm z ∧
    (Nat.card (EisensteinInteger ⧸ Ideal.span ({z} : Set EisensteinInteger)) : ℤ) =
      QuadraticAlgebra.norm z := by
  classical
  let f : EisensteinInteger →ₗ[ℤ] EisensteinInteger :=
    DistribSMul.toLinearMap ℤ EisensteinInteger z
  let I : Ideal EisensteinInteger := Ideal.span {z}
  have hpos := eisenstein_norm_pos z hz
  have hdet : f.det = QuadraticAlgebra.norm z :=
    QuadraticAlgebra.det_toLinearMap_eq_norm z
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    by_contra h
    have hd0 := (LinearMap.det_eq_zero_iff_ker_ne_bot).mpr h
    rw [hdet] at hd0
    omega
  have hr : f.range = I.restrictScalars ℤ := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      change z*w∈I
      exact Ideal.mem_span_singleton'.mpr ⟨w,mul_comm w z⟩
    · intro hy
      change y∈I at hy
      obtain ⟨w,hw⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨w,by change z*w=y; rw [mul_comm,hw]⟩
  let e : EisensteinInteger ≃ₗ[ℤ] f.range := LinearEquiv.ofInjective f hinj
  have he : f.range.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : EisensteinInteger →+ f.range)=f := by
    apply LinearMap.ext
    intro w
    rfl
  have hc := Submodule.natAbs_det_equiv f.range e
  rw [he,hdet,hr] at hc
  have hc' : Nat.card (EisensteinInteger ⧸ I.restrictScalars ℤ) =
      Nat.card (EisensteinInteger ⧸ I) :=
    Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv ℤ I).toEquiv
  rw [hc'] at hc
  refine ⟨hpos,?_⟩
  change (Nat.card (EisensteinInteger ⧸ I) : ℤ) = _
  rw [← hc,Int.natAbs_of_nonneg hpos.le]

end MathLibrary.ClassicalNumberTheory
