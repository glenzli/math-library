import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Unramified.Field

/-! A finite quadratic system with an invertible Jacobian has algebraic coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace MathLibrary.MathematicalComputerScience.ContextFree

open Matrix

variable {I R S : Type*} [Fintype I] [DecidableEq I]

/-- Math Workspace anchor: h-9fa2abc567f220f5 (quadraticJacobian). -/
def quadraticJacobian [CommRing R] (terms : I → Finset (I × I)) (point : I → R) :
    Matrix I I R :=
  fun i j => (1 : Matrix I I R) i j -
    ∑ pair ∈ terms i, ((if j = pair.2 then point pair.1 else 0) +
      (if j = pair.1 then point pair.2 else 0))

omit [Fintype I] in
/-- Math Workspace anchor: h-9fa2abc567f220f5 (quadraticJacobian_map). -/
theorem quadraticJacobian_map [CommRing R] [CommRing S] (f : R →+* S)
    (terms : I → Finset (I × I)) (point : I → R) :
    (quadraticJacobian terms point).map f = quadraticJacobian terms (fun i => f (point i)) := by
  ext i j
  simp [quadraticJacobian,apply_ite f,map_sum,Matrix.one_apply]

private def matrixAction [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : Matrix I I R) (v : I → M) (i : I) : M :=
  ∑ j, A i j • v j

omit [DecidableEq I] in
private theorem matrixAction_mul [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (A B : Matrix I I R) (v : I → M) :
    matrixAction (A * B) v = matrixAction A (matrixAction B v) := by
  funext i
  simp only [matrixAction,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,SemigroupAction.mul_smul]
  exact Finset.sum_comm

private theorem matrixAction_one [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (v : I → M) : matrixAction (1 : Matrix I I R) v = v := by
  funext i
  simp [matrixAction,Matrix.one_apply,ite_smul]

private theorem matrixAction_quad [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (terms : I → Finset (I × I)) (point : I → R) (v : I → M) (i : I) :
    matrixAction (quadraticJacobian terms point) v i =
      v i - ∑ pair ∈ terms i, (point pair.1 • v pair.2 + point pair.2 • v pair.1) := by
  simp only [matrixAction,quadraticJacobian,sub_smul,Finset.sum_sub_distrib,Finset.sum_smul]
  congr 1
  · simp [Matrix.one_apply,ite_smul]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro pair _
    simp [add_smul,ite_smul,Finset.sum_add_distrib]

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Math Workspace anchor: h-9fa2abc567f220f5 (derivation_vanishes_on_quadratic_system). -/
theorem derivation_vanishes_on_quadratic_system {M : Type*} [AddCommGroup M] [Module L M] [Module K M]
    (D : Derivation K L M) (terms : I → Finset (I × I)) (point : I → L) (constant : I → K)
    (balance : ∀ i, point i = algebraMap K L (constant i) +
      ∑ pair ∈ terms i, point pair.1 * point pair.2)
    (determinant : (quadraticJacobian terms point).det ≠ 0) :
    ∀ i, D (point i) = 0 := by
  let jac := quadraticJacobian terms point
  let v := fun i => D (point i)
  have killed : matrixAction jac v = 0 := by
    funext i
    change matrixAction (quadraticJacobian terms point) v i = 0
    rw [matrixAction_quad,sub_eq_zero]
    have differentiated := congrArg D (balance i)
    simpa only [v,map_add,map_sum,Derivation.map_algebraMap,zero_add,Derivation.leibniz] using differentiated
  have inverse : jac⁻¹ * jac = 1 :=
    Matrix.nonsing_inv_mul jac (isUnit_iff_ne_zero.mpr determinant)
  have zeroVector : v = 0 := calc
    v = matrixAction (jac⁻¹ * jac) v := by rw [inverse,matrixAction_one]
    _ = matrixAction jac⁻¹ (matrixAction jac v) := matrixAction_mul _ _ _
    _ = 0 := by
      rw [killed]
      funext i
      simp [matrixAction]
  exact fun i => congrFun zeroVector i

/-- Math Workspace anchor: h-9fa2abc567f220f5 (nonsingular_quadratic_system_algebraic). -/
theorem nonsingular_quadratic_system_algebraic (terms : I → Finset (I × I))
    (point : I → L) (constant : I → K)
    (balance : ∀ i, point i = algebraMap K L (constant i) +
      ∑ pair ∈ terms i, point pair.1 * point pair.2)
    (determinant : (quadraticJacobian terms point).det ≠ 0) :
    ∀ i, IsAlgebraic K (point i) := by
  classical
  let E := IntermediateField.adjoin K (Set.range point)
  let pointE : I → E := fun i => ⟨point i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  letI : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr
    ⟨Finset.univ.image point,by simp [E]⟩
  have balanceE (i : I) : pointE i = algebraMap K E (constant i) +
      ∑ pair ∈ terms i, pointE pair.1 * pointE pair.2 := by
    apply E.val.injective
    simpa only [map_add,map_sum,map_mul,AlgHom.commutes] using balance i
  have determinantE : (quadraticJacobian terms pointE).det ≠ 0 := by
    intro zero
    apply determinant
    have same : (quadraticJacobian terms pointE).map E.val = quadraticJacobian terms point :=
      quadraticJacobian_map E.val.toRingHom terms pointE
    calc
      (quadraticJacobian terms point).det =
          (E.val.toRingHom.mapMatrix (quadraticJacobian terms pointE)).det := congrArg Matrix.det same.symm
      _ = E.val.toRingHom (quadraticJacobian terms pointE).det :=
        (RingHom.map_det E.val.toRingHom _).symm
      _ = 0 := by rw [zero,map_zero]
  let D := KaehlerDifferential.D K E
  have generators := derivation_vanishes_on_quadratic_system D terms pointE constant balanceE determinantE
  let constants : IntermediateField K E :=
    { carrier := {x | D x = 0}
      zero_mem' := map_zero D
      one_mem' := D.map_one_eq_zero
      add_mem' := fun hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [map_add,hx,hy,zero_add]
      mul_mem' := fun hx hy => by
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [D.leibniz,hx,hy,smul_zero,smul_zero,zero_add]
      inv_mem' := fun _ hx => by
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [D.leibniz_inv,hx,smul_zero]
      algebraMap_mem' := D.map_algebraMap }
  have contained : E ≤ constants.map E.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨pointE i,generators i,rfl⟩
  have all (x : E) : D x = 0 := by
    have member : (x : L) ∈ constants.map E.val := contained x.property
    obtain ⟨y,hy,equal⟩ := member
    have same : y = x := E.val.injective equal
    rw [← same]
    exact hy
  letI : Algebra.FormallyUnramified K E := by
    constructor
    have allInBot : (⊤ : Submodule E (KaehlerDifferential K E)) ≤ ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
      rintro _ ⟨x,rfl⟩
      exact (Submodule.mem_bot E).mpr (all x)
    exact (subsingleton_iff_forall_eq 0).mpr fun x => (Submodule.mem_bot E).mp (allInBot Submodule.mem_top)
  letI : Algebra.IsSeparable K E := (Algebra.FormallyUnramified.iff_isSeparable K E).mp inferInstance
  intro i
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) (pointE i)).algHom E.val

end MathLibrary.MathematicalComputerScience.ContextFree
