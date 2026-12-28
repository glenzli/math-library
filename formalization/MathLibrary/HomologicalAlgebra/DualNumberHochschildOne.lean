import MathLibrary.HomologicalAlgebra.HochschildBinaryInsertion
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Actual degree-zero and degree-one Hochschild cohomology of the dual
number algebra over an arbitrary field. The coefficient computations are
performed on the genuine polynomial quotient, not on formal symbols. -/
set_option autoImplicit false
open Polynomial
namespace MathLibrary.HomologicalAlgebra.DualNumberHochschildOne
open HochschildBinaryInsertion

noncomputable section
variable (k : Type*) [Field k]

abbrev A := AdjoinRoot ((Polynomial.X : k[X])^2)
def x : A k := AdjoinRoot.root ((Polynomial.X : k[X])^2)

@[simp] theorem x_sq : x k * x k = 0 := by
  rw [← pow_two]
  change (AdjoinRoot.root ((Polynomial.X : k[X])^2))^2 = 0
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

def powerBasis : Module.Basis (Fin 2) k (A k) :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := k) 2)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow]))

theorem powerBasis_apply (i : Fin 2) : powerBasis k i = (x k)^(i : ℕ) := by
  unfold powerBasis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

@[simp] theorem powerBasis_zero : powerBasis k 0 = 1 := by
  rw [powerBasis_apply]
  rfl

@[simp] theorem powerBasis_one : powerBasis k 1 = x k := by
  rw [powerBasis_apply]
  simp

def c0 : A k →ₗ[k] k := (powerBasis k).coord 0
def c1 : A k →ₗ[k] k := (powerBasis k).coord 1

@[simp] theorem c0_one : c0 k 1 = 1 := by
  change (powerBasis k).repr (1 : A k) 0 = 1
  rw [← powerBasis_zero k, Module.Basis.repr_self]
  simp

@[simp] theorem c0_x : c0 k (x k) = 0 := by
  change (powerBasis k).repr (x k) 0 = 0
  rw [← powerBasis_one k, Module.Basis.repr_self]
  simp

@[simp] theorem c1_one : c1 k 1 = 0 := by
  change (powerBasis k).repr (1 : A k) 1 = 0
  rw [← powerBasis_zero k, Module.Basis.repr_self]
  simp

@[simp] theorem c1_x : c1 k (x k) = 1 := by
  change (powerBasis k).repr (x k) 1 = 1
  rw [← powerBasis_one k, Module.Basis.repr_self]
  simp

theorem coords (a : A k) : c0 k a • (1 : A k) + c1 k a • x k = a := by
  have h := (powerBasis k).sum_repr a
  rw [Fin.sum_univ_two, powerBasis_zero, powerBasis_one] at h
  exact h

theorem x_mul (a : A k) : x k * a = c0 k a • x k := by
  conv_lhs => rw [← coords k a]
  simp [mul_add, Algebra.mul_smul_comm]

abbrev C1 := A k →ₗ[k] A k
abbrev C2 := Binary k (A k)

def deltaZero : A k →ₗ[k] C1 k :=
  (LinearMap.mul k (A k)).flip - LinearMap.mul k (A k)

theorem deltaZero_apply (a b : A k) : deltaZero k a b = b*a - a*b := rfl

theorem deltaZero_eq_zero : deltaZero k = 0 := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp [deltaZero_apply, mul_comm]

def deltaOne : C1 k →ₗ[k] C2 k where
  toFun := ordinaryDifferentialOne k (A k)
  map_add' a b := by
    ext u v
    simp [ordinaryDifferentialOne_apply, mul_add, add_mul]
    abel
  map_smul' r a := by
    ext u v
    simp [ordinaryDifferentialOne_apply, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_sub, smul_add]

theorem deltaOne_apply (d : C1 k) (a b : A k) :
    deltaOne k d a b = a*d b - d (a*b) + d a*b :=
  ordinaryDifferentialOne_apply k (A k) d a b

abbrev Derivations := LinearMap.ker (deltaOne k)

def Dval (w : A k) : C1 k := (c1 k).smulRight w

@[simp] theorem Dval_apply (w a : A k) : Dval k w a = c1 k a • w := rfl
@[simp] theorem Dval_one (w : A k) : Dval k w 1 = 0 := by simp
@[simp] theorem Dval_x (w : A k) : Dval k w (x k) = w := by simp

theorem derivation_one (d : Derivations k) : (d : C1 k) 1 = 0 := by
  have h : deltaOne k d.val = 0 := d.property
  have h' := LinearMap.congr_fun (LinearMap.congr_fun h (1 : A k)) (1 : A k)
  change deltaOne k d.val (1 : A k) (1 : A k) = 0 at h'
  rw [deltaOne_apply, one_mul, one_mul, mul_one, sub_self, zero_add] at h'
  exact h'

theorem derivation_condition (d : Derivations k) :
    x k * d.val (x k) + d.val (x k) * x k = 0 := by
  have h : deltaOne k d.val = 0 := d.property
  have h' := LinearMap.congr_fun (LinearMap.congr_fun h (x k)) (x k)
  change deltaOne k d.val (x k) (x k) = 0 at h'
  rw [deltaOne_apply, x_sq, map_zero, sub_zero] at h'
  exact h'

theorem derivation_determined (d : Derivations k) :
    d.val = Dval k (d.val (x k)) := by
  apply (powerBasis k).ext
  intro i
  fin_cases i
  · simp [derivation_one]
  · simp

/-- Every prescribed value satisfying the relation is a genuine cocycle. -/
theorem Dval_closed (w : A k) (h : x k*w + w*x k = 0) :
    Dval k w ∈ Derivations k := by
  change deltaOne k (Dval k w) = 0
  apply (powerBasis k).ext
  intro i
  apply (powerBasis k).ext
  intro j
  fin_cases i <;> fin_cases j <;> simp [deltaOne_apply, h]

theorem derivation_leibniz (d : Derivations k) (a b : A k) :
    d.val (a*b) = a*d.val b + d.val a*b := by
  have h : deltaOne k d.val = 0 := d.property
  have h' := LinearMap.congr_fun (LinearMap.congr_fun h a) b
  change deltaOne k d.val a b = 0 at h'
  rw [deltaOne_apply] at h'
  have hz : (a*d.val b + d.val a*b) - d.val (a*b) = 0 := by
    calc
      _ = a*d.val b - d.val (a*b) + d.val a*b := by abel
      _ = 0 := h'
  exact (sub_eq_zero.mp hz).symm

theorem Dval_closed_iff (w : A k) :
    Dval k w ∈ Derivations k ↔ x k*w + w*x k = 0 := by
  constructor
  · intro h
    simpa using derivation_condition k (⟨Dval k w,h⟩ : Derivations k)
  · exact Dval_closed k w

theorem allowed_iff (w : A k) :
    x k*w + w*x k = 0 ↔ (2 : k) * c0 k w = 0 := by
  rw [mul_comm w (x k)]
  simp only [x_mul]
  have heq : (c0 k w • x k + c0 k w • x k : A k) =
      ((2 : k) * c0 k w) • x k := by
    rw [two_mul, add_smul]
  rw [heq]
  constructor
  · intro h
    have h' : c1 k (((2 : k)*c0 k w) • x k) = c1 k 0 := congrArg (c1 k) h
    rw [map_smul, c1_x, map_zero, smul_eq_mul, mul_one] at h'
    exact h'
  · intro h
    change ((2 : k)*c0 k w) • x k = 0
    rw [h, zero_smul]

def atX : Derivations k →ₗ[k] A k where
  toFun d := d.val (x k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem atX_injective : Function.Injective (atX k) := by
  intro d e h
  apply Subtype.ext
  change d.val (x k) = e.val (x k) at h
  rw [derivation_determined k d, derivation_determined k e, h]

theorem charTwo_all_values [CharP k 2] (w : A k) :
    Dval k w ∈ Derivations k := by
  apply Dval_closed k
  apply (allowed_iff k w).2
  have h₂ : (2 : k) = 0 := CharP.cast_eq_zero k 2
  exact mul_eq_zero.mpr (Or.inl h₂)

theorem nonTwo_constant_zero (h₂ : (2 : k) ≠ 0) (d : Derivations k) :
    c0 k (d.val (x k)) = 0 :=
  (mul_eq_zero.mp ((allowed_iff k _).1 (derivation_condition k d))).resolve_left h₂

theorem nonTwo_span (h₂ : (2 : k) ≠ 0) (d : Derivations k) :
    d.val (x k) = c1 k (d.val (x k)) • x k := by
  have h := coords k (d.val (x k))
  rw [nonTwo_constant_zero k h₂ d, zero_smul, zero_add] at h
  exact h.symm

theorem Dval_multiple_x (r : k) : Dval k (r • x k) ∈ Derivations k := by
  apply Dval_closed k
  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

def atXCoord : Derivations k →ₗ[k] k := (c1 k).comp (atX k)

def charTwoEquiv [CharP k 2] : Derivations k ≃ₗ[k] A k :=
  LinearEquiv.ofBijective (atX k) ⟨atX_injective k, by
    intro w
    exact ⟨⟨Dval k w,charTwo_all_values k w⟩, Dval_x k w⟩⟩

def nonTwoEquiv (h₂ : (2 : k) ≠ 0) : Derivations k ≃ₗ[k] k :=
  LinearEquiv.ofBijective (atXCoord k) ⟨by
    intro a b h
    apply atX_injective k
    change c1 k (a.val (x k)) = c1 k (b.val (x k)) at h
    change a.val (x k) = b.val (x k)
    rw [nonTwo_span k h₂ a, nonTwo_span k h₂ b, h],
    by intro r
       refine ⟨⟨Dval k (r • x k), Dval_multiple_x k r⟩, ?_⟩
       change c1 k (Dval k (r • x k) (x k)) = r
       simp⟩

/-- The actual degree-zero kernel is the whole commutative algebra. -/
abbrev HH0 := LinearMap.ker (deltaZero k)

def HH0Equiv : A k ≃ₗ[k] HH0 k :=
  LinearEquiv.ofBijective (LinearMap.id.codRestrict (HH0 k) (by
    intro a
    change a ∈ LinearMap.ker (deltaZero k)
    rw [deltaZero_eq_zero, LinearMap.ker_zero]
    exact Submodule.mem_top)) ⟨by
      intro a b h
      exact congrArg Subtype.val h, by
      intro a
      exact ⟨a.val, Subtype.ext rfl⟩⟩

def HH0Basis : Module.Basis (Fin 2) k (HH0 k) :=
  (powerBasis k).map (HH0Equiv k)

theorem HH0Basis_rep (i : Fin 2) : (HH0Basis k i).val = (x k)^(i : ℕ) := by
  rw [HH0Basis, Module.Basis.map_apply]
  change powerBasis k i = (x k)^(i : ℕ)
  exact powerBasis_apply k i

/-- The actual degree-one incoming boundary submodule inside the cocycles. -/
def boundaries : Submodule k (Derivations k) :=
  (LinearMap.range (deltaZero k)).comap (Derivations k).subtype

theorem boundaries_eq_bot : boundaries k = ⊥ := by
  ext d
  change d.val ∈ LinearMap.range (deltaZero k) ↔ d = 0
  rw [deltaZero_eq_zero, LinearMap.range_zero, Submodule.mem_bot]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    rw [h]
    rfl

/-- The genuine quotient of a cocycle module by a boundary submodule.
A named type keeps quotient instance inference independent of how deeply
the cocycle module is constructed. -/
def CohomologyQuotient (V : Type*) [AddCommGroup V] [Module k V]
    (p : Submodule k V) : Type _ := V ⧸ p

instance quotientGroup (V : Type*) [AddCommGroup V] [Module k V] (p : Submodule k V) :
    AddCommGroup (CohomologyQuotient k V p) :=
  inferInstanceAs (AddCommGroup (V ⧸ p))

instance quotientModule (V : Type*) [AddCommGroup V] [Module k V] (p : Submodule k V) :
    Module k (CohomologyQuotient k V p) :=
  inferInstanceAs (Module k (V ⧸ p))

def quotientOfZero (V : Type*) [AddCommGroup V] [Module k V] (p : Submodule k V)
    (hp : p = ⊥) : V ≃ₗ[k] CohomologyQuotient k V p :=
  LinearEquiv.ofBijective (show V →ₗ[k] CohomologyQuotient k V p from p.mkQ) ⟨
    LinearMap.ker_eq_bot.mp (by
      change p.mkQ.ker = ⊥
      exact (Submodule.ker_mkQ p).trans hp), p.mkQ_surjective⟩

abbrev HH1 := CohomologyQuotient k (Derivations k) (boundaries k)

set_option maxHeartbeats 800000 in
def cocycleToHH1 : Derivations k ≃ₗ[k] HH1 k :=
  @quotientOfZero k _ (Derivations k) (Derivations k).addCommGroup (Derivations k).module (boundaries k) (boundaries_eq_bot k)

def HH1BasisCharTwo [CharP k 2] : Module.Basis (Fin 2) k (HH1 k) :=
  (powerBasis k).map ((charTwoEquiv k).symm.trans (cocycleToHH1 k))

def HH1BasisNonTwo (h₂ : (2 : k) ≠ 0) : Module.Basis Unit k (HH1 k) :=
  (Module.Basis.singleton Unit k).map ((nonTwoEquiv k h₂).symm.trans (cocycleToHH1 k))

theorem HH1BasisCharTwo_rep [CharP k 2] (i : Fin 2) :
    ((cocycleToHH1 k).symm (HH1BasisCharTwo k i)).val = Dval k ((x k)^(i : ℕ)) := by
  rw [HH1BasisCharTwo, Module.Basis.map_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  have h := (charTwoEquiv k).apply_symm_apply (powerBasis k i)
  change ((charTwoEquiv k).symm (powerBasis k i)).val (x k) = powerBasis k i at h
  rw [derivation_determined k, h, powerBasis_apply]

theorem HH1BasisNonTwo_rep (h₂ : (2 : k) ≠ 0) :
    ((cocycleToHH1 k).symm (HH1BasisNonTwo k h₂ ())).val = Dval k (x k) := by
  rw [HH1BasisNonTwo, Module.Basis.map_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Module.Basis.singleton_apply]
  let d := (nonTwoEquiv k h₂).symm 1
  have h := (nonTwoEquiv k h₂).apply_symm_apply 1
  change c1 k (d.val (x k)) = 1 at h
  change d.val = Dval k (x k)
  rw [derivation_determined k d, nonTwo_span k h₂ d, h, one_smul]


end
end MathLibrary.HomologicalAlgebra.DualNumberHochschildOne
