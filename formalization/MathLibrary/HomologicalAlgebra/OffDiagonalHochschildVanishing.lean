import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! Off-diagonal coefficients for a polynomial algebra. The actual two
Koszul Hom maps are identified by their free coordinates. Vanishing of
the actual Ext groups also follows independently from the separating
scalar in the commutative enveloping algebra. -/
set_option autoImplicit false
open scoped TensorProduct
open CategoryTheory MulOpposite
namespace MathLibrary.HomologicalAlgebra.OffDiagonalHochschildVanishing
noncomputable section
universe u
variable (k : Type u) [Field k]

def A := MvPolynomial (Fin 2) k
instance ringA : CommRing (A k) := inferInstanceAs (CommRing (MvPolynomial (Fin 2) k))
instance algebraA : Algebra k (A k) := inferInstanceAs (Algebra k (MvPolynomial (Fin 2) k))
-- Canonical polynomial presentation of the commutative enveloping algebra.
def S := MvPolynomial (Fin 2 ⊕ Fin 2) k
instance ringS : CommRing (S k) := inferInstanceAs (CommRing (MvPolynomial (Fin 2 ⊕ Fin 2) k))
instance algebraS : Algebra k (S k) := inferInstanceAs (Algebra k (MvPolynomial (Fin 2 ⊕ Fin 2) k))
def envelopingEquiv : (MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k) ≃ₐ[k] S k :=
  MvPolynomial.tensorEquivSum k (Fin 2) (Fin 2) k

def envelopingOppEquiv :
    (MvPolynomial (Fin 2) k ⊗[k] (MvPolynomial (Fin 2) k)ᵐᵒᵖ) ≃ₐ[k] S k :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : MvPolynomial (Fin 2) k ≃ₐ[k] _)
    (AlgEquiv.toOpposite k (MvPolynomial (Fin 2) k)).symm).trans (envelopingEquiv k)

def multiplication : S k →ₐ[k] A k :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X MvPolynomial.X)
def character : S k →ₐ[k] k :=
  MvPolynomial.aeval (Sum.elim (fun _ : Fin 2 => 0)
    (fun i : Fin 2 => if i = 0 then 1 else 0))

local instance diagonalModule : Module (S k) (A k) :=
  Module.compHom (A k) (multiplication k).toRingHom
local instance offDiagonalModule : Module (S k) k :=
  Module.compHom k (character k).toRingHom

def ell (i : Fin 2) : S k := MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)

theorem ell_from_tensor (i : Fin 2) :
    envelopingEquiv k (MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin 2) k) -
      (1 : MvPolynomial (Fin 2) k) ⊗ₜ[k] MvPolynomial.X i) = ell k i := by
  change MvPolynomial.tensorEquivSum k (Fin 2) (Fin 2) k
    (MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin 2) k) -
      (1 : MvPolynomial (Fin 2) k) ⊗ₜ[k] MvPolynomial.X i) =
      (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin 2 ⊕ Fin 2) k) -
      MvPolynomial.X (Sum.inr i)
  rw [map_sub, MvPolynomial.tensorEquivSum_X_tmul_one, MvPolynomial.tensorEquivSum_one_tmul_X]

theorem ell_from_opposite_tensor (i : Fin 2) :
    envelopingOppEquiv k (MvPolynomial.X i ⊗ₜ[k] (1 : (MvPolynomial (Fin 2) k)ᵐᵒᵖ) -
      (1 : MvPolynomial (Fin 2) k) ⊗ₜ[k] op (MvPolynomial.X i)) = ell k i := by
  rw [envelopingOppEquiv, AlgEquiv.trans_apply, map_sub]
  change envelopingEquiv k (MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin 2) k) -
    (1 : MvPolynomial (Fin 2) k) ⊗ₜ[k] MvPolynomial.X i) = _
  exact ell_from_tensor k i

@[simp] theorem multiplication_ell (i : Fin 2) : multiplication k (ell k i) = 0 := by
  change MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k) MvPolynomial.X)
    ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin 2 ⊕ Fin 2) k) - MvPolynomial.X (Sum.inr i)) = 0
  simp
@[simp] theorem character_x : character k (ell k 0) = -1 := by
  change MvPolynomial.aeval (Sum.elim (fun _ : Fin 2 => (0 : k))
    (fun i : Fin 2 => if i = 0 then 1 else 0))
    ((MvPolynomial.X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 2) k) - MvPolynomial.X (Sum.inr 0)) = -1
  simp
@[simp] theorem character_y : character k (ell k 1) = 0 := by
  change MvPolynomial.aeval (Sum.elim (fun _ : Fin 2 => (0 : k))
    (fun i : Fin 2 => if i = 0 then 1 else 0))
    ((MvPolynomial.X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ Fin 2) k) - MvPolynomial.X (Sum.inr 1)) = 0
  simp

@[simp] theorem offDiagonal_x (m : k) : ell k 0 • m = -m := by
  change character k (ell k 0) * m = _
  rw [character_x, neg_one_mul]
@[simp] theorem offDiagonal_y (m : k) : ell k 1 • m = 0 := by
  change character k (ell k 1) * m = _
  rw [character_y, zero_mul]
@[simp] theorem diagonal_ell (i : Fin 2) (b : A k) : ell k i • b = 0 := by
  change multiplication k (ell k i) * b = _
  rw [multiplication_ell, zero_mul]

def d1 : (S k × S k) →ₗ[S k] S k where
  toFun z := ell k 0 * z.1 + ell k 1 * z.2
  map_add' p q := by dsimp; ring
  map_smul' r z := by dsimp; ring

def d2 : S k →ₗ[S k] (S k × S k) where
  toFun z := (-ell k 1 * z, ell k 0 * z)
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' r z := by apply Prod.ext <;> dsimp <;> ring

theorem d_squared : (d1 k).comp (d2 k) = 0 := by
  apply LinearMap.ext
  intro z
  change ell k 0 * (-ell k 1 * z) + ell k 1 * (ell k 0 * z) = 0
  ring

def fromValue (m : k) : S k →ₗ[S k] k where
  toFun r := r • m
  map_add' r s := add_smul r s m
  map_smul' r s := by change (r*s) • m = r • (s • m); exact mul_smul r s m

def fromPair (m : k × k) : (S k × S k) →ₗ[S k] k where
  toFun z := z.1 • m.1 + z.2 • m.2
  map_add' p q := by
    change (p.1+q.1) • m.1 + (p.2+q.2) • m.2 = _
    rw [add_smul, add_smul]
    abel
  map_smul' r z := by
    change (r*z.1) • m.1 + (r*z.2) • m.2 = r • (z.1 • m.1 + z.2 • m.2)
    rw [mul_smul, mul_smul, smul_add]

/-- Evaluating an S-linear form on 1 identifies the rank-one Hom term. -/
def coord1 : (S k →ₗ[S k] k) ≃+ k where
  toFun f := f 1
  invFun := fromValue k
  left_inv f := by
    apply LinearMap.ext
    intro r
    change r • f 1 = _
    exact (f.map_smul r 1).symm.trans (congrArg f (mul_one r))
  right_inv m := by change (1 : S k) • m = m; exact one_smul _ _
  map_add' f g := rfl

/-- Evaluating on both standard free basis elements identifies the rank-two Hom term. -/
def coord2 : ((S k × S k) →ₗ[S k] k) ≃+ k × k where
  toFun f := (f (1,0), f (0,1))
  invFun := fromPair k
  left_inv f := by
    apply LinearMap.ext
    intro z
    change z.1 • f (1,0) + z.2 • f (0,1) = _
    rw [← f.map_smul, ← f.map_smul, ← map_add]
    congr 1
    apply Prod.ext <;> simp
  right_inv m := by
    change ((1 : S k) • m.1 + (0 : S k) • m.2,
      (0 : S k) • m.1 + (1 : S k) • m.2) = m
    simp
  map_add' f g := rfl

/-- The first Hom differential, on the two standard free basis elements. -/
theorem hom_d0_coordinates (f : S k →ₗ[S k] k) :
    ((f.comp (d1 k)) (1,0), (f.comp (d1 k)) (0,1)) = (- f 1, 0) := by
  change (f (ell k 0*1 + ell k 1*0), f (ell k 0*0 + ell k 1*1)) = _
  simp only [mul_one, mul_zero, add_zero, zero_add]
  have hx := f.map_smul (ell k 0) 1
  have hy := f.map_smul (ell k 1) 1
  simp only [smul_eq_mul, mul_one] at hx hy
  rw [hx, hy, offDiagonal_x, offDiagonal_y]

/-- The second Hom differential, on its rank-one free basis element. -/
theorem hom_d1_coordinates (f : (S k × S k) →ₗ[S k] k) :
    (f.comp (d2 k)) 1 = - f (0,1) := by
  change f (-ell k 1*1, ell k 0*1) = _
  simp only [mul_one]
  have h : (-ell k 1, ell k 0) =
      (-ell k 1) • ((1,0) : S k × S k) + ell k 0 • ((0,1) : S k × S k) := by
    apply Prod.ext <;> simp
  rw [h, map_add, map_smul, map_smul, neg_smul, offDiagonal_y, offDiagonal_x, neg_zero, zero_add]

def delta0 : k →ₗ[k] k × k where
  toFun m := (-m,0)
  map_add' a b := by simp [add_comm]
  map_smul' a b := by simp

def delta1 : k × k →ₗ[k] k where
  toFun z := -z.2
  map_add' a b := by simp [add_comm]
  map_smul' a b := by simp

theorem first_matrix (f : S k →ₗ[S k] k) :
    coord2 k (f.comp (d1 k)) = delta0 k (coord1 k f) := hom_d0_coordinates k f

theorem second_matrix (f : (S k × S k) →ₗ[S k] k) :
    coord1 k (f.comp (d2 k)) = delta1 k (coord2 k f) := hom_d1_coordinates k f

theorem delta0_injective : Function.Injective (delta0 k) := by
  intro a b h
  have h' := congrArg Prod.fst h
  change -a = -b at h'
  exact neg_injective h'

theorem delta1_surjective : Function.Surjective (delta1 k) := by
  intro a
  exact ⟨(0,-a), neg_neg a⟩

theorem delta_exact : LinearMap.range (delta0 k) = LinearMap.ker (delta1 k) := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    change -(0 : k) = 0
    exact neg_zero
  · intro hz
    change -z.2 = 0 at hz
    have h : z.2 = 0 := neg_eq_zero.mp hz
    exact ⟨-z.1, Prod.ext (neg_neg z.1) h.symm⟩

theorem diagonal_hom_d0 (f : S k →ₗ[S k] A k) : f.comp (d1 k) = 0 := by
  apply LinearMap.ext
  intro z
  change f (ell k 0*z.1 + ell k 1*z.2) = 0
  rw [map_add, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul,
    diagonal_ell, diagonal_ell, zero_add]

theorem diagonal_hom_d1 (f : (S k × S k) →ₗ[S k] A k) : f.comp (d2 k) = 0 := by
  apply LinearMap.ext
  intro z
  change f (-ell k 1*z, ell k 0*z) = 0
  have h : (-ell k 1*z, ell k 0*z) =
      (-ell k 1) • ((z,0) : S k × S k) + ell k 0 • ((0,z) : S k × S k) := by
    apply Prod.ext <;> simp
  rw [h, map_add, map_smul, map_smul, neg_smul, diagonal_ell, diagonal_ell, neg_zero, zero_add]

def X : ModuleCat.{u} (S k) := ModuleCat.of (S k) (A k)
def M : ModuleCat.{u} (S k) := ModuleCat.of (S k) k
def separatingScalar : S k := -ell k 0

theorem scalar_on_X : separatingScalar k • 𝟙 (X k) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (-ell k 0) • a = (0 : A k)
  rw [neg_smul]
  change -(ell k 0 • (a : A k)) = 0
  exact (congrArg Neg.neg (diagonal_ell k 0 (a : A k))).trans neg_zero

theorem scalar_on_M : separatingScalar k • 𝟙 (M k) = 𝟙 (M k) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (-ell k 0) • a = a
  rw [neg_smul]
  change -(ell k 0 • (a : k)) = a
  exact (congrArg Neg.neg (offDiagonal_x k (a : k))).trans (neg_neg a)

/-- Genuine Hochschild Ext, in every degree, without assuming a Koszul/Ext
comparison: one scalar acts as zero on X but identity on M. -/
theorem ext_vanish (n : ℕ) : Subsingleton (Abelian.Ext (X k) (M k) n) := by
  constructor
  intro a b
  have hz (c : Abelian.Ext (X k) (M k) n) : c = 0 := by
    have hm := congrArg (fun f : M k ⟶ M k =>
      c.comp (Abelian.Ext.mk₀ f) (add_zero n)) (scalar_on_M k)
    have hx := congrArg (fun f : X k ⟶ X k =>
      (Abelian.Ext.mk₀ f).comp c (zero_add n)) (scalar_on_X k)
    have hmc : separatingScalar k • c = c := by
      exact (Abelian.Ext.smul_eq_comp_mk₀ (R := S k) c (separatingScalar k)).trans
        (hm.trans (Abelian.Ext.comp_mk₀_id c))
    have hxc : separatingScalar k • c = 0 := by
      have ht : (Abelian.Ext.mk₀ (separatingScalar k • 𝟙 (X k))).comp c (zero_add n) =
          separatingScalar k • c := by
        exact (congrArg (fun e : Abelian.Ext (X k) (X k) 0 => e.comp c (zero_add n))
          (Abelian.Ext.mk₀_smul (R := S k) (separatingScalar k) (𝟙 (X k)))).trans
          ((Abelian.Ext.smul_comp (R := S k) (Abelian.Ext.mk₀ (𝟙 (X k))) c (zero_add n)
            (separatingScalar k)).trans
            (congrArg (fun e : Abelian.Ext (X k) (M k) n => separatingScalar k • e)
              (Abelian.Ext.mk₀_id_comp c)))
      exact ht.symm.trans (hx.trans (by simp))
    exact hmc.symm.trans hxc
  exact (hz a).trans (hz b).symm

end
end MathLibrary.HomologicalAlgebra.OffDiagonalHochschildVanishing
