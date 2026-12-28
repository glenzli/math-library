import MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildOne
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Curry

/-! The two-variable antisymmetric normalized bar chain is a genuine
cycle, and its normalized degree-two Kähler form is dx wedge dy. -/
set_option autoImplicit false
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.NormalizedTwoFormCycle
open TensorAlgebraHochschildZero TensorAlgebraHochschildOne
noncomputable section
variable (k : Type*) [Field k]
abbrev A := MvPolynomial (Fin 2) k
abbrev Ω1 := Ω[A k⁄k]
abbrev Ω2 := ⋀[A k]^2 (Ω1 k)

local instance formGroundModule : Module k (Ω2 k) :=
  Module.compHom (Ω2 k) (algebraMap k (A k))
local instance formGroundTower : IsScalarTower k (A k) (Ω2 k) :=
  IsScalarTower.of_compHom k (A k) (Ω2 k)

def x : A k := MvPolynomial.X 0
def y : A k := MvPolynomial.X 1
def dx : Ω1 k := KaehlerDifferential.D k (A k) (x k)
def dy : Ω1 k := KaehlerDifferential.D k (A k) (y k)

def chain (a b c : A k) : C2 k (A k) :=
  a ⊗ₜ[k] (reduce k (A k) b ⊗ₜ[k] reduce k (A k) c)
def antiCycle : C2 k (A k) := chain k 1 (x k) (y k) - chain k 1 (y k) (x k)

theorem boundary_xy :
    normalized_boundary_two k (A k) (chain k 1 (x k) (y k)) =
      one_chain k (A k) (x k) (y k) - one_chain k (A k) 1 (x k * y k) +
      one_chain k (A k) (y k) (x k) := by
  simp [chain]

theorem boundary_yx :
    normalized_boundary_two k (A k) (chain k 1 (y k) (x k)) =
      one_chain k (A k) (y k) (x k) - one_chain k (A k) 1 (y k * x k) +
      one_chain k (A k) (x k) (y k) := by
  simp [chain]

theorem cycle_boundary_zero :
    normalized_boundary_two k (A k) (antiCycle k) = 0 := by
  rw [antiCycle, map_sub, boundary_xy, boundary_yx, mul_comm (y k) (x k)]
  abel

def wedge (a b : Ω1 k) : Ω2 k := exteriorPower.ιMulti (A k) 2 ![a,b]

theorem wedge_swap (a b : Ω1 k) : wedge k b a = -wedge k a b := by
  have h : (![a,b] : Fin 2 → Ω1 k) ∘ Equiv.swap 0 1 = ![b,a] := by
    funext i
    fin_cases i <;> simp
  have hs := (exteriorPower.ιMulti (A k) 2).map_swap ![a,b] (by decide : (0 : Fin 2) ≠ 1)
  rw [h] at hs
  exact hs

theorem wedge_add_left (a b c : Ω1 k) :
    wedge k (a+b) c = wedge k a c + wedge k b c := by
  exact (exteriorPower.ιMulti (A k) 2).map_vecCons_add ![c] a b

theorem wedge_smul_left (r : A k) (a b : Ω1 k) :
    wedge k (r • a) b = r • wedge k a b := by
  exact (exteriorPower.ιMulti (A k) 2).map_vecCons_smul ![b] r a

theorem wedge_add_right (a b c : Ω1 k) :
    wedge k a (b+c) = wedge k a b + wedge k a c := by
  rw [wedge_swap k (b+c) a, wedge_add_left]
  rw [wedge_swap k a b, wedge_swap k a c]
  abel

theorem wedge_smul_right (r : A k) (a b : Ω1 k) :
    wedge k a (r • b) = r • wedge k a b := by
  rw [wedge_swap k (r • b) a, wedge_smul_left, wedge_swap k a b, smul_neg, neg_neg]

def wedgeBilinear : Ω1 k →ₗ[A k] Ω1 k →ₗ[A k] Ω2 k where
  toFun a :=
    { toFun := wedge k a
      map_add' := wedge_add_right k a
      map_smul' := fun r b => wedge_smul_right k r a b }
  map_add' a b := LinearMap.ext fun c => wedge_add_left k a b c
  map_smul' r a := LinearMap.ext fun b => wedge_smul_left k r a b

/-- Universal derivation factors through the internal quotient by k·1. -/
def reducedD : Reduced k (A k) →ₗ[k] Ω1 k :=
  Submodule.liftQSpanSingleton (1 : A k) (KaehlerDifferential.D k (A k)).toLinearMap (by simp)

theorem reducedD_apply (a : A k) :
    reducedD k (reduce k (A k) a) = KaehlerDifferential.D k (A k) a := rfl

def reducedWedge : Reduced k (A k) →ₗ[k] Reduced k (A k) →ₗ[k] Ω2 k :=
  ((wedgeBilinear k).restrictScalars₁₂ k k).compl₁₂ (reducedD k) (reducedD k)

def coefficient : A k →ₗ[k] Ω2 k →ₗ[k] Ω2 k where
  toFun a :=
    { toFun ω := a • ω
      map_add' := smul_add a
      map_smul' := fun r ω => by
        change a • ((algebraMap k (A k) r) • ω) = (algebraMap k (A k) r) • (a • ω)
        rw [smul_smul, smul_smul, mul_comm a] }
  map_add' a b := LinearMap.ext fun ω => add_smul a b ω
  map_smul' r a := LinearMap.ext fun ω => smul_assoc r a ω

def JUnnormalized : C2 k (A k) →ₗ[k] Ω2 k :=
  TensorProduct.lift ((coefficient k).compl₂ (TensorProduct.lift (reducedWedge k)))

def J2 : C2 k (A k) →ₗ[k] Ω2 k := (2 : k)⁻¹ • JUnnormalized k

theorem JUnnormalized_apply (a b c : A k) :
    JUnnormalized k (chain k a b c) =
      a • wedge k (KaehlerDifferential.D k (A k) b) (KaehlerDifferential.D k (A k) c) := by
  rfl

theorem J2_apply (a b c : A k) :
    J2 k (chain k a b c) =
      (2 : k)⁻¹ • (a • wedge k (KaehlerDifferential.D k (A k) b) (KaehlerDifferential.D k (A k) c)) := by
  rw [J2, LinearMap.smul_apply, JUnnormalized_apply]

def formBasis : Module.Basis (Fin 2) (A k) (Ω1 k) :=
  KaehlerDifferential.mvPolynomialBasis k (Fin 2)

def orderedPair : Set.powersetCard (Fin 2) 2 :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 2)).toOrderEmbedding)

def topFormBasis : Module.Basis (Set.powersetCard (Fin 2) 2) (A k) (Ω2 k) :=
  (formBasis k).exteriorPower 2

theorem topFormBasis_value : topFormBasis k orderedPair = wedge k (dx k) (dy k) := by
  rw [topFormBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family, orderedPair,
    Equiv.symm_apply_apply]
  unfold wedge
  congr 1
  funext i
  fin_cases i <;> simp [formBasis, dx, dy, x, y]

theorem form_nonzero : wedge k (dx k) (dy k) ≠ 0 := by
  rw [← topFormBasis_value]
  exact (topFormBasis k).ne_zero orderedPair

theorem J2_cycle [CharZero k] : J2 k (antiCycle k) = wedge k (dx k) (dy k) := by
  rw [antiCycle, map_sub, J2_apply, J2_apply, one_smul, one_smul]
  change (2 : k)⁻¹ • wedge k (dx k) (dy k) -
    (2 : k)⁻¹ • wedge k (dy k) (dx k) = _
  rw [wedge_swap k (dx k) (dy k), smul_neg, sub_neg_eq_add, ← add_smul]
  have hn : (2 : k) ≠ 0 := by norm_num
  have h : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 := by field_simp; norm_num
  rw [h, one_smul]

end
end MathLibrary.HomologicalAlgebra.NormalizedTwoFormCycle
