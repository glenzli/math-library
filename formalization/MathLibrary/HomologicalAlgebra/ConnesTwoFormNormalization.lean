import MathLibrary.HomologicalAlgebra.NormalizedTwoFormCycle

/-! The actual degree-one normalized Connes operator sends y[x] to
1[y|x]-1[x|y]; the factor 1/2 in the map to two-forms is necessary. -/
set_option autoImplicit false
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.ConnesTwoFormNormalization
open TensorAlgebraHochschildZero TensorAlgebraHochschildOne NormalizedTwoFormCycle
noncomputable section
variable (k : Type*) [Field k]

local instance groundModule : Module k (Ω2 k) := formGroundModule k
local instance groundTower : IsScalarTower k (A k) (Ω2 k) := formGroundTower k

abbrev R := Reduced k (A k)

def moveToReduced : C1 k (A k) →ₗ[k] (R k ⊗[k] R k) :=
  TensorProduct.map (reduce k (A k)) LinearMap.id

/-- Signed norm in degree one followed by insertion of the leading unit,
already on the actual normalized quotient. -/
def B1 : C1 k (A k) →ₗ[k] C2 k (A k) :=
  (TensorProduct.mk k (A k) (R k ⊗[k] R k) 1).comp
    (moveToReduced k - (TensorProduct.comm k (R k) (R k)).toLinearMap.comp (moveToReduced k))

theorem B1_tmul (a c : A k) :
    B1 k (one_chain k (A k) a c) = chain k 1 a c - chain k 1 c a := by
  simp [B1, moveToReduced, one_chain, chain, TensorProduct.tmul_sub]

theorem connes_yx :
    B1 k (one_chain k (A k) (y k) (x k)) =
      chain k 1 (y k) (x k) - chain k 1 (x k) (y k) :=
  B1_tmul k _ _

/-- The coordinate of the actual Kähler exterior derivative on one-forms,
d(p dx+q dy)=(∂_x q-∂_y p) dx∧dy. -/
def dRCoordinate : Ω1 k →ₗ[k] A k :=
  ((MvPolynomial.pderiv (0 : Fin 2)).toLinearMap.comp
    ((formBasis k).coord 1 |>.restrictScalars k)) -
  ((MvPolynomial.pderiv (1 : Fin 2)).toLinearMap.comp
    ((formBasis k).coord 0 |>.restrictScalars k))

def dR1 : Ω1 k →ₗ[k] Ω2 k :=
  ((LinearMap.toSpanSingleton (A k) (Ω2 k) (wedge k (dx k) (dy k))).restrictScalars k).comp
    (dRCoordinate k)

theorem basis_dx : formBasis k 0 = dx k := KaehlerDifferential.mvPolynomialBasis_apply k (Fin 2) 0
theorem basis_dy : formBasis k 1 = dy k := KaehlerDifferential.mvPolynomialBasis_apply k (Fin 2) 1

theorem dR1_coordinates (p q : A k) :
    dR1 k (p • dx k + q • dy k) =
      (MvPolynomial.pderiv (0 : Fin 2) q - MvPolynomial.pderiv (1 : Fin 2) p) •
        wedge k (dx k) (dy k) := by
  change dRCoordinate k (p • dx k + q • dy k) • wedge k (dx k) (dy k) = _
  congr 1
  change MvPolynomial.pderiv (0 : Fin 2) ((formBasis k).coord 1 (p • dx k + q • dy k)) -
    MvPolynomial.pderiv (1 : Fin 2) ((formBasis k).coord 0 (p • dx k + q • dy k)) = _
  rw [← basis_dx, ← basis_dy]
  simp [Module.Basis.coord_apply]

theorem dR_y_dx : dR1 k (y k • dx k) = wedge k (dy k) (dx k) := by
  have h := dR1_coordinates k (y k) 0
  rw [zero_smul, add_zero, map_zero] at h
  rw [h]
  simp [y, wedge_swap k (dx k) (dy k)]

theorem J2_first : J2 k (chain k 1 (y k) (x k)) =
    (2 : k)⁻¹ • wedge k (dy k) (dx k) := by
  rw [J2_apply, one_smul]
  rfl

theorem J2_second : J2 k (chain k 1 (x k) (y k)) =
    (2 : k)⁻¹ • wedge k (dx k) (dy k) := by
  rw [J2_apply, one_smul]
  rfl

theorem normalized_connes [CharZero k] :
    J2 k (B1 k (one_chain k (A k) (y k) (x k))) = dR1 k (y k • dx k) := by
  rw [connes_yx, map_sub, J2_first, J2_second, dR_y_dx,
    wedge_swap k (dy k) (dx k), smul_neg, sub_neg_eq_add, ← add_smul]
  have h : (2 : k)⁻¹ + (2 : k)⁻¹ = 1 := by
    have hn : (2 : k) ≠ 0 := by norm_num
    field_simp
    norm_num
  rw [h, one_smul]

theorem unnormalized_connes :
    JUnnormalized k (B1 k (one_chain k (A k) (y k) (x k))) = 2 • dR1 k (y k • dx k) := by
  rw [connes_yx, map_sub, JUnnormalized_apply, JUnnormalized_apply, one_smul, one_smul, dR_y_dx]
  change wedge k (dy k) (dx k) - wedge k (dx k) (dy k) = (2 : ℕ) • wedge k (dy k) (dx k)
  rw [wedge_swap k (dy k) (dx k), sub_neg_eq_add, two_nsmul]

theorem exterior_derivative_ne_zero : dR1 k (y k • dx k) ≠ 0 := by
  rw [dR_y_dx, wedge_swap k (dx k) (dy k), neg_ne_zero]
  exact form_nonzero k

theorem normalization_is_necessary :
    JUnnormalized k (B1 k (one_chain k (A k) (y k) (x k))) ≠ dR1 k (y k • dx k) := by
  rw [unnormalized_connes, two_nsmul]
  intro h
  exact exterior_derivative_ne_zero k (add_left_cancel (h.trans (add_zero _).symm))

end
end MathLibrary.HomologicalAlgebra.ConnesTwoFormNormalization
