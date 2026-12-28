import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! Coinducing an arbitrary abelian group from the identity subgroup
gives the full function space, with constants as its invariants.
The positive cohomology calculation directly reuses Mathlib's Shapiro
comparison and trivial-group cohomology. No finiteness assumption. -/
set_option autoImplicit false
open CategoryTheory
namespace MathLibrary.HomologicalAlgebra.TrivialSubgroupCoinduction
noncomputable section
variable (G N : Type) [Group G] [AddCommGroup N]

abbrev H := (⊥ : Subgroup G)
abbrev coeff : Rep ℤ (H G) := Rep.trivial ℤ (H G) N
abbrev induced : Rep ℤ G := Rep.coind (H G).subtype (coeff G N)

theorem every_function (f : G → N) :
    f ∈ Representation.coindV (H G).subtype (coeff G N).ρ := by
  intro h x
  have hh : (h : G) = 1 := h.property
  change f ((h : G)*x) = f x
  rw [hh, one_mul]

/-- Actual full function space, not the finitely supported functions. -/
def functionEquiv : induced G N ≃ₗ[ℤ] (G → N) where
  toFun f := f.val
  invFun f := ⟨f, every_function G N f⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem action_formula (g x : G) (f : induced G N) :
    functionEquiv G N ((induced G N).ρ g f) x =
      functionEquiv G N f (x*g) := rfl

/-- Every actual invariant function is constant, by evaluating the right
translation at the identity. -/
theorem invariant_constant (f : (induced G N).ρ.invariants) (g : G) :
    functionEquiv G N f.val g = functionEquiv G N f.val 1 := by
  have h := congrArg (fun z : induced G N => functionEquiv G N z 1) (f.property g)
  change functionEquiv G N ((induced G N).ρ g f.val) 1 =
    functionEquiv G N f.val 1 at h
  rw [action_formula, one_mul] at h
  exact h

def constInvariant (m : N) : (induced G N).ρ.invariants :=
  ⟨(functionEquiv G N).symm (fun _ => m), by
    intro g
    apply (functionEquiv G N).injective
    funext x
    rw [action_formula]
    change (functionEquiv G N) ((functionEquiv G N).symm (fun _ => m)) (x*g) =
      (functionEquiv G N) ((functionEquiv G N).symm (fun _ => m)) x
    rw [LinearEquiv.apply_symm_apply]⟩

def invariantEquiv : (induced G N).ρ.invariants ≃ₗ[ℤ] N where
  toFun f := functionEquiv G N f.val 1
  invFun := constInvariant G N
  left_inv f := by
    apply Subtype.ext
    apply (functionEquiv G N).injective
    funext x
    change functionEquiv G N ((functionEquiv G N).symm (fun _ => functionEquiv G N f.val 1)) x =
      functionEquiv G N f.val x
    rw [LinearEquiv.apply_symm_apply]
    exact (invariant_constant G N f x).symm
  right_inv m := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual H0 of the coinduced representation identified by evaluation. -/
def H0Coordinates : groupCohomology (induced G N) 0 ≅ ModuleCat.of ℤ N :=
  groupCohomology.H0Iso (induced G N) ≪≫ (invariantEquiv G N).toModuleIso

/-- Actual Hⁿ for n>0, using the library's two general theorems. -/
theorem positive_vanish (n : ℕ) : Limits.IsZero (groupCohomology (induced G N) (n+1)) := by
  haveI : Subsingleton (H G) := ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
  exact (isZero_groupCohomology_succ_of_subsingleton (coeff G N) n).of_iso
    (groupCohomology.coindIso (coeff G N) (n+1))

end
end MathLibrary.HomologicalAlgebra.TrivialSubgroupCoinduction
