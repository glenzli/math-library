import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! Crossed homomorphisms from the free abelian group on two generators,
for arbitrary integral coefficients with its given action. The existence
argument constructs actual sections into the semidirect product. -/
set_option autoImplicit false
open CategoryTheory groupCohomology
namespace MathLibrary.HomologicalAlgebra.FreeAbelianTwoCrossedPairs
noncomputable section

abbrev G := Multiplicative (ℤ × ℤ)
def g : G := Multiplicative.ofAdd (1,0)
def h : G := Multiplicative.ofAdd (0,1)

theorem coordinate_product (s : G) : g ^ s.toAdd.1 * h ^ s.toAdd.2 = s := by
  change Multiplicative.ofAdd (s.toAdd.1 • ((1,0) : ℤ × ℤ) +
    s.toAdd.2 • ((0,1) : ℤ × ℤ)) = s
  apply Multiplicative.toAdd.injective
  change (s.toAdd.1 • ((1,0) : ℤ × ℤ) + s.toAdd.2 • ((0,1) : ℤ × ℤ)) = s.toAdd
  ext <;> simp

variable {V : Type} [AddCommGroup V] (ρ : Representation ℤ G V)

theorem generator_actions_commute : Commute (ρ g) (ρ h) := by
  show ρ g * ρ h = ρ h * ρ g
  rw [← map_mul, ← map_mul, mul_comm g h]

/-- The given representation yields the actual action by group automorphisms. -/
def action : G →* MulAut (Multiplicative V) where
  toFun s :=
    { toFun := fun m => Multiplicative.ofAdd (ρ s m.toAdd)
      invFun := fun m => Multiplicative.ofAdd (ρ s⁻¹ m.toAdd)
      left_inv := by
        intro m
        change Multiplicative.ofAdd (ρ s⁻¹ (ρ s m.toAdd)) = m
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := by
        intro m
        change Multiplicative.ofAdd (ρ s (ρ s⁻¹ m.toAdd)) = m
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      map_mul' := by
        intro m n
        change Multiplicative.ofAdd (ρ s (m.toAdd+n.toAdd)) =
          Multiplicative.ofAdd (ρ s m.toAdd + ρ s n.toAdd)
        rw [map_add] }
  map_one' := by ext m; change Multiplicative.ofAdd (ρ 1 m.toAdd) = m; rw [map_one]; rfl
  map_mul' s t := by
    ext m
    change Multiplicative.ofAdd (ρ (s*t) m.toAdd) =
      Multiplicative.ofAdd (ρ s (ρ t m.toAdd))
    rw [map_mul, Module.End.mul_apply]

abbrev Semi := Multiplicative V ⋊[action ρ] G

def liftPair (x : V) (s : G) : Semi ρ := ⟨Multiplicative.ofAdd x,s⟩

theorem lift_mul (x y : V) (s t : G) :
    liftPair ρ x s * liftPair ρ y t = liftPair ρ (x + ρ s y) (s*t) := rfl

def relationMap : (V × V) →ₗ[ℤ] V :=
  (ρ g - LinearMap.id).comp (LinearMap.snd ℤ V V) -
    (ρ h - LinearMap.id).comp (LinearMap.fst ℤ V V)

abbrev Pairs := (relationMap ρ).ker

theorem pair_condition (p : V × V) : p ∈ Pairs ρ ↔
    ρ g p.2 - p.2 = ρ h p.1 - p.1 := by
  change ρ g p.2 - p.2 - (ρ h p.1 - p.1) = 0 ↔ _
  exact sub_eq_zero

theorem lifts_commute (p : Pairs ρ) :
    Commute (liftPair ρ p.val.1 g) (liftPair ρ p.val.2 h) := by
  have hp := (pair_condition ρ p.val).mp p.property
  show _ * _ = _ * _
  rw [lift_mul, lift_mul, mul_comm g h]
  congr 1
  apply sub_eq_zero.mp
  calc
    _ = (ρ g p.val.2 - p.val.2) - (ρ h p.val.1 - p.val.1) := by abel
    _ = 0 := sub_eq_zero.mpr hp

def liftedSection (p : Pairs ρ) : G →* Semi ρ where
  toFun s := (liftPair ρ p.val.1 g) ^ s.toAdd.1 * (liftPair ρ p.val.2 h) ^ s.toAdd.2
  map_one' := by change _ ^ (0 : ℤ) * _ ^ (0 : ℤ) = _; simp
  map_mul' s t := by
    change _ ^ (s.toAdd.1+t.toAdd.1) * _ ^ (s.toAdd.2+t.toAdd.2) =
      (_ ^ s.toAdd.1 * _ ^ s.toAdd.2) * (_ ^ t.toAdd.1 * _ ^ t.toAdd.2)
    rw [zpow_add,zpow_add]
    have hc := ((lifts_commute ρ p).zpow_zpow t.toAdd.1 s.toAdd.2).eq
    simp only [mul_assoc]
    rw [← mul_assoc ((liftPair ρ p.val.1 g) ^ t.toAdd.1), hc, mul_assoc]

theorem section_right (p : Pairs ρ) (s : G) : (liftedSection ρ p s).right = s := by
  change SemidirectProduct.rightHom ((liftPair ρ p.val.1 g) ^ s.toAdd.1 * (liftPair ρ p.val.2 h) ^ s.toAdd.2 : Semi ρ) = s
  rw [map_mul, map_zpow, map_zpow]
  exact coordinate_product s

theorem section_g (p : Pairs ρ) : liftedSection ρ p g = liftPair ρ p.val.1 g := by
  change (liftPair ρ p.val.1 g) ^ (1 : ℤ) * (liftPair ρ p.val.2 h) ^ (0 : ℤ) = _; simp

theorem section_h (p : Pairs ρ) : liftedSection ρ p h = liftPair ρ p.val.2 h := by
  change (liftPair ρ p.val.1 g) ^ (0 : ℤ) * (liftPair ρ p.val.2 h) ^ (1 : ℤ) = _; simp

def cocycleFromPair (p : Pairs ρ) : cocycles₁ (Rep.of ρ) :=
  ⟨fun s => (liftedSection ρ p s).left.toAdd, (mem_cocycles₁_iff _).2 (by
    intro s t
    have hh := congrArg (fun z : Semi ρ => z.left.toAdd) (map_mul (liftedSection ρ p) s t)
    change (liftedSection ρ p (s*t)).left.toAdd =
      (liftedSection ρ p s).left.toAdd +
        ρ (liftedSection ρ p s).right (liftedSection ρ p t).left.toAdd at hh
    rw [section_right] at hh
    simpa only [add_comm] using hh)⟩

theorem cocycle_pair_g (p : Pairs ρ) : cocycleFromPair ρ p g = p.val.1 := by
  change (liftedSection ρ p g).left.toAdd = _
  rw [section_g]; rfl

theorem cocycle_pair_h (p : Pairs ρ) : cocycleFromPair ρ p h = p.val.2 := by
  change (liftedSection ρ p h).left.toAdd = _
  rw [section_h]; rfl

def graph (f : cocycles₁ (Rep.of ρ)) : G →* Semi ρ where
  toFun s := liftPair ρ (f s) s
  map_one' := by rw [cocycles₁_map_one]; rfl
  map_mul' s t := by
    rw [lift_mul, (mem_cocycles₁_iff f).mp f.property, add_comm (ρ s (f t))]

theorem cocycle_determined (f f' : cocycles₁ (Rep.of ρ)) (hg : f g = f' g) (hh : f h = f' h) : f = f' := by
  apply cocycles₁_ext
  intro s
  have eqg : graph ρ f g = graph ρ f' g := by change liftPair ρ (f g) g = _; rw [hg]; rfl
  have eqh : graph ρ f h = graph ρ f' h := by change liftPair ρ (f h) h = _; rw [hh]; rfl
  have eqs : graph ρ f s = graph ρ f' s := by
    rw [← coordinate_product s, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, eqg, eqh]
  exact congrArg (fun z : Semi ρ => z.left.toAdd) eqs

def pairFromCocycle (f : cocycles₁ (Rep.of ρ)) : Pairs ρ := ⟨(f g,f h), by
  apply (pair_condition ρ _).mpr
  have hx := (mem_cocycles₁_iff f).mp f.property g h
  have hy := (mem_cocycles₁_iff f).mp f.property h g
  rw [mul_comm h g] at hy
  have he := hx.symm.trans hy
  change ρ g (f h) - f h = ρ h (f g) - f g
  rw [← sub_eq_zero]
  calc
    ρ g (f h) - f h - (ρ h (f g) - f g) =
      (ρ g (f h) + f g) - (ρ h (f g) + f h) := by abel
    _ = 0 := sub_eq_zero.mpr he⟩

def cocycleCoordinates : cocycles₁ (Rep.of ρ) ≃ₗ[ℤ] Pairs ρ where
  toFun := pairFromCocycle ρ
  invFun := cocycleFromPair ρ
  left_inv f := cocycle_determined ρ _ _ (cocycle_pair_g ρ _) (cocycle_pair_h ρ _)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact cocycle_pair_g ρ p
    · exact cocycle_pair_h ρ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual principal cocycle corresponds to the two generator differences. -/
def principal : V →ₗ[ℤ] Pairs ρ :=
  (cocycleCoordinates ρ).toLinearMap.comp ((d₀₁ (Rep.of ρ)).hom.codRestrict (cocycles₁ (Rep.of ρ))
    (fun m => d₀₁_apply_mem_cocycles₁ (A := Rep.of ρ) m))

theorem principal_formula (m : V) : (principal ρ m).val = (ρ g m-m,ρ h m-m) := by
  rfl

def pairToH1 : Pairs ρ →ₗ[ℤ] H1 (Rep.of ρ) where
  toFun p := (H1π (Rep.of ρ)) ((cocycleCoordinates ρ).symm p)
  map_add' p q := by rw [map_add, map_add]
  map_smul' r p := by
    rw [map_smul]
    exact (H1π (Rep.of ρ)).hom.map_smul r ((cocycleCoordinates ρ).symm p)

theorem pairToH1_surjective : Function.Surjective (pairToH1 ρ) := by
  intro x
  refine H1_induction_on x ?_
  intro f
  exact ⟨cocycleCoordinates ρ f, by
    change (H1π (Rep.of ρ)) ((cocycleCoordinates ρ).symm ((cocycleCoordinates ρ) f)) = _
    rw [LinearEquiv.symm_apply_apply]⟩

theorem pairToH1_ker : (pairToH1 ρ).ker = (principal ρ).range := by
  ext p
  change (H1π (Rep.of ρ)) ((cocycleCoordinates ρ).symm p) = 0 ↔ ∃ m, principal ρ m = p
  rw [H1π_eq_zero_iff]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m, ?_⟩
    apply (cocycleCoordinates ρ).symm.injective
    change (cocycleCoordinates ρ).symm ((cocycleCoordinates ρ) ⟨(d₀₁ (Rep.of ρ)).hom m, _⟩) = _
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext hm
  · rintro ⟨m, rfl⟩
    exact ⟨m, by
      change (d₀₁ (Rep.of ρ)).hom m = ((cocycleCoordinates ρ).symm ((cocycleCoordinates ρ) ⟨(d₀₁ (Rep.of ρ)).hom m, _⟩)).val
      rw [LinearEquiv.symm_apply_apply]⟩

/-- Genuine H¹ is the exact quotient of admissible pairs by principal pairs. -/
def H1Coordinates : H1 (Rep.of ρ) ≅ ModuleCat.of ℤ (Pairs ρ ⧸ (principal ρ).range) :=
  (((Submodule.quotEquivOfEq _ _ (pairToH1_ker ρ).symm).trans
    ((pairToH1 ρ).quotKerEquivOfSurjective (pairToH1_surjective ρ))).symm).toModuleIso

end
end MathLibrary.HomologicalAlgebra.FreeAbelianTwoCrossedPairs
