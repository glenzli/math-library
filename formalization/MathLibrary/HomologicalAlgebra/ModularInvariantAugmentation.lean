import Mathlib.RepresentationTheory.Invariants
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Averaging solves invariant lifting when the order is invertible;
the actual regular group-algebra augmentation for a cyclic prime group
has zero map on invariants in characteristic p. -/
set_option autoImplicit false
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.ModularInvariantAugmentation
open Representation
noncomputable section

section Averaging
variable {k G V W : Type*} [CommRing k] [Group G] [Fintype G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : Representation k G V) (σ : Representation k G W)
variable (f : ρ.IntertwiningMap σ)

def onInvariants : ρ.invariants →ₗ[k] σ.invariants :=
  (f.toLinearMap.comp ρ.invariants.subtype).codRestrict σ.invariants (by
    intro v g
    change σ g (f v) = f v
    rw [← f.isIntertwining, v.property g])

variable [Invertible (Fintype.card G : k)]

theorem average_formula (v : V) :
    ρ.averageMap v = ⅟(Fintype.card G : k) • ∑ g : G, ρ g v := by
  simp [Representation.averageMap, GroupAlgebra.average, map_sum]

theorem average_natural (v : V) :
    f (ρ.averageMap v) = σ.averageMap (f v) := by
  rw [average_formula, average_formula]
  simp only [map_smul, map_sum, f.isIntertwining]

theorem surj_invariants (hf : Function.Surjective f) :
    Function.Surjective (onInvariants ρ σ f) := by
  intro n
  obtain ⟨m,hm⟩ := hf n
  refine ⟨⟨ρ.averageMap m, ρ.averageMap_invariant m⟩, ?_⟩
  apply Subtype.ext
  change f (ρ.averageMap m) = (n : W)
  rw [average_natural, hm]
  exact σ.averageMap_id n n.property
end Averaging

section Regular
variable (k G : Type*) [CommRing k] [Group G] [Fintype G]
abbrev A := G →₀ k
def regular := Representation.leftRegular k G
def triv := Representation.trivial k G k

def normVector : A k G := ∑ g : G, Finsupp.single g 1

omit [Group G] in
theorem norm_coeff (g : G) : normVector k G g = 1 := by
  classical
  simp [normVector, Finsupp.single_apply]

omit [Fintype G] in
theorem regular_coeff (g h : G) (z : A k G) :
    regular k G g z (g*h) = z h := by
  change Finsupp.mapDomain (fun x : G => g*x) z (g*h) = _
  exact Finsupp.mapDomain_apply ((Group.mulLeft_bijective g).injective) z h

theorem norm_invariant : normVector k G ∈ (regular k G).invariants := by
  intro g
  apply Finsupp.ext
  intro h
  obtain ⟨z,rfl⟩ := (Group.mulLeft_bijective g).surjective h
  rw [regular_coeff, norm_coeff, norm_coeff]

omit [Fintype G] in
theorem invariant_coeff_constant {z : A k G} (hz : z ∈ (regular k G).invariants) (g : G) :
    z g = z 1 := by
  have h := congrArg (fun p : A k G => p (g*1)) (hz g)
  change regular k G g z (g*1) = z (g*1) at h
  rw [regular_coeff, mul_one] at h
  exact h.symm

def invariantFromScalar (r : k) : (regular k G).invariants :=
  ⟨r • normVector k G, (regular k G).invariants.smul_mem r (norm_invariant k G)⟩

def invariantEquiv : (regular k G).invariants ≃ₗ[k] k where
  toFun z := z.val 1
  invFun := invariantFromScalar k G
  left_inv z := by
    apply Subtype.ext
    apply Finsupp.ext
    intro g
    change (z.val 1 • normVector k G) g = z.val g
    rw [Finsupp.smul_apply, norm_coeff, smul_eq_mul, mul_one]
    exact (invariant_coeff_constant k G z.property g).symm
  right_inv r := by
    change (r • normVector k G) 1 = r
    rw [Finsupp.smul_apply, norm_coeff, smul_eq_mul, mul_one]
  map_add' z w := rfl
  map_smul' r z := rfl

theorem norm_nonzero [Nontrivial k] : normVector k G ≠ 0 := by
  intro h
  have hc := norm_coeff k G 1
  rw [h, Finsupp.zero_apply] at hc
  exact zero_ne_one hc

def augmentationLinear : A k G →ₗ[k] k := Finsupp.linearCombination k (fun _ : G => 1)

omit [Group G] [Fintype G] in
@[simp] theorem augmentation_single (g : G) (r : k) :
    augmentationLinear k G (Finsupp.single g r) = r := by
  simp [augmentationLinear]

def augmentation : (regular k G).IntertwiningMap (triv k G) :=
  (augmentationLinear k G).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro g z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | single h r =>
      change augmentationLinear k G (Representation.ofMulAction k G G g (Finsupp.single h r)) = _
      rw [Representation.ofMulAction_single, augmentation_single]
      simp [triv])

omit [Fintype G] in
theorem augmentation_surjective : Function.Surjective (augmentation k G) := by
  intro r
  exact ⟨Finsupp.single (1 : G) r, augmentation_single k G 1 r⟩

theorem augmentation_norm :
    augmentation k G (normVector k G) = (Fintype.card G : k) := by
  change augmentationLinear k G (normVector k G) = _
  simp [normVector, map_sum]

def augmentationFixed :
    (regular k G).invariants →ₗ[k] (triv k G).invariants :=
  onInvariants (regular k G) (triv k G) (augmentation k G)

def trivialInvariantEquiv : (triv k G).invariants ≃ₗ[k] k where
  toFun z := z
  invFun r := ⟨r, fun g => Representation.trivial_apply k g r⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem augmentationFixed_coordinate (r : k) :
    trivialInvariantEquiv k G (augmentationFixed k G ((invariantEquiv k G).symm r)) =
      r * (Fintype.card G : k) := by
  change augmentation k G (r • normVector k G) = _
  rw [map_smul, augmentation_norm, smul_eq_mul]
end Regular

section Prime
variable (p : ℕ) [Fact p.Prime]
abbrev Cp := Multiplicative (ZMod p)

theorem prime_card_zero : (Fintype.card (Cp p) : ZMod p) = 0 := by
  have e : Cp p ≃ ZMod p :=
    { toFun := Multiplicative.toAdd
      invFun := Multiplicative.ofAdd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, ZMod.card, ZMod.natCast_self]

theorem modular_fixed_zero :
    augmentationFixed (ZMod p) (Cp p) = 0 := by
  apply LinearMap.ext
  intro z
  apply (trivialInvariantEquiv (ZMod p) (Cp p)).injective
  obtain ⟨r, rfl⟩ := (invariantEquiv (ZMod p) (Cp p)).symm.surjective z
  rw [augmentationFixed_coordinate, prime_card_zero, mul_zero]
  change 0 = trivialInvariantEquiv (ZMod p) (Cp p) 0
  rw [map_zero]

theorem modular_fixed_not_surjective :
    ¬Function.Surjective (augmentationFixed (ZMod p) (Cp p)) := by
  intro h
  let n := (trivialInvariantEquiv (ZMod p) (Cp p)).symm 1
  obtain ⟨z,hz⟩ := h n
  rw [modular_fixed_zero, LinearMap.zero_apply] at hz
  have hh := congrArg (trivialInvariantEquiv (ZMod p) (Cp p)) hz
  rw [map_zero] at hh
  exact zero_ne_one (hh.trans (LinearEquiv.apply_symm_apply _ _))
end Prime

end
end MathLibrary.HomologicalAlgebra.ModularInvariantAugmentation
