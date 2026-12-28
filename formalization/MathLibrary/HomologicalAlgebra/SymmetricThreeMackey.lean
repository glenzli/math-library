import MathLibrary.HomologicalAlgebra.GroupCohomologyDoubleCoset
import MathLibrary.HomologicalAlgebra.CyclicGroupTrivialCoefficients
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! The actual two double cosets in the S₃ Mackey example and their
summands on genuine group cohomology. -/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open scoped BigOperators
open MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer
open MathLibrary.HomologicalAlgebra.GroupCohomologyDoubleCoset

namespace MathLibrary.HomologicalAlgebra.SymmetricThreeMackey

noncomputable section
abbrev G := Equiv.Perm (Fin 3)
def u : G := Equiv.swap 0 1
def t : G := Equiv.swap 0 2
def H : Subgroup G := Subgroup.zpowers u
def hu : H := ⟨u,Subgroup.mem_zpowers _⟩

theorem u_order : orderOf u = 2 := by
  apply orderOf_eq_prime
  · decide
  · decide

theorem mem_H (g : G) : g ∈ H ↔ g = 1 ∨ g = u := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← zpow_mod_orderOf, u_order] at hz
    have hz' : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hz' with he | he
    · left; simpa [he] using hz.symm
    · right; simpa [he] using hz.symm
  · rintro (rfl|rfl)
    · exact H.one_mem
    · exact Subgroup.mem_zpowers u

theorem H_cases (h : H) : h = 1 ∨ h = hu := by
  rcases (mem_H h.val).1 h.property with hh|hh
  · exact Or.inl (Subtype.ext hh)
  · exact Or.inr (Subtype.ext hh)

theorem hu_generates (h : H) : h ∈ Subgroup.zpowers hu := by
  rcases H_cases h with rfl|rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

local instance cyclicH : IsCyclic H := by unfold H; infer_instance
local instance groupHComm : CommGroup H := IsCyclic.commGroup
local instance finiteH : Fintype H := Fintype.ofFinite _
local instance finiteCosets : Fintype (G ⧸ H) := Fintype.ofFinite _

theorem H_card : Fintype.card H = 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_zpowers u).trans u_order

abbrev Q := G ⧸ H
def q (g : G) : Q := QuotientGroup.mk g

theorem q_eq (a b : G) : q a = q b ↔ a⁻¹*b = 1 ∨ a⁻¹*b = u := by
  rw [q,q,QuotientGroup.eq,mem_H]

theorem q1_qt : q 1 ≠ q t := by rw [ne_eq,q_eq]; decide
theorem q1_qut : q 1 ≠ q (u*t) := by rw [ne_eq,q_eq]; decide
theorem qt_qut : q t ≠ q (u*t) := by rw [ne_eq,q_eq]; decide

/-- The three actual left cosets are H, tH, utH. -/
theorem coset_cases (c : Q) : c = q 1 ∨ c = q t ∨ c = q (u*t) := by
  induction c using QuotientGroup.induction_on with
  | _ g =>
    change q g = q 1 ∨ q g = q t ∨ q g = q (u*t)
    simp only [q_eq]
    have h : ∀ g : G, (g⁻¹*1 = 1 ∨ g⁻¹*1 = u) ∨
        (g⁻¹*t = 1 ∨ g⁻¹*t = u) ∨ (g⁻¹*(u*t) = 1 ∨ g⁻¹*(u*t) = u) := by decide
    exact h g

theorem fixed_H_coset (h : H) : h • q 1 = q 1 := by
  change q ((h:G)*1) = q 1
  rw [mul_one]
  apply QuotientGroup.eq.mpr
  rw [mul_one]
  exact H.inv_mem h.property

theorem hu_moves_t : hu • q t = q (u*t) := rfl

theorem orbit_H (c : Q) : c ∈ MulAction.orbit H (q 1) ↔ c = q 1 := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h,rfl⟩
    exact fixed_H_coset h
  · rintro rfl
    exact ⟨1,one_smul _ _⟩

theorem orbit_t (c : Q) : c ∈ MulAction.orbit H (q t) ↔ c = q t ∨ c = q (u*t) := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h,rfl⟩
    rcases H_cases h with rfl|rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr hu_moves_t
  · rintro (rfl|rfl)
    · exact ⟨1,one_smul _ _⟩
    · exact ⟨hu,hu_moves_t⟩

/-- Stabilizers of the two actual orbits, in the subgroup H. -/
theorem stabilizer_one : intersectionAt H H 1 = ⊤ := by
  apply top_unique
  intro h _
  exact fixed_H_coset h

theorem stabilizer_t : intersectionAt H H t = ⊥ := by
  apply le_antisymm _ bot_le
  intro h hh
  change h • q t = q t at hh
  rcases H_cases h with rfl|rfl
  · exact Subgroup.one_mem _
  · exact False.elim (qt_qut (hh.symm.trans hu_moves_t))

abbrev D := DoubleCosets H H
def dc (g : G) : D := Quotient.mk'' (q g)

theorem dc_different : dc 1 ≠ dc t := by
  intro he
  have hr := Quotient.exact he
  change q 1 ∈ MulAction.orbit H (q t) at hr
  rcases (orbit_t (q 1)).1 hr with hh|hh
  · exact q1_qt hh
  · exact q1_qut hh

theorem dc_ut : dc (u*t) = dc t := by
  apply Quotient.sound
  change q (u*t) ∈ MulAction.orbit H (q t)
  exact (orbit_t _).2 (Or.inr rfl)

def rep (b : Bool) : G := if b then t else 1

theorem dc_bijective : Function.Bijective (fun b => dc (rep b)) := by
  constructor
  · intro b c he
    cases b <;> cases c
    · rfl
    · exact False.elim (dc_different he)
    · exact False.elim (dc_different he.symm)
    · rfl
  · intro d
    induction d using Quotient.inductionOn with
    | _ c =>
      rcases coset_cases c with h|h|h
      · exact ⟨false, congrArg (fun x : Q => (Quotient.mk'' x : D)) h.symm⟩
      · exact ⟨true, congrArg (fun x : Q => (Quotient.mk'' x : D)) h.symm⟩
      · exact ⟨true, dc_ut.symm.trans (congrArg (fun x : Q => (Quotient.mk'' x : D)) h.symm)⟩

def dcEquiv : Bool ≃ D := Equiv.ofBijective _ dc_bijective
def chooseRep (d : D) : G := rep (dcEquiv.symm d)
theorem chooseRep_valid (d : D) : dc (chooseRep d) = d :=
  dcEquiv.apply_symm_apply d

abbrev A : Rep ℤ G := Rep.trivial ℤ G (ZMod 2)
abbrev B := Rep.res H.subtype A
abbrev R : ProjectiveResolution (Rep.trivial ℤ G ℤ) := Rep.standardResolution ℤ G

/-- The stabilizer quotient for the identity orbit has one actual element. -/
@[implicit_reducible] def identityCosetUnique : Unique (H ⧸ intersectionAt H H 1) where
  default := QuotientGroup.mk (1 : H)
  uniq c := by
    induction c using QuotientGroup.induction_on with
    | _ h =>
      apply QuotientGroup.eq.mpr
      rw [stabilizer_one]
      exact Subgroup.mem_top _

/-- The identity orbit's summand is the original equivariant map, since
its actual stabilizer quotient is a singleton and t=1. -/
theorem identity_orbit_cochain {k : Type} [CommRing k] {P A' : Rep k G}
    (a : Rep.res H.subtype P ⟶ Rep.res H.subtype A') :
    orbitSummand H H (1:G) a = a := by
  letI : Fintype (H ⧸ intersectionAt H H 1) := stabilizerQuotientFintype H H 1
  letI : Unique (H ⧸ intersectionAt H H 1) := identityCosetUnique
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro p
  change (transfer (intersectionAt H H (1:G)) (conjugate H H 1 a)).hom p = a.hom p
  rw [transfer_apply, Fintype.sum_unique]
  change termValue (intersectionAt H H (1:G)) (conjugate H H 1 a) 1 p = a.hom p
  simp only [termValue, inv_one, map_one, Module.End.one_apply]
  change (conjugate H H (1:G) a).hom p = a.hom p
  rw [conjugate_apply, inv_one, map_one, Module.End.one_apply, map_one, Module.End.one_apply]

theorem identity_orbit_complex :
    orbitSummandCochains H H R.complex A (1:G) =
      𝟙 (subgroupCochains H R.complex A) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact identity_orbit_cochain a

/-- The actual identity orbit contributes the identity on group cohomology. -/
theorem identity_orbit (n : ℕ) :
    groupOrbitSummand H H R A (1:G) n = 𝟙 (groupCohomology B n) := by
  rw [groupOrbitSummand_homology, identity_orbit_complex]
  change (groupCohomologyIso B n (restrictedResolution H R)).hom ≫
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n).map
      (𝟙 (subgroupCochains H R.complex A)) ≫
       (groupCohomologyIso B n (restrictedResolution H R)).inv = _
  let I := groupCohomologyIso B n (restrictedResolution H R)
  let C := subgroupCochains H R.complex A
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n
  change I.hom ≫ F.map (𝟙 C) ≫ I.inv = 𝟙 _
  calc
    _ = I.hom ≫ 𝟙 (F.obj C) ≫ I.inv :=
      congrArg (fun f : F.obj C ⟶ F.obj C => I.hom ≫ f ≫ I.inv) (F.map_id C)
    _ = I.hom ≫ I.inv := congrArg (I.hom ≫ ·) (Category.id_comp I.inv)
    _ = _ := I.hom_inv_id

/-- The stabilizer of the other orbit is actually a trivial group. -/
@[implicit_reducible] def trivialStabilizer : Subsingleton (intersectionAt H H t) := by
  rw [stabilizer_t]
  infer_instance

theorem other_orbit_zero (n : ℕ) :
    groupOrbitSummand H H R A t (n+1) = 0 := by
  let L := intersectionAt H H t
  letI : Subsingleton L := trivialStabilizer
  letI := stabilizerQuotientFintype H H t
  change groupConjugation H H R A t (n+1) ≫
    groupTransfer L (restrictedResolution H R) B (n+1) = 0
  have hz := isZero_groupCohomology_succ_of_subsingleton (Rep.res L.subtype B) n
  rw [hz.eq_of_tgt (groupConjugation H H R A t (n+1)) 0, zero_comp]

/-- Mackey's actual formula with the two actual orbit representatives. -/
theorem transfer_restrict_positive (n : ℕ) :
    groupTransfer H R A (n+1) ≫ groupRestriction H R A (n+1) =
      𝟙 (groupCohomology B (n+1)) := by
  rw [group_double_coset_formula H H R A chooseRep chooseRep_valid]
  letI : Fintype D := doubleCosetsFintype H H
  change (∑ d : D, groupOrbitSummand H H R A (chooseRep d) (n+1)) = _
  rw [← Equiv.sum_comp dcEquiv, Fintype.sum_bool]
  simp only [chooseRep, Equiv.symm_apply_apply, rep]
  change groupOrbitSummand H H R A t (n+1) + groupOrbitSummand H H R A 1 (n+1) = _
  rw [identity_orbit, other_orbit_zero, zero_add]

/-- In degree 2 the source is a genuine copy of the group of order two,
by Mathlib's periodic cyclic resolution. -/
def H2Coordinate : groupCohomology B 2 ≅ ModuleCat.of ℤ (ZMod 2) :=
  CyclicGroupTrivialCoefficients.modularCoordinate (p:=2) (by rw [H_card]) hu hu_generates 2

def generatorH2 : groupCohomology B 2 := H2Coordinate.inv 1

theorem generator_nonzero : generatorH2 ≠ 0 := by
  intro h
  have he := congrArg H2Coordinate.hom h
  rw [show H2Coordinate.hom generatorH2 = 1 from H2Coordinate.inv_hom_id_apply 1, map_zero] at he
  exact (by decide : (1 : ZMod 2) ≠ 0) he

theorem generator_cases (x : groupCohomology B 2) : x = 0 ∨ x = generatorH2 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases h (H2Coordinate.hom x) with hx|hx
  · left
    have he := congrArg H2Coordinate.inv hx
    rw [H2Coordinate.hom_inv_id_apply, map_zero] at he
    exact he
  · right
    have he := congrArg H2Coordinate.inv hx
    rw [H2Coordinate.hom_inv_id_apply] at he
    exact he

set_option maxRecDepth 4000 in
/-- The actual transferred degree-two generator restricts to itself and
therefore is a nonzero element of H²(S₃, ℤ/2). -/
theorem generator_transfer_restrict :
    groupRestriction H R A 2 (groupTransfer H R A 2 generatorH2) = generatorH2 :=
  congrArg (fun f : groupCohomology B 2 ⟶ groupCohomology B 2 => f generatorH2)
    (transfer_restrict_positive 1)

theorem generator_transfer_nonzero : groupTransfer H R A 2 generatorH2 ≠ 0 := by
  intro h
  apply generator_nonzero
  rw [← generator_transfer_restrict,h,map_zero]

/-- Every nonzero degree-two class, in particular the nonzero extension
class described earlier in the textbook, has the same nonzero transfer.
No choice of generator is needed in this result. -/
theorem every_nonzero_transfer (x : groupCohomology B 2) (hx : x ≠ 0) :
    groupTransfer H R A 2 x ≠ 0 := by
  rcases generator_cases x with h|h
  · exact False.elim (hx h)
  · rw [h]
    exact generator_transfer_nonzero

end
end MathLibrary.HomologicalAlgebra.SymmetricThreeMackey
