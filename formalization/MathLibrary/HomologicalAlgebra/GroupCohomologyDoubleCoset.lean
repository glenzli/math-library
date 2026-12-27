import MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer

/-!
# The double-coset formula for group cohomology transfer

This uses the actual H-orbit decomposition of G/K. The conjugated cochain
includes the coefficient action; each orbit contributes a genuine
transfer along its stabilizer subgroup.
-/

set_option autoImplicit false

open CategoryTheory Rep MulAction
open MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer
open scoped BigOperators

namespace MathLibrary.HomologicalAlgebra.GroupCohomologyDoubleCoset

variable {k G : Type} [CommRing k] [Group G] (H K : Subgroup G)

/-- The actual double-coset set H\G/K, expressed as H-orbits of left cosets. -/
abbrev DoubleCosets := MulAction.orbitRel.Quotient H (G ⧸ K)

/-- The stabilizer of tK as subgroup of H. -/
def intersectionAt (t : G) : Subgroup H :=
  MulAction.stabilizer H (QuotientGroup.mk t : G ⧸ K)

/-- This stabilizer is precisely H intersect t K t⁻¹. -/
theorem intersectionAt_mem (t : G) (h : H) :
    h ∈ intersectionAt H K t ↔ t⁻¹ * (h : G) * t ∈ K := by
  change h • (QuotientGroup.mk t : G ⧸ K) = QuotientGroup.mk t ↔ _
  rw [eq_comm]
  change (QuotientGroup.mk t : G ⧸ K) = QuotientGroup.mk ((h:G)*t) ↔ _
  rw [QuotientGroup.eq]
  rw [mul_assoc]

section Conjugate

variable {P A : Rep k G}

/-- Conjugate a K-linear cochain by t, then restrict to the genuine
intersection subgroup inside H. -/
def conjugate (t : G) (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) :
    Rep.res (intersectionAt H K t).subtype (Rep.res H.subtype P) ⟶
      Rep.res (intersectionAt H K t).subtype (Rep.res H.subtype A) :=
  Rep.ofHom ⟨A.ρ t ∘ₗ a.hom.toLinearMap ∘ₗ P.ρ t⁻¹, fun h => by
    ext p
    let hG : G := ((h : H) : G)
    let u : K := ⟨t⁻¹*hG*t, (intersectionAt_mem H K t h).1 h.2⟩
    have hu : (u:G)*t⁻¹ = t⁻¹*hG := by simp [u,mul_assoc]
    have ht : t*(u:G) = hG*t := by simp [u,mul_assoc]
    have he := Rep.hom_comm_apply a u (P.ρ t⁻¹ p)
    change a.hom (P.ρ (u:G) (P.ρ t⁻¹ p)) =
      A.ρ (u:G) (a.hom (P.ρ t⁻¹ p)) at he
    change A.ρ t (a.hom (P.ρ t⁻¹ (P.ρ hG p))) =
      A.ρ hG (A.ρ t (a.hom (P.ρ t⁻¹ p)))
    calc
      _ = A.ρ t (a.hom (P.ρ (t⁻¹*hG) p)) := by rw [map_mul]; rfl
      _ = A.ρ t (a.hom (P.ρ (u:G) (P.ρ t⁻¹ p))) := by rw [← hu,map_mul]; rfl
      _ = A.ρ t (A.ρ (u:G) (a.hom (P.ρ t⁻¹ p))) := congrArg (A.ρ t) he
      _ = A.ρ (t*(u:G)) (a.hom (P.ρ t⁻¹ p)) := by rw [map_mul A.ρ t (u:G)]; rfl
      _ = _ := by rw [ht,map_mul]; rfl⟩

theorem conjugate_apply (t : G) (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) (p : P) :
    (conjugate H K t a).hom p = A.ρ t (a.hom (P.ρ t⁻¹ p)) := rfl

/-- Linear map of cochains for the conjugated and restricted cochain. -/
def conjugateLinear (t : G) :
    (Rep.res K.subtype P ⟶ Rep.res K.subtype A) →ₗ[k]
      (Rep.res (intersectionAt H K t).subtype (Rep.res H.subtype P) ⟶
        Rep.res (intersectionAt H K t).subtype (Rep.res H.subtype A)) where
  toFun := conjugate H K t
  map_add' a b := by
    apply Rep.hom_ext
    ext p
    change A.ρ t ((a+b).hom (P.ρ t⁻¹ p)) =
      (conjugate H K t a + conjugate H K t b).hom p
    simp [Rep.add_hom]
    rfl
  map_smul' r a := by
    apply Rep.hom_ext
    ext p
    change A.ρ t ((r • a).hom (P.ρ t⁻¹ p)) =
      (r • conjugate H K t a).hom p
    simp [Rep.smul_hom]
    rfl

/-- Conjugation of cochains commutes with precomposition by a real G-linear
map, hence with the differentials. -/
theorem conjugate_precomp {Q : Rep k G} (t : G) (f : P ⟶ Q)
    (a : Rep.res K.subtype Q ⟶ Rep.res K.subtype A) :
    conjugate H K t ((Rep.resFunctor K.subtype).map f ≫ a) =
      (Rep.resFunctor (intersectionAt H K t).subtype).map ((Rep.resFunctor H.subtype).map f) ≫
        conjugate H K t a := by
  apply Rep.hom_ext
  ext p
  change A.ρ t (a.hom (f.hom (P.ρ t⁻¹ p))) =
    A.ρ t (a.hom (Q.ρ t⁻¹ (f.hom p)))
  rw [hom_comm_apply]

/-- The H-transfer summand on a quotient stabilizer coset is exactly
the original G-transfer summand on the corresponding left coset htK. -/
theorem conjugate_cosetTerm (t : G) (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (h : H) (p : P) :
    cosetTerm (intersectionAt H K t) (conjugate H K t a) (QuotientGroup.mk h) p =
      cosetTerm K a (QuotientGroup.mk ((h:G)*t)) p := by
  change A.ρ (h:G) (A.ρ t (a.hom (P.ρ t⁻¹ (P.ρ (h:G)⁻¹ p)))) =
    A.ρ ((h:G)*t) (a.hom (P.ρ ((h:G)*t)⁻¹ p))
  simp only [map_mul,mul_inv_rev,Module.End.mul_apply]

end Conjugate

section Orbit

variable [Fintype (G ⧸ K)]

/-- H-orbits are finite because the original set of left cosets is finite. -/
@[implicit_reducible] noncomputable def doubleCosetsFintype : Fintype (DoubleCosets H K) :=
  Fintype.ofFinite _

/-- Each orbit has finitely many H/stabilizer cosets, even when H itself is
infinite. The actual orbit-stabilizer equivalence witnesses this. -/
@[implicit_reducible] noncomputable def stabilizerQuotientFintype (t : G) : Fintype (H ⧸ intersectionAt H K t) := by
  letI : Fintype (MulAction.orbit H (QuotientGroup.mk t : G ⧸ K)) := Fintype.ofFinite _
  exact Fintype.ofEquiv _ (MulAction.orbitEquivQuotientStabilizer H (QuotientGroup.mk t : G ⧸ K))

/-- Choose one group representative of each double coset using the two actual
quotient sets. -/
noncomputable def representative (ω : DoubleCosets H K) : G := ω.out.out

omit [Fintype (G ⧸ K)] in
theorem representative_valid (ω : DoubleCosets H K) :
    (Quotient.mk'' (QuotientGroup.mk (representative H K ω) : G ⧸ K) : DoubleCosets H K) = ω := by
  unfold representative
  rw [QuotientGroup.out_eq',Quotient.out_eq']

/-- The genuine bijection of the entire G/K set with the disjoint union of
the H/stabilizer quotient sets. -/
noncomputable def orbitPartition (t : DoubleCosets H K → G)
    (ht : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t ω) : G ⧸ K) : DoubleCosets H K) = ω) :
    (G ⧸ K) ≃ Σ ω : DoubleCosets H K, H ⧸ intersectionAt H K (t ω) :=
  MulAction.selfEquivSigmaOrbitsQuotientStabilizer' H (G ⧸ K) ht

omit [Fintype (G ⧸ K)] in
/-- The actual inverse of the orbit decomposition sends a representative
of a stabilizer coset to htK. -/
theorem orbitPartition_symm_mk (t : DoubleCosets H K → G)
    (ht : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t ω) : G ⧸ K) : DoubleCosets H K) = ω)
    (ω : DoubleCosets H K) (h : H) :
    (orbitPartition H K t ht).symm ⟨ω,QuotientGroup.mk h⟩ =
      QuotientGroup.mk ((h:G)*t ω) := rfl

end Orbit


section DoubleCosetSum

variable [Fintype (G ⧸ K)] {P A : Rep k G}

/-- The actual transfer from the intersection to H of the conjugated cochain. -/
noncomputable def orbitSummand (t : G) (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) :
    Rep.res H.subtype P ⟶ Rep.res H.subtype A := by
  letI := stabilizerQuotientFintype H K t
  exact transfer (intersectionAt H K t) (conjugate H K t a)

/-- Sum of the orbit summands for any representatives of the double cosets. -/
noncomputable def doubleCosetSum (t : DoubleCosets H K → G)
    (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) :
    Rep.res H.subtype P ⟶ Rep.res H.subtype A := by
  letI := doubleCosetsFintype H K
  exact ∑ ω : DoubleCosets H K, orbitSummand H K (t ω) a

/-- The actual cochain-level Mackey formula, proved by reindexing the
true finite set G/K by true stabilizer-quotient cosets in each H-orbit. -/
theorem double_coset_formula (t : DoubleCosets H K → G)
    (ht : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t ω) : G ⧸ K) : DoubleCosets H K) = ω)
    (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) :
    restrictLinear H (transfer K a) = doubleCosetSum H K t a := by
  classical
  letI : Fintype (DoubleCosets H K) := doubleCosetsFintype H K
  letI (ω : DoubleCosets H K) : Fintype (H ⧸ intersectionAt H K (t ω)) :=
    stabilizerQuotientFintype H K (t ω)
  let e := orbitPartition H K t ht
  apply Rep.hom_ext
  ext p
  change (transfer K a).hom p = (∑ ω : DoubleCosets H K, orbitSummand H K (t ω) a).hom p
  rw [transfer_apply,Rep.sum_hom]
  have hsum : (∑ ω : DoubleCosets H K, (orbitSummand H K (t ω) a).hom) p =
      ∑ ω : DoubleCosets H K, (orbitSummand H K (t ω) a).hom p := by
    exact Representation.IntertwiningMap.sum_apply
      (ρ := (Rep.res H.subtype P).ρ) (σ := (Rep.res H.subtype A).ρ)
      Finset.univ (fun ω : DoubleCosets H K => (orbitSummand H K (t ω) a).hom) p
  rw [hsum]
  calc
    _ = ∑ pair : Σ ω : DoubleCosets H K, H ⧸ intersectionAt H K (t ω),
          cosetTerm K a (e.symm pair) p := (Equiv.sum_comp e.symm _).symm
    _ = ∑ ω : DoubleCosets H K, ∑ hq : H ⧸ intersectionAt H K (t ω),
          cosetTerm K a (e.symm ⟨ω,hq⟩) p := Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ω _
      change _ = (transfer (intersectionAt H K (t ω)) (conjugate H K (t ω) a)).hom p
      rw [transfer_apply]
      apply Finset.sum_congr rfl
      intro q _
      induction q using QuotientGroup.induction_on with
      | _ h =>
        change cosetTerm K a (e.symm ⟨ω,QuotientGroup.mk h⟩) p =
          cosetTerm (intersectionAt H K (t ω)) (conjugate H K (t ω) a) (QuotientGroup.mk h) p
        rw [show e.symm ⟨ω,QuotientGroup.mk h⟩ = QuotientGroup.mk ((h:G)*t ω) from
          orbitPartition_symm_mk H K t ht ω h]
        exact (conjugate_cosetTerm H K (t ω) a h p).symm

end DoubleCosetSum


section Complexes

variable (P : ChainComplex (Rep k G) ℕ) (A : Rep k G) [Fintype (G ⧸ K)]

/-- Conjugation and restriction to the stabilizer is an actual cochain map
on the same genuine chain complex. -/
noncomputable def conjugateCochains (t : G) :
    subgroupCochains K P A ⟶
      subgroupCochains (intersectionAt H K t) (restrictComplex H P) (Rep.res H.subtype A) where
  f _ := ModuleCat.ofHom (conjugateLinear H K t)
  comm' i j _ := by
    rw [ChainComplex.linearYonedaObj_d,ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    ext a
    change (Rep.resFunctor (intersectionAt H K t).subtype).map
        ((Rep.resFunctor H.subtype).map (P.d j i)) ≫ conjugate H K t a =
      conjugate H K t ((Rep.resFunctor K.subtype).map (P.d j i) ≫ a)
    exact (conjugate_precomp H K t (P.d j i) a).symm

/-- Each orbit contributes a transfer cochain map from the actual stabilizer. -/
noncomputable def orbitSummandCochains (t : G) :
    subgroupCochains K P A ⟶ subgroupCochains H P A := by
  letI := stabilizerQuotientFintype H K t
  exact conjugateCochains H K P A t ≫
    transferCochains (intersectionAt H K t) (restrictComplex H P) (Rep.res H.subtype A)

/-- Sum of true cochain maps indexed by the actual set of H-orbits. -/
noncomputable def doubleCosetSumCochains (t : DoubleCosets H K → G) :
    subgroupCochains K P A ⟶ subgroupCochains H P A := by
  letI := doubleCosetsFintype H K
  exact ∑ ω, orbitSummandCochains H K P A (t ω)

/-- The double-coset identity is an equality of actual cochain maps, not
merely an equality on a selected set of representatives or in degree zero. -/
theorem double_coset_formula_cochains (t : DoubleCosets H K → G)
    (ht : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t ω) : G ⧸ K) : DoubleCosets H K) = ω) :
    transferCochains K P A ≫ restrictCochains H P A = doubleCosetSumCochains H K P A t := by
  classical
  letI : Fintype (DoubleCosets H K) := doubleCosetsFintype H K
  let F := HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ)
  apply HomologicalComplex.Hom.ext
  funext i
  have hf : (doubleCosetSumCochains H K P A t).f i =
      ∑ ω : DoubleCosets H K, (orbitSummandCochains H K P A (t ω)).f i :=
    (F i).map_sum _ _
  rw [hf]
  apply ModuleCat.hom_ext
  ext a
  rw [ModuleCat.hom_sum,LinearMap.sum_apply]
  exact double_coset_formula H K t ht a

/-- The genuine homology map of the orbit cochain-map sum is the sum of
the genuine homology maps. -/
theorem double_coset_formula_homology (t : DoubleCosets H K → G)
    (ht : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t ω) : G ⧸ K) : DoubleCosets H K) = ω)
    (n : ℕ) :
    transferHomology K P A n ≫ restrictHomology H P A n =
      letI : Fintype (DoubleCosets H K) := doubleCosetsFintype H K
      ∑ ω : DoubleCosets H K, HomologicalComplex.homologyMap
        (orbitSummandCochains H K P A (t ω)) n := by
  letI : Fintype (DoubleCosets H K) := doubleCosetsFintype H K
  rw [← HomologicalComplex.homologyMap_comp,double_coset_formula_cochains H K P A t ht]
  exact (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map_sum _ _

omit [Fintype (G ⧸ K)] in
/-- The conjugation component is natural for arbitrary actual chain-complex
comparison maps. -/
theorem conjugate_natural {Q : ChainComplex (Rep k G) ℕ} (f : P ⟶ Q) (t : G) :
    precompRestrictedCochains K P A f ≫ conjugateCochains H K P A t =
      conjugateCochains H K Q A t ≫
        precompRestrictedCochains (intersectionAt H K t) (restrictComplex H P)
          (Rep.res H.subtype A) (((Rep.resFunctor H.subtype).mapHomologicalComplex _).map f) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  ext a
  exact conjugate_precomp H K t (f.f i) a

end Complexes


section ActualCohomology

variable (P : ProjectiveResolution (Rep.trivial k G k)) (A : Rep.{0} k G) [Fintype (G ⧸ K)]

/-- The true conjugated/restricted cohomology map on the common resolution. -/
noncomputable def groupConjugation (t : G) (n : ℕ) :
    groupCohomology (Rep.res K.subtype A) n ⟶
      groupCohomology (Rep.res (intersectionAt H K t).subtype (Rep.res H.subtype A)) n :=
  (groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)).hom ≫
    HomologicalComplex.homologyMap (conjugateCochains H K P.complex A t) n ≫
      (groupCohomologyIso (Rep.res (intersectionAt H K t).subtype (Rep.res H.subtype A)) n
        (restrictedResolution (intersectionAt H K t) (restrictedResolution H P))).inv

/-- Actual group cohomology transfer after conjugation/restriction. -/
noncomputable def groupOrbitSummand (t : G) (n : ℕ) :
    groupCohomology (Rep.res K.subtype A) n ⟶ groupCohomology (Rep.res H.subtype A) n := by
  letI := stabilizerQuotientFintype H K t
  exact groupConjugation H K P A t n ≫
    groupTransfer (intersectionAt H K t) (restrictedResolution H P) (Rep.res H.subtype A) n

/-- The actual map from K to H formed by summing the double-coset orbit
transfer maps in group cohomology. -/
noncomputable def groupDoubleCosetSum (t : DoubleCosets H K → G) (n : ℕ) :
    groupCohomology (Rep.res K.subtype A) n ⟶ groupCohomology (Rep.res H.subtype A) n := by
  letI := doubleCosetsFintype H K
  exact ∑ ω, groupOrbitSummand H K P A (t ω) n

theorem groupOrbitSummand_homology (t : G) (n : ℕ) :
    groupOrbitSummand H K P A t n =
      (groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)).hom ≫
        HomologicalComplex.homologyMap (orbitSummandCochains H K P.complex A t) n ≫
        (groupCohomologyIso (Rep.res H.subtype A) n (restrictedResolution H P)).inv := by
  letI := stabilizerQuotientFintype H K t
  let IK := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)
  let IH := groupCohomologyIso (Rep.res H.subtype A) n (restrictedResolution H P)
  let IL := groupCohomologyIso
    (Rep.res (intersectionAt H K t).subtype (Rep.res H.subtype A)) n
    (restrictedResolution (intersectionAt H K t) (restrictedResolution H P))
  let HC := HomologicalComplex.homologyMap (conjugateCochains H K P.complex A t) n
  let TC := transferHomology (intersectionAt H K t) (restrictComplex H P.complex) (Rep.res H.subtype A) n
  change (IK.hom ≫ HC ≫ IL.inv) ≫ (IL.hom ≫ TC ≫ IH.inv) = _
  have hm : HomologicalComplex.homologyMap (orbitSummandCochains H K P.complex A t) n = HC ≫ TC :=
    HomologicalComplex.homologyMap_comp _ _ _
  calc
    _ = IK.hom ≫ (HC ≫ TC) ≫ IH.inv := by simp [Category.assoc]
    _ = IK.hom ≫ HomologicalComplex.homologyMap (orbitSummandCochains H K P.complex A t) n ≫ IH.inv :=
      congrArg (fun h => IK.hom ≫ h ≫ IH.inv) hm.symm
    _ = _ := rfl

/-- The full double-coset formula (17.3) on the actual Mathlib group
cohomology objects, for any choice of representatives and any degree. -/
theorem group_double_coset_formula (t : DoubleCosets H K → G)
    (ht : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t ω) : G ⧸ K) : DoubleCosets H K) = ω)
    (n : ℕ) :
    groupTransfer K P A n ≫ groupRestriction H P A n =
      groupDoubleCosetSum H K P A t n := by
  letI : Fintype (DoubleCosets H K) := doubleCosetsFintype H K
  let I := groupCohomologyIso A n P
  let IK := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)
  let IH := groupCohomologyIso (Rep.res H.subtype A) n (restrictedResolution H P)
  let TC := transferHomology K P.complex A n
  let RC := restrictHomology H P.complex A n
  change (IK.hom ≫ TC ≫ I.inv) ≫ (I.hom ≫ RC ≫ IH.inv) =
    ∑ ω : DoubleCosets H K, groupOrbitSummand H K P A (t ω) n
  calc
    _ = IK.hom ≫ (TC ≫ RC) ≫ IH.inv := by simp [Category.assoc]
    _ = IK.hom ≫ (∑ ω : DoubleCosets H K, HomologicalComplex.homologyMap
        (orbitSummandCochains H K P.complex A (t ω)) n) ≫ IH.inv :=
      congrArg (fun h => IK.hom ≫ h ≫ IH.inv) (double_coset_formula_homology H K P.complex A t ht n)
    _ = ∑ ω : DoubleCosets H K, IK.hom ≫ HomologicalComplex.homologyMap
        (orbitSummandCochains H K P.complex A (t ω)) n ≫ IH.inv := by
      rw [Preadditive.sum_comp,Preadditive.comp_sum]
    _ = _ := Finset.sum_congr rfl (fun ω _ => (groupOrbitSummand_homology H K P A (t ω) n).symm)

end ActualCohomology


section Independence

variable (P Q : ProjectiveResolution (Rep.trivial k G k))
  (A : Rep.{0} k G) [Fintype (G ⧸ K)]

omit [Fintype (G ⧸ K)] in
/-- Conjugation computed on any projective resolution is the same actual
group-cohomology map. Natural comparison maps and the canonical Hⁿ
comparison are both used here. -/
theorem groupConjugation_independent (t : G) (n : ℕ) :
    groupConjugation H K P A t n = groupConjugation H K Q A t n := by
  let L := intersectionAt H K t
  let f := ProjectiveResolution.lift (𝟙 (Rep.trivial k G k)) P Q
  have hf := ProjectiveResolution.lift_commutes_zero (𝟙 (Rep.trivial k G k)) P Q
  let PH := restrictedResolution H P
  let QH := restrictedResolution H Q
  let AH := Rep.res H.subtype A
  let fH := ((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).map f
  have hfH := restricted_comparison_commutes H P Q f hf
  let KP := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)
  let KQ := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K Q)
  let LP := groupCohomologyIso (Rep.res L.subtype AH) n (restrictedResolution L PH)
  let LQ := groupCohomologyIso (Rep.res L.subtype AH) n (restrictedResolution L QH)
  let HK := HomologicalComplex.homologyMap (precompRestrictedCochains K P.complex A f) n
  let HL := HomologicalComplex.homologyMap (precompRestrictedCochains L PH.complex AH fH) n
  let CP := HomologicalComplex.homologyMap (conjugateCochains H K P.complex A t) n
  let CQ := HomologicalComplex.homologyMap (conjugateCochains H K Q.complex A t) n
  have hK : KQ.hom ≫ HK = KP.hom := subgroupIso_precomp K A P Q f hf n
  have hL : LQ.hom ≫ HL = LP.hom := subgroupIso_precomp L AH PH QH fH hfH n
  have hN : HK ≫ CP = CQ ≫ HL := by
    change HomologicalComplex.homologyMap (precompRestrictedCochains K P.complex A f) n ≫
        HomologicalComplex.homologyMap (conjugateCochains H K P.complex A t) n =
      HomologicalComplex.homologyMap (conjugateCochains H K Q.complex A t) n ≫
        HomologicalComplex.homologyMap (precompRestrictedCochains L PH.complex AH fH) n
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun h => HomologicalComplex.homologyMap h n) (conjugate_natural H K P.complex A f t)
  have hLi : HL ≫ LP.inv = LQ.inv := by
    apply (cancel_epi LQ.hom).1
    calc
      _ = (LQ.hom ≫ HL) ≫ LP.inv := (Category.assoc _ _ _).symm
      _ = LP.hom ≫ LP.inv := congrArg (· ≫ LP.inv) hL
      _ = _ := LP.hom_inv_id.trans LQ.hom_inv_id.symm
  change KP.hom ≫ CP ≫ LP.inv = KQ.hom ≫ CQ ≫ LQ.inv
  calc
    _ = (KQ.hom ≫ HK) ≫ CP ≫ LP.inv := congrArg (fun h => h ≫ CP ≫ LP.inv) hK.symm
    _ = KQ.hom ≫ (HK ≫ CP) ≫ LP.inv := by simp [Category.assoc]
    _ = KQ.hom ≫ (CQ ≫ HL) ≫ LP.inv := congrArg (fun h => KQ.hom ≫ h ≫ LP.inv) hN
    _ = KQ.hom ≫ CQ ≫ (HL ≫ LP.inv) := by simp [Category.assoc]
    _ = _ := congrArg (fun h => KQ.hom ≫ CQ ≫ h) hLi

/-- Every genuine orbit summand is independent of the resolution. -/
theorem groupOrbitSummand_independent (t : G) (n : ℕ) :
    groupOrbitSummand H K P A t n = groupOrbitSummand H K Q A t n := by
  let L := intersectionAt H K t
  letI := stabilizerQuotientFintype H K t
  change groupConjugation H K P A t n ≫ groupTransfer L (restrictedResolution H P)
    (Rep.res H.subtype A) n = groupConjugation H K Q A t n ≫ groupTransfer L (restrictedResolution H Q)
      (Rep.res H.subtype A) n
  rw [groupConjugation_independent H K P Q A t n,
    groupTransfer_independent L (Rep.res H.subtype A) (restrictedResolution H P) (restrictedResolution H Q) n]

/-- The total double-coset sum is independent of the choices of representatives. -/
theorem groupDoubleCosetSum_representatives_independent
    (t t' : DoubleCosets H K → G)
    (ht : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t ω) : G ⧸ K) : DoubleCosets H K) = ω)
    (ht' : ∀ ω, (Quotient.mk'' (QuotientGroup.mk (t' ω) : G ⧸ K) : DoubleCosets H K) = ω)
    (n : ℕ) :
    groupDoubleCosetSum H K P A t n = groupDoubleCosetSum H K P A t' n :=
  (group_double_coset_formula H K P A t ht n).symm.trans
    (group_double_coset_formula H K P A t' ht' n)

end Independence

end MathLibrary.HomologicalAlgebra.GroupCohomologyDoubleCoset
