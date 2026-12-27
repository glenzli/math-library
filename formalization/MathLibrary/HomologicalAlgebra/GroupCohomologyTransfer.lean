import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Finite-index transfer on the same resolution

The transfer sum is indexed by actual left cosets, via a well-defined
coset term. It is constructed on intertwining maps and then on the actual
Hom cochain complexes; we compare these with actual group cohomology.
-/

set_option autoImplicit false

open CategoryTheory Rep
open scoped BigOperators

namespace MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer

variable {k G : Type} [CommRing k] [Group G] (K : Subgroup G)

section Terms

variable {P A : Rep k G}

/-- The summand corresponding to a representative t of a left coset. -/
def termValue (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) (t : G) (p : P) : A :=
  A.ρ t (a.hom (P.ρ t⁻¹ p))

/-- Replacement of t by tk, k∈K, leaves the actual summand unchanged. -/
theorem termValue_right_mul (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (t : G) (u : K) (p : P) :
    termValue K a (t * (u:G)) p = termValue K a t p := by
  have he := Rep.hom_comm_apply a u⁻¹ (P.ρ t⁻¹ p)
  change a.hom (P.ρ (u:G)⁻¹ (P.ρ t⁻¹ p)) =
    A.ρ (u:G)⁻¹ (a.hom (P.ρ t⁻¹ p)) at he
  simp only [termValue, mul_inv_rev, map_mul, Module.End.mul_apply]
  have hcancel (v : A) : A.ρ (u:G) (A.ρ (u:G)⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he, hcancel]

private theorem termValue_eq_of_rel (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (x y : G) (h : QuotientGroup.leftRel K x y) (p : P) :
    termValue K a x p = termValue K a y p := by
  let u : K := ⟨x⁻¹*y,QuotientGroup.leftRel_apply.mp h⟩
  have hu : y = x*(u:G) := by simp [u]
  rw [hu, termValue_right_mul]

/-- A summand is genuinely a function of the coset, not of a chosen
representative. -/
def cosetTerm (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) (q : G ⧸ K) (p : P) : A :=
  Quotient.liftOn q (fun t => termValue K a t p) (fun x y h => termValue_eq_of_rel K a x y h p)

@[simp] theorem cosetTerm_mk (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (t : G) (p : P) : cosetTerm K a (QuotientGroup.mk t) p = termValue K a t p := rfl

private theorem cosetTerm_add_arg (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (q : G ⧸ K) (p p' : P) :
    cosetTerm K a q (p+p') = cosetTerm K a q p + cosetTerm K a q p' := by
  induction q using QuotientGroup.induction_on with
  | _ t => simp [termValue]

private theorem cosetTerm_smul_arg (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (q : G ⧸ K) (r : k) (p : P) :
    cosetTerm K a q (r • p) = r • cosetTerm K a q p := by
  induction q using QuotientGroup.induction_on with
  | _ t => simp [termValue]

/-- Translation of a coset gives the corresponding conjugated summand. -/
theorem cosetTerm_translate (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (q : G ⧸ K) (g : G) (p : P) :
    cosetTerm K a (g • q) p = A.ρ g (cosetTerm K a q (P.ρ g⁻¹ p)) := by
  induction q using QuotientGroup.induction_on with
  | _ t =>
    rw [MulAction.Quotient.smul_mk]
    change termValue K a (g*t) p = A.ρ g (termValue K a t (P.ρ g⁻¹ p))
    simp [termValue, mul_inv_rev, Module.End.mul_apply]

variable [Fintype (G ⧸ K)]

/-- The sum over the actual finite set of left cosets. -/
noncomputable def transferUnderlying (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) : P →ₗ[k] A where
  toFun p := ∑ q : G ⧸ K, cosetTerm K a q p
  map_add' p p' := by simp [cosetTerm_add_arg, Finset.sum_add_distrib]
  map_smul' r p := by simp [cosetTerm_smul_arg, Finset.smul_sum]

/-- Translation permutes left cosets, proving the transfer is G-equivariant. -/
theorem transferUnderlying_equivariant (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (g : G) (p : P) :
    transferUnderlying K a (P.ρ g p) = A.ρ g (transferUnderlying K a p) := by
  change (∑ q : G ⧸ K, cosetTerm K a q (P.ρ g p)) =
    A.ρ g (∑ q : G ⧸ K, cosetTerm K a q p)
  calc
    _ = ∑ q : G ⧸ K, cosetTerm K a (g • q) (P.ρ g p) :=
      (Equiv.sum_comp (MulAction.toPerm g) _).symm
    _ = ∑ q : G ⧸ K, A.ρ g (cosetTerm K a q p) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [cosetTerm_translate]
      have hp : P.ρ g⁻¹ (P.ρ g p) = p := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [hp]
    _ = _ := (map_sum _ _ _).symm

/-- The genuine intertwining map obtained by transfer. -/
noncomputable def transfer (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) : P ⟶ A :=
  Rep.ofHom ⟨transferUnderlying K a, fun g => by
    ext p
    exact transferUnderlying_equivariant K a g p⟩

theorem transfer_apply (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) (p : P) :
    (transfer K a).hom p = ∑ q : G ⧸ K, cosetTerm K a q p := rfl

/-- Explicit formula (17.1) for any choice of representatives of the
actual finite set of left cosets; the result cannot depend on that choice. -/
theorem transfer_formula (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A)
    (representative : G ⧸ K → G) (h : ∀ q, QuotientGroup.mk (representative q) = q)
    (p : P) :
    (transfer K a).hom p = ∑ q : G ⧸ K, A.ρ (representative q)
      (a.hom (P.ρ (representative q)⁻¹ p)) := by
  rw [transfer_apply]
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun r => cosetTerm K a r p) (h q).symm

omit [Fintype (G ⧸ K)] in
private theorem cosetTerm_add_cochain
    (a b : Rep.res K.subtype P ⟶ Rep.res K.subtype A) (q : G ⧸ K) (p : P) :
    cosetTerm K (a+b) q p = cosetTerm K a q p + cosetTerm K b q p := by
  induction q using QuotientGroup.induction_on with
  | _ t => simp [termValue, Rep.add_hom]

omit [Fintype (G ⧸ K)] in
private theorem cosetTerm_smul_cochain
    (a : Rep.res K.subtype P ⟶ Rep.res K.subtype A) (r : k) (q : G ⧸ K) (p : P) :
    cosetTerm K (r • a) q p = r • cosetTerm K a q p := by
  induction q using QuotientGroup.induction_on with
  | _ t => simp [termValue, Rep.smul_hom]

/-- Transfer is linear on cochains. -/
noncomputable def transferLinear :
    (Rep.res K.subtype P ⟶ Rep.res K.subtype A) →ₗ[k] (P ⟶ A) where
  toFun := transfer K
  map_add' a b := by
    apply Rep.hom_ext
    ext p
    simp [transfer_apply, cosetTerm_add_cochain, Finset.sum_add_distrib, Rep.add_hom]
  map_smul' r a := by
    apply Rep.hom_ext
    ext p
    simp [transfer_apply,cosetTerm_smul_cochain,Finset.smul_sum,Rep.smul_hom]

/-- Forgetting part of the equivariance is the restriction of cochains. -/
def restrictLinear : (P ⟶ A) →ₗ[k] (Rep.res K.subtype P ⟶ Rep.res K.subtype A) :=
  (Rep.resFunctor (k := k) K.subtype).mapLinearMap k

omit [Fintype (G ⧸ K)] in
/-- Every term on a fully equivariant cochain is the original cochain. -/
theorem cosetTerm_restricted (a : P ⟶ A) (q : G ⧸ K) (p : P) :
    cosetTerm K (restrictLinear K a) q p = a.hom p := by
  induction q using QuotientGroup.induction_on with
  | _ t =>
    change A.ρ t (a.hom (P.ρ t⁻¹ p)) = a.hom p
    rw [hom_comm_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- Transfer followed after restriction is exactly multiplication by the index
already on equivariant morphisms, before taking cohomology. -/
theorem transfer_restrict (a : P ⟶ A) :
    transfer K (restrictLinear K a) = K.index • a := by
  apply Rep.hom_ext
  ext p
  change (transfer K (restrictLinear K a)).hom p = (K.index • a).hom p
  rw [transfer_apply,Rep.nsmul_hom]
  simp [cosetTerm_restricted, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- Transfer commutes with precomposition by any genuine G-linear map. -/
theorem transfer_precomp {Q : Rep k G} (f : P ⟶ Q)
    (a : Rep.res K.subtype Q ⟶ Rep.res K.subtype A) :
    transfer K ((Rep.resFunctor K.subtype).map f ≫ a) = f ≫ transfer K a := by
  apply Rep.hom_ext
  ext p
  change (∑ q : G ⧸ K, cosetTerm K ((Rep.resFunctor K.subtype).map f ≫ a) q p) =
    ∑ q : G ⧸ K, cosetTerm K a q (f.hom p)
  apply Finset.sum_congr rfl
  intro q _
  induction q using QuotientGroup.induction_on with
  | _ t =>
    change A.ρ t (a.hom (f.hom (P.ρ t⁻¹ p))) =
      A.ρ t (a.hom (Q.ρ t⁻¹ (f.hom p)))
    rw [hom_comm_apply]

end Terms


section Complexes

variable (P : ChainComplex (Rep k G) ℕ) (A : Rep k G) [Fintype (G ⧸ K)]

/-- Restriction on the chain complex, leaving the objects' underlying
modules and differentials unchanged. -/
abbrev restrictComplex : ChainComplex (Rep k K) ℕ :=
  ((Rep.resFunctor (k := k) K.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj P

/-- The actual Hom cochain complex at the subgroup on the same resolution. -/
noncomputable abbrev subgroupCochains : CochainComplex (ModuleCat k) ℕ :=
  (restrictComplex K P).linearYonedaObj k (Rep.res K.subtype A)

/-- Restriction of actual cochains in every degree. -/
noncomputable def restrictCochains : P.linearYonedaObj k A ⟶ subgroupCochains K P A where
  f _ := ModuleCat.ofHom (restrictLinear K)
  comm' i j _ := by
    rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    ext a
    change (Rep.resFunctor (k := k) K.subtype).map (P.d j i) ≫
      (Rep.resFunctor K.subtype).map a = (Rep.resFunctor K.subtype).map (P.d j i ≫ a)
    rw [Functor.map_comp]

/-- Transfer of actual cochains in every degree, with the cochain map law
proved by precomposition with the actual equivariant differential. -/
noncomputable def transferCochains : subgroupCochains K P A ⟶ P.linearYonedaObj k A where
  f _ := ModuleCat.ofHom (transferLinear K)
  comm' i j _ := by
    rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    ext a
    change P.d j i ≫ transfer K a =
      transfer K ((Rep.resFunctor K.subtype).map (P.d j i) ≫ a)
    exact (transfer_precomp K (P.d j i) a).symm

/-- The index identity holds as an actual cochain morphism. -/
theorem transfer_restrict_cochains :
    restrictCochains K P A ≫ transferCochains K P A = K.index • 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  ext a
  exact transfer_restrict K a

/-- The corresponding maps on actual cohomology of the Hom complex. -/
noncomputable abbrev restrictHomology (n : ℕ) :=
  HomologicalComplex.homologyMap (restrictCochains K P A) n

noncomputable abbrev transferHomology (n : ℕ) :=
  HomologicalComplex.homologyMap (transferCochains K P A) n

/-- The index identity descends to actual categorical homology in every degree. -/
theorem transfer_restrict_homology (n : ℕ) :
    restrictHomology K P A n ≫ transferHomology K P A n = K.index • 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_comp, transfer_restrict_cochains]
  change (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
    (K.index • 𝟙 _) = K.index • 𝟙 _
  rw [Functor.map_nsmul]
  exact congrArg (K.index • ·) ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map_id _)

/-- Precomposition by an actual chain map is a morphism of the corresponding
Hom complexes (with the contravariant direction). -/
noncomputable def precompCochains {Q : ChainComplex (Rep k G) ℕ} (f : P ⟶ Q) :
    Q.linearYonedaObj k A ⟶ P.linearYonedaObj k A where
  f i := ModuleCat.ofHom (Linear.leftComp k A (f.f i))
  comm' i j _ := by
    rw [ChainComplex.linearYonedaObj_d,ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    ext a
    change P.d j i ≫ (f.f i ≫ a) = f.f j ≫ (Q.d j i ≫ a)
    rw [← Category.assoc,← Category.assoc,f.comm]

/-- Precomposition by the restricted actual chain map at the subgroup. -/
noncomputable def precompRestrictedCochains {Q : ChainComplex (Rep k G) ℕ} (f : P ⟶ Q) :
    subgroupCochains K Q A ⟶ subgroupCochains K P A where
  f i := ModuleCat.ofHom (Linear.leftComp k (Rep.res K.subtype A)
    ((Rep.resFunctor K.subtype).map (f.f i)))
  comm' i j _ := by
    rw [ChainComplex.linearYonedaObj_d,ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    ext a
    change (Rep.resFunctor K.subtype).map (P.d j i) ≫ ((Rep.resFunctor K.subtype).map (f.f i) ≫ a) =
      (Rep.resFunctor K.subtype).map (f.f j) ≫ ((Rep.resFunctor K.subtype).map (Q.d j i) ≫ a)
    rw [← Category.assoc,← Category.assoc,← Functor.map_comp,← Functor.map_comp,f.comm]

/-- Transfer commutes with comparison of complexes, before cohomology. -/
theorem transfer_natural {Q : ChainComplex (Rep k G) ℕ} (f : P ⟶ Q) :
    precompRestrictedCochains K P A f ≫ transferCochains K P A =
      transferCochains K Q A ≫ precompCochains P A f := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  ext a
  exact transfer_precomp K (f.f i) a

theorem transfer_natural_homology {Q : ChainComplex (Rep k G) ℕ} (f : P ⟶ Q) (n : ℕ) :
    HomologicalComplex.homologyMap (precompRestrictedCochains K P A f) n ≫
      transferHomology K P A n =
      transferHomology K Q A n ≫ HomologicalComplex.homologyMap (precompCochains P A f) n := by
  rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,transfer_natural]

omit [Fintype (G ⧸ K)] in
/-- Forgetting equivariance also commutes with comparison of complexes. -/
theorem restrict_natural {Q : ChainComplex (Rep k G) ℕ} (f : P ⟶ Q) :
    precompCochains P A f ≫ restrictCochains K P A =
      restrictCochains K Q A ≫ precompRestrictedCochains K P A f := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  ext a
  change (Rep.resFunctor K.subtype).map (f.f i ≫ a) =
    (Rep.resFunctor K.subtype).map (f.f i) ≫ (Rep.resFunctor K.subtype).map a
  rw [Functor.map_comp]

omit [Fintype (G ⧸ K)] in
theorem restrict_natural_homology {Q : ChainComplex (Rep k G) ℕ} (f : P ⟶ Q) (n : ℕ) :
    HomologicalComplex.homologyMap (precompCochains P A f) n ≫ restrictHomology K P A n =
      restrictHomology K Q A n ≫ HomologicalComplex.homologyMap (precompRestrictedCochains K P A f) n := by
  rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,restrict_natural]

end Complexes


section ActualCohomology

variable (P : ProjectiveResolution (Rep.trivial k G k)) (A : Rep.{0} k G)
  [Fintype (G ⧸ K)]

/-- Mathlib proves restriction to a subgroup preserves projectivity and exactness.
Thus the restricted common projective resolution really is a projective
resolution of the trivial representation over the subgroup. -/
noncomputable abbrev restrictedResolution :
    ProjectiveResolution (Rep.trivial k K k) :=
  (Rep.resFunctor (k := k) K.subtype).mapProjectiveResolution P

/-- The restriction in the actual Hⁿ, computed on the common resolution by
forgetting some equivariance. -/
noncomputable def groupRestriction (n : ℕ) :
    groupCohomology A n ⟶ groupCohomology (Rep.res K.subtype A) n :=
  (groupCohomologyIso A n P).hom ≫ restrictHomology K P.complex A n ≫
    (groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)).inv

/-- The transfer in the actual Hⁿ, computed by the transfer on the common
actual projective resolution. -/
noncomputable def groupTransfer (n : ℕ) :
    groupCohomology (Rep.res K.subtype A) n ⟶ groupCohomology A n :=
  (groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)).hom ≫
    transferHomology K P.complex A n ≫ (groupCohomologyIso A n P).inv

/-- Formula (17.2) in the genuine group-cohomology objects, in every degree. -/
theorem groupTransfer_restriction (n : ℕ) :
    groupRestriction K P A n ≫ groupTransfer K P A n =
      K.index • 𝟙 (groupCohomology A n) := by
  let I := groupCohomologyIso A n P
  let J := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)
  let r := restrictHomology K P.complex A n
  let c := transferHomology K P.complex A n
  change (I.hom ≫ r ≫ J.inv) ≫ (J.hom ≫ c ≫ I.inv) = _
  calc
    _ = I.hom ≫ (r ≫ c) ≫ I.inv := by simp [Category.assoc]
    _ = _ := by
      rw [show r ≫ c = K.index • 𝟙 _ from transfer_restrict_homology K P.complex A n,
        Preadditive.nsmul_comp, Preadditive.comp_nsmul]
      simp


end ActualCohomology


section ComparisonIndependence

variable (A : Rep.{0} k G)
  (P Q : ProjectiveResolution (Rep.trivial k G k))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison of true group cohomology with the Hom complex
is natural under any augmentation-preserving comparison map of projective
resolutions. -/
theorem groupIso_precomp (f : P.complex ⟶ Q.complex)
    (hf : f.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 _) (n : ℕ) :
    (groupCohomologyIso A n Q).hom ≫
      HomologicalComplex.homologyMap (precompCochains P.complex A f) n =
        (groupCohomologyIso A n P).hom := by
  let F := ((linearYoneda k (Rep k G)).obj A).rightOp
  let DP := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let DQ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  let fop := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f
  let fp := precompCochains P.complex A f
  let IP := P.isoLeftDerivedObj F n
  let IQ := Q.isoLeftDerivedObj F n
  let UP := DP.homologyUnop n
  let UQ := DQ.homologyUnop n
  have h1 := ProjectiveResolution.isoLeftDerivedObj_inv_naturality (𝟙 _) P Q f hf F n
  have hid := (F.leftDerived n).map_id (Rep.trivial k G k)
  rw [hid, Category.comp_id] at h1
  simp only [Functor.comp_map] at h1
  change IP.inv = HomologicalComplex.homologyMap fop n ≫ IQ.inv at h1
  have h1' : IP.inv.unop = IQ.inv.unop ≫ (HomologicalComplex.homologyMap fop n).unop :=
    congrArg (fun h => h.unop) h1
  have h2 := HomologicalComplex.homologyOp_hom_naturality fp n
  change HomologicalComplex.homologyMap fop n ≫ (DQ.unop.homologyOp n).hom =
    (DP.unop.homologyOp n).hom ≫ (HomologicalComplex.homologyMap fp n).op at h2
  have h2' : UQ.hom ≫ (HomologicalComplex.homologyMap fop n).unop =
    HomologicalComplex.homologyMap fp n ≫ UP.hom := congrArg (fun h => h.unop) h2
  have h3 : UQ.inv ≫ HomologicalComplex.homologyMap fp n =
    (HomologicalComplex.homologyMap fop n).unop ≫ UP.inv := by
    have hEq : UQ.hom ≫ (UQ.inv ≫ HomologicalComplex.homologyMap fp n) =
        UQ.hom ≫ ((HomologicalComplex.homologyMap fop n).unop ≫ UP.inv) := by
      let Hf := HomologicalComplex.homologyMap fp n
      let Hp := (HomologicalComplex.homologyMap fop n).unop
      have hA : UQ.hom ≫ (UQ.inv ≫ Hf) = Hf := UQ.hom_inv_id_assoc _
      have hB : (Hf ≫ UP.hom) ≫ UP.inv = Hf := by
        rw [Category.assoc, UP.hom_inv_id]
        exact Category.comp_id Hf
      have hC : (Hf ≫ UP.hom) ≫ UP.inv = (UQ.hom ≫ Hp) ≫ UP.inv :=
        congrArg (fun h => h ≫ UP.inv) h2'.symm
      have hD : (UQ.hom ≫ Hp) ≫ UP.inv = UQ.hom ≫ (Hp ≫ UP.inv) :=
        Category.assoc _ _ _
      exact hA.trans (hB.symm.trans (hC.trans hD))
    exact (cancel_epi UQ.hom).1 hEq
  let B := (groupCohomologyIsoExt A n).hom
  change (B ≫ IQ.inv.unop ≫ UQ.inv) ≫ HomologicalComplex.homologyMap fp n =
      B ≫ IP.inv.unop ≫ UP.inv
  calc
    _ = (B ≫ IQ.inv.unop) ≫ (UQ.inv ≫ HomologicalComplex.homologyMap fp n) := by
      simp [Category.assoc]
    _ = (B ≫ IQ.inv.unop) ≫ ((HomologicalComplex.homologyMap fop n).unop ≫ UP.inv) :=
      congrArg ((B ≫ IQ.inv.unop) ≫ ·) h3
    _ = B ≫ (IQ.inv.unop ≫ (HomologicalComplex.homologyMap fop n).unop) ≫ UP.inv := by
      simp [Category.assoc]
    _ = _ := congrArg (fun x => B ≫ x ≫ UP.inv) h1'.symm


end ComparisonIndependence


section ResolutionIndependence

variable (A : Rep.{0} k G) [Fintype (G ⧸ K)]
  (P Q : ProjectiveResolution (Rep.trivial k G k))

omit [Fintype (G ⧸ K)] in
/-- Restrict an augmentation-preserving comparison map between the two
actual projective resolutions. -/
theorem restricted_comparison_commutes (f : P.complex ⟶ Q.complex)
    (hf : f.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 _) :
    (((Rep.resFunctor (k := k) K.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).map f).f 0 ≫
      (restrictedResolution K Q).π.f 0 = (restrictedResolution K P).π.f 0 ≫ 𝟙 _ := by
  let R := Rep.resFunctor (k := k) K.subtype
  let RF := R.mapHomologicalComplex (ComplexShape.down ℕ)
  let J := HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.down ℕ) 0
  change (R.map (f.f 0)) ≫ (R.map (Q.π.f 0) ≫ (J.hom.app _).f 0) =
    (R.map (P.π.f 0) ≫ (J.hom.app _).f 0) ≫ 𝟙 _
  have h : R.map (f.f 0) ≫ R.map (Q.π.f 0) = R.map (P.π.f 0) := by
    rw [← Functor.map_comp,hf,Category.comp_id]
  rw [← Category.assoc,h,Category.comp_id]

omit [Fintype (G ⧸ K)] in
/-- Naturality of the canonical Hⁿ comparison also holds on the restricted
same resolution. -/
theorem subgroupIso_precomp (f : P.complex ⟶ Q.complex)
    (hf : f.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 _) (n : ℕ) :
    (groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K Q)).hom ≫
      HomologicalComplex.homologyMap (precompRestrictedCochains K P.complex A f) n =
    (groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)).hom := by
  exact groupIso_precomp (Rep.res K.subtype A) (restrictedResolution K P) (restrictedResolution K Q)
    (((Rep.resFunctor K.subtype).mapHomologicalComplex _).map f)
    (restricted_comparison_commutes K P Q f hf) n

/-- Because a comparison lift of the identity always exists, transfer
computed on any projective resolution of the trivial module is the same
actual group-cohomology map. -/
theorem groupTransfer_independent (n : ℕ) :
    groupTransfer K P A n = groupTransfer K Q A n := by
  let f := ProjectiveResolution.lift (𝟙 (Rep.trivial k G k)) P Q
  have hf := ProjectiveResolution.lift_commutes_zero (𝟙 (Rep.trivial k G k)) P Q
  let IP := groupCohomologyIso A n P
  let IQ := groupCohomologyIso A n Q
  let JP := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)
  let JQ := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K Q)
  let Hf := HomologicalComplex.homologyMap (precompCochains P.complex A f) n
  let HK := HomologicalComplex.homologyMap (precompRestrictedCochains K P.complex A f) n
  let CP := transferHomology K P.complex A n
  let CQ := transferHomology K Q.complex A n
  have hG : IQ.hom ≫ Hf = IP.hom := groupIso_precomp A P Q f hf n
  have hK : JQ.hom ≫ HK = JP.hom := subgroupIso_precomp K A P Q f hf n
  have hN : HK ≫ CP = CQ ≫ Hf := transfer_natural_homology K P.complex A f n
  have hGi : Hf ≫ IP.inv = IQ.inv := by
    apply (cancel_epi IQ.hom).1
    calc
      _ = (IQ.hom ≫ Hf) ≫ IP.inv := (Category.assoc _ _ _).symm
      _ = IP.hom ≫ IP.inv := congrArg (· ≫ IP.inv) hG
      _ = _ := IP.hom_inv_id.trans IQ.hom_inv_id.symm
  change JP.hom ≫ CP ≫ IP.inv = JQ.hom ≫ CQ ≫ IQ.inv
  calc
    _ = (JQ.hom ≫ HK) ≫ CP ≫ IP.inv := congrArg (fun h => h ≫ CP ≫ IP.inv) hK.symm
    _ = JQ.hom ≫ (HK ≫ CP) ≫ IP.inv := by simp [Category.assoc]
    _ = JQ.hom ≫ (CQ ≫ Hf) ≫ IP.inv := congrArg (fun h => JQ.hom ≫ h ≫ IP.inv) hN
    _ = JQ.hom ≫ CQ ≫ (Hf ≫ IP.inv) := by simp [Category.assoc]
    _ = _ := congrArg (fun h => JQ.hom ≫ CQ ≫ h) hGi

omit [Fintype (G ⧸ K)] in
/-- The common-resolution restriction is likewise independent of the resolution. -/
theorem groupRestriction_independent (n : ℕ) :
    groupRestriction K P A n = groupRestriction K Q A n := by
  let f := ProjectiveResolution.lift (𝟙 (Rep.trivial k G k)) P Q
  have hf := ProjectiveResolution.lift_commutes_zero (𝟙 (Rep.trivial k G k)) P Q
  let IP := groupCohomologyIso A n P
  let IQ := groupCohomologyIso A n Q
  let JP := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K P)
  let JQ := groupCohomologyIso (Rep.res K.subtype A) n (restrictedResolution K Q)
  let Hf := HomologicalComplex.homologyMap (precompCochains P.complex A f) n
  let HK := HomologicalComplex.homologyMap (precompRestrictedCochains K P.complex A f) n
  let RP := restrictHomology K P.complex A n
  let RQ := restrictHomology K Q.complex A n
  have hG : IQ.hom ≫ Hf = IP.hom := groupIso_precomp A P Q f hf n
  have hK : JQ.hom ≫ HK = JP.hom := subgroupIso_precomp K A P Q f hf n
  have hN : Hf ≫ RP = RQ ≫ HK := restrict_natural_homology K P.complex A f n
  have hKi : HK ≫ JP.inv = JQ.inv := by
    apply (cancel_epi JQ.hom).1
    calc
      _ = (JQ.hom ≫ HK) ≫ JP.inv := (Category.assoc _ _ _).symm
      _ = JP.hom ≫ JP.inv := congrArg (· ≫ JP.inv) hK
      _ = _ := JP.hom_inv_id.trans JQ.hom_inv_id.symm
  change IP.hom ≫ RP ≫ JP.inv = IQ.hom ≫ RQ ≫ JQ.inv
  calc
    _ = (IQ.hom ≫ Hf) ≫ RP ≫ JP.inv := congrArg (fun h => h ≫ RP ≫ JP.inv) hG.symm
    _ = IQ.hom ≫ (Hf ≫ RP) ≫ JP.inv := by simp [Category.assoc]
    _ = IQ.hom ≫ (RQ ≫ HK) ≫ JP.inv := congrArg (fun h => IQ.hom ≫ h ≫ JP.inv) hN
    _ = IQ.hom ≫ RQ ≫ (HK ≫ JP.inv) := by simp [Category.assoc]
    _ = _ := congrArg (fun h => IQ.hom ≫ RQ ≫ h) hKi

end ResolutionIndependence

end MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer
