import MathLibrary.HomologicalAlgebra.CyclicExtensionPullback
import MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Tactic

/-! Cyclic subgroup restriction in lift-power coordinates, and transfer
determined by the actual index identity. -/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Rep Finsupp groupCohomology
open scoped TensorProduct MonoidalCategory
open MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer

namespace MathLibrary.HomologicalAlgebra.CyclicPowerRestrictionTransfer

noncomputable section
section Comparison
variable {k G : Type} [CommRing k] [Group G] (K : Subgroup G)

/-- The bar resolution degree map sends every subgroup tuple generator to
the same tuple regarded in the large group. -/
def barDegree (n : ℕ) : (Rep.barComplex k K).X n ⟶
    (restrictComplex K (Rep.barComplex k G)).X n :=
  Rep.freeLift k K _ (fun x : Fin n → K =>
    (Finsupp.single (K.subtype ∘ x) (Finsupp.single (1:G) (1:k)) :
      (Rep.barComplex k G).X n))

set_option backward.isDefEq.respectTransparency false in
theorem barDegree_basis (n : ℕ) (x : Fin n → K) (g : K) (r : k) :
    (barDegree (k:=k) K n).hom
      (Finsupp.single x (Finsupp.single g r)) =
      Finsupp.single (K.subtype ∘ x) (Finsupp.single (g:G) r) := by
  change Representation.freeLift ((Representation.free k G (Fin n → G)).comp K.subtype)
    (fun y : Fin n → K => (Finsupp.single (K.subtype ∘ y) (Finsupp.single (1:G) (1:k)) :
      (Fin n → G) →₀ G →₀ k)) (Finsupp.single x (Finsupp.single g r)) = _
  rw [Representation.freeLift_single_single]
  -- action on free basis
  change r • Representation.free k G (Fin n → G) (g:G)
      (Finsupp.single (K.subtype ∘ x) (Finsupp.single (1:G) (1:k))) = _
  rw [Representation.free_single_single, mul_one, smul_single, smul_single, smul_eq_mul, mul_one]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- This actual degree map commutes with the genuine bar differential. -/
theorem barDegree_comm (n : ℕ) :
    (Rep.barComplex k K).d (n+1) n ≫ barDegree (k:=k) K n =
      barDegree (k:=k) K (n+1) ≫ ((Rep.resFunctor K.subtype).map ((Rep.barComplex k G).d (n+1) n)) := by
  apply Rep.free_ext
  intro x
  change (barDegree (k:=k) K n).hom (((Rep.barComplex k K).d (n+1) n).hom
      (Finsupp.single x (Finsupp.single 1 1))) =
    ((Rep.barComplex k G).d (n+1) n).hom ((barDegree (k:=k) K (n+1)).hom
      (Finsupp.single x (Finsupp.single 1 1)))
  rw [Rep.barComplex.d_def, Rep.barComplex.d_def]
  let z : (Fin n → K) →₀ K →₀ k :=
    Finsupp.single (fun i => x i.succ) (Finsupp.single (x 0) 1) +
          ∑ j : Fin (n+1), Finsupp.single (Fin.contractNth j (· * ·) x)
            (Finsupp.single (1:K) ((-1:k)^((j:ℕ)+1)))
  let y : Fin (n+1) → G := K.subtype ∘ x
  let w : (Fin n → G) →₀ G →₀ k :=
    Finsupp.single (fun i => y i.succ) (Finsupp.single (y 0) 1) +
          ∑ j : Fin (n+1), Finsupp.single (Fin.contractNth j (· * ·) y)
            (Finsupp.single (1:G) ((-1:k)^((j:ℕ)+1)))
  have l : (Rep.barComplex.d k K n).hom (Finsupp.single x (Finsupp.single 1 1)) = z :=
    Rep.barComplex.d_single n x
  have r : (Rep.barComplex.d k G n).hom (Finsupp.single y (Finsupp.single 1 1)) = w :=
    Rep.barComplex.d_single n y
  have a := barDegree_basis (k:=k) K (n+1) x 1 1
  have h1 := congrArg (fun v : (Rep.barComplex k K).X n => (barDegree (k:=k) K n).hom v) l
  have h2 := congrArg (fun v : (Rep.barComplex k G).X (n+1) =>
    (Rep.barComplex.d k G n).hom v) a
  calc
    _ = (barDegree (k:=k) K n).hom z := h1
    _ = w := by
      unfold z
      rw [map_add, map_sum]
      simp only [barDegree_basis, Subgroup.coe_one]
      unfold w
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      unfold y
      rw [Fin.comp_contractNth]
      exact map_mul K.subtype
    _ = _ := r.symm.trans (by simpa only [Subgroup.coe_one] using h2.symm)

def barComparison : Rep.barComplex k K ⟶ restrictComplex K (Rep.barComplex k G) where
  f := barDegree K
  comm' i j h := by
    have hij : j+1 = i := h
    subst i
    exact (barDegree_comm K j).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem barAug_basis (x : Fin 0 → G) :
    ((Rep.barResolution k G).π.f 0).hom (Finsupp.single x (Finsupp.single (1:G) (1:k))) = (1:k) := by
  change ((Rep.standardComplex.εToSingle₀ k G).f 0).hom
      (((Rep.barComplex.isoStandardComplex k G).hom.f 0).hom
        (Finsupp.single x (Finsupp.single (1:G) (1:k)))) = _
  rw [show (Rep.standardComplex.εToSingle₀ k G).f 0 = Rep.standardComplex.ε k G from
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _]
  change (Rep.standardComplex.ε k G).hom
    ((Rep.diagonalSuccIsoFree k G 0).inv.hom (Finsupp.single x (Finsupp.single (1:G) (1:k)))) = _
  simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial,
    Iso.trans_inv, Iso.symm_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have e1 : (Rep.leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv.hom
      (Finsupp.single x (Finsupp.single (1:G) (1:k))) =
     (Finsupp.single (1:G) (1:k)) ⊗ₜ[k] (Finsupp.single x (1:k)) :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x 1 1
  rw [e1]
  simp only [MonoidalCategory.tensorIso_inv]
  have e2 : ((Rep.linearizationOfMulActionIso k G G).inv ⊗ₘ
      (Rep.linearizationTrivialIso k G (Fin 0 → G)).inv).hom
      ((Finsupp.single (1:G) (1:k)) ⊗ₜ[k] Finsupp.single x (1:k)) =
      (Finsupp.single (1:G) (1:k)) ⊗ₜ[k] Finsupp.single x (1:k) := by
    change ((Rep.linearizationOfMulActionIso k G G).inv.hom.tensor
      (Rep.linearizationTrivialIso k G (Fin 0 → G)).inv.hom)
      ((Finsupp.single (1:G) (1:k)) ⊗ₜ[k] Finsupp.single x (1:k)) = _
    rw [Representation.IntertwiningMap.tensor_apply]
    rfl
  rw [e2]
  have e3 : (Functor.Monoidal.μIso (Rep.linearization k G) (Action.leftRegular G)
      (Action.trivial G (Fin 0 → G))).hom.hom
      ((Finsupp.single (1:G) (1:k)) ⊗ₜ[k] Finsupp.single x (1:k)) =
      Finsupp.single ((1:G),x) (1:k) := by
    change Representation.LinearizeMonoidal.μ (k:=k) (Action.leftRegular G)
      (Action.trivial G (Fin 0 → G))
      ((Finsupp.single (1:G) (1:k)) ⊗ₜ[k] Finsupp.single x (1:k)) = _
    simpa only [mul_one] using Representation.LinearizeMonoidal.μ_apply_single_single
      (k:=k) (X:=Action.leftRegular G) (Y:=Action.trivial G (Fin 0 → G)) (1:G) x (1:k) (1:k)
  rw [e3]
  have e4 : ((Rep.linearization k G).mapIso (Action.diagonalSuccIsoTensorTrivial G 0)).inv.hom
      (Finsupp.single ((1:G),x) (1:k)) =
    Finsupp.single ((Action.diagonalSuccIsoTensorTrivial G 0).inv.hom ((1:G),x)) (1:k) :=
    Representation.linearizeMap_single (Action.diagonalSuccIsoTensorTrivial G 0).inv _ _
  rw [e4]
  change Finsupp.linearCombination k (fun _ : Fin 1 → G => (1:k))
      (Finsupp.single ((Action.diagonalSuccIsoTensorTrivial G 0).inv.hom ((1:G),x)) (1:k)) = _
  rw [Finsupp.linearCombination_single, one_smul]


set_option backward.isDefEq.respectTransparency false in
theorem barComparison_aug :
    (barComparison (k:=k) K).f 0 ≫ (restrictedResolution K (Rep.barResolution k G)).π.f 0 =
      (Rep.barResolution k K).π.f 0 ≫ 𝟙 _ := by
  apply Rep.free_ext
  intro x
  change ((restrictedResolution K (Rep.barResolution k G)).π.f 0).hom
    ((barDegree (k:=k) K 0).hom (Finsupp.single x (Finsupp.single 1 1))) = _
  rw [barDegree_basis]
  simp only [Subgroup.coe_one]
  change ((Rep.barResolution k G).π.f 0).hom (Finsupp.single (K.subtype ∘ x) (Finsupp.single 1 1)) =
    ((Rep.barResolution k K).π.f 0).hom (Finsupp.single x (Finsupp.single 1 1))
  rw [barAug_basis,barAug_basis]

variable (A : Rep k G)

set_option backward.isDefEq.respectTransparency false in
/-- The inhomogeneous cochain isomorphism evaluates on actual free
generators exactly as the inhomogeneous function. -/
theorem inhom_to_bar_basis (n : ℕ) (f : (inhomogeneousCochains A).X n) (x : Fin n → G) :
    (((inhomogeneousCochainsIso A).hom.f n) f).hom
      (Finsupp.single x (Finsupp.single 1 1)) = f x := by
  change (Representation.freeLift A.ρ f) (Finsupp.single x (Finsupp.single 1 1)) = _
  rw [Representation.freeLift_single_single, one_smul, map_one, Module.End.one_apply]

set_option backward.isDefEq.respectTransparency false in
theorem restriction_square :
    (inhomogeneousCochainsIso A).hom ≫ restrictCochains K (Rep.barComplex k G) A ≫
      precompCochains (Rep.barComplex k K) (Rep.res K.subtype A) (barComparison K) =
      cochainsMap K.subtype (𝟙 (Rep.res K.subtype A)) ≫
        (inhomogeneousCochainsIso (Rep.res K.subtype A)).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply Rep.free_ext
  intro x
  change (((inhomogeneousCochainsIso A).hom.f n) f).hom
      ((barDegree (k:=k) K n).hom (Finsupp.single x (Finsupp.single 1 1))) =
    (((inhomogeneousCochainsIso (Rep.res K.subtype A)).hom.f n)
        (((cochainsMap K.subtype (𝟙 (Rep.res K.subtype A))).f n) f)).hom
      (Finsupp.single x (Finsupp.single 1 1))
  rw [barDegree_basis, Subgroup.coe_one]
  rw [inhom_to_bar_basis, inhom_to_bar_basis]
  rfl

/-- The actual comparison to the bar-resolution Hom cochain complex is
simply the isomorphism induced by the inhomogeneous cochain isomorphism. -/
theorem groupIso_bar (n : ℕ) :
    (groupCohomologyIso A n (Rep.barResolution k G)).hom =
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso A).hom n := by
  let I := isoOfQuasiIsoAt (inhomogeneousCochainsIso A).hom n
  let J := Rep.barResolution.extIso k G A n
  change (I.hom ≫ J.inv) ≫ J.hom = I.hom
  rw [Category.assoc,J.inv_hom_id,Category.comp_id]

/-- Comparison proves the restriction used in the index identity is the
ordinary actual functorial map; not just a similarly named operation. -/
theorem groupRestriction_eq_map (n : ℕ) :
    groupRestriction K (Rep.barResolution k G) A n =
      groupCohomology.map K.subtype (𝟙 (Rep.res K.subtype A)) n := by
  let P := Rep.barResolution k G
  let Q := Rep.barResolution k K
  let B := Rep.res K.subtype A
  let I := groupCohomologyIso A n P
  let J := groupCohomologyIso B n (restrictedResolution K P)
  let L := groupCohomologyIso B n Q
  let R := HomologicalComplex.homologyMap (restrictCochains K P.complex A) n
  let F := HomologicalComplex.homologyMap (precompCochains Q.complex B (barComparison K)) n
  have hcomp : J.hom ≫ F = L.hom :=
    groupIso_precomp B Q (restrictedResolution K P) (barComparison K) (barComparison_aug K) n
  have hs := congrArg (fun f => HomologicalComplex.homologyMap f n) (restriction_square K A)
  change HomologicalComplex.homologyMap ((inhomogeneousCochainsIso A).hom ≫
    restrictCochains K P.complex A ≫ precompCochains Q.complex B (barComparison K)) n =
    HomologicalComplex.homologyMap (cochainsMap K.subtype (𝟙 B) ≫ (inhomogeneousCochainsIso B).hom) n at hs
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at hs
  have hs' : I.hom ≫ R ≫ F = groupCohomology.map K.subtype (𝟙 B) n ≫ L.hom := by
    change (groupCohomologyIso A n (Rep.barResolution k G)).hom ≫ R ≫ F = groupCohomology.map K.subtype (𝟙 B) n ≫ (groupCohomologyIso B n (Rep.barResolution k K)).hom
    rw [groupIso_bar,groupIso_bar]
    exact hs
  have hh : J.inv ≫ L.hom = F := by
    rw [← hcomp, ← Category.assoc, J.inv_hom_id, Category.id_comp]
  apply (cancel_mono L.hom).1
  change (I.hom ≫ R ≫ J.inv) ≫ L.hom = _
  calc
    _ = I.hom ≫ R ≫ (J.inv ≫ L.hom) := by simp only [Category.assoc]
    _ = I.hom ≫ R ≫ F := congrArg (fun x => I.hom ≫ R ≫ x) hh
    _ = _ := hs'

end Comparison

open MathLibrary.HomologicalAlgebra.GroupExtensionH2
open MathLibrary.HomologicalAlgebra.CyclicExtensionPowers
open MathLibrary.HomologicalAlgebra.CyclicExtensionPullback

local instance trivialIntAction (G : Type) [Group G] : MulDistribMulAction G (Multiplicative ℤ) :=
  trivialAction G (Multiplicative ℤ)

section PowerCoordinate

variable (d : ℕ) [NeZero d]

abbrev intCoeff (G : Type) [Group G] := Rep.trivial ℤ G ℤ

/-- The genuine class of the carry cocycle for power invariant a, from
cyclic-extension classification. -/
def powerClass : ℤ →+ groupCohomology (intCoeff (Cyclic d)) 2 :=
  MonoidHom.toAdditive (trivialCarry (n:=d) (N:=Multiplicative ℤ))

theorem powerClass_zero_iff (a : ℤ) : powerClass d a = 0 ↔ (d:ℤ) ∣ a := by
  change (trivialCarry (n:=d) (N:=Multiplicative ℤ)) (Multiplicative.ofAdd a) = 1 ↔ _
  rw [← MonoidHom.mem_ker, ← trivialCarry_ker]
  change (∃ b : Multiplicative ℤ, b^d = Multiplicative.ofAdd a) ↔ _
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b.toAdd, by change (d:ℤ)*b.toAdd = a at hb; exact hb.symm⟩
  · rintro ⟨b,hb⟩
    exact ⟨Multiplicative.ofAdd b, by change (d:ℤ)*b = a; exact hb.symm⟩

theorem powerClass_surj : Function.Surjective (powerClass d) :=
  trivialCarry_surjective (n:=d) (N:=Multiplicative ℤ)

/-- The actual residue-to-H² isomorphism from the power invariant,
not an unrelated abstract cardinality isomorphism. -/
def powerResidueMap : ZMod d →+ groupCohomology (intCoeff (Cyclic d)) 2 :=
  ZMod.lift d ⟨powerClass d, (powerClass_zero_iff d d).2 (dvd_refl _)⟩

theorem powerResidue_cast (a : ℤ) : powerResidueMap d (a:ZMod d) = powerClass d a :=
  ZMod.lift_coe _ _ a

theorem powerResidue_bijective : Function.Bijective (powerResidueMap d) := by
  constructor
  · intro x y hxy
    have hz : powerResidueMap d (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective (x-y)
    rw [← ha,powerResidue_cast,powerClass_zero_iff] at hz
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hz
    exact sub_eq_zero.mp (ha.symm.trans hv)
  · intro x
    obtain ⟨a,ha⟩ := powerClass_surj d x
    exact ⟨(a:ZMod d), (powerResidue_cast d a).trans ha⟩

def powerResidueIso : ZMod d ≃+ groupCohomology (intCoeff (Cyclic d)) 2 :=
  AddEquiv.ofBijective (powerResidueMap d) (powerResidue_bijective d)

end PowerCoordinate

section CyclicSubgroup

variable (m n : ℕ) [NeZero m] [NeZero n]

local instance mulNeZero : NeZero (m*n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩

omit [NeZero m] [NeZero n] in
theorem divides_product : ((m*n:ℕ):ℤ) ∣ (n:ℤ)*(m:ℤ) := by simp [mul_comm]

/-- The specified inclusion sending the small generator to t^m. -/
def cyclicInclusion : Cyclic n →* Cyclic (m*n) :=
  cyclicMap (n:=m*n) (q:=n) m (divides_product m n)

omit [NeZero m] [NeZero n] in
theorem cyclicInclusion_generator :
    cyclicInclusion m n (generator n) = generator (m*n)^m := by
  rw [cyclicInclusion,cyclicMap_generator,zpow_natCast]

omit [NeZero m] [NeZero n] in
theorem inclusion_cast (a : ℤ) :
    (cyclicInclusion m n (Multiplicative.ofAdd (a:ZMod n))).toAdd =
      (a*(m:ℤ):ℤ) := by
  have h : Multiplicative.ofAdd (a:ZMod n) = generator n ^ a := by
    change (a:ZMod n) = a • (1:ZMod n)
    rw [zsmul_eq_mul,mul_one]
  rw [h,map_zpow,cyclicInclusion_generator,← zpow_natCast,← zpow_mul]
  change ((m:ℤ)*a) • (1:ZMod (m*n)) = _
  rw [zsmul_eq_mul,mul_one,Int.mul_comm (m:ℤ) a]

omit [NeZero n] in
theorem inclusion_injective : Function.Injective (cyclicInclusion m n) := by
  intro a b hab
  obtain ⟨a',ha⟩ := ZMod.intCast_surjective a.toAdd
  obtain ⟨b',hb⟩ := ZMod.intCast_surjective b.toAdd
  change (Multiplicative.ofAdd (a':ZMod n)) = a at ha
  change (Multiplicative.ofAdd (b':ZMod n)) = b at hb
  rw [← ha,← hb] at hab ⊢
  have h := congrArg Multiplicative.toAdd hab
  rw [inclusion_cast,inclusion_cast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  apply congrArg Multiplicative.ofAdd
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨c,hc⟩ := h
  push_cast at hc
  refine ⟨c, ?_⟩
  have hm : (m:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  apply mul_right_cancel₀ hm
  linear_combination hc

def K : Subgroup (Cyclic (m*n)) := (cyclicInclusion m n).range

omit [NeZero m] in
theorem K_eq_powers : K m n = Subgroup.zpowers (generator (m*n)^m) := by
  apply le_antisymm
  · rintro g ⟨a,rfl⟩
    rw [← generator_pow_exponent a,map_pow,cyclicInclusion_generator]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · apply Subgroup.zpowers_le.2
    exact ⟨generator n,cyclicInclusion_generator m n⟩

def smallEquiv : Cyclic n ≃* K m n :=
  MulEquiv.ofBijective (cyclicInclusion m n).rangeRestrict
    ⟨fun _ _ h => inclusion_injective m n (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩

theorem subgroup_card : Nat.card (K m n) = n := by
  rw [Nat.card_congr (smallEquiv m n).symm.toEquiv]
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem subgroup_index : (K m n).index = m := by
  have h := (K m n).index_mul_card
  rw [subgroup_card] at h
  have hg : Nat.card (Cyclic (m*n)) = m*n :=
    by change Nat.card (ZMod (m*n)) = m*n; rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hg] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne n)) h

/-- Restriction in the true power coordinates, using the prior pullback
calculation for actual lift powers. -/
theorem power_pullback (a : ℤ) :
    actualMap (N:=Multiplicative ℤ) (cyclicInclusion m n) (powerClass (m*n) a) =
      powerClass n a := by
  have hex : pullbackExponent (m*n) n (m:ℤ) = 1 := by
    unfold pullbackExponent
    push_cast
    rw [mul_comm (n:ℤ) (m:ℤ), Int.ediv_self]
    exact mul_ne_zero (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne n)
  have h := cohomology_pullback_formula (N:=Multiplicative ℤ) (n:=m*n) (q:=n)
    (m:ℤ) (divides_product m n) (Multiplicative.ofAdd a)
  rw [hex,zpow_one] at h
  exact h

/-- Genuine Mathlib cohomological pullback for a homomorphism and unchanged
trivial integer coefficients. -/
def pullInt {J L : Type} [Group J] [Group L] (f : J →* L) :
    groupCohomology (intCoeff L) 2 ⟶ groupCohomology (intCoeff J) 2 :=
  groupCohomology.map f (𝟙 (intCoeff J)) 2

theorem pullInt_comp {J L M : Type} [Group J] [Group L] [Group M]
    (f : L →* M) (g : J →* L) :
    pullInt (f.comp g) = pullInt f ≫ pullInt g := by
  have h := groupCohomology.map_comp (A:=intCoeff M) (B:=intCoeff L) (C:=intCoeff J) f g (𝟙 (intCoeff L)) (𝟙 (intCoeff J)) 2
  exact h

theorem pullInt_id (J : Type) [Group J] :
    pullInt (MonoidHom.id J) = 𝟙 (groupCohomology (intCoeff J) 2) :=
  groupCohomology.map_id (B:=intCoeff J) 2

/-- The actual H² change-of-group isomorphism from the actual subgroup to
its cyclic parameterization C_n. -/
def smallPullIso : groupCohomology (intCoeff (K m n)) 2 ≅
    groupCohomology (intCoeff (Cyclic n)) 2 where
  hom := pullInt (smallEquiv m n).toMonoidHom
  inv := pullInt (smallEquiv m n).symm.toMonoidHom
  hom_inv_id := by
    rw [← pullInt_comp]
    have he : (smallEquiv m n).toMonoidHom.comp (smallEquiv m n).symm.toMonoidHom =
        MonoidHom.id (K m n) := by apply MonoidHom.ext; intro x; exact (smallEquiv m n).apply_symm_apply x
    rw [he,pullInt_id]
  inv_hom_id := by
    rw [← pullInt_comp]
    have he : (smallEquiv m n).symm.toMonoidHom.comp (smallEquiv m n).toMonoidHom =
        MonoidHom.id (Cyclic n) := by apply MonoidHom.ext; intro x; exact (smallEquiv m n).symm_apply_apply x
    rw [he,pullInt_id]

abbrev bigR := Rep.barResolution ℤ (Cyclic (m*n))
abbrev largeH2 := groupCohomology (intCoeff (Cyclic (m*n))) 2
abbrev smallH2 := groupCohomology (intCoeff (Cyclic n)) 2

local instance cosetFinite : Fintype (Cyclic (m*n) ⧸ K m n) := Fintype.ofFinite _

/-- Genuine restriction and transfer with the cyclic subgroup coordinates;
the transfer is the actual common-resolution coset transfer. -/
def resCyclic : largeH2 m n ⟶ smallH2 n :=
  groupRestriction (K m n) (bigR m n) (intCoeff (Cyclic (m*n))) 2 ≫ (smallPullIso m n).hom

def corCyclic : smallH2 n ⟶ largeH2 m n :=
  (smallPullIso m n).inv ≫ groupTransfer (K m n) (bigR m n) (intCoeff (Cyclic (m*n))) 2

omit [NeZero n] in
theorem resCyclic_eq_pullback : resCyclic m n = pullInt (cyclicInclusion m n) := by
  unfold resCyclic
  rw [groupRestriction_eq_map]
  change pullInt (K m n).subtype ≫ pullInt (smallEquiv m n).toMonoidHom = _
  rw [← pullInt_comp]
  rfl

/-- The true subgroup restriction in power representative coordinates. -/
theorem restriction_power (a : ℤ) :
    resCyclic m n (powerClass (m*n) a) = powerClass n a := by
  rw [resCyclic_eq_pullback]
  exact power_pullback m n a

theorem restriction_surjective : Function.Surjective (resCyclic m n) := by
  intro x
  obtain ⟨a,ha⟩ := powerClass_surj n x
  exact ⟨powerClass (m*n) a,(restriction_power m n a).trans ha⟩

/-- The index identity is inherited by the actual cyclic coordinate maps. -/
theorem index_identity : resCyclic m n ≫ corCyclic m n = m • 𝟙 (largeH2 m n) := by
  let R := groupRestriction (K m n) (bigR m n) (intCoeff (Cyclic (m*n))) 2
  let T := groupTransfer (K m n) (bigR m n) (intCoeff (Cyclic (m*n))) 2
  let S := smallPullIso m n
  change (R ≫ S.hom) ≫ (S.inv ≫ T) = _
  calc
    _ = R ≫ (S.hom ≫ S.inv ≫ T) := by simp only [Category.assoc]
    _ = R ≫ T := congrArg (R ≫ ·) (S.hom_inv_id_assoc T)
    _ = _ := by
      change groupRestriction (K m n) (bigR m n) (intCoeff (Cyclic (m*n))) 2 ≫
        groupTransfer (K m n) (bigR m n) (intCoeff (Cyclic (m*n))) 2 = _
      rw [groupTransfer_restriction,subgroup_index]

/-- Transfer in power representative coordinates is multiplication by m. -/
theorem transfer_power (a : ℤ) :
    corCyclic m n (powerClass n a) = powerClass (m*n) ((m:ℤ)*a) := by
  have h := congrArg (fun f : largeH2 m n ⟶ largeH2 m n => f (powerClass (m*n) a))
    (index_identity m n)
  change corCyclic m n (resCyclic m n (powerClass (m*n) a)) =
    m • powerClass (m*n) a at h
  rw [restriction_power, ← map_nsmul, nsmul_eq_mul] at h
  exact h

/-- In actual residue coordinates the two formulas hold for every integer
representative, and therefore for every residue class. -/
theorem restriction_residue (a : ℤ) :
    resCyclic m n (powerResidueIso (m*n) (a:ZMod (m*n))) =
      powerResidueIso n (a:ZMod n) := by
  change resCyclic m n (powerResidueMap (m*n) (a:ZMod (m*n))) =
    powerResidueMap n (a:ZMod n)
  rw [powerResidue_cast,powerResidue_cast,restriction_power]

theorem transfer_residue (a : ℤ) :
    corCyclic m n (powerResidueIso n (a:ZMod n)) =
      powerResidueIso (m*n) (((m:ℤ)*a:ℤ):ZMod (m*n)) := by
  change corCyclic m n (powerResidueMap n (a:ZMod n)) =
    powerResidueMap (m*n) (((m:ℤ)*a:ℤ):ZMod (m*n))
  rw [powerResidue_cast,powerResidue_cast,transfer_power]

omit [NeZero m] [NeZero n] in
/-- Representatives differing by a multiple of n give the same transfer
residue modulo mn, a direct verification of well-definedness. -/
theorem transfer_residue_well_defined (a b : ℤ) (h : (a:ZMod n) = (b:ZMod n)) :
    (((m:ℤ)*a:ℤ):ZMod (m*n)) = (((m:ℤ)*b:ℤ):ZMod (m*n)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  push_cast
  linear_combination (m:ℤ)*hc

end CyclicSubgroup
end
end MathLibrary.HomologicalAlgebra.CyclicPowerRestrictionTransfer
