import MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.GroupTheory.Sylow

/-!
# Finite-group annihilation and Sylow detection

The transfer just constructed gives the three assertions on actual group
cohomology: annihilation by group order, vanishing when that multiplication
is invertible on the coefficient module, and Sylow restriction detection.
-/

set_option autoImplicit false

open CategoryTheory Limits
open MathLibrary.HomologicalAlgebra.GroupCohomologyTransfer

namespace MathLibrary.HomologicalAlgebra.FiniteGroupCohomologyDetection

variable {k G : Type} [CommRing k] [Group G] (A : Rep.{0} k G)

section FiniteOrder

variable [Fintype G]

/-- Positive actual group cohomology is annihilated as an object by the
order of a finite group. -/
theorem order_annihilates (n : ℕ) :
    Fintype.card G • 𝟙 (groupCohomology A (n+1)) = 0 := by
  classical
  let K : Subgroup G := ⊥
  letI : Fintype (G ⧸ K) := Fintype.ofFinite _
  let P := Rep.barResolution k G
  haveI : Subsingleton K := inferInstanceAs (Subsingleton ↥(⊥ : Subgroup G))
  have hz : IsZero (groupCohomology (Rep.res K.subtype A) (n+1)) :=
    isZero_groupCohomology_succ_of_subsingleton _ n
  have hres : groupRestriction K P A (n+1) = 0 := hz.eq_of_tgt _ _
  have h := groupTransfer_restriction K P A (n+1)
  rw [hres,zero_comp] at h
  simpa [K,Subgroup.index_bot,Nat.card_eq_fintype_card] using h.symm

/-- Pointwise annihilation of every genuine positive-degree cohomology class. -/
theorem order_annihilates_class (n : ℕ) (x : groupCohomology A (n+1)) :
    Fintype.card G • x = 0 := by
  have h := order_annihilates A n
  have he := congrArg (fun f : groupCohomology A (n+1) ⟶ groupCohomology A (n+1) => f x) h
  simpa using he

omit [Fintype G] in
/-- Multiplication by m on a coefficient group is an isomorphism of
representations whenever the underlying map is bijective. This uses
actual equivariance, not a stronger invertible-scalar assumption. -/
theorem coefficient_multiplication_iso (m : ℕ) (h : Function.Bijective (fun a : A => m • a)) :
    IsIso (m • 𝟙 A) := by
  have hm (a : A) : (m • (𝟙 A : A ⟶ A)).hom a = m • a := by
    rw [Rep.nsmul_hom]
    rw [Representation.IntertwiningMap.coe_nsmul]
    rfl
  haveI : Mono (m • (𝟙 A : A ⟶ A)) := (Rep.mono_iff_injective _).2 (by simpa only [hm] using h.1)
  haveI : Epi (m • (𝟙 A : A ⟶ A)) := (Rep.epi_iff_surjective _).2 (by simpa only [hm] using h.2)
  exact isIso_of_mono_of_epi _

/-- Invertibility of multiplication by the finite group order on A alone
forces every positive actual cohomology group to be the zero object. -/
theorem vanishes_of_order_bijective (h : Function.Bijective (fun a : A => Fintype.card G • a))
    (n : ℕ) :
    IsZero (groupCohomology A (n+1)) := by
  let m := Fintype.card G
  let F := groupCohomology.cochainsFunctor k G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) (n+1)
  letI : IsIso (m • (𝟙 A : A ⟶ A)) := coefficient_multiplication_iso A m h
  haveI : IsIso (F.map (m • (𝟙 A : A ⟶ A))) := inferInstance
  have heq : F.map (m • (𝟙 A : A ⟶ A)) = m • 𝟙 (F.obj A) := by
    rw [Functor.map_nsmul]
    exact congrArg (m • ·) (F.map_id A)
  let e := asIso (F.map (m • (𝟙 A : A ⟶ A)))
  have hz : e.hom = 0 := heq.trans (order_annihilates A n)
  apply (IsZero.iff_id_eq_zero _).2
  exact (e.hom_inv_id.symm.trans (by rw [hz,zero_comp]; rfl))

end FiniteOrder

section Primary

variable {B : Type} [AddCommGroup B]

/-- The entire p-primary subgroup, without any finiteness assumption on
the ambient abelian group. -/
def primarySubgroup (p : ℕ) : AddSubgroup B where
  carrier := {x | ∃ s : ℕ, p^s • x = 0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s+t, ?_⟩
    rw [nsmul_add]
    have hx : p^(s+t) • x = 0 := by rw [pow_add,mul_comm,← smul_smul,hs,nsmul_zero]
    have hy : p^(s+t) • y = 0 := by rw [pow_add,← smul_smul,ht,nsmul_zero]
    rw [hx,hy,add_zero]
  neg_mem' := by
    rintro x ⟨s,hs⟩
    exact ⟨s,by rw [smul_neg,hs,neg_zero]⟩

/-- The Bezout step: two relatively prime annihilators force the element
to be zero. -/
theorem coprime_annihilators {m l : ℕ} (hc : m.Coprime l) (x : B)
    (hm : m • x = 0) (hl : l • x = 0) : x = 0 := by
  have hx : addOrderOf x ∣ 1 := by
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.2 hm)
      (addOrderOf_dvd_iff_nsmul_eq_zero.2 hl)
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.1 hx)

end Primary

section Sylow

variable [Finite G] {p : ℕ} [Fact p.Prime] (S : Sylow p G)

/-- The index of a Sylow p-subgroup is relatively prime to every p-power. -/
theorem sylow_index_coprime_power (s : ℕ) :
    ((S : Subgroup G).index).Coprime (p^s) :=
  (((Fact.out : p.Prime).coprime_iff_not_dvd.2 S.not_dvd_index).symm).pow_right s

variable (P : ProjectiveResolution (Rep.trivial k G k))

/-- If a p-primary actual cohomology class restricts to zero on a Sylow
subgroup, the transfer identity and the relatively prime annihilators
force the class itself to be zero. -/
theorem sylow_detects_primary_zero (n : ℕ) (x : groupCohomology A n)
    (hx : x ∈ primarySubgroup p)
    (hr : groupRestriction (S : Subgroup G) P A n x = 0) :
    x = 0 := by
  classical
  let K := (S : Subgroup G)
  letI : Fintype (G ⧸ K) := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := hx
  have h := groupTransfer_restriction K P A n
  have he := congrArg (fun f : groupCohomology A n ⟶ groupCohomology A n => f x) h
  have hn : K.index • x = 0 := by
    change groupTransfer K P A n (groupRestriction K P A n x) = K.index • x at he
    have hr' : groupRestriction K P A n x = 0 := hr
    rw [hr',map_zero] at he
    exact he.symm
  exact coprime_annihilators (sylow_index_coprime_power S s) x hn hs

/-- Sylow restriction is an injection on the actual p-primary subgroup
of each actual Hⁿ(G,A). -/
theorem sylow_restriction_injective (n : ℕ) :
    Function.Injective (fun x : primarySubgroup (B := groupCohomology A n) p =>
      groupRestriction (S : Subgroup G) P A n x.val) := by
  intro x y heq
  have hxy : x.val-y.val ∈ primarySubgroup p := (primarySubgroup p).sub_mem x.2 y.2
  change groupRestriction (S : Subgroup G) P A n x.val = groupRestriction (S : Subgroup G) P A n y.val at heq
  have hr : groupRestriction (S : Subgroup G) P A n (x.val-y.val) = 0 := by
    rw [map_sub,heq,sub_self]
  apply Subtype.ext
  exact sub_eq_zero.mp (sylow_detects_primary_zero A S P n (x.val-y.val) hxy hr)

end Sylow

end MathLibrary.HomologicalAlgebra.FiniteGroupCohomologyDetection
