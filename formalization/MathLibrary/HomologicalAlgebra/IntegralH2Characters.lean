import MathLibrary.HomologicalAlgebra.FiniteGroupCohomologyDetection
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Integral degree-two group cohomology as rational-mod-integer characters

The rational coefficient short exact sequence and its true connecting
homomorphism realize the identification, including actual functoriality.
-/

set_option autoImplicit false

open CategoryTheory Limits groupCohomology
open MathLibrary.HomologicalAlgebra.FiniteGroupCohomologyDetection

namespace MathLibrary.HomologicalAlgebra.IntegralH2Characters

/-- Integer inclusion, as a genuine linear map over ℤ. -/
def intInRat : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap

/-- The additive quotient of ℚ by the actual subgroup of integers. -/
abbrev RatModInt := ℚ ⧸ intInRat.range

/-- The quotient arrow ℚ → ℚ/ℤ. -/
def ratQuotient : ℚ →ₗ[ℤ] RatModInt := intInRat.range.mkQ

variable {G H : Type} [Group G] [Group H]

/-- Every coefficient module is given exactly the trivial action. -/
abbrev trivialCoeff (G V : Type) [Group G] [AddCommGroup V] := Rep.trivial ℤ G V

/-- A ℤ-linear map is a map of the corresponding trivial representations. -/
def coeffHom {V W : Type} [AddCommGroup V] [AddCommGroup W] (f : V →ₗ[ℤ] W) :
    trivialCoeff G V ⟶ trivialCoeff G W :=
  Rep.ofHom ⟨f,fun _ => by ext; rfl⟩

/-- The actual short sequence of representations 0→ℤ→ℚ→ℚ/ℤ→0. -/
def coefficientSequence : ShortComplex (Rep ℤ G) where
  X₁ := trivialCoeff G ℤ
  X₂ := trivialCoeff G ℚ
  X₃ := trivialCoeff G RatModInt
  f := coeffHom intInRat
  g := coeffHom ratQuotient
  zero := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    change Submodule.Quotient.mk (intInRat a) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a,rfl⟩

/-- The faithful underlying-module functor, spelled out here to keep its
concrete morphism coercion unambiguous. -/
private def moduleForget : Rep.{0} ℤ G ⥤ ModuleCat.{0} ℤ where
  obj V := @ModuleCat.of ℤ _ V V.hV1 V.hV2
  map f := f.toModuleCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : (moduleForget (G := G)).Faithful where
  map_injective {X Y} {f g} h := by
    apply Rep.hom_ext
    exact @Representation.IntertwiningMap.ext ℤ G X Y _ _ X.hV1.toAddCommMonoid Y.hV1.toAddCommMonoid X.hV2 Y.hV2
      X.ρ Y.ρ f.hom g.hom (congrArg ModuleCat.Hom.hom h)

private instance : (moduleForget (G := G)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient sequence is a genuine short exact sequence. -/
theorem coefficientSequence_shortExact : (coefficientSequence (G := G)).ShortExact where
  exact := (moduleForget (G := G)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 (fun x hx => by
      change Submodule.Quotient.mk (p := intInRat.range) (x : ℚ) = 0 at hx
      obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      exact ⟨a,ha⟩)
  mono_f := (Rep.mono_iff_injective _).2 (Int.cast_injective (α := ℚ))
  epi_g := (Rep.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

/-- On the rational coefficient module multiplication by a positive integer
is bijective. -/
theorem rational_multiplication_bijective (m : ℕ) (hm : m ≠ 0) :
    Function.Bijective (fun a : ℚ => m • a) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  constructor
  · intro a b hab
    simp only [nsmul_eq_mul] at hab
    exact mul_left_cancel₀ hm' hab
  · intro a
    refine ⟨a/(m:ℚ), ?_⟩
    change m • (a/(m:ℚ)) = a
    rw [nsmul_eq_mul,mul_comm,div_mul_cancel₀ _ hm']

section Finite

variable [Fintype G]

/-- All actual positive rational-coefficient group cohomology is zero
for the finite group. -/
theorem rational_cohomology_vanishes (n : ℕ) :
    IsZero (groupCohomology (trivialCoeff G ℚ) (n+1)) :=
  vanishes_of_order_bijective _ (rational_multiplication_bijective _ Fintype.card_ne_zero) n

/-- The genuine connecting morphism in the long exact sequence is an iso
from H¹(G,ℚ/ℤ) to H²(G,ℤ). -/
noncomputable def connectingIso :
    H1 (trivialCoeff G RatModInt) ≅ H2 (trivialCoeff G ℤ) := by
  let hS := coefficientSequence_shortExact (G := G)
  let f : H1 (trivialCoeff G RatModInt) ⟶ H2 (trivialCoeff G ℤ) := δ hS 1 2 rfl
  haveI : IsIso f := isIso_δ_of_isZero hS 1 (rational_cohomology_vanishes (G := G) 0)
      (rational_cohomology_vanishes (G := G) 1)
  exact asIso f

theorem connectingIso_hom :
    (connectingIso (G := G)).hom = δ (coefficientSequence_shortExact (G := G)) 1 2 rfl := rfl

/-- The actual isomorphism of integral H² with the additive character
group Hom(G,ℚ/ℤ), not merely a cardinality comparison. -/
noncomputable def integralH2IsoCharacters :
    H2 (trivialCoeff G ℤ) ≅ ModuleCat.of ℤ (Additive G →+ RatModInt) :=
  (connectingIso (G := G)).symm ≪≫ H1IsoOfIsTrivial (trivialCoeff G RatModInt)

end Finite


section Naturality

/-- Restricting a trivial representation along any group homomorphism is
again the same trivial coefficient representation, with identity map. -/
def coeffRestriction (f : H →* G) (V : Type) [AddCommGroup V] :
    Rep.res f (trivialCoeff G V) ⟶ trivialCoeff H V :=
  Rep.ofHom ⟨LinearMap.id,fun _ => by ext; rfl⟩

/-- The actual Mathlib functorial map on group cohomology with trivial
coefficients, for an arbitrary group homomorphism. -/
noncomputable abbrev actualPullback (f : H →* G) (V : Type) [AddCommGroup V] (n : ℕ) :
    groupCohomology (trivialCoeff G V) n ⟶ groupCohomology (trivialCoeff H V) n :=
  groupCohomology.map f (coeffRestriction f V) n

/-- The true map of short cochain-complex sequences induced by a group
homomorphism, componentwise the genuine inhomogeneous cochain map. -/
noncomputable def cochainSequenceMap (f : H →* G) :
    ((coefficientSequence (G := G)).map (groupCohomology.cochainsFunctor ℤ G)) ⟶
      ((coefficientSequence (G := H)).map (groupCohomology.cochainsFunctor ℤ H)) where
  τ₁ := cochainsMap f (coeffRestriction f ℤ)
  τ₂ := cochainsMap f (coeffRestriction f ℚ)
  τ₃ := cochainsMap f (coeffRestriction f RatModInt)
  comm₁₂ := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    ext x
    rfl
  comm₂₃ := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- Naturality of the actual connecting homomorphism for any underlying
group homomorphism (including restriction or conjugation). -/
theorem connecting_naturality (f : H →* G) :
    δ (coefficientSequence_shortExact (G := G)) 1 2 rfl ≫ actualPullback f ℤ 2 =
      actualPullback f RatModInt 1 ≫ δ (coefficientSequence_shortExact (G := H)) 1 2 rfl := by
  exact HomologicalComplex.HomologySequence.δ_naturality (cochainSequenceMap f)
    (map_cochainsFunctor_shortExact (coefficientSequence_shortExact (G := G)))
    (map_cochainsFunctor_shortExact (coefficientSequence_shortExact (G := H))) 1 2 rfl

/-- Character pullback is literally precomposition by the group homomorphism. -/
def characterPullback (f : H →* G) :
    ModuleCat.of ℤ (Additive G →+ RatModInt) ⟶ ModuleCat.of ℤ (Additive H →+ RatModInt) :=
  ModuleCat.ofHom
    ({ toFun := fun c => c.comp (MonoidHom.toAdditive f)
       map_add' := fun _ _ => by ext; rfl
       map_smul' := fun _ _ => by ext; rfl } : (Additive G →+ RatModInt) →ₗ[ℤ] (Additive H →+ RatModInt))

/-- The actual H¹ character isomorphism is natural for the actual
Mathlib group-cohomology map and literal character precomposition. -/
theorem characterH1_naturality (f : H →* G) :
    actualPullback f RatModInt 1 ≫ (H1IsoOfIsTrivial (trivialCoeff H RatModInt)).hom =
      (H1IsoOfIsTrivial (trivialCoeff G RatModInt)).hom ≫ characterPullback f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply AddMonoidHom.ext
  intro h
  induction x using H1_induction_on with
  | h x =>
    change (H1IsoOfIsTrivial (trivialCoeff H RatModInt)).hom
      (actualPullback f RatModInt 1 (H1π _ x)) h =
      (H1IsoOfIsTrivial (trivialCoeff G RatModInt)).hom (H1π _ x) ((MonoidHom.toAdditive f) h)
    unfold actualPullback
    rw [H1π_comp_map_apply,H1IsoOfIsTrivial_H1π_apply_apply,H1IsoOfIsTrivial_H1π_apply_apply]
    rfl

variable [Fintype G] [Fintype H]

/-- The actual H²-character isomorphism is natural for any homomorphism
of finite groups, hence in particular for subgroup restriction and
conjugation maps. -/
theorem integralH2IsoCharacters_naturality (f : H →* G) :
    actualPullback f ℤ 2 ≫ (integralH2IsoCharacters (G := H)).hom =
      (integralH2IsoCharacters (G := G)).hom ≫ characterPullback f := by
  let IG := connectingIso (G := G)
  let IH := connectingIso (G := H)
  let CG := H1IsoOfIsTrivial (trivialCoeff G RatModInt)
  let CH := H1IsoOfIsTrivial (trivialCoeff H RatModInt)
  let r := actualPullback f ℤ 2
  let s := actualPullback f RatModInt 1
  have hδ : IG.hom ≫ r = s ≫ IH.hom := connecting_naturality f
  have hδ' : r ≫ IH.inv = IG.inv ≫ s := by
    apply (cancel_epi IG.hom).1
    calc
      _ = (IG.hom ≫ r) ≫ IH.inv := (Category.assoc _ _ _).symm
      _ = (s ≫ IH.hom) ≫ IH.inv := congrArg (· ≫ IH.inv) hδ
      _ = s := by simp [Category.assoc]
      _ = _ := (IG.hom_inv_id_assoc s).symm
  have hχ : s ≫ CH.hom = CG.hom ≫ characterPullback f := characterH1_naturality f
  change r ≫ (IH.inv ≫ CH.hom) = (IG.inv ≫ CG.hom) ≫ characterPullback f
  calc
    _ = (r ≫ IH.inv) ≫ CH.hom := (Category.assoc _ _ _).symm
    _ = (IG.inv ≫ s) ≫ CH.hom := congrArg (· ≫ CH.hom) hδ'
    _ = IG.inv ≫ (s ≫ CH.hom) := Category.assoc _ _ _
    _ = IG.inv ≫ (CG.hom ≫ characterPullback f) := congrArg (IG.inv ≫ ·) hχ
    _ = _ := (Category.assoc _ _ _).symm

end Naturality

end MathLibrary.HomologicalAlgebra.IntegralH2Characters
