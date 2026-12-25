import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Data.Fintype.Units
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Trivial and sign coefficients in cyclic group cohomology

The periodic resolution gives the order-torsion subgroup and quotient for
trivial coefficients. For the two-element group, the sign action instead
places the cyclic group of order two in odd degree.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Rep.FiniteCyclicGroup

namespace MathLibrary.HomologicalAlgebra.CyclicGroupTrivialCoefficients

section TrivialCoefficients

variable {G : Type} [CommGroup G] [Fintype G]
variable {V : Type} [AddCommGroup V]

private abbrev coeff : Rep ℤ G := Rep.trivial ℤ G V

private abbrev cardMul (G : Type) [Fintype G] (V : Type) [AddCommGroup V] : V →ₗ[ℤ] V :=
  (Fintype.card G : ℤ) • LinearMap.id

omit [Fintype G] in
theorem trivial_generator_difference_zero (g : G) : (coeff (V := V)).applyAsHom g - 𝟙 _ = 0 := by
  have h : (coeff (V := V)).applyAsHom g = 𝟙 _ := by
    ext x
    rfl
  rw [h, sub_self]

theorem trivial_norm_apply (x : V) : (coeff (G := G)).norm.hom x = (Fintype.card G : ℤ) • x := by
  change (Representation.norm (Representation.trivial ℤ G V)) x = (Fintype.card G : ℤ) • x
  rw [Representation.norm, LinearMap.sum_apply]
  simp

private theorem norm_eq : (coeff (G := G) (V := V)).norm.hom.toLinearMap = cardMul G V := by
  ext x
  exact trivial_norm_apply x

private theorem odd_left_zero (g : G) : (subCompNormHom (coeff (V := V)) g).f = 0 :=
  ModuleCat.hom_ext (congrArg (fun f : coeff (G := G) (V := V) ⟶ _ => f.hom.toLinearMap) (trivial_generator_difference_zero g))

private theorem even_right_zero (g : G) : (normHomCompSub (coeff (V := V)) g).g = 0 :=
  ModuleCat.hom_ext (congrArg (fun f : coeff (G := G) (V := V) ⟶ _ => f.hom.toLinearMap) (trivial_generator_difference_zero g))

private theorem odd_right_norm (g : G) : (subCompNormHom (coeff (V := V)) g).g =
    ModuleCat.ofHom (cardMul G V) := ModuleCat.hom_ext norm_eq

private theorem even_left_norm (g : G) : (normHomCompSub (coeff (V := V)) g).f =
    ModuleCat.ofHom (cardMul G V) := ModuleCat.hom_ext norm_eq

/-- In positive odd degree, trivial coefficients give the subgroup annihilated by the group order. -/
noncomputable def oddCoordinate (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) (hn : Odd n) :
    groupCohomology (coeff (G := G) (V := V)) n ≅ ModuleCat.of ℤ (cardMul G V).ker := by
  let S := subCompNormHom (coeff (V := V)) g
  exact groupCohomologyIsoOdd _ g hg n hn ≪≫ S.leftHomologyIso.symm ≪≫
    (S.cyclesIsoLeftHomology (odd_left_zero g)).symm ≪≫ S.cyclesIsoKernel ≪≫
    kernelIsoOfEq (odd_right_norm g) ≪≫ ModuleCat.kernelIsoKer _

private noncomputable def evenCokernel (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ)
    [NeZero n] (hn : Even n) :
    groupCohomology (coeff (G := G) (V := V)) n ≅ cokernel (ModuleCat.ofHom (cardMul G V)) := by
  let S := normHomCompSub (coeff (V := V)) g
  exact groupCohomologyIsoEven _ g hg n hn ≪≫ S.rightHomologyIso.symm ≪≫
    (S.opcyclesIsoRightHomology (even_right_zero g)).symm ≪≫ S.opcyclesIsoCokernel ≪≫
    cokernelIsoOfEq (even_left_norm g)

/-- In positive even degree, trivial coefficients give the quotient by the group order. -/
noncomputable def evenCoordinate (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ)
    [NeZero n] (hn : Even n) :
    groupCohomology (coeff (G := G) (V := V)) n ≅ ModuleCat.of ℤ (V ⧸ (cardMul G V).range) :=
  evenCokernel g hg n hn ≪≫ ModuleCat.cokernelIsoRangeQuotient _

/-- Integral trivial coefficients have zero group cohomology in every odd degree. -/
theorem intOdd_isZero (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) (hn : Odd n) :
    IsZero (groupCohomology (coeff (G := G) (V := ℤ)) n) := by
  have hsub : Subsingleton (cardMul G ℤ).ker := by
    constructor
    intro x y
    have hz (a : (cardMul G ℤ).ker) : (a : ℤ) = 0 := by
      have ha : (Fintype.card G : ℤ) * (a : ℤ) = 0 := a.property
      exact (mul_eq_zero.mp ha).resolve_left (by exact_mod_cast Fintype.card_ne_zero (α := G))
    exact Subtype.ext ((hz x).trans (hz y).symm)
  have hz : IsZero (ModuleCat.of ℤ (cardMul G ℤ).ker) := ModuleCat.isZero_iff_subsingleton.2 hsub
  exact hz.of_iso (oddCoordinate g hg n hn)

/-- Positive even integral group cohomology is cyclic of order `Fintype.card G`. -/
noncomputable def intEvenCoordinate (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ)
    [NeZero n] (hn : Even n) :
    groupCohomology (coeff (G := G) (V := ℤ)) n ≅ ModuleCat.of ℤ (ZMod (Fintype.card G)) :=
  evenCokernel g hg n hn ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso
    (cyclicIntegerSequence_shortExact (m := Fintype.card G) Fintype.card_ne_zero).gIsCokernel

omit [CommGroup G] in
private theorem cardMul_zero_of_dvd {p : ℕ} (hp : p ∣ Fintype.card G) : cardMul G (ZMod p) = 0 := by
  ext x
  change (Fintype.card G : ℤ) • x = 0
  rw [zsmul_eq_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 hp, zero_mul]

private noncomputable def zeroDifferentialsHomology (S : ShortComplex (ModuleCat ℤ))
    (hf : S.f = 0) (hg : S.g = 0) : S.homology ≅ S.X₂ :=
  S.leftHomologyIso.symm ≪≫ (S.cyclesIsoLeftHomology hf).symm ≪≫ S.cyclesIsoX₂ hg

/-- When `p` divides the group order, trivial mod-`p` coefficients give `ZMod p` in every degree. -/
noncomputable def modularCoordinate {p : ℕ} (hp : p ∣ Fintype.card G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) :
    groupCohomology (coeff (G := G) (V := ZMod p)) n ≅ ModuleCat.of ℤ (ZMod p) := by
  cases n with
  | zero => exact groupCohomology.H0IsoOfIsTrivial _
  | succ n =>
    by_cases h : Even (n + 1)
    · refine groupCohomologyIsoEven _ g hg (n + 1) h ≪≫ zeroDifferentialsHomology _ ?_ (even_right_zero g)
      rw [even_left_norm, cardMul_zero_of_dvd hp]
      rfl
    · refine groupCohomologyIsoOdd _ g hg (n + 1) (Nat.not_even_iff_odd.1 h) ≪≫
        zeroDifferentialsHomology _ (odd_left_zero g) ?_
      rw [odd_right_norm, cardMul_zero_of_dvd hp]
      rfl

end TrivialCoefficients

section SignCoefficients

/-- The group `ℤˣ` has two elements, and `-1` is its chosen generator. -/
abbrev generator : ℤˣ := -1

theorem generator_generates (u : ℤˣ) : u ∈ Subgroup.zpowers generator := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- The action of integer units is the sign action on `ℤ`. -/
abbrev sign : Rep ℤ ℤˣ := Rep.of (Representation.ofDistribMulAction ℤ ℤˣ ℤ)

/-- The nonidentity group element acts by negation. -/
theorem sign_generator_apply (x : ℤ) : sign.ρ generator x = -x := by
  change ((-1 : ℤˣ) : ℤ) * x = -x
  simp

/-- The generator difference is multiplication by `-2` in the Hom complex. -/
theorem sign_sub_id : sign.applyAsHom generator - 𝟙 sign = (-2 : ℤ) • 𝟙 sign := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change (sign.applyAsHom generator - 𝟙 sign).hom x = ((-2 : ℤ) • 𝟙 sign).hom x
  rw [Rep.sub_hom, Rep.zsmul_hom]
  change (sign.applyAsHom generator).hom x - x = (-2 : ℤ) • x
  rw [Rep.applyAsHom_apply, sign_generator_apply, zsmul_eq_mul]
  change (-x : ℤ) - x = (-2 : ℤ) * x
  ring

/-- The norm of the sign representation vanishes since the two actions cancel. -/
theorem sign_norm_zero : sign.norm = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change (Representation.ofDistribMulAction ℤ ℤˣ ℤ).norm x = 0
  rw [Representation.norm_ofDistribMulAction_eq]
  change (∑ u ∈ ({1, -1} : Finset ℤˣ), u • x) = 0
  simp [Units.smul_def]

private abbrev negDouble : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom ((-2 : ℤ) • LinearMap.id)

private theorem odd_left : (subCompNormHom sign generator).f = negDouble :=
  ModuleCat.hom_ext (congrArg (fun f : sign ⟶ sign => f.hom.toLinearMap) sign_sub_id)

private theorem odd_right : (subCompNormHom sign generator).g = 0 :=
  ModuleCat.hom_ext (congrArg (fun f : sign ⟶ sign => f.hom.toLinearMap) sign_norm_zero)

private theorem even_left : (normHomCompSub sign generator).f = 0 := odd_right
private theorem even_right : (normHomCompSub sign generator).g = negDouble := odd_left

/-- The periodic Hom cochains have differential `-2` out of every even degree. -/
theorem sign_cochain_d_even (n : ℕ) (hn : Even n) :
    (moduleCatCochainComplex sign generator).d n (n + 1) = negDouble := by
  simpa [moduleCatCochainComplex, HomologicalComplex.alternatingConst, hn] using odd_left

/-- The periodic Hom cochains have zero differential out of every odd degree. -/
theorem sign_cochain_d_odd (n : ℕ) (hn : Odd n) :
    (moduleCatCochainComplex sign generator).d n (n + 1) = 0 := by
  simpa [moduleCatCochainComplex, HomologicalComplex.alternatingConst, Nat.not_even_iff_odd.mpr hn]
    using odd_right

/-- At zero the regular basis generator is sent to 1 by the augmentation. -/
theorem sign_resolution_augmentation :
    ((resolution ℤ generator generator_generates).π.f 0).hom (Finsupp.single 1 1) = (1 : ℤ) := by
  change Finsupp.linearCombination ℤ (fun _ : ℤˣ => (1 : ℤ)) (Finsupp.single 1 1) = 1
  simp

/-- On the regular basis generator the differential is `g + (-1)^(n+1)`. -/
theorem sign_resolution_d (n : ℕ) :
    ((resolution ℤ generator generator_generates).complex.d (n + 1) n).hom (Finsupp.single 1 1) =
      Finsupp.single generator 1 + Finsupp.single 1 ((-1 : ℤ) ^ (n + 1)) := by
  by_cases he : Even (n + 1)
  · have hd : (resolution ℤ generator generator_generates).complex.d (n + 1) n =
        (Rep.leftRegular ℤ ℤˣ).norm := by
      simp [resolution, chainComplexFunctor, HomologicalComplex.alternatingConst, he]
    rw [hd, he.neg_one_pow]
    change (Representation.leftRegular ℤ ℤˣ).norm (Finsupp.single 1 1) = _
    rw [Representation.norm, LinearMap.sum_apply]
    change (∑ u ∈ ({1, -1} : Finset ℤˣ), (Representation.leftRegular ℤ ℤˣ) u (Finsupp.single 1 1)) = _
    simp [Representation.leftRegular, generator, add_comm]
  · have ho := Nat.not_even_iff_odd.1 he
    have hd : (resolution ℤ generator generator_generates).complex.d (n + 1) n =
        (Rep.leftRegular ℤ ℤˣ).applyAsHom generator - 𝟙 _ := by
      simp [resolution, chainComplexFunctor, HomologicalComplex.alternatingConst, he]
    rw [hd, ho.neg_one_pow]
    change (Representation.leftRegular ℤ ℤˣ) generator (Finsupp.single 1 1) - Finsupp.single 1 1 = _
    simp [Representation.leftRegular, sub_eq_add_neg]

private theorem negDouble_mono : Mono negDouble := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (fun x : ℤ => (-2 : ℤ) * x)
  intro x y h
  change (-2 : ℤ) * x = (-2 : ℤ) * y at h
  exact mul_left_cancel₀ (by decide) h

private def negDoubleSequence : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk negDouble (cyclicIntegerSequence 2).g (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((-2 : ℤ) * x : ℤ) : ZMod 2) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨-x, by simp⟩)

private theorem negDoubleSequence_shortExact : negDoubleSequence.ShortExact := by
  refine { exact := ?_
           mono_f := negDouble_mono
           epi_g := (cyclicIntegerSequence_shortExact (m := 2) (by decide)).epi_g }
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change ∀ x : ℤ, (x : ZMod 2) = 0 ↔ ∃ y : ℤ, (-2 : ℤ) * y = x
  intro x
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by simp⟩
  · rintro ⟨y, rfl⟩
    exact ⟨-y, by simp⟩

/-- Every odd-degree cohomology object of the sign action is `ZMod 2`. -/
noncomputable def signOddCoordinate (n : ℕ) (hn : Odd n) :
    groupCohomology sign n ≅ ModuleCat.of ℤ (ZMod 2) := by
  let S := subCompNormHom sign generator
  exact groupCohomologyIsoOdd sign generator generator_generates n hn ≪≫
    S.rightHomologyIso.symm ≪≫ (S.opcyclesIsoRightHomology odd_right).symm ≪≫
    S.opcyclesIsoCokernel ≪≫ cokernelIsoOfEq odd_left ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso negDoubleSequence_shortExact.gIsCokernel

private theorem signH0_isZero : IsZero (groupCohomology sign 0) := by
  let H := (sign.applyAsHom generator - 𝟙 sign).hom.toLinearMap.ker
  have h : Subsingleton H := by
    constructor
    intro x y
    have hz (a : H) : (a : ℤ) = 0 := by
      have ha : (sign.applyAsHom generator - 𝟙 sign).hom.toLinearMap (a : ℤ) = 0 :=
        LinearMap.mem_ker.1 a.property
      have hb : (sign.applyAsHom generator - 𝟙 sign).hom.toLinearMap (a : ℤ) = (-2 : ℤ) * (a : ℤ) :=
        congrArg (fun f : sign ⟶ sign => f.hom (a : ℤ)) sign_sub_id
      have hzero : (-2 : ℤ) * (a : ℤ) = 0 := hb.symm.trans ha
      exact (mul_eq_zero.mp hzero).resolve_left (by decide)
    exact Subtype.ext ((hz x).trans (hz y).symm)
  have hz : IsZero (ModuleCat.of ℤ H) := ModuleCat.isZero_iff_subsingleton.2 h
  exact hz.of_iso (groupCohomologyIso₀ sign generator generator_generates)

/-- Every even-degree cohomology object of the sign action, including degree zero, vanishes. -/
theorem signEven_isZero (n : ℕ) (hn : Even n) : IsZero (groupCohomology sign n) := by
  cases n with
  | zero => exact signH0_isZero
  | succ n =>
    haveI : Mono (normHomCompSub sign generator).g := by
      rw [even_right]
      exact negDouble_mono
    have hex : (normHomCompSub sign generator).Exact :=
      (ShortComplex.exact_iff_mono (S := normHomCompSub sign generator) even_left).2 inferInstance
    exact ((normHomCompSub sign generator).exact_iff_isZero_homology.1 hex).of_iso (groupCohomologyIsoEven sign generator generator_generates _ hn)

end SignCoefficients

end MathLibrary.HomologicalAlgebra.CyclicGroupTrivialCoefficients
