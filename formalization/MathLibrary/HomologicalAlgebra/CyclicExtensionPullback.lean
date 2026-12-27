import MathLibrary.HomologicalAlgebra.CyclicExtensionPowers
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Pullback of cyclic extension classes

We use the actual pullback group extension, and compare it to the genuine
Mathlib functorial map on H², not a similarly named abstract quotient map.
The abelian coefficient group is written multiplicatively.
-/

set_option autoImplicit false

open MathLibrary.HomologicalAlgebra.GroupExtensionH2
open MathLibrary.HomologicalAlgebra.CyclicExtensionPowers
open CategoryTheory groupCohomology

namespace MathLibrary.HomologicalAlgebra.CyclicExtensionPullback

/-- The trivial action, corresponding exactly to the assumption of the exercise. -/
abbrev trivialAction (G N : Type) [Group G] [CommGroup N] : MulDistribMulAction G N where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

local instance (G N : Type) [Group G] [CommGroup N] : MulDistribMulAction G N :=
  trivialAction G N

variable {G H N : Type} [Group G] [Group H] [CommGroup N]

/-- Coefficients are unchanged when restricting the trivial representation. -/
def coeffMap (f : G →* H) : Rep.res f (coeff H N) ⟶ coeff G N :=
  Rep.ofHom ⟨LinearMap.id, fun _ => by ext; rfl⟩

/-- The pullback map on the actual group cohomology. -/
noncomputable abbrev actualMap (f : G →* H) :
    H2 (coeff H N) ⟶ H2 (coeff G N) :=
  groupCohomology.map f (coeffMap f) 2

/-- Pull back any factor set on H along f. -/
def pullbackCocycle (f : G →* H) (c : NormalCocycle H N) : NormalCocycle G N where
  val gh := c.val (f gh.1, f gh.2)
  cocycle g h j := by
    change c.val (f (g*h), f j) * c.val (f g, f h) =
      c.val (f h, f j) * c.val (f g, f (h*j))
    simpa only [map_mul] using c.cocycle (f g) (f h) (f j)
  left_one g := by simp [c.left_one]
  right_one g := by simp [c.right_one]

/-- Mathlib's actual H² map sends the class of a cocycle to the
class of the precomposed cocycle. -/
theorem actualMap_class (f : G →* H) (c : NormalCocycle H N) :
    actualMap f (cohomologyClass c.val c.cocycle) =
      cohomologyClass (pullbackCocycle f c).val (pullbackCocycle f c).cocycle := by
  unfold cohomologyClass actualMap
  rw [H2π_comp_map_apply]
  congr 1

section PullbackExtension

variable {E : Type} [Group E] (S : GroupExtension N E H) (f : G →* H)

/-- The actual subgroup of G×E of pairs satisfying f(g)=π(e). -/
def pullbackGroup : Subgroup (G × E) where
  carrier := {x | S.rightHom x.2 = f x.1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change S.rightHom x.2 = f x.1 at hx
    change S.rightHom y.2 = f y.1 at hy
    change S.rightHom (x.2*y.2) = f (x.1*y.1)
    rw [map_mul,map_mul,hx,hy]
  inv_mem' := by
    intro x hx
    change S.rightHom x.2 = f x.1 at hx
    change S.rightHom x.2⁻¹ = f x.1⁻¹
    rw [map_inv,map_inv,hx]

/-- The pullback construction yields an actual short exact group sequence. -/
def pullbackExtension : GroupExtension N (pullbackGroup S f) G where
  inl :=
    { toFun := fun a => ⟨(1,S.inl a),by simp [pullbackGroup]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp [Prod.mul_def] }
  rightHom :=
    { toFun := fun x => x.val.1
      map_one' := rfl
      map_mul' _ _ := rfl }
  inl_injective := by
    intro a b h
    exact S.inl_injective (congrArg (fun x => x.val.2) h)
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      rfl
    · intro hx
      have h₁ : x.val.1 = 1 := hx
      have h₂ : S.rightHom x.val.2 = f x.val.1 := x.2
      rw [h₁,map_one] at h₂
      have hx' : x.val.2 ∈ S.inl.range := by
        rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, h₂]
      obtain ⟨a,ha⟩ := hx'
      refine ⟨a,Subtype.ext ?_⟩
      exact Prod.ext h₁.symm ha
  rightHom_surjective := by
    intro g
    obtain ⟨e,he⟩ := S.rightHom_surjective (f g)
    exact ⟨⟨(g,e),he⟩,rfl⟩

/-- The pullback of a trivial-action extension still has the trivial action. -/
theorem pullback_fixed (HS : FixedAction S) : FixedAction (pullbackExtension S f) := by
  intro x a
  apply Subtype.ext
  apply Prod.ext
  · change x.val.1 * 1 = 1 * x.val.1
    simp
  · change x.val.2 * S.inl a = S.inl a * x.val.2
    exact HS x.val.2 a

/-- Pull back a section by its actual coordinates. -/
def pullbackSection (s : S.Section) : (pullbackExtension S f).Section :=
  ⟨fun g => ⟨(g,s (f g)),s.rightHom_section (f g)⟩,fun _ => rfl⟩

theorem pullbackSection_one (s : S.Section) (hs : s 1 = 1) :
    pullbackSection S f s 1 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change s (f 1) = 1
    rw [map_one,hs]

/-- Actual pullback extension factors are the precomposition of the original
actual factors. -/
theorem pullback_factor (HS : FixedAction S) (s : S.Section) (hs : s 1 = 1) :
    (factorCocycle (pullbackExtension S f) (pullback_fixed S f HS) (pullbackSection S f s)
      (pullbackSection_one S f s hs)).val =
      (pullbackCocycle f (factorCocycle S HS s hs)).val := by
  funext gh
  rcases gh with ⟨g,h⟩
  change factor (pullbackExtension S f) (pullbackSection S f s) (g,h) =
    factor S s (f g, f h)
  apply factor_unique
  apply Subtype.ext
  apply Prod.ext
  · change g*h = 1*(g*h)
    simp
  · change s (f g) * s (f h) = S.inl (factor S s (f g,f h)) * s (f (g*h))
    rw [map_mul, factor_spec S s (f g) (f h)]

/-- The actual pullback of extension classes agrees with the genuine
Mathlib group-cohomology map. -/
theorem pullback_class_naturality (HS : FixedAction S) :
    extensionClass (pullbackExtension S f) (pullback_fixed S f HS) =
      actualMap f (extensionClass S HS) := by
  let s := normalizedSection S
  have hs : s 1 = 1 := normalizedSection_one S
  rw [section_independence S HS s hs, actualMap_class]
  rw [section_independence (pullbackExtension S f) (pullback_fixed S f HS)
    (pullbackSection S f s) (pullbackSection_one S f s hs)]
  congr 1
  exact pullback_factor S f HS s hs

end PullbackExtension


section CyclicHom

variable {n q : ℕ} [NeZero n] [NeZero q]

private def intMap (n : ℕ) (j : ℤ) : ℤ →+ ZMod n where
  toFun x := (x*j : ℤ)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

/-- Cyclic homomorphism u ↦ t^j for any integer j with n | qj. -/
def cyclicMap (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) : Cyclic q →* Cyclic n :=
  AddMonoidHom.toMultiplicative (ZMod.lift q ⟨intMap n j, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hj⟩)

omit [NeZero n] [NeZero q] in
theorem cyclicMap_generator (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) :
    cyclicMap j hj (generator q) = generator n ^ j := by
  change ZMod.lift q ⟨intMap n j,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hj⟩ (1 : ZMod q) = j • (1 : ZMod n)
  rw [← Int.cast_one, ZMod.lift_coe]
  simp [intMap]

/-- The integer factor qj/n, valid also for negative j. -/
def pullbackExponent (n q : ℕ) (j : ℤ) : ℤ := (q:ℤ)*j/(n:ℤ)

omit [NeZero n] [NeZero q] in
private theorem exponent_identity (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) :
    (n:ℤ) * pullbackExponent n q j = (q:ℤ)*j := by
  unfold pullbackExponent
  rw [mul_comm, Int.ediv_mul_cancel hj]

variable {E : Type} [Group E] (S : GroupExtension N E (Cyclic n))

/-- The generator lift in the actual pullback extension is (u,T^j). -/
def pullbackLift (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (T : E) (hT : S.rightHom T = generator n) :
    pullbackGroup S (cyclicMap j hj) :=
  ⟨(generator q,T^j),by change S.rightHom (T^j) = cyclicMap j hj (generator q)
                        rw [map_zpow,hT,cyclicMap_generator]⟩

omit [NeZero n] [NeZero q] in
theorem pullbackLift_is_lift (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (T : E)
    (hT : S.rightHom T = generator n) :
    (pullbackExtension S (cyclicMap j hj)).rightHom (pullbackLift S j hj T hT) = generator q := rfl

omit [NeZero n] [NeZero q] in
/-- The real power computation in the middle group of the pullback
extension, for arbitrary signed j. -/
theorem pullbackLift_power (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (T : E)
    (hT : S.rightHom T = generator n) (a : N) (ha : T^n = S.inl a) :
    (pullbackLift S j hj T hT)^q =
      (pullbackExtension S (cyclicMap j hj)).inl (a^pullbackExponent n q j) := by
  apply Subtype.ext
  apply Prod.ext
  · change generator q ^ q = 1
    rw [generator_pow_n]
  · change (T^j)^q = S.inl (a^pullbackExponent n q j)
    rw [map_zpow, ← ha]
    rw [← zpow_natCast (T^j), ← zpow_natCast T n, ← zpow_mul, ← zpow_mul,
      exponent_identity j hj, mul_comm j (q:ℤ)]

end CyclicHom

section TrivialQuotient

variable {n : ℕ} [NeZero n]

/-- With the trivial action, every coefficient is invariant. -/
def invariantElem : N →* invariants n N where
  toFun a := ⟨a,fun _ => rfl⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

omit [NeZero n] in
theorem invariantElem_surjective : Function.Surjective (invariantElem (n := n) (N := N)) :=
  fun a => ⟨a,Subtype.ext rfl⟩

/-- The actual norm for the trivial action is the n-th power. -/
theorem trivialNorm (a : N) : normHom (n := n) a = invariantElem (a^n) := by
  apply Subtype.ext
  change (∏ i ∈ Finset.range n, a) = a^n
  simp

/-- The carry hom now has the original whole coefficient group as domain. -/
noncomputable def trivialCarry : N →* Cohomology n N :=
  (carryHom (n := n)).comp invariantElem

theorem trivialCarry_surjective : Function.Surjective (trivialCarry (n := n) (N := N)) :=
  carryHom_surjective.comp invariantElem_surjective

theorem trivialCarry_ker :
    (powMonoidHom n : N →* N).range = (trivialCarry (n := n)).ker := by
  ext a
  change (∃ b : N, b^n = a) ↔ invariantElem (n := n) a ∈ (carryHom (n := n)).ker
  rw [← norm_range_eq_carry_ker]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,trivialNorm b⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,congrArg Subtype.val ((trivialNorm b).symm.trans hb)⟩

/-- M/nM expressed as the quotient by n-th powers in multiplicative notation. -/
abbrev PowerQuotient (n : ℕ) (N : Type) [CommGroup N] :=
  N ⧸ (powMonoidHom n : N →* N).range

/-- The true H² identification with M/nM, obtained from the lift/carry map
rather than an unrelated abstract group isomorphism. -/
noncomputable def trivialQuotientEquiv : PowerQuotient n N ≃* Cohomology n N :=
  QuotientGroup.liftEquiv _ trivialCarry_surjective trivialCarry_ker

theorem trivialQuotientEquiv_apply (a : N) :
    trivialQuotientEquiv (QuotientGroup.mk a : PowerQuotient n N) =
      trivialCarry a := rfl

end TrivialQuotient


section PullbackFormula

variable {n q : ℕ} [NeZero n] [NeZero q]

/-- Formula for the actual Mathlib H² map, on all representatives of M/nM:
in additive notation, a ↦ (qj/n)a. -/
theorem cohomology_pullback_formula (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (a : N) :
    actualMap (cyclicMap j hj) ((trivialCarry (n := n) a).toAdd) =
      (trivialCarry (n := q) (a^pullbackExponent n q j)).toAdd := by
  let c := carryCocycle (invariantElem (n := n) a)
  let S := Twisted.extension c
  let HS := twisted_fixed_action c
  let T := carryLift (invariantElem (n := n) a)
  have hT : S.rightHom T = generator n := carryLift_base _
  have ha : T^n = S.inl a := carryLift_power_n _
  have hc : extensionClass S HS = (trivialCarry (n := n) a).toAdd :=
    extensionClass_twisted c
  rw [← hc, ← pullback_class_naturality S (cyclicMap j hj) HS]
  exact extension_class_from_power _ (pullback_fixed S (cyclicMap j hj) HS)
    (pullbackLift S j hj T hT) (pullbackLift_is_lift S j hj T hT)
    (invariantElem (n := q) (a^pullbackExponent n q j)) (pullbackLift_power S j hj T hT a ha)

/-- The genuine cohomology map, expressed in multiplicative notation. -/
noncomputable def actualMapMul (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) :
    Cohomology n N →* Cohomology q N where
  toFun x := Multiplicative.ofAdd (actualMap (cyclicMap j hj) x.toAdd)
  map_one' := by
    change actualMap (cyclicMap j hj) (0 : H2 (coeff (Cyclic n) N)) = 0
    exact map_zero _
  map_mul' x y := by
    change actualMap (cyclicMap j hj) (x.toAdd+y.toAdd) =
      actualMap (cyclicMap j hj) x.toAdd + actualMap (cyclicMap j hj) y.toAdd
    exact map_add _ _ _

/-- Pullback on the literal coefficient quotients, obtained by conjugating
the actual H² map by the proven H² identifications. -/
noncomputable def quotientPullback (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) :
    PowerQuotient n N →* PowerQuotient q N :=
  (trivialQuotientEquiv (n := q)).symm.toMonoidHom.comp
    ((actualMapMul j hj).comp (trivialQuotientEquiv (n := n)).toMonoidHom)

/-- The requested exact quotient map a+nM ↦ (qj/n)a+qM. -/
theorem quotientPullback_formula (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (a : N) :
    quotientPullback j hj (QuotientGroup.mk a) =
      (QuotientGroup.mk (a^pullbackExponent n q j) : PowerQuotient q N) := by
  apply (trivialQuotientEquiv (n := q)).injective
  change trivialQuotientEquiv
    (trivialQuotientEquiv.symm (actualMapMul j hj (trivialQuotientEquiv (QuotientGroup.mk a)))) =
      trivialQuotientEquiv (QuotientGroup.mk (a^pullbackExponent n q j) : PowerQuotient q N)
  rw [MulEquiv.apply_symm_apply, trivialQuotientEquiv_apply, trivialQuotientEquiv_apply]
  change actualMap (cyclicMap j hj) ((trivialCarry (n := n) a).toAdd) =
    (trivialCarry (n := q) (a^pullbackExponent n q j)).toAdd
  exact cohomology_pullback_formula j hj a

omit [NeZero n] [NeZero q] in
/-- Altering a coefficient class representative by n b alters its image
by the q-th power of b^j, i.e. by qj b in additive notation. -/
theorem representative_change_power (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (a b : N) :
    (a*b^n)^pullbackExponent n q j =
      a^pullbackExponent n q j * (b^j)^q := by
  rw [mul_zpow, ← zpow_natCast b n, ← zpow_mul, ← zpow_natCast (b^j) q, ← zpow_mul,
    exponent_identity j hj, mul_comm (q:ℤ) j]

omit [NeZero n] [NeZero q] in
theorem representative_change_quotient (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (a b : N) :
    (QuotientGroup.mk (a^pullbackExponent n q j) : PowerQuotient q N) =
      QuotientGroup.mk ((a*b^n)^pullbackExponent n q j) := by
  rw [QuotientGroup.eq, representative_change_power j hj]
  refine ⟨b^j, ?_⟩
  change (b^j)^q = (a^pullbackExponent n q j)⁻¹ *
    (a^pullbackExponent n q j * (b^j)^q)
  simp

omit [NeZero n] [NeZero q] in
theorem shift_valid (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) :
    (n:ℤ) ∣ (q:ℤ)*(j+(n:ℤ)) := by
  rw [mul_add]
  exact dvd_add hj (dvd_mul_left _ _)

omit [NeZero n] in
/-- Replacing exponent j by j+n does not change the underlying homomorphism. -/
theorem cyclicMap_shift (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) :
    cyclicMap (j+(n:ℤ)) (shift_valid j hj) = cyclicMap j hj := by
  apply MonoidHom.ext
  intro g
  rw [← generator_pow_exponent g, map_pow,map_pow,cyclicMap_generator,cyclicMap_generator,
    zpow_add,zpow_natCast,generator_pow_n,mul_one]

omit [NeZero q] in
/-- The explicit integer qj/n increases by q under j↦j+n. -/
theorem pullbackExponent_shift (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) :
    pullbackExponent n q (j+(n:ℤ)) = pullbackExponent n q j + q := by
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply mul_left_cancel₀ hn
  rw [exponent_identity _ (shift_valid j hj)]
  simp only [mul_add, exponent_identity j hj]
  rw [mul_comm (q:ℤ) (n:ℤ)]

omit [NeZero q] in
/-- The concrete quotient representative changes by a q-th power under
j↦j+n, so it is independent of the representative of the exponent. -/
theorem exponent_change_quotient (j : ℤ) (hj : (n:ℤ) ∣ (q:ℤ)*j) (a : N) :
    (QuotientGroup.mk (a^pullbackExponent n q j) : PowerQuotient q N) =
      QuotientGroup.mk (a^pullbackExponent n q (j+(n:ℤ))) := by
  rw [pullbackExponent_shift j hj, zpow_add, zpow_natCast, QuotientGroup.eq]
  refine ⟨a, ?_⟩
  change a^q = (a^pullbackExponent n q j)⁻¹ * (a^pullbackExponent n q j*a^q)
  simp

end PullbackFormula

end MathLibrary.HomologicalAlgebra.CyclicExtensionPullback
