import MathLibrary.ClassicalNumberTheory.MinpolyEulerCoefficientFibers
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exercise42.2 support only (part 1/3): actual cubic projective quotient and native norm/minpoly common-value fibers. Count no original object until all three parts independently validated. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial IntermediateField
open scoped BigOperators IntermediateField
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual roots of x³=a in the whole field.
Math Workspace anchor: h-de55d5abb1946f23 -/
def extensionCubicRoots (K : Type*) [Field K] [Fintype K] [DecidableEq K] (a : K) : Finset K :=
  (Finset.univ : Finset K).filter (fun x => x^3=a)

/-- The genuinely counted affine pairs of the original cubic equation.
Math Workspace anchor: h-de55d5abb1946f23 -/
def extensionCubicAffine (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : Finset (K × K) :=
  (Finset.univ : Finset (K × K)).filter (fun v => v.1^3+v.2^3=t)

/-- Each actual fiber of the first cubed coordinate is precisely the
product of the genuine cube root sets of u and t−u.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_affine_fiber (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t u : K) :
    (extensionCubicAffine K t).filter (fun v => v.1^3=u)=
      (extensionCubicRoots K u) ×ˢ (extensionCubicRoots K (t-u)) := by
  ext1 v
  simp only [extensionCubicAffine,extensionCubicRoots,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_product]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx, by rw [←hx,←h]; ring⟩
  · rintro ⟨hx,hy⟩
    exact ⟨by rw [hx,hy]; ring,hx⟩

/-- The exact full affine cardinal equals the convolution of the real
root cardinalities, not just a bound or a character surrogate.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_affine_fibers (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    (extensionCubicAffine K t).card =
      ∑ u : K, (extensionCubicRoots K u).card*(extensionCubicRoots K (t-u)).card := by
  calc
    _ = ∑ u : K, ((extensionCubicAffine K t).filter (fun v => v.1^3=u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp only [extensionCubic_affine_fiber,Finset.card_product]

/-- A genuine nonzero homogeneous representative of the original cubic Fermat curve.
Math Workspace anchor: h-de55d5abb1946f23 -/
abbrev ExtensionCubicRep (K : Type*) [Field K] (t : K) :=
  {v : K × K × K //
    v≠(0,0,0) ∧ v.1^3+v.2.1^3=t*v.2.2^3}

/-- The two actual canonical charts: z=1 affine pairs and z=0,y=1
actual cube roots of negative one.
Math Workspace anchor: h-de55d5abb1946f23 -/
abbrev ExtensionCubicChart (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :=
  (extensionCubicAffine K t) ⊕ (extensionCubicRoots K (-1))

/-- Scalar multiplication of homogeneous triples, coordinate by coordinate.
Math Workspace anchor: h-de55d5abb1946f23 -/
def extensionCubicScale {K : Type*} [Field K] (c : K) (v : K × K × K) :=
  (c*v.1,c*v.2.1,c*v.2.2)

/-- Actual composition and identity of homogeneous scaling.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_scale_comp {K : Type*} [Field K] (c d : K) (v : K × K × K) :
    extensionCubicScale c (extensionCubicScale d v)=extensionCubicScale (c*d) v := by
  simp only [extensionCubicScale,mul_assoc]

/-- Actual identity scaling on homogeneous triples.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_scale_one {K : Type*} [Field K] (v : K × K × K) :
    extensionCubicScale 1 v=v := by
  cases v with
  | mk a yz =>
    cases yz
    simp [extensionCubicScale]

/-- When the actual homogeneous representative has z=0, its y coordinate
cannot vanish, or the cubic Fermat curve equation would force the zero triple.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_y_nonzero {K : Type*} [Field K] {t : K}
    (v : ExtensionCubicRep K t) (hz : v.val.2.2=0) : v.val.2.1≠0 := by
  intro hy
  have hx2 : v.val.1^3=0 := by simpa [hz,hy] using v.property.2
  have hx : v.val.1=0 := eq_zero_of_pow_eq_zero hx2
  exact v.property.1 (Prod.ext hx (Prod.ext hy hz))

/-- The actual inclusion of both normalized charts as nonzero
homogeneous representatives of the original equation.
Math Workspace anchor: h-de55d5abb1946f23 -/
def extensionCubicChartRep (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    ExtensionCubicChart K t → ExtensionCubicRep K t
  | Sum.inl v =>
    ⟨(v.val.1,v.val.2,1),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : K × K × K => q.2.2) h)
      · have he := (Finset.mem_filter.mp v.property).2
        change v.val.1^3+v.val.2^3=t at he
        simpa using he⟩
  | Sum.inr x =>
    ⟨(x.val,1,0),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : K × K × K => q.2.1) h)
      · have he := (Finset.mem_filter.mp x.property).2
        change x.val^3=(-1:K) at he
        simp [he]⟩

/-- Actual normalization by z in the affine chart or by the nonzero y
in the infinity chart; the normalized coordinates satisfy the true equations.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicNormalize (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (v : ExtensionCubicRep K t) : ExtensionCubicChart K t :=
  if hz : v.val.2.2≠0 then
    Sum.inl ⟨(v.val.1/v.val.2.2,v.val.2.1/v.val.2.2),by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (v.val.1/v.val.2.2)^3+(v.val.2.1/v.val.2.2)^3=t
      rw [div_pow,div_pow,←add_div,v.property.2]
      exact mul_div_cancel_right₀ t (pow_ne_zero _ hz)⟩
  else
    Sum.inr ⟨v.val.1/v.val.2.1,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
      have hy := extensionCubic_y_nonzero v hz0
      have hs : v.val.1^3+v.val.2.1^3=0 := by simpa [hz0] using v.property.2
      change (v.val.1/v.val.2.1)^3= -1
      rw [div_pow,eq_neg_of_add_eq_zero_left hs,neg_div,div_self (pow_ne_zero _ hy)]⟩

/-- Every actual homogeneous representative is a nonzero scalar
multiple of its normalized chart representative.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_normalize_scale (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (v : ExtensionCubicRep K t) :
    ∃ c : K, c≠0 ∧
      v.val=extensionCubicScale c (extensionCubicChartRep K t (extensionCubicNormalize K t v)).val := by
  by_cases hz : v.val.2.2≠0
  · refine ⟨v.val.2.2,hz,?_⟩
    rw [extensionCubicNormalize,dif_pos hz]
    change v.val=(v.val.2.2*(v.val.1/v.val.2.2),v.val.2.2*(v.val.2.1/v.val.2.2),v.val.2.2*1)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hz])
    · apply Prod.ext
      · change v.val.2.1=v.val.2.2*(v.val.2.1/v.val.2.2)
        rw [mul_comm,div_mul_cancel₀ _ hz]
      · simp
  · have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
    have hy := extensionCubic_y_nonzero v hz0
    refine ⟨v.val.2.1,hy,?_⟩
    rw [extensionCubicNormalize,dif_neg hz]
    change v.val=(v.val.2.1*(v.val.1/v.val.2.1),v.val.2.1*1,v.val.2.1*0)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hy])
    · apply Prod.ext
      · simp
      · simp [hz0]

/-- Distinct actual canonical chart representatives cannot be related
by nonzero scaling; z and y normalize the scale uniquely.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_chart_unique (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (a b : ExtensionCubicChart K t) (c : K) (hc : c≠0)
    (h : (extensionCubicChartRep K t b).val=extensionCubicScale c (extensionCubicChartRep K t a).val) :
    a=b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hz : (1:K)=c*1 :=
        congrArg (fun v : K × K × K => v.2.2) h
      have h1 : c=1 := by simpa using hz.symm
      subst c
      have hx : b.val.1=1*a.val.1 :=
        congrArg (fun v : K × K × K => v.1) h
      have hy : b.val.2=1*a.val.2 :=
        congrArg (fun v : K × K × K => v.2.1) h
      rw [one_mul] at hx hy
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hx.symm hy.symm))
    | inr b =>
      have hz : (0:K)=c*1 :=
        congrArg (fun v : K × K × K => v.2.2) h
      exact (hc (by simpa using hz.symm)).elim
  | inr a =>
    cases b with
    | inl b =>
      have hz : (1:K)=c*0 :=
        congrArg (fun v : K × K × K => v.2.2) h
      simp at hz
    | inr b =>
      have hy : (1:K)=c*1 :=
        congrArg (fun v : K × K × K => v.2.1) h
      have h1 : c=1 := by simpa using hy.symm
      subst c
      have hx : b.val=1*a.val :=
        congrArg (fun v : K × K × K => v.1) h
      rw [one_mul] at hx
      exact congrArg Sum.inr (Subtype.ext hx.symm)

/-- The normalization kernel is exactly the original scalar equivalence,
not a different quotient or a merely numerical count.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_normalization_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (a b : ExtensionCubicRep K t) :
    extensionCubicNormalize K t a=extensionCubicNormalize K t b ↔
      ∃ c : K, c≠0 ∧ b.val=extensionCubicScale c a.val := by
  obtain ⟨c,hc,ha⟩ := extensionCubic_normalize_scale K t a
  obtain ⟨d,hd,hb⟩ := extensionCubic_normalize_scale K t b
  constructor
  · intro h
    refine ⟨d*c⁻¹,mul_ne_zero hd (inv_ne_zero hc),?_⟩
    calc
      b.val = extensionCubicScale d (extensionCubicChartRep K t (extensionCubicNormalize K t b)).val := hb
      _ = extensionCubicScale (d*c⁻¹) a.val := by
        rw [←h,ha,extensionCubic_scale_comp,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  · rintro ⟨k,hk,h⟩
    apply extensionCubic_chart_unique K t _ _ (d⁻¹*(k*c)) (mul_ne_zero (inv_ne_zero hd) (mul_ne_zero hk hc))
    calc
      _ = extensionCubicScale d⁻¹ b.val := by
        rw [hb,extensionCubic_scale_comp,inv_mul_cancel₀ hd,extensionCubic_scale_one]
      _ = _ := by simp only [h,ha,extensionCubic_scale_comp]

/-- Actual projective points: equivalence classes of the nonzero triples
by the proved-equal original nonzero-scalar relation.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def ExtensionCubicProjective (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :=
  Quotient (Setoid.ker (extensionCubicNormalize K t))

/-- The actual projective quotient is equivalent to the disjoint union
of the affine and infinity chart subtypes, with exact inverse.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicProjectiveEquiv (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    ExtensionCubicProjective K t ≃ ExtensionCubicChart K t where
  toFun := Quotient.lift (extensionCubicNormalize K t) (fun _ _ h => h)
  invFun := fun c => Quotient.mk _ (extensionCubicChartRep K t c)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact (extensionCubic_normalization_iff K t _ _).mpr (extensionCubic_normalize_scale K t v)
  right_inv := by
    intro c
    obtain ⟨k,hk,h⟩ := extensionCubic_normalize_scale K t (extensionCubicChartRep K t c)
    exact extensionCubic_chart_unique K t _ _ k hk h

/-- The actual finite cardinal of the true projective quotient, with
the Fintype obtained from the exact chart equivalence.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicProjectiveCard (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : ℕ :=
  @Fintype.card _ (Fintype.ofEquiv (ExtensionCubicChart K t) (extensionCubicProjectiveEquiv K t).symm)

/-- Exact cardinal addition of the disjoint actual charts.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_projective_chart_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    extensionCubicProjectiveCard K t=(extensionCubicAffine K t).card+(extensionCubicRoots K (-1)).card := by
  letI := Fintype.ofEquiv (ExtensionCubicChart K t) (extensionCubicProjectiveEquiv K t).symm
  change Fintype.card (ExtensionCubicProjective K t)=_
  rw [Fintype.card_congr (extensionCubicProjectiveEquiv K t),Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]

/-- The native norm-unit homomorphism maps an extension unit generator to
an actual base unit generator, so the base norm-square criterion exactly
recognizes the nonzero cube subgroup (not an inferred empirical label).
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_isCube_iff_norm_sq (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 7) K]
    (x : K) (hx : x≠0) : (∃ y : K,y^3=x) ↔ (Algebra.norm (ZMod 7) x)^2=1 := by
  classical
  constructor
  · rintro ⟨y,rfl⟩
    have hy : y≠0 := by intro h; simp [h] at hx
    have hz : Algebra.norm (ZMod 7) y≠0 := Algebra.norm_ne_zero_iff.mpr hy
    rw [map_pow,←pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hz
  · intro h
    let N : Kˣ →* (ZMod 7)ˣ := Units.map (Algebra.norm (ZMod 7) (S:=K))
    let u : Kˣ := Units.mk0 x hx
    obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=Kˣ)
    have hN : ∀ v : (ZMod 7)ˣ,v ∈ Submonoid.powers (N g) := by
      intro v
      obtain ⟨w,hw⟩ := FiniteField.unitsMap_norm_surjective (ZMod 7) K v
      obtain ⟨j,hj⟩ := hg w
      change g^j=w at hj
      refine ⟨j,?_⟩
      change (N g)^j=v
      rw [←map_pow,hj]
      exact hw
    have hord : orderOf (N g)=6 := by
      simpa only [Nat.card_eq_fintype_card,ZMod.card_units] using
        (orderOf_eq_card_of_forall_mem_powers hN)
    obtain ⟨j,hj⟩ := hg u
    change g^j=u at hj
    have hu : (N u)^2=1 := by
      apply Units.ext
      change (Algebra.norm (ZMod 7) x)^2=1
      exact h
    have hv : (N g)^(j*2)=1 := by rw [pow_mul,←map_pow,hj]; exact hu
    have hd := orderOf_dvd_of_pow_eq_one hv
    rw [hord] at hd
    obtain ⟨l,hl⟩ := hd
    have hj3 : j=l*3 := by omega
    refine ⟨(↑(g^l):K),?_⟩
    have hEq : (g^l)^3=u := by rw [←pow_mul,←hj3,hj]
    simpa only [Units.val_pow_eq_pow_val] using congrArg (fun w : Kˣ => (w:K)) hEq

/-- Embedded 2 is a genuine primitive third root of unity. The native
nthRoots theorem supplies exactly three distinct roots for each nonzero cube.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_root_count (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 7) K] (a : K) :
    (extensionCubicRoots K a).card =
      if a=0 then 1 else if (Algebra.norm (ZMod 7) a)^2=1 then 3 else 0 := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbase : IsPrimitiveRoot (2:ZMod 7) 3 := IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_prime (by decide) (by decide))
  have hz : IsPrimitiveRoot (algebraMap (ZMod 7) K 2) 3 :=
    hbase.map_of_injective (algebraMap (ZMod 7) K).injective
  by_cases ha : a=0
  · subst a
    have he : extensionCubicRoots K 0={0} := by
      ext x
      simp only [extensionCubicRoots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨eq_zero_of_pow_eq_zero,fun h => by simp [h]⟩
    simp [he]
  · have he : extensionCubicRoots K a=(Polynomial.nthRoots 3 a).toFinset := by
      ext x
      simp only [extensionCubicRoots,Finset.mem_filter,Finset.mem_univ,true_and,
        Multiset.mem_toFinset,Polynomial.mem_nthRoots (by decide : 0<(3:ℕ))]
    rw [he,Multiset.toFinset_card_of_nodup (hz.nthRoots_nodup ha),hz.card_nthRoots a,if_neg ha,
      extensionCubic_isCube_iff_norm_sq K a ha]
    by_cases hN : (Algebra.norm (ZMod 7) a)^2=1
    · simp only [if_pos hN]
    · simp only [if_neg hN]

/-- Refined prior native minpoly-norm coefficient argument, without the
additive character: exact norm on the actual finite extension field.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_norm_minpoly (n : ℕ) (hn : n≠0) (x : GaloisField 7 n) :
    let P := minpoly (ZMod 7) x
    Algebra.norm (ZMod 7) x = ((-1)^P.natDegree*P.coeff 0)^(n/P.natDegree) := by
  have hi : IsIntegral (ZMod 7) x := IsIntegral.of_finite _ _
  let P := minpoly (ZMod 7) x
  let r := Module.finrank (ZMod 7)⟮x⟯ (GaloisField 7 n)
  have hd : 0<P.natDegree := (minpoly.irreducible hi).natDegree_pos
  have hmul : P.natDegree*r=n := hdLift_minpoly_degree 7 n hn x
  have hr : n/P.natDegree=r := calc
    _ = (P.natDegree*r)/P.natDegree := congrArg (fun k : ℕ => k/P.natDegree) hmul.symm
    _ = _ := Nat.mul_div_cancel_left r hd
  change Algebra.norm (ZMod 7) x = ((-1)^P.natDegree*P.coeff 0)^(n/P.natDegree)
  rw [hr,Algebra.norm_eq_norm_adjoin (ZMod 7) x]
  have hb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (IntermediateField.adjoin.powerBasis hi)
  simpa only [IntermediateField.adjoin.powerBasis_gen,IntermediateField.adjoin.powerBasis_dim,
    IntermediateField.minpoly_gen] using congrArg (fun z : ZMod 7 => z^r) hb

/-- After shifting by the base value, the norm of x−t has the same degree
and the genuine translated minimal-polynomial constant term P(t). Its
square is the norm-square of t−x, because the norm of −1 has square one.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_shift_norm_sq (n : ℕ) (hn : n≠0) (t : ZMod 7) (x : GaloisField 7 n) :
    let P := minpoly (ZMod 7) x
    (Algebra.norm (ZMod 7) (algebraMap (ZMod 7) (GaloisField 7 n) t-x))^2 =
      (P.eval t)^(2*(n/P.natDegree)) := by
  let P := minpoly (ZMod 7) x
  let y := x-algebraMap (ZMod 7) (GaloisField 7 n) t
  have hm : minpoly (ZMod 7) y=P.comp (X+C t) := minpoly.sub_algebraMap x t
  have hd : (minpoly (ZMod 7) y).natDegree=P.natDegree := by
    rw [hm,natDegree_comp,natDegree_X_add_C,mul_one]
  have hc : (minpoly (ZMod 7) y).coeff 0=P.eval t := by
    rw [hm,coeff_zero_eq_eval_zero,eval_comp]
    simp
  have hy := extensionCubic_norm_minpoly n hn y
  change Algebra.norm (ZMod 7) y=((-1)^(minpoly (ZMod 7) y).natDegree*
    (minpoly (ZMod 7) y).coeff 0)^(n/(minpoly (ZMod 7) y).natDegree) at hy
  rw [hd,hc] at hy
  have hs : algebraMap (ZMod 7) (GaloisField 7 n) t-x=(-1)*y := by dsimp [y]; ring
  change (Algebra.norm (ZMod 7) (algebraMap (ZMod 7) (GaloisField 7 n) t-x))^2=
    (P.eval t)^(2*(n/P.natDegree))
  have hsN : (Algebra.norm (ZMod 7) (-1:GaloisField 7 n))^2=1 := by
    rw [←map_pow]
    simp
  have hsign : ((-1:ZMod 7)^P.natDegree)^2=1 := by
    rw [←pow_mul,Nat.mul_comm P.natDegree 2,pow_mul]
    simp
  have hsignR : (((-1:ZMod 7)^P.natDegree)^(n/P.natDegree))^2=1 := by
    rw [←pow_mul,Nat.mul_comm (n/P.natDegree) 2,pow_mul,hsign,one_pow]
  rw [hs,map_mul,mul_pow,hsN,one_mul,hy,mul_pow,mul_pow,hsignR,one_mul,←pow_mul,
    Nat.mul_comm (n/P.natDegree) 2]

/-- The actual common nonzero cube-value set in the native extension.
The equivalent norm-square test excludes zero and t automatically.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicGoodValues (n : ℕ) [Fintype (GaloisField 7 n)] (t : ZMod 7) :
    Finset (GaloisField 7 n) := by
  classical
  exact Finset.univ.filter (fun x => (Algebra.norm (ZMod 7) x)^2=1 ∧
    (Algebra.norm (ZMod 7) (algebraMap (ZMod 7) (GaloisField 7 n) t-x))^2=1)

/-- Actual native irreducible minimal polynomials in the nonzero element
image, with both norm conditions expressed in true coefficients.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicGoodPolys (n : ℕ) [Fintype (GaloisField 7 n)] (t : ZMod 7) :
    Finset (Polynomial (ZMod 7)) := by
  classical
  exact (hdLiftMinpolys 7 n).filter (fun P =>
    (((-1)^P.natDegree*P.coeff 0)^(n/P.natDegree))^2=1 ∧
    (P.eval t)^(2*(n/P.natDegree))=1)

/-- Pointwise exact translation of both native norm tests to the actual
minimal polynomial. No abstract count or implicit lifting assumption.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_value_poly_iff (n : ℕ) (hn : n≠0) (t : ZMod 7)
    (x : GaloisField 7 n) :
    ((Algebra.norm (ZMod 7) x)^2=1 ∧
      (Algebra.norm (ZMod 7) (algebraMap (ZMod 7) (GaloisField 7 n) t-x))^2=1) ↔
    (let P := minpoly (ZMod 7) x;
      (((-1)^P.natDegree*P.coeff 0)^(n/P.natDegree))^2=1 ∧
      (P.eval t)^(2*(n/P.natDegree))=1) := by
  dsimp only
  rw [extensionCubic_norm_minpoly n hn x,extensionCubic_shift_norm_sq n hn t x]

/-- The exact common-cube cardinal is a sum of real irreducible minimal
polynomial degrees, by the already verified native minpoly fiber theorem.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_goodValues_card (n : ℕ) [Fintype (GaloisField 7 n)] (hn : n≠0)
    (t : ZMod 7) : (extensionCubicGoodValues n t).card=
      ∑ P ∈ extensionCubicGoodPolys n t,P.natDegree := by
  classical
  have hmap : ∀ x ∈ extensionCubicGoodValues n t,
      minpoly (ZMod 7) x ∈ extensionCubicGoodPolys n t := by
    intro x hx
    have hN := (Finset.mem_filter.mp hx).2
    have hx0 : x≠0 := by intro h; subst x; simp at hN
    apply Finset.mem_filter.mpr
    refine ⟨?_,(extensionCubic_value_poly_iff n hn t x).mp hN⟩
    unfold hdLiftMinpolys hdLiftNonzero
    exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hx0,Finset.mem_univ _⟩,rfl⟩
  calc
    _ = ∑ P ∈ extensionCubicGoodPolys n t,
          ((extensionCubicGoodValues n t).filter (fun x => minpoly (ZMod 7) x=P)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = _ := by
      apply Finset.sum_congr rfl
      intro P hp
      have hp' := Finset.mem_filter.mp hp
      have he : (extensionCubicGoodValues n t).filter (fun x => minpoly (ZMod 7) x=P)=
          hdLiftFiber 7 n P := by
        ext x
        simp only [extensionCubicGoodValues,hdLiftFiber,hdLiftNonzero,Finset.mem_filter,
          Finset.mem_univ,true_and,Finset.mem_erase,and_true]
        constructor
        · rintro ⟨hN,hP⟩
          have hx0 : x≠0 := by intro h; subst x; simp at hN
          exact ⟨hx0,hP⟩
        · rintro ⟨_,hP⟩
          refine ⟨(extensionCubic_value_poly_iff n hn t x).mpr ?_,hP⟩
          simpa only [hP] using hp'.2
      rw [he,hdLiftFiber_card 7 n hn P hp'.1]


#check extensionCubicRoots
#print axioms extensionCubicRoots
#check extensionCubicAffine
#print axioms extensionCubicAffine
#check extensionCubic_affine_fiber
#print axioms extensionCubic_affine_fiber
#check extensionCubic_affine_fibers
#print axioms extensionCubic_affine_fibers
#check ExtensionCubicRep
#print axioms ExtensionCubicRep
#check ExtensionCubicChart
#print axioms ExtensionCubicChart
#check extensionCubicScale
#print axioms extensionCubicScale
#check extensionCubic_scale_comp
#print axioms extensionCubic_scale_comp
#check extensionCubic_scale_one
#print axioms extensionCubic_scale_one
#check extensionCubic_y_nonzero
#print axioms extensionCubic_y_nonzero
#check extensionCubicChartRep
#print axioms extensionCubicChartRep
#check extensionCubicNormalize
#print axioms extensionCubicNormalize
#check extensionCubic_normalize_scale
#print axioms extensionCubic_normalize_scale
#check extensionCubic_chart_unique
#print axioms extensionCubic_chart_unique
#check extensionCubic_normalization_iff
#print axioms extensionCubic_normalization_iff
#check ExtensionCubicProjective
#print axioms ExtensionCubicProjective
#check extensionCubicProjectiveEquiv
#print axioms extensionCubicProjectiveEquiv
#check extensionCubicProjectiveCard
#print axioms extensionCubicProjectiveCard
#check extensionCubic_projective_chart_count
#print axioms extensionCubic_projective_chart_count
#check extensionCubic_isCube_iff_norm_sq
#print axioms extensionCubic_isCube_iff_norm_sq
#check extensionCubic_root_count
#print axioms extensionCubic_root_count
#check extensionCubic_norm_minpoly
#print axioms extensionCubic_norm_minpoly
#check extensionCubic_shift_norm_sq
#print axioms extensionCubic_shift_norm_sq
#check extensionCubicGoodValues
#print axioms extensionCubicGoodValues
#check extensionCubicGoodPolys
#print axioms extensionCubicGoodPolys
#check extensionCubic_value_poly_iff
#print axioms extensionCubic_value_poly_iff
#check extensionCubic_goodValues_card
#print axioms extensionCubic_goodValues_card

end MathLibrary.ClassicalNumberTheory
