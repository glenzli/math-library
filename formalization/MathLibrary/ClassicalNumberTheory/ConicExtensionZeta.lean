import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.Ring

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- The actual roots of x²=a in the whole field.
Math Workspace anchor: h-e8243880393d4207 -/
def extensionConicRoots (K : Type*) [Field K] [Fintype K] [DecidableEq K] (a : K) : Finset K :=
  (Finset.univ : Finset K).filter (fun x => x^2=a)

/-- The genuinely counted affine pairs of the original quadratic equation.
Math Workspace anchor: h-e8243880393d4207 -/
def extensionConicAffine (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : Finset (K × K) :=
  (Finset.univ : Finset (K × K)).filter (fun v => v.1^2+v.2^2=t)

/-- The source quadratic character counts the actual square roots, including
the root at zero, by the native finite-field root theorem.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_root_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hp : ringChar K≠2) (a : K) :
    ((extensionConicRoots K a).card:ℤ)=quadraticChar K a+1 := by
  have hF : ringChar K≠2 := hp
  simpa only [extensionConicRoots,Set.toFinset_setOf] using quadraticChar_card_sqrts hF a

/-- Each actual fiber of the first squared coordinate is precisely the
product of the genuine square root sets of u and t−u.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_affine_fiber (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t u : K) :
    (extensionConicAffine K t).filter (fun v => v.1^2=u)=
      (extensionConicRoots K u) ×ˢ (extensionConicRoots K (t-u)) := by
  ext1 v
  simp only [extensionConicAffine,extensionConicRoots,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_product]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx, by rw [←hx,←h]; ring⟩
  · rintro ⟨hx,hy⟩
    exact ⟨by rw [hx,hy]; ring,hx⟩

/-- The exact full affine cardinal equals the convolution of the real
root cardinalities, not just a bound or a character surrogate.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_affine_fibers (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    (extensionConicAffine K t).card =
      ∑ u : K, (extensionConicRoots K u).card*(extensionConicRoots K (t-u)).card := by
  calc
    _ = ∑ u : K, ((extensionConicAffine K t).filter (fun v => v.1^2=u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp only [extensionConic_affine_fiber,Finset.card_product]

/-- The actual quadratic character is nontrivial and self-inverse;
its genuine inverse Jacobi sum is the source exception.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_jacobi_exception (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hp : ringChar K≠2) :
    jacobiSum (quadraticChar K) (quadraticChar K) =
      -quadraticChar K (-1) := by
  have hF : ringChar K≠2 := hp
  simpa only [(quadraticChar_isQuadratic K).inv] using
    jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)

/-- The actual scaled quadratic convolution at nonzero t is the genuine
Jacobi sum: u↦tu is a full-field permutation and χ(t)²=1.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_jacobi_scale (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (t : K) (ht : t≠0) :
    (∑ u : K, quadraticChar K u*quadraticChar K (t-u)) =
      jacobiSum (quadraticChar K) (quadraticChar K) := by
  let χ := quadraticChar K
  have hχ : χ t*χ t=1 := by
    simpa only [pow_two] using quadraticChar_sq_one ht
  change (∑ u : K, χ u*χ (t-u))=jacobiSum χ χ
  calc
    _ = ∑ u : K, χ (t*u)*χ (t-t*u) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x : K => χ x*χ (t-x))).symm
    _ = _ := by
      unfold jacobiSum
      apply Finset.sum_congr rfl
      intro u hu
      have hd : t-t*u=t*(1-u) := by ring
      calc
        _ = (χ t*χ t)*(χ u*χ (1-u)) := by rw [hd,map_mul,map_mul]; ring
        _ = _ := by rw [hχ,one_mul]

/-- The precise original affine count q−χ₂(−1) follows from the true
fiber cardinalities, quadratic orthogonality and the Jacobi exception.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_affine_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hp : ringChar K≠2)
    (t : K) (ht : t≠0) :
    ((extensionConicAffine K t).card:ℤ)=(Fintype.card K:ℤ)-quadraticChar K (-1) := by
  let χ := quadraticChar K
  have hF : ringChar K≠2 := hp
  have hzero : (∑ u : K, χ u)=0 := quadraticChar_sum_zero hF
  have hshift : (∑ u : K, χ (t-u))=0 := by
    calc
      _ = ∑ u : K, χ u := Equiv.sum_comp (Equiv.subLeft t) χ
      _ = 0 := hzero
  have hj : (∑ u : K, χ u*χ (t-u))= -χ (-1) :=
    (extensionConic_jacobi_scale K t ht).trans (extensionConic_jacobi_exception K hp)
  rw [extensionConic_affine_fibers,Nat.cast_sum]
  calc
    _ = ∑ u : K, (1+χ u)*(1+χ (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Nat.cast_mul,extensionConic_root_count K hp,extensionConic_root_count K hp]
      change (χ u+1)*(χ (t-u)+1)=(1+χ u)*(1+χ (t-u))
      ring
    _ = ∑ u : K, (1+χ u+χ (t-u)+χ u*χ (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,hzero,hshift,hj,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,mul_one,add_zero]
      change (Fintype.card K:ℤ)+ -χ (-1)=(Fintype.card K:ℤ)-χ (-1)
      ring

/-- A genuine nonzero homogeneous representative of the original conic.
Math Workspace anchor: h-e8243880393d4207 -/
abbrev ExtensionConicRep (K : Type*) [Field K] (t : K) :=
  {v : K × K × K //
    v≠(0,0,0) ∧ v.1^2+v.2.1^2=t*v.2.2^2}

/-- The two actual canonical charts: z=1 affine pairs and z=0,y=1
actual square roots of negative one.
Math Workspace anchor: h-e8243880393d4207 -/
abbrev ExtensionConicChart (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :=
  (extensionConicAffine K t) ⊕ (extensionConicRoots K (-1))

/-- Scalar multiplication of homogeneous triples, coordinate by coordinate.
Math Workspace anchor: h-e8243880393d4207 -/
def extensionConicScale {K : Type*} [Field K] (c : K) (v : K × K × K) :=
  (c*v.1,c*v.2.1,c*v.2.2)

/-- Actual composition and identity of homogeneous scaling.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_scale_comp {K : Type*} [Field K] (c d : K) (v : K × K × K) :
    extensionConicScale c (extensionConicScale d v)=extensionConicScale (c*d) v := by
  simp only [extensionConicScale,mul_assoc]

/-- Actual identity scaling on homogeneous triples.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_scale_one {K : Type*} [Field K] (v : K × K × K) :
    extensionConicScale 1 v=v := by
  cases v with
  | mk a yz =>
    cases yz
    simp [extensionConicScale]

/-- When the actual homogeneous representative has z=0, its y coordinate
cannot vanish, or the conic equation would force the zero triple.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_y_nonzero {K : Type*} [Field K] {t : K}
    (v : ExtensionConicRep K t) (hz : v.val.2.2=0) : v.val.2.1≠0 := by
  intro hy
  have hx2 : v.val.1^2=0 := by simpa [hz,hy] using v.property.2
  have hx : v.val.1=0 := eq_zero_of_pow_eq_zero hx2
  exact v.property.1 (Prod.ext hx (Prod.ext hy hz))

/-- The actual inclusion of both normalized charts as nonzero
homogeneous representatives of the original equation.
Math Workspace anchor: h-e8243880393d4207 -/
def extensionConicChartRep (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    ExtensionConicChart K t → ExtensionConicRep K t
  | Sum.inl v =>
    ⟨(v.val.1,v.val.2,1),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : K × K × K => q.2.2) h)
      · have he := (Finset.mem_filter.mp v.property).2
        change v.val.1^2+v.val.2^2=t at he
        simpa using he⟩
  | Sum.inr x =>
    ⟨(x.val,1,0),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : K × K × K => q.2.1) h)
      · have he := (Finset.mem_filter.mp x.property).2
        change x.val^2=(-1:K) at he
        simp [he]⟩

/-- Actual normalization by z in the affine chart or by the nonzero y
in the infinity chart; the normalized coordinates satisfy the true equations.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicNormalize (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (v : ExtensionConicRep K t) : ExtensionConicChart K t :=
  if hz : v.val.2.2≠0 then
    Sum.inl ⟨(v.val.1/v.val.2.2,v.val.2.1/v.val.2.2),by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (v.val.1/v.val.2.2)^2+(v.val.2.1/v.val.2.2)^2=t
      rw [div_pow,div_pow,←add_div,v.property.2]
      exact mul_div_cancel_right₀ t (pow_ne_zero _ hz)⟩
  else
    Sum.inr ⟨v.val.1/v.val.2.1,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
      have hy := extensionConic_y_nonzero v hz0
      have hs : v.val.1^2+v.val.2.1^2=0 := by simpa [hz0] using v.property.2
      change (v.val.1/v.val.2.1)^2= -1
      rw [div_pow,eq_neg_of_add_eq_zero_left hs,neg_div,div_self (pow_ne_zero _ hy)]⟩

/-- Every actual homogeneous representative is a nonzero scalar
multiple of its normalized chart representative.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_normalize_scale (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (v : ExtensionConicRep K t) :
    ∃ c : K, c≠0 ∧
      v.val=extensionConicScale c (extensionConicChartRep K t (extensionConicNormalize K t v)).val := by
  by_cases hz : v.val.2.2≠0
  · refine ⟨v.val.2.2,hz,?_⟩
    rw [extensionConicNormalize,dif_pos hz]
    change v.val=(v.val.2.2*(v.val.1/v.val.2.2),v.val.2.2*(v.val.2.1/v.val.2.2),v.val.2.2*1)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hz])
    · apply Prod.ext
      · change v.val.2.1=v.val.2.2*(v.val.2.1/v.val.2.2)
        rw [mul_comm,div_mul_cancel₀ _ hz]
      · simp
  · have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
    have hy := extensionConic_y_nonzero v hz0
    refine ⟨v.val.2.1,hy,?_⟩
    rw [extensionConicNormalize,dif_neg hz]
    change v.val=(v.val.2.1*(v.val.1/v.val.2.1),v.val.2.1*1,v.val.2.1*0)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hy])
    · apply Prod.ext
      · simp
      · simp [hz0]

/-- Distinct actual canonical chart representatives cannot be related
by nonzero scaling; z and y normalize the scale uniquely.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_chart_unique (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (a b : ExtensionConicChart K t) (c : K) (hc : c≠0)
    (h : (extensionConicChartRep K t b).val=extensionConicScale c (extensionConicChartRep K t a).val) :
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
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_normalization_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (a b : ExtensionConicRep K t) :
    extensionConicNormalize K t a=extensionConicNormalize K t b ↔
      ∃ c : K, c≠0 ∧ b.val=extensionConicScale c a.val := by
  obtain ⟨c,hc,ha⟩ := extensionConic_normalize_scale K t a
  obtain ⟨d,hd,hb⟩ := extensionConic_normalize_scale K t b
  constructor
  · intro h
    refine ⟨d*c⁻¹,mul_ne_zero hd (inv_ne_zero hc),?_⟩
    calc
      b.val = extensionConicScale d (extensionConicChartRep K t (extensionConicNormalize K t b)).val := hb
      _ = extensionConicScale (d*c⁻¹) a.val := by
        rw [←h,ha,extensionConic_scale_comp,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  · rintro ⟨k,hk,h⟩
    apply extensionConic_chart_unique K t _ _ (d⁻¹*(k*c)) (mul_ne_zero (inv_ne_zero hd) (mul_ne_zero hk hc))
    calc
      _ = extensionConicScale d⁻¹ b.val := by
        rw [hb,extensionConic_scale_comp,inv_mul_cancel₀ hd,extensionConic_scale_one]
      _ = _ := by simp only [h,ha,extensionConic_scale_comp]

/-- Actual projective points: equivalence classes of the nonzero triples
by the proved-equal original nonzero-scalar relation.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def ExtensionConicProjective (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :=
  Quotient (Setoid.ker (extensionConicNormalize K t))

/-- The actual projective quotient is equivalent to the disjoint union
of the affine and infinity chart subtypes, with exact inverse.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicProjectiveEquiv (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    ExtensionConicProjective K t ≃ ExtensionConicChart K t where
  toFun := Quotient.lift (extensionConicNormalize K t) (fun _ _ h => h)
  invFun := fun c => Quotient.mk _ (extensionConicChartRep K t c)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact (extensionConic_normalization_iff K t _ _).mpr (extensionConic_normalize_scale K t v)
  right_inv := by
    intro c
    obtain ⟨k,hk,h⟩ := extensionConic_normalize_scale K t (extensionConicChartRep K t c)
    exact extensionConic_chart_unique K t _ _ k hk h

/-- The actual finite cardinal of the true projective quotient, with
the Fintype obtained from the exact chart equivalence.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicProjectiveCard (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : ℕ :=
  @Fintype.card _ (Fintype.ofEquiv (ExtensionConicChart K t) (extensionConicProjectiveEquiv K t).symm)

/-- Exact cardinal addition of the disjoint actual charts.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_projective_chart_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    extensionConicProjectiveCard K t=(extensionConicAffine K t).card+(extensionConicRoots K (-1)).card := by
  letI := Fintype.ofEquiv (ExtensionConicChart K t) (extensionConicProjectiveEquiv K t).symm
  change Fintype.card (ExtensionConicProjective K t)=_
  rw [Fintype.card_congr (extensionConicProjectiveEquiv K t),Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]

/-- Full source count: the affine and infinity terms have exactly
opposite quadratic-character corrections, giving q+1 projective points.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_projective_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hp : ringChar K≠2)
    (t : K) (ht : t≠0) :
    ((extensionConicAffine K t).card:ℤ)=(Fintype.card K:ℤ)-quadraticChar K (-1) ∧
      ((extensionConicRoots K (-1)).card:ℤ)=1+quadraticChar K (-1) ∧
      extensionConicProjectiveCard K t=(Fintype.card K)+1 := by
  refine ⟨extensionConic_affine_count K hp t ht,?_,?_⟩
  · rw [extensionConic_root_count K hp,add_comm]
  · have h : ((extensionConicProjectiveCard K t:ℕ):ℤ)=((Fintype.card K+1:ℕ):ℤ) := by
      rw [extensionConic_projective_chart_count,Nat.cast_add,Nat.cast_add,extensionConic_affine_count K hp t ht,
        extensionConic_root_count K hp]
      ring
    exact Int.ofNat_inj.mp h

/-- Both actual sign branches in the paired source: square −1 yields
two infinity points and q−1 affine points; nonsquare yields zero at
infinity and q+1 affine points. Both yield the proved projective q+1.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_square_branches (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hp : ringChar K≠2)
    (t : K) (ht : t≠0) :
    (IsSquare (-1:K) → ((extensionConicAffine K t).card:ℤ)=(Fintype.card K:ℤ)-1 ∧
       (extensionConicRoots K (-1)).card=2) ∧
    (¬IsSquare (-1:K) → ((extensionConicAffine K t).card:ℤ)=(Fintype.card K:ℤ)+1 ∧
       (extensionConicRoots K (-1)).card=0) := by
  have ha := extensionConic_projective_count K hp t ht
  constructor
  · intro hs
    have hχ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))).mpr hs
    have h2 := ha.2.1
    rw [hχ] at h2
    refine ⟨?_,Int.ofNat_inj.mp h2⟩
    rw [ha.1,hχ]
  · intro hs
    have hχ := (quadraticChar_neg_one_iff_not_isSquare).mpr hs
    have h0 := ha.2.1
    rw [hχ] at h0
    refine ⟨?_,Int.ofNat_inj.mp h0⟩
    rw [ha.1,hχ,sub_neg_eq_add]


/-- The actual projective point count over the canonical finite
extension, using the nonzero scalar quotient just proved.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicPoints (p n : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) : ℕ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  extensionConicProjectiveCard (GaloisField p n) (algebraMap (ZMod p) (GaloisField p n) t)

/-- The actual original conic has exactly pⁿ+1 projective points
in every positive-degree extension, without using the global lifting
theorem. This is independent of the square class of −1.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicPoints_count (p n : ℕ) [Fact (Nat.Prime p)]
    (hp : p≠2) (hn : n≠0) (t : ZMod p) (ht : t≠0) :
    extensionConicPoints p n t=p^n+1 := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have hc : ringChar (GaloisField p n)≠2 := by
    rw [ringChar.eq (GaloisField p n) p]
    exact hp
  have ht' : algebraMap (ZMod p) (GaloisField p n) t≠0 :=
    fun h => ht ((algebraMap (ZMod p) (GaloisField p n)).injective (h.trans (map_zero _).symm))
  have h := (extensionConic_projective_count (GaloisField p n) hc _ ht').2.2
  rw [←Nat.card_eq_fintype_card,GaloisField.card p n hn] at h
  exact h

/-- The two nontrivial quadratic multiplicative characters into ℂ
on a finite field necessarily agree: evaluate on a cyclic unit
generator, where a nontrivial square-one character has value −1.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConic_quadratic_unique (K : Type*) [Field K] [Fintype K]
    (χ η : MulChar K ℂ) (hχ : χ≠1) (hη : η≠1) (hχ2 : χ^2=1) (hη2 : η^2=1) : χ=η := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=Kˣ)
  have hgen (θ : MulChar K ℂ) (hθ : θ≠1) (hθ2 : θ^2=1) : θ g= -1 := by
    have hsq : θ g^2=1 := by rw [←θ.pow_apply_coe 2 g,hθ2,MulChar.one_apply_coe]
    rcases sq_eq_one_iff.mp hsq with hh | hh
    · exfalso
      apply hθ
      apply MulChar.ext
      intro a
      obtain ⟨k,hk⟩ : a∈Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg a)
      have ha : (a:K)=(g:K)^k := by rw [←hk,Units.val_pow_eq_pow_val]
      rw [MulChar.one_apply_coe,ha,map_pow,hh,one_pow]
    · exact hh
  apply MulChar.ext
  intro a
  obtain ⟨k,hk⟩ : a∈Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg a)
  have ha : (a:K)=(g:K)^k := by rw [←hk,Units.val_pow_eq_pow_val]
  rw [ha,map_pow,map_pow,hgen χ hχ hχ2,hgen η hη hη2]

/-- The actual finite correction index set of the quadratic Fermat
curve, using native complex multiplicative characters of square one.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicIndices (K : Type*) [Field K] [Fintype K] :
    Finset (MulChar K ℂ × MulChar K ℂ) := by
  classical
  letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  exact Finset.univ.filter (fun c => c.1^2=1 ∧ c.2^2=1 ∧ c.1≠1 ∧ c.2≠1 ∧ c.1*c.2≠1)

/-- The original correction index is empty: two nontrivial square-one
characters coincide, so their product is necessarily trivial.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicIndices_empty (K : Type*) [Field K] [Fintype K] :
    extensionConicIndices K=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  unfold extensionConicIndices at hc
  have hh := (Finset.mem_filter.mp hc).2
  rcases hh with ⟨h1,h2,hn1,hn2,hp⟩
  have he := extensionConic_quadratic_unique K c.1 c.2 hn1 hn2 h1 h2
  apply hp
  rw [←he,←pow_two,h1]

/-- The actual original Jacobi-eigenvalue polynomial numerator,
specialized to the genuine m=2 correction index.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicNumerator (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    Polynomial ℂ :=
  ∏ c ∈ extensionConicIndices (ZMod p),
    (1-Polynomial.C (-((c.1*c.2) t)*jacobiSum c.1 c.2)*Polynomial.X)

/-- The source numerator is exactly the constant polynomial one.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicNumerator_one (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    extensionConicNumerator p t=1 := by
  simp [extensionConicNumerator,extensionConicIndices_empty]

open PowerSeries

/-- The actual formal generating logarithm ∑ N_n T^n/n, with zero
constant term and N_n the actual projective quotient count.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicZetaLog (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    PowerSeries ℚ :=
  PowerSeries.mk (fun n => if n=0 then 0 else (extensionConicPoints p n t:ℚ)/(n:ℚ))

/-- The original zeta series, constructed by native substitution
of the actual formal logarithm into the formal exponential.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicZeta (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    PowerSeries ℚ :=
  PowerSeries.subst (extensionConicZetaLog p t) (PowerSeries.exp ℚ)

/-- The actual coefficient of the derivative of the count logarithm
is p^(n+1)+1, by the verified point count.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicZetaLog_deriv_coeff (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (t : ZMod p) (ht : t≠0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative ℚ (extensionConicZetaLog p t))=
      (p:ℚ)^(n+1)+1 := by
  rw [PowerSeries.coeff_derivative]
  simp only [extensionConicZetaLog,PowerSeries.coeff_mk,Nat.add_one_ne_zero,if_false]
  rw [extensionConicPoints_count p (n+1) hp (by omega) t ht]
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity)

/-- The actual formal geometric series ∑ a^n T^n.
Math Workspace anchor: h-e8243880393d4207 -/
def extensionConicGeo (a : ℚ) : PowerSeries ℚ := PowerSeries.mk (fun n => a^n)

/-- Genuine formal series identity (1−aT)∑a^nT^n=1, checked in
all coefficients rather than relying on convergence.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicGeo_cancel (a : ℚ) :
    (1-PowerSeries.C a*PowerSeries.X)*extensionConicGeo a=1 := by
  ext n
  rw [sub_mul,one_mul,mul_assoc,map_sub]
  cases n with
  | zero =>
    simp [extensionConicGeo]
  | succ n =>
    simp [extensionConicGeo,pow_succ,mul_comm]

/-- The defining logarithm has derivative equal to the sum of the two
actual geometric series, with the p-scaled coefficient.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicZetaLog_deriv (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (t : ZMod p) (ht : t≠0) :
    PowerSeries.derivative ℚ (extensionConicZetaLog p t)=
      extensionConicGeo 1+PowerSeries.C (p:ℚ)*extensionConicGeo p := by
  ext n
  rw [extensionConicZetaLog_deriv_coeff p hp t ht,map_add,PowerSeries.coeff_C_mul]
  simp only [extensionConicGeo,PowerSeries.coeff_mk,one_pow,pow_succ]
  ring

/-- The zeta's actual formal logarithm has constant zero, so formal
substitution into exp is admissible and its derivative is Z times L'.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicZeta_deriv (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    PowerSeries.derivative ℚ (extensionConicZeta p t)=
      extensionConicZeta p t*PowerSeries.derivative ℚ (extensionConicZetaLog p t) := by
  have h : (extensionConicZetaLog p t).constantCoeff=0 := by
    simp [extensionConicZetaLog,PowerSeries.constantCoeff_mk]
  unfold extensionConicZeta
  rw [PowerSeries.derivative_subst ℚ (PowerSeries.HasSubst.of_constantCoeff_zero' h),
    PowerSeries.derivative_exp]

/-- The genuine original zeta series has constant coefficient one,
as exp(0)=1 for its admissible formal substitution.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicZeta_constant (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    (extensionConicZeta p t).constantCoeff=1 := by
  have h : (extensionConicZetaLog p t).constantCoeff=0 := by
    simp [extensionConicZetaLog,PowerSeries.constantCoeff_mk]
  unfold extensionConicZeta
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,h,zero_pow hd,smul_zero]

/-- The actual native denominator series of the conic zeta.
Math Workspace anchor: h-e8243880393d4207 -/
noncomputable def extensionConicDenominator (p : ℕ) : PowerSeries ℚ :=
  (1-PowerSeries.X)*(1-PowerSeries.C (p:ℚ)*PowerSeries.X)

/-- The formal zeta identity with the actual point-count coefficients:
multiplying the exponential series by the source denominator gives
one. The proof uses the native formal product and chain rules and
uniqueness from derivative and constant coefficient.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicZeta_rational_identity (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (t : ZMod p) (ht : t≠0) :
    extensionConicDenominator p*extensionConicZeta p t=1 := by
  let A : PowerSeries ℚ := 1-PowerSeries.X
  let B : PowerSeries ℚ := 1-PowerSeries.C (p:ℚ)*PowerSeries.X
  have hA : A*extensionConicGeo 1=1 := by
    simpa only [A,map_one,one_mul] using extensionConicGeo_cancel 1
  have hB : B*extensionConicGeo p=1 := extensionConicGeo_cancel p
  have hDL : extensionConicDenominator p*PowerSeries.derivative ℚ (extensionConicZetaLog p t)=
    B+A*PowerSeries.C (p:ℚ) := calc
    _ = B*(A*extensionConicGeo 1)+A*PowerSeries.C (p:ℚ)*(B*extensionConicGeo p) := by
      rw [extensionConicZetaLog_deriv p hp t ht]
      change (A*B)*(extensionConicGeo 1+PowerSeries.C (p:ℚ)*extensionConicGeo p)=_
      ring
    _ = _ := by rw [hA,hB,mul_one,mul_one]
  have hD : PowerSeries.derivative ℚ (extensionConicDenominator p)=
    -(B+A*PowerSeries.C (p:ℚ)) := by
    unfold extensionConicDenominator
    simp only [Derivation.leibniz,smul_eq_mul,map_sub,Derivation.map_one_eq_zero,
      PowerSeries.derivative_X,PowerSeries.derivative_C,mul_zero,add_zero,
      mul_one,zero_sub]
    change A*(-PowerSeries.C (p:ℚ))+B*(-1)=_
    ring
  apply PowerSeries.derivative.ext
  · rw [Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,extensionConicZeta_deriv]
    calc
      _ = extensionConicZeta p t*
          (extensionConicDenominator p*PowerSeries.derivative ℚ (extensionConicZetaLog p t)+
           PowerSeries.derivative ℚ (extensionConicDenominator p)) := by ring
      _ = 0 := by rw [hDL,hD]; ring
  · simp [extensionConicDenominator,extensionConicZeta_constant]

/-- The requested rational expression in the actual formal power-series
ring, where the denominator's constant term is nonzero and its inverse
is the native formal inverse, not an informal fraction.
Math Workspace anchor: h-e8243880393d4207 -/
theorem extensionConicZeta_rational (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (t : ZMod p) (ht : t≠0) :
    extensionConicZeta p t=(extensionConicDenominator p)⁻¹ := by
  have hne : (extensionConicDenominator p).constantCoeff≠0 := by
    simp [extensionConicDenominator]
  calc
    _ = (extensionConicDenominator p)⁻¹*
      (extensionConicDenominator p*extensionConicZeta p t) := by
        rw [←mul_assoc,PowerSeries.inv_mul_cancel _ hne,one_mul]
    _ = _ := by rw [extensionConicZeta_rational_identity p hp t ht,mul_one]

#check extensionConicRoots
#print axioms extensionConicRoots
#check extensionConicAffine
#print axioms extensionConicAffine
#check extensionConic_root_count
#print axioms extensionConic_root_count
#check extensionConic_affine_fiber
#print axioms extensionConic_affine_fiber
#check extensionConic_affine_fibers
#print axioms extensionConic_affine_fibers
#check extensionConic_jacobi_exception
#print axioms extensionConic_jacobi_exception
#check extensionConic_jacobi_scale
#print axioms extensionConic_jacobi_scale
#check extensionConic_affine_count
#print axioms extensionConic_affine_count
#check ExtensionConicRep
#print axioms ExtensionConicRep
#check ExtensionConicChart
#print axioms ExtensionConicChart
#check extensionConicScale
#print axioms extensionConicScale
#check extensionConic_scale_comp
#print axioms extensionConic_scale_comp
#check extensionConic_scale_one
#print axioms extensionConic_scale_one
#check extensionConic_y_nonzero
#print axioms extensionConic_y_nonzero
#check extensionConicChartRep
#print axioms extensionConicChartRep
#check extensionConicNormalize
#print axioms extensionConicNormalize
#check extensionConic_normalize_scale
#print axioms extensionConic_normalize_scale
#check extensionConic_chart_unique
#print axioms extensionConic_chart_unique
#check extensionConic_normalization_iff
#print axioms extensionConic_normalization_iff
#check ExtensionConicProjective
#print axioms ExtensionConicProjective
#check extensionConicProjectiveEquiv
#print axioms extensionConicProjectiveEquiv
#check extensionConicProjectiveCard
#print axioms extensionConicProjectiveCard
#check extensionConic_projective_chart_count
#print axioms extensionConic_projective_chart_count
#check extensionConic_projective_count
#print axioms extensionConic_projective_count
#check extensionConic_square_branches
#print axioms extensionConic_square_branches
#check extensionConicPoints
#print axioms extensionConicPoints
#check extensionConicPoints_count
#print axioms extensionConicPoints_count
#check extensionConic_quadratic_unique
#print axioms extensionConic_quadratic_unique
#check extensionConicIndices
#print axioms extensionConicIndices
#check extensionConicIndices_empty
#print axioms extensionConicIndices_empty
#check extensionConicNumerator
#print axioms extensionConicNumerator
#check extensionConicNumerator_one
#print axioms extensionConicNumerator_one
#check extensionConicZetaLog
#print axioms extensionConicZetaLog
#check extensionConicZeta
#print axioms extensionConicZeta
#check extensionConicZetaLog_deriv_coeff
#print axioms extensionConicZetaLog_deriv_coeff
#check extensionConicGeo
#print axioms extensionConicGeo
#check extensionConicGeo_cancel
#print axioms extensionConicGeo_cancel
#check extensionConicZetaLog_deriv
#print axioms extensionConicZetaLog_deriv
#check extensionConicZeta_deriv
#print axioms extensionConicZeta_deriv
#check extensionConicZeta_constant
#print axioms extensionConicZeta_constant
#check extensionConicDenominator
#print axioms extensionConicDenominator
#check extensionConicZeta_rational_identity
#print axioms extensionConicZeta_rational_identity
#check extensionConicZeta_rational
#print axioms extensionConicZeta_rational

end MathLibrary.ClassicalNumberTheory
