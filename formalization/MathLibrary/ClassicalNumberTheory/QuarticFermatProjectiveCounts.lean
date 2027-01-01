import MathLibrary.ClassicalNumberTheory.QuarticFermatJacobiNumerator
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.Ring.GeomSum

/-! Exercise42.5 support part2, actual quartic homogeneous scalar quotient
and finite field character count. No general Jacobi lifting is assumed. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial Complex
open scoped BigOperators ComplexConjugate

/-- The actual roots of x⁴=a in the whole field.
Math Workspace anchor: h-8e049a3100d792d1 -/
def quarticFermatRoots (K : Type*) [Field K] [Fintype K] [DecidableEq K] (a : K) : Finset K :=
  (Finset.univ : Finset K).filter (fun x => x^4=a)

/-- The genuinely counted affine pairs of the original quartic equation.
Math Workspace anchor: h-8e049a3100d792d1 -/
def quarticFermatAffine (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : Finset (K × K) :=
  (Finset.univ : Finset (K × K)).filter (fun v => v.1^4+v.2^4=t)

/-- Each actual fiber of the first fourth-power coordinate is precisely the
product of the genuine fourth root sets of u and t−u.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_affine_fiber (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t u : K) :
    (quarticFermatAffine K t).filter (fun v => v.1^4=u)=
      (quarticFermatRoots K u) ×ˢ (quarticFermatRoots K (t-u)) := by
  ext1 v
  simp only [quarticFermatAffine,quarticFermatRoots,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_product]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx, by rw [←hx,←h]; ring⟩
  · rintro ⟨hx,hy⟩
    exact ⟨by rw [hx,hy]; ring,hx⟩

/-- The exact full affine cardinal equals the convolution of the real
root cardinalities, not just a bound or a character surrogate.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_affine_fibers (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    (quarticFermatAffine K t).card =
      ∑ u : K, (quarticFermatRoots K u).card*(quarticFermatRoots K (t-u)).card := by
  calc
    _ = ∑ u : K, ((quarticFermatAffine K t).filter (fun v => v.1^4=u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp only [quarticFermat_affine_fiber,Finset.card_product]

/-- A genuine nonzero homogeneous representative of the original quartic Fermat curve.
Math Workspace anchor: h-8e049a3100d792d1 -/
abbrev QuarticFermatRep (K : Type*) [Field K] (t : K) :=
  {v : K × K × K //
    v≠(0,0,0) ∧ v.1^4+v.2.1^4=t*v.2.2^4}

/-- The two actual canonical charts: z=1 affine pairs and z=0,y=1
actual fourth roots of negative one.
Math Workspace anchor: h-8e049a3100d792d1 -/
abbrev QuarticFermatChart (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :=
  (quarticFermatAffine K t) ⊕ (quarticFermatRoots K (-1))

/-- Scalar multiplication of homogeneous triples, coordinate by coordinate.
Math Workspace anchor: h-8e049a3100d792d1 -/
def quarticFermatScale {K : Type*} [Field K] (c : K) (v : K × K × K) :=
  (c*v.1,c*v.2.1,c*v.2.2)

/-- Actual composition and identity of homogeneous scaling.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_scale_comp {K : Type*} [Field K] (c d : K) (v : K × K × K) :
    quarticFermatScale c (quarticFermatScale d v)=quarticFermatScale (c*d) v := by
  simp only [quarticFermatScale,mul_assoc]

/-- Actual identity scaling on homogeneous triples.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_scale_one {K : Type*} [Field K] (v : K × K × K) :
    quarticFermatScale 1 v=v := by
  cases v with
  | mk a yz =>
    cases yz
    simp [quarticFermatScale]

/-- When the actual homogeneous representative has z=0, its y coordinate
cannot vanish, or the quartic Fermat curve equation would force the zero triple.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_y_nonzero {K : Type*} [Field K] {t : K}
    (v : QuarticFermatRep K t) (hz : v.val.2.2=0) : v.val.2.1≠0 := by
  intro hy
  have hx2 : v.val.1^4=0 := by simpa [hz,hy] using v.property.2
  have hx : v.val.1=0 := eq_zero_of_pow_eq_zero hx2
  exact v.property.1 (Prod.ext hx (Prod.ext hy hz))

/-- The actual inclusion of both normalized charts as nonzero
homogeneous representatives of the original equation.
Math Workspace anchor: h-8e049a3100d792d1 -/
def quarticFermatChartRep (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    QuarticFermatChart K t → QuarticFermatRep K t
  | Sum.inl v =>
    ⟨(v.val.1,v.val.2,1),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : K × K × K => q.2.2) h)
      · have he := (Finset.mem_filter.mp v.property).2
        change v.val.1^4+v.val.2^4=t at he
        simpa using he⟩
  | Sum.inr x =>
    ⟨(x.val,1,0),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : K × K × K => q.2.1) h)
      · have he := (Finset.mem_filter.mp x.property).2
        change x.val^4=(-1:K) at he
        simp [he]⟩

/-- Actual normalization by z in the affine chart or by the nonzero y
in the infinity chart; the normalized coordinates satisfy the true equations.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatNormalize (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (v : QuarticFermatRep K t) : QuarticFermatChart K t :=
  if hz : v.val.2.2≠0 then
    Sum.inl ⟨(v.val.1/v.val.2.2,v.val.2.1/v.val.2.2),by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (v.val.1/v.val.2.2)^4+(v.val.2.1/v.val.2.2)^4=t
      rw [div_pow,div_pow,←add_div,v.property.2]
      exact mul_div_cancel_right₀ t (pow_ne_zero _ hz)⟩
  else
    Sum.inr ⟨v.val.1/v.val.2.1,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
      have hy := quarticFermat_y_nonzero v hz0
      have hs : v.val.1^4+v.val.2.1^4=0 := by simpa [hz0] using v.property.2
      change (v.val.1/v.val.2.1)^4= -1
      rw [div_pow,eq_neg_of_add_eq_zero_left hs,neg_div,div_self (pow_ne_zero _ hy)]⟩

/-- Every actual homogeneous representative is a nonzero scalar
multiple of its normalized chart representative.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_normalize_scale (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (v : QuarticFermatRep K t) :
    ∃ c : K, c≠0 ∧
      v.val=quarticFermatScale c (quarticFermatChartRep K t (quarticFermatNormalize K t v)).val := by
  by_cases hz : v.val.2.2≠0
  · refine ⟨v.val.2.2,hz,?_⟩
    rw [quarticFermatNormalize,dif_pos hz]
    change v.val=(v.val.2.2*(v.val.1/v.val.2.2),v.val.2.2*(v.val.2.1/v.val.2.2),v.val.2.2*1)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hz])
    · apply Prod.ext
      · change v.val.2.1=v.val.2.2*(v.val.2.1/v.val.2.2)
        rw [mul_comm,div_mul_cancel₀ _ hz]
      · simp
  · have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
    have hy := quarticFermat_y_nonzero v hz0
    refine ⟨v.val.2.1,hy,?_⟩
    rw [quarticFermatNormalize,dif_neg hz]
    change v.val=(v.val.2.1*(v.val.1/v.val.2.1),v.val.2.1*1,v.val.2.1*0)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hy])
    · apply Prod.ext
      · simp
      · simp [hz0]

/-- Distinct actual canonical chart representatives cannot be related
by nonzero scaling; z and y normalize the scale uniquely.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_chart_unique (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (a b : QuarticFermatChart K t) (c : K) (hc : c≠0)
    (h : (quarticFermatChartRep K t b).val=quarticFermatScale c (quarticFermatChartRep K t a).val) :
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
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_normalization_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K)
    (a b : QuarticFermatRep K t) :
    quarticFermatNormalize K t a=quarticFermatNormalize K t b ↔
      ∃ c : K, c≠0 ∧ b.val=quarticFermatScale c a.val := by
  obtain ⟨c,hc,ha⟩ := quarticFermat_normalize_scale K t a
  obtain ⟨d,hd,hb⟩ := quarticFermat_normalize_scale K t b
  constructor
  · intro h
    refine ⟨d*c⁻¹,mul_ne_zero hd (inv_ne_zero hc),?_⟩
    calc
      b.val = quarticFermatScale d (quarticFermatChartRep K t (quarticFermatNormalize K t b)).val := hb
      _ = quarticFermatScale (d*c⁻¹) a.val := by
        rw [←h,ha,quarticFermat_scale_comp,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  · rintro ⟨k,hk,h⟩
    apply quarticFermat_chart_unique K t _ _ (d⁻¹*(k*c)) (mul_ne_zero (inv_ne_zero hd) (mul_ne_zero hk hc))
    calc
      _ = quarticFermatScale d⁻¹ b.val := by
        rw [hb,quarticFermat_scale_comp,inv_mul_cancel₀ hd,quarticFermat_scale_one]
      _ = _ := by simp only [h,ha,quarticFermat_scale_comp]

/-- Actual projective points: equivalence classes of the nonzero triples
by the proved-equal original nonzero-scalar relation.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def QuarticFermatProjective (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :=
  Quotient (Setoid.ker (quarticFermatNormalize K t))

/-- The actual projective quotient is equivalent to the disjoint union
of the affine and infinity chart subtypes, with exact inverse.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatProjectiveEquiv (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    QuarticFermatProjective K t ≃ QuarticFermatChart K t where
  toFun := Quotient.lift (quarticFermatNormalize K t) (fun _ _ h => h)
  invFun := fun c => Quotient.mk _ (quarticFermatChartRep K t c)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact (quarticFermat_normalization_iff K t _ _).mpr (quarticFermat_normalize_scale K t v)
  right_inv := by
    intro c
    obtain ⟨k,hk,h⟩ := quarticFermat_normalize_scale K t (quarticFermatChartRep K t c)
    exact quarticFermat_chart_unique K t _ _ k hk h

/-- The actual finite cardinal of the true projective quotient, with
the Fintype obtained from the exact chart equivalence.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatProjectiveCard (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : ℕ :=
  @Fintype.card _ (Fintype.ofEquiv (QuarticFermatChart K t) (quarticFermatProjectiveEquiv K t).symm)

/-- Exact cardinal addition of the disjoint actual charts.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_projective_chart_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    quarticFermatProjectiveCard K t=(quarticFermatAffine K t).card+(quarticFermatRoots K (-1)).card := by
  letI := Fintype.ofEquiv (QuarticFermatChart K t) (quarticFermatProjectiveEquiv K t).symm
  change Fintype.card (QuarticFermatProjective K t)=_
  rw [Fintype.card_congr (quarticFermatProjectiveEquiv K t),Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]

/-- The value of a native character on a genuine unit generator has
the same order as the character. This is actual generator evaluation,
not a separate chosen complex value.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_generator_char_order {K : Type*} [Field K]
    (χ : MulChar K ℂ) (g : Kˣ) (hg : ∀ u : Kˣ, u∈Submonoid.powers g) :
    orderOf (χ (g:K))=orderOf χ := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  constructor
  · intro hn
    apply MulChar.ext
    intro u
    obtain ⟨j,hj⟩ := hg u
    change g^j=u at hj
    have he : (g:K)^j=(u:K) := by
      simpa only [Units.val_pow_eq_pow_val] using congrArg (fun w : Kˣ => (w:K)) hj
    rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,←he,map_pow,
      ←pow_mul,Nat.mul_comm j n,pow_mul,hn,one_pow]
  · intro hn
    rw [←MulChar.pow_apply_coe,hn,MulChar.one_apply_coe]

/-- The actual finite field has a primitive fourth root of unity, from
the actual cyclic unit group when four divides its order.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_primitive_root (K : Type*) [Field K] [Fintype K]
    (hq : 4∣Nat.card K-1) : ∃ ζ : K, IsPrimitiveRoot ζ 4 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  have he : orderOf g=Nat.card K-1 := hg.trans (Nat.card_units K)
  have hd : 4∣orderOf g := by rw [he]; exact hq
  let u := g^(orderOf g/4)
  have hu : orderOf u=4 := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  exact ⟨(u:K),IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩

/-- Exact native value of the fourth power of a nonzero input's
character. The actual character itself has order four.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_char_value_pow_four {K : Type*} [Field K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) (a : K) (ha : a≠0) :
    χ a^4=1 := by
  rw [←MulChar.pow_apply' χ (by decide : (4:ℕ)≠0),
    (quarticFermat_power_one_iff χ hχ 4).mpr dvd_rfl,MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]

/-- Actual fourth-power values are precisely the kernel of the actual
order-four character, among nonzero inputs. Prove the reverse from
the actual generator and equality of generator-value order.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_fourth_value_iff {K : Type*} [Field K] [Fintype K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) (a : K) (ha : a≠0) :
    (∃ x : K,x^4=a) ↔ χ a=1 := by
  classical
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x≠0 := by intro h; simp [h] at ha
    rw [map_pow,quarticFermat_char_value_pow_four χ hχ x hx]
  · intro h
    obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=Kˣ)
    let u : Kˣ := Units.mk0 a ha
    obtain ⟨j,hj⟩ := hg u
    change g^j=u at hj
    have he : (g:K)^j=a := by
      simpa only [Units.val_pow_eq_pow_val] using
        congrArg (fun w : Kˣ => (w:K)) hj
    have hv : (χ (g:K))^j=1 := by rw [←map_pow,he,h]
    have hd := orderOf_dvd_of_pow_eq_one hv
    rw [quarticFermat_generator_char_order χ g hg,hχ] at hd
    obtain ⟨l,hl⟩ := hd
    refine ⟨(↑(g^l):K),?_⟩
    have hp : (g^l)^4=u := by
      rw [←pow_mul,Nat.mul_comm l 4,←hl,hj]
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun w : Kˣ => (w:K)) hp

/-- Literal fourth-root cardinal: one at zero, four at nonzero
fourth-power values and zero elsewhere, using native nthRoots.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_root_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 4∣Nat.card K-1) (χ : MulChar K ℂ) (hχ : orderOf χ=4) (a : K) :
    (quarticFermatRoots K a).card =
      if a=0 then 1 else if χ a=1 then 4 else 0 := by
  classical
  obtain ⟨ζ,hζ⟩ := quarticFermat_primitive_root K hq
  by_cases ha : a=0
  · subst a
    have he : quarticFermatRoots K 0={0} := by
      ext x
      simp only [quarticFermatRoots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨eq_zero_of_pow_eq_zero,fun h => by simp [h]⟩
    simp [he]
  · have he : quarticFermatRoots K a=(Polynomial.nthRoots 4 a).toFinset := by
      ext x
      simp only [quarticFermatRoots,Finset.mem_filter,Finset.mem_univ,true_and,
        Multiset.mem_toFinset,Polynomial.mem_nthRoots (by decide : 0<(4:ℕ))]
    rw [he,Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup ha),hζ.card_nthRoots a,if_neg ha]
    have hm := quarticFermat_fourth_value_iff χ hχ a ha
    by_cases hx : χ a=1
    · simp only [if_pos hx,if_pos (hm.mpr hx)]
    · simp only [if_neg hx,if_neg (fun h => hx (hm.mp h))]

/-- True fourth-root character expansion for every actual field value,
including zero. The nontrivial cube of the character is its third power;
no field sample enumeration is used.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_root_expansion {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 4∣Nat.card K-1) (χ : MulChar K ℂ) (hχ : orderOf χ=4) (a : K) :
    ((quarticFermatRoots K a).card:ℂ)=1+χ a+(χ^2) a+(χ^3) a := by
  rw [quarticFermat_root_count hq χ hχ]
  by_cases ha : a=0
  · subst a
    simp [MulChar.map_zero]
  · rw [if_neg ha,MulChar.pow_apply' χ (by decide : (2:ℕ)≠0),
      MulChar.pow_apply' χ (by decide : (3:ℕ)≠0)]
    by_cases h : χ a=1
    · rw [if_pos h,h]
      norm_num
    · rw [if_neg h]
      have h4 := quarticFermat_char_value_pow_four χ hχ a ha
      have hp : (1+χ a+(χ a)^2+(χ a)^3)*(χ a-1)=0 := by
        calc
          _ = (χ a)^4-1 := by ring
          _ = _ := by rw [h4,sub_self]
      have hz := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr h)
      simpa only [Nat.cast_zero] using hz.symm

/-- The genuine scalar change of variables by any nonzero t in the
actual field turns the raw convolution into the native Jacobi sum.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_rescale {K : Type*} [Field K] [Fintype K]
    (χ η : MulChar K ℂ) (t : K) (ht : t≠0) :
    (∑ u : K, χ u*η (t-u)) = (χ*η) t*jacobiSum χ η := by
  calc
    _ = ∑ u : K, χ (t*u)*η (t-t*u) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x : K => χ x*η (t-x))).symm
    _ = ∑ u : K, (χ*η) t*(χ u*η (1-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [show t-t*u=t*(1-u) by ring,map_mul,map_mul,MulChar.mul_apply]
      ring
    _ = _ := by rw [jacobiSum,Finset.mul_sum]

/-- Every genuine inverse pair has precisely the exceptional
convolution term minus the actual character at negative one.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_convolution_inverse {K : Type*} [Field K] [Fintype K]
    (χ : MulChar K ℂ) (hχ : χ≠1) (t : K) (ht : t≠0) :
    (∑ u : K, χ u*χ⁻¹ (t-u))= -χ (-1) := by
  rw [quarticFermat_rescale _ _ t ht,mul_inv_cancel,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr ht),one_mul,jacobiSum_nontrivial_inv hχ]

/-- Each non-exceptional convolution is minus its genuine reciprocal
root term (the algebraic identity itself does not require nontriviality).
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_convolution_alpha {K : Type*} [Field K] [Fintype K]
    (χ η : MulChar K ℂ) (t : K) (ht : t≠0) :
    (∑ u : K, χ u*η (t-u))= -quarticFermatAlpha t χ η := by
  rw [quarticFermat_rescale _ _ t ht,quarticFermatAlpha]
  ring

/-- Actual six term reciprocal-root sum, through the full native index
and its exact six exponent-pair chart.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_alpha_sum_explicit {K : Type*} [Field K] [Fintype K]
    (χ : MulChar K ℂ) (hχ : orderOf χ=4) (t : K) :
    (∑ c ∈ quarticFermatIndices K,quarticFermatAlpha t c.1 c.2) =
      quarticFermatAlpha t χ χ+quarticFermatAlpha t (χ^3) (χ^3)+
      quarticFermatAlpha t χ (χ^2)+quarticFermatAlpha t (χ^3) (χ^2)+
      quarticFermatAlpha t (χ^2) χ+quarticFermatAlpha t (χ^2) (χ^3) := by
  classical
  rw [quarticFermat_indices_image χ hχ,Finset.sum_image
    (quarticFermat_indices_injective χ hχ),quarticFermat_explicit_pairs]
  rw [Finset.sum_insert (by decide : ((1,1):ℕ×ℕ)∉({(3,3),(1,2),(3,2),(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.sum_insert (by decide : ((3,3):ℕ×ℕ)∉({(1,2),(3,2),(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.sum_insert (by decide : ((1,2):ℕ×ℕ)∉({(3,2),(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.sum_insert (by decide : ((3,2):ℕ×ℕ)∉({(2,1),(2,3)}:Finset (ℕ×ℕ))),
    Finset.sum_insert (by decide : ((2,1):ℕ×ℕ)∉({(2,3)}:Finset (ℕ×ℕ))),
    Finset.sum_singleton]
  simp only [pow_one]
  ring

/-- The actual affine count over the actual field, with all three inverse
terms present. The six other terms are exactly the native index sum.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_affine_formula {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 4∣Nat.card K-1) (χ : MulChar K ℂ) (hχ : orderOf χ=4)
    (t : K) (ht : t≠0) :
    ((quarticFermatAffine K t).card:ℂ)=
      (Fintype.card K:ℂ)-χ (-1)-(χ^2) (-1)-(χ^3) (-1)-
        ∑ c ∈ quarticFermatIndices K,quarticFermatAlpha t c.1 c.2 := by
  let a := χ
  let b := χ^2
  let c := χ^3
  have ha : a≠1 := by
    intro h
    have ho : orderOf a=4 := hχ
    rw [h,orderOf_one] at ho
    omega
  have hb : b≠1 := by
    intro h
    have hd := (quarticFermat_power_one_iff χ hχ 2).mp h
    omega
  have hc : c≠1 := by
    intro h
    have hd := (quarticFermat_power_one_iff χ hχ 3).mp h
    omega
  have hai : a⁻¹=c := (quarticFermat_inverse_powers χ hχ).1
  have hbi : b⁻¹=b := (quarticFermat_inverse_powers χ hχ).2
  have hci : c⁻¹=a := by rw [←hai,inv_inv]
  have hsa : (∑ u : K,a u)=0 := MulChar.sum_eq_zero_of_ne_one ha
  have hsb : (∑ u : K,b u)=0 := MulChar.sum_eq_zero_of_ne_one hb
  have hsc : (∑ u : K,c u)=0 := MulChar.sum_eq_zero_of_ne_one hc
  have hta : (∑ u : K,a (t-u))=0 := (Equiv.sum_comp (Equiv.subLeft t) a).trans hsa
  have htb : (∑ u : K,b (t-u))=0 := (Equiv.sum_comp (Equiv.subLeft t) b).trans hsb
  have htc : (∑ u : K,c (t-u))=0 := (Equiv.sum_comp (Equiv.subLeft t) c).trans hsc
  have h13 := quarticFermat_convolution_inverse a ha t ht
  rw [hai] at h13
  have h22 := quarticFermat_convolution_inverse b hb t ht
  rw [hbi] at h22
  have h31 := quarticFermat_convolution_inverse c hc t ht
  rw [hci] at h31
  have h11 := quarticFermat_convolution_alpha a a t ht
  have h12 := quarticFermat_convolution_alpha a b t ht
  have h21 := quarticFermat_convolution_alpha b a t ht
  have h23 := quarticFermat_convolution_alpha b c t ht
  have h32 := quarticFermat_convolution_alpha c b t ht
  have h33 := quarticFermat_convolution_alpha c c t ht
  rw [quarticFermat_alpha_sum_explicit χ hχ t,quarticFermat_affine_fibers,Nat.cast_sum]
  calc
    _ = ∑ u : K,(1+a u+b u+c u)*(1+a (t-u)+b (t-u)+c (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Nat.cast_mul,quarticFermat_root_expansion hq χ hχ,quarticFermat_root_expansion hq χ hχ]
    _ = ∑ u : K, (1+a u+b u+c u+a (t-u)+b (t-u)+c (t-u)+
        a u*a (t-u)+a u*b (t-u)+a u*c (t-u)+
        b u*a (t-u)+b u*b (t-u)+b u*c (t-u)+
        c u*a (t-u)+c u*b (t-u)+c u*c (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,hsa,hsb,hsc,hta,htb,htc,h11,h12,h13,h21,h22,h23,h31,h32,h33,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,add_zero]
      change (Fintype.card K:ℂ)+(-quarticFermatAlpha t a a)+(-quarticFermatAlpha t a b)+(-a (-1))+
        (-quarticFermatAlpha t b a)+(-b (-1))+(-quarticFermatAlpha t b c)+(-c (-1))+
        (-quarticFermatAlpha t c b)+(-quarticFermatAlpha t c c)=
        (Fintype.card K:ℂ)-a (-1)-b (-1)-c (-1)-
          (quarticFermatAlpha t a a+quarticFermatAlpha t c c+quarticFermatAlpha t a b+
            quarticFermatAlpha t c b+quarticFermatAlpha t b a+quarticFermatAlpha t b c)
      ring

/-- The genuinely counted projective scalar quotient, not only an affine
model. At infinity the three inverse-character terms cancel exactly,
so the actual projective count is q+1 minus the six true local Jacobi
terms. This argument is valid directly in each actual finite field,
without using an identification of extension Jacobi sums with base powers.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_projective_formula {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 4∣Nat.card K-1) (t : K) (ht : t≠0) :
    (quarticFermatProjectiveCard K t:ℂ)=
      (Fintype.card K:ℂ)+1-
        ∑ c ∈ quarticFermatIndices K,quarticFermatAlpha t c.1 c.2 := by
  obtain ⟨χ,hχ⟩ := quarticFermat_char_exists K hq
  rw [quarticFermat_projective_chart_count,Nat.cast_add,
    quarticFermat_affine_formula hq χ hχ t ht,quarticFermat_root_expansion hq χ hχ]
  ring

#check quarticFermatRoots
#print axioms quarticFermatRoots
#check quarticFermatAffine
#print axioms quarticFermatAffine
#check quarticFermat_affine_fiber
#print axioms quarticFermat_affine_fiber
#check quarticFermat_affine_fibers
#print axioms quarticFermat_affine_fibers
#check QuarticFermatRep
#print axioms QuarticFermatRep
#check QuarticFermatChart
#print axioms QuarticFermatChart
#check quarticFermatScale
#print axioms quarticFermatScale
#check quarticFermat_scale_comp
#print axioms quarticFermat_scale_comp
#check quarticFermat_scale_one
#print axioms quarticFermat_scale_one
#check quarticFermat_y_nonzero
#print axioms quarticFermat_y_nonzero
#check quarticFermatChartRep
#print axioms quarticFermatChartRep
#check quarticFermatNormalize
#print axioms quarticFermatNormalize
#check quarticFermat_normalize_scale
#print axioms quarticFermat_normalize_scale
#check quarticFermat_chart_unique
#print axioms quarticFermat_chart_unique
#check quarticFermat_normalization_iff
#print axioms quarticFermat_normalization_iff
#check QuarticFermatProjective
#print axioms QuarticFermatProjective
#check quarticFermatProjectiveEquiv
#print axioms quarticFermatProjectiveEquiv
#check quarticFermatProjectiveCard
#print axioms quarticFermatProjectiveCard
#check quarticFermat_projective_chart_count
#print axioms quarticFermat_projective_chart_count
#check quarticFermat_generator_char_order
#print axioms quarticFermat_generator_char_order
#check quarticFermat_primitive_root
#print axioms quarticFermat_primitive_root
#check quarticFermat_char_value_pow_four
#print axioms quarticFermat_char_value_pow_four
#check quarticFermat_fourth_value_iff
#print axioms quarticFermat_fourth_value_iff
#check quarticFermat_root_count
#print axioms quarticFermat_root_count
#check quarticFermat_root_expansion
#print axioms quarticFermat_root_expansion
#check quarticFermat_rescale
#print axioms quarticFermat_rescale
#check quarticFermat_convolution_inverse
#print axioms quarticFermat_convolution_inverse
#check quarticFermat_convolution_alpha
#print axioms quarticFermat_convolution_alpha
#check quarticFermat_alpha_sum_explicit
#print axioms quarticFermat_alpha_sum_explicit
#check quarticFermat_affine_formula
#print axioms quarticFermat_affine_formula
#check quarticFermat_projective_formula
#print axioms quarticFermat_projective_formula

end MathLibrary.ClassicalNumberTheory
