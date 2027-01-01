import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- The actual roots of x²=a in the whole field.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
def fermatConicRoots (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) : Finset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)).filter (fun x => x^2=a)

/-- The genuinely counted affine pairs of the original quadratic equation.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
def fermatConicAffine (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) : Finset (ZMod p × ZMod p) :=
  (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun v => v.1^2+v.2^2=t)

/-- The source quadratic character counts the actual square roots, including
the root at zero, by the native finite-field root theorem.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_root_count (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) (a : ZMod p) :
    ((fermatConicRoots p a).card:ℤ)=quadraticChar (ZMod p) a+1 := by
  have hF : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [fermatConicRoots,Set.toFinset_setOf] using quadraticChar_card_sqrts hF a

/-- Each actual fiber of the first squared coordinate is precisely the
product of the genuine square root sets of u and t−u.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_affine_fiber (p : ℕ) [Fact (Nat.Prime p)] (t u : ZMod p) :
    (fermatConicAffine p t).filter (fun v => v.1^2=u)=
      (fermatConicRoots p u) ×ˢ (fermatConicRoots p (t-u)) := by
  ext1 v
  simp only [fermatConicAffine,fermatConicRoots,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_product]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx, by rw [←hx,←h]; ring⟩
  · rintro ⟨hx,hy⟩
    exact ⟨by rw [hx,hy]; ring,hx⟩

/-- The exact full affine cardinal equals the convolution of the real
root cardinalities, not just a bound or a character surrogate.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_affine_fibers (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    (fermatConicAffine p t).card =
      ∑ u : ZMod p, (fermatConicRoots p u).card*(fermatConicRoots p (t-u)).card := by
  calc
    _ = ∑ u : ZMod p, ((fermatConicAffine p t).filter (fun v => v.1^2=u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp only [fermatConic_affine_fiber,Finset.card_product]

/-- The actual quadratic character is nontrivial and self-inverse;
its genuine inverse Jacobi sum is the source exception.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_jacobi_exception (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    jacobiSum (quadraticChar (ZMod p)) (quadraticChar (ZMod p)) =
      -quadraticChar (ZMod p) (-1) := by
  have hF : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  simpa only [(quadraticChar_isQuadratic (ZMod p)).inv] using
    jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)

/-- The actual scaled quadratic convolution at nonzero t is the genuine
Jacobi sum: u↦tu is a full-field permutation and χ(t)²=1.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_jacobi_scale (p : ℕ) [Fact (Nat.Prime p)]
    (t : ZMod p) (ht : t≠0) :
    (∑ u : ZMod p, quadraticChar (ZMod p) u*quadraticChar (ZMod p) (t-u)) =
      jacobiSum (quadraticChar (ZMod p)) (quadraticChar (ZMod p)) := by
  let χ := quadraticChar (ZMod p)
  have hχ : χ t*χ t=1 := by
    simpa only [pow_two] using quadraticChar_sq_one ht
  change (∑ u : ZMod p, χ u*χ (t-u))=jacobiSum χ χ
  calc
    _ = ∑ u : ZMod p, χ (t*u)*χ (t-t*u) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun x : ZMod p => χ x*χ (t-x))).symm
    _ = _ := by
      unfold jacobiSum
      apply Finset.sum_congr rfl
      intro u hu
      have hd : t-t*u=t*(1-u) := by ring
      calc
        _ = (χ t*χ t)*(χ u*χ (1-u)) := by rw [hd,map_mul,map_mul]; ring
        _ = _ := by rw [hχ,one_mul]

/-- The precise original affine count p−χ₂(−1) follows from the true
fiber cardinalities, quadratic orthogonality and the Jacobi exception.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_affine_count (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (t : ZMod p) (ht : t≠0) :
    ((fermatConicAffine p t).card:ℤ)=(p:ℤ)-quadraticChar (ZMod p) (-1) := by
  let χ := quadraticChar (ZMod p)
  have hF : ringChar (ZMod p)≠2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hzero : (∑ u : ZMod p, χ u)=0 := quadraticChar_sum_zero hF
  have hshift : (∑ u : ZMod p, χ (t-u))=0 := by
    calc
      _ = ∑ u : ZMod p, χ u := Equiv.sum_comp (Equiv.subLeft t) χ
      _ = 0 := hzero
  have hj : (∑ u : ZMod p, χ u*χ (t-u))= -χ (-1) :=
    (fermatConic_jacobi_scale p t ht).trans (fermatConic_jacobi_exception p hp)
  rw [fermatConic_affine_fibers,Nat.cast_sum]
  calc
    _ = ∑ u : ZMod p, (1+χ u)*(1+χ (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Nat.cast_mul,fermatConic_root_count p hp,fermatConic_root_count p hp]
      change (χ u+1)*(χ (t-u)+1)=(1+χ u)*(1+χ (t-u))
      ring
    _ = ∑ u : ZMod p, (1+χ u+χ (t-u)+χ u*χ (t-u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,hzero,hshift,hj,Finset.sum_const,
        Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,add_zero]
      change (p:ℤ)+ -χ (-1)=(p:ℤ)-χ (-1)
      ring

/-- A genuine nonzero homogeneous representative of the original conic.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
abbrev FermatConicRep (p : ℕ) (t : ZMod p) :=
  {v : ZMod p × ZMod p × ZMod p //
    v≠(0,0,0) ∧ v.1^2+v.2.1^2=t*v.2.2^2}

/-- The two actual canonical charts: z=1 affine pairs and z=0,y=1
actual square roots of negative one.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
abbrev FermatConicChart (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :=
  (fermatConicAffine p t) ⊕ (fermatConicRoots p (-1))

/-- Scalar multiplication of homogeneous triples, coordinate by coordinate.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
def fermatConicScale {p : ℕ} (c : ZMod p) (v : ZMod p × ZMod p × ZMod p) :=
  (c*v.1,c*v.2.1,c*v.2.2)

/-- Actual composition and identity of homogeneous scaling.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_scale_comp {p : ℕ} (c d : ZMod p) (v : ZMod p × ZMod p × ZMod p) :
    fermatConicScale c (fermatConicScale d v)=fermatConicScale (c*d) v := by
  simp only [fermatConicScale,mul_assoc]

/-- Actual identity scaling on homogeneous triples.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_scale_one {p : ℕ} (v : ZMod p × ZMod p × ZMod p) :
    fermatConicScale 1 v=v := by
  cases v with
  | mk a yz =>
    cases yz
    simp [fermatConicScale]

/-- When the actual homogeneous representative has z=0, its y coordinate
cannot vanish, or the conic equation would force the zero triple.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_y_nonzero {p : ℕ} [Fact (Nat.Prime p)] {t : ZMod p}
    (v : FermatConicRep p t) (hz : v.val.2.2=0) : v.val.2.1≠0 := by
  intro hy
  have hx2 : v.val.1^2=0 := by simpa [hz,hy] using v.property.2
  have hx : v.val.1=0 := eq_zero_of_pow_eq_zero hx2
  exact v.property.1 (Prod.ext hx (Prod.ext hy hz))

/-- The actual inclusion of both normalized charts as nonzero
homogeneous representatives of the original equation.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
def fermatConicChartRep (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    FermatConicChart p t → FermatConicRep p t
  | Sum.inl v =>
    ⟨(v.val.1,v.val.2,1),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : ZMod p × ZMod p × ZMod p => q.2.2) h)
      · have he := (Finset.mem_filter.mp v.property).2
        change v.val.1^2+v.val.2^2=t at he
        simpa using he⟩
  | Sum.inr x =>
    ⟨(x.val,1,0),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : ZMod p × ZMod p × ZMod p => q.2.1) h)
      · have he := (Finset.mem_filter.mp x.property).2
        change x.val^2=(-1:ZMod p) at he
        simp [he]⟩

/-- Actual normalization by z in the affine chart or by the nonzero y
in the infinity chart; the normalized coordinates satisfy the true equations.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
noncomputable def fermatConicNormalize (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p)
    (v : FermatConicRep p t) : FermatConicChart p t :=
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
      have hy := fermatConic_y_nonzero v hz0
      have hs : v.val.1^2+v.val.2.1^2=0 := by simpa [hz0] using v.property.2
      change (v.val.1/v.val.2.1)^2= -1
      rw [div_pow,eq_neg_of_add_eq_zero_left hs,neg_div,div_self (pow_ne_zero _ hy)]⟩

/-- Every actual homogeneous representative is a nonzero scalar
multiple of its normalized chart representative.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_normalize_scale (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p)
    (v : FermatConicRep p t) :
    ∃ c : ZMod p, c≠0 ∧
      v.val=fermatConicScale c (fermatConicChartRep p t (fermatConicNormalize p t v)).val := by
  by_cases hz : v.val.2.2≠0
  · refine ⟨v.val.2.2,hz,?_⟩
    rw [fermatConicNormalize,dif_pos hz]
    change v.val=(v.val.2.2*(v.val.1/v.val.2.2),v.val.2.2*(v.val.2.1/v.val.2.2),v.val.2.2*1)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hz])
    · apply Prod.ext
      · change v.val.2.1=v.val.2.2*(v.val.2.1/v.val.2.2)
        rw [mul_comm,div_mul_cancel₀ _ hz]
      · simp
  · have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
    have hy := fermatConic_y_nonzero v hz0
    refine ⟨v.val.2.1,hy,?_⟩
    rw [fermatConicNormalize,dif_neg hz]
    change v.val=(v.val.2.1*(v.val.1/v.val.2.1),v.val.2.1*1,v.val.2.1*0)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hy])
    · apply Prod.ext
      · simp
      · simp [hz0]

/-- Distinct actual canonical chart representatives cannot be related
by nonzero scaling; z and y normalize the scale uniquely.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_chart_unique (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p)
    (a b : FermatConicChart p t) (c : ZMod p) (hc : c≠0)
    (h : (fermatConicChartRep p t b).val=fermatConicScale c (fermatConicChartRep p t a).val) :
    a=b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hz : (1:ZMod p)=c*1 :=
        congrArg (fun v : ZMod p × ZMod p × ZMod p => v.2.2) h
      have h1 : c=1 := by simpa using hz.symm
      subst c
      have hx : b.val.1=1*a.val.1 :=
        congrArg (fun v : ZMod p × ZMod p × ZMod p => v.1) h
      have hy : b.val.2=1*a.val.2 :=
        congrArg (fun v : ZMod p × ZMod p × ZMod p => v.2.1) h
      rw [one_mul] at hx hy
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hx.symm hy.symm))
    | inr b =>
      have hz : (0:ZMod p)=c*1 :=
        congrArg (fun v : ZMod p × ZMod p × ZMod p => v.2.2) h
      exact (hc (by simpa using hz.symm)).elim
  | inr a =>
    cases b with
    | inl b =>
      have hz : (1:ZMod p)=c*0 :=
        congrArg (fun v : ZMod p × ZMod p × ZMod p => v.2.2) h
      simp at hz
    | inr b =>
      have hy : (1:ZMod p)=c*1 :=
        congrArg (fun v : ZMod p × ZMod p × ZMod p => v.2.1) h
      have h1 : c=1 := by simpa using hy.symm
      subst c
      have hx : b.val=1*a.val :=
        congrArg (fun v : ZMod p × ZMod p × ZMod p => v.1) h
      rw [one_mul] at hx
      exact congrArg Sum.inr (Subtype.ext hx.symm)

/-- The normalization kernel is exactly the original scalar equivalence,
not a different quotient or a merely numerical count.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_normalization_iff (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p)
    (a b : FermatConicRep p t) :
    fermatConicNormalize p t a=fermatConicNormalize p t b ↔
      ∃ c : ZMod p, c≠0 ∧ b.val=fermatConicScale c a.val := by
  obtain ⟨c,hc,ha⟩ := fermatConic_normalize_scale p t a
  obtain ⟨d,hd,hb⟩ := fermatConic_normalize_scale p t b
  constructor
  · intro h
    refine ⟨d*c⁻¹,mul_ne_zero hd (inv_ne_zero hc),?_⟩
    calc
      b.val = fermatConicScale d (fermatConicChartRep p t (fermatConicNormalize p t b)).val := hb
      _ = fermatConicScale (d*c⁻¹) a.val := by
        rw [←h,ha,fermatConic_scale_comp,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  · rintro ⟨k,hk,h⟩
    apply fermatConic_chart_unique p t _ _ (d⁻¹*(k*c)) (mul_ne_zero (inv_ne_zero hd) (mul_ne_zero hk hc))
    calc
      _ = fermatConicScale d⁻¹ b.val := by
        rw [hb,fermatConic_scale_comp,inv_mul_cancel₀ hd,fermatConic_scale_one]
      _ = _ := by simp only [h,ha,fermatConic_scale_comp]

/-- Actual projective points: equivalence classes of the nonzero triples
by the proved-equal original nonzero-scalar relation.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
noncomputable def FermatConicProjective (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :=
  Quotient (Setoid.ker (fermatConicNormalize p t))

/-- The actual projective quotient is equivalent to the disjoint union
of the affine and infinity chart subtypes, with exact inverse.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
noncomputable def fermatConicProjectiveEquiv (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    FermatConicProjective p t ≃ FermatConicChart p t where
  toFun := Quotient.lift (fermatConicNormalize p t) (fun _ _ h => h)
  invFun := fun c => Quotient.mk _ (fermatConicChartRep p t c)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact (fermatConic_normalization_iff p t _ _).mpr (fermatConic_normalize_scale p t v)
  right_inv := by
    intro c
    obtain ⟨k,hk,h⟩ := fermatConic_normalize_scale p t (fermatConicChartRep p t c)
    exact fermatConic_chart_unique p t _ _ k hk h

/-- The actual finite cardinal of the true projective quotient, with
the Fintype obtained from the exact chart equivalence.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
noncomputable def fermatConicProjectiveCard (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) : ℕ :=
  @Fintype.card _ (Fintype.ofEquiv (FermatConicChart p t) (fermatConicProjectiveEquiv p t).symm)

/-- Exact cardinal addition of the disjoint actual charts.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_projective_chart_count (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    fermatConicProjectiveCard p t=(fermatConicAffine p t).card+(fermatConicRoots p (-1)).card := by
  letI := Fintype.ofEquiv (FermatConicChart p t) (fermatConicProjectiveEquiv p t).symm
  change Fintype.card (FermatConicProjective p t)=_
  rw [Fintype.card_congr (fermatConicProjectiveEquiv p t),Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]

/-- Full source count: the affine and infinity terms have exactly
opposite quadratic-character corrections, giving p+1 projective points.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_projective_count (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (t : ZMod p) (ht : t≠0) :
    ((fermatConicAffine p t).card:ℤ)=p-quadraticChar (ZMod p) (-1) ∧
      ((fermatConicRoots p (-1)).card:ℤ)=1+quadraticChar (ZMod p) (-1) ∧
      fermatConicProjectiveCard p t=p+1 := by
  refine ⟨fermatConic_affine_count p hp t ht,?_,?_⟩
  · rw [fermatConic_root_count p hp,add_comm]
  · have h : ((fermatConicProjectiveCard p t:ℕ):ℤ)=((p+1:ℕ):ℤ) := by
      rw [fermatConic_projective_chart_count,Nat.cast_add,Nat.cast_add,fermatConic_affine_count p hp t ht,
        fermatConic_root_count p hp]
      ring
    exact Int.ofNat_inj.mp h

/-- Both actual sign branches in the paired source: square −1 yields
two infinity points and p−1 affine points; nonsquare yields zero at
infinity and p+1 affine points. Both yield the proved projective p+1.
Math Workspace anchor: h-573bed9bb28e9fd1 -/
theorem fermatConic_square_branches (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (t : ZMod p) (ht : t≠0) :
    (IsSquare (-1:ZMod p) → ((fermatConicAffine p t).card:ℤ)=p-1 ∧
       (fermatConicRoots p (-1)).card=2) ∧
    (¬IsSquare (-1:ZMod p) → ((fermatConicAffine p t).card:ℤ)=p+1 ∧
       (fermatConicRoots p (-1)).card=0) := by
  have ha := fermatConic_projective_count p hp t ht
  constructor
  · intro hs
    have hχ := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0))).mpr hs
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

#check fermatConicRoots
#print axioms fermatConicRoots
#check fermatConicAffine
#print axioms fermatConicAffine
#check fermatConic_root_count
#print axioms fermatConic_root_count
#check fermatConic_affine_fiber
#print axioms fermatConic_affine_fiber
#check fermatConic_affine_fibers
#print axioms fermatConic_affine_fibers
#check fermatConic_jacobi_exception
#print axioms fermatConic_jacobi_exception
#check fermatConic_jacobi_scale
#print axioms fermatConic_jacobi_scale
#check fermatConic_affine_count
#print axioms fermatConic_affine_count
#check FermatConicRep
#print axioms FermatConicRep
#check FermatConicChart
#print axioms FermatConicChart
#check fermatConicScale
#print axioms fermatConicScale
#check fermatConic_scale_comp
#print axioms fermatConic_scale_comp
#check fermatConic_scale_one
#print axioms fermatConic_scale_one
#check fermatConic_y_nonzero
#print axioms fermatConic_y_nonzero
#check fermatConicChartRep
#print axioms fermatConicChartRep
#check fermatConicNormalize
#print axioms fermatConicNormalize
#check fermatConic_normalize_scale
#print axioms fermatConic_normalize_scale
#check fermatConic_chart_unique
#print axioms fermatConic_chart_unique
#check fermatConic_normalization_iff
#print axioms fermatConic_normalization_iff
#check FermatConicProjective
#print axioms FermatConicProjective
#check fermatConicProjectiveEquiv
#print axioms fermatConicProjectiveEquiv
#check fermatConicProjectiveCard
#print axioms fermatConicProjectiveCard
#check fermatConic_projective_chart_count
#print axioms fermatConic_projective_chart_count
#check fermatConic_projective_count
#print axioms fermatConic_projective_count
#check fermatConic_square_branches
#print axioms fermatConic_square_branches

end MathLibrary.ClassicalNumberTheory
