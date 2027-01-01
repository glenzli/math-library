import MathLibrary.ClassicalNumberTheory.FermatConicCounts
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- The actual roots of xᵐ=a in the whole field.
Math Workspace anchor: h-e27cfb29cfae62cb -/
def fermatCurveRoots (p m : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) : Finset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)).filter (fun x => x^m=a)

/-- The genuinely counted affine pairs of the original Fermat equation.
Math Workspace anchor: h-e27cfb29cfae62cb -/
def fermatCurveAffine (p m : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) : Finset (ZMod p × ZMod p) :=
  (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun v => v.1^m+v.2^m=t)

/-- Each actual fiber of the first powered coordinate is precisely the
product of the genuine power root sets of u and t−u.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCurve_affine_fiber (p m : ℕ) [Fact (Nat.Prime p)] (t u : ZMod p) :
    (fermatCurveAffine p m t).filter (fun v => v.1^m=u)=
      (fermatCurveRoots p m u) ×ˢ (fermatCurveRoots p m (t-u)) := by
  ext1 v
  simp only [fermatCurveAffine,fermatCurveRoots,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_product]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨hx, by rw [←hx,←h]; ring⟩
  · rintro ⟨hx,hy⟩
    exact ⟨by rw [hx,hy]; ring,hx⟩

/-- The exact full affine cardinal equals the convolution of the real
root cardinalities, not just a bound or a character surrogate.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCurve_affine_fibers (p m : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    (fermatCurveAffine p m t).card =
      ∑ u : ZMod p, (fermatCurveRoots p m u).card*(fermatCurveRoots p m (t-u)).card := by
  calc
    _ = ∑ u : ZMod p, ((fermatCurveAffine p m t).filter (fun v => v.1^m=u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp only [fermatCurve_affine_fiber,Finset.card_product]

/-- A genuine nonzero homogeneous representative of the original Fermat equation.
Math Workspace anchor: h-e27cfb29cfae62cb -/
abbrev FermatCurveRep (p m : ℕ) (t : ZMod p) :=
  {v : ZMod p × ZMod p × ZMod p //
    v≠(0,0,0) ∧ v.1^m+v.2.1^m=t*v.2.2^m}

/-- The two actual canonical charts: z=1 affine pairs and z=0,y=1
actual m-th roots of negative one.
Math Workspace anchor: h-e27cfb29cfae62cb -/
abbrev FermatCurveChart (p m : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :=
  (fermatCurveAffine p m t) ⊕ (fermatCurveRoots p m (-1))

/-- When the actual homogeneous representative has z=0, its y coordinate
cannot vanish, or the Fermat equation would force the zero triple.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCurve_y_nonzero {p m : ℕ} [Fact (Nat.Prime p)] {t : ZMod p} (hm : m≠0)
    (v : FermatCurveRep p m t) (hz : v.val.2.2=0) : v.val.2.1≠0 := by
  intro hy
  have hx2 : v.val.1^m=0 := by simpa [hz,hy,zero_pow hm] using v.property.2
  have hx : v.val.1=0 := eq_zero_of_pow_eq_zero hx2
  exact v.property.1 (Prod.ext hx (Prod.ext hy hz))

/-- The actual inclusion of both normalized charts as nonzero
homogeneous representatives of the original equation.
Math Workspace anchor: h-e27cfb29cfae62cb -/
def fermatCurveChartRep (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p) :
    FermatCurveChart p m t → FermatCurveRep p m t
  | Sum.inl v =>
    ⟨(v.val.1,v.val.2,1),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : ZMod p × ZMod p × ZMod p => q.2.2) h)
      · have he := (Finset.mem_filter.mp v.property).2
        change v.val.1^m+v.val.2^m=t at he
        simpa using he⟩
  | Sum.inr x =>
    ⟨(x.val,1,0),by
      constructor
      · intro h
        exact one_ne_zero (congrArg (fun q : ZMod p × ZMod p × ZMod p => q.2.1) h)
      · have he := (Finset.mem_filter.mp x.property).2
        change x.val^m=(-1:ZMod p) at he
        simp [he,zero_pow hm]⟩

/-- Actual normalization by z in the affine chart or by the nonzero y
in the infinity chart; the normalized coordinates satisfy the true equations.
Math Workspace anchor: h-e27cfb29cfae62cb -/
noncomputable def fermatCurveNormalize (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p)
    (v : FermatCurveRep p m t) : FermatCurveChart p m t :=
  if hz : v.val.2.2≠0 then
    Sum.inl ⟨(v.val.1/v.val.2.2,v.val.2.1/v.val.2.2),by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change (v.val.1/v.val.2.2)^m+(v.val.2.1/v.val.2.2)^m=t
      rw [div_pow,div_pow,←add_div,v.property.2]
      exact mul_div_cancel_right₀ t (pow_ne_zero _ hz)⟩
  else
    Sum.inr ⟨v.val.1/v.val.2.1,by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
      have hy := fermatCurve_y_nonzero hm v hz0
      have hs : v.val.1^m+v.val.2.1^m=0 := by simpa [hz0,zero_pow hm] using v.property.2
      change (v.val.1/v.val.2.1)^m= -1
      rw [div_pow,eq_neg_of_add_eq_zero_left hs,neg_div,div_self (pow_ne_zero _ hy)]⟩

/-- Every actual homogeneous representative is a nonzero scalar
multiple of its normalized chart representative.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCurve_normalize_scale (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p)
    (v : FermatCurveRep p m t) :
    ∃ c : ZMod p, c≠0 ∧
      v.val=fermatConicScale c (fermatCurveChartRep p m hm t (fermatCurveNormalize p m hm t v)).val := by
  by_cases hz : v.val.2.2≠0
  · refine ⟨v.val.2.2,hz,?_⟩
    rw [fermatCurveNormalize,dif_pos hz]
    change v.val=(v.val.2.2*(v.val.1/v.val.2.2),v.val.2.2*(v.val.2.1/v.val.2.2),v.val.2.2*1)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hz])
    · apply Prod.ext
      · change v.val.2.1=v.val.2.2*(v.val.2.1/v.val.2.2)
        rw [mul_comm,div_mul_cancel₀ _ hz]
      · simp
  · have hz0 : v.val.2.2=0 := not_ne_iff.mp hz
    have hy := fermatCurve_y_nonzero hm v hz0
    refine ⟨v.val.2.1,hy,?_⟩
    rw [fermatCurveNormalize,dif_neg hz]
    change v.val=(v.val.2.1*(v.val.1/v.val.2.1),v.val.2.1*1,v.val.2.1*0)
    apply Prod.ext
    · exact (by rw [mul_comm,div_mul_cancel₀ _ hy])
    · apply Prod.ext
      · simp
      · simp [hz0]

/-- Distinct actual canonical chart representatives cannot be related
by nonzero scaling; z and y normalize the scale uniquely.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCurve_chart_unique (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p)
    (a b : FermatCurveChart p m t) (c : ZMod p) (hc : c≠0)
    (h : (fermatCurveChartRep p m hm t b).val=fermatConicScale c (fermatCurveChartRep p m hm t a).val) :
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
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCurve_normalization_iff (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p)
    (a b : FermatCurveRep p m t) :
    fermatCurveNormalize p m hm t a=fermatCurveNormalize p m hm t b ↔
      ∃ c : ZMod p, c≠0 ∧ b.val=fermatConicScale c a.val := by
  obtain ⟨c,hc,ha⟩ := fermatCurve_normalize_scale p m hm t a
  obtain ⟨d,hd,hb⟩ := fermatCurve_normalize_scale p m hm t b
  constructor
  · intro h
    refine ⟨d*c⁻¹,mul_ne_zero hd (inv_ne_zero hc),?_⟩
    calc
      b.val = fermatConicScale d (fermatCurveChartRep p m hm t (fermatCurveNormalize p m hm t b)).val := hb
      _ = fermatConicScale (d*c⁻¹) a.val := by
        rw [←h,ha,fermatConic_scale_comp,mul_assoc,inv_mul_cancel₀ hc,mul_one]
  · rintro ⟨k,hk,h⟩
    apply fermatCurve_chart_unique p m hm t _ _ (d⁻¹*(k*c)) (mul_ne_zero (inv_ne_zero hd) (mul_ne_zero hk hc))
    calc
      _ = fermatConicScale d⁻¹ b.val := by
        rw [hb,fermatConic_scale_comp,inv_mul_cancel₀ hd,fermatConic_scale_one]
      _ = _ := by simp only [h,ha,fermatConic_scale_comp]

/-- Actual projective points: equivalence classes of the nonzero triples
by the proved-equal original nonzero-scalar relation.
Math Workspace anchor: h-e27cfb29cfae62cb -/
noncomputable def FermatCurveProjective (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p) :=
  Quotient (Setoid.ker (fermatCurveNormalize p m hm t))

/-- The actual projective quotient is equivalent to the disjoint union
of the affine and infinity chart subtypes, with exact inverse.
Math Workspace anchor: h-e27cfb29cfae62cb -/
noncomputable def fermatCurveProjectiveEquiv (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p) :
    FermatCurveProjective p m hm t ≃ FermatCurveChart p m t where
  toFun := Quotient.lift (fermatCurveNormalize p m hm t) (fun _ _ h => h)
  invFun := fun c => Quotient.mk _ (fermatCurveChartRep p m hm t c)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    apply Quotient.sound
    exact (fermatCurve_normalization_iff p m hm t _ _).mpr (fermatCurve_normalize_scale p m hm t v)
  right_inv := by
    intro c
    obtain ⟨k,hk,h⟩ := fermatCurve_normalize_scale p m hm t (fermatCurveChartRep p m hm t c)
    exact fermatCurve_chart_unique p m hm t _ _ k hk h

/-- The actual finite cardinal of the true projective quotient, with
the Fintype obtained from the exact chart equivalence.
Math Workspace anchor: h-e27cfb29cfae62cb -/
noncomputable def fermatCurveProjectiveCard (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p) : ℕ :=
  @Fintype.card _ (Fintype.ofEquiv (FermatCurveChart p m t) (fermatCurveProjectiveEquiv p m hm t).symm)

/-- Exact cardinal addition of the disjoint actual charts.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCurve_projective_chart_count (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (t : ZMod p) :
    fermatCurveProjectiveCard p m hm t=(fermatCurveAffine p m t).card+(fermatCurveRoots p m (-1)).card := by
  letI := Fintype.ofEquiv (FermatCurveChart p m t) (fermatCurveProjectiveEquiv p m hm t).symm
  change Fintype.card (FermatCurveProjective p m hm t)=_
  rw [Fintype.card_congr (fermatCurveProjectiveEquiv p m hm t),Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]


local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Actual cube values over the field of seven elements, with their exact
root cardinalities and the absence of all other cube values.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCubic7_root_counts :
    (∀ x : ZMod 7, x^3=0 ∨ x^3=1 ∨ x^3= -1) ∧
    (fermatCurveRoots 7 3 0).card=1 ∧
    (fermatCurveRoots 7 3 1).card=3 ∧
    (fermatCurveRoots 7 3 (-1)).card=3 ∧
    (∀ u : ZMod 7, u≠0 → u≠1 → u≠ -1 → (fermatCurveRoots 7 3 u).card=0) := by decide

/-- The genuine ordered pairs of cube values that yield each target,
directly checked over the actual finite field, not arbitrary labels.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCubic7_ordered_values :
    (∀ x y : ZMod 7, x^3+y^3=1 ↔
      (x^3=0 ∧ y^3=1) ∨ (x^3=1 ∧ y^3=0)) ∧
    (∀ x y : ZMod 7, x^3+y^3=2 ↔ x^3=1 ∧ y^3=1) := by decide

/-- Exact affine cardinalities from the actual finite root convolution
over the seven first-powered-coordinate fibers.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCubic7_affine_counts :
    (fermatCurveAffine 7 3 1).card=6 ∧ (fermatCurveAffine 7 3 2).card=9 := by
  constructor
  · rw [fermatCurve_affine_fibers]
    decide
  · rw [fermatCurve_affine_fibers]
    decide

/-- The exact original projective quotient cardinalities add the three
actual cube roots of negative one to the actual affine cardinalities.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCubic7_projective_counts :
    (fermatCurveRoots 7 3 (-1)).card=3 ∧
    fermatCurveProjectiveCard 7 3 (by decide) 1=9 ∧
    fermatCurveProjectiveCard 7 3 (by decide) 2=12 := by
  refine ⟨fermatCubic7_root_counts.2.2.2.1,?_,?_⟩
  · rw [fermatCurve_projective_chart_count,fermatCubic7_affine_counts.1,
      fermatCubic7_root_counts.2.2.2.1]
  · rw [fermatCurve_projective_chart_count,fermatCubic7_affine_counts.2,
      fermatCubic7_root_counts.2.2.2.1]

/-- The actual real deviations from p+1=8 are one and four, satisfying
the source bound 2√7, not an approximation or decimal test.
Math Workspace anchor: h-e27cfb29cfae62cb -/
theorem fermatCubic7_deviation :
    |(fermatCurveProjectiveCard 7 3 (by decide) 1:ℝ)-8|=1 ∧
    |(fermatCurveProjectiveCard 7 3 (by decide) 2:ℝ)-8|=4 ∧
    |(fermatCurveProjectiveCard 7 3 (by decide) 1:ℝ)-8|≤2*Real.sqrt 7 ∧
    |(fermatCurveProjectiveCard 7 3 (by decide) 2:ℝ)-8|≤2*Real.sqrt 7 := by
  rw [fermatCubic7_projective_counts.2.1,fermatCubic7_projective_counts.2.2]
  norm_num
  have h2 : (2:ℝ)≤Real.sqrt 7 := by
    calc
      (2:ℝ) = Real.sqrt (2^2) := (Real.sqrt_sq (by norm_num : (0:ℝ)≤2)).symm
      _ ≤ Real.sqrt 7 := Real.sqrt_le_sqrt (by norm_num)
  constructor <;> linarith

#check fermatCurveRoots
#print axioms fermatCurveRoots
#check fermatCurveAffine
#print axioms fermatCurveAffine
#check fermatCurve_affine_fiber
#print axioms fermatCurve_affine_fiber
#check fermatCurve_affine_fibers
#print axioms fermatCurve_affine_fibers
#check FermatCurveRep
#print axioms FermatCurveRep
#check FermatCurveChart
#print axioms FermatCurveChart
#check fermatCurve_y_nonzero
#print axioms fermatCurve_y_nonzero
#check fermatCurveChartRep
#print axioms fermatCurveChartRep
#check fermatCurveNormalize
#print axioms fermatCurveNormalize
#check fermatCurve_normalize_scale
#print axioms fermatCurve_normalize_scale
#check fermatCurve_chart_unique
#print axioms fermatCurve_chart_unique
#check fermatCurve_normalization_iff
#print axioms fermatCurve_normalization_iff
#check FermatCurveProjective
#print axioms FermatCurveProjective
#check fermatCurveProjectiveEquiv
#print axioms fermatCurveProjectiveEquiv
#check fermatCurveProjectiveCard
#print axioms fermatCurveProjectiveCard
#check fermatCurve_projective_chart_count
#print axioms fermatCurve_projective_chart_count
#check fermatCubic7_root_counts
#print axioms fermatCubic7_root_counts
#check fermatCubic7_ordered_values
#print axioms fermatCubic7_ordered_values
#check fermatCubic7_affine_counts
#print axioms fermatCubic7_affine_counts
#check fermatCubic7_projective_counts
#print axioms fermatCubic7_projective_counts
#check fermatCubic7_deviation
#print axioms fermatCubic7_deviation

end MathLibrary.ClassicalNumberTheory
