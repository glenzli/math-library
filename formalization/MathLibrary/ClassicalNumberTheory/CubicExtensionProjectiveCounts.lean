import MathLibrary.ClassicalNumberTheory.CubicExtensionCountingCore
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.NormNum

/-! Exercise42.2 support only (part 2/3): actual coefficient chart bijections and actual F49/F343 projective counts. Private uncompiled draft, no acceptance before part 1 verification. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial IntermediateField
open scoped BigOperators IntermediateField
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit coefficient-domain linear polynomials whose true norm powers
on both x and t−x are ±1. This is a seven-element base-domain check only.
Math Workspace anchor: h-de55d5abb1946f23 -/
def extensionCubicGoodLinear (n : ℕ) (t : ZMod 7) : Finset (ZMod 7) :=
  Finset.univ.filter (fun a => (a^n)^2=1 ∧ ((t-a)^n)^2=1)

/-- Quadratic coefficient tuples for actual monic degree-two polynomials.
No roots in the base field ↔ irreducible by the native small-degree theorem.
The additional two coefficient expressions are actually P(0),P(t).
Math Workspace anchor: h-de55d5abb1946f23 -/
def extensionCubicGoodQuad (t : ZMod 7) : Finset (ZMod 7 × ZMod 7) :=
  Finset.univ.filter (fun a => a.1^2=1 ∧ (t^2+a.2*t+a.1)^2=1 ∧
    ∀ z : ZMod 7,z^2+a.2*z+a.1≠0)

/-- Cubic coefficient tuples for actual monic degree-three polynomials.
The square of the norm's sign is one, so both evaluations must square to one.
No roots is exactly irreducibility for a genuine monic cubic.
Math Workspace anchor: h-de55d5abb1946f23 -/
def extensionCubicGoodCubic (t : ZMod 7) : Finset (ZMod 7 × ZMod 7 × ZMod 7) :=
  Finset.univ.filter (fun a => a.1^2=1 ∧ (t^3+a.2.2*t^2+a.2.1*t+a.1)^2=1 ∧
    ∀ z : ZMod 7,z^3+a.2.2*z^2+a.2.1*z+a.1≠0)

/-- Exact bounded base-field coefficient computations. The cubic count
splits by the two possible nonzero constant coefficients, so each
finite kernel computation traverses only the 49 remaining tuples.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_coefficient_tuple_counts :
    (extensionCubicGoodLinear 2 1).card=0 ∧ (extensionCubicGoodQuad 1).card=3 ∧
    (extensionCubicGoodLinear 3 1).card=5 ∧ (extensionCubicGoodCubic 1).card=10 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  let S (a : ZMod 7) : Finset (ZMod 7 × ZMod 7) :=
    Finset.univ.filter (fun b => (1+b.2+b.1+a)^2=1 ∧
      ∀ z : ZMod 7,z^3+b.2*z^2+b.1*z+a≠0)
  have hpos : (S 1).card=6 := by decide
  have hneg : (S (-1)).card=4 := by decide
  have hset : extensionCubicGoodCubic 1 =
      (S 1).image (fun b => ((1:ZMod 7),b)) ∪ (S (-1)).image (fun b => ((-1:ZMod 7),b)) := by
    ext x
    rcases x with ⟨a,b⟩
    constructor
    · intro hx
      have hx' := (Finset.mem_filter.mp hx).2
      rcases hx' with ⟨ha,hval,hroot⟩
      change a^2=1 at ha
      rcases sq_eq_one_iff.mp ha with h|h
      · subst a
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hval,hroot⟩,rfl⟩))
      · subst a
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hval,hroot⟩,rfl⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hx
        have hc' := (Finset.mem_filter.mp hc).2
        have ha : a=(1:ZMod 7) := (congrArg Prod.fst he).symm
        have hb : b=c := (congrArg Prod.snd he).symm
        subst a
        subst b
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by simpa using hc'.1,hc'.2⟩
      · obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hx
        have hc' := (Finset.mem_filter.mp hc).2
        have ha : a=(-1:ZMod 7) := (congrArg Prod.fst he).symm
        have hb : b=c := (congrArg Prod.snd he).symm
        subst a
        subst b
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by simpa using hc'.1,hc'.2⟩
  have hdis : Disjoint ((S 1).image (fun b => ((1:ZMod 7),b))) ((S (-1)).image (fun b => ((-1:ZMod 7),b))) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzn
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hz
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hzn
    have he : (1:ZMod 7)= -1 := congrArg Prod.fst (hb.trans hc.symm)
    exact (by decide : (1:ZMod 7)≠ -1) he
  rw [hset,Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),hpos,hneg]

/-- Native minimal polynomials with the two norm tests and prescribed
actual degree, as a literal filtered finite subset.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicGoodPolyDegree (n d : ℕ) [Fintype (GaloisField 7 n)]
    (t : ZMod 7) : Finset (Polynomial (ZMod 7)) := by
  classical
  exact (extensionCubicGoodPolys n t).filter (fun f => f.natDegree=d)

/-- Complete member criterion retaining native irreducibility,
nonzero constant, degree divisibility and the norm-square tests.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicGoodPolyDegree_mem (n d : ℕ) [Fintype (GaloisField 7 n)]
    (hn : n≠0) (t : ZMod 7) (P : Polynomial (ZMod 7)) :
    P∈extensionCubicGoodPolyDegree n d t ↔
      P.Monic ∧ Irreducible P ∧ P.coeff 0≠0 ∧ P.natDegree∣n ∧
      (((-1)^P.natDegree*P.coeff 0)^(n/P.natDegree))^2=1 ∧
      (P.eval t)^(2*(n/P.natDegree))=1 ∧ P.natDegree=d := by
  classical
  unfold extensionCubicGoodPolyDegree extensionCubicGoodPolys
  rw [Finset.mem_filter,Finset.mem_filter,hdLiftMinpolys_mem 7 n hn]
  tauto

/-- For native prime extension degree n, each nonzero actual element has
minimal polynomial of degree 1 or n, with exact multiplicity respectively.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_goodValues_prime (n : ℕ) [Fintype (GaloisField 7 n)]
    (hn : Nat.Prime n) (t : ZMod 7) :
    (extensionCubicGoodValues n t).card =
      (extensionCubicGoodPolyDegree n 1 t).card+n*(extensionCubicGoodPolyDegree n n t).card := by
  classical
  have hd : extensionCubicGoodPolys n t =
      extensionCubicGoodPolyDegree n 1 t ∪ extensionCubicGoodPolyDegree n n t := by
    ext P
    simp only [extensionCubicGoodPolyDegree,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro hP
      have hdiv := ((hdLiftMinpolys_mem 7 n hn.ne_zero P).mp (Finset.mem_filter.mp hP).1).2.2.2
      rcases (Nat.dvd_prime hn).mp hdiv with h|h
      · exact Or.inl ⟨hP,h⟩
      · exact Or.inr ⟨hP,h⟩
    · rintro (h|h)
      · exact h.1
      · exact h.1
  have hdis : Disjoint (extensionCubicGoodPolyDegree n 1 t) (extensionCubicGoodPolyDegree n n t) := by
    apply Finset.disjoint_left.mpr
    intro P h1 h2
    have hP1 := (Finset.mem_filter.mp h1).2
    have hP2 := (Finset.mem_filter.mp h2).2
    exact hn.ne_one (hP2.symm.trans hP1)
  rw [extensionCubic_goodValues_card n hn.ne_zero t,hd,Finset.sum_union hdis]
  have h1 : (∑ P ∈ extensionCubicGoodPolyDegree n 1 t,P.natDegree) =
      (extensionCubicGoodPolyDegree n 1 t).card := by
    calc
      _ = ∑ _P ∈ extensionCubicGoodPolyDegree n 1 t,(1:ℕ) := by
        apply Finset.sum_congr rfl
        intro P hP
        exact (Finset.mem_filter.mp hP).2
      _ = _ := by simp
  have hn' : (∑ P ∈ extensionCubicGoodPolyDegree n n t,P.natDegree)=
      n*(extensionCubicGoodPolyDegree n n t).card := by
    calc
      _ = ∑ _P ∈ extensionCubicGoodPolyDegree n n t,n := by
        apply Finset.sum_congr rfl
        intro P hP
        exact (Finset.mem_filter.mp hP).2
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl),Nat.mul_comm]
  rw [h1,hn']

/-- The actual coordinate polynomial of the degree-one base-field chart.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicLinearPoly (a : ZMod 7) : Polynomial (ZMod 7) := X-C a

/-- The actual monic linear polynomial chart is injective by the constant coefficient.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicLinearPoly_injective : Function.Injective extensionCubicLinearPoly := by
  intro a b h
  have hc := congrArg (fun P : Polynomial (ZMod 7) => P.coeff 0) h
  simpa [extensionCubicLinearPoly] using hc

/-- Exact membership in the actual base-field linear polynomial chart;
both norm tests are the true n-th powers of the linear root and its translate.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicLinearPoly_mem (n : ℕ) [Fintype (GaloisField 7 n)] (hn : n≠0)
    (t a : ZMod 7) : extensionCubicLinearPoly a∈extensionCubicGoodPolyDegree n 1 t ↔
      a∈extensionCubicGoodLinear n t := by
  classical
  have hdeg : (extensionCubicLinearPoly a).natDegree=1 := natDegree_X_sub_C a
  have hm : (extensionCubicLinearPoly a).Monic := monic_X_sub_C a
  have hi : Irreducible (extensionCubicLinearPoly a) := irreducible_X_sub_C a
  have hc : (extensionCubicLinearPoly a).coeff 0= -a := by simp [extensionCubicLinearPoly]
  have he : (extensionCubicLinearPoly a).eval t=t-a := by simp [extensionCubicLinearPoly]
  rw [extensionCubicGoodPolyDegree_mem n 1 hn,extensionCubicGoodLinear,Finset.mem_filter]
  rw [hdeg,hc,he,Nat.div_one,Nat.mul_comm 2 n,pow_mul]
  simp only [hm,hi,true_and,one_dvd,neg_ne_zero,pow_one,neg_one_mul,neg_neg,
    Finset.mem_univ,and_true]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_,h⟩
    intro ha
    subst a
    simp [hn] at h

/-- The coefficient chart covers every actual degree-one eligible
irreducible, with its unique base-field root.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_linear_chart (n : ℕ) [Fintype (GaloisField 7 n)] (hn : n≠0)
    (t : ZMod 7) : extensionCubicGoodPolyDegree n 1 t=
      (extensionCubicGoodLinear n t).image extensionCubicLinearPoly := by
  classical
  ext P
  constructor
  · intro hP
    have hm := (extensionCubicGoodPolyDegree_mem n 1 hn t P).mp hP
    let a := -P.coeff 0
    have hp : P=extensionCubicLinearPoly a := by
      calc
        P = X+C (P.coeff 0) := hm.1.eq_X_add_C hm.2.2.2.2.2.2
        _ = extensionCubicLinearPoly a := by
          change _ = X-C (-P.coeff 0)
          rw [C_neg,sub_neg_eq_add]
    refine Finset.mem_image.mpr ⟨a,?_,hp.symm⟩
    apply (extensionCubicLinearPoly_mem n hn t a).mp
    rwa [←hp]
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (extensionCubicLinearPoly_mem n hn t a).mpr ha

/-- Exact cardinal preservation under the native linear polynomial chart.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_linear_chart_card (n : ℕ) [Fintype (GaloisField 7 n)] (hn : n≠0)
    (t : ZMod 7) : (extensionCubicGoodPolyDegree n 1 t).card=(extensionCubicGoodLinear n t).card := by
  classical
  rw [extensionCubic_linear_chart n hn t,Finset.card_image_of_injective _ extensionCubicLinearPoly_injective]

/-- Actual monic quadratic with precisely the two supplied coefficients.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicQuadPoly (a : ZMod 7 × ZMod 7) : Polynomial (ZMod 7) :=
  X^2+C a.2*X+C a.1

/-- Native coefficient identity in every degree, genuine degree and
monicity of the quadratic chart.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicQuadPoly_coeff (a : ZMod 7 × ZMod 7) (j : ℕ) :
    (extensionCubicQuadPoly a).coeff j =
      (if j=2 then 1 else 0)+(if j=1 then a.2 else 0)+(if j=0 then a.1 else 0) := by
  simp only [extensionCubicQuadPoly,coeff_add,coeff_X_pow,coeff_C_mul_X,coeff_C]

/-- Actual chart degree and monic condition, no assumed irreducibility.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicQuadPoly_monic (a : ZMod 7 × ZMod 7) :
    (extensionCubicQuadPoly a).Monic ∧ (extensionCubicQuadPoly a).natDegree=2 := by
  have hc : (extensionCubicQuadPoly a).coeff 2=1 := by rw [extensionCubicQuadPoly_coeff]; simp
  have hle : (extensionCubicQuadPoly a).natDegree≤2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [extensionCubicQuadPoly_coeff]
    simp only [if_neg (show j≠2 by omega),if_neg (show j≠1 by omega),if_neg (show j≠0 by omega),add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 2 hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

/-- Exact evaluation of this actual coefficient polynomial.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicQuadPoly_eval (a : ZMod 7 × ZMod 7) (z : ZMod 7) :
    (extensionCubicQuadPoly a).eval z=z^2+a.2*z+a.1 := by
  simp [extensionCubicQuadPoly]

/-- True degree-two irreducibility iff the genuine base-domain polynomial
has no root, not an empirical test of extension element membership.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicQuadPoly_irreducible (a : ZMod 7 × ZMod 7) :
    Irreducible (extensionCubicQuadPoly a) ↔ ∀ z : ZMod 7,z^2+a.2*z+a.1≠0 := by
  obtain ⟨hm,hd⟩ := extensionCubicQuadPoly_monic a
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by simpa only [hd] using (show (2:ℕ)≤2 by decide))
    (by simpa only [hd] using (show (2:ℕ)≤3 by decide)),
    Multiset.eq_zero_iff_forall_notMem]
  simp only [Polynomial.mem_roots hm.ne_zero,Polynomial.IsRoot,extensionCubicQuadPoly_eval]

/-- The actual coefficient chart is injective by its two native coefficients.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicQuadPoly_injective : Function.Injective extensionCubicQuadPoly := by
  intro a b h
  apply Prod.ext
  · have hc := congrArg (fun P : Polynomial (ZMod 7) => P.coeff 0) h
    simpa [extensionCubicQuadPoly_coeff] using hc
  · have hc := congrArg (fun P : Polynomial (ZMod 7) => P.coeff 1) h
    simpa [extensionCubicQuadPoly_coeff] using hc

/-- Exhaustiveness on every actual monic quadratic follows the native
monomial expansion, taking the actual coefficients as inverse coordinates.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicQuadPoly_exhaustive (P : Polynomial (ZMod 7)) (hm : P.Monic)
    (hd : P.natDegree=2) : P=extensionCubicQuadPoly (P.coeff 0,P.coeff 1) := by
  calc
    P = X^2+∑ j ∈ Finset.range 2,C (P.coeff j)*X^j := by simpa only [hd] using hm.as_sum
    _ = _ := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,mul_one,pow_one,zero_add,extensionCubicQuadPoly]
      ring

/-- Native minpoly eligibility at degree 2 is exactly the real coefficient
predicate; both norm squares account for the actual polynomial evaluations.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicQuadPoly_mem [Fintype (GaloisField 7 2)] (t : ZMod 7)
    (a : ZMod 7 × ZMod 7) : extensionCubicQuadPoly a∈extensionCubicGoodPolyDegree 2 2 t ↔
      a∈extensionCubicGoodQuad t := by
  classical
  obtain ⟨hm,hd⟩ := extensionCubicQuadPoly_monic a
  have hc : (extensionCubicQuadPoly a).coeff 0=a.1 := by rw [extensionCubicQuadPoly_coeff]; simp
  rw [extensionCubicGoodPolyDegree_mem 2 2 (by decide),extensionCubicQuadPoly_irreducible,hd,hc,
    extensionCubicQuadPoly_eval,extensionCubicGoodQuad,Finset.mem_filter]
  simp only [hm,true_and,dvd_rfl,Nat.div_self (by decide : 0<(2:ℕ)),pow_one,mul_one,
    Finset.mem_univ,and_true]
  constructor
  · rintro ⟨hR,_,h0,hT⟩
    exact ⟨by simpa using h0,hT,hR⟩
  · rintro ⟨h0,hT,hR⟩
    refine ⟨hR,?_,by simpa using h0,hT⟩
    intro h; simp [h] at h0

/-- Exact equality of actual eligible quadratic polynomials with the
finite coefficient chart image, preserving the whole degree-two scope.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_quad_chart [Fintype (GaloisField 7 2)] (t : ZMod 7) :
    extensionCubicGoodPolyDegree 2 2 t=(extensionCubicGoodQuad t).image extensionCubicQuadPoly := by
  classical
  ext P
  constructor
  · intro hP
    have hm := (extensionCubicGoodPolyDegree_mem 2 2 (by decide) t P).mp hP
    have hE := extensionCubicQuadPoly_exhaustive P hm.1 hm.2.2.2.2.2.2
    refine Finset.mem_image.mpr ⟨(P.coeff 0,P.coeff 1),?_,hE.symm⟩
    apply (extensionCubicQuadPoly_mem t _).mp
    rwa [←hE]
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (extensionCubicQuadPoly_mem t a).mpr ha

/-- Exact cardinal transfer from the actual native quadratic families.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_quad_chart_card [Fintype (GaloisField 7 2)] (t : ZMod 7) :
    (extensionCubicGoodPolyDegree 2 2 t).card=(extensionCubicGoodQuad t).card := by
  classical
  rw [extensionCubic_quad_chart t,Finset.card_image_of_injective _ extensionCubicQuadPoly_injective]

/-- Actual monic cubic with genuine ordered coefficient triple.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicCubicPoly (a : ZMod 7 × ZMod 7 × ZMod 7) : Polynomial (ZMod 7) :=
  X^3+C a.2.2*X^2+C a.2.1*X+C a.1

/-- Explicit native coefficient formula for every degree of the cubic chart.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicCubicPoly_coeff (a : ZMod 7 × ZMod 7 × ZMod 7) (j : ℕ) :
    (extensionCubicCubicPoly a).coeff j =
      (if j=3 then 1 else 0)+(if j=2 then a.2.2 else 0)+
        (if j=1 then a.2.1 else 0)+(if j=0 then a.1 else 0) := by
  simp only [extensionCubicCubicPoly,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]

/-- Actual degree and monicity for every native cubic chart value.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicCubicPoly_monic (a : ZMod 7 × ZMod 7 × ZMod 7) :
    (extensionCubicCubicPoly a).Monic ∧ (extensionCubicCubicPoly a).natDegree=3 := by
  have hc : (extensionCubicCubicPoly a).coeff 3=1 := by rw [extensionCubicCubicPoly_coeff]; simp
  have hle : (extensionCubicCubicPoly a).natDegree≤3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [extensionCubicCubicPoly_coeff]
    simp only [if_neg (show j≠3 by omega),if_neg (show j≠2 by omega),
      if_neg (show j≠1 by omega),if_neg (show j≠0 by omega),add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 3 hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

/-- Actual evaluation in the base-field cubic coefficient coordinates.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicCubicPoly_eval (a : ZMod 7 × ZMod 7 × ZMod 7) (z : ZMod 7) :
    (extensionCubicCubicPoly a).eval z=z^3+a.2.2*z^2+a.2.1*z+a.1 := by
  simp [extensionCubicCubicPoly]

/-- The true small-degree irreducibility criterion for the actual cubic.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicCubicPoly_irreducible (a : ZMod 7 × ZMod 7 × ZMod 7) :
    Irreducible (extensionCubicCubicPoly a) ↔ ∀ z : ZMod 7,z^3+a.2.2*z^2+a.2.1*z+a.1≠0 := by
  obtain ⟨hm,hd⟩ := extensionCubicCubicPoly_monic a
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by simpa only [hd] using (show (2:ℕ)≤3 by decide))
    (by simpa only [hd] using (show (3:ℕ)≤3 by decide)),Multiset.eq_zero_iff_forall_notMem]
  simp only [Polynomial.mem_roots hm.ne_zero,Polynomial.IsRoot,extensionCubicCubicPoly_eval]

/-- The native cubic coordinate map is injective, by its three actual coefficients.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicCubicPoly_injective : Function.Injective extensionCubicCubicPoly := by
  intro a b h
  apply Prod.ext
  · have hc := congrArg (fun P : Polynomial (ZMod 7) => P.coeff 0) h
    simpa [extensionCubicCubicPoly_coeff] using hc
  · apply Prod.ext
    · have hc := congrArg (fun P : Polynomial (ZMod 7) => P.coeff 1) h
      simpa [extensionCubicCubicPoly_coeff] using hc
    · have hc := congrArg (fun P : Polynomial (ZMod 7) => P.coeff 2) h
      simpa [extensionCubicCubicPoly_coeff] using hc

/-- Every genuine monic degree-three polynomial is exactly this chart
with the native three coefficients as inverse coordinates.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicCubicPoly_exhaustive (P : Polynomial (ZMod 7)) (hm : P.Monic)
    (hd : P.natDegree=3) : P=extensionCubicCubicPoly (P.coeff 0,P.coeff 1,P.coeff 2) := by
  calc
    P = X^3+∑ j ∈ Finset.range 3,C (P.coeff j)*X^j := by simpa only [hd] using hm.as_sum
    _ = _ := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,mul_one,pow_one,zero_add,extensionCubicCubicPoly]
      ring

/-- Actual eligible degree-three minimal polynomials correspond precisely
to the coefficient predicate of the original native field, including
nonzero constant and no base root. Both norm squares are exact evaluations.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicCubicPoly_mem [Fintype (GaloisField 7 3)] (t : ZMod 7)
    (a : ZMod 7 × ZMod 7 × ZMod 7) : extensionCubicCubicPoly a∈extensionCubicGoodPolyDegree 3 3 t ↔
      a∈extensionCubicGoodCubic t := by
  classical
  obtain ⟨hm,hd⟩ := extensionCubicCubicPoly_monic a
  have hc : (extensionCubicCubicPoly a).coeff 0=a.1 := by rw [extensionCubicCubicPoly_coeff]; simp
  rw [extensionCubicGoodPolyDegree_mem 3 3 (by decide),extensionCubicCubicPoly_irreducible,hd,hc,
    extensionCubicCubicPoly_eval,extensionCubicGoodCubic,Finset.mem_filter]
  simp only [hm,true_and,dvd_rfl,Nat.div_self (by decide : 0<(3:ℕ)),pow_one,mul_one,
    Finset.mem_univ,and_true]
  simp only [show (-1:ZMod 7)^3= -1 by decide,neg_one_mul,neg_sq]
  constructor
  · rintro ⟨hR,_,h0,hT⟩
    exact ⟨h0,hT,hR⟩
  · rintro ⟨h0,hT,hR⟩
    refine ⟨hR,?_,h0,hT⟩
    intro h; simp [h] at h0

/-- Actual native degree-three eligible family equals the coefficient chart
image, not an arbitrary selection of polynomials from the base field.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_cubic_chart [Fintype (GaloisField 7 3)] (t : ZMod 7) :
    extensionCubicGoodPolyDegree 3 3 t=(extensionCubicGoodCubic t).image extensionCubicCubicPoly := by
  classical
  ext P
  constructor
  · intro hP
    have hm := (extensionCubicGoodPolyDegree_mem 3 3 (by decide) t P).mp hP
    have hE := extensionCubicCubicPoly_exhaustive P hm.1 hm.2.2.2.2.2.2
    refine Finset.mem_image.mpr ⟨(P.coeff 0,P.coeff 1,P.coeff 2),?_,hE.symm⟩
    apply (extensionCubicCubicPoly_mem t _).mp
    rwa [←hE]
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (extensionCubicCubicPoly_mem t a).mpr ha

/-- Exact cardinal transport from the genuinely eligible native cubics.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_cubic_chart_card [Fintype (GaloisField 7 3)] (t : ZMod 7) :
    (extensionCubicGoodPolyDegree 3 3 t).card=(extensionCubicGoodCubic t).card := by
  classical
  rw [extensionCubic_cubic_chart t,Finset.card_image_of_injective _ extensionCubicCubicPoly_injective]

/-- Actual common-cube counts in both native extension fields, by actual
minpoly fibers and precisely the bounded base-field coordinate counts.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_common_values_one [Fintype (GaloisField 7 2)] [Fintype (GaloisField 7 3)] :
    (extensionCubicGoodValues 2 1).card=6 ∧ (extensionCubicGoodValues 3 1).card=35 := by
  constructor
  · rw [extensionCubic_goodValues_prime 2 (by decide),extensionCubic_linear_chart_card 2 (by decide),
      extensionCubic_quad_chart_card,extensionCubic_coefficient_tuple_counts.1,
      extensionCubic_coefficient_tuple_counts.2.1]
  · rw [extensionCubic_goodValues_prime 3 (by decide),extensionCubic_linear_chart_card 3 (by decide),
      extensionCubic_cubic_chart_card,extensionCubic_coefficient_tuple_counts.2.2.1,
      extensionCubic_coefficient_tuple_counts.2.2.2]

/-- Independent actual pointwise count of the cube-value fiber product
for t=1. The two boundary fibers contribute three each; all common nonzero
cube values contribute exactly nine, by the true norm-square criterion.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_affine_fiber_weight_one (n : ℕ) [Fintype (GaloisField 7 n)]
    [DecidableEq (GaloisField 7 n)] (x : GaloisField 7 n) :
    (extensionCubicRoots (GaloisField 7 n) x).card *
      (extensionCubicRoots (GaloisField 7 n) (1-x)).card =
        (if x=0 then 3 else 0)+(if x=1 then 3 else 0)+
          (if x∈extensionCubicGoodValues n 1 then 9 else 0) := by
  classical
  rw [extensionCubic_root_count,extensionCubic_root_count]
  have hm : x∈extensionCubicGoodValues n 1 ↔
      (Algebra.norm (ZMod 7) x)^2=1 ∧ (Algebra.norm (ZMod 7) (1-x))^2=1 := by
    simp [extensionCubicGoodValues]
  simp only [hm]
  by_cases h0 : x=0
  · subst x
    simp
  by_cases h1 : x=1
  · subst x
    simp
  have hx : 1-x≠0 := sub_ne_zero.mpr (fun h => h1 h.symm)
  by_cases ha : (Algebra.norm (ZMod 7) x)^2=1 <;>
    by_cases hb : (Algebra.norm (ZMod 7) (1-x))^2=1 <;>
    simp [h0,h1,hx,ha,hb]

/-- Summation of the genuine affine root fibers. The two boundaries are
explicit and distinct; the common-cube contribution is the actual weighted
cardinality after finite filter transport, not an assumed zeta relation.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_affine_one (n : ℕ) [Fintype (GaloisField 7 n)]
    [DecidableEq (GaloisField 7 n)] :
    (extensionCubicAffine (GaloisField 7 n) 1).card=9*(extensionCubicGoodValues n 1).card+6 := by
  classical
  rw [extensionCubic_affine_fibers]
  simp_rw [extensionCubic_affine_fiber_weight_one n]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have h0 : (∑ x : GaloisField 7 n,if x=0 then (3:ℕ) else 0)=3 := by simp
  have h1 : (∑ x : GaloisField 7 n,if x=1 then (3:ℕ) else 0)=3 := by simp
  have hc : (∑ x : GaloisField 7 n,if x∈extensionCubicGoodValues n 1 then (9:ℕ) else 0)=
      9*(extensionCubicGoodValues n 1).card := by
    rw [←Finset.sum_filter]
    have hset : (Finset.univ : Finset (GaloisField 7 n)).filter
        (fun x => x∈extensionCubicGoodValues n 1)=extensionCubicGoodValues n 1 := by
      ext u
      simp
    rw [hset,Finset.sum_const_nat (fun _ _ => rfl),Nat.mul_comm]
  rw [h0,h1,hc]
  omega

/-- Actual infinity chart always has exactly three points for the cubic
curve in this extension: −1 is a cube and is nonzero.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_infinity_count (n : ℕ) [Fintype (GaloisField 7 n)]
    [DecidableEq (GaloisField 7 n)] : (extensionCubicRoots (GaloisField 7 n) (-1)).card=3 := by
  have hs : (Algebra.norm (ZMod 7) (-1:GaloisField 7 n))^2=1 := by rw [←map_pow]; simp
  rw [extensionCubic_root_count,if_neg (neg_ne_zero.mpr one_ne_zero),if_pos hs]

/-- The requested actual projective quotient count in the canonical
extension field over F7, using the literal original homogeneous curve.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicPoints (n : ℕ) (t : ZMod 7) : ℕ :=
  letI : Fintype (GaloisField 7 n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 n) := Classical.decEq _
  extensionCubicProjectiveCard (GaloisField 7 n) (algebraMap (ZMod 7) (GaloisField 7 n) t)

/-- Independent actual projective counts N₂ and N₃, via native finite-field
minpoly fibers, exact coefficient charts and true affine/infinity counts.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_points_one : extensionCubicPoints 2 1=63 ∧ extensionCubicPoints 3 1=324 := by
  letI : Fintype (GaloisField 7 2) := Fintype.ofFinite _
  letI : Fintype (GaloisField 7 3) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 2) := Classical.decEq _
  letI : DecidableEq (GaloisField 7 3) := Classical.decEq _
  unfold extensionCubicPoints
  simp only [map_one]
  rw [extensionCubic_projective_chart_count,extensionCubic_projective_chart_count,
    extensionCubic_affine_one,extensionCubic_affine_one,
    extensionCubic_infinity_count,extensionCubic_infinity_count,
    extensionCubic_common_values_one.1,extensionCubic_common_values_one.2]
  decide


#check extensionCubicGoodLinear
#print axioms extensionCubicGoodLinear
#check extensionCubicGoodQuad
#print axioms extensionCubicGoodQuad
#check extensionCubicGoodCubic
#print axioms extensionCubicGoodCubic
#check extensionCubic_coefficient_tuple_counts
#print axioms extensionCubic_coefficient_tuple_counts
#check extensionCubicGoodPolyDegree
#print axioms extensionCubicGoodPolyDegree
#check extensionCubicGoodPolyDegree_mem
#print axioms extensionCubicGoodPolyDegree_mem
#check extensionCubic_goodValues_prime
#print axioms extensionCubic_goodValues_prime
#check extensionCubicLinearPoly
#print axioms extensionCubicLinearPoly
#check extensionCubicLinearPoly_injective
#print axioms extensionCubicLinearPoly_injective
#check extensionCubicLinearPoly_mem
#print axioms extensionCubicLinearPoly_mem
#check extensionCubic_linear_chart
#print axioms extensionCubic_linear_chart
#check extensionCubic_linear_chart_card
#print axioms extensionCubic_linear_chart_card
#check extensionCubicQuadPoly
#print axioms extensionCubicQuadPoly
#check extensionCubicQuadPoly_coeff
#print axioms extensionCubicQuadPoly_coeff
#check extensionCubicQuadPoly_monic
#print axioms extensionCubicQuadPoly_monic
#check extensionCubicQuadPoly_eval
#print axioms extensionCubicQuadPoly_eval
#check extensionCubicQuadPoly_irreducible
#print axioms extensionCubicQuadPoly_irreducible
#check extensionCubicQuadPoly_injective
#print axioms extensionCubicQuadPoly_injective
#check extensionCubicQuadPoly_exhaustive
#print axioms extensionCubicQuadPoly_exhaustive
#check extensionCubicQuadPoly_mem
#print axioms extensionCubicQuadPoly_mem
#check extensionCubic_quad_chart
#print axioms extensionCubic_quad_chart
#check extensionCubic_quad_chart_card
#print axioms extensionCubic_quad_chart_card
#check extensionCubicCubicPoly
#print axioms extensionCubicCubicPoly
#check extensionCubicCubicPoly_coeff
#print axioms extensionCubicCubicPoly_coeff
#check extensionCubicCubicPoly_monic
#print axioms extensionCubicCubicPoly_monic
#check extensionCubicCubicPoly_eval
#print axioms extensionCubicCubicPoly_eval
#check extensionCubicCubicPoly_irreducible
#print axioms extensionCubicCubicPoly_irreducible
#check extensionCubicCubicPoly_injective
#print axioms extensionCubicCubicPoly_injective
#check extensionCubicCubicPoly_exhaustive
#print axioms extensionCubicCubicPoly_exhaustive
#check extensionCubicCubicPoly_mem
#print axioms extensionCubicCubicPoly_mem
#check extensionCubic_cubic_chart
#print axioms extensionCubic_cubic_chart
#check extensionCubic_cubic_chart_card
#print axioms extensionCubic_cubic_chart_card
#check extensionCubic_common_values_one
#print axioms extensionCubic_common_values_one
#check extensionCubic_affine_fiber_weight_one
#print axioms extensionCubic_affine_fiber_weight_one
#check extensionCubic_affine_one
#print axioms extensionCubic_affine_one
#check extensionCubic_infinity_count
#print axioms extensionCubic_infinity_count
#check extensionCubicPoints
#print axioms extensionCubicPoints
#check extensionCubic_points_one
#print axioms extensionCubic_points_one

end MathLibrary.ClassicalNumberTheory
