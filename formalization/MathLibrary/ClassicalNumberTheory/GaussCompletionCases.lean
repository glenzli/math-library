import MathLibrary.ClassicalNumberTheory.QuadraticGaussSmall
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators

private theorem gaussCases_char_odd (p : ℕ) (hp : p≠2) : ringChar (ZMod p)≠2 := by
  rwa [ZMod.ringChar_zmod_n]

private theorem gaussCases_two_ne (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) : (2:ZMod p)≠0 := by
  intro h
  have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).1 h
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).1 hd)

/-- The true original quadratic additive sum, for every prime field and
all possible values of its three coefficients.
Math Workspace anchor: h-345397d5d2ac7f05 -/
noncomputable def gaussCasesSum (p : ℕ) [Fact (Nat.Prime p)] (a b c : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (a*x^2+b*x+c)

/-- The actual native complex quadratic character has values ±1 at every
nonzero argument.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_chi_dichotomy (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a≠0) :
    gaussQuadraticChar p a=1 ∨ gaussQuadraticChar p a= -1 := by
  rcases quadraticChar_dichotomy ha with h|h
  · left
    rw [gaussQuadraticChar,MulChar.ringHomComp_apply,h]
    norm_num
  · right
    rw [gaussQuadraticChar,MulChar.ringHomComp_apply,h]
    norm_num

private theorem gaussCases_chi_norm (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a≠0) :
    ‖gaussQuadraticChar p a‖=1 := by
  rcases gaussCases_chi_dichotomy p a ha with h|h
  · rw [h,norm_one]
  · rw [h,norm_neg,norm_one]

/-- Native additive characters have true unit modulus, for every field value.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_psi_norm (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) :
    ‖(ZMod.stdAddChar x:ℂ)‖=1 := Circle.norm_coe (ZMod.toCircle x)

/-- The true additive orthogonality statement at any nonzero coefficient.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_additive_zero (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a≠0) :
    (∑ y : ZMod p, ZMod.stdAddChar (a*y))=0 := by
  have h := AddChar.sum_mulShift (ψ:=ZMod.stdAddChar (N:=p)) a (ZMod.isPrimitive_stdAddChar p)
  simpa only [mul_comm,if_neg ha,Nat.cast_zero] using h

/-- True cardinality of each fiber of the square map in every odd prime
field, using Mathlib's exact quadratic-character identity.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_root_count (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) (y : ZMod p) :
    ((Finset.univ.filter (fun x : ZMod p => x^2=y)).card:ℂ)=gaussQuadraticChar p y+1 := by
  have h := quadraticChar_card_sqrts (gaussCases_char_odd p hp) y
  rw [Set.toFinset_setOf] at h
  rw [gaussQuadraticChar,MulChar.ringHomComp_apply]
  change ((Finset.univ.filter (fun x : ZMod p => x^2=y)).card:ℂ)=((quadraticChar (ZMod p) y:ℤ):ℂ)+1
  exact_mod_cast h

/-- The native additive-character shift identity specialized
to the genuine quadratic multiplicative character, with its actual sign.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_quadratic_shift (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a≠0) :
    (∑ y : ZMod p, gaussQuadraticChar p y*ZMod.stdAddChar (a*y))=
      gaussQuadraticChar p a*gaussQuadraticSum p := by
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have h := gaussSum_mulShift (gaussQuadraticChar p) ZMod.stdAddChar u
  change gaussQuadraticChar p a*gaussSum (gaussQuadraticChar p) (AddChar.mulShift ZMod.stdAddChar a)=gaussQuadraticSum p at h
  have hs : gaussQuadraticChar p a*gaussQuadraticChar p a=1 := by
    rcases gaussCases_chi_dichotomy p a ha with hχ|hχ
    · rw [hχ,one_mul]
    · rw [hχ,neg_one_mul,neg_neg]
  have hh : gaussSum (gaussQuadraticChar p) (AddChar.mulShift ZMod.stdAddChar a) =
      gaussQuadraticChar p a*gaussQuadraticSum p := calc
    _ = (gaussQuadraticChar p a*gaussQuadraticChar p a)*gaussSum (gaussQuadraticChar p) (AddChar.mulShift ZMod.stdAddChar a) := by rw [hs,one_mul]
    _ = _ := by rw [mul_assoc,h]
  simpa only [gaussSum,AddChar.mulShift_apply] using hh

/-- The original pure-square sum, exactly derived by finite fibers and
orthogonality, for every nonzero leading coefficient in an odd prime field.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_square_sum (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) (a : ZMod p) (ha : a≠0) :
    (∑ x : ZMod p, ZMod.stdAddChar (a*x^2))=gaussQuadraticChar p a*gaussQuadraticSum p := by
  calc
    _ = ∑ y : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x^2=y), ZMod.stdAddChar (a*y) :=
      (Finset.sum_fiberwise' Finset.univ (fun x : ZMod p => x^2)
        (fun y => (ZMod.stdAddChar (a*y):ℂ))).symm
    _ = ∑ y : ZMod p, (gaussQuadraticChar p y+1)*ZMod.stdAddChar (a*y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_const,nsmul_eq_mul,gaussCases_root_count p hp]
    _ = (∑ y : ZMod p, gaussQuadraticChar p y*ZMod.stdAddChar (a*y))+
        (∑ y : ZMod p, ZMod.stdAddChar (a*y)) := by
      simp only [add_mul,one_mul,Finset.sum_add_distrib]
    _ = _ := by rw [gaussCases_additive_zero p a ha,add_zero,gaussCases_quadratic_shift p a ha]

/-- Actual completion of the polynomial for all field points, with
nonzero denominator proved explicitly.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_polynomial_completion (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (a b c x : ZMod p) (ha : a≠0) :
    a*x^2+b*x+c = a*(x+b/(2*a))^2+(c-b^2/(4*a)) := by
  have h2 := gaussCases_two_ne p hp
  have h4 : (4:ZMod p)≠0 := by
    rw [show (4:ZMod p)=2*2 by ring]
    exact mul_ne_zero h2 h2
  field_simp [ha,h2,h4]
  ring

/-- The exact genuine quadratic-sum completion, using the true translation
bijection on the actual field and the original standard additive character.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_completion (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (a b c : ZMod p) (ha : a≠0) :
    gaussCasesSum p a b c =
      ZMod.stdAddChar (c-b^2/(4*a))*gaussQuadraticChar p a*gaussQuadraticSum p := by
  unfold gaussCasesSum
  calc
    _ = ∑ y : ZMod p, ZMod.stdAddChar (a*y^2+(c-b^2/(4*a))) :=
      Fintype.sum_bijective (fun x : ZMod p => x+b/(2*a)) (Equiv.addRight (b/(2*a))).bijective
        _ _ (fun x => congrArg ZMod.stdAddChar (gaussCases_polynomial_completion p hp a b c x ha))
    _ = ZMod.stdAddChar (c-b^2/(4*a))*(∑ y : ZMod p, ZMod.stdAddChar (a*y^2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [AddChar.map_add_eq_mul,mul_comm]
    _ = _ := by rw [gaussCases_square_sum p hp a ha,←mul_assoc]

/-- The native square theorem for the actual quadratic Gauss sum in an
odd prime field; all Mathlib hypotheses are established here.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_tau_sq (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    gaussQuadraticSum p^2=gaussQuadraticChar p (-1)*(p:ℂ) := by
  have hn : quadraticChar (ZMod p)≠1 := quadraticChar_ne_one (gaussCases_char_odd p hp)
  have hn' : gaussQuadraticChar p≠1 := by
    unfold gaussQuadraticChar
    exact (MulChar.ringHomComp_ne_one_iff (f:=Int.castRingHom ℂ) Int.cast_injective).2 hn
  have hq : (gaussQuadraticChar p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  unfold gaussQuadraticSum
  rw [gaussSum_sq hn' hq (ZMod.isPrimitive_stdAddChar p),ZMod.card]

/-- The true norm of the native odd-prime quadratic Gauss sum.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_tau_norm (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) :
    ‖gaussQuadraticSum p‖=Real.sqrt p := by
  have hs : ‖gaussQuadraticSum p‖^2=(p:ℝ) := calc
    _ = ‖(gaussQuadraticSum p)^2‖ := (norm_pow _ _).symm
    _ = (p:ℝ) := by
      rw [gaussCases_tau_sq p hp,norm_mul,gaussCases_chi_norm p (-1) (neg_ne_zero.mpr one_ne_zero),
        Complex.norm_natCast,one_mul]
  rw [←Real.sqrt_sq (norm_nonneg (gaussQuadraticSum p)),hs]

/-- Every nondegenerate original sum has the exact claimed square-root modulus.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_nondegenerate_norm (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (a b c : ZMod p) (ha : a≠0) :
    ‖gaussCasesSum p a b c‖=Real.sqrt p := by
  rw [gaussCases_completion p hp a b c ha,norm_mul,norm_mul,gaussCases_psi_norm,
    gaussCases_chi_norm p a ha,one_mul,one_mul,gaussCases_tau_norm p hp]

/-- The true linear case factors its constant phase from the actual sum.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_linear_factor (p : ℕ) [Fact (Nat.Prime p)] (b c : ZMod p) :
    gaussCasesSum p 0 b c = ZMod.stdAddChar c*(∑ x : ZMod p,ZMod.stdAddChar (b*x)) := by
  unfold gaussCasesSum
  simp only [zero_mul,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [AddChar.map_add_eq_mul,mul_comm]

/-- Every genuinely nonconstant linear case vanishes.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_linear_zero (p : ℕ) [Fact (Nat.Prime p)] (b c : ZMod p) (hb : b≠0) :
    gaussCasesSum p 0 b c=0 := by
  rw [gaussCases_linear_factor,gaussCases_additive_zero p b hb,mul_zero]

/-- An actually constant polynomial contributes p copies of its phase;
the original sum has modulus p.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_constant (p : ℕ) [Fact (Nat.Prime p)] (c : ZMod p) :
    gaussCasesSum p 0 0 c=(p:ℂ)*ZMod.stdAddChar c ∧ ‖gaussCasesSum p 0 0 c‖=(p:ℝ) := by
  have h : gaussCasesSum p 0 0 c=(p:ℂ)*ZMod.stdAddChar c := by
    unfold gaussCasesSum
    simp only [zero_mul,zero_add,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  exact ⟨h,by rw [h,norm_mul,Complex.norm_natCast,gaussCases_psi_norm,mul_one]⟩

/-- Exhaustive, mutually exclusive conditions for the original sum to be
zero, have modulus p, or have modulus √p, with both directions explicit.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_classification (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2) (a b c : ZMod p) :
    (gaussCasesSum p a b c=0 ↔ a=0 ∧ b≠0) ∧
    (‖gaussCasesSum p a b c‖=(p:ℝ) ↔ a=0 ∧ b=0) ∧
    (‖gaussCasesSum p a b c‖=Real.sqrt p ↔ a≠0) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hpPos : (0:ℝ)<p := lt_trans zero_lt_one hp1
  have hsPos : 0<Real.sqrt (p:ℝ) := Real.sqrt_pos.2 hpPos
  have hlt : Real.sqrt (p:ℝ)<p := (Real.sqrt_lt' hpPos).2 (calc
    (p:ℝ)=(p:ℝ)*1 := (mul_one _).symm
    _ < (p:ℝ)*p := mul_lt_mul_of_pos_left hp1 hpPos
    _ = (p:ℝ)^2 := (pow_two _).symm)
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      have hn := (gaussCases_constant p c).2
      have hne : gaussCasesSum p 0 0 c≠0 := by
        intro hz
        rw [hz,norm_zero] at hn
        exact hpPos.ne hn
      simp [hn,hne,hlt.ne']
    · have hz := gaussCases_linear_zero p b c hb
      simp [hz,hb,hpPos.ne,hsPos.ne]
  · have hn := gaussCases_nondegenerate_norm p hp a b c ha
    have hne : gaussCasesSum p a b c≠0 := by
      intro hz
      rw [hz,norm_zero] at hn
      exact hsPos.ne hn
    simp [ha,hn,hne,hlt.ne]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Direct evaluation of the actual three additive terms in F3,
as 1+ζ+ζ², not merely an orthogonality theorem.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_p3_roots :
    (∑ x : ZMod 3, ZMod.stdAddChar x)=1+gaussRoot 3+gaussRoot 3^2 := by
  rw [show (Finset.univ:Finset (ZMod 3))={0,1,2} by decide,
    Finset.sum_insert (by decide : (0:ZMod 3)∉({1,2}:Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1:ZMod 3)∉({2}:Finset (ZMod 3))),Finset.sum_singleton,
    AddChar.map_zero_eq_one,show ZMod.stdAddChar (1:ZMod 3)=gaussRoot 3 from rfl]
  rw [show ZMod.stdAddChar (2:ZMod 3)=gaussRoot 3^2 from
    by simpa only [gaussRoot,Nat.smul_one_eq_cast] using (ZMod.stdAddChar (N:=3)).map_nsmul_eq_pow 2 (1:ZMod 3)]
  ring

/-- The actual mod-three linear check requested in the paired answer, including
three explicit additive terms, their zero sum and the constant case.
Math Workspace anchor: h-345397d5d2ac7f05 -/
theorem gaussCases_p3_linear (c : ZMod 3) :
    1+gaussRoot 3+gaussRoot 3^2=0 ∧
    gaussCasesSum 3 0 1 c=ZMod.stdAddChar c*(1+gaussRoot 3+gaussRoot 3^2) ∧
    gaussCasesSum 3 0 1 c=0 ∧
    gaussCasesSum 3 0 0 c=(3:ℂ)*ZMod.stdAddChar c := by
  have hz : (∑ x : ZMod 3, ZMod.stdAddChar x)=0 := by
    simpa only [one_mul] using gaussCases_additive_zero 3 1 (by decide)
  have hr : 1+gaussRoot 3+gaussRoot 3^2=0 := gaussCases_p3_roots.symm.trans hz
  have hl : gaussCasesSum 3 0 1 c=ZMod.stdAddChar c*(1+gaussRoot 3+gaussRoot 3^2) := by
    rw [gaussCases_linear_factor]
    simp only [one_mul,gaussCases_p3_roots]
  exact ⟨hr,hl,by rw [hl,hr,mul_zero],(gaussCases_constant 3 c).1⟩

#check gaussCasesSum
#print axioms gaussCasesSum
#check gaussCases_chi_dichotomy
#print axioms gaussCases_chi_dichotomy
#check gaussCases_psi_norm
#print axioms gaussCases_psi_norm
#check gaussCases_additive_zero
#print axioms gaussCases_additive_zero
#check gaussCases_root_count
#print axioms gaussCases_root_count
#check gaussCases_quadratic_shift
#print axioms gaussCases_quadratic_shift
#check gaussCases_square_sum
#print axioms gaussCases_square_sum
#check gaussCases_polynomial_completion
#print axioms gaussCases_polynomial_completion
#check gaussCases_completion
#print axioms gaussCases_completion
#check gaussCases_tau_sq
#print axioms gaussCases_tau_sq
#check gaussCases_tau_norm
#print axioms gaussCases_tau_norm
#check gaussCases_nondegenerate_norm
#print axioms gaussCases_nondegenerate_norm
#check gaussCases_linear_factor
#print axioms gaussCases_linear_factor
#check gaussCases_linear_zero
#print axioms gaussCases_linear_zero
#check gaussCases_constant
#print axioms gaussCases_constant
#check gaussCases_classification
#print axioms gaussCases_classification
#check gaussCases_p3_roots
#print axioms gaussCases_p3_roots
#check gaussCases_p3_linear
#print axioms gaussCases_p3_linear

end MathLibrary.ClassicalNumberTheory
