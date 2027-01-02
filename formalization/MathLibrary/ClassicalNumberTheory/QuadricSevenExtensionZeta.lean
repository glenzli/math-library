import MathLibrary.ClassicalNumberTheory.QuadricSevenExtensionCounts

/-! Exercise44.1 part 2: actual formal zeta series of the genuine
quadratic surface over F₇. The point counts come from the already
proved finite-field fibers and projective quotient, not a general
lifting theorem. -/

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators
open PowerSeries

/-- The exact count logarithm, built from the actual projective point
counts over all positive-degree finite extensions of F₇.
Math Workspace anchor: h-6533027c7df5396e -/
noncomputable def quadricSevenZetaLog (d : ZMod 7) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if n=0 then 0 else (quadricSevenPoints n d:ℚ)/(n:ℚ))

/-- The actual formal zeta series, obtained by substituting the count
logarithm into the native formal exponential.
Math Workspace anchor: h-6533027c7df5396e -/
noncomputable def quadricSevenZeta (d : ZMod 7) : PowerSeries ℚ :=
  PowerSeries.subst (quadricSevenZetaLog d) (PowerSeries.exp ℚ)

/-- The actual split point count in the rational coefficient ring.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_split_count_rat (n : ℕ) (hn : n≠0) :
    (quadricSevenPoints n 1:ℚ)=1+(7:ℚ)^n+((7:ℚ)^n)^2+(7:ℚ)^n := by
  exact_mod_cast quadricSeven_split_count n hn

/-- The actual nonsplit point count in the rational coefficient ring.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_nonsplit_count_rat (d : ZMod 7) (hd : ¬IsSquare d)
    (n : ℕ) (hn : n≠0) :
    (quadricSevenPoints n d:ℚ)=1+(7:ℚ)^n+((7:ℚ)^n)^2+(-7:ℚ)^n := by
  exact_mod_cast quadricSeven_nonsplit_count n hn d hd

/-- Coefficients of the derivative of the actual count logarithm.
The count formula hypothesis is discharged by the preceding native
split or nonsplit count, never assumed for the final conclusions.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZetaLog_deriv_coeff (d : ZMod 7) (a : ℚ)
    (hcount : ∀ n : ℕ, n≠0 →
      (quadricSevenPoints n d:ℚ)=1+(7:ℚ)^n+((7:ℚ)^n)^2+a^n) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative ℚ (quadricSevenZetaLog d))=
      1+(7:ℚ)^(n+1)+(49:ℚ)^(n+1)+a^(n+1) := by
  rw [PowerSeries.coeff_derivative]
  simp only [quadricSevenZetaLog,PowerSeries.coeff_mk,Nat.add_one_ne_zero,if_false,
    Nat.cast_add,Nat.cast_one]
  rw [hcount (n+1) (Nat.add_one_ne_zero n),div_mul_cancel₀ _ (by positivity)]
  have hsq : ((7:ℚ)^(n+1))^2=(49:ℚ)^(n+1) := by
    calc
      _ = ((7:ℚ)^2)^(n+1) := pow_right_comm (7:ℚ) (n+1) 2
      _ = _ := by norm_num
  rw [hsq]

/-- The derivative expressed using the four genuine formal geometric
series associated to the four reciprocal factors.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZetaLog_deriv (d : ZMod 7) (a : ℚ)
    (hcount : ∀ n : ℕ, n≠0 →
      (quadricSevenPoints n d:ℚ)=1+(7:ℚ)^n+((7:ℚ)^n)^2+a^n) :
    PowerSeries.derivative ℚ (quadricSevenZetaLog d)=
      extensionConicGeo 1+PowerSeries.C (7:ℚ)*extensionConicGeo 7+
      PowerSeries.C (49:ℚ)*extensionConicGeo 49+PowerSeries.C a*extensionConicGeo a := by
  ext n
  rw [quadricSevenZetaLog_deriv_coeff d a hcount]
  simp only [map_add,PowerSeries.coeff_C_mul,extensionConicGeo,PowerSeries.coeff_mk,
    one_pow,pow_succ]
  ring

/-- Formal substitution is admissible since the actual count logarithm
has zero constant coefficient. Native chain rule.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZeta_deriv (d : ZMod 7) :
    PowerSeries.derivative ℚ (quadricSevenZeta d)=
      quadricSevenZeta d*PowerSeries.derivative ℚ (quadricSevenZetaLog d) := by
  have h : (quadricSevenZetaLog d).constantCoeff=0 := by
    simp [quadricSevenZetaLog,PowerSeries.constantCoeff_mk]
  unfold quadricSevenZeta
  rw [PowerSeries.derivative_subst ℚ (PowerSeries.HasSubst.of_constantCoeff_zero' h),
    PowerSeries.derivative_exp]

/-- The original formal zeta has constant coefficient one.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZeta_constant (d : ZMod 7) :
    (quadricSevenZeta d).constantCoeff=1 := by
  have h : (quadricSevenZetaLog d).constantCoeff=0 := by
    simp [quadricSevenZetaLog,PowerSeries.constantCoeff_mk]
  unfold quadricSevenZeta
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h),
    finsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,h,zero_pow hn,smul_zero]

/-- The four actual denominator factors, the last using the reciprocal
root parameter of the original quadratic surface.
Math Workspace anchor: h-6533027c7df5396e -/
noncomputable def quadricSevenDenominator (a : ℚ) : PowerSeries ℚ :=
  (1-PowerSeries.X)*(1-PowerSeries.C (7:ℚ)*PowerSeries.X)*
    (1-PowerSeries.C (49:ℚ)*PowerSeries.X)*(1-PowerSeries.C a*PowerSeries.X)

/-- Direct formal series cancellation for the verified count formula:
the derivative of denominator times actual zeta vanishes, and the
product has constant coefficient one.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZeta_rational_identity (d : ZMod 7) (a : ℚ)
    (hcount : ∀ n : ℕ, n≠0 →
      (quadricSevenPoints n d:ℚ)=1+(7:ℚ)^n+((7:ℚ)^n)^2+a^n) :
    quadricSevenDenominator a*quadricSevenZeta d=1 := by
  let A : PowerSeries ℚ := 1-PowerSeries.X
  let B : PowerSeries ℚ := 1-PowerSeries.C (7:ℚ)*PowerSeries.X
  let C : PowerSeries ℚ := 1-PowerSeries.C (49:ℚ)*PowerSeries.X
  let E : PowerSeries ℚ := 1-PowerSeries.C a*PowerSeries.X
  let W : PowerSeries ℚ := B*C*E+A*C*E*PowerSeries.C (7:ℚ)+
    A*B*E*PowerSeries.C (49:ℚ)+A*B*C*PowerSeries.C a
  have hA : A*extensionConicGeo 1=1 := by
    simpa only [A,map_one,one_mul] using extensionConicGeo_cancel 1
  have hB : B*extensionConicGeo 7=1 := extensionConicGeo_cancel 7
  have hC : C*extensionConicGeo 49=1 := extensionConicGeo_cancel 49
  have hE : E*extensionConicGeo a=1 := extensionConicGeo_cancel a
  have hDL : quadricSevenDenominator a*PowerSeries.derivative ℚ (quadricSevenZetaLog d)=W := calc
    _ = B*C*E*(A*extensionConicGeo 1)+
        A*C*E*PowerSeries.C (7:ℚ)*(B*extensionConicGeo 7)+
        A*B*E*PowerSeries.C (49:ℚ)*(C*extensionConicGeo 49)+
        A*B*C*PowerSeries.C a*(E*extensionConicGeo a) := by
      rw [quadricSevenZetaLog_deriv d a hcount]
      change (A*B*C*E)*(extensionConicGeo 1+PowerSeries.C (7:ℚ)*extensionConicGeo 7+
        PowerSeries.C (49:ℚ)*extensionConicGeo 49+PowerSeries.C a*extensionConicGeo a)=_
      ring
    _ = W := by rw [hA,hB,hC,hE]; simp only [mul_one,W]
  have hD : PowerSeries.derivative ℚ (quadricSevenDenominator a)= -W := by
    unfold quadricSevenDenominator
    simp only [Derivation.leibniz,smul_eq_mul,map_sub,Derivation.map_one_eq_zero,
      PowerSeries.derivative_X,PowerSeries.derivative_C,mul_zero,add_zero,
      mul_one,zero_sub]
    change A*B*C*(-PowerSeries.C a)+E*(A*B*(-PowerSeries.C (49:ℚ))+
      C*(A*(-PowerSeries.C (7:ℚ))+B*(-1)))= -W
    dsimp only [W]
    ring
  apply PowerSeries.derivative.ext
  · rw [Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      quadricSevenZeta_deriv]
    calc
      _ = quadricSevenZeta d*(quadricSevenDenominator a*
        PowerSeries.derivative ℚ (quadricSevenZetaLog d)+
        PowerSeries.derivative ℚ (quadricSevenDenominator a)) := by ring
      _ = 0 := by rw [hDL,hD]; ring
  · simp [quadricSevenDenominator,quadricSevenZeta_constant]

/-- The denominator has constant coefficient one, so its native
formal inverse gives the actual zeta series.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZeta_rational (d : ZMod 7) (a : ℚ)
    (hcount : ∀ n : ℕ, n≠0 →
      (quadricSevenPoints n d:ℚ)=1+(7:ℚ)^n+((7:ℚ)^n)^2+a^n) :
    quadricSevenZeta d=(quadricSevenDenominator a)⁻¹ := by
  have hne : (quadricSevenDenominator a).constantCoeff≠0 := by
    simp [quadricSevenDenominator]
  calc
    _ = (quadricSevenDenominator a)⁻¹*(quadricSevenDenominator a*quadricSevenZeta d) := by
      rw [←mul_assoc,PowerSeries.inv_mul_cancel _ hne,one_mul]
    _ = _ := by rw [quadricSevenZeta_rational_identity d a hcount,mul_one]

/-- Original split rational zeta, for the genuine all-one coefficient
surface: 1/((1−T)(1−7T)^2(1−49T)).
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZeta_split :
    quadricSevenZeta 1=((1-PowerSeries.X)*
      (1-PowerSeries.C (7:ℚ)*PowerSeries.X)^2*
      (1-PowerSeries.C (49:ℚ)*PowerSeries.X))⁻¹ := by
  have hD : quadricSevenDenominator 7=(1-PowerSeries.X)*
      (1-PowerSeries.C (7:ℚ)*PowerSeries.X)^2*
      (1-PowerSeries.C (49:ℚ)*PowerSeries.X) := by
    unfold quadricSevenDenominator
    ring
  rw [quadricSevenZeta_rational 1 7 quadricSeven_split_count_rat,hD]

/-- Original nonsplit rational zeta, for any genuine nonsquare last
coefficient: 1/((1−T)(1−7T)(1−49T)(1+7T)).
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSevenZeta_nonsplit (d : ZMod 7) (hd : ¬IsSquare d) :
    quadricSevenZeta d=((1-PowerSeries.X)*
      (1-PowerSeries.C (7:ℚ)*PowerSeries.X)*
      (1-PowerSeries.C (49:ℚ)*PowerSeries.X)*
      (1+PowerSeries.C (7:ℚ)*PowerSeries.X))⁻¹ := by
  have hD : quadricSevenDenominator (-7)=(1-PowerSeries.X)*
      (1-PowerSeries.C (7:ℚ)*PowerSeries.X)*
      (1-PowerSeries.C (49:ℚ)*PowerSeries.X)*
      (1+PowerSeries.C (7:ℚ)*PowerSeries.X) := by
    unfold quadricSevenDenominator
    rw [map_neg,neg_mul,sub_neg_eq_add]
  rw [quadricSevenZeta_rational d (-7) (quadricSeven_nonsplit_count_rat d hd),hD]

/-- Both original split finite point counts, in the native projective
quotient, not a table of expected numbers.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_split_first_two :
    quadricSevenPoints 1 1=64 ∧ quadricSevenPoints 2 1=2500 := by
  have h1 := quadricSeven_split_count 1 (by decide)
  have h2 := quadricSeven_split_count 2 (by decide)
  norm_num at h1 h2
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

/-- Both original nonsplit finite point counts, in the native projective
quotient over the specified extensions.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_nonsplit_first_two (d : ZMod 7) (hd : ¬IsSquare d) :
    quadricSevenPoints 1 d=50 ∧ quadricSevenPoints 2 d=2500 := by
  have h1 := quadricSeven_nonsplit_count 1 (by decide) d hd
  have h2 := quadricSeven_nonsplit_count 2 (by decide) d hd
  norm_num at h1 h2
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

/-- The source parity observation: the actual two finite projective
counts coincide in every positive even extension degree.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_even_counts (n : ℕ) (hn : n≠0) (d : ZMod 7)
    (hd : ¬IsSquare d) (he : n%2=0) :
    quadricSevenPoints n 1=quadricSevenPoints n d := by
  have hs := quadricSeven_split_count n hn
  have ht := quadricSeven_nonsplit_count n hn d hd
  rw [show (-7:ℤ)=7*(-1) by norm_num,mul_pow,quadricSeven_neg_one_power,if_pos he,mul_one] at ht
  exact_mod_cast hs.trans ht.symm

/-- The original odd-degree distinction follows strictly, with
nonsplit count smaller than the split count.
Math Workspace anchor: h-6533027c7df5396e -/
theorem quadricSeven_odd_counts (n : ℕ) (hn : n≠0) (d : ZMod 7)
    (hd : ¬IsSquare d) (ho : n%2≠0) :
    quadricSevenPoints n d<quadricSevenPoints n 1 := by
  have hs := quadricSeven_split_count n hn
  have ht := quadricSeven_nonsplit_count n hn d hd
  rw [show (-7:ℤ)=7*(-1) by norm_num,mul_pow,quadricSeven_neg_one_power,if_neg ho,mul_neg,mul_one] at ht
  have hpos : 0<(7:ℤ)^n := by positivity
  have h : (quadricSevenPoints n d:ℤ)<(quadricSevenPoints n 1:ℤ) := by
    rw [ht,hs]
    linarith
  exact_mod_cast h

#check quadricSevenZetaLog
#print axioms quadricSevenZetaLog
#check quadricSevenZeta
#print axioms quadricSevenZeta
#check quadricSeven_split_count_rat
#print axioms quadricSeven_split_count_rat
#check quadricSeven_nonsplit_count_rat
#print axioms quadricSeven_nonsplit_count_rat
#check quadricSevenZetaLog_deriv_coeff
#print axioms quadricSevenZetaLog_deriv_coeff
#check quadricSevenZetaLog_deriv
#print axioms quadricSevenZetaLog_deriv
#check quadricSevenZeta_deriv
#print axioms quadricSevenZeta_deriv
#check quadricSevenZeta_constant
#print axioms quadricSevenZeta_constant
#check quadricSevenDenominator
#print axioms quadricSevenDenominator
#check quadricSevenZeta_rational_identity
#print axioms quadricSevenZeta_rational_identity
#check quadricSevenZeta_rational
#print axioms quadricSevenZeta_rational
#check quadricSevenZeta_split
#print axioms quadricSevenZeta_split
#check quadricSevenZeta_nonsplit
#print axioms quadricSevenZeta_nonsplit
#check quadricSeven_split_first_two
#print axioms quadricSeven_split_first_two
#check quadricSeven_nonsplit_first_two
#print axioms quadricSeven_nonsplit_first_two
#check quadricSeven_even_counts
#print axioms quadricSeven_even_counts
#check quadricSeven_odd_counts
#print axioms quadricSeven_odd_counts

end MathLibrary.ClassicalNumberTheory
