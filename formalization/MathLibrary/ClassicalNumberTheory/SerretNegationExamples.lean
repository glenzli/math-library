import MathLibrary.ClassicalNumberTheory.HurwitzSharpApproximation

namespace MathLibrary.ClassicalNumberTheory
open GenContFract
open scoped goldenRatio

/-- A shared genuine complete quotient gives equality of every remaining
complete quotient, not merely of finitely many computed digits.
Math Workspace anchor: h-e6f3207a3296f7ce -/
theorem serret_shared_complete_tail {x y : ℝ} {m n : ℕ}
    (h : cfCompleteQuotient x m=cfCompleteQuotient y n) (k : ℕ) :
    cfCompleteQuotient x (m+k)=cfCompleteQuotient y (n+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    change (Int.fract (cfCompleteQuotient x (m+k)))⁻¹ =
      (Int.fract (cfCompleteQuotient y (n+k)))⁻¹
    rw [ih]

private theorem serret_native_pair {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).s.get? n =
      some ⟨1,(⌊cfCompleteQuotient x (n+1)⌋:ℝ)⟩ :=
  get?_of_eq_some_of_succ_get?_intFractPair_stream (cfCompleteQuotient_stream hx (n+1))

/-- The continued fractions' actual partial numerator/denominator streams
coincide at their shifted indices whenever there is a common quotient.
Math Workspace anchor: h-e6f3207a3296f7ce -/
theorem serret_native_shared_tail {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    {m n : ℕ} (h : cfCompleteQuotient x m=cfCompleteQuotient y n) (k : ℕ) :
    (GenContFract.of x).s.get? (m+k) = (GenContFract.of y).s.get? (n+k) := by
  rw [serret_native_pair hx,serret_native_pair hy]
  have hk := serret_shared_complete_tail h (k+1)
  simpa only [Nat.add_assoc] using congrArg
    (fun t : ℝ => some (⟨1,(⌊t⌋:ℝ)⟩ : GenContFract.Pair ℝ)) hk

/-- The source's first sign-change branch: for sqrt 2, the original
positive-index digit is 2. The negative expansion has prefix -2;1,1
and thereafter the true positive-index stream of sqrt 2 is recovered.
Math Workspace anchor: h-e6f3207a3296f7ce -/
theorem serret_neg_sqrt_two_expansion :
    let g := GenContFract.of (-Real.sqrt 2)
    let p := GenContFract.of (Real.sqrt 2)
    p.h=1 ∧ p.s.get? 0=some ⟨1,2⟩ ∧
    g.h= -2 ∧ g.s.get? 0=some ⟨1,1⟩ ∧ g.s.get? 1=some ⟨1,1⟩ ∧
    ∀ n : ℕ, g.s.get? (n+2)=some ⟨1,2⟩ := by
  obtain ⟨hh,h0,h1,_⟩ := negSqrtTwo_firstFour_coefficients
  refine ⟨sqrtTwo_continuedFraction.1,sqrtTwo_continuedFraction.2 0,hh,h0,h1,?_⟩
  intro n
  have hq : cfCompleteQuotient (-Real.sqrt 2) 2=cfCompleteQuotient (Real.sqrt 2) 0 :=
    negSqrtTwo_completeQuotients.2.1
  have he := serret_native_shared_tail irrational_sqrt_two.neg irrational_sqrt_two hq n
  rw [zero_add] at he
  rw [Nat.add_comm n 2,he]
  exact sqrtTwo_continuedFraction.2 n

private theorem serret_neg_phi_floor : ⌊-φ⌋=(-2:ℤ) := by
  apply Int.floor_eq_iff.mpr
  norm_num
  exact ⟨by linarith [Real.goldenRatio_lt_two],by linarith [Real.one_lt_goldenRatio]⟩

private theorem serret_phi_plus_floor : ⌊φ+1⌋=(2:ℤ) := by
  rw [Int.floor_add_one]
  change ⌊cfCompleteQuotient φ 0⌋+1=2
  norm_num only [goldenRatio_partial_quotient 0]

/-- The source's second sign-change branch: the actual first complete
quotient of the negative golden ratio is phi+1, and the next is phi.
Math Workspace anchor: h-e6f3207a3296f7ce -/
theorem serret_neg_golden_quotients :
    cfCompleteQuotient (-φ) 1=φ+1 ∧ cfCompleteQuotient (-φ) 2=φ := by
  have h1 : cfCompleteQuotient (-φ) 1=φ+1 := by
    change (Int.fract (-φ))⁻¹=φ+1
    rw [Int.fract,serret_neg_phi_floor]
    rw [show -φ-(((-2:ℤ)):ℝ)=2-φ by push_cast; ring]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -Real.goldenRatio_sq
  have h2 : cfCompleteQuotient (-φ) 2=φ := by
    change (Int.fract (cfCompleteQuotient (-φ) 1))⁻¹=φ
    rw [h1,Int.fract_add_one]
    exact goldenRatio_complete_quotient 1
  exact ⟨h1,h2⟩

/-- The actual continued fraction of -phi is [-2;2,1,1,...],
whereas phi is [1;1,1,...]; the complete infinite tails are proved.
Math Workspace anchor: h-e6f3207a3296f7ce -/
theorem serret_neg_golden_expansion :
    let g := GenContFract.of (-φ)
    let p := GenContFract.of φ
    p.h=1 ∧ (∀ n : ℕ, p.s.get? n=some ⟨1,1⟩) ∧
    g.h= -2 ∧ g.s.get? 0=some ⟨1,2⟩ ∧
    ∀ n : ℕ, g.s.get? (n+1)=some ⟨1,1⟩ := by
  obtain ⟨h1,h2⟩ := serret_neg_golden_quotients
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [of_h_eq_floor]
    change (⌊cfCompleteQuotient φ 0⌋:ℝ)=1
    rw [goldenRatio_partial_quotient 0,Int.cast_one]
  · intro n
    rw [serret_native_pair Real.goldenRatio_irrational,goldenRatio_partial_quotient,Int.cast_one]
  · rw [of_h_eq_floor,serret_neg_phi_floor]
    norm_num
  · rw [serret_native_pair Real.goldenRatio_irrational.neg,h1,serret_phi_plus_floor]
    norm_num
  · intro n
    rw [serret_native_pair Real.goldenRatio_irrational.neg]
    have he := serret_shared_complete_tail
      (show cfCompleteQuotient (-φ) 2=cfCompleteQuotient φ 0 from h2) n
    have hc : cfCompleteQuotient (-φ) (n+1+1)=φ := by
      rw [show n+1+1=2+n by omega,he,zero_add,goldenRatio_complete_quotient]
    rw [hc]
    change some (⟨1,(⌊cfCompleteQuotient φ 0⌋:ℝ)⟩ : GenContFract.Pair ℝ)=some ⟨1,1⟩
    rw [goldenRatio_partial_quotient 0,Int.cast_one]

/-- Both specific pairs have an exact equality of the entire remaining
complete-quotient sequences after deleting two leading negative digits.
Math Workspace anchor: h-e6f3207a3296f7ce -/
theorem serret_negative_examples_common_tails (n : ℕ) :
    cfCompleteQuotient (-Real.sqrt 2) (2+n)=cfCompleteQuotient (Real.sqrt 2) n ∧
    cfCompleteQuotient (-φ) (2+n)=cfCompleteQuotient φ n := by
  constructor
  · simpa only [zero_add] using serret_shared_complete_tail
      (show cfCompleteQuotient (-Real.sqrt 2) 2=cfCompleteQuotient (Real.sqrt 2) 0 from
        negSqrtTwo_completeQuotients.2.1) n
  · simpa only [zero_add] using serret_shared_complete_tail
      (show cfCompleteQuotient (-φ) 2=cfCompleteQuotient φ 0 from serret_neg_golden_quotients.2) n

#check serret_shared_complete_tail
#print axioms serret_shared_complete_tail
#check serret_native_shared_tail
#print axioms serret_native_shared_tail
#check serret_neg_sqrt_two_expansion
#print axioms serret_neg_sqrt_two_expansion
#check serret_neg_golden_quotients
#print axioms serret_neg_golden_quotients
#check serret_neg_golden_expansion
#print axioms serret_neg_golden_expansion
#check serret_negative_examples_common_tails
#print axioms serret_negative_examples_common_tails

end MathLibrary.ClassicalNumberTheory
