import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.ENNReal.Inv
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory

open Filter
open scoped ENNReal Topology

/-- The source's distance to the nearest integer, represented by Mathlib's
nearest-integer rounding; a tie has the same absolute distance.
Math Workspace anchor: h-f5b74c9061ae832d -/
noncomputable def lagrangeNearestIntegerDistance (x : ℝ) : ℝ :=
  |x-(round x:ℝ)|

/-- The genuine minimum over all integers is attained by the chosen rounding.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_nearest_integer_min (x : ℝ) :
    0≤lagrangeNearestIntegerDistance x ∧
    ∀ p : ℤ, lagrangeNearestIntegerDistance x≤|x-(p:ℝ)| :=
  ⟨abs_nonneg _,round_le x⟩

/-- The actual liminf in the book, taking the nonnegative approximation
errors over all positive denominators (a possible initial zero is
irrelevant to the atTop liminf).
Math Workspace anchor: h-f5b74c9061ae832d -/
noncomputable def lagrangeApproximationConstant (x : ℝ) : ℝ≥0∞ :=
  liminf (fun q : ℕ =>
    ENNReal.ofReal ((q:ℝ)*lagrangeNearestIntegerDistance ((q:ℝ)*x))) atTop

/-- The reciprocal of that liminf in the extended nonnegative reals.
Its zero-denominator convention is exactly +infinity.
Math Workspace anchor: h-f5b74c9061ae832d -/
noncomputable def lagrangeL (x : ℝ) : ℝ≥0∞ :=
  (lagrangeApproximationConstant x)⁻¹

/-- The infinite case agrees exactly with the source convention 1/0=+infinity.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_L_infinite_iff (x : ℝ) :
    lagrangeL x=⊤ ↔ lagrangeApproximationConstant x=0 := by
  exact ENNReal.inv_eq_top

/-- The actual fractional linear map associated to an integer matrix.
Math Workspace anchor: h-f5b74c9061ae832d -/
noncomputable def lagrangeFractionalMap (a b c d : ℤ) (x : ℝ) : ℝ :=
  ((a:ℝ)*x+(b:ℝ))/((c:ℝ)*x+(d:ℝ))

/-- The integer matrix [[0,1],[1,2]] has determinant -1 and sends
(p,q) to (q,p+2q), with the asserted real fractional map.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_shift_reciprocal_matrix (p q : ℤ) (x : ℝ) :
    (0:ℤ)*2-1*1= -1 ∧
    (0:ℤ)*p+1*q=q ∧ 1*p+2*q=p+2*q ∧
    lagrangeFractionalMap 0 1 1 2 x=1/(x+2) := by
  simp [lagrangeFractionalMap]

/-- An actual rational approximation transforms to the stated coordinates,
whenever its original and transformed denominators are nonzero.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_shift_reciprocal_fraction (p q : ℤ) (hq : q≠0)
    (hQ : p+2*q≠0) :
    ((p+2*q:ℤ):ℝ)≠0 ∧
    1/((p:ℝ)/(q:ℝ)+2)=(q:ℝ)/((p+2*q:ℤ):ℝ) := by
  have hqr : (q:ℝ)≠0 := by exact_mod_cast hq
  refine ⟨by exact_mod_cast hQ,?_⟩
  push_cast
  rw [div_add' (p:ℝ) 2 (q:ℝ) hqr,one_div,inv_div]

/-- The exact gcd of the original and transformed integer coordinates is
unchanged, without assuming relative primeness.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_shift_reciprocal_gcd (p q : ℤ) :
    Int.gcd q (p+2*q)=Int.gcd p q := by
  rw [Int.gcd_add_mul_right_right,Int.gcd_comm q p]

/-- A reduced fraction remains reduced after the transformation; if
needed change both signs so that its new denominator is positive.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_shift_reciprocal_reduced_pair (p q : ℤ)
    (h : Int.gcd p q=1) (hQ : p+2*q≠0) :
    ∃ P Q : ℤ, 0<Q ∧ Int.gcd P Q=1 ∧
      ((P:ℝ)/(Q:ℝ))=(q:ℝ)/((p+2*q:ℤ):ℝ) ∧
      ((P,Q)=(q,p+2*q) ∨ (P,Q)=(-q,-(p+2*q))) := by
  have hg : Int.gcd q (p+2*q)=1 := (lagrange_shift_reciprocal_gcd p q).trans h
  by_cases hp : 0<p+2*q
  · exact ⟨q,p+2*q,hp,hg,rfl,Or.inl rfl⟩
  · refine ⟨-q,-(p+2*q),by omega,?_,?_,Or.inr rfl⟩
    · simpa only [Int.neg_gcd,Int.gcd_neg] using hg
    · rw [Int.cast_neg,Int.cast_neg,neg_div_neg_eq]

/-- For irrational x the transformation is defined and its value remains
irrational, exactly as in the preceding theorem of the source.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_shift_reciprocal_irrational (x : ℝ) (hx : Irrational x) :
    x+2≠0 ∧ Irrational (1/(x+2)) := by
  have h : Irrational (x+2) := by simpa using hx.add_intCast 2
  exact ⟨h.ne_zero,by simpa only [one_div] using h.inv⟩

/-- The source answer's convergence check: along any rational sequence
p_j/q_j tending to irrational x with q_j→infinity, the absolute value
of the new integer denominator tends to infinity. In particular the
transformed denominator is eventually nonzero.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_shift_reciprocal_denominator_tendsto
    (x : ℝ) (hx : Irrational x) (p : ℕ→ℤ) (q : ℕ→ℕ)
    (hq : Tendsto q atTop atTop)
    (hpq : Tendsto (fun j => (p j:ℝ)/(q j:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun j => |((p j+2*(q j:ℤ):ℤ):ℝ)|) atTop atTop ∧
    ∀ᶠ j in atTop, p j+2*(q j:ℤ)≠0 := by
  have hx0 := (lagrange_shift_reciprocal_irrational x hx).1
  have hqR : Tendsto (fun j => (q j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hq
  have habs : Tendsto (fun j => |(p j:ℝ)/(q j:ℝ)+2|) atTop (𝓝 |x+2|) :=
    (hpq.add_const 2).abs
  have hprod := hqR.atTop_mul_pos (abs_pos.mpr hx0) habs
  have hE : (fun j => (q j:ℝ)*|(p j:ℝ)/(q j:ℝ)+2|) =ᶠ[atTop]
      (fun j => |((p j+2*(q j:ℤ):ℤ):ℝ)|) := by
    filter_upwards [hq.eventually_gt_atTop 0] with j hj
    have hqr : 0<(q j:ℝ) := by exact_mod_cast hj
    have hq0 : (q j:ℝ)≠0 := hqr.ne'
    calc
      _ = |(q j:ℝ)*((p j:ℝ)/(q j:ℝ)+2)| := by
        rw [abs_mul,abs_of_nonneg hqr.le]
      _ = _ := by
        congr 1
        push_cast
        rw [mul_add,← mul_div_assoc,mul_div_cancel_left₀ _ hq0]
        ring
  have ht := hprod.congr' hE
  refine ⟨ht,?_⟩
  filter_upwards [ht.eventually_gt_atTop 0] with j hj
  intro he
  rw [he,Int.cast_zero,abs_zero] at hj
  exact lt_irrefl _ hj

/-- Exercise 29.1: specialize the preceding textbook unimodular
invariance theorem to the actual map and actual Lagrange constant.
The preceding theorem is an explicit premise, not proved by this
exercise; the transformed coordinates, gcd, sign and denominator
checks are proved independently above.
Math Workspace anchor: h-f5b74c9061ae832d -/
theorem lagrange_shift_reciprocal_constant (x : ℝ) (hx : Irrational x)
    (hInv : ∀ (a b c d : ℤ),
      (a*d-b*c=1 ∨ a*d-b*c= -1) →
      ∀ t : ℝ, Irrational t →
        lagrangeL (lagrangeFractionalMap a b c d t)=lagrangeL t) :
    lagrangeL (1/(x+2))=lagrangeL x := by
  have h := hInv 0 1 1 2 (Or.inr (by decide)) x hx
  simpa [lagrangeFractionalMap] using h

end MathLibrary.ClassicalNumberTheory

#check @MathLibrary.ClassicalNumberTheory.lagrangeNearestIntegerDistance
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeNearestIntegerDistance
#check @MathLibrary.ClassicalNumberTheory.lagrange_nearest_integer_min
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_nearest_integer_min
#check @MathLibrary.ClassicalNumberTheory.lagrangeApproximationConstant
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeApproximationConstant
#check @MathLibrary.ClassicalNumberTheory.lagrangeL
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeL
#check @MathLibrary.ClassicalNumberTheory.lagrange_L_infinite_iff
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_L_infinite_iff
#check @MathLibrary.ClassicalNumberTheory.lagrangeFractionalMap
#print axioms MathLibrary.ClassicalNumberTheory.lagrangeFractionalMap
#check @MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_matrix
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_matrix
#check @MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_fraction
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_fraction
#check @MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_gcd
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_gcd
#check @MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_reduced_pair
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_reduced_pair
#check @MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_irrational
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_irrational
#check @MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_denominator_tendsto
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_denominator_tendsto
#check @MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_constant
#print axioms MathLibrary.ClassicalNumberTheory.lagrange_shift_reciprocal_constant
