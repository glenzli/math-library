import MathLibrary.ClassicalNumberTheory.FiniteRankTwoFourCounts
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Actual binary part of the original four-variable diagonal form.
Math Workspace anchor: h-2848befb1f6b1731 -/
def finiteFourPairQ (a b : ZMod 7) (xy : ZMod 7 × ZMod 7) : ZMod 7 :=
  a*xy.1^2+b*xy.2^2

/-- True binary target subset for arbitrary coefficients, not a count proxy.
Math Workspace anchor: h-2848befb1f6b1731 -/
def finiteFourPairPoints (a b t : ZMod 7) : Finset (ZMod 7 × ZMod 7) :=
  Finset.univ.filter (fun xy => finiteFourPairQ a b xy=t)

/-- Exact actual binary membership.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFourPairPoints_mem (a b t : ZMod 7) (xy : ZMod 7 × ZMod 7) :
    xy∈finiteFourPairPoints a b t ↔ finiteFourPairQ a b xy=t := by
  simp [finiteFourPairPoints]

/-- True split representative (reuse the earlier actual binary sets and counts).
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_split_counts :
    (finiteFourPairPoints 1 (-1) 0).card=13 ∧
    ∀ t : ZMod 7, t≠0 → (finiteFourPairPoints 1 (-1) t).card=6 := by
  have he (t : ZMod 7) : finiteFourPairPoints 1 (-1) t=finiteRankTwoActivePoints t := by
    ext xy
    simp [finiteFourPairPoints,finiteFourPairQ,finiteRankTwoActivePoints,sub_eq_add_neg]
  exact ⟨(congrArg Finset.card (he 0)).trans finiteRankTwoActive_counts.1,
    fun t ht => (congrArg Finset.card (he t)).trans (finiteRankTwoActive_counts.2 t ht)⟩

/-- True nonsplit representative in F7: only 49 original pairs per target.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_plus_counts :
    (finiteFourPairPoints 1 1 0).card=1 ∧
    ∀ t : ZMod 7, t≠0 → (finiteFourPairPoints 1 1 t).card=8 := by
  constructor
  · decide
  · intro t ht
    rcases (show ∀ y : ZMod 7, y=0∨y=1∨y=2∨y=3∨y=4∨y=5∨y=6 from by decide) t
      with h|h|h|h|h|h|h
    · exact (ht h).elim
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide
    · subst t
      decide

/-- In the actual field every nonzero ratio is a square or a negative square.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_ratio_class :
    ∀ z : ZMod 7, z≠0 → ∃ w : ZMod 7, w≠0 ∧ (z=w^2∨z=-(w^2)) := by decide

/-- The native quadratic character of −1 is negative in F7.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_chi_neg_one : quadraticChar (ZMod 7) (-1)=-1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rintro ⟨w,hw⟩
  exact (show ∀ z : ZMod 7, (-1:ZMod 7)≠z*z from by decide) w hw

/-- True normalization of every binary quotient, through the coordinate
permutation (x,y)↦(x,wy) and scaled target t/a, not an assumed formula.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_pair_normalize (a b e w t : ZMod 7) (ha : a≠0) (hw : w≠0)
    (hb : b=a*e*w^2) :
    (finiteFourPairPoints a b t).card=(finiteFourPairPoints 1 e (t/a)).card := by
  let f : (ZMod 7 × ZMod 7) ≃ (ZMod 7 × ZMod 7) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft₀ w hw)
  have hf (xy : ZMod 7 × ZMod 7) :
      xy∈finiteFourPairPoints a b t ↔ f xy∈finiteFourPairPoints 1 e (t/a) := by
    rw [finiteFourPairPoints_mem,finiteFourPairPoints_mem]
    change a*xy.1^2+b*xy.2^2=t ↔ 1*xy.1^2+e*(w*xy.2)^2=t/a
    have he : (1*xy.1^2+e*(w*xy.2)^2)*a=a*xy.1^2+b*xy.2^2 := by
      rw [hb]
      ring
    rw [eq_div_iff ha,he]
  rw [← Fintype.card_coe,← Fintype.card_coe]
  exact Fintype.card_congr (f.subtypeEquiv hf)

/-- Exact two target-count profiles used only after the genuine finite
representative proofs above.
Math Workspace anchor: h-2848befb1f6b1731 -/
def finiteFourSplitProfile (t : ZMod 7) : ℕ := if t=0 then 13 else 6

/-- The other genuine binary representative profile.
Math Workspace anchor: h-2848befb1f6b1731 -/
def finiteFourPlusProfile (t : ZMod 7) : ℕ := if t=0 then 1 else 8

/-- Actual binary counts for arbitrary nonzero coefficients, according
to their true even-dimensional quadratic-character sign.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_pair_counts (a b : ZMod 7) (ha : a≠0) (hb : b≠0) (t : ZMod 7) :
    (finiteFourPairPoints a b t).card=
      if quadraticChar (ZMod 7) (-a*b)=1 then finiteFourSplitProfile t else finiteFourPlusProfile t := by
  rcases finiteFour_ratio_class (b/a) (div_ne_zero hb ha) with ⟨w,hw,hr|hr⟩
  · have hb' : b=a*1*w^2 := by
      calc
        b = w^2*a := (div_eq_iff ha).mp hr
        _ = _ := by ring
    have hs : quadraticChar (ZMod 7) (-a*b)=-1 := by
      have he : -a*b=(-1)*(a*w)^2 := by rw [hb']; ring
      rw [he,map_mul,finiteFour_chi_neg_one,quadraticChar_sq_one' (mul_ne_zero ha hw),mul_one]
    rw [finiteFour_pair_normalize a b 1 w t ha hw hb',hs]
    simp only [show (-1:ℤ)≠1 by decide,if_false]
    by_cases ht : t=0
    · subst t
      simp [finiteFourPlusProfile,finiteFour_plus_counts.1]
    · have hz : t/a≠0 := div_ne_zero ht ha
      simp [finiteFourPlusProfile,ht,finiteFour_plus_counts.2 _ hz]
  · have hb' : b=a*(-1)*w^2 := by
      calc
        b = -(w^2)*a := (div_eq_iff ha).mp hr
        _ = _ := by ring
    have hs : quadraticChar (ZMod 7) (-a*b)=1 := by
      have he : -a*b=(a*w)^2 := by rw [hb']; ring
      rw [he,quadraticChar_sq_one' (mul_ne_zero ha hw)]
    rw [finiteFour_pair_normalize a b (-1) w t ha hw hb',hs]
    simp only [if_true]
    by_cases ht : t=0
    · subst t
      simp [finiteFourSplitProfile,finiteFour_split_counts.1]
    · have hz : t/a≠0 := div_ne_zero ht ha
      simp [finiteFourSplitProfile,ht,finiteFour_split_counts.2 _ hz]

/-- The original product-one constraint gives equal native binary
signs; this uses multiplicativity, not independent case assumptions.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_pair_signs (a b c d : ZMod 7)
    (hprod : a*b*c*d=1) :
    quadraticChar (ZMod 7) (-a*b)=quadraticChar (ZMod 7) (-c*d) := by
  have he : (-a*b)*(-c*d)=1 := by
    calc
      _ = a*b*c*d := by ring
      _ = _ := hprod
  have hn : -a*b≠0 := by
    intro h
    rw [h,zero_mul] at he
    exact zero_ne_one he
  have hm : quadraticChar (ZMod 7) (-a*b)*quadraticChar (ZMod 7) (-c*d)=1 := by
    rw [← map_mul,he,map_one]
  rcases quadraticChar_dichotomy hn with h|h
  · rw [h,one_mul] at hm
    rw [h,hm]
  · rw [h,neg_one_mul] at hm
    have h' : quadraticChar (ZMod 7) (-c*d)=-1 := by
      simpa only [neg_neg] using congrArg Neg.neg hm
    rw [h,h']

/-- The original four-dimensional nondegenerate sign ε=χ((-1)²δ)=1.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_sign (a b c d : ZMod 7) (hprod : a*b*c*d=1) :
    quadraticChar (ZMod 7) (((-1)^2)*(a*b*c*d))=1 := by
  rw [hprod,show ((-1:ZMod 7)^2)*1=1 by decide,map_one]

/-- True four-coordinate diagonal solution subset for arbitrary original
coefficients and target; the coordinate pairs are grouped, not restricted.
Math Workspace anchor: h-2848befb1f6b1731 -/
def finiteFourDiagonalPoints (a b c d t : ZMod 7) :
    Finset ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7)) :=
  Finset.univ.filter (fun xy => finiteFourPairQ a b xy.1+finiteFourPairQ c d xy.2=t)

/-- Exact original fibers by the first binary value, as products of
the actual two binary solution subsets.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_fiber (a b c d t s : ZMod 7) :
    (finiteFourDiagonalPoints a b c d t).filter (fun xy => finiteFourPairQ a b xy.1=s)=
      (finiteFourPairPoints a b s) ×ˢ (finiteFourPairPoints c d (t-s)) := by
  ext xy
  simp only [finiteFourDiagonalPoints,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_product,finiteFourPairPoints_mem]
  constructor
  · rintro ⟨hs,hx⟩
    refine ⟨hx,?_⟩
    apply (eq_sub_iff_add_eq).2
    rw [←hx,add_comm]
    exact hs
  · rintro ⟨hx,hy⟩
    refine ⟨?_,hx⟩
    rw [hx,hy]
    ring

/-- Actual target count is the convolution of the real binary point
counts, by partitioning the entire original four-dimensional subset.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_convolution (a b c d t : ZMod 7) :
    (finiteFourDiagonalPoints a b c d t).card=
      ∑ s : ZMod 7, (finiteFourPairPoints a b s).card*(finiteFourPairPoints c d (t-s)).card := by
  calc
    _ = ∑ s : ZMod 7,
        ((finiteFourDiagonalPoints a b c d t).filter (fun xy => finiteFourPairQ a b xy.1=s)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro xy hxy
      exact Finset.mem_univ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [finiteFour_fiber,Finset.card_product]

/-- The two exact convolutions of seven *scalar* profile values. No
enumeration of arbitrary four-dimensional coefficient/point tuples.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_split_convolution :
    ∀ t : ZMod 7, (∑ s : ZMod 7, finiteFourSplitProfile s*finiteFourSplitProfile (t-s))=
      (if t=0 then 385 else 336) := by decide

/-- The matching nonsplit profile gives the same four-dimensional counts.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_plus_convolution :
    ∀ t : ZMod 7, (∑ s : ZMod 7, finiteFourPlusProfile s*finiteFourPlusProfile (t-s))=
      (if t=0 then 385 else 336) := by decide

/-- Complete all-target count for every actual nondegenerate four
diagonal coefficients of product one (not just the all-ones example).
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_diagonal_counts (a b c d : ZMod 7) (ha : a≠0) (hb : b≠0)
    (hc : c≠0) (hd : d≠0) (hprod : a*b*c*d=1) (t : ZMod 7) :
    (finiteFourDiagonalPoints a b c d t).card=(if t=0 then 385 else 336) := by
  rw [finiteFour_convolution]
  have hsign := finiteFour_pair_signs a b c d hprod
  by_cases hs : quadraticChar (ZMod 7) (-a*b)=1
  · have hs' : quadraticChar (ZMod 7) (-c*d)=1 := hsign.symm.trans hs
    simp only [finiteFour_pair_counts a b ha hb,finiteFour_pair_counts c d hc hd,hs,hs',if_true,
      finiteFour_split_convolution]
  · have hs' : ¬quadraticChar (ZMod 7) (-c*d)=1 := fun h => hs (hsign.trans h)
    simp only [finiteFour_pair_counts a b ha hb,finiteFour_pair_counts c d hc hd,hs,hs',if_false,
      finiteFour_plus_convolution]

/-- The original zero and every nonzero count, stated explicitly.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_actual_counts (a b c d : ZMod 7) (ha : a≠0) (hb : b≠0)
    (hc : c≠0) (hd : d≠0) (hprod : a*b*c*d=1) :
    (finiteFourDiagonalPoints a b c d 0).card=385 ∧
    ∀ t : ZMod 7, t≠0 → (finiteFourDiagonalPoints a b c d t).card=336 := by
  constructor
  · rw [finiteFour_diagonal_counts a b c d ha hb hc hd hprod,if_pos rfl]
  · intro t ht
    rw [finiteFour_diagonal_counts a b c d ha hb hc hd hprod,if_neg ht]

/-- Actual sums over all seven targets and actual ambient cardinality;
the source's signed correction terms cancel exactly.
Math Workspace anchor: h-2848befb1f6b1731 -/
theorem finiteFour_diagonal_totals (a b c d : ZMod 7) (ha : a≠0) (hb : b≠0)
    (hc : c≠0) (hd : d≠0) (hprod : a*b*c*d=1) :
    (∑ t : ZMod 7, (finiteFourDiagonalPoints a b c d t).card)=2401 ∧
    Fintype.card ((ZMod 7 × ZMod 7) × (ZMod 7 × ZMod 7))=2401 ∧
    (finiteFourDiagonalPoints a b c d 0).card+6*(finiteFourDiagonalPoints a b c d 1).card=2401 ∧
    (∑ t : ZMod 7, (((finiteFourDiagonalPoints a b c d t).card:ℤ)-343))=0 := by
  have h (t : ZMod 7) := finiteFour_diagonal_counts a b c d ha hb hc hd hprod t
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = ∑ t : ZMod 7, (if t=0 then (385:ℕ) else 336) :=
        Finset.sum_congr rfl (fun t _ => h t)
      _ = _ := by decide
  · norm_num [Fintype.card_prod,ZMod.card]
  · rw [(finiteFour_actual_counts a b c d ha hb hc hd hprod).1,
      (finiteFour_actual_counts a b c d ha hb hc hd hprod).2 1 (by decide)]
  · calc
      _ = ∑ t : ZMod 7, (((if t=0 then (385:ℕ) else 336):ℤ)-343) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [h t]
        by_cases hz : t=0 <;> simp [hz]
      _ = _ := by decide

#check finiteFourPairQ
#print axioms finiteFourPairQ
#check finiteFourPairPoints
#print axioms finiteFourPairPoints
#check finiteFourPairPoints_mem
#print axioms finiteFourPairPoints_mem
#check finiteFour_split_counts
#print axioms finiteFour_split_counts
#check finiteFour_plus_counts
#print axioms finiteFour_plus_counts
#check finiteFour_ratio_class
#print axioms finiteFour_ratio_class
#check finiteFour_chi_neg_one
#print axioms finiteFour_chi_neg_one
#check finiteFour_pair_normalize
#print axioms finiteFour_pair_normalize
#check finiteFourSplitProfile
#print axioms finiteFourSplitProfile
#check finiteFourPlusProfile
#print axioms finiteFourPlusProfile
#check finiteFour_pair_counts
#print axioms finiteFour_pair_counts
#check finiteFour_pair_signs
#print axioms finiteFour_pair_signs
#check finiteFour_sign
#print axioms finiteFour_sign
#check finiteFourDiagonalPoints
#print axioms finiteFourDiagonalPoints
#check finiteFour_fiber
#print axioms finiteFour_fiber
#check finiteFour_convolution
#print axioms finiteFour_convolution
#check finiteFour_split_convolution
#print axioms finiteFour_split_convolution
#check finiteFour_plus_convolution
#print axioms finiteFour_plus_convolution
#check finiteFour_diagonal_counts
#print axioms finiteFour_diagonal_counts
#check finiteFour_actual_counts
#print axioms finiteFour_actual_counts
#check finiteFour_diagonal_totals
#print axioms finiteFour_diagonal_totals

end MathLibrary.ClassicalNumberTheory
