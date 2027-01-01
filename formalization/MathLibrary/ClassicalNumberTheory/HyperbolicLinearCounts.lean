import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open scoped Matrix BigOperators

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- The original odd-prime hypothesis makes 2 invertible in the actual Fp.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_two_ne_zero (hodd : Odd p) : (2:ZMod p)≠0 := by
  have hp : Nat.Prime p := Fact.out
  have hne : p≠2 := by
    intro h
    subst p
    exact (by decide : ¬Odd (2:ℕ)) hodd
  have hlt : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm hne)
  intro hz
  change ((2:ℕ):ZMod p)=0 at hz
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz))

/-- Nonzero denominators used in the true transformed form.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_denominators (hodd : Odd p) :
    (4:ZMod p)≠0 ∧ (16:ZMod p)≠0 := by
  have h2 := finiteHyperbolic_two_ne_zero p hodd
  have h4 : (4:ZMod p)≠0 := by
    rw [show (4:ZMod p)=2*2 by ring]
    exact mul_ne_zero h2 h2
  refine ⟨h4,?_⟩
  rw [show (16:ZMod p)=4*4 by ring]
  exact mul_ne_zero h4 h4

/-- Actual determinant of the coordinate change matrix, which is nonzero.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_change_det (hodd : Odd p) :
    Matrix.det (!![(1:ZMod p),1;1,-1])=(-2:ZMod p) ∧ (-2:ZMod p)≠0 := by
  constructor
  · rw [Matrix.det_fin_two_of]
    ring
  · exact neg_ne_zero.mpr (finiteHyperbolic_two_ne_zero p hodd)

/-- A genuine linear equivalence for u=x+y, v=x-y with explicit inverse.
Math Workspace anchor: h-bd36d778cca0f697 -/
def finiteHyperbolicLinearChange (hodd : Odd p) :
    (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p) where
  toFun xy := (xy.1+xy.2,xy.1-xy.2)
  invFun uv := ((uv.1+uv.2)/2,(uv.1-uv.2)/2)
  left_inv x := by
    apply Prod.ext
    · change (x.1+x.2+(x.1-x.2))/2=x.1
      apply (div_eq_iff (finiteHyperbolic_two_ne_zero p hodd)).2
      ring
    · change (x.1+x.2-(x.1-x.2))/2=x.2
      apply (div_eq_iff (finiteHyperbolic_two_ne_zero p hodd)).2
      ring
  right_inv uv := by
    apply Prod.ext
    · change (uv.1+uv.2)/2+(uv.1-uv.2)/2=uv.1
      rw [← add_div]
      apply (div_eq_iff (finiteHyperbolic_two_ne_zero p hodd)).2
      ring
    · change (uv.1+uv.2)/2-(uv.1-uv.2)/2=uv.2
      rw [← sub_div]
      apply (div_eq_iff (finiteHyperbolic_two_ne_zero p hodd)).2
      ring
  map_add' x y := by
    apply Prod.ext <;> dsimp <;> ring
  map_smul' c x := by
    apply Prod.ext <;> dsimp <;> ring

/-- The original product and the true transformed difference of squares
agree at every source point, under the actual linear equivalence.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_square_change (hodd : Odd p) (xy : ZMod p × ZMod p) :
    ((finiteHyperbolicLinearChange p hodd xy).1^2-
      (finiteHyperbolicLinearChange p hodd xy).2^2)/4=xy.1*xy.2 := by
  change ((xy.1+xy.2)^2-(xy.1-xy.2)^2)/4=xy.1*xy.2
  apply (div_eq_iff (finiteHyperbolic_denominators p hodd).1).2
  ring

/-- The actual diagonal coefficient product and the source's native
quadratic-character sign, using 1/16=(1/4)² and its nonvanishing.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_sign (hodd : Odd p) :
    (1/4:ZMod p)*(-1/4)=(-1/16:ZMod p) ∧
    quadraticChar (ZMod p) ((-1)*((1/4)*(-1/4)))=1 := by
  have h4 := (finiteHyperbolic_denominators p hodd).1
  have h16 := (finiteHyperbolic_denominators p hodd).2
  have h : (1/4:ZMod p)*(-1/4)=(-1/16:ZMod p) := by
    field_simp [h4,h16]
    ring
  refine ⟨h,?_⟩
  rw [h,show (-1:ZMod p)*(-1/16)=1/16 by ring]
  apply (quadraticChar_one_iff_isSquare (div_ne_zero one_ne_zero h16)).mpr
  refine ⟨(1/4:ZMod p),?_⟩
  field_simp [h4,h16]
  ring

/-- The true original solution set of xy=t over the finite field.
Math Workspace anchor: h-bd36d778cca0f697 -/
def finiteHyperbolicPoints (t : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy => xy.1*xy.2=t)

/-- Actual original equation membership.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolicPoints_mem (t : ZMod p) (xy : ZMod p × ZMod p) :
    xy∈finiteHyperbolicPoints p t ↔ xy.1*xy.2=t := by
  simp [finiteHyperbolicPoints]

/-- The actual target subset of the explicitly transformed quadratic form.
Math Workspace anchor: h-bd36d778cca0f697 -/
def finiteHyperbolicSquarePoints (t : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun uv => (uv.1^2-uv.2^2)/4=t)

/-- The true target membership correspondence induced by the linear change.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_change_mem (hodd : Odd p) (t : ZMod p) (xy : ZMod p × ZMod p) :
    (finiteHyperbolicLinearChange p hodd xy)∈finiteHyperbolicSquarePoints p t ↔
      xy∈finiteHyperbolicPoints p t := by
  simp [finiteHyperbolicSquarePoints,finiteHyperbolicPoints,finiteHyperbolic_square_change]

/-- A genuine bijection between the original and transformed solution subsets.
Math Workspace anchor: h-bd36d778cca0f697 -/
def finiteHyperbolicSolutionEquiv (hodd : Odd p) (t : ZMod p) :
    ↥(finiteHyperbolicPoints p t) ≃ ↥(finiteHyperbolicSquarePoints p t) :=
  (finiteHyperbolicLinearChange p hodd).toEquiv.subtypeEquiv
    (fun xy => (finiteHyperbolic_change_mem p hodd t xy).symm)

/-- The two actual coordinate axes, rather than an assumed count.
Math Workspace anchor: h-bd36d778cca0f697 -/
def finiteHyperbolicXAxis : Finset (ZMod p × ZMod p) :=
  (Finset.univ : Finset (ZMod p)) ×ˢ {(0:ZMod p)}

/-- The other original coordinate axis.
Math Workspace anchor: h-bd36d778cca0f697 -/
def finiteHyperbolicYAxis : Finset (ZMod p × ZMod p) :=
  ({0}:Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))

/-- The actual zero set is the union of the original axes, whose
intersection is exactly the single origin.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_zero_geometry :
    finiteHyperbolicPoints p 0=finiteHyperbolicXAxis p∪finiteHyperbolicYAxis p ∧
    finiteHyperbolicXAxis p∩finiteHyperbolicYAxis p={(0,0)} := by
  constructor
  · ext xy
    simp only [finiteHyperbolicPoints_mem,mul_eq_zero,Finset.mem_union,
      finiteHyperbolicXAxis,finiteHyperbolicYAxis,Finset.mem_product,Finset.mem_univ,
      Finset.mem_singleton,true_and,and_true]
    exact or_comm
  · ext xy
    rcases xy with ⟨x,y⟩
    simp only [finiteHyperbolicXAxis,finiteHyperbolicYAxis,Finset.mem_inter,
      Finset.mem_product,Finset.mem_univ,Finset.mem_singleton,true_and,and_true,Prod.mk.injEq]
    exact and_comm

/-- Actual cardinality of each axis, from the whole field coordinate.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_axis_cards :
    (finiteHyperbolicXAxis p).card=p ∧ (finiteHyperbolicYAxis p).card=p := by
  constructor
  · rw [finiteHyperbolicXAxis,Finset.card_product,Finset.card_univ,Finset.card_singleton,ZMod.card,mul_one]
  · rw [finiteHyperbolicYAxis,Finset.card_product,Finset.card_singleton,Finset.card_univ,ZMod.card,one_mul]

/-- Inclusion-exclusion on the true zero set: 2p−1 points.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_zero_count : (finiteHyperbolicPoints p 0).card=2*p-1 := by
  have h := Finset.card_union_add_card_inter (finiteHyperbolicXAxis p) (finiteHyperbolicYAxis p)
  rw [← (finiteHyperbolic_zero_geometry p).1,(finiteHyperbolic_zero_geometry p).2,
    Finset.card_singleton,(finiteHyperbolic_axis_cards p).1,(finiteHyperbolic_axis_cards p).2] at h
  apply Nat.eq_sub_of_add_eq
  rw [two_mul]
  exact h

/-- For nonzero t a true bijection: choose the nonzero first coordinate
and the second coordinate is uniquely t/x.
Math Workspace anchor: h-bd36d778cca0f697 -/
def finiteHyperbolic_nonzeroEquiv (t : ZMod p) (ht : t≠0) :
    {x : ZMod p // x≠0} ≃ ↥(finiteHyperbolicPoints p t) where
  toFun x := ⟨(x.val,t/x.val),by
    apply (finiteHyperbolicPoints_mem p t _).mpr
    change x.val*(t/x.val)=t
    field_simp [x.property]⟩
  invFun xy := ⟨xy.val.1,by
    intro h
    have he := (finiteHyperbolicPoints_mem p t xy.val).mp xy.property
    rw [h,zero_mul] at he
    exact ht he.symm⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change t/xy.val.1=xy.val.2
      have he := (finiteHyperbolicPoints_mem p t xy.val).mp xy.property
      have hx : xy.val.1≠0 := by
        intro h
        rw [h,zero_mul] at he
        exact ht he.symm
      apply (div_eq_iff hx).2
      rw [mul_comm]
      exact he.symm

/-- Every true nonzero target has p−1 actual points.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_nonzero_count (t : ZMod p) (ht : t≠0) :
    (finiteHyperbolicPoints p t).card=p-1 := by
  calc
    _ = Fintype.card (↥(finiteHyperbolicPoints p t)) := (Fintype.card_coe _).symm
    _ = Fintype.card {x : ZMod p // x≠0} := (Fintype.card_congr (finiteHyperbolic_nonzeroEquiv p t ht)).symm
    _ = _ := by
      rw [Fintype.card_subtype_compl (fun x : ZMod p => x=0),Fintype.card_subtype_eq 0,ZMod.card]

/-- Actual transformed solution count agrees with the original via the
certified linear change of variables, for every target.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_square_count_eq (hodd : Odd p) (t : ZMod p) :
    (finiteHyperbolicSquarePoints p t).card=(finiteHyperbolicPoints p t).card := by
  rw [← Fintype.card_coe,← Fintype.card_coe]
  exact (Fintype.card_congr (finiteHyperbolicSolutionEquiv p hodd t)).symm

/-- Complete actual source conclusions in odd prime characteristic, not
assuming the general diagonal-form point-count theorem.
Math Workspace anchor: h-bd36d778cca0f697 -/
theorem finiteHyperbolic_square_counts (hodd : Odd p) :
    (finiteHyperbolicSquarePoints p 0).card=2*p-1 ∧
    ∀ t : ZMod p, t≠0 → (finiteHyperbolicSquarePoints p t).card=p-1 := by
  constructor
  · rw [finiteHyperbolic_square_count_eq p hodd,finiteHyperbolic_zero_count]
  · intro t ht
    rw [finiteHyperbolic_square_count_eq p hodd,finiteHyperbolic_nonzero_count p t ht]

#check finiteHyperbolic_two_ne_zero
#print axioms finiteHyperbolic_two_ne_zero
#check finiteHyperbolic_denominators
#print axioms finiteHyperbolic_denominators
#check finiteHyperbolic_change_det
#print axioms finiteHyperbolic_change_det
#check finiteHyperbolicLinearChange
#print axioms finiteHyperbolicLinearChange
#check finiteHyperbolic_square_change
#print axioms finiteHyperbolic_square_change
#check finiteHyperbolic_sign
#print axioms finiteHyperbolic_sign
#check finiteHyperbolicPoints
#print axioms finiteHyperbolicPoints
#check finiteHyperbolicPoints_mem
#print axioms finiteHyperbolicPoints_mem
#check finiteHyperbolicSquarePoints
#print axioms finiteHyperbolicSquarePoints
#check finiteHyperbolic_change_mem
#print axioms finiteHyperbolic_change_mem
#check finiteHyperbolicSolutionEquiv
#print axioms finiteHyperbolicSolutionEquiv
#check finiteHyperbolicXAxis
#print axioms finiteHyperbolicXAxis
#check finiteHyperbolicYAxis
#print axioms finiteHyperbolicYAxis
#check finiteHyperbolic_zero_geometry
#print axioms finiteHyperbolic_zero_geometry
#check finiteHyperbolic_axis_cards
#print axioms finiteHyperbolic_axis_cards
#check finiteHyperbolic_zero_count
#print axioms finiteHyperbolic_zero_count
#check finiteHyperbolic_nonzeroEquiv
#print axioms finiteHyperbolic_nonzeroEquiv
#check finiteHyperbolic_nonzero_count
#print axioms finiteHyperbolic_nonzero_count
#check finiteHyperbolic_square_count_eq
#print axioms finiteHyperbolic_square_count_eq
#check finiteHyperbolic_square_counts
#print axioms finiteHyperbolic_square_counts

end MathLibrary.ClassicalNumberTheory
