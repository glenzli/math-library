import MathLibrary.ClassicalNumberTheory.FermatCubicSeven
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- The genuine prime-field unit group has a generator of order p−1,
regarded as an actual primitive root in the field itself.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_primitive (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ g : ZMod p, IsPrimitiveRoot g (p-1) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have he : orderOf g=p-1 := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card_units] using hg
  exact ⟨(g:ZMod p),IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr he)⟩

/-- For an odd prime, the actual half-power of a full primitive
generator is exactly negative one, as in the original solution.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_negative_one (p : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (g : ZMod p) (hg : IsPrimitiveRoot g (p-1)) :
    g^((p-1)/2)= -1 := by
  have hn : 0<p-1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  have htwo : 2∣p-1 := even_iff_two_dvd.mp ((Fact.out : Nat.Prime p).even_sub_one hp)
  have hprod : p-1=(p-1)/2*2 := (Nat.div_mul_cancel htwo).symm
  exact (hg.pow hn hprod).eq_neg_one_of_two_right

/-- The actual existence of a field root of negative one is equivalent to
m dividing the half-group order, using the genuine generator exponents
and the native cyclic congruence, with m a positive divisor of p−1.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_root_exists (p m : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (hm : m≠0) (hdiv : m∣p-1) :
    (∃ x : ZMod p, x^m= -1) ↔ m∣(p-1)/2 := by
  obtain ⟨g,hg⟩ := fermatZero_primitive p
  have hhalf := fermatZero_negative_one p hp g hg
  letI : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt).ne'⟩
  constructor
  · rintro ⟨x,hx⟩
    have hx0 : x≠0 := by
      intro h
      rw [h,zero_pow hm] at hx
      exact (neg_ne_zero.mpr one_ne_zero) hx.symm
    obtain ⟨j,hjlt,hj⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
    have he : g^(j*m)=g^((p-1)/2) := by rw [pow_mul,hj,hx,hhalf]
    have hmod := (hg.isOfFinOrder (NeZero.ne (p-1))).pow_eq_pow_iff_modEq.mp he
    rw [←hg.eq_orderOf] at hmod
    exact Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd hdiv).symm.trans (dvd_mul_left m j).modEq_zero_nat)
  · rintro ⟨j,hj⟩
    refine ⟨g^j,?_⟩
    rw [←pow_mul,Nat.mul_comm j m,←hj,hhalf]

/-- The actual root set is exactly the native root finset of Xᵐ+1.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_root_finset (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) :
    fermatCurveRoots p m (-1)=Polynomial.nthRootsFinset m (-1:ZMod p) := by
  ext1 x
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm)]
  simp only [fermatCurveRoots,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The exact cardinal of the actual negative-one root set is m if the
half-order divisibility holds and zero otherwise. Native primitive-root
multiplicity and nodup results justify the finite set cardinal, not merely
a polynomial multiplicity count.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_root_count (p m : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (hm : m≠0) (hdiv : m∣p-1) :
    (fermatCurveRoots p m (-1)).card=if m∣(p-1)/2 then m else 0 := by
  classical
  obtain ⟨g,hg⟩ := fermatZero_primitive p
  have hn : 0<p-1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt
  have hprim : IsPrimitiveRoot (g^((p-1)/m)) m :=
    hg.pow hn (Nat.div_mul_cancel hdiv).symm
  have hnd := hprim.nthRoots_nodup (a:=(-1:ZMod p)) (neg_ne_zero.mpr one_ne_zero)
  rw [fermatZero_root_finset p m hm,Polynomial.nthRootsFinset_def,
    Multiset.toFinset_card_of_nodup hnd,hprim.card_nthRoots,
    fermatZero_root_exists p m hp hm hdiv]
  by_cases hd : m∣(p-1)/2 <;> simp [hd]

/-- The actual zero-target fiber at y=0 is precisely the original origin.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_zero_fiber (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) :
    (fermatCurveAffine p m 0).filter (fun v => v.2=0) = {(0,0)} := by
  ext1 v
  simp only [fermatCurveAffine,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨he,hy⟩
    have hx : v.1^m=0 := by simpa [hy,zero_pow hm] using he
    exact Prod.ext (eq_zero_of_pow_eq_zero hx) hy
  · rintro rfl
    simp [zero_pow hm]

/-- For any nonzero second coordinate, the actual fiber consists exactly
of the image of the genuine roots of negative one by r↦(ry,y).
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_nonzero_fiber (p m : ℕ) [Fact (Nat.Prime p)]
    (y : ZMod p) (hy : y≠0) :
    (fermatCurveAffine p m 0).filter (fun v => v.2=y) =
      (fermatCurveRoots p m (-1)).image (fun x => (x*y,y)) := by
  ext1 v
  simp only [fermatCurveAffine,fermatCurveRoots,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_image]
  constructor
  · rintro ⟨he,hv⟩
    have hs : v.1^m+y^m=0 := by simpa only [hv] using he
    refine ⟨v.1/y,?_,?_⟩
    · rw [div_pow,eq_neg_of_add_eq_zero_left hs,neg_div,div_self (pow_ne_zero _ hy)]
    · exact Prod.ext (div_mul_cancel₀ _ hy) hv.symm
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by rw [mul_pow,hx,neg_one_mul,neg_add_cancel],rfl⟩

/-- Each genuine nonzero-y fiber has the root set cardinal, because
multiplication by that particular nonzero y is injective.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_fiber_count (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) (y : ZMod p) :
    ((fermatCurveAffine p m 0).filter (fun v => v.2=y)).card =
      if y=0 then 1 else (fermatCurveRoots p m (-1)).card := by
  by_cases hy : y=0
  · subst y
    rw [fermatZero_zero_fiber p m hm,if_pos rfl,Finset.card_singleton]
  · rw [fermatZero_nonzero_fiber p m y hy,if_neg hy]
    apply Finset.card_image_of_injective
    intro a b h
    exact mul_right_cancel₀ hy (congrArg Prod.fst h)

/-- Actual zero-target affine cardinal, computed by partitioning the
original finite set by the second coordinate: one origin plus all
p−1 nonzero-y fibers of the true root cardinal.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_affine_count_root (p m : ℕ) [Fact (Nat.Prime p)] (hm : m≠0) :
    (fermatCurveAffine p m 0).card=1+(p-1)*(fermatCurveRoots p m (-1)).card := by
  let s := (Finset.univ : Finset (ZMod p)).erase 0
  let f : ZMod p → ℕ := fun y => if y=0 then 1 else (fermatCurveRoots p m (-1)).card
  have hc : s.card=p-1 := by
    change ((Finset.univ : Finset (ZMod p)).erase 0).card=p-1
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0:ZMod p)),Finset.card_univ,ZMod.card]
  have hs : (∑ y ∈ s, f y)=s.card*(fermatCurveRoots p m (-1)).card := by
    apply Finset.sum_const_nat
    intro y hy
    exact if_neg (Finset.ne_of_mem_erase hy)
  calc
    _ = ∑ y : ZMod p, ((fermatCurveAffine p m 0).filter (fun v => v.2=y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ y : ZMod p, f y := by simp only [f,fermatZero_fiber_count p m hm]
    _ = (∑ y ∈ s, f y)+f 0 :=
      (Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0:ZMod p))).symm
    _ = _ := by rw [hs,hc]; simp only [f,if_pos rfl]; omega

/-- The complete count in both original cases, with the actual root
cardinal substituted into the actual affine count.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero_affine_count (p m : ℕ) [Fact (Nat.Prime p)] (hp : p≠2)
    (hm : 2≤m) (hdiv : m∣p-1) :
    (fermatCurveAffine p m 0).card=
      if m∣(p-1)/2 then 1+m*(p-1) else 1 := by
  have hm0 : m≠0 := by omega
  rw [fermatZero_affine_count_root p m hm0,fermatZero_root_count p m hp hm0 hdiv]
  split_ifs <;> simp [mul_comm]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- In the source concrete zero-target example the actual affine set
is just the origin, the infinity set is empty, and the true projective
scalar quotient has only one point rather than p+1=6.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero5_actual_counts :
    fermatCurveAffine 5 4 0={(0,0)} ∧
    fermatCurveRoots 5 4 (-1)=∅ ∧
    fermatCurveProjectiveCard 5 4 (by decide) 0=1 := by
  have ha : fermatCurveAffine 5 4 0={(0,0)} := by decide
  have hr : fermatCurveRoots 5 4 (-1)=∅ := by decide
  refine ⟨ha,hr,?_⟩
  rw [fermatCurve_projective_chart_count,ha,hr,Finset.card_singleton,Finset.card_empty,add_zero]

/-- Actual homogeneous polynomial X⁴+Y⁴ at zero target, over the real
source field. The third variable Z is absent.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
noncomputable def fermatZero5_homogeneous : MvPolynomial (Fin 3) (ZMod 5) :=
  (MvPolynomial.X 0)^4+(MvPolynomial.X 1)^4

/-- The actual canonical projective homogeneous coordinates [0:0:1].
Math Workspace anchor: h-c85ec0c22cedaf72 -/
def fermatZero5_singular_point (i : Fin 3) : ZMod 5 :=
  if i=2 then 1 else 0

/-- The genuine nonzero homogeneous representative of this point,
in the already defined original scalar-quotient domain.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
def fermatZero5_singular_rep : FermatCurveRep 5 4 0 := ⟨(0,0,1),by decide⟩

/-- The same actual coordinates are used for the polynomial evaluation
and the nonzero homogeneous representative.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero5_singular_coordinates :
    (fermatZero5_singular_point 0,fermatZero5_singular_point 1,
      fermatZero5_singular_point 2)=fermatZero5_singular_rep.val := by decide

/-- The point is on the actual homogeneous curve, and all three native
formal partial derivatives of that exact polynomial evaluate to zero.
This verifies the source's singularity witness, not a proxy Jacobian.
Math Workspace anchor: h-c85ec0c22cedaf72 -/
theorem fermatZero5_singular :
    MvPolynomial.eval fermatZero5_singular_point fermatZero5_homogeneous=0 ∧
    ∀ i : Fin 3, MvPolynomial.eval fermatZero5_singular_point
      (MvPolynomial.pderiv i fermatZero5_homogeneous)=0 := by
  constructor
  · norm_num [fermatZero5_homogeneous,fermatZero5_singular_point]
    decide
  · intro i
    fin_cases i <;>
      norm_num [fermatZero5_homogeneous,fermatZero5_singular_point,
        MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X] <;> decide

#check fermatZero_primitive
#print axioms fermatZero_primitive
#check fermatZero_negative_one
#print axioms fermatZero_negative_one
#check fermatZero_root_exists
#print axioms fermatZero_root_exists
#check fermatZero_root_finset
#print axioms fermatZero_root_finset
#check fermatZero_root_count
#print axioms fermatZero_root_count
#check fermatZero_zero_fiber
#print axioms fermatZero_zero_fiber
#check fermatZero_nonzero_fiber
#print axioms fermatZero_nonzero_fiber
#check fermatZero_fiber_count
#print axioms fermatZero_fiber_count
#check fermatZero_affine_count_root
#print axioms fermatZero_affine_count_root
#check fermatZero_affine_count
#print axioms fermatZero_affine_count
#check fermatZero5_actual_counts
#print axioms fermatZero5_actual_counts
#check fermatZero5_homogeneous
#print axioms fermatZero5_homogeneous
#check fermatZero5_singular_point
#print axioms fermatZero5_singular_point
#check fermatZero5_singular_rep
#print axioms fermatZero5_singular_rep
#check fermatZero5_singular_coordinates
#print axioms fermatZero5_singular_coordinates
#check fermatZero5_singular
#print axioms fermatZero5_singular

end MathLibrary.ClassicalNumberTheory
