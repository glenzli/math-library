import MathLibrary.ClassicalNumberTheory.CubicExtensionZetaSeven
import Mathlib.Data.Fintype.Units
import Mathlib.Logic.Equiv.Sum
import Mathlib.RingTheory.Norm.Defs

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The degree-two native coefficient chart needs only the seven linear
and forty-nine quadratic base-field tuples. 
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_coeff_counts :
    (extensionCubicGoodLinear 2 2).card=1 ∧ (extensionCubicGoodQuad 2).card=2 := by
  exact ⟨by decide,by decide⟩

/-- The actual common nonzero cube values in the quadratic extension,
by exact native minimal-polynomial fibers and the bounded coefficient chart.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_common_values [Fintype (GaloisField 7 2)] :
    (extensionCubicGoodValues 2 2).card=5 := by
  rw [extensionCubic_goodValues_prime 2 (by decide),extensionCubic_linear_chart_card 2 (by decide),
    extensionCubic_quad_chart_card,extensionCubic_twist_coeff_counts.1,
    extensionCubic_twist_coeff_counts.2]

/-- In the actual quadratic extension, the embedded base value two is
nonzero and its norm-square is not one.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_quadratic_norm :
    let t := algebraMap (ZMod 7) (GaloisField 7 2) 2
    t≠0 ∧ (Algebra.norm (ZMod 7) t)^2≠1 := by
  dsimp only
  refine ⟨(_root_.map_ne_zero (algebraMap (ZMod 7) (GaloisField 7 2))).2 (by decide),?_⟩
  rw [Algebra.norm_algebraMap,GaloisField.finrank 7 (by decide : (2:ℕ)≠0)]
  decide

/-- No boundary root fiber contributes for t=2 in degree two; precisely
the common nonzero cube values have weight nine.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_quadratic_weight [Fintype (GaloisField 7 2)]
    [DecidableEq (GaloisField 7 2)] (x : GaloisField 7 2) :
    (extensionCubicRoots (GaloisField 7 2) x).card *
      (extensionCubicRoots (GaloisField 7 2) (algebraMap (ZMod 7) (GaloisField 7 2) 2-x)).card =
        if x∈extensionCubicGoodValues 2 2 then 9 else 0 := by
  classical
  let t := algebraMap (ZMod 7) (GaloisField 7 2) 2
  have ht : t≠0 := extensionCubic_twist_quadratic_norm.1
  have hN : (Algebra.norm (ZMod 7) t)^2≠1 := extensionCubic_twist_quadratic_norm.2
  change (extensionCubicRoots (GaloisField 7 2) x).card *
    (extensionCubicRoots (GaloisField 7 2) (t-x)).card = _
  rw [extensionCubic_root_count,extensionCubic_root_count]
  have hm : x∈extensionCubicGoodValues 2 2 ↔
      (Algebra.norm (ZMod 7) x)^2=1 ∧ (Algebra.norm (ZMod 7) (t-x))^2=1 := by
    unfold extensionCubicGoodValues
    simp [t]
  simp only [hm]
  by_cases hx : x=0
  · subst x
    simp [ht,hN]
  by_cases hy : x=t
  · subst x
    simp [ht,hN]
  have hs : t-x≠0 := sub_ne_zero.mpr (fun h => hy h.symm)
  by_cases ha : (Algebra.norm (ZMod 7) x)^2=1 <;>
    by_cases hb : (Algebra.norm (ZMod 7) (t-x))^2=1 <;>
    simp [hx,hs,ha,hb]

/-- Exact actual affine count in degree two, not a value inferred from
the zeta polynomial.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_affine_quadratic [Fintype (GaloisField 7 2)]
    [DecidableEq (GaloisField 7 2)] :
    (extensionCubicAffine (GaloisField 7 2) (algebraMap (ZMod 7) (GaloisField 7 2) 2)).card=45 := by
  classical
  rw [extensionCubic_affine_fibers]
  simp_rw [extensionCubic_twist_quadratic_weight]
  rw [←Finset.sum_filter]
  have hs : (Finset.univ : Finset (GaloisField 7 2)).filter
      (fun x => x∈extensionCubicGoodValues 2 2)=extensionCubicGoodValues 2 2 := by
    ext u
    simp
  rw [hs,Finset.sum_const_nat (fun _ _ => rfl),extensionCubic_twist_common_values]

/-- Actual projective point count over the quadratic extension.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_points_quadratic : extensionCubicPoints 2 2=48 := by
  letI : Fintype (GaloisField 7 2) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 2) := Classical.decEq _
  unfold extensionCubicPoints
  rw [extensionCubic_projective_chart_count,extensionCubic_twist_affine_quadratic,
    extensionCubic_infinity_count]

/-- The actual multiplicative generator of the 342-element unit group:
every embedded nonzero base value has exponent divisible by 57, as
seen from its sixth power. This is the source's concrete cyclic argument.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_base_power57 :
    ∃ g : (GaloisField 7 3)ˣ, orderOf g=342 ∧
      ∀ a : ZMod 7, a≠0 → ∃ k : ℕ,
        (↑(g^(57*k)):GaloisField 7 3)=algebraMap (ZMod 7) (GaloisField 7 3) a := by
  classical
  let K := GaloisField 7 3
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=Kˣ)
  have hord : orderOf g=342 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg,Nat.card_units]
    change Nat.card (GaloisField 7 3)-1=342
    rw [GaloisField.card 7 3 (by decide : (3:ℕ)≠0)]
    decide
  refine ⟨g,hord,?_⟩
  intro a ha
  let u : Kˣ := Units.mk0 (algebraMap (ZMod 7) K a) ((_root_.map_ne_zero (algebraMap (ZMod 7) K)).2 ha)
  obtain ⟨j,hj⟩ := hg u
  change g^j=u at hj
  have hu : u^6=1 := by
    apply Units.ext
    change (algebraMap (ZMod 7) K a)^6=1
    rw [←map_pow,show a^6=1 from ZMod.pow_card_sub_one_eq_one ha,map_one]
  have hp : g^(j*6)=1 := by rw [pow_mul,hj,hu]
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [hord] at hd
  obtain ⟨k,hk⟩ := hd
  have hjk : j=57*k := by omega
  refine ⟨k,?_⟩
  have he : g^(57*k)=u := by rw [←hjk,hj]
  exact congrArg (fun w : Kˣ => (w:K)) he

/-- The embedded value two is an actual nonzero cube in the cubic
extension; the cube root comes from the concrete 57=3·19 exponent.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_cube_root :
    ∃ r : GaloisField 7 3, r≠0 ∧ r^3=algebraMap (ZMod 7) (GaloisField 7 3) 2 := by
  obtain ⟨g,_,hg⟩ := extensionCubic_base_power57
  obtain ⟨k,hk⟩ := hg 2 (by decide)
  refine ⟨(↑(g^(19*k)):GaloisField 7 3),Units.ne_zero _,?_⟩
  have h : (g^(19*k))^3=g^(57*k) := by
    rw [←pow_mul,show 19*k*3=57*k by omega]
  have he : (↑(g^(19*k)):GaloisField 7 3)^3=(↑(g^(57*k)):GaloisField 7 3) := by
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun w : (GaloisField 7 3)ˣ => (w:GaloisField 7 3)) h
  exact he.trans hk

/-- The actual affine coordinate scaling and its inverse, not a numerical
identity of cardinalities.
Math Workspace anchor: h-b3dc550dbaff593a -/
def extensionCubic_affine_scaleEquiv (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (r : K) (hr : r≠0) : ↥(extensionCubicAffine K 1) ≃ ↥(extensionCubicAffine K (r^3)) where
  toFun := fun x => ⟨(r*x.val.1,r*x.val.2),by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hx := (Finset.mem_filter.mp x.property).2
    change x.val.1^3+x.val.2^3=1 at hx
    change (r*x.val.1)^3+(r*x.val.2)^3=r^3
    rw [mul_pow,mul_pow,←mul_add,hx,mul_one]⟩
  invFun := fun x => ⟨(r⁻¹*x.val.1,r⁻¹*x.val.2),by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hx := (Finset.mem_filter.mp x.property).2
    change x.val.1^3+x.val.2^3=r^3 at hx
    change (r⁻¹*x.val.1)^3+(r⁻¹*x.val.2)^3=1
    rw [mul_pow,mul_pow,←mul_add,hx,←mul_pow,inv_mul_cancel₀ hr,one_pow]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change (r⁻¹*(r*x.val.1),r⁻¹*(r*x.val.2))=x.val
    apply Prod.ext <;> simp only [←mul_assoc,inv_mul_cancel₀ hr,one_mul]
  right_inv := by
    intro x
    apply Subtype.ext
    change (r*(r⁻¹*x.val.1),r*(r⁻¹*x.val.2))=x.val
    apply Prod.ext <;> simp only [←mul_assoc,mul_inv_cancel₀ hr,one_mul]

/-- The induced actual projective bijection using the proven normalization
charts. The infinity chart stays unchanged since both x and y are scaled.
Math Workspace anchor: h-b3dc550dbaff593a -/
noncomputable def extensionCubic_projective_scaleEquiv (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] (r : K) (hr : r≠0) :
    ExtensionCubicProjective K 1 ≃ ExtensionCubicProjective K (r^3) :=
  (extensionCubicProjectiveEquiv K 1).trans
    ((Equiv.sumCongr (extensionCubic_affine_scaleEquiv K r hr) (Equiv.refl _)).trans
      (extensionCubicProjectiveEquiv K (r^3)).symm)

/-- The precise cardinal transport through the actual projective charts.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_projective_scale_card (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] (r : K) (hr : r≠0) :
    extensionCubicProjectiveCard K 1=extensionCubicProjectiveCard K (r^3) := by
  rw [extensionCubic_projective_chart_count,extensionCubic_projective_chart_count]
  have he := Fintype.card_congr (extensionCubic_affine_scaleEquiv K r hr)
  rw [Fintype.card_coe,Fintype.card_coe] at he
  rw [he]

/-- The actual cubic extension projective count agrees with that of the
first curve by the actual scaling bijection.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_points_cubic : extensionCubicPoints 3 2=324 := by
  letI : Fintype (GaloisField 7 3) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 7 3) := Classical.decEq _
  obtain ⟨r,hr,h⟩ := extensionCubic_twist_cube_root
  have hh : extensionCubicPoints 3 1=extensionCubicPoints 3 2 := by
    unfold extensionCubicPoints
    simp only [map_one]
    rw [←h,←extensionCubic_projective_scale_card (GaloisField 7 3) r hr]
  exact hh.symm.trans extensionCubic_points_one.2

/-- The two actual reciprocal-root factors for the second base value.
Math Workspace anchor: h-b3dc550dbaff593a -/
noncomputable def extensionCubicTwistAlpha : ℂ :=
  -((cubicJacobiChar*cubicJacobiChar) 2)*jacobiSum cubicJacobiChar cubicJacobiChar

/-- The other actual reciprocal-root factor for the second base value.
Math Workspace anchor: h-b3dc550dbaff593a -/
noncomputable def extensionCubicTwistBeta : ℂ :=
  -((cubicJacobiChar^2*cubicJacobiChar^2) 2)*jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2)

/-- The actual squared character evaluated at two, using the verified
base character table and primitive cube-root relation.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_character_value : (cubicJacobiChar^2) 2=cubicJacobiOmega := by
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),cubicJacobi_values.2.2.2.1,
    ←pow_mul,show 2*2=3+1 by decide,pow_add,cubicJacobiOmega_properties.1,one_mul,pow_one]

/-- Exact sum and product of both genuine twisted reciprocal roots,
from their actual finite Jacobi sums.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_sum_product :
    extensionCubicTwistAlpha+extensionCubicTwistBeta= -4 ∧
      extensionCubicTwistAlpha*extensionCubicTwistBeta=7 := by
  constructor
  · unfold extensionCubicTwistAlpha extensionCubicTwistBeta
    rw [fermatCubicJacobi_products.1,fermatCubicJacobi_products.2.1,
      extensionCubic_twist_character_value,cubicJacobi_values.2.2.2.1,
      cubicJacobi_sums.1,cubicJacobi_sums.2]
    linear_combination -2*cubicJacobiOmega_properties.2.1-6*cubicJacobiOmega_properties.1
  · unfold extensionCubicTwistAlpha extensionCubicTwistBeta
    rw [fermatCubicJacobi_products.1,fermatCubicJacobi_products.2.1,
      extensionCubic_twist_character_value,cubicJacobi_values.2.2.2.1]
    calc
      _ = cubicJacobiOmega^3*(jacobiSum cubicJacobiChar cubicJacobiChar *
          jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2)) := by ring
      _ = _ := by rw [cubicJacobiOmega_properties.1,cubicJacobi_product.1,one_mul]

/-- The actual product over the already-proved complete character index,
not a hypothesized polynomial of the desired degree.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_numerator : extensionCubicNumerator 2=
    1+Polynomial.C (4:ℂ)*Polynomial.X+Polynomial.C (7:ℂ)*Polynomial.X^2 := by
  classical
  have hd : (cubicJacobiChar,cubicJacobiChar)∉
      ({(cubicJacobiChar^2,cubicJacobiChar^2)} :
        Finset (MulChar (ZMod 7) ℂ × MulChar (ZMod 7) ℂ)) := by
    intro h
    exact extensionCubic_char_two.1 (congrArg Prod.fst (Finset.mem_singleton.mp h))
  rw [extensionCubicNumerator,extensionCubicIndices_two,Finset.prod_insert hd,Finset.prod_singleton]
  change (1-C extensionCubicTwistAlpha*X)*(1-C extensionCubicTwistBeta*X)=_
  calc
    _ = 1-C (extensionCubicTwistAlpha+extensionCubicTwistBeta)*X+
        C (extensionCubicTwistAlpha*extensionCubicTwistBeta)*X^2 := by rw [map_add,map_mul]; ring
    _ = _ := by rw [extensionCubic_twist_sum_product.1,extensionCubic_twist_sum_product.2]; simp

/-- The genuine power sum of the actual two twisted reciprocal roots.
Math Workspace anchor: h-b3dc550dbaff593a -/
noncomputable def extensionCubicTwistPowerSum (n : ℕ) : ℂ :=
  extensionCubicTwistAlpha^n+extensionCubicTwistBeta^n

/-- Exact recurrence for the actual twisted roots.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_power_sum_recurrence (n : ℕ) :
    extensionCubicTwistPowerSum (n+2)= -4*extensionCubicTwistPowerSum (n+1)-7*extensionCubicTwistPowerSum n := by
  have ha : extensionCubicTwistAlpha^2 = -4*extensionCubicTwistAlpha-7 := by
    calc
      _ = (extensionCubicTwistAlpha+extensionCubicTwistBeta)*extensionCubicTwistAlpha-
          extensionCubicTwistAlpha*extensionCubicTwistBeta := by ring
      _ = _ := by rw [extensionCubic_twist_sum_product.1,extensionCubic_twist_sum_product.2]
  have hb : extensionCubicTwistBeta^2 = -4*extensionCubicTwistBeta-7 := by
    calc
      _ = (extensionCubicTwistAlpha+extensionCubicTwistBeta)*extensionCubicTwistBeta-
          extensionCubicTwistAlpha*extensionCubicTwistBeta := by ring
      _ = _ := by rw [extensionCubic_twist_sum_product.1,extensionCubic_twist_sum_product.2]
  unfold extensionCubicTwistPowerSum
  rw [pow_add extensionCubicTwistAlpha n 2,pow_add extensionCubicTwistBeta n 2,ha,hb,
    pow_succ extensionCubicTwistAlpha n,pow_succ extensionCubicTwistBeta n]
  ring

/-- Actual numerical values from the recurrence itself, independent of
the direct finite point counts.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_twist_power_sum_values :
    extensionCubicTwistPowerSum 0=2 ∧ extensionCubicTwistPowerSum 1= -4 ∧
      extensionCubicTwistPowerSum 2=2 ∧ extensionCubicTwistPowerSum 3=20 := by
  have h0 : extensionCubicTwistPowerSum 0=2 := by norm_num [extensionCubicTwistPowerSum]
  have h1 : extensionCubicTwistPowerSum 1= -4 := by
    simpa only [extensionCubicTwistPowerSum,pow_one] using extensionCubic_twist_sum_product.1
  have h2 := extensionCubic_twist_power_sum_recurrence 0
  change extensionCubicTwistPowerSum 2= -4*extensionCubicTwistPowerSum 1-7*extensionCubicTwistPowerSum 0 at h2
  rw [h1,h0] at h2
  norm_num at h2
  have h3 := extensionCubic_twist_power_sum_recurrence 1
  change extensionCubicTwistPowerSum 3= -4*extensionCubicTwistPowerSum 2-7*extensionCubicTwistPowerSum 1 at h3
  rw [h2,h1] at h3
  norm_num at h3
  exact ⟨h0,h1,h2,h3⟩

/-- Complete exercise 42.3: actual t=2 base and extension counts,
numerator and recurrence match; explicit comparison with t=1.
Math Workspace anchor: h-b3dc550dbaff593a -/
theorem extensionCubic_ex42_3 :
    fermatCurveProjectiveCard 7 3 (by decide) 2=12 ∧
    extensionCubicNumerator 2=1+Polynomial.C (4:ℂ)*Polynomial.X+Polynomial.C (7:ℂ)*Polynomial.X^2 ∧
    (∀ n : ℕ, extensionCubicTwistPowerSum (n+2)= -4*extensionCubicTwistPowerSum (n+1)-7*extensionCubicTwistPowerSum n) ∧
    extensionCubicTwistPowerSum 0=2 ∧ extensionCubicTwistPowerSum 1= -4 ∧
    extensionCubicTwistPowerSum 2=2 ∧ extensionCubicTwistPowerSum 3=20 ∧
    extensionCubicPoints 2 2=48 ∧ extensionCubicPoints 3 2=324 ∧
    (extensionCubicPoints 2 2:ℂ)=7^2+1-extensionCubicTwistPowerSum 2 ∧
    (extensionCubicPoints 3 2:ℂ)=7^3+1-extensionCubicTwistPowerSum 3 ∧
    fermatCurveProjectiveCard 7 3 (by decide) 1≠fermatCurveProjectiveCard 7 3 (by decide) 2 ∧
    extensionCubicPoints 2 1≠extensionCubicPoints 2 2 ∧ extensionCubicPoints 3 1=extensionCubicPoints 3 2 := by
  obtain ⟨h0,h1,h2,h3⟩ := extensionCubic_twist_power_sum_values
  refine ⟨fermatCubic7_projective_counts.2.2,extensionCubic_twist_numerator,
    extensionCubic_twist_power_sum_recurrence,h0,h1,h2,h3,extensionCubic_twist_points_quadratic,
    extensionCubic_twist_points_cubic,?_,?_,?_,?_,?_⟩
  · rw [extensionCubic_twist_points_quadratic,h2]
    norm_num
  · rw [extensionCubic_twist_points_cubic,h3]
    norm_num
  · rw [fermatCubic7_projective_counts.2.1,fermatCubic7_projective_counts.2.2]
    decide
  · rw [extensionCubic_points_one.1,extensionCubic_twist_points_quadratic]
    decide
  · rw [extensionCubic_points_one.2,extensionCubic_twist_points_cubic]


#check extensionCubic_twist_coeff_counts
#print axioms extensionCubic_twist_coeff_counts
#check extensionCubic_twist_common_values
#print axioms extensionCubic_twist_common_values
#check extensionCubic_twist_quadratic_norm
#print axioms extensionCubic_twist_quadratic_norm
#check extensionCubic_twist_quadratic_weight
#print axioms extensionCubic_twist_quadratic_weight
#check extensionCubic_twist_affine_quadratic
#print axioms extensionCubic_twist_affine_quadratic
#check extensionCubic_twist_points_quadratic
#print axioms extensionCubic_twist_points_quadratic
#check extensionCubic_base_power57
#print axioms extensionCubic_base_power57
#check extensionCubic_twist_cube_root
#print axioms extensionCubic_twist_cube_root
#check extensionCubic_affine_scaleEquiv
#print axioms extensionCubic_affine_scaleEquiv
#check extensionCubic_projective_scaleEquiv
#print axioms extensionCubic_projective_scaleEquiv
#check extensionCubic_projective_scale_card
#print axioms extensionCubic_projective_scale_card
#check extensionCubic_twist_points_cubic
#print axioms extensionCubic_twist_points_cubic
#check extensionCubicTwistAlpha
#print axioms extensionCubicTwistAlpha
#check extensionCubicTwistBeta
#print axioms extensionCubicTwistBeta
#check extensionCubic_twist_character_value
#print axioms extensionCubic_twist_character_value
#check extensionCubic_twist_sum_product
#print axioms extensionCubic_twist_sum_product
#check extensionCubic_twist_numerator
#print axioms extensionCubic_twist_numerator
#check extensionCubicTwistPowerSum
#print axioms extensionCubicTwistPowerSum
#check extensionCubic_twist_power_sum_recurrence
#print axioms extensionCubic_twist_power_sum_recurrence
#check extensionCubic_twist_power_sum_values
#print axioms extensionCubic_twist_power_sum_values
#check extensionCubic_ex42_3
#print axioms extensionCubic_ex42_3

end MathLibrary.ClassicalNumberTheory
