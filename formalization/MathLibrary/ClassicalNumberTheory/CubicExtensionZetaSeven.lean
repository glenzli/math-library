import MathLibrary.ClassicalNumberTheory.CubicExtensionProjectiveCounts
import MathLibrary.ClassicalNumberTheory.FermatCubicJacobiCounts
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exercise42.2 final combined source (part 3/3): actual base character indicator, numerator and power sum recurrence matched to native counts. Private uncompiled draft. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial IntermediateField
open scoped BigOperators IntermediateField
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The actual base character is determined by its value at 3, the
verified generator of the six nonzero elements of F7.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_char_generator_ext (χ η : MulChar (ZMod 7) ℂ)
    (h : χ 3=η 3) : χ=η := by
  apply MulChar.ext
  intro a
  obtain ⟨k,hk⟩ := cubicJacobi_generator.2.2.2.2.2.2.2 (a:ZMod 7) a.ne_zero
  rw [←hk,map_pow,map_pow,h]

/-- Exactly the three genuine base multiplicative characters with cube
one, using the actual primitive complex root and the unit generator.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_char_classification (θ : MulChar (ZMod 7) ℂ) (hθ : θ^3=1) :
    θ=1 ∨ θ=cubicJacobiChar ∨ θ=cubicJacobiChar^2 := by
  have hpow : θ 3^3=1 := by
    rw [←MulChar.pow_apply' θ (by decide : (3:ℕ)≠0),hθ,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (3:ZMod 7)≠0))]
  obtain ⟨k,hk,hk'⟩ := cubicJacobiOmega_primitive.eq_pow_of_pow_eq_one hpow
  have hk0 : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hk0 with h|h|h
  · subst k
    refine Or.inl (extensionCubic_char_generator_ext _ _ ?_)
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide : (3:ZMod 7)≠0))]
    simpa using hk'.symm
  · subst k
    refine Or.inr (Or.inl (extensionCubic_char_generator_ext _ _ ?_))
    rw [cubicJacobi_values.2.2.1]
    simpa using hk'.symm
  · subst k
    refine Or.inr (Or.inr (extensionCubic_char_generator_ext _ _ ?_))
    rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),cubicJacobi_values.2.2.1]
    exact hk'.symm

/-- The nontrivial cubic base characters are distinct, and both are
cube-one. This verifies the full potential source index rather than
postulating only two selected terms.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_char_two : cubicJacobiChar≠cubicJacobiChar^2 ∧
    (cubicJacobiChar^2)^3=1 := by
  constructor
  · intro h
    have hprod := cubicConvolution_product_character.2
    rw [←h,←pow_two] at hprod
    exact cubicJacobi_character_order.2.2 hprod
  · rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,cubicJacobi_character_order.1,one_pow]

/-- Actual complete finite mathematical index of the cubic Fermat
Jacobi eigenvalues, over all native complex multiplicative characters.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicIndices : Finset (MulChar (ZMod 7) ℂ × MulChar (ZMod 7) ℂ) := by
  classical
  letI : Fintype (MulChar (ZMod 7) ℂ) := Fintype.ofFinite _
  exact Finset.univ.filter (fun c => c.1^3=1 ∧ c.2^3=1 ∧ c.1≠1 ∧ c.2≠1 ∧ c.1*c.2≠1)

/-- The original index consists exactly of the two same-character pairs;
the two mixed pairs are excluded by the genuine character product 1.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubicIndices_two : extensionCubicIndices =
    (by
      classical
      exact ({(cubicJacobiChar,cubicJacobiChar),(cubicJacobiChar^2,cubicJacobiChar^2)} :
        Finset (MulChar (ZMod 7) ℂ × MulChar (ZMod 7) ℂ))) := by
  classical
  letI : Fintype (MulChar (ZMod 7) ℂ) := Fintype.ofFinite _
  ext c
  rcases c with ⟨χ,η⟩
  constructor
  · intro h
    unfold extensionCubicIndices at h
    rcases (Finset.mem_filter.mp h).2 with ⟨hχ3,hη3,hχ1,hη1,hP⟩
    change χ^3=1 at hχ3
    change η^3=1 at hη3
    change χ≠1 at hχ1
    change η≠1 at hη1
    change χ*η≠1 at hP
    have hχ := (extensionCubic_char_classification χ hχ3).resolve_left hχ1
    have hη := (extensionCubic_char_classification η hη3).resolve_left hη1
    rcases hχ with hχ|hχ <;> rcases hη with hη|hη
    · subst χ; subst η; simp
    · subst χ; subst η; exact (hP cubicConvolution_product_character.2).elim
    · subst χ; subst η; exact (hP fermatCubicJacobi_products.2.2.2).elim
    · subst χ; subst η; simp
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    unfold extensionCubicIndices
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases h with ⟨hχ,hη⟩|⟨hχ,hη⟩
    · subst χ; subst η
      refine ⟨cubicJacobi_character_order.1,cubicJacobi_character_order.1,
        cubicJacobi_character_order.2.1,cubicJacobi_character_order.2.1,?_⟩
      rw [fermatCubicJacobi_products.1]
      exact cubicJacobi_character_order.2.2
    · subst χ; subst η
      refine ⟨extensionCubic_char_two.2,extensionCubic_char_two.2,
        cubicJacobi_character_order.2.2,cubicJacobi_character_order.2.2,?_⟩
      rw [fermatCubicJacobi_products.2.1]
      exact cubicJacobi_character_order.2.1

/-- The actual two source reciprocal roots at t=1, from native Jacobi sums.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicAlpha : ℂ := -jacobiSum cubicJacobiChar cubicJacobiChar

/-- The actual other source reciprocal root at t=1.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicBeta : ℂ := -jacobiSum (cubicJacobiChar^2) (cubicJacobiChar^2)

/-- Exact sum and product of the actual two reciprocal roots, from
accepted original finite Jacobi sums and genuine complex root relation.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_reciprocal_sum_product :
    extensionCubicAlpha+extensionCubicBeta= -1 ∧ extensionCubicAlpha*extensionCubicBeta=7 := by
  constructor
  · unfold extensionCubicAlpha extensionCubicBeta
    rw [cubicJacobi_sums.1,cubicJacobi_sums.2]
    linear_combination -3*cubicJacobiOmega_properties.2.1
  · unfold extensionCubicAlpha extensionCubicBeta
    rw [neg_mul_neg]
    exact cubicJacobi_product.1

/-- The true Jacobi eigenvalue numerator as product over the complete
native character index of the original cubic Fermat curve.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicNumerator (t : ZMod 7) : Polynomial ℂ :=
  ∏ c ∈ extensionCubicIndices,
    (1-Polynomial.C (-((c.1*c.2) t)*jacobiSum c.1 c.2)*Polynomial.X)

/-- Original actual polynomial P(T)=1+T+7T² for t=1. The two genuine
Jacobi factors and their native sum/product were proved, not assumed.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_numerator_one : extensionCubicNumerator 1=
    1+Polynomial.X+Polynomial.C (7:ℂ)*Polynomial.X^2 := by
  classical
  have hd : (cubicJacobiChar,cubicJacobiChar)∉
      ({(cubicJacobiChar^2,cubicJacobiChar^2)} :
        Finset (MulChar (ZMod 7) ℂ × MulChar (ZMod 7) ℂ)) := by
    intro h
    exact extensionCubic_char_two.1 (congrArg Prod.fst (Finset.mem_singleton.mp h))
  rw [extensionCubicNumerator,extensionCubicIndices_two,Finset.prod_insert hd,Finset.prod_singleton]
  simp only [map_one,neg_one_mul]
  change (1-C extensionCubicAlpha*X)*(1-C extensionCubicBeta*X)=_
  calc
    _ = 1-C (extensionCubicAlpha+extensionCubicBeta)*X+
        C (extensionCubicAlpha*extensionCubicBeta)*X^2 := by rw [map_add,map_mul]; ring
    _ = _ := by rw [extensionCubic_reciprocal_sum_product.1,extensionCubic_reciprocal_sum_product.2]; simp

/-- Genuine power sum of the two actual reciprocal roots.
Math Workspace anchor: h-de55d5abb1946f23 -/
noncomputable def extensionCubicPowerSum (n : ℕ) : ℂ := extensionCubicAlpha^n+extensionCubicBeta^n

/-- The exact recurrence holds at each index for these actual two roots.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_power_sum_recurrence (n : ℕ) :
    extensionCubicPowerSum (n+2)= -extensionCubicPowerSum (n+1)-7*extensionCubicPowerSum n := by
  have ha : extensionCubicAlpha^2 = -extensionCubicAlpha-7 := by
    calc
      _ = (extensionCubicAlpha+extensionCubicBeta)*extensionCubicAlpha-
          extensionCubicAlpha*extensionCubicBeta := by ring
      _ = _ := by rw [extensionCubic_reciprocal_sum_product.1,extensionCubic_reciprocal_sum_product.2]; ring
  have hb : extensionCubicBeta^2 = -extensionCubicBeta-7 := by
    calc
      _ = (extensionCubicAlpha+extensionCubicBeta)*extensionCubicBeta-
          extensionCubicAlpha*extensionCubicBeta := by ring
      _ = _ := by rw [extensionCubic_reciprocal_sum_product.1,extensionCubic_reciprocal_sum_product.2]; ring
  unfold extensionCubicPowerSum
  rw [pow_add extensionCubicAlpha n 2,pow_add extensionCubicBeta n 2,ha,hb,
    pow_succ extensionCubicAlpha n,pow_succ extensionCubicBeta n]
  ring

/-- The exact S0,S1,S2,S3 from the actual recurrence, including the
requested finite numerical evaluations, using no extension point data.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_power_sum_values : extensionCubicPowerSum 0=2 ∧
    extensionCubicPowerSum 1= -1 ∧ extensionCubicPowerSum 2= -13 ∧ extensionCubicPowerSum 3=20 := by
  have h0 : extensionCubicPowerSum 0=2 := by norm_num [extensionCubicPowerSum]
  have h1 : extensionCubicPowerSum 1= -1 := by
    simpa only [extensionCubicPowerSum,pow_one] using extensionCubic_reciprocal_sum_product.1
  have h2 := extensionCubic_power_sum_recurrence 0
  change extensionCubicPowerSum 2= -extensionCubicPowerSum 1-7*extensionCubicPowerSum 0 at h2
  rw [h1,h0] at h2
  norm_num at h2
  have h3 := extensionCubic_power_sum_recurrence 1
  change extensionCubicPowerSum 3= -extensionCubicPowerSum 2-7*extensionCubicPowerSum 1 at h3
  rw [h2,h1] at h3
  norm_num at h3
  exact ⟨h0,h1,h2,h3⟩

/-- Complete original exercise: actual base count N1, actual numerator,
actual reciprocal-root power sum recurrence, and actual two requested
extension projective counts independently computed by finite minpoly
fibers and agreeing exactly with the recurrence expression. This theorem
only asserts the n=2,3 count identity requested, not a global lift theorem.
Math Workspace anchor: h-de55d5abb1946f23 -/
theorem extensionCubic_ex42_2 :
    fermatCurveProjectiveCard 7 3 (by decide) 1=9 ∧
    extensionCubicNumerator 1=1+Polynomial.X+Polynomial.C (7:ℂ)*Polynomial.X^2 ∧
    (∀ n : ℕ, extensionCubicPowerSum (n+2)= -extensionCubicPowerSum (n+1)-7*extensionCubicPowerSum n) ∧
    extensionCubicPowerSum 0=2 ∧ extensionCubicPowerSum 1= -1 ∧
    extensionCubicPowerSum 2= -13 ∧ extensionCubicPowerSum 3=20 ∧
    extensionCubicPoints 2 1=63 ∧ extensionCubicPoints 3 1=324 ∧
    (extensionCubicPoints 2 1:ℂ)=7^2+1-extensionCubicPowerSum 2 ∧
    (extensionCubicPoints 3 1:ℂ)=7^3+1-extensionCubicPowerSum 3 := by
  obtain ⟨h0,h1,h2,h3⟩ := extensionCubic_power_sum_values
  refine ⟨fermatCubic7_projective_counts.2.1,extensionCubic_numerator_one,
    extensionCubic_power_sum_recurrence,h0,h1,h2,h3,extensionCubic_points_one.1,
    extensionCubic_points_one.2,?_,?_⟩
  · rw [extensionCubic_points_one.1,h2]
    norm_num
  · rw [extensionCubic_points_one.2,h3]
    norm_num


#check extensionCubic_char_generator_ext
#print axioms extensionCubic_char_generator_ext
#check extensionCubic_char_classification
#print axioms extensionCubic_char_classification
#check extensionCubic_char_two
#print axioms extensionCubic_char_two
#check extensionCubicIndices
#print axioms extensionCubicIndices
#check extensionCubicIndices_two
#print axioms extensionCubicIndices_two
#check extensionCubicAlpha
#print axioms extensionCubicAlpha
#check extensionCubicBeta
#print axioms extensionCubicBeta
#check extensionCubic_reciprocal_sum_product
#print axioms extensionCubic_reciprocal_sum_product
#check extensionCubicNumerator
#print axioms extensionCubicNumerator
#check extensionCubic_numerator_one
#print axioms extensionCubic_numerator_one
#check extensionCubicPowerSum
#print axioms extensionCubicPowerSum
#check extensionCubic_power_sum_recurrence
#print axioms extensionCubic_power_sum_recurrence
#check extensionCubic_power_sum_values
#print axioms extensionCubic_power_sum_values
#check extensionCubic_ex42_2
#print axioms extensionCubic_ex42_2

end MathLibrary.ClassicalNumberTheory
