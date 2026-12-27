import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.AnnulusPoints
import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.RadialNorm
import Mathlib.Data.Real.Sqrt

/-!
# The sum of the annulus coordinates

The two terms of T + U occur on different axes in the unique normal
representative. The maximum of their weighted norms is minimized at the
radius at which the two weights are equal.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K]

section Radius

variable {a : K} [small : Fact (‖a‖ < 1)]

/-- Math Workspace anchor: #h-3c77b2535e902a04 The radius given by the square root of the inner radius. -/
noncomputable def balancedRadius : Radius a := by
  have upper : Real.sqrt ‖a‖ ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt small.out.le
  refine ⟨Real.sqrt ‖a‖, ?_, upper⟩
  calc
    ‖a‖ = Real.sqrt ‖a‖ * Real.sqrt ‖a‖ := (Real.mul_self_sqrt (norm_nonneg a)).symm
    _ ≤ Real.sqrt ‖a‖ := mul_le_of_le_one_right (Real.sqrt_nonneg _) upper

@[simp] theorem coe_balancedRadius : (balancedRadius (a := a) : ℝ) = Real.sqrt ‖a‖ := rfl

omit small in
theorem sqrt_norm_eq_norm_of_neg_square {b : K} (ha : a = -(b ^ 2)) :
    Real.sqrt ‖a‖ = ‖b‖ := by
  rw [ha, norm_neg, norm_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg b)]

theorem norm_mem_radius_of_neg_square {b : K} (ha : a = -(b ^ 2)) :
    ‖b‖ ∈ Set.Icc ‖a‖ (1 : ℝ) := by
  rw [← sqrt_norm_eq_norm_of_neg_square ha]
  exact (balancedRadius (a := a)).property

end Radius

section Annulus

variable [IsUltrametricDist K] [CompleteSpace K] {a : K} [small : Fact (‖a‖ < 1)]

/-- Math Workspace anchor: #h-3c77b2535e902a04 The two coordinates contribute distinct coefficients of one. -/
theorem normalCoefficients_T_add_U (p : Index) :
    normalCoefficients (annulusT a + annulusU a) p =
      Finsupp.single (1, 0) (1 : K) p + Finsupp.single (0, 1) (1 : K) p := by
  let first := ofFiniteSupport (Finsupp.single (1, 0) (1 : K))
  let second := ofFiniteSupport (Finsupp.single (0, 1) (1 : K))
  have representative : annulusT a + annulusU a = classOf a (first + second) := by
    rw [map_add]
    rfl
  have onAxes : backwardShift (first + second) = 0 := by
    apply (backward_eq_zero_iff _).mpr
    intro q hi hj
    have notFirst : (1, 0) ≠ q := fun h => (Nat.ne_of_gt hj) (congrArg Prod.snd h).symm
    have notSecond : (0, 1) ≠ q := fun h => (Nat.ne_of_gt hi) (congrArg Prod.fst h).symm
    change Finsupp.single (1, 0) (1 : K) q + Finsupp.single (0, 1) (1 : K) q = 0
    simp only [Finsupp.single_apply, if_neg notFirst, if_neg notSecond, add_zero]
  rw [representative]
  exact congrArg (fun f : Coefficients K => f p)
    ((axisEquiv_classOf small.out _).trans (projection_fixed_on_axes a small.out _ onAxes))

/-- Math Workspace anchor: #h-3c77b2535e902a04 The radial Gauss norm is the larger coordinate weight. -/
theorem radialGauss_T_add_U (h0 : a ≠ 0) (r : Radius a) :
    radialGauss r (annulusT a + annulusU a) = max (r : ℝ) (‖a‖ / (r : ℝ)) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · simpa only [radialGauss_T h0, radialGauss_U h0] using
      radialGauss_add_le h0 r (annulusT a) (annulusU a)
  · simpa [normalCoefficients_T_add_U, Finsupp.single_apply, radialWeight] using
      radialGauss_term_le h0 r (annulusT a + annulusU a) (1, 0)
  · simpa [normalCoefficients_T_add_U, Finsupp.single_apply, radialWeight] using
      radialGauss_term_le h0 r (annulusT a + annulusU a) (0, 1)

/-- Math Workspace anchor: #h-3c77b2535e902a04 Both endpoint values of the radial norm are one. -/
theorem radialGauss_T_add_U_endpoints (h0 : a ≠ 0) :
    radialGauss (innerRadius a) (annulusT a + annulusU a) = 1 ∧
      radialGauss (outerRadius a) (annulusT a + annulusU a) = 1 := by
  constructor
  · rw [radialGauss_T_add_U h0]
    change max ‖a‖ (‖a‖ / ‖a‖) = 1
    rw [div_self (norm_ne_zero_iff.mpr h0), max_eq_right small.out.le]
  · rw [radialGauss_T_add_U h0]
    change max 1 (‖a‖ / 1) = 1
    rw [div_one, max_eq_left small.out.le]

/-- Math Workspace anchor: #h-3c77b2535e902a04 The quotient norm of T + U is one. -/
theorem norm_T_add_U (h0 : a ≠ 0) : ‖annulusT a + annulusU a‖ = 1 := by
  obtain ⟨inner, outer⟩ := radialGauss_T_add_U_endpoints h0
  rw [norm_eq_max_radialGauss h0, inner, outer, max_self]

/-- Math Workspace anchor: #h-3c77b2535e902a04 The square root of the inner radius bounds the radial value below. -/
theorem sqrt_le_radialGauss_T_add_U (h0 : a ≠ 0) (r : Radius a) :
    Real.sqrt ‖a‖ ≤ radialGauss r (annulusT a + annulusU a) := by
  rw [radialGauss_T_add_U h0]
  by_cases upper : Real.sqrt ‖a‖ ≤ (r : ℝ)
  · exact upper.trans (le_max_left _ _)
  · have product : Real.sqrt ‖a‖ * (r : ℝ) ≤ ‖a‖ :=
      (mul_le_mul_of_nonneg_left (le_of_not_ge upper) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (norm_nonneg a))
    exact ((le_div_iff₀ (radialRadius_pos h0 r)).mpr product).trans (le_max_right _ _)

/-- Math Workspace anchor: #h-3c77b2535e902a04 The lower bound is attained exactly at the balanced radius. -/
theorem radialGauss_T_add_U_eq_sqrt_iff (h0 : a ≠ 0) (r : Radius a) :
    radialGauss r (annulusT a + annulusU a) = Real.sqrt ‖a‖ ↔
      (r : ℝ) = Real.sqrt ‖a‖ := by
  rw [radialGauss_T_add_U h0]
  have radius_pos := radialRadius_pos h0 r
  constructor
  · intro equal
    have first : (r : ℝ) ≤ Real.sqrt ‖a‖ := (le_max_left _ _).trans_eq equal
    have second : ‖a‖ / (r : ℝ) ≤ Real.sqrt ‖a‖ := (le_max_right _ _).trans_eq equal
    have product : ‖a‖ ≤ Real.sqrt ‖a‖ * (r : ℝ) :=
      (div_le_iff₀ radius_pos).mp second
    have square : Real.sqrt ‖a‖ * Real.sqrt ‖a‖ ≤ Real.sqrt ‖a‖ * (r : ℝ) :=
      (Real.mul_self_sqrt (norm_nonneg a)).le.trans product
    exact le_antisymm first (le_of_mul_le_mul_left square (Real.sqrt_pos_of_pos (norm_pos_iff.mpr h0)))
  · intro equal
    have div_value : ‖a‖ / (r : ℝ) = Real.sqrt ‖a‖ := by
      apply (div_eq_iff radius_pos.ne').mpr
      rw [equal, Real.mul_self_sqrt (norm_nonneg a)]
    rw [div_value, equal, max_self]

/-- Math Workspace anchor: #h-3c77b2535e902a04 The minimum is attained at a unique admissible radius. -/
theorem existsUnique_radius_T_add_U_eq_sqrt (h0 : a ≠ 0) :
    ∃! r : Radius a, radialGauss r (annulusT a + annulusU a) = Real.sqrt ‖a‖ := by
  refine ⟨balancedRadius, (radialGauss_T_add_U_eq_sqrt_iff h0 _).mpr rfl, ?_⟩
  intro r h
  exact Subtype.ext ((radialGauss_T_add_U_eq_sqrt_iff h0 r).mp h)

theorem annulusEvaluation_T_add_U (h0 : a ≠ 0) {b : K}
    (lower : ‖a‖ ≤ ‖b‖) (upper : ‖b‖ ≤ 1) :
    annulusEvaluation (L := K) (t := b) h0 lower upper (annulusT a + annulusU a) = b + a / b := by
  let ev : AnnulusAlgebra a →ₐ[K] K := annulusEvaluation h0 lower upper
  have b_ne_zero : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((norm_pos_iff.mpr h0).trans_le lower))
  have valueT : ev (annulusT a) = b := annulusEvaluation_T h0 lower upper
  have product : b * ev (annulusU a) = a := by
    simpa only [valueT, Algebra.algebraMap_self, RingHom.id_apply] using annulusHom_coordinates ev
  have valueU : ev (annulusU a) = a / b := by
    apply mul_left_cancel₀ b_ne_zero
    rw [product, mul_comm b (a / b), div_mul_cancel₀ _ b_ne_zero]
  change ev (annulusT a + annulusU a) = _
  rw [map_add, valueT, valueU]

/-- Math Workspace anchor: #h-3c77b2535e902a04 At a root with a = -b² the actual evaluation of T + U vanishes. -/
theorem annulusEvaluation_T_add_U_at_neg_square (h0 : a ≠ 0) {b : K} (ha : a = -(b ^ 2)) :
    annulusEvaluation (L := K) (t := b) h0 (norm_mem_radius_of_neg_square ha).1
      (norm_mem_radius_of_neg_square ha).2 (annulusT a + annulusU a) = 0 := by
  have b_ne_zero : b ≠ 0 := fun hb => h0 (by simp [ha, hb])
  rw [annulusEvaluation_T_add_U, ha, neg_div, pow_two, mul_div_cancel_left₀ _ b_ne_zero, add_neg_cancel]

/-- Math Workspace anchor: #h-3c77b2535e902a04 At the same radius the Gauss value is positive, with value ‖b‖. -/
theorem annulusEvaluation_and_radialGauss_T_add_U_at_neg_square (h0 : a ≠ 0) {b : K}
    (ha : a = -(b ^ 2)) :
    ‖annulusEvaluation (L := K) (t := b) h0 (norm_mem_radius_of_neg_square ha).1
        (norm_mem_radius_of_neg_square ha).2 (annulusT a + annulusU a)‖ = 0 ∧
      radialGauss (⟨‖b‖, norm_mem_radius_of_neg_square ha⟩ : Radius a) (annulusT a + annulusU a) =
        ‖b‖ ∧ 0 < ‖b‖ := by
  let r : Radius a := ⟨‖b‖, norm_mem_radius_of_neg_square ha⟩
  have sqrt_eq := sqrt_norm_eq_norm_of_neg_square ha
  have gauss := (radialGauss_T_add_U_eq_sqrt_iff h0 r).mpr sqrt_eq.symm
  exact ⟨by rw [annulusEvaluation_T_add_U_at_neg_square h0 ha, norm_zero], gauss.trans sqrt_eq,
    (Real.sqrt_pos_of_pos (norm_pos_iff.mpr h0)).trans_eq sqrt_eq⟩

end Annulus

end MathLibrary.NonarchimedeanGeometry.Annulus
