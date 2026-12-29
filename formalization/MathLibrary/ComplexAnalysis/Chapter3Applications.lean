import MathLibrary.ComplexAnalysis.CauchyBoundaryPole
import MathLibrary.ComplexAnalysis.Chapter2Applications
import MathLibrary.ComplexAnalysis.PlaneAndDerivativeExercises

/-! # Paired exercises for primitives and the disk Cauchy formula -/

namespace MathLibrary.ComplexAnalysis

open Complex Metric Real Set
open scoped ComplexConjugate

def positiveRealHalfPlane : Set ℂ := {z | 0 < z.re}

theorem isOpen_positiveRealHalfPlane : IsOpen positiveRealHalfPlane :=
  isOpen_Ioi.preimage Complex.continuous_re

theorem convex_positiveRealHalfPlane : Convex ℝ positiveRealHalfPlane :=
  (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap

private theorem add_one_ne_zero_on_positiveRealHalfPlane {z : ℂ} (hz : z ∈ positiveRealHalfPlane) :
    z + 1 ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
  change 0 < z.re at hz
  linarith

private theorem hasDerivAt_neg_inv_add_one {z : ℂ} (hz : z ∈ positiveRealHalfPlane) :
    HasDerivAt (fun w => -(w + 1)⁻¹) ((z + 1) ^ 2)⁻¹ z := by
  simpa only [Function.comp_def, mul_one] using
    (hasDerivAt_neg_inv (add_one_ne_zero_on_positiveRealHalfPlane hz)).comp z ((hasDerivAt_id' z).add_const 1)

private theorem continuousOn_inverse_square_add_one :
    ContinuousOn (fun z : ℂ => ((z + 1) ^ 2)⁻¹) positiveRealHalfPlane := by
  have hc : Continuous (fun z : ℂ => (z + 1) ^ 2) := (continuous_id'.add continuous_const).pow 2
  exact hc.continuousOn.inv₀ fun _ hz => pow_ne_zero _ (add_one_ne_zero_on_positiveRealHalfPlane hz)

/-- Math Workspace anchor: h-2dc024a9f23bcc82 -/
theorem positiveRealHalfPlane_primitive_inverse_square {z : ℂ} (hz : z ∈ positiveRealHalfPlane) :
    complexSegmentIntegral (fun w => ((w + 1) ^ 2)⁻¹) 1 z = 1 / 2 - (z + 1)⁻¹ := by
  have h₁ : (1 : ℂ) ∈ positiveRealHalfPlane := by simp [positiveRealHalfPlane]
  rw [complexSegmentIntegral_eq_relative_primitive (convex_positiveRealHalfPlane.segment_subset h₁ hz)
    continuousOn_inverse_square_add_one (F := fun w => -(w + 1)⁻¹)
    (fun _ hw => (hasDerivAt_neg_inv_add_one hw).hasDerivWithinAt)]
  norm_num
  ring

/-- Math Workspace anchor: h-2dc024a9f23bcc82 -/
theorem positiveRealHalfPlane_inverse_square_path_integral {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) (hmap : MapsTo γ (Icc a b) positiveRealHalfPlane)
    (ha : γ a = 1 + I) (hb : γ b = 2 - I) :
    complexLineIntegral (fun w => ((w + 1) ^ 2)⁻¹) γ a b = (1 - 3 * I) / 10 := by
  rw [complexLineIntegral_eq_primitive_endpoints hγ hmap continuousOn_inverse_square_add_one
    (F := fun w => -(w + 1)⁻¹) (fun _ hw => hasDerivAt_neg_inv_add_one hw), ha, hb]
  apply Complex.ext <;>
    norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

theorem complexSegmentIntegral_conjugate_symmetric (u v : ℂ) :
    complexSegmentIntegral conj u v = (conj u + conj v) * (v - u) / 2 := by
  rw [complexSegmentIntegral_conjugate, map_sub]
  ring

/-- Math Workspace anchor: h-529d860620e7467e -/
theorem complexTriangleIntegral_conjugate_unit_axes :
    complexSegmentIntegral conj 0 1 = 1 / 2 ∧ complexSegmentIntegral conj 1 I = I ∧
      complexSegmentIntegral conj I 0 = -(1 / 2) ∧ complexTriangleBoundaryIntegral conj 0 1 I = I := by
  have h₀ : complexSegmentIntegral conj 0 1 = 1 / 2 := by
    simp [complexSegmentIntegral_conjugate_symmetric]
  have h₁ : complexSegmentIntegral conj 1 I = I := by
    simp only [complexSegmentIntegral_conjugate_symmetric, map_one, conj_I]
    linear_combination -I_sq / 2
  have h₂ : complexSegmentIntegral conj I 0 = -(1 / 2) := by
    simp only [complexSegmentIntegral_conjugate_symmetric, conj_I, map_zero, add_zero, zero_sub,
      ← pow_two, neg_sq, I_sq, neg_div]
  exact ⟨h₀, h₁, h₂, by rw [complexTriangleBoundaryIntegral, h₀, h₁, h₂]; ring⟩

/-- Math Workspace anchor: h-529d860620e7467e -/
theorem not_exists_primitive_conjugate : ¬ ∃ F : ℂ → ℂ, ∀ z, HasDerivAt F (conj z) z := by
  rintro ⟨F, hF⟩
  have h (a b : ℂ) : complexSegmentIntegral conj a b = F b - F a :=
    complexSegmentIntegral_eq_relative_primitive (subset_univ _) continuous_conj.continuousOn
      (fun z _ => (hF z).hasDerivWithinAt)
  have hz := complexTriangleIntegral_conjugate_unit_axes.2.2.2
  rw [complexTriangleBoundaryIntegral, h, h, h] at hz
  exact I_ne_zero (by linear_combination -hz)

theorem complexSegmentIntegral_conjugate_from_origin (z : ℂ) :
    complexSegmentIntegral conj 0 z = (↑(‖z‖ ^ 2) : ℂ) / 2 := by
  rw [complexSegmentIntegral_conjugate_symmetric, map_zero, zero_add, sub_zero, mul_comm (conj z),
    Complex.mul_conj, ← Complex.sq_norm]

/-- Math Workspace anchor: h-529d860620e7467e -/
theorem conjugateSegmentPrimitive_increment_quotient (z h : ℂ) (hh : h ≠ 0) :
    (complexSegmentIntegral conj 0 (z + h) - complexSegmentIntegral conj 0 z) / h =
      (conj z + z * (conj h / h) + conj h) / 2 := by
  simp only [complexSegmentIntegral_conjugate_from_origin, Complex.sq_norm, ← Complex.mul_conj, map_add]
  field_simp [hh]
  ring

/-- Math Workspace anchor: h-529d860620e7467e -/
theorem hasDerivAt_conjugateSegmentPrimitive_iff (z L : ℂ) :
    HasDerivAt (complexSegmentIntegral conj 0) L z ↔ z = 0 ∧ L = 0 := by
  have he : (fun x : ℂ => 2 * complexSegmentIntegral conj 0 x + (2 - I) * x) = normSquarePlusLinear := by
    funext x
    rw [complexSegmentIntegral_conjugate_from_origin, normSquarePlusLinear]
    ring
  have hlin (w : ℂ) : HasDerivAt (fun x : ℂ => (2 - I) * x) (2 - I) w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul (2 - I)
  constructor
  · intro h
    have hg := (h.const_mul (2 : ℂ)).add (hlin z)
    change HasDerivAt (fun x : ℂ => 2 * complexSegmentIntegral conj 0 x + (2 - I) * x) _ z at hg
    rw [he] at hg
    obtain ⟨hz, hL⟩ := (hasDerivAt_normSquarePlusLinear_iff z _).mp hg
    exact ⟨hz, by linear_combination hL / 2⟩
  · rintro ⟨rfl, rfl⟩
    have hg := (hasDerivAt_normSquarePlusLinear_iff 0 (2 - I)).mpr ⟨rfl, rfl⟩
    rw [← he] at hg
    have h := (hg.sub (hlin 0)).div_const (2 : ℂ)
    convert h using 1
    · funext x
      dsimp
      ring
    · ring

theorem differentiableAt_conjugateSegmentPrimitive_iff (z : ℂ) :
    DifferentiableAt ℂ (complexSegmentIntegral conj 0) z ↔ z = 0 := by
  refine ⟨fun h => ((hasDerivAt_conjugateSegmentPrimitive_iff z _).mp h.hasDerivAt).1, ?_⟩
  intro h
  exact ((hasDerivAt_conjugateSegmentPrimitive_iff z 0).mpr ⟨h, rfl⟩).differentiableAt

/-- Math Workspace anchor: h-de76dc6a7b5bca36 -/
theorem cauchyExercise_rational_split {z : ℂ} (h : z ≠ 2) :
    (1 + z) / (2 - z) = 1 / 2 + (3 / 4) * z + (3 / 8) * z ^ 2 + (3 * z ^ 3) / (8 * (2 - z)) := by
  field_simp [sub_ne_zero.mpr h.symm]
  ring

/-- Math Workspace anchor: h-de76dc6a7b5bca36 -/
theorem cauchyExercise_rational_integral :
    complexLineIntegral (fun z => (1 + z) / (z ^ 3 * (2 - z))) (circleMap 0 1) 0 (2 * π) =
      3 * (π : ℂ) * I / 4 := by
  let c (k : ℕ) : ℂ := if k = 0 then 1 / 2 else if k = 1 then 3 / 4 else 3 / 8
  let P := centeredFinitePolynomial 0 2 c
  have hP (z : ℂ) : P z = 1 / 2 + (3 / 4) * z + (3 / 8) * z ^ 2 := by
    simp [P, centeredFinitePolynomial, Finset.sum_range_succ, c]
  let f (z : ℂ) := P z / z ^ 3
  let g (z : ℂ) := -(3 / 8 : ℂ) / (z - 2)
  have h₀ : (0 : ℂ) ∉ sphere 0 1 := by simp
  have h₂ : (2 : ℂ) ∉ sphere 0 1 := by
    have hn : ‖(2 : ℂ)‖ = 2 := by norm_num [Complex.norm_def, Complex.normSq_apply]
    norm_num [mem_sphere_iff_norm, hn]
  have he : EqOn (fun z : ℂ => (1 + z) / (z ^ 3 * (2 - z))) (fun z => f z + g z) (sphere 0 1) := by
    intro z hz
    have hz₀ := ne_of_mem_of_not_mem hz h₀
    have hz₂ := ne_of_mem_of_not_mem hz h₂
    have h := cauchyExercise_rational_split hz₂
    change (1 + z) / (z ^ 3 * (2 - z)) = P z / z ^ 3 + -(3 / 8) / (z - 2)
    rw [div_mul_eq_div_div_swap, h]
    rw [hP]
    field_simp [hz₀, sub_ne_zero.mpr hz₂, sub_ne_zero.mpr hz₂.symm]
    ring
  have hf : CircleIntegrable f 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact (differentiable_centeredFinitePolynomial 0 2 c).continuous.continuousOn.div
      (continuous_pow 3).continuousOn fun z hz => pow_ne_zero _ (ne_of_mem_of_not_mem hz h₀)
  have hg : CircleIntegrable g 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    have hc : Continuous (fun z : ℂ => z - 2) := continuous_id'.sub continuous_const
    exact continuousOn_const.div hc.continuousOn fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz h₂)
  have hf' : circleIntegral f 0 1 = (2 * (π : ℂ) * I) * (3 / 8) := by
    rw [← complexLineIntegral_circleMap_eq]
    simpa [P, f, c] using
      complexLineIntegral_centered_polynomial_quotient 0 (r := 1) zero_lt_one 2 2 c
  have hg' : circleIntegral g 0 1 = 0 := by
    rw [← complexLineIntegral_circleMap_eq]
    have hn : (1 : ℝ) < ‖(2 : ℂ) - 0‖ := by norm_num [Complex.norm_def, Complex.normSq_apply]
    exact complexLineIntegral_kernel_outside zero_lt_one isOpen_univ (subset_univ _)
      (differentiableOn_const (c := -(3 / 8 : ℂ))) hn
  rw [complexLineIntegral_circleMap_eq, circleIntegral.integral_congr zero_le_one he, circleIntegral.integral_add hf hg,
    hf', hg', add_zero]
  ring

end MathLibrary.ComplexAnalysis
