import MathLibrary.MathematicalRelativity.OpticalJacobiArea
import Mathlib.Analysis.Calculus.MeanValue

/-! Flat screen Jacobi curves through a vertex and with nonzero twist. -/

open Matrix Set
open scoped Matrix.Norms.Frobenius

namespace MathLibrary.MathematicalRelativity

/-- A flat optical Jacobi curve with initial matrix `A₀` and initial velocity `V`.
Math Workspace anchor: h-67af332c9abcac40 -/
noncomputable def opticalFlatJacobiPath (A₀ V : OpticalScreenMatrix) (t : ℝ) :
    OpticalScreenMatrix := A₀ + t • V

/-- The declared initial velocity is its actual two-dimensional screen derivative.
Math Workspace anchor: h-67af332c9abcac40 -/
theorem optical_flat_path_derivative (A₀ V : OpticalScreenMatrix) (t : ℝ) :
    HasDerivAt (opticalFlatJacobiPath A₀ V) V t := by
  have ht : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  simpa only [opticalFlatJacobiPath, one_smul] using HasDerivAt.const_add A₀ (ht.smul_const V)

/-- Every affine screen matrix solves the zero-curvature Jacobi equation.
Math Workspace anchor: h-67af332c9abcac40 -/
theorem optical_flat_path_is_jacobi (A₀ V : OpticalScreenMatrix) :
    IsOpticalJacobiOn (opticalFlatJacobiPath A₀ V) (fun _ => 0) univ := by
  intro t _
  refine ⟨(optical_flat_path_derivative A₀ V t).differentiableAt, ?_⟩
  rw [show deriv (opticalFlatJacobiPath A₀ V) = fun _ : ℝ => V from
    funext fun u => (optical_flat_path_derivative A₀ V u).deriv, zero_mul, neg_zero]
  exact hasDerivAt_const t V

private theorem optical_constancy_of_zero_derivative {A : ℝ → OpticalScreenMatrix}
    {s : Set ℝ} (hs : Convex ℝ s) (hA : ∀ t ∈ s, HasDerivAt A 0 t) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : A y = A x := by
  have hn := hs.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun t ht => (hA t ht).differentiableAt) (fun t ht => by simp [(hA t ht).deriv]) hx hy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hn))

/-- An actual solution of the flat screen equation is affine, with its prescribed velocity,
including on a bounded interval.
Math Workspace anchor: h-67af332c9abcac40 -/
theorem optical_flat_jacobi_initial_data {A : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hs : Convex ℝ s) (hA : IsOpticalJacobiOn A (fun _ => 0) s) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) :
    deriv A y = deriv A x ∧ A y = A x + (y - x) • deriv A x := by
  have hV : ∀ t ∈ s, deriv A t = deriv A x := fun t ht =>
    optical_constancy_of_zero_derivative hs (fun u hu => by simpa using (hA u hu).2) hx ht
  let B : ℝ → OpticalScreenMatrix := fun t => A x + (t - x) • deriv A x
  have hB (t : ℝ) : HasDerivAt B (deriv A x) t := by
    have ht : HasDerivAt (fun u : ℝ => u - x) 1 t := (hasDerivAt_id t).sub_const x
    simpa only [B, one_smul] using HasDerivAt.const_add (A x) (ht.smul_const (deriv A x))
  have hz : ∀ t ∈ s, HasDerivAt (fun u => A u - B u) 0 t := by
    intro t ht
    simpa only [hV t ht, sub_self] using HasDerivAt.sub (hA t ht).1.hasDerivAt (hB t)
  have hyy := optical_constancy_of_zero_derivative hs hz hx hy
  have h0 : A x - B x = 0 := by simp [B]
  exact ⟨hV y hy, sub_eq_zero.mp (hyy.trans h0)⟩

/-- A flat common-vertex beam has the exact expanding solution, its determinant, area radius,
and optical expansion at every later point of its interval.
Math Workspace anchor: h-67af332c9abcac40 -/
theorem optical_flat_vertex_readouts {A : ℝ → OpticalScreenMatrix} {s : Set ℝ}
    (hs : Convex ℝ s) (hA : IsOpticalJacobiOn A (fun _ => 0) s) (h0 : (0 : ℝ) ∈ s)
    (hvertex : A 0 = 0) (hvelocity : deriv A 0 = 1) {t : ℝ} (ht : t ∈ s) (hpos : 0 < t) :
    A t = t • (1 : OpticalScreenMatrix) ∧ (A t).det = t ^ 2 ∧
    (A t).det ≠ 0 ∧ opticalAreaRadius A t = t ∧ opticalExpansion A t = 2 / t := by
  obtain ⟨hvelocity', hvalue⟩ := optical_flat_jacobi_initial_data hs hA h0 ht
  rw [hvelocity] at hvelocity'
  simp only [hvertex, hvelocity, sub_zero, zero_add] at hvalue
  have hdet : (A t).det = t ^ 2 := by
    rw [hvalue, Matrix.det_smul, Matrix.det_one]
    norm_num
  have hd0 : (A t).det ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero 2 hpos.ne'
  have hInv : (A t)⁻¹ = t⁻¹ • (1 : OpticalScreenMatrix) := by
    have hprod : (t⁻¹ • (1 : OpticalScreenMatrix)) * A t = 1 := by
      rw [hvalue, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    calc
      (A t)⁻¹ = ((t⁻¹ • (1 : OpticalScreenMatrix)) * A t) * (A t)⁻¹ := by rw [hprod, one_mul]
      _ = t⁻¹ • (1 : OpticalScreenMatrix) := Matrix.mul_nonsing_inv_cancel_right (A t) _ hd0.isUnit
  refine ⟨hvalue, hdet, hd0, ?_, ?_⟩
  · rw [opticalAreaRadius, hdet, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq hpos.le]
  · rw [opticalExpansion, opticalDeformation, hvelocity', hInv, one_mul, Matrix.trace_smul]
    norm_num [div_eq_mul_inv, mul_comm]

/-- The quarter-turn in the oriented real screen plane.
Math Workspace anchor: h-27e5a977ee1151ec -/
def opticalScreenQuarterTurn : OpticalScreenMatrix := !![0, -1; 1, 0]

/-- A flat beam with both an inward and a twisting component.
Math Workspace anchor: h-27e5a977ee1151ec -/
noncomputable def opticalRotatingBeam (a b t : ℝ) : OpticalScreenMatrix :=
  (1 - a * t) • (1 : OpticalScreenMatrix) + (b * t) • opticalScreenQuarterTurn

private theorem optical_rotating_path (a b : ℝ) : opticalRotatingBeam a b =
    opticalFlatJacobiPath 1 ((-a) • (1 : OpticalScreenMatrix) + b • opticalScreenQuarterTurn) := by
  funext t
  unfold opticalRotatingBeam opticalFlatJacobiPath
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Nonzero twist keeps this actual contracting flat screen nonsingular at every parameter.
Math Workspace anchor: h-27e5a977ee1151ec -/
theorem optical_rotating_beam_no_focus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsOpticalJacobiOn (opticalRotatingBeam a b) (fun _ => 0) univ ∧
    opticalExpansion (opticalRotatingBeam a b) 0 = -2 * a ∧
    opticalExpansion (opticalRotatingBeam a b) 0 < 0 ∧
    (∀ t, (opticalRotatingBeam a b t).det = (1 - a * t)^2 + b^2 * t^2 ∧
       0 < (opticalRotatingBeam a b t).det) ∧
    (∀ t, opticalWronskian (opticalRotatingBeam a b) t = (2 * b) • opticalScreenQuarterTurn) ∧
    opticalWronskian (opticalRotatingBeam a b) 0 ≠ 0 := by
  let V : OpticalScreenMatrix := (-a) • (1 : OpticalScreenMatrix) + b • opticalScreenQuarterTurn
  have hA : IsOpticalJacobiOn (opticalRotatingBeam a b) (fun _ => 0) univ := by
    rw [optical_rotating_path]
    exact optical_flat_path_is_jacobi 1 V
  have hD : deriv (opticalRotatingBeam a b) 0 = V := by
    rw [optical_rotating_path]
    exact (optical_flat_path_derivative 1 V 0).deriv
  have hA0 : opticalRotatingBeam a b 0 = 1 := by simp [opticalRotatingBeam]
  have htheta : opticalExpansion (opticalRotatingBeam a b) 0 = -2 * a := by
    rw [opticalExpansion, opticalDeformation, hA0, hD]
    simp [V, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_fin_two, opticalScreenQuarterTurn]
    ring
  have hW0 : opticalWronskian (opticalRotatingBeam a b) 0 = (2*b) • opticalScreenQuarterTurn := by
    rw [opticalWronskian, hA0, hD, transpose_one, one_mul, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, opticalScreenQuarterTurn] <;> ring
  refine ⟨hA, htheta, htheta ▸ ?_, ?_, ?_, ?_⟩
  · linarith
  · intro t
    have hdet : (opticalRotatingBeam a b t).det = (1-a*t)^2 + b^2*t^2 := by
      simp [opticalRotatingBeam, opticalScreenQuarterTurn, Matrix.det_fin_two]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    by_cases ht : t = 0
    · simp [ht]
    · have hs : 0 < b^2 * t^2 := mul_pos (sq_pos_of_ne_zero hb.ne') (sq_pos_of_ne_zero ht)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hs
  · intro t
    rw [optical_wronskian_constant (convex_univ : Convex ℝ (univ : Set ℝ)) hA
      (fun _ _ => transpose_zero) (mem_univ 0) (mem_univ t), hW0]
  · rw [hW0]
    intro hz
    have h : 2*b = 0 := by
      simpa [opticalScreenQuarterTurn] using congrArg (fun M : OpticalScreenMatrix => M 1 0) hz
    linarith

end MathLibrary.MathematicalRelativity
