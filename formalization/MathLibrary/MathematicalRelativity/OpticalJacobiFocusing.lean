import MathLibrary.MathematicalRelativity.OpticalJacobiArea
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A caustic within the sharp affine focusing deadline of a contracting twist-free beam. -/

open Matrix Set
open scoped Matrix.Norms.Frobenius

namespace MathLibrary.MathematicalRelativity

/-- On a regular twist-free interval with nonnegative Ricci curvature, the actual area radius
is bounded above by its initial tangent.
Math Workspace anchor: h-4ba17cc4992c3a13 -/
theorem optical_radius_below_initial_tangent {A curvature : ℝ → OpticalScreenMatrix}
    {x y : ℝ} (hxy : x ≤ y) (hA : IsOpticalJacobiOn A curvature (Icc x y))
    (hreg : ∀ t ∈ Icc x y, (A t).det ≠ 0)
    (hW : ∀ t ∈ Icc x y, opticalWronskian A t = 0)
    (hRic : ∀ t ∈ Icc x y, 0 ≤ (curvature t).trace) :
    opticalAreaRadius A y ≤ opticalAreaRadius A x +
      (opticalExpansion A x / 2 * opticalAreaRadius A x) * (y - x) := by
  let D := opticalAreaRadius A
  let theta := opticalExpansion A
  have hD : ∀ t ∈ Icc x y, HasDerivAt D (theta t / 2 * D t) t :=
    fun t ht => optical_radius_derivative (hA t ht).1 (hreg t ht)
  have hθ : DifferentiableOn ℝ theta (Icc x y) := fun t ht =>
    (optical_expansion_derivative hA ht (hreg t ht) (hW t ht)).differentiableAt.differentiableWithinAt
  have hDdiff : DifferentiableOn ℝ D (Icc x y) :=
    fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  have hD'cont : ContinuousOn (deriv D) (Icc x y) :=
    ((hθ.continuousOn.div_const 2).mul hDdiff.continuousOn).congr (fun t ht => (hD t ht).deriv)
  have hD'' : ∀ t ∈ interior (Icc x y), HasDerivAt (deriv D)
      (-((‖opticalShear (opticalDeformation A t)‖ ^ 2 + (curvature t).trace) / 2) * D t) t := by
    intro t ht
    rw [interior_Icc] at ht
    exact optical_twist_free_area_equation isOpen_Ioo
      (fun u hu => hA u (Ioo_subset_Icc_self hu)) (fun u hu => hreg u (Ioo_subset_Icc_self hu))
      (fun u hu => hW u (Ioo_subset_Icc_self hu)) ht
  have hanti : AntitoneOn (deriv D) (Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y) hD'cont
      (fun t ht => (hD'' t ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hD'' t ht).deriv]
    have hDnonneg : 0 ≤ D t := Real.sqrt_nonneg _
    have hRnonneg := hRic t (interior_subset ht)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hDnonneg
  have hx : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hy : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have hle := (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
    hDdiff.continuousOn (hDdiff.mono interior_subset)
    (fun t ht => hanti hx (interior_subset ht) (interior_subset ht).1) x hx y hy hxy
  rw [(hD x hx).deriv] at hle
  exact sub_le_iff_le_add'.mp hle

/-- A contracting nonsingular beam with zero initial twist has a true later zero of its Jacobi
determinant by the stated deadline. The Jacobi equation is assumed through the deadline.
Math Workspace anchor: h-4ba17cc4992c3a13 -/
theorem optical_focusing_before_deadline {A curvature : ℝ → OpticalScreenMatrix} {x : ℝ}
    (hreg : (A x).det ≠ 0) (hθ : opticalExpansion A x < 0) (hW : opticalWronskian A x = 0)
    (hA : IsOpticalJacobiOn A curvature (Icc x (opticalFocusingDeadline x (opticalExpansion A x))))
    (hR : ∀ t ∈ Icc x (opticalFocusingDeadline x (opticalExpansion A x)), (curvature t)ᵀ = curvature t)
    (hRic : ∀ t ∈ Icc x (opticalFocusingDeadline x (opticalExpansion A x)), 0 ≤ (curvature t).trace) :
    ∃ t ∈ Ioc x (opticalFocusingDeadline x (opticalExpansion A x)), (A t).det = 0 := by
  let T := opticalFocusingDeadline x (opticalExpansion A x)
  have hxT : x < T := by
    have hpositive : 0 < 2 / |opticalExpansion A x| := div_pos (by norm_num) (abs_pos.mpr hθ.ne)
    exact lt_add_of_pos_right x hpositive
  have hx : x ∈ Icc x T := ⟨le_rfl, hxT.le⟩
  have hT : T ∈ Icc x T := ⟨hxT.le, le_rfl⟩
  change ∃ t ∈ Ioc x T, (A t).det = 0
  by_contra hno
  have hno' : ∀ u ∈ Icc x T, (A u).det ≠ 0 := by
    intro u hu heq
    rcases eq_or_lt_of_le hu.1 with he | hlt
    · exact hreg (he ▸ heq)
    · exact hno ⟨u, ⟨hlt, hu.2⟩, heq⟩
  have hW' : ∀ u ∈ Icc x T, opticalWronskian A u = 0 := by
    intro u hu
    exact (optical_wronskian_constant (convex_Icc x T) hA hR hx hu).trans hW
  have hline : opticalAreaRadius A x +
      (opticalExpansion A x / 2 * opticalAreaRadius A x) * (T - x) = 0 := by
    dsimp [T, opticalFocusingDeadline]
    rw [abs_of_neg hθ]
    field_simp [hθ.ne]
    ring
  have hle := optical_radius_below_initial_tangent hxT.le hA hno' hW' hRic
  rw [hline] at hle
  exact (not_lt_of_ge hle) (Real.sqrt_pos.mpr (abs_pos.mpr (hno' T hT)))

/-- The flat beam whose initial velocities yield equality in the focusing bound.
Math Workspace anchor: h-3a7e3be26e470aaf -/
noncomputable def opticalConvergingFlatBeam (a t : ℝ) : OpticalScreenMatrix :=
  (1 - a * t) • (1 : OpticalScreenMatrix)

private theorem optical_converging_flat_derivative (a t : ℝ) :
    HasDerivAt (opticalConvergingFlatBeam a) ((-a) • (1 : OpticalScreenMatrix)) t := by
  have hId : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have hc : HasDerivAt (fun u : ℝ => 1 - a * u) (-a) t := by
    simpa only [mul_one] using HasDerivAt.const_sub 1 (hId.const_mul a)
  exact hc.smul_const _

/-- The nonzero flat beam with isotropic inward slope is twist-free, with first focus at `1 / a`.
That point is exactly its initial focusing deadline.
Math Workspace anchor: h-3a7e3be26e470aaf -/
theorem optical_flat_focusing_sharp {a : ℝ} (ha : 0 < a) :
    IsOpticalJacobiOn (opticalConvergingFlatBeam a) (fun _ => 0) univ ∧
    opticalWronskian (opticalConvergingFlatBeam a) 0 = 0 ∧
    opticalExpansion (opticalConvergingFlatBeam a) 0 = -2 * a ∧
    opticalFocusingDeadline 0 (opticalExpansion (opticalConvergingFlatBeam a) 0) = 1 / a ∧
    ∀ t, (opticalConvergingFlatBeam a t).det = 0 ↔ t = 1 / a := by
  have hzero : opticalConvergingFlatBeam a 0 = 1 := by simp [opticalConvergingFlatBeam]
  have hflat : IsOpticalJacobiOn (opticalConvergingFlatBeam a) (fun _ => 0) univ := by
    intro t _
    refine ⟨(optical_converging_flat_derivative a t).differentiableAt, ?_⟩
    rw [show deriv (opticalConvergingFlatBeam a) = fun _ : ℝ => (-a) • (1 : OpticalScreenMatrix) from
      funext fun t => (optical_converging_flat_derivative a t).deriv, zero_mul, neg_zero]
    exact hasDerivAt_const t _
  have hW : opticalWronskian (opticalConvergingFlatBeam a) 0 = 0 := by
    simp [opticalWronskian, hzero, (optical_converging_flat_derivative a 0).deriv]
  have htheta : opticalExpansion (opticalConvergingFlatBeam a) 0 = -2 * a := by
    rw [opticalExpansion, opticalDeformation, (optical_converging_flat_derivative a 0).deriv, hzero]
    simp [Matrix.trace_smul]
    ring
  refine ⟨hflat, hW, htheta, ?_, ?_⟩
  · rw [opticalFocusingDeadline, htheta, abs_of_neg (by linarith : -2 * a < 0)]
    field_simp [ha.ne']
    ring
  · intro t
    have hdet : (opticalConvergingFlatBeam a t).det = (1 - a * t)^2 := by
      rw [opticalConvergingFlatBeam, Matrix.det_smul, Matrix.det_one]
      norm_num
    rw [hdet, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero, eq_comm, mul_comm a,
      ← eq_div_iff ha.ne']

end MathLibrary.MathematicalRelativity
