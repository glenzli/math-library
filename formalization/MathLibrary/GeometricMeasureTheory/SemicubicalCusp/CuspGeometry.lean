import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceGeometry
import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableTangentCone
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace MathLibrary.GeometricMeasureTheory

open Metric Set
open scoped NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original cusp parametrization. -/
def cuspCurve (t : ℝ) : Plane := WithLp.toLp 2 ![t ^ 2, t ^ 3]

/-- The image of the whole original closed parameter interval. -/
def cuspImage : Set Plane := cuspCurve '' Icc (-1) 1

/-- A cusp branch parametrized by its horizontal coordinate. -/
noncomputable def cuspBranch (σ s : ℝ) : Plane :=
  WithLp.toLp 2 ![s, σ * (s * Real.sqrt s)]

/-- The speed of either branch on the positive parameter interval. -/
noncomputable def cuspSpeed (s : ℝ) : ℝ := Real.sqrt (1 + (9 / 4) * s)

/-- The derivative vector in horizontal parametrization. -/
noncomputable def cuspBranchVelocity (σ s : ℝ) : Plane :=
  WithLp.toLp 2 ![1, σ * ((3 / 2) * Real.sqrt s)]

@[simp] theorem cuspBranch_zero (σ : ℝ) : cuspBranch σ 0 = 0 := by
  ext i
  fin_cases i <;> simp [cuspBranch]

/-- Both branches are continuous, including at the cusp. -/
theorem cuspBranch_continuous (σ : ℝ) : Continuous (cuspBranch σ) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h : Continuous (fun s : ℝ => (![s, σ * (s * Real.sqrt s)] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const.mul (continuous_id.mul Real.continuous_sqrt)
  exact e.continuous.comp h

/-- The actual slope of the square-root branch in the horizontal parameter.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cuspBranch_hasDerivAt (σ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cuspBranch σ) (cuspBranchVelocity σ s) s := by
  have hProduct : HasDerivAt (fun x : ℝ => x * Real.sqrt x)
      (1 * Real.sqrt s + s * (1 / (2 * Real.sqrt s))) s :=
    (hasDerivAt_id s).mul (Real.hasDerivAt_sqrt hs.ne')
  have hScalar : 1 * Real.sqrt s + s * (1 / (2 * Real.sqrt s)) =
      (3 / 2) * Real.sqrt s := by
    field_simp [(Real.sqrt_pos.2 hs).ne']
    nlinarith [Real.sq_sqrt hs.le]
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun x : ℝ => (![x, σ * (x * Real.sqrt x)] : Fin 2 → ℝ))
      ![1, σ * ((3 / 2) * Real.sqrt s)] s := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact hasDerivAt_id s
    · exact (hScalar ▸ hProduct).const_mul σ
  exact e.hasFDerivAt.comp_hasDerivAt s h

private theorem cusp_sign_sq {σ : ℝ} (hσ : |σ| = 1) : σ ^ 2 = 1 := by
  rw [← sq_abs, hσ]
  norm_num

/-- Each signed branch has the same speed in the source solution.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cuspBranch_deriv_norm {σ s : ℝ} (hσ : |σ| = 1) (hs : 0 < s) :
    ‖deriv (cuspBranch σ) s‖ = cuspSpeed s := by
  rw [(cuspBranch_hasDerivAt σ hs).deriv]
  have hNorm := EuclideanSpace.real_norm_sq_eq (cuspBranchVelocity σ s)
  rw [Fin.sum_univ_two] at hNorm
  change ‖cuspBranchVelocity σ s‖ ^ 2 = (1 : ℝ) ^ 2 + (σ * ((3 / 2) * Real.sqrt s)) ^ 2 at hNorm
  simp only [mul_pow, cusp_sign_sq hσ, one_mul, Real.sq_sqrt hs.le] at hNorm
  rw [cuspSpeed, ← Real.sqrt_sq (norm_nonneg (cuspBranchVelocity σ s))]
  congr 1
  nlinarith only [hNorm]

private theorem cuspBranch_lipschitz (σ : ℝ) (hσ : |σ| = 1) :
    LipschitzOnWith 2 (cuspBranch σ) (Icc 0 1) := by
  have hInterior : LipschitzOnWith 2 (cuspBranch σ) (Ioo 0 1) := by
    apply (convex_Ioo (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
    · exact fun x hx => (cuspBranch_hasDerivAt σ hx.1).differentiableAt
    · intro x hx
      change ‖deriv (cuspBranch σ) x‖ ≤ (2 : ℝ)
      rw [cuspBranch_deriv_norm hσ hx.1, cuspSpeed, Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [hx.2]⟩
  rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact hInterior.closure (cuspBranch_continuous σ).continuousOn

/-- The horizontal coordinate gives a lower chord bound of one. Together with
the speed bound and endpoint continuity, this makes each branch an injective
piece eligible for the curve area formula.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
noncomputable def cuspBranch_piece (σ : ℝ) (hσ : |σ| = 1) :
    BilipschitzCurvePiece (cuspBranch σ) 0 1 (Icc 0 1) where
  ordered := zero_le_one
  subset_interval := Subset.rfl
  measurableSet := measurableSet_Icc
  upper := 2
  lipschitz := cuspBranch_lipschitz σ hσ
  lower := 1
  lower_pos := zero_lt_one
  lower_bound := by
    intro s t _ _
    simpa only [one_mul] using PiLp.dist_apply_le (cuspBranch σ s) (cuspBranch σ t) 0
  differentiable := by
    intro s _ hs
    exact (cuspBranch_hasDerivAt σ hs.1).differentiableAt
  speed_ne_zero := by
    intro s _ hs hZero
    have hSpeed := cuspBranch_deriv_norm hσ hs.1
    rw [hZero, norm_zero, cuspSpeed] at hSpeed
    exact (Real.sqrt_pos.2 (by linarith [hs.1])).ne' hSpeed.symm

/-- The half with nonnegative original parameter gives the upper branch. -/
theorem cuspCurve_eq_branch_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    cuspCurve t = cuspBranch 1 (t ^ 2) := by
  ext i
  fin_cases i
  · rfl
  · change t ^ 3 = 1 * (t ^ 2 * Real.sqrt (t ^ 2))
    rw [Real.sqrt_sq ht]
    ring

/-- The half with nonpositive original parameter gives the lower branch. -/
theorem cuspCurve_eq_branch_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    cuspCurve t = cuspBranch (-1) (t ^ 2) := by
  ext i
  fin_cases i
  · rfl
  · change t ^ 3 = -1 * (t ^ 2 * Real.sqrt (t ^ 2))
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos ht]
    ring

/-- The two actual branch images, including their endpoints, give the original cusp.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cuspImage_eq_union :
    cuspImage = cuspBranch 1 '' Icc 0 1 ∪ cuspBranch (-1) '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hSquare : t ^ 2 ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sq_nonneg _, ?_⟩
      have hAbs := abs_le.2 ht
      have hSq : t ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.2 (by simpa only [abs_one] using hAbs)
      simpa only [one_pow] using hSq
    rcases le_total 0 t with h | h
    · exact Or.inl ⟨t ^ 2, hSquare, (cuspCurve_eq_branch_of_nonneg h).symm⟩
    · exact Or.inr ⟨t ^ 2, hSquare, (cuspCurve_eq_branch_of_nonpos h).symm⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · have h₀ := Real.sqrt_nonneg s
      have h₁ : Real.sqrt s ≤ 1 :=
        Real.sqrt_le_iff.2 ⟨zero_le_one, by simpa using hs.2⟩
      refine ⟨Real.sqrt s, ⟨by linarith, h₁⟩, ?_⟩
      rw [cuspCurve_eq_branch_of_nonneg h₀, Real.sq_sqrt hs.1]
    · have h₀ := Real.sqrt_nonneg s
      have h₁ : Real.sqrt s ≤ 1 :=
        Real.sqrt_le_iff.2 ⟨zero_le_one, by simpa using hs.2⟩
      have hNeg : -Real.sqrt s ≤ 0 := neg_nonpos.mpr h₀
      refine ⟨-Real.sqrt s, ⟨by linarith, by linarith⟩, ?_⟩
      rw [cuspCurve_eq_branch_of_nonpos hNeg, neg_sq, Real.sq_sqrt hs.1]

/-- The opposite branches meet only at the null point used in the source proof.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cuspBranch_images_inter :
    (cuspBranch 1 '' Icc 0 1) ∩ (cuspBranch (-1) '' Icc 0 1) = ({0} : Set Plane) := by
  ext p
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, _, h⟩⟩
    have hFirst : t = s := congrArg (fun y : Plane => y 0) h
    subst t
    have hSecond : (-1 : ℝ) * (s * Real.sqrt s) = 1 * (s * Real.sqrt s) :=
      congrArg (fun y : Plane => y 1) h
    have hProd : s * Real.sqrt s = 0 := by linarith
    have hZero : s = 0 := by
      by_contra hs₀
      have hPos := lt_of_le_of_ne hs.1 (Ne.symm hs₀)
      exact (mul_pos hPos (Real.sqrt_pos.2 hPos)).ne' hProd
    simp [hZero]
  · rintro rfl
    exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, cuspBranch_zero 1⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, cuspBranch_zero (-1)⟩⟩

/-- The actual Euclidean radius of each cusp branch.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cuspBranch_norm {σ s : ℝ} (hσ : |σ| = 1) (hs : 0 ≤ s) :
    ‖cuspBranch σ s‖ = s * Real.sqrt (1 + s) := by
  have hSquare : ‖cuspBranch σ s‖ ^ 2 = (s * Real.sqrt (1 + s)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change s ^ 2 + (σ * (s * Real.sqrt s)) ^ 2 = _
    simp only [mul_pow, cusp_sign_sq hσ, one_mul, Real.sq_sqrt hs,
      Real.sq_sqrt (add_nonneg zero_le_one hs)]
    ring
  calc
    _ = Real.sqrt (‖cuspBranch σ s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((s * Real.sqrt (1 + s)) ^ 2) := congrArg Real.sqrt hSquare
    _ = _ := Real.sqrt_sq (mul_nonneg hs (Real.sqrt_nonneg _))

/-- Membership in a physical open origin ball is the exact radial inequality. -/
theorem cuspBranch_mem_ball_iff {σ s r : ℝ} (hσ : |σ| = 1) (hs : 0 ≤ s) :
    cuspBranch σ s ∈ ball 0 r ↔ s * Real.sqrt (1 + s) < r := by
  rw [mem_ball, dist_zero_right, cuspBranch_norm hσ hs]

private theorem cuspRadial_strictMonoOn :
    StrictMonoOn (fun s : ℝ => s * Real.sqrt (1 + s)) (Ici 0) := by
  intro s hs t ht hst
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs).trans_lt
    (mul_lt_mul_of_pos_right hst (Real.sqrt_pos.2 (by linarith [show 0 ≤ t from ht])))

/-- At a radius determined by a true branch parameter, the physical origin
ball cuts off exactly the real interval from zero up to that parameter. -/
theorem cuspBranch_ball_image {σ s : ℝ} (hσ : |σ| = 1) (hs : s ∈ Icc 0 1) :
    (cuspBranch σ '' Icc 0 1) ∩ ball 0 (s * Real.sqrt (1 + s)) =
      cuspBranch σ '' Ico 0 s := by
  ext p
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hp⟩
    have htRadius := (cuspBranch_mem_ball_iff hσ ht.1).1 hp
    have hts : t < s := by
      by_contra! h
      exact (not_lt_of_ge (cuspRadial_strictMonoOn.monotoneOn hs.1 ht.1 h)) htRadius
    exact ⟨t, ⟨ht.1, hts⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht.1, ht.2.le.trans hs.2⟩, rfl⟩, ?_⟩
    exact (cuspBranch_mem_ball_iff hσ ht.1).2 (cuspRadial_strictMonoOn ht.1 hs.1 ht.2)

/-- The genuine horizontal subspace of the Euclidean plane. -/
noncomputable def cuspHorizontalLine : Submodule ℝ Plane :=
  curveTangentLine (WithLp.toLp 2 ![1, 0])

private theorem mem_cuspHorizontalLine (z : Plane) : z ∈ cuspHorizontalLine ↔ z 1 = 0 := by
  change z ∈ Submodule.span ℝ ({WithLp.toLp 2 ![1, 0]} : Set Plane) ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro hz
    refine ⟨z 0, ?_⟩
    ext i
    fin_cases i <;> simp [hz]

theorem cuspHorizontalLine_finrank : Module.finrank ℝ cuspHorizontalLine = 1 := by
  apply finrank_span_singleton
  intro he
  have h : (1 : ℝ) = 0 := congrArg (fun y : Plane => y 0) he
  exact one_ne_zero h

private theorem cusp_infDist_horizontal (z : Plane) :
    infDist z (cuspHorizontalLine : Set Plane) = |z 1| := by
  apply le_antisymm
  · let projected : Plane := WithLp.toLp 2 ![z 0, 0]
    have hMem : projected ∈ cuspHorizontalLine := (mem_cuspHorizontalLine _).2 rfl
    have hSub : z - projected = EuclideanSpace.single 1 (z 1) := by
      ext i
      fin_cases i <;> simp [projected]
    apply (Metric.infDist_le_dist_of_mem hMem).trans_eq
    rw [dist_eq_norm, hSub]
    simp [Real.norm_eq_abs]
  · refine (Metric.le_infDist ⟨0, cuspHorizontalLine.zero_mem⟩).2 ?_
    intro y hy
    have h₂ := (mem_cuspHorizontalLine _).1 hy
    simpa only [Real.dist_eq, h₂, sub_zero] using PiLp.dist_apply_le z y 1

/-- The distance to the horizontal axis is the magnitude of the vertical
coordinate, for either actual branch.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cuspBranch_infDist_horizontal {σ s : ℝ} (hσ : |σ| = 1) (hs : 0 ≤ s) :
    infDist (cuspBranch σ s) (cuspHorizontalLine : Set Plane) = s * Real.sqrt s := by
  rw [cusp_infDist_horizontal]
  change |σ * (s * Real.sqrt s)| = _
  rw [abs_mul, hσ, one_mul, abs_of_nonneg (mul_nonneg hs (Real.sqrt_nonneg _))]

/-- Both cusp branches enter the actual horizontal double cone uniformly in
small Euclidean balls.

Math Workspace anchor: h-d2b4c517e8086ac4
-/
theorem cuspImage_ball_subset_horizontal_cone {α r : ℝ} (hα : 0 < α) (hr : r ≤ α ^ 2) :
    cuspImage ∩ ball 0 r ⊆ rectifiableTangentCone 0 cuspHorizontalLine α := by
  have hBranch (σ : ℝ) (hσ : |σ| = 1) {s : ℝ} (hs : s ∈ Icc 0 1)
      (hBall : cuspBranch σ s ∈ ball 0 r) :
      cuspBranch σ s ∈ rectifiableTangentCone 0 cuspHorizontalLine α := by
    have hRadial := (cuspBranch_mem_ball_iff hσ hs.1).1 hBall
    have hRoot : (1 : ℝ) ≤ Real.sqrt (1 + s) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + s by linarith [hs.1])
    have hGrow : s ≤ s * Real.sqrt (1 + s) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRoot hs.1
    have hAperture : Real.sqrt s ≤ α :=
      Real.sqrt_le_iff.2 ⟨hα.le, hGrow.trans (hRadial.le.trans hr)⟩
    change infDist (cuspBranch σ s - 0) (cuspHorizontalLine : Set Plane) ≤
      α * ‖cuspBranch σ s - 0‖
    rw [sub_zero, cuspBranch_infDist_horizontal hσ hs.1, cuspBranch_norm hσ hs.1]
    calc
      _ ≤ s * α := mul_le_mul_of_nonneg_left hAperture hs.1
      _ = α * s := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hGrow hα.le
  rintro p ⟨hp, hBall⟩
  rw [cuspImage_eq_union] at hp
  rcases hp with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact hBranch 1 (by norm_num) hs hBall
  · exact hBranch (-1) (by norm_num) hs hBall

end MathLibrary.GeometricMeasureTheory
