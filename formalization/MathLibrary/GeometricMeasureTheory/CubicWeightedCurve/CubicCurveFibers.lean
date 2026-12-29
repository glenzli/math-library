import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.LipschitzCurveAreaMultiplicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "J" => Icc (-1 : ℝ) 1

private theorem cubicIntervalOrder : (-1 : ℝ) ≤ 1 := by norm_num

/-- The exercise's cubic curve on its true closed parameter interval, in the
canonical Euclidean coordinate of the real line.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
noncomputable def cubicCurve (t : J) : E₁ := euclideanLineCoordinate.symm (t.val ^ 3)

@[simp]
theorem cubicCurve_coordinate (t : J) : euclideanLineCoordinate (cubicCurve t) = t.val ^ 3 :=
  euclideanLineCoordinate.apply_symm_apply _

/-- The actual signed real cube root, with its value at zero included.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
noncomputable def cubicTimeRoot (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ))

private theorem strictMono_real_cube : StrictMono (fun t : ℝ => t ^ 3) :=
  (by decide : Odd 3).strictMono_pow

/-- This signed real root cubes to the exact target value.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem cubicTimeRoot_cube (y : ℝ) : (cubicTimeRoot y)^3 = y := by
  unfold cubicTimeRoot
  split
  · rename_i hy
    simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hy (n := 3) (by decide)
  · rename_i hy
    rw [neg_pow]
    norm_num only [show ((-1 : ℝ) ^ 3) = -1 by norm_num, neg_one_mul]
    have h := Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_ge hy)) (n := 3) (by decide)
    simpa only [one_div, Nat.cast_ofNat, neg_neg] using congrArg Neg.neg h

private theorem cubicTimeRoot_mem (y : ℝ) (hy : y ∈ J) : cubicTimeRoot y ∈ J := by
  constructor
  · refine strictMono_real_cube.le_iff_le.mp ?_
    change (-1 : ℝ)^3 ≤ (cubicTimeRoot y)^3
    rw [cubicTimeRoot_cube, show (-1 : ℝ)^3 = -1 by norm_num]
    exact hy.1
  · refine strictMono_real_cube.le_iff_le.mp ?_
    change (cubicTimeRoot y)^3 ≤ (1 : ℝ)^3
    rw [cubicTimeRoot_cube]
    simpa using hy.2

private theorem real_cube_mem (t : ℝ) (ht : t ∈ J) : t^3 ∈ J := by
  have hLeft : (-1 : ℝ)^3 ≤ t^3 := strictMono_real_cube.monotone ht.1
  have hRight : t^3 ≤ (1 : ℝ)^3 := strictMono_real_cube.monotone ht.2
  norm_num at hLeft hRight
  exact ⟨hLeft, hRight⟩

/-- This is the actual image of the closed parameter interval, with both
endpoint images included.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem cubicCurve_coordinate_image : Set.range (euclideanLineCoordinate ∘ cubicCurve) = J := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    rw [Function.comp_apply, cubicCurve_coordinate]
    exact real_cube_mem t.val t.property
  · intro hy
    refine ⟨⟨cubicTimeRoot y, cubicTimeRoot_mem y hy⟩, ?_⟩
    rw [Function.comp_apply, cubicCurve_coordinate]
    exact cubicTimeRoot_cube y

/-- For each point in the image there is an actual singleton fiber, even at
the zero-speed point.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem cubicCurve_fiber_eq_singleton {y : ℝ} (hy : y ∈ J) :
    closedCurveFiber cubicCurve J (euclideanLineCoordinate.symm y) =
      {⟨cubicTimeRoot y, cubicTimeRoot_mem y hy⟩} := by
  ext t
  rw [mem_singleton_iff]
  constructor
  · intro ht
    apply Subtype.ext
    apply strictMono_real_cube.injective
    change t.val^3 = (cubicTimeRoot y)^3
    rw [cubicTimeRoot_cube]
    exact euclideanLineCoordinate.symm.injective ht.2
  · rintro rfl
    exact ⟨cubicTimeRoot_mem y hy, congrArg euclideanLineCoordinate.symm (cubicTimeRoot_cube y)⟩

private theorem cubicCurve_fiber_eq_empty {y : ℝ} (hy : y ∉ J) :
    closedCurveFiber cubicCurve J (euclideanLineCoordinate.symm y) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun t ht => hy ?_
  have h : t.val^3 = y := euclideanLineCoordinate.symm.injective ht.2
  exact h ▸ real_cube_mem t.val t.property

private theorem hasDerivAt_cubic (t : ℝ) : HasDerivAt (fun x : ℝ => x^3) (3 * t^2) t := by
  simpa using hasDerivAt_pow 3 t

/-- The cubic is Lipschitz on the actual parameter interval.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem lipschitzWith_cubicCurve : LipschitzWith 3 cubicCurve := by
  have hLip : LipschitzOnWith 3 (fun x : ℝ => x^3) J := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun t _ => (hasDerivAt_cubic t).differentiableAt) ?_
    intro t ht
    rw [(hasDerivAt_cubic t).deriv, ← NNReal.coe_le_coe]
    change ‖(3 : ℝ) * t^2‖ ≤ 3
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hMul : 0 ≤ (1 + t) * (1 - t) :=
      mul_nonneg (by linarith [ht.1]) (sub_nonneg.mpr ht.2)
    have hSq : t^2 ≤ 1 := by nlinarith
    linarith
  simpa only [one_mul] using euclideanLineCoordinate.symm.isometry.lipschitz.comp hLip.to_restrict

/-- The speed is `3t²` throughout the closed interval, using the genuine
within-interval derivative at the endpoints.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem cubicCurve_speed {t : ℝ} (ht : t ∈ J) :
    closedCurveSpeed cubicIntervalOrder cubicCurve t = 3 * t^2 := by
  let f : ℝ → E₁ := euclideanLineCoordinate.symm ∘ fun x : ℝ => x^3
  have hDeriv : HasDerivAt f (euclideanLineCoordinate.symm (3 * t^2)) t :=
    euclideanLineCoordinate.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cubic t)
  have hEq : EqOn (IccExtend cubicIntervalOrder cubicCurve) f J := by
    intro s hs
    rw [Set.IccExtend_of_mem cubicIntervalOrder cubicCurve hs]
    rfl
  have hWithin := hDeriv.hasDerivWithinAt.congr_of_mem hEq ht
  rw [closedCurveSpeed, hWithin.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht),
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The actual image-side density is supported on the actual image and is
`|y|^(2/3)` there.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
noncomputable def cubicCurveDensity (y : ℝ) : ℝ := Set.indicator J (fun z => |z| ^ (2 / 3 : ℝ)) y

private theorem continuous_cubic_rpow : Continuous (fun y : ℝ => |y| ^ (2 / 3 : ℝ)) :=
  (Real.continuous_rpow_const (by norm_num : 0 ≤ (2 / 3 : ℝ))).comp continuous_abs

theorem measurable_cubicCurveDensity : Measurable cubicCurveDensity :=
  continuous_cubic_rpow.measurable.indicator measurableSet_Icc

private theorem abs_cube_rpow (t : ℝ) : |t^3| ^ (2 / 3 : ℝ) = t^2 := by
  rw [abs_pow, ← Real.rpow_natCast |t| 3, ← Real.rpow_mul (abs_nonneg t)]
  rw [show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]

/-- The exact sum over the real parameter fiber is the asserted Borel
function of the image coordinate, at every point of the whole line.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem cubicCurve_weightedFiber_eq_density (y : ℝ) :
    (∑' t : closedCurveFiber cubicCurve J (euclideanLineCoordinate.symm y),
      ENNReal.ofReal (t.val.val^2)) = ENNReal.ofReal (cubicCurveDensity y) := by
  classical
  by_cases hy : y ∈ J
  · rw [cubicCurve_fiber_eq_singleton hy, cubicCurveDensity, indicator_of_mem hy]
    let r : J := ⟨cubicTimeRoot y, cubicTimeRoot_mem y hy⟩
    rw [show ({⟨cubicTimeRoot y, cubicTimeRoot_mem y hy⟩} : Set J) = {r} from rfl,
      tsum_subtype ({r} : Set J) (fun t : J => ENNReal.ofReal (t.val^2)), tsum_eq_single r]
    · rw [indicator_of_mem (mem_singleton r)]
      change ENNReal.ofReal ((cubicTimeRoot y)^2) = _
      rw [← abs_cube_rpow, cubicTimeRoot_cube]
    · intro s hs
      rw [indicator_of_notMem (by simpa using hs)]
  · rw [cubicCurve_fiber_eq_empty hy, cubicCurveDensity, indicator_of_notMem hy, ENNReal.ofReal_zero]
    simp

end MathLibrary.GeometricMeasureTheory
