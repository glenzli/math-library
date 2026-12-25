import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.Field

/-!
# Directional derivatives of a rational function on the plane

Every fixed line through the origin gives derivative zero. The cubic path
has a nonzero limiting normalized remainder in the Euclidean norm.
-/

namespace MathLibrary.Analysis

open Asymptotics Filter Set
open scoped NNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "point₂(" x ", " y ")" => (WithLp.toLp 2 ![x, y] : Plane)

/-- The rational function from the example. Real division gives the specified
value zero at the origin. -/
noncomputable def directionalRational (p : Plane) : ℝ :=
  (p 0) ^ 4 * p 1 / ((p 0) ^ 6 + (p 1) ^ 2)

@[simp] theorem directionalRational_zero : directionalRational 0 = 0 := by
  simp [directionalRational]

private theorem directionalRational_point (x y : ℝ) :
    directionalRational point₂(x, y) = x ^ 4 * y / (x ^ 6 + y ^ 2) := rfl

private theorem norm_point₂ (x y : ℝ) : ‖point₂(x, y)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rfl

/-- The coordinate estimate follows from the square of `|x|^3 - |y|`. -/
theorem abs_directionalRational_le (p : Plane) : |directionalRational p| ≤ |p 0| / 2 := by
  let x := p 0
  let y := p 1
  change |x ^ 4 * y / (x ^ 6 + y ^ 2)| ≤ |x| / 2
  have hDen : 0 ≤ x ^ 6 + y ^ 2 := by positivity
  by_cases hZero : x ^ 6 + y ^ 2 = 0
  · simp only [hZero, div_zero, abs_zero]
    positivity
  have hPos : 0 < x ^ 6 + y ^ 2 := lt_of_le_of_ne hDen (fun h => hZero h.symm)
  rw [abs_div, abs_of_nonneg hDen, div_le_iff₀ hPos]
  have hxPower : |x| ^ 6 = x ^ 6 := by
    calc
      |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
      _ = x ^ 6 := by rw [sq_abs]; ring
  have hProduct : 2 * (|x| ^ 3 * |y|) ≤ x ^ 6 + y ^ 2 := by
    nlinarith only [sq_nonneg (|x| ^ 3 - |y|), hxPower, sq_abs y]
  calc
    |x ^ 4 * y| = |x| * (|x| ^ 3 * |y|) := by rw [abs_mul, abs_pow]; ring
    _ ≤ |x| / 2 * (x ^ 6 + y ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hProduct (abs_nonneg x)]

theorem directionalRational_continuousAt_zero : ContinuousAt directionalRational 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [directionalRational_zero, Real.dist_0_eq_abs]
  rw [dist_zero_right] at hp
  have hCoord : |p 0| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
  exact (abs_directionalRational_le p).trans_lt
    (((half_le_self (abs_nonneg (p 0))).trans hCoord).trans_lt hp)

theorem directionalRational_continuous : Continuous directionalRational := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p = 0
  · simpa only [hp] using directionalRational_continuousAt_zero
  have hCoord : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra! h
    apply hp
    ext i
    fin_cases i
    · simpa using h.1
    · simpa using h.2
  have hDen : 0 < (p 0) ^ 6 + (p 1) ^ 2 := by
    rcases hCoord with hx | hy
    · have hxPow : 0 < (p 0) ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul]
        exact pow_pos (sq_pos_of_ne_zero hx) _
      exact add_pos_of_pos_of_nonneg hxPow (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hy)
  have hX : Continuous (fun q : Plane => q 0) := (EuclideanSpace.proj 0).continuous
  have hY : Continuous (fun q : Plane => q 1) := (EuclideanSpace.proj 1).continuous
  exact ((hX.pow 4).mul hY).continuousAt.div ((hX.pow 6).add (hY.pow 2)).continuousAt hDen.ne'

private theorem directionalRational_smul (t : ℝ) (v : Plane) :
    directionalRational (t • v) =
      t ^ 3 * ((v 0) ^ 4 * v 1 / (t ^ 4 * (v 0) ^ 6 + (v 1) ^ 2)) := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases hv : v 1 = 0
  · simp [directionalRational, PiLp.smul_apply, hv]
  simp only [directionalRational, PiLp.smul_apply, smul_eq_mul]
  have hDen : 0 < (t * v 0) ^ 6 + (t * v 1) ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (mul_ne_zero ht hv))
  have hDen' : 0 < t ^ 4 * (v 0) ^ 6 + (v 1) ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hv)
  field_simp [hDen.ne', hDen'.ne']

/-- For each fixed direction the value along its line is of order `t^3`. -/
theorem directionalRational_line_isBigO (v : Plane) :
    (fun t : ℝ => directionalRational (t • v)) =O[𝓝 0] (fun t => t ^ 3) := by
  let C := |(v 0) ^ 4 * v 1| / (v 1) ^ 2
  refine isBigO_of_le' (c := C) (𝓝 0) fun t => ?_
  rw [directionalRational_smul, norm_mul]
  by_cases hb : v 1 = 0
  · simp [hb, C]
  have hB : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hb
  have hLe : (v 1) ^ 2 ≤ t ^ 4 * (v 0) ^ 6 + (v 1) ^ 2 :=
    le_add_of_nonneg_left (by positivity)
  have hK : ‖(v 0) ^ 4 * v 1 / (t ^ 4 * (v 0) ^ 6 + (v 1) ^ 2)‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hB.trans_le hLe)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hB hLe
  simpa only [mul_comm C] using mul_le_mul_of_nonneg_left hK (norm_nonneg (t ^ 3))

/-- All directional derivatives at the origin are the value of the zero
continuous linear form on their respective directions. -/
theorem directionalRational_hasLineDerivAt_zero (v : Plane) :
    HasLineDerivAt ℝ directionalRational 0 0 v := by
  have hPow : (fun t : ℝ => t ^ 3) =o[𝓝 0] (fun t => t) := by
    simpa only [pow_one] using (isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 3) (by decide))
  simpa only [HasLineDerivAt, hasDerivAt_iff_isLittleO_nhds_zero, zero_add,
    zero_smul, directionalRational_zero, smul_zero, sub_zero] using
    (directionalRational_line_isBigO v).trans_isLittleO hPow

/-- The exact restriction to the diagonal, including its value at zero. -/
theorem directionalRational_diagonal (t : ℝ) :
    directionalRational point₂(t, t) = t ^ 3 / (1 + t ^ 4) := by
  have hPoint : t • point₂(1, 1) = point₂(t, t) := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]
  rw [← hPoint, directionalRational_smul]
  change t ^ 3 * ((1 : ℝ) ^ 4 * 1 / (t ^ 4 * 1 ^ 6 + 1 ^ 2)) = _
  simp [add_comm, div_eq_mul_inv]

theorem directionalRational_cubic (x : ℝ) :
    directionalRational point₂(x, x ^ 3) = x / 2 := by
  rw [directionalRational_point]
  by_cases hx : x = 0
  · simp [hx]
  have hDen : 0 < x ^ 6 + (x ^ 3) ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (pow_ne_zero _ hx))
  field_simp [hDen.ne']
  ring

private theorem norm_cubic (x : ℝ) : ‖point₂(x, x ^ 3)‖ = |x| * Real.sqrt (1 + x ^ 4) := by
  have hFactor : x ^ 2 + (x ^ 3) ^ 2 = x ^ 2 * (1 + x ^ 4) := by ring
  rw [norm_point₂, hFactor, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs]

private theorem directionalRational_cubic_ratio {x : ℝ} (hx : x ≠ 0) :
    |directionalRational point₂(x, x ^ 3)| / ‖point₂(x, x ^ 3)‖ =
      1 / (2 * Real.sqrt (1 + x ^ 4)) := by
  have hSqrt : 0 < Real.sqrt (1 + x ^ 4) := Real.sqrt_pos_of_pos (by positivity)
  rw [directionalRational_cubic, norm_cubic, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  field_simp [(abs_pos.mpr hx).ne', hSqrt.ne']

/-- The actual Euclidean normalized remainder for the zero linear form tends
to one half along the punctured cubic path. -/
theorem directionalRational_cubic_remainder_limit :
    Tendsto (fun x : ℝ => |directionalRational point₂(x, x ^ 3)| / ‖point₂(x, x ^ 3)‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
  have hDen : ContinuousAt (fun x : ℝ => 2 * Real.sqrt (1 + x ^ 4)) 0 := by fun_prop
  have hQuot : ContinuousAt (fun x : ℝ => 1 / (2 * Real.sqrt (1 + x ^ 4))) 0 :=
    continuousAt_const.div hDen (by norm_num)
  have hLim : Tendsto (fun x : ℝ => 1 / (2 * Real.sqrt (1 + x ^ 4))) (𝓝 0) (𝓝 (1 / 2)) := by
    simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0), add_zero, Real.sqrt_one, mul_one] using hQuot.tendsto
  refine (hLim.mono_left nhdsWithin_le_nhds).congr' ?_
  exact eventually_mem_nhdsWithin.mono fun _ hx => (directionalRational_cubic_ratio hx).symm

theorem directionalRational_not_differentiableAt_zero : ¬ DifferentiableAt ℝ directionalRational 0 := by
  intro hDiff
  have hDeriv := hDiff.hasFDerivAt
  have hZero : fderiv ℝ directionalRational 0 = 0 := by
    ext v
    exact (hDeriv.hasLineDerivAt v).unique (directionalRational_hasLineDerivAt_zero v)
  rw [hZero] at hDeriv
  have hSmall : Tendsto (fun p : Plane => |directionalRational p| / ‖p‖) (𝓝 0) (𝓝 0) := by
    simpa only [directionalRational_zero, sub_zero, ContinuousLinearMap.zero_apply,
      Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using hasFDerivAt_iff_tendsto.mp hDeriv
  have hNorm : Tendsto (fun x : ℝ => ‖point₂(x, x ^ 3)‖) (𝓝 0) (𝓝 0) := by
    simp only [norm_cubic]
    have hCont : ContinuousAt (fun x : ℝ => |x| * Real.sqrt (1 + x ^ 4)) 0 := by fun_prop
    simpa using hCont.tendsto
  have hCurve : Tendsto (fun x : ℝ => point₂(x, x ^ 3)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hNorm.mono_left nhdsWithin_le_nhds)
  have hEq := tendsto_nhds_unique (hSmall.comp hCurve) directionalRational_cubic_remainder_limit
  norm_num at hEq

/-- The actual derivative of the vertical scalar slice at `(x,0)`. -/
theorem directionalRational_hasDerivAt_y {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => directionalRational point₂(x, y)) (1 / x ^ 2) 0 := by
  have hNum : HasDerivAt (fun y : ℝ => x ^ 4 * y) (x ^ 4) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (x ^ 4)
  have hDen : HasDerivAt (fun y : ℝ => x ^ 6 + y ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (x ^ 6)
  have hQuot := hNum.div hDen (by simpa using pow_ne_zero 6 hx)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero, sub_zero] at hQuot
  rw [show x ^ 4 * x ^ 6 / (x ^ 6) ^ 2 = 1 / x ^ 2 by field_simp [hx]] at hQuot
  simpa only [directionalRational_point] using hQuot

private theorem vertical_derivative_blowup :
    Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[≠] (0 : ℝ)) atTop := by
  have hCont : ContinuousAt (fun x : ℝ => x ^ 2) 0 := by fun_prop
  have hLim : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hSq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hLim, eventually_mem_nhdsWithin.mono ?_⟩
    exact fun x hx => sq_pos_of_ne_zero hx
  simpa only [Function.comp_def, one_div] using (tendsto_inv_nhdsGT_zero.comp hSq)

/-- In every neighborhood of the origin the derivatives on the horizontal
axis in the unit vertical direction exceed any prescribed Lipschitz constant. -/
theorem directionalRational_not_lipschitzOn_nhds {s : Set Plane} (hs : s ∈ 𝓝 0) (C : ℝ≥0) :
    ¬ LipschitzOnWith C directionalRational s := by
  intro hLip
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hs
  have hNorm : Tendsto (fun x : ℝ => ‖point₂(x, 0)‖) (𝓝 0) (𝓝 0) := by
    simp only [norm_point₂, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
  have hAxis : Tendsto (fun x : ℝ => point₂(x, 0)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hNorm.mono_left nhdsWithin_le_nhds)
  obtain ⟨x, hIn, hGt, hx⟩ := ((hAxis.eventually (Metric.ball_mem_nhds 0 hr)).and
    ((vertical_derivative_blowup.eventually_gt_atTop (C : ℝ)).and eventually_mem_nhdsWithin)).exists
  have hNeighborhood : s ∈ 𝓝 point₂(x, 0) :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hIn) hBall
  have hPoint (t : ℝ) : point₂(x, 0) + t • point₂(0, 1) = point₂(x, t) := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]
  have hLine : HasLineDerivAt ℝ directionalRational (1 / x ^ 2) point₂(x, 0) point₂(0, 1) := by
    simpa only [HasLineDerivAt, hPoint] using directionalRational_hasDerivAt_y hx
  have hUnit : ‖point₂(0, 1)‖ = 1 := by norm_num [norm_point₂]
  have hBound := norm_lineDeriv_le_of_lipschitzOn ℝ (v := point₂(0, 1)) hNeighborhood hLip
  rw [hLine.lineDeriv, hUnit, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hBound
  exact hGt.not_ge hBound

end MathLibrary.Analysis
