import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace MathLibrary.KineticTheoryOfGases.BallisticEndpointCost

noncomputable section

/-- The finite branch of the symmetric speed rate for `|w| ≤ v`. -/
def symmetricRate (jumpRate v w : ℝ) : ℝ := jumpRate * (1 - Real.sqrt (1 - (w / v) ^ 2))

/-- The parabolic cost from the quadratic expansion about the mean speed. -/
def quadraticRate (jumpRate v w : ℝ) : ℝ := jumpRate / 2 * (w / v) ^ 2

/-- Math Workspace anchor: h-22eb8007bdb56cc0
The central quadratic approximation has a nonnegative remainder bounded by a fourth power
of the scaled speed. -/
theorem quadraticRate_remainder {jumpRate v w : ℝ} (hj : 0 < jumpRate) (hv : 0 < v)
    (hw : |w| ≤ v) :
    0 ≤ symmetricRate jumpRate v w - quadraticRate jumpRate v w ∧
      symmetricRate jumpRate v w - quadraticRate jumpRate v w ≤ jumpRate / 2 * (w / v) ^ 4 := by
  let z := w / v
  let r := Real.sqrt (1 - z ^ 2)
  have hzAbs : |z| ≤ 1 := by
    dsimp only [z]
    rw [abs_div, abs_of_pos hv, div_le_one hv]
    exact hw
  have hzSq : z ^ 2 ≤ 1 := by
    have h : z ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa only [abs_one] using hzAbs)
    simpa only [one_pow] using h
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrSq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hzSq)
  have hrOne : r ≤ 1 := by
    apply (sq_le_sq₀ hr zero_le_one).mp
    rw [hrSq, one_pow]
    exact sub_le_self _ (sq_nonneg z)
  have hdiff : 1 - r ≤ z ^ 2 := by
    nlinarith only [hrSq, mul_nonneg hr (sub_nonneg.mpr hrOne)]
  have hrem : symmetricRate jumpRate v w - quadraticRate jumpRate v w =
      jumpRate / 2 * (1 - r) ^ 2 := by
    change jumpRate * (1 - r) - jumpRate / 2 * z ^ 2 = _
    rw [show z ^ 2 = 1 - r ^ 2 by linarith only [hrSq]]
    ring
  have hjHalf : 0 ≤ jumpRate / 2 := div_nonneg hj.le (by norm_num)
  rw [hrem]
  refine ⟨mul_nonneg hjHalf (sq_nonneg _), ?_⟩
  calc
    _ ≤ jumpRate / 2 * (z ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (sub_nonneg.mpr hrOne) (sq_nonneg z)).mpr hdiff) hjHalf
    _ = _ := congrArg (fun x : ℝ => jumpRate / 2 * x) (pow_mul z 2 2).symm

/-- Math Workspace anchor: h-22eb8007bdb56cc0
At the front the parabolic cost is half the true cost, and their difference is the entire
size of the parabolic cost. -/
theorem exercise_15_5_endpoint {jumpRate v : ℝ} (hj : 0 < jumpRate) (hv : 0 < v) :
    quadraticRate jumpRate v v = jumpRate / 2 ∧ symmetricRate jumpRate v v = jumpRate ∧
      quadraticRate jumpRate v v < symmetricRate jumpRate v v := by
  have hq : quadraticRate jumpRate v v = jumpRate / 2 := by simp [quadraticRate, hv.ne']
  have he : symmetricRate jumpRate v v = jumpRate := by simp [symmetricRate, hv.ne']
  refine ⟨hq, he, ?_⟩
  rw [hq, he]
  linarith only [hj]

/-- Math Workspace anchor: h-22eb8007bdb56cc0
For a two-speed path, the right endpoint is reached exactly when the time spent moving
left is zero. -/
theorem rightEndpoint_iff_zero_reverse_time {v forwardTime reverseTime : ℝ} (hv : 0 < v) :
    v * (forwardTime - reverseTime) = v * (forwardTime + reverseTime) ↔ reverseTime = 0 := by
  rw [mul_right_inj' hv.ne']
  constructor <;> (intro h; linarith only [h])

end

end MathLibrary.KineticTheoryOfGases.BallisticEndpointCost
