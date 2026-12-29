import MathLibrary.MathematicalRelativity.LorentzBoost
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Seminorm

/-! # Signed squared intervals and Euclidean lengths -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- The same time-space coordinate column, equipped with the Euclidean norm.
Math Workspace anchor: h-6947a04e36dcdb67 -/
def euclideanCoordinates (v : MinkowskiPlane) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v.1, v.2]

/-- The Euclidean squared norm is the sum of the coordinate squares.
Math Workspace anchor: h-6947a04e36dcdb67 -/
theorem euclideanCoordinates_norm_sq (v : MinkowskiPlane) :
    ‖euclideanCoordinates v‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- The negative value on the space axis excludes both a seminorm and a Euclidean squared norm.
Math Workspace anchor: h-ad4a4f3c84f2debd -/
theorem quadraticForm_fails_norm_representations :
    (¬ ∃ N : Seminorm ℝ MinkowskiPlane, ∀ v, N v = quadraticForm v) ∧
    ¬ ∀ v, quadraticForm v = ‖euclideanCoordinates v‖ ^ 2 := by
  constructor
  · rintro ⟨N, hN⟩
    have h := apply_nonneg N ((0, 1) : MinkowskiPlane)
    rw [hN, quadraticForm_on_axes.2] at h
    norm_num at h
  · intro he
    have h := sq_nonneg ‖euclideanCoordinates (0, 1)‖
    rw [← he, quadraticForm_on_axes.2] at h
    norm_num at h

/-- The absolute-value square-root candidate from the textbook.
Math Workspace anchor: h-ad4a4f3c84f2debd -/
def absoluteIntervalGauge (v : MinkowskiPlane) : ℝ :=
  Real.sqrt |quadraticForm v|

/-- The two nonzero null vectors have gauge zero, but their sum has gauge two.
Math Workspace anchor: h-ad4a4f3c84f2debd -/
theorem absoluteIntervalGauge_violations :
    let u : MinkowskiPlane := (1, 1)
    let v : MinkowskiPlane := (1, -1)
    IsLightlike u ∧ IsLightlike v ∧ IsTimelike (u + v) ∧ u + v = (2, 0) ∧
    absoluteIntervalGauge u = 0 ∧ absoluteIntervalGauge v = 0 ∧
    absoluteIntervalGauge (u + v) = 2 ∧
    absoluteIntervalGauge u + absoluteIntervalGauge v < absoluteIntervalGauge (u + v) := by
  have hfour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [absoluteIntervalGauge, quadraticForm_apply, IsLightlike, IsTimelike,
    Prod.mk_add_mk, Prod.mk_eq_zero, hfour]

/-- The explicit triangle inequality violation excludes even a seminorm.
Math Workspace anchor: h-ad4a4f3c84f2debd -/
theorem absoluteIntervalGauge_not_seminorm :
    ¬ ∃ N : Seminorm ℝ MinkowskiPlane, ∀ v, absoluteIntervalGauge v = N v := by
  rintro ⟨N, hN⟩
  obtain ⟨_, _, _, _, _, _, _, hstrict⟩ := absoluteIntervalGauge_violations
  have htri := map_add_le_add N ((1, 1) : MinkowskiPlane) ((1, -1) : MinkowskiPlane)
  rw [← hN, ← hN, ← hN] at htri
  exact hstrict.not_ge htri

/-- The same two events keep their signed interval and change their Euclidean separation.
Math Workspace anchor: h-6947a04e36dcdb67 -/
theorem boost_log_two_interval_example :
    let P : MinkowskiPlane := (1, -1)
    let Q : MinkowskiPlane := (4, 0)
    let L := boost (Real.log 2)
    boostMatrix (Real.log 2) = !![5/4, 3/4; 3/4, 5/4] ∧
    L P = (1/2, -1/2) ∧ L Q = (5, 3) ∧
    Q - P = (3, 1) ∧ L Q - L P = (9/2, 7/2) ∧
    interval P Q = 8 ∧ interval (L P) (L Q) = 8 ∧
    ‖euclideanCoordinates (Q - P)‖ ^ 2 = 10 ∧
    ‖euclideanCoordinates (L Q - L P)‖ ^ 2 = 65/2 := by
  intro P Q L
  have he : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hn : Real.exp (-Real.log 2) = 1/2 := by rw [Real.exp_neg, he]; norm_num
  have hc : Real.cosh (Real.log 2) = 5/4 := by rw [Real.cosh_eq, he, hn]; norm_num
  have hs : Real.sinh (Real.log 2) = 3/4 := by rw [Real.sinh_eq, he, hn]; norm_num
  have hP : L P = (1/2, -1/2) := by
    change boost (Real.log 2) P = _
    rw [boost_apply, hc, hs]
    norm_num [P]
  have hQ : L Q = (5, 3) := by
    change boost (Real.log 2) Q = _
    rw [boost_apply, hc, hs]
    norm_num [Q]
  refine ⟨rational_boost_composition.1.symm, hP, hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [P, Q, hP, hQ, interval, quadraticForm_apply,
      euclideanCoordinates_norm_sq, Prod.mk_sub_mk]

end

end MathLibrary.MathematicalRelativity
