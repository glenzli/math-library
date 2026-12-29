import MathLibrary.MathematicalRelativity.RodLength
import Mathlib.Tactic.FieldSimp

/-! # Flash events and reciprocal simultaneous sections of two rods -/

namespace MathLibrary.MathematicalRelativity

open Function Set

noncomputable section

private theorem velocity_neg_leftInverse {β : ℝ} (hβ : |β| < 1) :
    LeftInverse (velocityMap (-β)) (velocityMap β) := by
  intro P
  have hdet : IsUnit (velocityMatrix β).det := by
    rw [velocityMatrix_eq_boost_neg_artanh hβ, det_boostMatrix]
    exact isUnit_one
  have hM : velocityMatrix (-β) * velocityMatrix β = 1 := by
    rw [← velocityMatrix_inv hβ]
    exact Matrix.nonsing_inv_mul (velocityMatrix β) hdet
  have hV : ![(velocityMap (-β) (velocityMap β P)).1, (velocityMap (-β) (velocityMap β P)).2] =
      ![P.1, P.2] := by
    rw [← velocityMatrix_mulVec (-β) (velocityMap β P), ← velocityMatrix_mulVec β P,
      Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  exact Prod.ext (congrFun hV (0 : Fin 2)) (congrFun hV (1 : Fin 2))

/-- The image of a stationary endpoint line is the moving endpoint line with opposite velocity.
Math Workspace anchor: h-8ae1e4c0d49de75b -/
theorem stationaryEndpoint_image_velocityMap {β : ℝ} (hβ : |β| < 1) (a : ℝ) :
    velocityMap β '' {P : MinkowskiPlane | P.2 = a} = movingEndpointWorldline (-β) a := by
  have hnβ : |-β| < 1 := by simpa only [abs_neg] using hβ
  have hright (W : MinkowskiPlane) : velocityMap β (velocityMap (-β) W) = W := by
    simpa only [neg_neg] using velocity_neg_leftInverse hnβ W
  ext W
  constructor
  · rintro ⟨P, hP, rfl⟩
    change (velocityMap (-β) (velocityMap β P)).2 = a
    rw [velocity_neg_leftInverse hβ P]
    exact hP
  · intro hW
    exact ⟨velocityMap (-β) W, hW, hright W⟩

/-- The rest-simultaneous flashes give one event pair and the measuring-frame simultaneous
section gives another, with the stated coordinates, measurement and swept distance.
Math Workspace anchor: h-6f5681e65672e19f -/
theorem flash_events_and_rod_measurement {c : ℝ} (hc : 0 < c) :
    let β := (3 * c / 5) / c
    let A : MinkowskiPlane := (0, 0)
    let B : MinkowskiPlane := (15 / 4, 25 / 4)
    let C : MinkowskiPlane := (0, 4)
    velocityMap β A = (0, 0) ∧ (∀ W, velocityMap β W = (0, 5) ↔ W = B) ∧
    velocityMap β C = (-3, 5) ∧
    LengthAt (movingEndpointWorldline β 0) (movingEndpointWorldline β 5) 0 4 ∧
    B.2 - A.2 = 25 / 4 ∧ A.1 < B.1 ∧ IsSimultaneous A C ∧ C.1 < B.1 ∧
    (B.2 - A.2) - 4 = 9 / 4 ∧ B.2 - C.2 = β * (B.1 - C.1) := by
  intro β A B C
  let v := 3 * c / 5
  have hv : |v| < c := by
    rw [abs_of_pos (show 0 < v from by dsimp [v]; positivity)]
    dsimp [v]
    linarith
  have hβVal : β = (3 / 5 : ℝ) := by
    apply (div_eq_iff hc.ne').2
    ring
  have hβ : |β| < 1 := by rw [hβVal]; norm_num
  have hG : velocityFactor β = (5 / 4 : ℝ) := by
    rw [hβVal, velocityFactor, show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hB : velocityMap β B = (0, 5) := by
    apply Prod.ext
    · change velocityFactor β * (15 / 4 - β * (25 / 4)) = 0
      rw [hG, hβVal]
      norm_num
    · change velocityFactor β * (25 / 4 - β * (15 / 4)) = 5
      rw [hG, hβVal]
      norm_num
  have hC : velocityMap β C = (-3, 5) := by
    apply Prod.ext
    · change velocityFactor β * (0 - β * 4) = -3
      rw [hG, hβVal]
      norm_num
    · change velocityFactor β * (4 - β * 0) = 5
      rw [hG]
      norm_num
  have hAevent : movingEndpointEvent c v 0 0 = A := by
    simp [movingEndpointEvent, A]
  have hCevent : movingEndpointEvent c v 0 5 = C := by
    change (c * 0, v * 0 + 5 / velocityFactor β) = C
    rw [hG]
    norm_num [C]
  have hMeasure : LengthAt (movingEndpointWorldline β 0) (movingEndpointWorldline β 5) 0 4 := by
    refine ⟨A, C, ?_, ?_, ?_⟩
    · intro W
      simpa only [mul_zero, hAevent] using movingEndpointEvent_iff hc hv 0 0 W
    · intro W
      simpa only [mul_zero, hCevent] using movingEndpointEvent_iff hc hv 5 0 W
    · norm_num [A, C]
  refine ⟨map_zero _, ?_, hC, hMeasure, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro W
    constructor
    · intro h
      exact (velocity_neg_leftInverse hβ).injective (h.trans hB.symm)
    · rintro rfl
      exact hB
  · norm_num [A, B]
  · norm_num [A, B]
  · norm_num [B, C]
  · norm_num [A, B]
  · norm_num [B, C, hβVal]

/-- Equal positive rest lengths lead to the reciprocal comparisons on the two zero-time
sections. The right-end pair selected in the first frame fails the zero-time comparison
condition in the other frame.
Math Workspace anchor: h-8ae1e4c0d49de75b -/
theorem reciprocal_static_rod_comparisons {c v D : ℝ} (hc : 0 < c) (hv₀ : 0 < v) (hvc : v < c)
    (hD : 0 < D) :
    let β := v / c
    let G := velocityFactor β
    let fixedRight : MinkowskiPlane := (0, D)
    let trainInS := movingEndpointEvent c v 0 D
    let stationInS' := movingEndpointEvent c (-v) 0 D
    velocityMap β (0, 0) = (0, 0) ∧
    (∀ P, P ∈ movingEndpointWorldline β D ∧ P.1 = 0 ↔ P = trainInS) ∧
    (∀ P, P ∈ velocityMap β '' {W : MinkowskiPlane | W.2 = D} ∧ P.1 = 0 ↔ P = stationInS') ∧
    trainInS.2 = D / G ∧ stationInS'.2 = D / G ∧
    fixedRight.2 - trainInS.2 = D * (1 - 1 / G) ∧
    fixedRight.2 - stationInS'.2 = D * (1 - 1 / G) ∧
    0 < D * (1 - 1 / G) ∧
    ¬ IsSimultaneous (velocityMap β fixedRight) (velocityMap β trainInS) ∧
    ¬ (velocityMap β fixedRight = stationInS' ∧ velocityMap β trainInS = fixedRight) := by
  intro β G fixedRight trainInS stationInS'
  have hv : |v| < c := by rwa [abs_of_pos hv₀]
  have hvneg : |-v| < c := by simpa only [abs_neg] using hv
  have hβ : |β| < 1 := (rapidity_velocity_formula hc hv).1
  have hnβ : (-v) / c = -β := neg_div _ _
  have hGn : velocityFactor ((-v) / c) = G := by
    rw [hnβ, velocityFactor, neg_sq]
    rfl
  have hS : trainInS.2 = D / G := by simp [trainInS, movingEndpointEvent, G, β]
  have hS' : stationInS'.2 = D / G := by
    change (-v) * 0 + D / velocityFactor ((-v) / c) = _
    rw [mul_zero, zero_add, hGn]
  have h := moving_rod_length hc hv hD.le 0
  have hr : |(movingEndpointEvent c v 0 D).2 - (movingEndpointEvent c v 0 0).2| = D / G := by
    simpa only [sub_zero] using h.2.1
  have hlt : D / G < D := by
    simpa only [hr, sub_zero] using h.2.2.2.2.2.1 hv₀.ne' (by simpa only [sub_zero] using hD)
  have hGap : D - D / G = D * (1 - 1 / G) := by ring
  have hInitial : IsSimultaneous fixedRight trainInS := by
    simp [IsSimultaneous, fixedRight, trainInS, movingEndpointEvent]
  have hNot : ¬ IsSimultaneous (velocityMap β fixedRight) (velocityMap β trainInS) :=
    (initially_simultaneous_time_difference hc hv hInitial).2
      (by rw [hS]; exact hlt.ne) hv₀.ne'
  refine ⟨map_zero _, ?_, ?_, hS, hS', ?_, ?_, ?_, hNot, ?_⟩
  · intro P
    simpa only [mul_zero] using movingEndpointEvent_iff hc hv D 0 P
  · intro P
    rw [stationaryEndpoint_image_velocityMap hβ, ← hnβ]
    simpa only [mul_zero] using movingEndpointEvent_iff hc hvneg D 0 P
  · rw [hS]
    exact hGap
  · rw [hS']
    exact hGap
  · rw [← hGap]
    exact sub_pos.mpr hlt
  · rintro ⟨hR, hT⟩
    apply hNot
    rw [hR, hT]
    simp [IsSimultaneous, stationInS', fixedRight, movingEndpointEvent]

end

end MathLibrary.MathematicalRelativity
