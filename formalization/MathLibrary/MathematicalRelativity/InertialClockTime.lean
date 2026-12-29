import MathLibrary.MathematicalRelativity.RodLength
import MathLibrary.MathematicalRelativity.MaximalProperTime
import Mathlib.Tactic.FieldSimp

/-! # Proper time of an inertial clock and the events selected for a length measurement -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

private theorem clockFactor_pos {β : ℝ} (hβ : |β| < 1) : 0 < velocityFactor β := by
  have h := (rapidity_velocity_formula (c := 1) (v := β) (by norm_num) hβ).2.2.2.1
  simp only [div_one] at h
  rw [h]
  exact Real.cosh_pos _

private theorem clockFactor_gt_one {β : ℝ} (hβ : |β| < 1) (hβ₀ : β ≠ 0) :
    1 < velocityFactor β := by
  have h : β ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  have hr : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.2 (by linarith)
  exact (one_lt_inv₀ hr).2 ((Real.sqrt_lt' (by norm_num)).2 (by
    nlinarith [sq_pos_of_ne_zero hβ₀]))

private theorem velocity_factor_cancel {β : ℝ} (hβ : |β| < 1) :
    velocityFactor β * (1 - β ^ 2) = 1 / velocityFactor β := by
  let G := velocityFactor β
  have hG : 0 < G := clockFactor_pos hβ
  have h := (velocityMap_preserves β hβ).1 (1, 0)
  simp only [quadraticForm_apply] at h
  change (G * (1 - β * 0)) ^ 2 - (G * (0 - β * 1)) ^ 2 = (1 : ℝ) ^ 2 - 0 ^ 2 at h
  apply (eq_div_iff hG.ne').2
  calc
    G * (1 - β ^ 2) * G = (G * (1 - β * 0)) ^ 2 - (G * (0 - β * 1)) ^ 2 := by ring
    _ = 1 := by simpa using h

/-- Read the rest-frame scaled time on a fixed endpoint line at a given measuring-frame time.
Math Workspace anchor: h-0fc4641a326d744a -/
theorem movingEndpointEvent_clock_coordinate {c v : ℝ} (hc : 0 < c) (hv : |v| < c)
    (a t₀ : ℝ) :
    (velocityMap (v / c) (movingEndpointEvent c v t₀ a)).1 =
      c * t₀ / velocityFactor (v / c) - (v / c) * a := by
  let β := v / c
  let G := velocityFactor β
  have hβ : |β| < 1 := (rapidity_velocity_formula hc hv).1
  have hG : 0 < G := clockFactor_pos hβ
  have he : v * t₀ = β * (c * t₀) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  change G * (c * t₀ - β * (v * t₀ + a / G)) = c * t₀ / G - β * a
  calc
    _ = (c * t₀) * (G * (1 - β ^ 2)) - β * a := by
      rw [he]
      field_simp [hG.ne']
      ring
    _ = _ := by simp only [velocity_factor_cancel hβ, div_eq_mul_inv, one_mul, G]

/-- Rest-frame time is the proper time of the actual inertial straight segment.
The measuring-frame time is multiplied by the Lorentz factor.
Math Workspace anchor: h-0fc4641a326d744a -/
theorem inertialClock_properTime {c v a : ℝ} (hc : 0 < c) (hv : |v| < c)
    {P Q : MinkowskiPlane} (hP : P ∈ movingEndpointWorldline (v / c) a)
    (hQ : Q ∈ movingEndpointWorldline (v / c) a)
    (hOrder : (velocityMap (v / c) P).1 < (velocityMap (v / c) Q).1) :
    let γ := straightTimeSegment P Q 0 1
    let τ := properTime γ 0 1 / c
    let dt := (Q.1 - P.1) / c
    let dt' := ((velocityMap (v / c) Q).1 - (velocityMap (v / c) P).1) / c
    IsPiecewiseFutureTimelike γ 0 1 ∧ τ = dt' ∧ dt = velocityFactor (v / c) * τ ∧
    (v ≠ 0 → τ < dt) ∧ (v = 0 → dt = τ) := by
  intro γ τ dt dt'
  let β := v / c
  let G := velocityFactor β
  let T := Q.1 - P.1
  let T' := (velocityMap β Q).1 - (velocityMap β P).1
  have hβ : |β| < 1 := (rapidity_velocity_formula hc hv).1
  have hG : 0 < G := clockFactor_pos hβ
  have hT' : 0 < T' := sub_pos.mpr hOrder
  have hRead (p : MinkowskiPlane) (hp : p ∈ movingEndpointWorldline β a) :
      (velocityMap β p).1 = p.1 / G - β * a := by
    have hEq : p = movingEndpointEvent c v (p.1 / c) a :=
      (movingEndpointEvent_iff hc hv a (p.1 / c) p).1 ⟨hp, (mul_div_cancel₀ _ hc.ne').symm⟩
    calc
      _ = (velocityMap β (movingEndpointEvent c v (p.1 / c) a)).1 :=
        congrArg (fun q => (velocityMap β q).1) hEq
      _ = _ := by
        rw [movingEndpointEvent_clock_coordinate hc hv, mul_div_cancel₀ _ hc.ne']
  have hReadDiff : T' = T / G := by
    change (velocityMap β Q).1 - (velocityMap β P).1 = _
    rw [hRead Q hQ, hRead P hP]
    dsimp [T]
    ring
  have hT : 0 < T := (div_pos_iff_of_pos_right hG).1 (hReadDiff ▸ hT')
  have hX : Q.2 - P.2 = β * T := by
    have hleft : G * (P.2 - β * P.1) = a := hP
    have hright : G * (Q.2 - β * Q.1) = a := hQ
    have h := mul_left_cancel₀ hG.ne' (hright.trans hleft.symm)
    rw [show T = Q.1 - P.1 from rfl, mul_sub]
    linarith
  have hFuture : |Q.2 - P.2| < Q.1 - P.1 := by
    rw [hX, abs_mul, abs_of_pos hT]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hβ hT
  obtain ⟨_, _, hPath, hIntegral⟩ := straightTimeSegment_attains
    (a := 0) (b := 1) (by norm_num) hFuture
  have hδ' : (velocityMap β Q - velocityMap β P) = (T', 0) :=
    Prod.ext rfl (sub_eq_zero.2 (hQ.trans hP.symm))
  have hquad : quadraticForm (Q - P) = T' ^ 2 := by
    calc
      _ = quadraticForm (velocityMap β (Q - P)) := ((velocityMap_preserves β hβ).1 _).symm
      _ = _ := by rw [map_sub, hδ', quadraticForm_apply]; simp
  have hτ : τ = dt' := by
    have h := hIntegral
    change properTime γ 0 1 = Real.sqrt ((Q.1 - P.1) ^ 2 - (Q.2 - P.2) ^ 2) at h
    rw [show (Q.1 - P.1) ^ 2 - (Q.2 - P.2) ^ 2 = quadraticForm (Q - P) by
        rw [quadraticForm_apply]; rfl, hquad, Real.sqrt_sq hT'.le] at h
    exact congrArg (fun x : ℝ => x / c) h
  have hdt : dt = G * τ := by
    rw [hτ]
    change T / c = G * (T' / c)
    rw [hReadDiff]
    field_simp [hc.ne', hG.ne']
  have hτpos : 0 < τ := by
    rw [hτ]
    exact div_pos hT' hc
  refine ⟨hPath, hτ, hdt, ?_, ?_⟩
  · intro hv₀
    rw [hdt]
    exact (one_mul τ).symm.trans_lt
      (mul_lt_mul_of_pos_right (clockFactor_gt_one hβ (div_ne_zero hv₀ hc.ne')) hτpos)
  · intro hv₀
    rw [hdt]
    simp [G, β, hv₀, velocityFactor]

private theorem marker_at_clock_zero {β : ℝ} (hβ : |β| < 1) (x : ℝ) (W : MinkowskiPlane) :
    W.2 = x ∧ IsSimultaneous (velocityMap β (0, 0)) (velocityMap β W) ↔ W = (β * x, x) := by
  have hzero : velocityMap β (0, 0) = (0, 0) := map_zero _
  rw [hzero]
  change (W.2 = x ∧ (0 : ℝ) = velocityFactor β * (W.1 - β * W.2)) ↔ _
  constructor
  · rintro ⟨hX, hT⟩
    have he := (mul_eq_zero.mp hT.symm).resolve_left (clockFactor_pos hβ).ne'
    exact Prod.ext ((sub_eq_zero.mp he).trans (congrArg (β * ·) hX)) hX
  · rintro rfl
    exact ⟨rfl, by rw [sub_self, mul_zero]⟩

private theorem marker_image_at_clock_zero {β : ℝ} (hβ : |β| < 1) (x : ℝ) (W : MinkowskiPlane) :
    W ∈ velocityMap β '' {U : MinkowskiPlane | U.2 = x} ∧ W.1 = 0 ↔ W = velocityMap β (β * x, x) := by
  have hzero : velocityMap β (0, 0) = (0, 0) := map_zero _
  constructor
  · rintro ⟨⟨U, hx, rfl⟩, ht⟩
    have hs : IsSimultaneous (velocityMap β (0, 0)) (velocityMap β U) := by
      rw [hzero]
      exact ht.symm
    exact congrArg (velocityMap β) ((marker_at_clock_zero hβ x U).mp ⟨hx, hs⟩)
  · rintro rfl
    have hs := ((marker_at_clock_zero hβ x (β * x, x)).mpr rfl).2
    rw [hzero] at hs
    exact ⟨⟨(β * x, x), rfl, rfl⟩, (show (0 : ℝ) = (velocityMap β (β * x, x)).1 from hs).symm⟩

/-- The clock's two crossings give an elapsed time. The simultaneous marker events are a
different pair and give a positive spatial length in the clock frame.
Math Workspace anchor: h-389953fb28e60bed -/
theorem inertial_clock_at_two_markers {c v D : ℝ} (hc : 0 < c) (hv₀ : 0 < v) (hvc : v < c)
    (hD : 0 < D) :
    let β := v / c
    let G := velocityFactor β
    let P : MinkowskiPlane := (0, 0)
    let Q : MinkowskiPlane := (c * (D / v), D)
    let R : MinkowskiPlane := (β * D, D)
    (∀ W : MinkowskiPlane, W ∈ movingEndpointWorldline β 0 ∧ W.2 = D ↔ W = Q) ∧
    (∀ W : MinkowskiPlane, W.2 = D ∧ IsSimultaneous (velocityMap β P) (velocityMap β W) ↔ W = R) ∧
    (Q.1 - P.1) / c = D / v ∧
    properTime (straightTimeSegment P Q 0 1) 0 1 / c = D / (G * v) ∧
    R.1 / c = v * D / c ^ 2 ∧ R.1 < Q.1 ∧
    (velocityMap β R).2 = D / G ∧ (velocityMap β Q).2 - (velocityMap β P).2 = 0 ∧
    LengthAt (velocityMap β '' {U : MinkowskiPlane | U.2 = 0})
      (velocityMap β '' {U : MinkowskiPlane | U.2 = D}) 0 (D / G) ∧ 0 < D / G := by
  intro β G P Q R
  have hv : |v| < c := by rwa [abs_of_pos hv₀]
  have hβ : |β| < 1 := (rapidity_velocity_formula hc hv).1
  have hβpos : 0 < β := div_pos hv₀ hc
  have hβsq : β ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  have hG : 0 < G := clockFactor_pos hβ
  have hzero : velocityMap β P = (0, 0) := map_zero _
  have hQTime : β * Q.1 = D := by
    change v / c * (c * (D / v)) = D
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_div_cancel₀ _ hv₀.ne']
  have hQspec (W : MinkowskiPlane) : W ∈ movingEndpointWorldline β 0 ∧ W.2 = D ↔ W = Q := by
    constructor
    · rintro ⟨hzeroSpace, hX⟩
      change G * (W.2 - β * W.1) = 0 at hzeroSpace
      have h := sub_eq_zero.mp ((mul_eq_zero.mp hzeroSpace).resolve_left hG.ne')
      have hT : W.1 = Q.1 := mul_left_cancel₀ hβpos.ne' (h.symm.trans (hX.trans hQTime.symm))
      exact Prod.ext hT hX
    · rintro rfl
      refine ⟨?_, rfl⟩
      change G * (D - β * Q.1) = 0
      rw [hQTime, sub_self, mul_zero]
  have hQmem := ((hQspec Q).mpr rfl).1
  have hPmem : P ∈ movingEndpointWorldline β 0 :=
    congrArg Prod.snd hzero
  have hQread : (velocityMap β Q).1 = Q.1 / G := by
    change G * (Q.1 - β * D) = _
    calc
      _ = Q.1 * (G * (1 - β ^ 2)) := by rw [← hQTime]; ring
      _ = _ := by simp only [velocity_factor_cancel hβ, div_eq_mul_inv, one_mul, G]
  have hClock := inertialClock_properTime hc hv hPmem hQmem (by
    rw [hzero, hQread]
    exact div_pos (mul_pos hc (div_pos hD hv₀)) hG)
  have hdt : (Q.1 - P.1) / c = D / v := by
    change (c * (D / v) - 0) / c = _
    rw [sub_zero, mul_div_cancel_left₀ _ hc.ne']
  have hτ : properTime (straightTimeSegment P Q 0 1) 0 1 / c = D / (G * v) := by
    have h := hClock.2.2.1
    change (Q.1 - P.1) / c = G * (properTime (straightTimeSegment P Q 0 1) 0 1 / c) at h
    rw [hdt] at h
    calc
      _ = (D / v) / G := (eq_div_iff hG.ne').2 ((mul_comm _ G).trans h.symm)
      _ = _ := by
        field_simp [hG.ne', hv₀.ne']
  have hRSpace : (velocityMap β R).2 = D / G := by
    change G * (D - β * (β * D)) = _
    calc
      _ = D * (G * (1 - β ^ 2)) := by ring
      _ = _ := by simp only [velocity_factor_cancel hβ, div_eq_mul_inv, one_mul, G]
  have hRBefore : R.1 < Q.1 := by
    apply (mul_lt_mul_iff_right₀ hβpos).mp
    calc
      β * R.1 = β ^ 2 * D := by dsimp [R]; ring
      _ < D := by
        simpa using mul_lt_mul_of_pos_right hβsq hD
      _ = β * Q.1 := hQTime.symm
  have hlength : LengthAt (velocityMap β '' {U : MinkowskiPlane | U.2 = 0})
      (velocityMap β '' {U : MinkowskiPlane | U.2 = D}) 0 (D / G) := by
    refine ⟨velocityMap β P, velocityMap β R, ?_, marker_image_at_clock_zero hβ D, ?_⟩
    · intro W
      simpa only [P, mul_zero] using marker_image_at_clock_zero hβ 0 W
    · rw [hzero, hRSpace]
      change D / G = |D / G - 0|
      rw [sub_zero, abs_of_pos (div_pos hD hG)]
  refine ⟨hQspec, marker_at_clock_zero hβ D, hdt, hτ, ?_, hRBefore, hRSpace, ?_, hlength,
    div_pos hD hG⟩
  · change v / c * D / c = v * D / c ^ 2
    field_simp [hc.ne']
  · rw [hzero]
    change (velocityMap β Q).2 - 0 = 0
    rw [sub_zero]
    exact hQmem

end

end MathLibrary.MathematicalRelativity
