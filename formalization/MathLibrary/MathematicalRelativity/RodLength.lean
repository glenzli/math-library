import MathLibrary.MathematicalRelativity.Simultaneity
import Mathlib.Tactic.FieldSimp

/-! # Measuring spatial length on simultaneous sections of endpoint worldlines -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

/-- A length exists at a given time when the two endpoint worldlines each meet that time
in exactly one event. The value is their spatial distance in the measuring frame.
Math Workspace anchor: h-148157163a1f652e -/
def LengthAt (left right : Set MinkowskiPlane) (T L : ℝ) : Prop :=
  ∃ A B : MinkowskiPlane,
    (∀ P : MinkowskiPlane, P ∈ left ∧ P.1 = T ↔ P = A) ∧
    (∀ P : MinkowskiPlane, P ∈ right ∧ P.1 = T ↔ P = B) ∧
    L = |B.2 - A.2|

/-- Unique endpoint intersections determine a unique length.
Math Workspace anchor: h-148157163a1f652e -/
theorem lengthAt_unique {left right : Set MinkowskiPlane} {T L L' : ℝ}
    (h : LengthAt left right T L) (h' : LengthAt left right T L') : L = L' := by
  obtain ⟨A, B, hA, hB, hL⟩ := h
  obtain ⟨A', B', hA', hB', hL'⟩ := h'
  have heA := (hA' A).mp ((hA A).mpr rfl)
  have heB := (hB' B).mp ((hB B).mpr rfl)
  rw [heA, heB] at hL
  exact hL.trans hL'.symm

/-- In the rest frame the two static endpoint lines have length `b - a` at every time.
Math Workspace anchor: h-eb052e3b64ccee09 -/
theorem static_rod_length {a b : ℝ} (hab : a ≤ b) (T : ℝ) :
    LengthAt {P | P.2 = a} {P | P.2 = b} T (b - a) := by
  refine ⟨(T, a), (T, b), ?_, ?_, (abs_of_nonneg (sub_nonneg.mpr hab)).symm⟩
  · intro P
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => by subst P; exact ⟨rfl, rfl⟩⟩
  · intro P
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => by subst P; exact ⟨rfl, rfl⟩⟩

/-- The endpoint worldline expressed in the measuring frame, with fixed rest position `a`.
Math Workspace anchor: h-eb052e3b64ccee09 -/
def movingEndpointWorldline (β a : ℝ) : Set MinkowskiPlane :=
  {P | (velocityMap β P).2 = a}

/-- The unique event at physical time `t₀` on the given moving endpoint worldline.
Math Workspace anchor: h-eb052e3b64ccee09 -/
def movingEndpointEvent (c v t₀ a : ℝ) : MinkowskiPlane :=
  (c * t₀, v * t₀ + a / velocityFactor (v / c))

private theorem movingFactor_pos {c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    0 < velocityFactor (v / c) := by
  rw [(rapidity_velocity_formula hc hv).2.2.2.1]
  exact Real.cosh_pos _

/-- The coordinate formula gives the unique intersection, also when the two worldlines coincide.
Math Workspace anchor: h-eb052e3b64ccee09 -/
theorem movingEndpointEvent_iff {c v : ℝ} (hc : 0 < c) (hv : |v| < c) (a t₀ : ℝ)
    (P : MinkowskiPlane) :
    P ∈ movingEndpointWorldline (v / c) a ∧ P.1 = c * t₀ ↔
      P = movingEndpointEvent c v t₀ a := by
  let G := velocityFactor (v / c)
  have hG : 0 < G := movingFactor_pos hc hv
  have hshift : v / c * (c * t₀) = v * t₀ := by
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  constructor
  · rintro ⟨hX, hT⟩
    change G * (P.2 - v / c * P.1) = a at hX
    rw [hT, hshift] at hX
    have h := (eq_div_iff hG.ne').2 ((mul_comm (P.2 - v * t₀) G).trans hX)
    refine Prod.ext hT ?_
    change P.2 = v * t₀ + a / G
    linarith
  · rintro rfl
    refine ⟨?_, rfl⟩
    change G * ((v * t₀ + a / G) - v / c * (c * t₀)) = a
    rw [hshift, add_sub_cancel_left]
    exact mul_div_cancel₀ _ hG.ne'

/-- The spatial contraction and the time displacement come from the same pair of events,
chosen simultaneously in the measuring frame, for every physical measuring time.
Math Workspace anchor: h-eb052e3b64ccee09 -/
theorem moving_rod_length {c v a b : ℝ} (hc : 0 < c) (hv : |v| < c) (hab : a ≤ b) (t₀ : ℝ) :
    let A := movingEndpointEvent c v t₀ a
    let B := movingEndpointEvent c v t₀ b
    let L₀ := b - a
    let L := |B.2 - A.2|
    LengthAt (movingEndpointWorldline (v / c) a) (movingEndpointWorldline (v / c) b) (c * t₀) L ∧
    L = L₀ / velocityFactor (v / c) ∧
    L = L₀ * Real.sqrt (1 - v ^ 2 / c ^ 2) ∧
    ((velocityMap (v / c) B).1 - (velocityMap (v / c) A).1) / c = -(v * L₀) / c ^ 2 ∧
    (velocityMap (v / c) B).1 - (velocityMap (v / c) A).1 = -(v / c) * L₀ ∧
    (v ≠ 0 → 0 < L₀ → L < L₀) ∧ (v = 0 ∨ L₀ = 0 → L = L₀) := by
  intro A B L₀ L
  let G := velocityFactor (v / c)
  let β := v / c
  have hG : 0 < G := movingFactor_pos hc hv
  have hL₀ : 0 ≤ L₀ := sub_nonneg.mpr hab
  have hΔ : B.2 - A.2 = L₀ / G := by
    change (v * t₀ + b / G) - (v * t₀ + a / G) = (b - a) / G
    ring
  have hL : L = L₀ / G := by
    change |B.2 - A.2| = L₀ / G
    rw [hΔ, abs_of_nonneg (div_nonneg hL₀ hG.le)]
  have hLroot : L = L₀ * Real.sqrt (1 - β ^ 2) := by
    rw [hL]
    exact div_inv_eq_mul L₀ _
  have htime := (initially_simultaneous_time_difference hc hv
    (P := A) (Q := B) (show IsSimultaneous A B from rfl)).1
  have ht : ((velocityMap β B).1 - (velocityMap β A).1) / c = -(v * L₀) / c ^ 2 := by
    rw [hΔ] at htime
    change ((velocityMap β B).1 - (velocityMap β A).1) / c =
      -G * v * (L₀ / G) / c ^ 2 at htime
    rw [htime]
    field_simp [hc.ne', hG.ne']
  have htimeScaled : (velocityMap β B).1 - (velocityMap β A).1 = -β * L₀ := by
    have h := (div_eq_iff hc.ne').mp ht
    rw [h]
    dsimp [β]
    field_simp [hc.ne']
  refine ⟨⟨A, B, movingEndpointEvent_iff hc hv a t₀, movingEndpointEvent_iff hc hv b t₀, rfl⟩,
    hL, ?_, ht, htimeScaled, ?_, ?_⟩
  · simpa only [β, div_pow] using hLroot
  · intro hv₀ hLpos
    have hβ₀ : β ≠ 0 := div_ne_zero hv₀ hc.ne'
    have hs : Real.sqrt (1 - β ^ 2) < 1 := (Real.sqrt_lt' (by norm_num)).2 (by
      nlinarith [sq_pos_of_ne_zero hβ₀])
    rw [hLroot]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hs hLpos
  · rintro (hv₀ | hL₀zero)
    · simpa [β, hv₀] using hLroot
    · rw [hLroot, hL₀zero, zero_mul]

private theorem rod_readings_iff {c L v : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hv : |v| < c)
    (a t₀ : ℝ) :
    let A := movingEndpointEvent c v t₀ a
    let B := movingEndpointEvent c v t₀ (a + L)
    (LengthAt (movingEndpointWorldline (v / c) a) (movingEndpointWorldline (v / c) (a + L))
        (c * t₀) 8 ∧
      (velocityMap (v / c) B).1 - (velocityMap (v / c) A).1 = -6) ↔
    L / velocityFactor (v / c) = 8 ∧ (v / c) * L = 6 := by
  intro A B
  have hab : a ≤ a + L := by linarith
  have h := moving_rod_length hc hv hab t₀
  have hsub : a + L - a = L := by ring
  have hdistance : |B.2 - A.2| = L / velocityFactor (v / c) := by
    simpa only [hsub] using h.2.1
  have hshift : (velocityMap (v / c) B).1 - (velocityMap (v / c) A).1 = -(v / c) * L := by
    simpa only [hsub] using h.2.2.2.2.1
  rw [hshift]
  constructor
  · rintro ⟨hEight, hSix⟩
    exact ⟨hdistance.symm.trans (lengthAt_unique h.1 hEight), by linarith⟩
  · rintro ⟨hEight, hSix⟩
    have he := hdistance.trans hEight
    have hmeasure := h.1
    change LengthAt (movingEndpointWorldline (v / c) a) (movingEndpointWorldline (v / c) (a + L))
      (c * t₀) |B.2 - A.2| at hmeasure
    exact ⟨by simpa only [he] using hmeasure, by linarith⟩

/-- The two simultaneous-in-the-measuring-frame readings determine rest length ten
and velocity three fifths of the limiting speed. Those values realize both readings.
Math Workspace anchor: h-28c76025f436f7e3 -/
theorem measured_rod_readings_iff {c : ℝ} (hc : 0 < c) (a t₀ L v : ℝ) :
    let A := movingEndpointEvent c v t₀ a
    let B := movingEndpointEvent c v t₀ (a + L)
    (0 ≤ L ∧ |v| < c ∧
      LengthAt (movingEndpointWorldline (v / c) a) (movingEndpointWorldline (v / c) (a + L))
        (c * t₀) 8 ∧
      (velocityMap (v / c) B).1 - (velocityMap (v / c) A).1 = -6) ↔
    L = 10 ∧ v = 3 * c / 5 := by
  intro A B
  constructor
  · rintro ⟨hL, hv, hEight, hSix⟩
    obtain ⟨h₈, h₆⟩ := (rod_readings_iff hc hL hv a t₀).mp ⟨hEight, hSix⟩
    have hβ := (rapidity_velocity_formula hc hv).1
    have hβsq : (v / c) ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
    have hRadicand : 0 ≤ 1 - (v / c) ^ 2 := by linarith
    have hnorm :
        (L / velocityFactor (v / c)) ^ 2 + ((v / c) * L) ^ 2 = L ^ 2 := by
      rw [velocityFactor, div_inv_eq_mul, mul_pow, Real.sq_sqrt hRadicand]
      ring
    rw [h₈, h₆] at hnorm
    have hLsq : L ^ 2 = (10 : ℝ) ^ 2 := by linarith
    have hLten : L = 10 := by
      have h := (sq_eq_sq_iff_abs_eq_abs L 10).mp hLsq
      rwa [abs_of_nonneg hL, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)] at h
    have hvRatio : v / c = 3 / 5 := by
      rw [hLten] at h₆
      linarith
    exact ⟨hLten, ((div_eq_iff hc.ne').mp hvRatio).trans (by ring)⟩
  · rintro ⟨rfl, rfl⟩
    have hL : (0 : ℝ) ≤ 10 := by norm_num
    have hv : |3 * c / 5| < c := by
      rw [abs_of_pos (show (0 : ℝ) < 3 * c / 5 by positivity)]
      linarith
    refine ⟨hL, hv, (rod_readings_iff hc hL hv a t₀).mpr ?_⟩
    have hβ : (3 * c / 5) / c = (3 / 5 : ℝ) := (div_eq_iff hc.ne').2 (by ring)
    rw [hβ]
    have hγ : velocityFactor (3 / 5) = (5 / 4 : ℝ) := by
      rw [velocityFactor, show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    norm_num [hγ]

end

end MathLibrary.MathematicalRelativity
