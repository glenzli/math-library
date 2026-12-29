import MathLibrary.MathematicalRelativity.InertialClockTime
import Mathlib.Tactic.FieldSimp

/-! # Simultaneous measurements from finite endpoint records -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

/-- The endpoint events retained within the specified rest-frame clock interval.
Math Workspace anchor: h-d2a6fc4da9f92cba -/
def recordedEndpointWorldline (c v a T : ℝ) : Set MinkowskiPlane :=
  {P | P ∈ movingEndpointWorldline (v / c) a ∧
    (velocityMap (v / c) P).1 / c ∈ Icc 0 T}

/-- The available event at a specified measuring-frame time is unique when the time lies
in the transformed record window.
Math Workspace anchor: h-d2a6fc4da9f92cba -/
theorem recordedEndpoint_event_iff {c v : ℝ} (hc : 0 < c) (hv : |v| < c)
    (a T t : ℝ) (P : MinkowskiPlane) :
    let G := velocityFactor (v / c)
    let δ := v * a / c ^ 2
    P ∈ recordedEndpointWorldline c v a T ∧ P.1 = c * t ↔
      P = movingEndpointEvent c v t a ∧ t ∈ Icc (G * δ) (G * (T + δ)) := by
  intro G δ
  have hG : 0 < G := by
    dsimp [G]
    rw [(rapidity_velocity_formula hc hv).2.2.2.1]
    exact Real.cosh_pos _
  have hRead : (velocityMap (v / c) (movingEndpointEvent c v t a)).1 / c = t / G - δ := by
    rw [movingEndpointEvent_clock_coordinate hc hv]
    change (c * t / G - (v / c) * a) / c = t / G - v * a / c ^ 2
    field_simp [hc.ne', hG.ne']
  have hWindow : t / G - δ ∈ Icc 0 T ↔ t ∈ Icc (G * δ) (G * (T + δ)) := by
    simp only [mem_Icc, le_sub_iff_add_le, zero_add, sub_le_iff_le_add,
      le_div_iff₀' hG, div_le_iff₀' hG]
  constructor
  · rintro ⟨⟨hline, hrecord⟩, htime⟩
    have he := (movingEndpointEvent_iff hc hv a t P).mp ⟨hline, htime⟩
    rw [he, hRead] at hrecord
    exact ⟨he, hWindow.mp hrecord⟩
  · rintro ⟨rfl, ht⟩
    have hline := (movingEndpointEvent_iff hc hv a t (movingEndpointEvent c v t a)).mpr rfl
    refine ⟨⟨hline.1, ?_⟩, hline.2⟩
    rw [hRead]
    exact hWindow.mpr ht

/-- Measuring times for which the two finite records determine a length.
Math Workspace anchor: h-d2a6fc4da9f92cba -/
def pairedRecordTimes (c v L₀ T : ℝ) : Set ℝ :=
  {t | ∃ L, LengthAt (recordedEndpointWorldline c v 0 T)
    (recordedEndpointWorldline c v L₀ T) (c * t) L}

/-- The exact set of paired record times, including empty and singleton windows, and
the uniquely determined positive length at each available time.
Math Workspace anchor: h-d2a6fc4da9f92cba -/
theorem pairedRecordTimes_classification {c v L₀ T : ℝ} (hc : 0 < c) (hv : |v| < c)
    (hL₀ : 0 < L₀) (_hT : 0 ≤ T) :
    let G := velocityFactor (v / c)
    let δ := v * L₀ / c ^ 2
    let lo := G * max 0 δ
    let hi := G * (T + min 0 δ)
    let S := pairedRecordTimes c v L₀ T
    S = Icc lo hi ∧ hi - lo = G * (T - |δ|) ∧
    (S = ∅ ↔ T < |δ|) ∧
    (∀ t : ℝ, S = {t} ↔ T = |δ| ∧ t = lo) ∧
    (∀ t ∈ S, LengthAt (recordedEndpointWorldline c v 0 T)
      (recordedEndpointWorldline c v L₀ T) (c * t) (L₀ / G) ∧
      ∀ L, LengthAt (recordedEndpointWorldline c v 0 T)
        (recordedEndpointWorldline c v L₀ T) (c * t) L → L = L₀ / G) ∧ 0 < L₀ / G := by
  intro G δ lo hi S
  have hG : 0 < G := by
    dsimp [G]
    rw [(rapidity_velocity_formula hc hv).2.2.2.1]
    exact Real.cosh_pos _
  have hleft (t : ℝ) (P : MinkowskiPlane) :
      P ∈ recordedEndpointWorldline c v 0 T ∧ P.1 = c * t ↔
        P = movingEndpointEvent c v t 0 ∧ t ∈ Icc 0 (G * T) := by
    simpa only [mul_zero, zero_div, add_zero] using recordedEndpoint_event_iff hc hv 0 T t P
  have hright (t : ℝ) (P : MinkowskiPlane) :
      P ∈ recordedEndpointWorldline c v L₀ T ∧ P.1 = c * t ↔
        P = movingEndpointEvent c v t L₀ ∧ t ∈ Icc (G * δ) (G * (T + δ)) :=
    recordedEndpoint_event_iff hc hv L₀ T t P
  have hlo : max 0 (G * δ) = lo := by
    simpa only [mul_zero] using (mul_max_of_nonneg 0 δ hG.le).symm
  have hhi : min (G * T) (G * (T + δ)) = hi := by
    change min (G * T) (G * (T + δ)) = G * (T + min 0 δ)
    rcases le_total 0 δ with hd | hd
    · rw [min_eq_left hd, add_zero, min_eq_left
        (mul_le_mul_of_nonneg_left (show T ≤ T + δ by linarith) hG.le)]
    · rw [min_eq_right hd, min_eq_right
        (mul_le_mul_of_nonneg_left (show T + δ ≤ T by linarith) hG.le)]
  have hBounds (t : ℝ) : t ∈ Icc lo hi ↔ t ∈ Icc 0 (G * T) ∧ t ∈ Icc (G * δ) (G * (T + δ)) := by
    change t ∈ Icc lo hi ↔ t ∈ Icc 0 (G * T) ∩ Icc (G * δ) (G * (T + δ))
    rw [Icc_inter_Icc]
    change t ∈ Icc lo hi ↔ t ∈ Icc (max 0 (G * δ)) (min (G * T) (G * (T + δ)))
    rw [hlo, hhi]
  have hLength (t : ℝ) (ht : t ∈ Icc lo hi) :
      LengthAt (recordedEndpointWorldline c v 0 T) (recordedEndpointWorldline c v L₀ T)
        (c * t) (L₀ / G) := by
    let A := movingEndpointEvent c v t 0
    let B := movingEndpointEvent c v t L₀
    obtain ⟨hleftTime, hrightTime⟩ := (hBounds t).mp ht
    have hLengthFormula : |B.2 - A.2| = L₀ / G := by
      simpa only [sub_zero] using (moving_rod_length hc hv hL₀.le t).2.1
    refine ⟨A, B, ?_, ?_, hLengthFormula.symm⟩
    · intro W
      exact (hleft t W).trans ⟨And.left, fun he => ⟨he, hleftTime⟩⟩
    · intro W
      exact (hright t W).trans ⟨And.left, fun he => ⟨he, hrightTime⟩⟩
  have hSet : S = Icc lo hi := by
    ext t
    constructor
    · rintro ⟨L, A, B, hA, hB, _⟩
      exact (hBounds t).mpr ⟨((hleft t A).mp ((hA A).mpr rfl)).2,
        ((hright t B).mp ((hB B).mpr rfl)).2⟩
    · intro ht
      exact ⟨L₀ / G, hLength t ht⟩
  have hSpan : hi - lo = G * (T - |δ|) := by
    change G * (T + min 0 δ) - G * max 0 δ = _
    rcases le_total 0 δ with hd | hd
    · rw [abs_of_nonneg hd, min_eq_left hd, max_eq_right hd]
      ring
    · rw [abs_of_nonpos hd, min_eq_right hd, max_eq_left hd]
      ring
  have hEnds : hi = lo ↔ T = |δ| := by
    rw [← sub_eq_zero, hSpan, mul_eq_zero, or_iff_right hG.ne', sub_eq_zero]
  refine ⟨hSet, hSpan, ?_, ?_, ?_, div_pos hL₀ hG⟩
  · rw [hSet, Icc_eq_empty_iff, not_le, ← sub_neg, hSpan, mul_neg_iff]
    simp [hG, not_lt_of_ge hG.le, sub_neg]
  · intro t
    rw [hSet, Icc_eq_singleton_iff]
    exact ⟨fun ⟨hl, hu⟩ => ⟨hEnds.mp (hu.trans hl.symm), hl.symm⟩,
      fun ⟨he, ht⟩ => ⟨ht.symm, (hEnds.mpr he).trans ht.symm⟩⟩
  · intro t ht
    have h := hLength t (hSet ▸ ht)
    exact ⟨h, fun _ h' => lengthAt_unique h' h⟩

end

end MathLibrary.MathematicalRelativity
