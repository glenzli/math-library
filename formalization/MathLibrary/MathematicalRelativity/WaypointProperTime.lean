import MathLibrary.MathematicalRelativity.MaximalProperTime
import MathLibrary.MathematicalRelativity.ProperTimeRestriction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp

/-! # Maximizing the proper time while passing through a prescribed event -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

private theorem sqrt_eight : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (sq_nonneg (2 : ℝ)),
    Real.sqrt_sq (by norm_num)]

/-- A curve passing through the waypoint has a unique passage parameter.
Its proper time is bounded by the sum of the two segment maxima, with precisely their equality cases.
Math Workspace anchor: h-f2f8b44535258879 -/
theorem waypoint_properTime_maximum {γ : ℝ → MinkowskiPlane} {a b s : ℝ}
    (hγ : IsPiecewiseFutureTimelike γ a b)
    (hA : γ a = (0, 0)) (hP : γ s = (2, 1)) (hB : γ b = (5, 0)) (hs : s ∈ Icc a b) :
    (∃! u ∈ Icc a b, γ u = (2, 1)) ∧
    properTime γ a b ≤ Real.sqrt 3 + 2 * Real.sqrt 2 ∧
    (properTime γ a b = Real.sqrt 3 + 2 * Real.sqrt 2 ↔
      (∀ t ∈ Icc a s, (γ t).2 = (γ t).1 / 2) ∧
      (∀ t ∈ Icc s b, (γ t).2 = (5 - (γ t).1) / 3)) := by
  have hs' : s ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · intro he
      have hp := hP
      rw [← he, hA] at hp
      norm_num at hp
    · intro he
      have hp := hP
      rw [he, hB] at hp
      norm_num at hp
  obtain ⟨hl, hr, hadd⟩ := properTime_split hγ hs'
  have hleft := straight_properTime_maximum hl hA hP (by norm_num)
  have hright := straight_properTime_maximum hr hP hB (by norm_num)
  have hlb : properTime γ a s ≤ Real.sqrt 3 := by
    have h := hleft.1
    norm_num at h
    exact h
  have hrb : properTime γ s b ≤ 2 * Real.sqrt 2 := by
    have h := hright.1
    norm_num at h
    rwa [sqrt_eight] at h
  have hl_eq : properTime γ a s = Real.sqrt 3 ↔
      ∀ t ∈ Icc a s, (γ t).2 = (γ t).1 / 2 := by
    have h := hleft.2
    norm_num at h
    simpa only [one_div_mul_eq_div, mem_Icc, and_imp] using h
  have hr_eq : properTime γ s b = 2 * Real.sqrt 2 ↔
      ∀ t ∈ Icc s b, (γ t).2 = (5 - (γ t).1) / 3 := by
    have h := hright.2
    norm_num at h
    rw [sqrt_eight] at h
    rw [h]
    constructor
    · intro hh t ht
      linarith [hh t ht.1 ht.2]
    · intro hh t hlo hhi
      linarith [hh t ⟨hlo, hhi⟩]
  refine ⟨⟨s, ⟨hs, hP⟩, ?_⟩, ?_, ?_⟩
  · intro u hu
    apply (coordinateTime_strictMonoOn hγ).injOn hu.1 hs
    exact congrArg Prod.fst (hu.2.trans hP.symm)
  · rw [hadd]
    exact add_le_add hlb hrb
  · constructor
    · intro he
      exact ⟨hl_eq.1 (by linarith), hr_eq.1 (by linarith)⟩
    · rintro ⟨he₁, he₂⟩
      rw [hadd, hl_eq.2 he₁, hr_eq.2 he₂]

/-- The two straight pieces in coordinate time meet at `(2,1)`.
Math Workspace anchor: h-f2f8b44535258879 -/
def waypointTimePath (s : ℝ) : MinkowskiPlane :=
  (s, min (s / 2) ((5 - s) / 3))

private theorem waypointTimePath_left :
    EqOn waypointTimePath (fun s => (s, s / 2)) (Icc 0 2) := by
  intro s hs
  exact Prod.ext rfl (min_eq_left (by linarith [hs.2]))

private theorem waypointTimePath_right :
    EqOn waypointTimePath (fun s => (s, (5 - s) / 3)) (Icc 2 5) := by
  intro s hs
  exact Prod.ext rfl (min_eq_right (by linarith [hs.1]))

private theorem waypointTimePath_deriv_left {s : ℝ} (hs : s ∈ Icc 0 2) :
    derivWithin waypointTimePath (Icc 0 2) s = (1, 1/2) := by
  rw [derivWithin_congr waypointTimePath_left (waypointTimePath_left hs)]
  have hd : HasDerivAt (fun t : ℝ => (t, t / 2)) (1, 1/2) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_id s).div_const 2)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)

private theorem waypointTimePath_deriv_right {s : ℝ} (hs : s ∈ Icc 2 5) :
    derivWithin waypointTimePath (Icc 2 5) s = (1, -(1/3)) := by
  rw [derivWithin_congr waypointTimePath_right (waypointTimePath_right hs)]
  have hd : HasDerivAt (fun t : ℝ => (t, (5 - t) / 3)) (1, -(1/3)) s := by
    convert (hasDerivAt_id s).prodMk
      (((hasDerivAt_const s (5 : ℝ)).sub (hasDerivAt_id s)).div_const 3) using 1
    norm_num
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)

private def waypointTimePartition : TimelikePartition waypointTimePath 0 5 where
  size := 2
  point i := if i = 0 then 0 else if i = 1 then 2 else 5
  first := rfl
  last := rfl
  ordered i hi := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl <;> norm_num
  smooth i hi := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact (show ContDiffOn ℝ 1 (fun t : ℝ => ((t, t / 2) : MinkowskiPlane))
        (Icc 0 2) by fun_prop).congr waypointTimePath_left
    · exact (show ContDiffOn ℝ 1 (fun t : ℝ => ((t, (5 - t) / 3) : MinkowskiPlane))
        (Icc 2 5) by fun_prop).congr waypointTimePath_right
  future i hi s hs := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · change s ∈ Ioo 0 2 at hs
      change IsFutureTimelike (derivWithin waypointTimePath (Icc 0 2) s)
      rw [waypointTimePath_deriv_left (Ioo_subset_Icc_self hs)]
      norm_num [IsFutureTimelike]
    · change s ∈ Ioo 2 5 at hs
      change IsFutureTimelike (derivWithin waypointTimePath (Icc 2 5) s)
      rw [waypointTimePath_deriv_right (Ioo_subset_Icc_self hs)]
      norm_num [IsFutureTimelike]

/-- The actual two-piece path attains the bound and passes through the required event.
Math Workspace anchor: h-f2f8b44535258879 -/
theorem waypointTimePath_attains :
    IsPiecewiseFutureTimelike waypointTimePath 0 5 ∧
    waypointTimePath 0 = (0, 0) ∧ waypointTimePath 2 = (2, 1) ∧ waypointTimePath 5 = (5, 0) ∧
    properTime waypointTimePath 0 5 = Real.sqrt 3 + 2 * Real.sqrt 2 := by
  have hC : Continuous waypointTimePath := by
    unfold waypointTimePath
    fun_prop
  have hγ : IsPiecewiseFutureTimelike waypointTimePath 0 5 :=
    ⟨by norm_num, hC.continuousOn, ⟨waypointTimePartition⟩⟩
  have hA : waypointTimePath 0 = (0, 0) := by norm_num [waypointTimePath, min_def]
  have hP : waypointTimePath 2 = (2, 1) := by norm_num [waypointTimePath]
  have hB : waypointTimePath 5 = (5, 0) := by norm_num [waypointTimePath, min_def]
  have h := waypoint_properTime_maximum hγ hA hP hB (by norm_num [mem_Icc])
  refine ⟨hγ, hA, hP, hB, h.2.2.2 ⟨?_, ?_⟩⟩
  · intro t ht
    rw [waypointTimePath_left ht]
  · intro t ht
    rw [waypointTimePath_right ht]

/-- The unrestricted maximum between the same endpoint events is five, and it is larger.
Math Workspace anchor: h-f2f8b44535258879 -/
theorem waypoint_unrestricted_comparison :
    Real.sqrt 3 + 2 * Real.sqrt 2 < (5 : ℝ) ∧
    properTime (straightTimeSegment (0, 0) (5, 0) 0 5) 0 5 = 5 ∧
    (∀ {γ : ℝ → MinkowskiPlane} {a b : ℝ}, IsPiecewiseFutureTimelike γ a b →
      γ a = (0, 0) → γ b = (5, 0) → properTime γ a b ≤ 5) := by
  have h₃ : Real.sqrt 3 < 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h₂ : Real.sqrt 2 < 3 / 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hroot : Real.sqrt ((5 : ℝ) ^ 2) = 5 := Real.sqrt_sq (by norm_num)
  refine ⟨by linarith, ?_, ?_⟩
  · have h := (straightTimeSegment_attains (A := (0, 0)) (B := (5, 0))
      (a := 0) (b := 5) (by norm_num) (by norm_num)).2.2.2
    simpa only [sub_zero, zero_pow two_ne_zero, hroot] using h
  · intro γ a b hγ hA hB
    have h := (straight_properTime_maximum hγ hA hB (by norm_num)).1
    simpa only [sub_zero, zero_pow two_ne_zero, hroot] using h

end

end MathLibrary.MathematicalRelativity
