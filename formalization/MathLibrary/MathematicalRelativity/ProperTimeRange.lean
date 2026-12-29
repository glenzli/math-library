import MathLibrary.MathematicalRelativity.MaximalProperTime
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # Realizing every admissible proper time between two events -/

namespace MathLibrary.MathematicalRelativity

open Set
open scoped Interval

noncomputable section

/-- Starting at `A`, move with spatial slope `r` for elapsed time `d`, then with slope `-r`.
Math Workspace anchor: h-d4f291993106230b -/
def oppositeVelocityPath (A : MinkowskiPlane) (r d s : ℝ) : MinkowskiPlane :=
  (A.1 + s, A.2 + r * (d - |s - d|))

private theorem oppositeVelocityPath_left {A : MinkowskiPlane} {r d : ℝ} :
    EqOn (oppositeVelocityPath A r d) (fun s => (A.1 + s, A.2 + r * s)) (Icc 0 d) := by
  intro s hs
  refine Prod.ext rfl ?_
  change A.2 + r * (d - |s - d|) = A.2 + r * s
  rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
  ring

private theorem oppositeVelocityPath_right {A : MinkowskiPlane} {r d T : ℝ} :
    EqOn (oppositeVelocityPath A r d)
      (fun s => (A.1 + s, (A.2 + 2 * r * d) + (-r) * s)) (Icc d T) := by
  intro s hs
  refine Prod.ext rfl ?_
  change A.2 + r * (d - |s - d|) = (A.2 + 2 * r * d) + (-r) * s
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
  ring

private theorem affine_piece_derivWithin {γ : ℝ → MinkowskiPlane} {l u t₀ x₀ k : ℝ}
    (hlu : l < u) (heq : EqOn γ (fun s => (t₀ + s, x₀ + k * s)) (Icc l u))
    {s : ℝ} (hs : s ∈ Icc l u) : derivWithin γ (Icc l u) s = (1, k) := by
  rw [derivWithin_congr heq (heq hs)]
  have hd : HasDerivAt (fun t => ((t₀ + t, x₀ + k * t) : MinkowskiPlane)) (1, k) s := by
    simpa using ((hasDerivAt_id s).const_add t₀).prodMk
      (((hasDerivAt_id s).const_mul k).const_add x₀)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlu s hs)

private def oppositeVelocityPartition {A : MinkowskiPlane} {r d T : ℝ}
    (hd : 0 < d) (hdT : d < T) (hr : 0 < r) (hr₁ : r < 1) :
    TimelikePartition (oppositeVelocityPath A r d) 0 T where
  size := 2
  point i := if i = 0 then 0 else if i = 1 then d else T
  first := rfl
  last := rfl
  ordered i hi := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact hd
    · exact hdT
  smooth i hi := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact (show ContDiffOn ℝ 1 (fun s : ℝ => ((A.1 + s, A.2 + r * s) : MinkowskiPlane))
        (Icc 0 d) by fun_prop).congr oppositeVelocityPath_left
    · exact (show ContDiffOn ℝ 1
        (fun s : ℝ => ((A.1 + s, (A.2 + 2 * r * d) + (-r) * s) : MinkowskiPlane))
        (Icc d T) by fun_prop).congr oppositeVelocityPath_right
  future i hi s hs := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · change s ∈ Ioo 0 d at hs
      change IsFutureTimelike (derivWithin (oppositeVelocityPath A r d) (Icc 0 d) s)
      rw [affine_piece_derivWithin hd oppositeVelocityPath_left (Ioo_subset_Icc_self hs)]
      simpa [IsFutureTimelike, abs_of_pos hr] using hr₁
    · change s ∈ Ioo d T at hs
      change IsFutureTimelike (derivWithin (oppositeVelocityPath A r d) (Icc d T) s)
      rw [affine_piece_derivWithin hdT oppositeVelocityPath_right (Ioo_subset_Icc_self hs)]
      simpa [IsFutureTimelike, abs_of_pos hr] using hr₁

private theorem integral_affine_piece {γ : ℝ → MinkowskiPlane} {l u t₀ x₀ k : ℝ}
    (hlu : l < u) (heq : EqOn γ (fun s => (t₀ + s, x₀ + k * s)) (Icc l u)) :
    properTimeOnPiece γ l u = (u - l) * Real.sqrt (1 - k ^ 2) := by
  calc
    properTimeOnPiece γ l u = ∫ _ in l..u, Real.sqrt (1 - k ^ 2) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hlu.le] at hs
      change properTimeDensity (derivWithin γ (Icc l u) s) = _
      rw [affine_piece_derivWithin hlu heq hs]
      simp [properTimeDensity, quadraticForm_apply]
    _ = _ := by simp

/-- The two nontrivial future-timelike pieces realize the stated endpoint and proper time.
Math Workspace anchor: h-d4f291993106230b -/
theorem oppositeVelocityPath_properTime {A : MinkowskiPlane} {r d T : ℝ}
    (hd : 0 < d) (hdT : d < T) (hr : 0 < r) (hr₁ : r < 1) :
    let γ := oppositeVelocityPath A r d
    IsPiecewiseFutureTimelike γ 0 T ∧ γ 0 = A ∧
      γ T = (A.1 + T, A.2 + r * (2 * d - T)) ∧
      properTime γ 0 T = T * Real.sqrt (1 - r ^ 2) := by
  dsimp only
  have hC : Continuous (oppositeVelocityPath A r d) := by
    unfold oppositeVelocityPath
    fun_prop
  let p := oppositeVelocityPartition (A := A) hd hdT hr hr₁
  refine ⟨⟨hd.trans hdT, hC.continuousOn, ⟨p⟩⟩, ?_, ?_, ?_⟩
  · simpa using oppositeVelocityPath_left (A := A) (r := r) (d := d)
      (show (0 : ℝ) ∈ Icc 0 d from ⟨le_rfl, hd.le⟩)
  · refine Prod.ext rfl ?_
    change A.2 + r * (d - |T - d|) = A.2 + r * (2 * d - T)
    rw [abs_of_nonneg (sub_nonneg.mpr hdT.le)]
    ring
  · have hp := properTime_eq_partition_sum p
    change properTime (oppositeVelocityPath A r d) 0 T =
      ∑ i ∈ Finset.range 2, properTimeOnPiece (oppositeVelocityPath A r d)
        (p.point i) (p.point (i + 1)) at hp
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hp
    change properTime (oppositeVelocityPath A r d) 0 T =
      properTimeOnPiece (oppositeVelocityPath A r d) 0 d +
        properTimeOnPiece (oppositeVelocityPath A r d) d T at hp
    rw [hp, integral_affine_piece hd oppositeVelocityPath_left,
      integral_affine_piece hdT oppositeVelocityPath_right, neg_sq]
    ring

/-- Proper times of all admissible curves with precisely these endpoint events.
Math Workspace anchor: h-d4f291993106230b -/
def attainableProperTimes (A B : MinkowskiPlane) : Set ℝ :=
  {η | ∃ (a b : ℝ) (γ : ℝ → MinkowskiPlane),
    IsPiecewiseFutureTimelike γ a b ∧ γ a = A ∧ γ b = B ∧ properTime γ a b = η}

private theorem endpoint_properTime_sq_pos {T Y : ℝ} (h : |Y| < T) : 0 < T ^ 2 - Y ^ 2 := by
  have hT := (abs_nonneg Y).trans_lt h
  have hsq := (sq_lt_sq₀ (abs_nonneg Y) hT.le).2 h
  rw [sq_abs] at hsq
  exact sub_pos.mpr hsq

/-- Every proper time in the open-left, closed-right interval is realized, and these are all.
Math Workspace anchor: h-d4f291993106230b -/
theorem attainableProperTimes_eq_Ioc {A B : MinkowskiPlane}
    (hAB : |B.2 - A.2| < B.1 - A.1) :
    attainableProperTimes A B =
      Ioc 0 (Real.sqrt ((B.1 - A.1) ^ 2 - (B.2 - A.2) ^ 2)) := by
  ext η
  constructor
  · rintro ⟨a, b, γ, hγ, hA, hB, rfl⟩
    exact ⟨properTime_pos hγ, (straight_properTime_maximum hγ hA hB hAB).1⟩
  · let T := B.1 - A.1
    let Y := B.2 - A.2
    change η ∈ Ioc 0 (Real.sqrt (T ^ 2 - Y ^ 2)) → _
    change |Y| < T at hAB
    intro hη
    rcases hη.2.eq_or_lt with hmax | hsmall
    · obtain ⟨hA, hB, hγ, hτ⟩ := straightTimeSegment_attains
        (a := 0) (b := 1) (by norm_num) hAB
      exact ⟨0, 1, straightTimeSegment A B 0 1, hγ, hA, hB, hτ.trans hmax.symm⟩
    · have hT : 0 < T := (abs_nonneg Y).trans_lt hAB
      have hρ : 0 < η / T := div_pos hη.1 hT
      have hM := endpoint_properTime_sq_pos hAB
      have hηsq : η ^ 2 < T ^ 2 - Y ^ 2 := by
        have h := (sq_lt_sq₀ hη.1.le (Real.sqrt_nonneg _)).2 hsmall
        rwa [Real.sq_sqrt hM.le] at h
      have hratio : (η / T) ^ 2 < 1 := by
        rw [div_pow, div_lt_iff₀ (show 0 < T ^ 2 by positivity), one_mul]
        linarith [sq_nonneg Y]
      let r := Real.sqrt (1 - (η / T) ^ 2)
      have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hratio)
      have hrsq : r ^ 2 = 1 - (η / T) ^ 2 := Real.sq_sqrt (sub_pos.mpr hratio).le
      have hr₁ : r < 1 := by
        apply (sq_lt_sq₀ hr.le (by norm_num)).1
        rw [hrsq]
        nlinarith [sq_pos_of_pos hρ]
      have hrTsq : (r * T) ^ 2 = T ^ 2 - η ^ 2 := by
        rw [mul_pow, hrsq]
        field_simp [hT.ne']
      have hwidth : |Y| < r * T := by
        apply (sq_lt_sq₀ (abs_nonneg Y) (mul_nonneg hr.le hT.le)).1
        rw [sq_abs, hrTsq]
        linarith
      have hUpper : Y / r < T := (div_lt_iff₀ hr).2
        (by simpa only [mul_comm T r] using (le_abs_self Y).trans_lt hwidth)
      have hLower : -T < Y / r := (lt_div_iff₀ hr).2 (by
        rw [neg_mul, mul_comm T r]
        exact (neg_lt_neg hwidth).trans_le (neg_abs_le Y))
      let d := (T + Y / r) / 2
      have hd : 0 < d := by dsimp [d]; linarith
      have hdT : d < T := by dsimp [d]; linarith
      obtain ⟨hγ, hA, hB, hτ⟩ := oppositeVelocityPath_properTime (A := A) hd hdT hr hr₁
      have hspatial : r * (2 * d - T) = Y := by
        dsimp [d]
        field_simp [hr.ne']
        ring
      have htime : T * Real.sqrt (1 - r ^ 2) = η := by
        rw [hrsq, sub_sub_cancel, Real.sqrt_sq hρ.le]
        field_simp [hT.ne']
      refine ⟨0, T, oppositeVelocityPath A r d, hγ, hA, ?_, hτ.trans htime⟩
      rw [hB, hspatial]
      exact Prod.ext (by dsimp [T]; ring) (by dsimp [Y]; ring)

/-- The straight-path value is greatest. Zero is the infimum, and there is no least value.
Math Workspace anchor: h-d4f291993106230b -/
theorem attainableProperTimes_extrema {A B : MinkowskiPlane}
    (hAB : |B.2 - A.2| < B.1 - A.1) :
    IsGreatest (attainableProperTimes A B) (Real.sqrt ((B.1 - A.1) ^ 2 - (B.2 - A.2) ^ 2)) ∧
    IsGLB (attainableProperTimes A B) 0 ∧
    ¬ ∃ η, IsLeast (attainableProperTimes A B) η := by
  rw [attainableProperTimes_eq_Ioc hAB]
  have hpos := Real.sqrt_pos.2 (endpoint_properTime_sq_pos hAB)
  refine ⟨isGreatest_Ioc hpos, isGLB_Ioc hpos, ?_⟩
  rintro ⟨η, hη⟩
  have hηpos := hη.1.1
  have hshort : η / 2 ∈ Ioc 0 (Real.sqrt ((B.1 - A.1) ^ 2 - (B.2 - A.2) ^ 2)) :=
    ⟨by linarith, (by linarith : η / 2 ≤ η).trans hη.1.2⟩
  have := hη.2 hshort
  linarith

end

end MathLibrary.MathematicalRelativity
