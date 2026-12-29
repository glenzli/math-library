import MathLibrary.MathematicalRelativity.ProperTime
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp

/-! # Direct proper-time calculations for concrete curves -/

namespace MathLibrary.MathematicalRelativity

open Set
open scoped BigOperators Interval Topology

noncomputable section

private theorem one_piece_future_timelike {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a < b) (hγ : ContDiff ℝ 1 γ)
    (hfuture : ∀ s ∈ Ioo a b, IsFutureTimelike (deriv γ s)) :
    IsPiecewiseFutureTimelike γ a b := by
  refine ⟨hab, hγ.continuous.continuousOn, ⟨{
    size := 1
    point := fun i => if i = 0 then a else b
    first := rfl
    last := rfl
    ordered := ?_
    smooth := fun _ _ => hγ.contDiffOn
    future := ?_
  }⟩⟩
  · intro i hi
    have he : i = 0 := by omega
    subst i
    simpa using hab
  · intro i hi s hs
    have he : i = 0 := by omega
    subst i
    change s ∈ Ioo a b at hs
    change IsFutureTimelike (derivWithin γ (Icc a b) s)
    have hn : Icc a b ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self
    rw [derivWithin_of_mem_nhds hn]
    exact hfuture s hs

private theorem properTimeOnPiece_of_constant_velocity {γ : ℝ → MinkowskiPlane} {a b : ℝ}
    (hab : a ≤ b) (v : MinkowskiPlane)
    (h : ∀ s ∈ Icc a b, derivWithin γ (Icc a b) s = v) :
    properTimeOnPiece γ a b = (b - a) * properTimeDensity v := by
  calc
    properTimeOnPiece γ a b = ∫ _ in a..b, properTimeDensity v := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      change properTimeDensity (derivWithin γ (Icc a b) s) = properTimeDensity v
      rw [h s hs]
    _ = _ := by simp

/-- The direct path from `(0,0)` to `(4,0)` in the coordinate-time parameter.
Math Workspace anchor: h-cf326ca89af03942 -/
def directTimePath (s : ℝ) : MinkowskiPlane := (s, 0)

/-- The folded path has the two affine pieces meeting at `(2,1)`.
Math Workspace anchor: h-cf326ca89af03942 -/
def returningTimePath (s : ℝ) : MinkowskiPlane := (s, 1 - |s - 2| / 2)

private theorem returningTimePath_left : EqOn returningTimePath (fun s => (s, s / 2)) (Icc 0 2) := by
  intro s hs
  refine Prod.ext rfl ?_
  change 1 - |s - 2| / 2 = s / 2
  rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
  ring

private theorem returningTimePath_right :
    EqOn returningTimePath (fun s => (s, (4 - s) / 2)) (Icc 2 4) := by
  intro s hs
  refine Prod.ext rfl ?_
  change 1 - |s - 2| / 2 = (4 - s) / 2
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
  ring

private theorem returningTimePath_deriv_left {s : ℝ} (hs : s ∈ Icc 0 2) :
    derivWithin returningTimePath (Icc 0 2) s = (1, 1/2) := by
  rw [derivWithin_congr returningTimePath_left (returningTimePath_left hs)]
  have hd : HasDerivAt (fun t : ℝ => (t, t / 2)) (1, 1/2) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_id s).div_const 2)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)

private theorem returningTimePath_deriv_right {s : ℝ} (hs : s ∈ Icc 2 4) :
    derivWithin returningTimePath (Icc 2 4) s = (1, -(1/2)) := by
  rw [derivWithin_congr returningTimePath_right (returningTimePath_right hs)]
  have hd : HasDerivAt (fun t : ℝ => (t, (4 - t) / 2)) (1, -(1/2)) s := by
    convert (hasDerivAt_id s).prodMk
      (((hasDerivAt_const s (4 : ℝ)).sub (hasDerivAt_id s)).div_const 2) using 1
    norm_num
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) s hs)

private def returningTimePartition : TimelikePartition returningTimePath 0 4 where
  size := 2
  point i := if i = 0 then 0 else if i = 1 then 2 else 4
  first := rfl
  last := rfl
  ordered i hi := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl <;> norm_num
  smooth i hi := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact (show ContDiffOn ℝ 1 (fun s : ℝ => ((s, s / 2) : MinkowskiPlane))
          (Icc 0 2) by fun_prop).congr returningTimePath_left
    · exact (show ContDiffOn ℝ 1 (fun s : ℝ => ((s, (4 - s) / 2) : MinkowskiPlane))
          (Icc 2 4) by fun_prop).congr returningTimePath_right
  future i hi s hs := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · change s ∈ Ioo 0 2 at hs
      change IsFutureTimelike (derivWithin returningTimePath (Icc 0 2) s)
      rw [returningTimePath_deriv_left (Ioo_subset_Icc_self hs)]
      norm_num [IsFutureTimelike]
    · change s ∈ Ioo 2 4 at hs
      change IsFutureTimelike (derivWithin returningTimePath (Icc 2 4) s)
      rw [returningTimePath_deriv_right (Ioo_subset_Icc_self hs)]
      norm_num [IsFutureTimelike]

/-- The common endpoints, admissibility, and computed proper times of the two paths.
Math Workspace anchor: h-cf326ca89af03942 -/
theorem direct_and_returning_properTime :
    (directTimePath 0 = (0, 0) ∧ directTimePath 4 = (4, 0)) ∧
    (returningTimePath 0 = (0, 0) ∧ returningTimePath 2 = (2, 1) ∧ returningTimePath 4 = (4, 0)) ∧
    IsPiecewiseFutureTimelike directTimePath 0 4 ∧
    IsPiecewiseFutureTimelike returningTimePath 0 4 ∧
    properTime directTimePath 0 4 = 4 ∧ properTime returningTimePath 0 4 = 2 * Real.sqrt 3 ∧
    2 * Real.sqrt 3 < (4 : ℝ) := by
  have hdC : ContDiff ℝ 1 directTimePath := by
    unfold directTimePath
    fun_prop
  have hd (s : ℝ) : deriv directTimePath s = (1, 0) :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))).deriv
  refine ⟨by norm_num [directTimePath], by norm_num [returningTimePath],
    one_piece_future_timelike (by norm_num) hdC ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    rw [hd]
    norm_num [IsFutureTimelike]
  · have h : Continuous returningTimePath := by
      unfold returningTimePath
      fun_prop
    exact ⟨by norm_num, h.continuousOn, ⟨returningTimePartition⟩⟩
  · simp [properTime, hd, properTimeDensity, quadraticForm_apply]
  · have h := properTime_eq_partition_sum returningTimePartition
    change properTime returningTimePath 0 4 =
      ∑ i ∈ Finset.range 2, properTimeOnPiece returningTimePath
        (returningTimePartition.point i) (returningTimePartition.point (i + 1)) at h
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    change properTime returningTimePath 0 4 = properTimeOnPiece returningTimePath 0 2 +
      properTimeOnPiece returningTimePath 2 4 at h
    have hl := properTimeOnPiece_of_constant_velocity (γ := returningTimePath)
      (by norm_num : (0 : ℝ) ≤ 2) (1, 1/2) (fun _ hs => returningTimePath_deriv_left hs)
    have hr := properTimeOnPiece_of_constant_velocity (γ := returningTimePath)
      (by norm_num : (2 : ℝ) ≤ 4) (1, -(1/2)) (fun _ hs => returningTimePath_deriv_right hs)
    have hroot : Real.sqrt (3/4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hleftq : quadraticForm (1, 1/2) = 3/4 := by norm_num [quadraticForm_apply]
    have hrightq : quadraticForm (1, -(1/2)) = 3/4 := by norm_num [quadraticForm_apply]
    have hleft : properTimeDensity (1, 1/2) = Real.sqrt 3 / 2 := by
      simpa only [properTimeDensity, hleftq] using hroot
    have hright : properTimeDensity (1, -(1/2)) = Real.sqrt 3 / 2 := by
      simpa only [properTimeDensity, hrightq] using hroot
    rw [h, hl, hr, hleft, hright]
    ring
  · have hlt : Real.sqrt (3 : ℝ) < 2 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    linarith

/-- The linear path in the parameter-comparison exercise.
Math Workspace anchor: h-5906469db50dfacd -/
def parameterClock (s : ℝ) : MinkowskiPlane := (2 * s, s)

/-- The actual square change of parameter meets the interval hypotheses with a zero endpoint derivative.
Math Workspace anchor: h-5906469db50dfacd -/
theorem square_clock_parameter_conditions :
    StrictMonoOn (fun u : ℝ => u ^ 2) (Icc 0 1) ∧
    BijOn (fun u : ℝ => u ^ 2) (Icc 0 1) (Icc 0 1) ∧
    ContDiff ℝ 1 (fun u : ℝ => u ^ 2) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun s : ℝ => s ^ 2) u) ∧
    deriv (fun s : ℝ => s ^ 2) 0 = 0 := by
  have hstrict : StrictMonoOn (fun u : ℝ => u ^ 2) (Icc 0 1) :=
    fun _ hx _ hy h => (sq_lt_sq₀ hx.1 hy.1).2 h
  have hsq (s : ℝ) : deriv (fun u : ℝ => u ^ 2) s = 2 * s := by
    simp
  refine ⟨hstrict, ⟨?_, hstrict.injOn, ?_⟩, by fun_prop, ?_, ?_⟩
  · intro u hu
    exact ⟨sq_nonneg _, by simpa using (sq_le_sq₀ hu.1 zero_le_one).2 hu.2⟩
  · intro r hr
    have hroot : Real.sqrt r ≤ 1 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg r) zero_le_one).1
      simpa [Real.sq_sqrt hr.1] using hr.2
    exact ⟨Real.sqrt r, ⟨Real.sqrt_nonneg r, hroot⟩, Real.sq_sqrt hr.1⟩
  · intro s hs
    rw [hsq]
    exact mul_pos two_pos hs.1
  · simp [hsq]

private theorem parameterClock_deriv (s : ℝ) : deriv parameterClock s = (2, 1) := by
  simpa only [parameterClock, id_eq, mul_one] using
    (((hasDerivAt_id s).const_mul 2).prodMk (hasDerivAt_id s)).deriv

private theorem squaredClock_deriv (s : ℝ) :
    deriv (fun u => parameterClock (u ^ 2)) s = (4 * s, 2 * s) := by
  have h := (hasDerivAt_id s).pow 2
  change deriv (fun u : ℝ => (2 * u ^ 2, u ^ 2)) s = _
  have hpair : deriv (fun u : ℝ => (2 * u ^ 2, u ^ 2)) s = (2 * (2 * s), 2 * s) := by
    simpa using ((h.const_mul 2).prodMk h).deriv
  rw [hpair]
  apply Prod.ext
  · change 2 * (2 * s) = 4 * s
    ring
  · rfl

private theorem reversedClock_deriv (s : ℝ) :
    HasDerivAt (fun u => parameterClock (1 - u)) (-2, -1) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  change HasDerivAt (fun u : ℝ => (2 * (1 - u), 1 - u)) (-2, -1) s
  simpa using (h.const_mul 2).prodMk h

/-- Direct calculation gives equal proper times, while the reversed path fails the future condition.
Math Workspace anchor: h-5906469db50dfacd -/
theorem parameterClock_properTime_example :
    IsPiecewiseFutureTimelike parameterClock 0 1 ∧
    IsPiecewiseFutureTimelike (fun u => parameterClock (u ^ 2)) 0 1 ∧
    properTime parameterClock 0 1 = Real.sqrt 3 ∧
    properTime (fun u => parameterClock (u ^ 2)) 0 1 = Real.sqrt 3 ∧
    IsTimelike (-2, -1) ∧ ¬ IsPiecewiseFutureTimelike (fun u => parameterClock (1 - u)) 0 1 := by
  refine ⟨one_piece_future_timelike zero_lt_one (by unfold parameterClock; fun_prop) ?_,
    one_piece_future_timelike zero_lt_one (by unfold parameterClock; fun_prop) ?_,
    ?_, ?_, by norm_num [IsTimelike, quadraticForm_apply, Prod.mk_eq_zero], ?_⟩
  · intro s _
    rw [parameterClock_deriv]
    norm_num [IsFutureTimelike]
  · intro s hs
    rw [squaredClock_deriv]
    have h₂ : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs.1.le
    change |2 * s| < 4 * s
    rw [abs_of_nonneg h₂]
    linarith [hs.1]
  · norm_num [properTime, parameterClock_deriv, properTimeDensity, quadraticForm_apply]
  · unfold properTime
    calc
      _ = ∫ s in (0 : ℝ)..1, (2 * Real.sqrt 3) * s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        change properTimeDensity (deriv (fun u => parameterClock (u ^ 2)) s) = _
        rw [squaredClock_deriv, properTimeDensity, quadraticForm_apply]
        have hq : ((4 * s) : ℝ) ^ 2 - (2 * s) ^ 2 = 3 * (2 * s) ^ 2 := by ring
        change Real.sqrt ((4 * s) ^ 2 - (2 * s) ^ 2) = _
        rw [hq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
          Real.sqrt_sq (mul_nonneg (by norm_num) hs.1)]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
  · rintro ⟨_, _, ⟨p⟩⟩
    have hp : 0 < p.size := Nat.pos_of_ne_zero (by
      intro hn
      have h := p.last
      rw [hn, p.first] at h
      exact zero_ne_one h)
    have hlt := p.ordered 0 hp
    obtain ⟨s, hl, hr⟩ := exists_between hlt
    have h := p.future 0 hp s ⟨hl, hr⟩
    rw [(reversedClock_deriv s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hlt s ⟨hl.le, hr.le⟩)] at h
    norm_num [IsFutureTimelike] at h

end

end MathLibrary.MathematicalRelativity
