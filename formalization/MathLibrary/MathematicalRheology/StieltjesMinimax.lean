import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimax error from attained Stieltjes response bounds

The response family ranges over all spectra compatible with the given moments.
The attained lower and upper bounds are inputs from the preceding chapter.
-/

namespace MathLibrary.MathematicalRheology

open Set

variable {ι : Type*}

private theorem absolute_error_greatest (H : ι → ℝ) {L U : ℝ}
    (hL : IsLeast (range H) L) (hU : IsGreatest (range H) U) (E : ℝ) :
    IsGreatest (range fun ν => |H ν - E|) (max |L - E| |U - E|) := by
  obtain ⟨νL, hνL⟩ := hL.1
  obtain ⟨νU, hνU⟩ := hU.1
  constructor
  · rcases le_total |L - E| |U - E| with h | h
    · exact ⟨νU, by dsimp only; rw [hνU, max_eq_right h]⟩
    · exact ⟨νL, by dsimp only; rw [hνL, max_eq_left h]⟩
  · rintro _ ⟨ν, rfl⟩
    have hl : L ≤ H ν := hL.2 ⟨ν, rfl⟩
    have hu : H ν ≤ U := hU.2 ⟨ν, rfl⟩
    apply abs_le.mpr
    constructor
    · linarith [(neg_le_abs (L - E)).trans (le_max_left |L - E| |U - E|)]
    · exact (sub_le_sub_right hu E).trans ((le_abs_self _).trans (le_max_right _ _))

/-- At a fixed parameter, the two attained endpoints determine the worst absolute error,
and their midpoint attains the smallest possible error bound.

Math Workspace anchor: h-f7e34d9a28e1693d
-/
theorem stieltjes_absolute_minimax (H : ι → ℝ) {L U : ℝ}
    (hL : IsLeast (range H) L) (hU : IsGreatest (range H) U) :
    (∀ E : ℝ, IsGreatest (range fun ν => |H ν - E|) (max |L - E| |U - E|)) ∧
    IsGreatest (range fun ν => |H ν - (L + U) / 2|) ((U - L) / 2) ∧
    IsLeast {r : ℝ | ∃ E : ℝ, ∀ ν, |H ν - E| ≤ r} ((U - L) / 2) := by
  have hLU : L ≤ U := hL.2 hU.1
  have hl : |L - (L + U) / 2| = (U - L) / 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have hu : |U - (L + U) / 2| = (U - L) / 2 := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hmid : IsGreatest (range fun ν => |H ν - (L + U) / 2|) ((U - L) / 2) := by
    simpa [hl, hu] using absolute_error_greatest H hL hU ((L + U) / 2)
  refine ⟨absolute_error_greatest H hL hU, hmid, ⟨⟨_, fun ν => hmid.2 ⟨ν, rfl⟩⟩, ?_⟩⟩
  rintro r ⟨E, hE⟩
  obtain ⟨νL, hνL⟩ := hL.1
  obtain ⟨νU, hνU⟩ := hU.1
  have hl := hE νL
  have hu := hE νU
  rw [hνL] at hl
  rw [hνU] at hu
  linarith [neg_le_abs (L - E), le_abs_self (U - E)]

/-- The left endpoint gives the minimax uniform error when the bracket width decreases.
The estimator ranges over all real-valued functions of the parameter.

Math Workspace anchor: h-f7e34d9a28e1693d
-/
theorem stieltjes_uniform_minimax (H : ι → ℝ → ℝ) (L U : ℝ → ℝ) {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁)
    (hL : ∀ s > 0, IsLeast (range fun ν => H ν s) (L s))
    (hU : ∀ s > 0, IsGreatest (range fun ν => H ν s) (U s))
    (hwidth : StrictAntiOn (fun s => U s - L s) (Ioi 0)) :
    IsGreatest (range fun p : ι × Icc s₀ s₁ =>
      |H p.1 p.2 - (L p.2 + U p.2) / 2|) ((U s₀ - L s₀) / 2) ∧
    IsLeast {r : ℝ | ∃ E : ℝ → ℝ, ∀ ν s, s ∈ Icc s₀ s₁ → |H ν s - E s| ≤ r}
      ((U s₀ - L s₀) / 2) := by
  have hs₀mem : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs₁⟩
  have hleft := stieltjes_absolute_minimax (fun ν => H ν s₀) (hL s₀ hs₀) (hU s₀ hs₀)
  have hbound (ν : ι) (s : ℝ) (hs : s ∈ Icc s₀ s₁) :
      |H ν s - (L s + U s) / 2| ≤ (U s₀ - L s₀) / 2 := by
    have hspos : 0 < s := hs₀.trans_le hs.1
    have h := (stieltjes_absolute_minimax (fun ν => H ν s) (hL s hspos) (hU s hspos)).2.1
    exact (h.2 ⟨ν, rfl⟩).trans
      (div_le_div_of_nonneg_right (hwidth.antitoneOn hs₀ hspos hs.1) (by norm_num))
  obtain ⟨ν₀, hν₀⟩ := hleft.2.1.1
  refine ⟨⟨⟨(ν₀, ⟨s₀, hs₀mem⟩), hν₀⟩, ?_⟩, ⟨⟨_, hbound⟩, ?_⟩⟩
  · rintro _ ⟨⟨ν, s⟩, rfl⟩
    exact hbound ν s s.2
  · rintro r ⟨E, hE⟩
    exact hleft.2.2.2 ⟨E s₀, fun ν => hE ν s₀ hs₀mem⟩

private theorem relative_error_greatest (H : ι → ℝ) {L U E : ℝ}
    (hL : IsLeast (range H) L) (hU : IsGreatest (range H) U)
    (hLpos : 0 < L) (hElo : L ≤ E) (hEhi : E ≤ U) :
    IsGreatest (range fun ν => |H ν - E| / H ν) (max (E / L - 1) (1 - E / U)) := by
  obtain ⟨νL, hνL⟩ := hL.1
  obtain ⟨νU, hνU⟩ := hU.1
  have hEpos := hLpos.trans_le hElo
  have hUpos := hEpos.trans_le hEhi
  have left {x : ℝ} (hx : 0 < x) (h : x ≤ E) :
      |x - E| / x = E / x - 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, sub_div, div_self hx.ne']
  have right {x : ℝ} (hx : 0 < x) (h : E ≤ x) :
      |x - E| / x = 1 - E / x := by
    rw [abs_of_nonneg (sub_nonneg.mpr h), sub_div, div_self hx.ne']
  constructor
  · rcases le_total (E / L - 1) (1 - E / U) with h | h
    · exact ⟨νU, by dsimp only; rw [hνU, right hUpos hEhi, max_eq_right h]⟩
    · exact ⟨νL, by dsimp only; rw [hνL, left hLpos hElo, max_eq_left h]⟩
  · rintro _ ⟨ν, rfl⟩
    change |H ν - E| / H ν ≤ _
    have hlo : L ≤ H ν := hL.2 ⟨ν, rfl⟩
    have hhi : H ν ≤ U := hU.2 ⟨ν, rfl⟩
    have hpos := hLpos.trans_le hlo
    rcases le_total (H ν) E with h | h
    · rw [left hpos h]
      exact (sub_le_sub_right (div_le_div_of_nonneg_left hEpos.le hLpos hlo) _).trans
        (le_max_left _ _)
    · rw [right hpos h]
      exact (sub_le_sub_left (div_le_div_of_nonneg_left hEpos.le hpos hhi) _).trans
        (le_max_right _ _)

/-- Clamping an estimate to the interval of positive responses cannot raise its loss.

Math Workspace anchor: h-b6e8e20f110008ff
-/
theorem stieltjes_relative_clamp {L U x : ℝ} (hL : 0 < L) (hlo : L ≤ x) (hhi : x ≤ U)
    (E : ℝ) : |x - max L (min U E)| / x ≤ |x - E| / x := by
  apply (div_le_div_iff_of_pos_right (hL.trans_le hlo)).2
  by_cases hEL : E < L
  · rw [min_eq_right (hEL.le.trans (hlo.trans hhi)), max_eq_left hEL.le,
      abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg (sub_nonneg.mpr (hEL.le.trans hlo))]
    linarith
  · by_cases hUE : U < E
    · rw [min_eq_left hUE.le, max_eq_right (hlo.trans hhi),
        abs_of_nonpos (sub_nonpos.mpr hhi), abs_of_nonpos (sub_nonpos.mpr (hhi.trans hUE.le))]
      linarith
    · rw [min_eq_right (le_of_not_gt hUE), max_eq_right (le_of_not_gt hEL)]

/-- The harmonic midpoint attains the exact minimax relative error at one parameter.

Math Workspace anchor: h-b6e8e20f110008ff
-/
theorem stieltjes_relative_minimax (H : ι → ℝ) {L U : ℝ}
    (hL : IsLeast (range H) L) (hU : IsGreatest (range H) U) (hLpos : 0 < L) :
    (∀ E : ℝ, L ≤ E → E ≤ U →
      IsGreatest (range fun ν => |H ν - E| / H ν) (max (E / L - 1) (1 - E / U))) ∧
    IsGreatest (range fun ν => |H ν - 2 * L * U / (L + U)| / H ν) ((U - L) / (U + L)) ∧
    IsLeast {r : ℝ | ∃ E : ℝ, ∀ ν, |H ν - E| / H ν ≤ r} ((U - L) / (U + L)) := by
  let M := 2 * L * U / (L + U)
  let R := (U - L) / (U + L)
  have hLU := hL.2 hU.1
  have hUpos := hLpos.trans_le hLU
  have hsum : 0 < L + U := add_pos hLpos hUpos
  have hsum' : 0 < U + L := add_pos hUpos hLpos
  have hMlo : L ≤ M := (le_div_iff₀ hsum).2 (by
    nlinarith only [mul_nonneg hLpos.le (sub_nonneg.mpr hLU)])
  have hMhi : M ≤ U := (div_le_iff₀ hsum).2 (by
    nlinarith only [mul_nonneg hUpos.le (sub_nonneg.mpr hLU)])
  have hleft : M / L - 1 = R := by
    dsimp [M, R]
    field_simp [hLpos.ne', hsum.ne', hsum'.ne']
    ring
  have hright : 1 - M / U = R := by
    dsimp [M, R]
    field_simp [hUpos.ne', hsum.ne', hsum'.ne']
    ring
  have hmid : IsGreatest (range fun ν => |H ν - M| / H ν) R := by
    simpa [hleft, hright] using relative_error_greatest H hL hU hLpos hMlo hMhi
  refine ⟨fun _ hLo hHi => relative_error_greatest H hL hU hLpos hLo hHi, hmid,
    ⟨⟨M, fun ν => hmid.2 ⟨ν, rfl⟩⟩, ?_⟩⟩
  rintro r ⟨E, hE⟩
  rcases le_total E M with hEM | hME
  · obtain ⟨ν, hν⟩ := hU.1
    have hb := hE ν
    rw [hν] at hb
    calc
      R = 1 - M / U := hright.symm
      _ ≤ 1 - E / U := sub_le_sub_left (div_le_div_of_nonneg_right hEM hUpos.le) _
      _ = (U - E) / U := by rw [sub_div, div_self hUpos.ne']
      _ ≤ |U - E| / U := div_le_div_of_nonneg_right (le_abs_self _) hUpos.le
      _ ≤ r := hb
  · obtain ⟨ν, hν⟩ := hL.1
    have hb := hE ν
    rw [hν] at hb
    have habs : E - L ≤ |L - E| := by
      simpa only [abs_sub_comm E L] using le_abs_self (E - L)
    calc
      R = M / L - 1 := hleft.symm
      _ ≤ E / L - 1 := sub_le_sub_right (div_le_div_of_nonneg_right hME hLpos.le) _
      _ = (E - L) / L := by rw [sub_div, div_self hLpos.ne']
      _ ≤ |L - E| / L := div_le_div_of_nonneg_right habs hLpos.le
      _ ≤ r := hb

end MathLibrary.MathematicalRheology
