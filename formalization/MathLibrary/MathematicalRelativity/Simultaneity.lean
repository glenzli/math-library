import MathLibrary.MathematicalRelativity.Rapidity
import Mathlib.Tactic.FieldSimp

/-! # Simultaneity and time order under the same-axis velocity family -/

namespace MathLibrary.MathematicalRelativity

open Set

noncomputable section

/-- Equality of time coordinates in the specified frame, including coincident events.
Math Workspace anchor: h-f814258f43055ff3 -/
def IsSimultaneous (P Q : MinkowskiPlane) : Prop :=
  P.1 = Q.1

/-- Equality of the time coordinates is equivalent to a zero time-coordinate difference.
Math Workspace anchor: h-f814258f43055ff3 -/
theorem isSimultaneous_iff_time_difference_zero (P Q : MinkowskiPlane) :
    IsSimultaneous P Q ↔ Q.1 - P.1 = 0 := by
  rw [sub_eq_zero]
  exact eq_comm

private theorem velocityFactor_pos {β : ℝ} (hβ : |β| < 1) : 0 < velocityFactor β := by
  have h : β ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  exact inv_pos.mpr (Real.sqrt_pos.2 (sub_pos.mpr (by simpa using h)))

private theorem scaled_velocity_admissible {c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    |v / c| < 1 :=
  (rapidity_velocity_formula hc hv).1

private theorem velocity_time_difference (β : ℝ) (P Q : MinkowskiPlane) :
    (velocityMap β Q).1 - (velocityMap β P).1 =
      velocityFactor β * ((Q.1 - P.1) - β * (Q.2 - P.2)) := by
  change (velocityMap β Q - velocityMap β P).1 = _
  rw [← map_sub]
  rfl

private theorem velocity_time_lt_iff {β : ℝ} (hβ : |β| < 1) (P Q : MinkowskiPlane) :
    (velocityMap β P).1 < (velocityMap β Q).1 ↔ β * (Q.2 - P.2) < Q.1 - P.1 := by
  rw [← sub_pos, velocity_time_difference, mul_pos_iff_of_pos_left (velocityFactor_pos hβ), sub_pos]

private theorem velocity_simultaneous_iff {β : ℝ} (hβ : |β| < 1) (P Q : MinkowskiPlane) :
    IsSimultaneous (velocityMap β P) (velocityMap β Q) ↔ Q.1 - P.1 = β * (Q.2 - P.2) := by
  rw [isSimultaneous_iff_time_difference_zero, velocity_time_difference, mul_eq_zero]
  simp only [(velocityFactor_pos hβ).ne', false_or, sub_eq_zero]

/-- For an initially simultaneous pair, the transformed physical time difference
is the stated negative velocity term. A nonzero velocity separates distinct spatial positions in time.
Math Workspace anchor: h-8314d0ff5f31f77b -/
theorem initially_simultaneous_time_difference {c v : ℝ} (hc : 0 < c) (hv : |v| < c)
    {P Q : MinkowskiPlane} (hPQ : IsSimultaneous P Q) :
    (((velocityMap (v / c) Q).1 - (velocityMap (v / c) P).1) / c =
      -(velocityFactor (v / c)) * v * (Q.2 - P.2) / c ^ 2) ∧
    (Q.2 ≠ P.2 → v ≠ 0 → ¬ IsSimultaneous (velocityMap (v / c) P) (velocityMap (v / c) Q)) := by
  have hT := (isSimultaneous_iff_time_difference_zero P Q).mp hPQ
  constructor
  · rw [velocity_time_difference, hT, zero_sub]
    field_simp [hc.ne']
  · intro hX hv₀ hS
    have h := (velocity_simultaneous_iff (scaled_velocity_admissible hc hv) P Q).mp hS
    rw [hT] at h
    exact (mul_ne_zero (div_ne_zero hv₀ hc.ne') (sub_ne_zero.mpr hX)) h.symm

/-- Exact set of admissible simultaneous velocities for unequal spatial positions.
Equal spatial positions give simultaneity in precisely the equal-time case, independently of velocity.
Math Workspace anchor: h-8314d0ff5f31f77b -/
theorem simultaneous_velocity_classification {c : ℝ} (hc : 0 < c) (P Q : MinkowskiPlane) :
    let T := Q.1 - P.1
    let X := Q.2 - P.2
    (Q.2 ≠ P.2 →
      {v : ℝ | |v| < c ∧ IsSimultaneous (velocityMap (v / c) P) (velocityMap (v / c) Q)} =
        if |T| < |X| then {c * T / X} else ∅) ∧
    (Q.2 = P.2 → ∀ v, |v| < c →
      (IsSimultaneous (velocityMap (v / c) P) (velocityMap (v / c) Q) ↔ Q.1 = P.1)) := by
  intro T X
  constructor
  · intro hX
    have hX₀ : X ≠ 0 := sub_ne_zero.mpr hX
    have hRoot {v : ℝ} (hv : |v| < c) :
        IsSimultaneous (velocityMap (v / c) P) (velocityMap (v / c) Q) ↔ v = c * T / X := by
      rw [velocity_simultaneous_iff (scaled_velocity_admissible hc hv)]
      change T = v / c * X ↔ v = c * T / X
      constructor
      · intro h
        apply (eq_div_iff hX₀).2
        rw [h]
        field_simp [hc.ne']
      · intro h
        rw [h]
        field_simp [hc.ne', hX₀]
    have hRootAllowed : |c * T / X| < c ↔ |T| < |X| := by
      rw [abs_div, abs_mul, abs_of_pos hc, div_lt_iff₀ (abs_pos.mpr hX₀),
        mul_lt_mul_iff_right₀ hc]
    by_cases hspace : |T| < |X|
    · rw [if_pos hspace]
      ext v
      change (|v| < c ∧ IsSimultaneous (velocityMap (v / c) P) (velocityMap (v / c) Q)) ↔
        v ∈ ({c * T / X} : Set ℝ)
      constructor
      · rintro ⟨hv, h⟩
        exact (hRoot hv).1 h
      · intro hv
        rw [mem_singleton_iff] at hv
        subst v
        exact ⟨hRootAllowed.2 hspace, (hRoot (hRootAllowed.2 hspace)).2 rfl⟩
    · rw [if_neg hspace]
      ext v
      change (|v| < c ∧ IsSimultaneous (velocityMap (v / c) P) (velocityMap (v / c) Q)) ↔
        v ∈ (∅ : Set ℝ)
      constructor
      · rintro ⟨hv, h⟩
        have he := (hRoot hv).1 h
        rw [he] at hv
        exact (hspace (hRootAllowed.1 hv)).elim
      · intro hv
        exact (notMem_empty v hv).elim
  · intro hX v hv
    rw [velocity_simultaneous_iff (scaled_velocity_admissible hc hv), hX, sub_self, mul_zero, sub_eq_zero]

/-- A nontrivial rightgoing null displacement has positive physical time difference in every
admissible same-axis frame, including at the equality boundary of the spacelike condition.
Math Workspace anchor: h-77490ea34e471b39 -/
theorem rightgoing_null_time_difference {c v ℓ : ℝ} (hc : 0 < c) (hv : |v| < c) (hℓ : 0 < ℓ)
    {P Q : MinkowskiPlane} (ht : Q.1 - P.1 = ℓ) (hx : Q.2 - P.2 = ℓ) :
    let dt := ((velocityMap (v / c) Q).1 - (velocityMap (v / c) P).1) / c
    |Q.1 - P.1| = |Q.2 - P.2| ∧
    dt = velocityFactor (v / c) * ℓ / c * (1 - v / c) ∧
    0 < dt ∧ ¬ IsSimultaneous (velocityMap (v / c) P) (velocityMap (v / c) Q) := by
  intro dt
  have hβ := scaled_velocity_admissible hc hv
  have htFormula : dt = velocityFactor (v / c) * ℓ / c * (1 - v / c) := by
    dsimp only [dt]
    rw [velocity_time_difference, ht, hx]
    ring
  have hdt : 0 < dt := by
    rw [htFormula]
    exact mul_pos (div_pos (mul_pos (velocityFactor_pos hβ) hℓ) hc)
      (sub_pos.mpr (abs_lt.mp hβ).2)
  refine ⟨by rw [ht, hx], htFormula, hdt, ?_⟩
  intro h
  have he := (isSimultaneous_iff_time_difference_zero _ _).mp h
  simp only [dt, he, zero_div, lt_self_iff_false] at hdt

/-- The three specified events exhibit both signs for the spacelike case, and a strictly later
time for the null and timelike cases at every admissible velocity.
Math Workspace anchor: h-463e670a9d0e7be8 -/
theorem three_event_velocity_orders {c : ℝ} (hc : 0 < c) :
    |2 * c / 5| < c ∧
    ∀ v : ℝ, |v| < c →
      let P := velocityMap (v / c) (0, 0)
      let Q₁ := velocityMap (v / c) (2, 5)
      let Q₂ := velocityMap (v / c) (3, -3)
      let Q₃ := velocityMap (v / c) (4, 2)
      (IsSimultaneous P Q₁ ↔ v = 2 * c / 5) ∧
      (Q₁.1 < P.1 ↔ 2 * c / 5 < v) ∧
      (P.1 < Q₁.1 ↔ v < 2 * c / 5) ∧
      P.1 < Q₂.1 ∧ P.1 < Q₃.1 := by
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (show (0 : ℝ) < 2 * c / 5 by positivity)]
    linarith
  · intro v hv
    have hβ := scaled_velocity_admissible hc hv
    have hb := abs_lt.mp hβ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [velocity_simultaneous_iff hβ]
      change 2 - (0 : ℝ) = v / c * (5 - 0) ↔ v = 2 * c / 5
      rw [sub_zero, sub_zero]
      have hR : (v / c * 5 = (2 : ℝ)) ↔ v / c = 2 / 5 := by constructor <;> intro h <;> linarith
      rw [eq_comm, hR, div_eq_iff hc.ne']
      constructor <;> intro h <;> linarith
    · rw [velocity_time_lt_iff hβ]
      change v / c * (0 - 5) < (0 : ℝ) - 2 ↔ 2 * c / 5 < v
      have hR : v / c * (0 - 5) < (0 : ℝ) - 2 ↔ 2 / 5 < v / c := by
        constructor <;> intro h <;> linarith
      rw [hR, lt_div_iff₀ hc]
      constructor <;> intro h <;> linarith
    · rw [velocity_time_lt_iff hβ]
      change v / c * (5 - 0) < (2 : ℝ) - 0 ↔ v < 2 * c / 5
      have hR : v / c * (5 - 0) < (2 : ℝ) - 0 ↔ v / c < 2 / 5 := by
        constructor <;> intro h <;> linarith
      rw [hR, div_lt_iff₀ hc]
      constructor <;> intro h <;> linarith
    · rw [velocity_time_lt_iff hβ]
      change v / c * (-3 - 0) < (3 : ℝ) - 0
      linarith [hb.1]
    · rw [velocity_time_lt_iff hβ]
      change v / c * (2 - 0) < (4 : ℝ) - 0
      linarith [hb.2]

end

end MathLibrary.MathematicalRelativity
