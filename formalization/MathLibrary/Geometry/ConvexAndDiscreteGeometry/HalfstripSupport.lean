import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportFunctions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set Filter

noncomputable section

/--
The linear functional `ax + by` on the real coordinate plane.
Math Workspace anchor: h-21836c6a23819270
-/
def planarEvaluation (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

/--
The two coordinates contribute their stated multiples to the functional.
Math Workspace anchor: h-21836c6a23819270
-/
theorem planarEvaluation_apply (a b : ℝ) (p : ℝ × ℝ) :
    planarEvaluation a b p = a * p.1 + b * p.2 := by
  simp [planarEvaluation, smul_eq_mul]

/--
The strip in exercise 1.4, with its lower and vertical boundaries excluded.
Math Workspace anchor: h-21836c6a23819270
-/
def openStrip : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1}

private theorem openStrip_one : ((1, 1) : ℝ × ℝ) ∈ openStrip := by norm_num [openStrip]

private theorem vertical_le_max {b : ℝ} {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    b * p.2 ≤ max 0 b := by
  by_cases hb : 0 ≤ b
  · simpa [max_eq_right hb] using mul_le_mul_of_nonneg_left hp.2.2 hb
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hp.2.1.le).trans (le_max_left _ _)

/--
A positive horizontal coefficient makes the support value infinite.
Math Workspace anchor: h-21836c6a23819270
-/
theorem open_strip_support_top {a b : ℝ} (ha : 0 < a) :
    supportValue openStrip (planarEvaluation a b) = ⊤ := by
  by_contra htop
  let c := (supportValue openStrip (planarEvaluation a b)).toReal
  have hc : (c : EReal) = supportValue openStrip (planarEvaluation a b) :=
    EReal.coe_toReal htop (supportValue_ne_bot ⟨(1, 1), openStrip_one⟩ _)
  let x : ℝ := (|c - b| + 1) / a
  have hx : 0 < x := div_pos (by positivity) ha
  have hmul : a * x = |c - b| + 1 := by
    rw [mul_comm a x]
    exact div_mul_cancel₀ _ ha.ne'
  have h : a * x + b ≤ c := by
    simpa [planarEvaluation_apply] using
      supportValue_le_coe_iff.mp hc.ge (x, 1) ⟨hx, zero_lt_one, le_rfl⟩
  linarith [le_abs_self (c - b)]

/--
For a nonpositive horizontal coefficient the support value is the real number `max 0 b`.
Math Workspace anchor: h-21836c6a23819270
-/
theorem open_strip_support_finite {a b : ℝ} (ha : a ≤ 0) :
    supportValue openStrip (planarEvaluation a b) = ((max 0 b : ℝ) : EReal) := by
  have hub : supportValue openStrip (planarEvaluation a b) ≤ ((max 0 b : ℝ) : EReal) := by
    apply supportValue_le_coe_iff.mpr
    intro p hp
    rw [planarEvaluation_apply]
    linarith [mul_nonpos_of_nonpos_of_nonneg ha hp.1.le, vertical_le_max (b := b) hp]
  have htop := (hub.trans_lt (EReal.coe_lt_top _)).ne
  let c := (supportValue openStrip (planarEvaluation a b)).toReal
  have hc : (c : EReal) = supportValue openStrip (planarEvaluation a b) :=
    EReal.coe_toReal htop (supportValue_ne_bot ⟨(1, 1), openStrip_one⟩ _)
  have hreal := supportValue_le_coe_iff.mp hc.ge
  refine le_antisymm hub ?_
  rw [← hc, EReal.coe_le_coe_iff]
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrle (n : ℕ) : r n ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hr : Tendsto r atTop (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have har : Tendsto (fun n => a * r n) atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := a)).mul hr
  by_cases hb : 0 ≤ b
  · rw [max_eq_right hb]
    have ht : Tendsto (fun n => a * r n + b) atTop (nhds b) := by
      simpa using har.add (tendsto_const_nhds (x := b))
    apply le_of_tendsto' ht
    intro n
    simpa [planarEvaluation_apply] using hreal (r n, 1) ⟨hrpos n, zero_lt_one, le_rfl⟩
  · rw [max_eq_left (le_of_not_ge hb)]
    have ht : Tendsto (fun n => a * r n + b * r n) atTop (nhds (0 : ℝ)) := by
      simpa using har.add ((tendsto_const_nhds (x := b)).mul hr)
    apply le_of_tendsto' ht
    intro n
    simpa [planarEvaluation_apply] using hreal (r n, r n) ⟨hrpos n, hrpos n, hrle n⟩

/--
A point of the strip attains the finite value exactly in the stated zero and upper-edge cases.
Math Workspace anchor: h-21836c6a23819270
-/
theorem open_strip_attainment_iff {a b : ℝ} (ha : a ≤ 0) {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    (planarEvaluation a b p : EReal) = supportValue openStrip (planarEvaluation a b) ↔
      a = 0 ∧ (b = 0 ∨ 0 < b ∧ p.2 = 1) := by
  rw [open_strip_support_finite ha, EReal.coe_eq_coe_iff, planarEvaluation_apply]
  constructor
  · intro h
    have ha₀ : a = 0 := by
      by_contra hne
      linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne ha hne) hp.1,
        vertical_le_max (b := b) hp]
    subst a
    have hval : b * p.2 = max 0 b := by simpa using h
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [max_eq_left hb.le] at hval
      linarith [mul_neg_of_neg_of_pos hb hp.2.1]
    · exact Or.inl hb
    · rw [max_eq_right hb.le] at hval
      have hz : b * (p.2 - 1) = 0 := by rw [mul_sub, mul_one, hval, sub_self]
      exact Or.inr ⟨hb, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb.ne')⟩
  · rintro ⟨rfl, rfl | ⟨hb, hp₂⟩⟩
    · simp
    · simp [hp₂, max_eq_right hb.le]

/--
The finite support value is attained precisely when `a = 0` and `b` is nonnegative.
Math Workspace anchor: h-21836c6a23819270
-/
theorem open_strip_attained_iff {a b : ℝ} (ha : a ≤ 0) :
    (∃ p ∈ openStrip, (planarEvaluation a b p : EReal) =
      supportValue openStrip (planarEvaluation a b)) ↔ a = 0 ∧ 0 ≤ b := by
  constructor
  · rintro ⟨p, hp, heq⟩
    obtain ⟨ha₀, hb | ⟨hb, _⟩⟩ := (open_strip_attainment_iff ha hp).mp heq
    · exact ⟨ha₀, hb.ge⟩
    · exact ⟨ha₀, hb.le⟩
  · rintro ⟨ha₀, hb⟩
    refine ⟨(1, 1), openStrip_one, (open_strip_attainment_iff ha openStrip_one).mpr ⟨ha₀, ?_⟩⟩
    rcases eq_or_lt_of_le hb with hb | hb
    · exact Or.inl hb.symm
    · exact Or.inr ⟨hb, rfl⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
