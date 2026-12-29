import MathLibrary.GeometricMeasureTheory.BoxCovers.BoxDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive scales approaching extremal logarithmic values
-/

namespace MathLibrary.GeometricMeasureTheory

open Filter Set
open scoped Topology

/-- A sequence of scales in the domain of the logarithmic exponents,
strictly decreasing to zero.

Math Workspace anchor: h-8bfc0fbccc1dc14c
-/
structure DecreasingBoxScales (δ : ℕ → ℝ) : Prop where
  mem_scales : ∀ j, δ j ∈ Ioo 0 1
  strictAnti : StrictAnti δ
  tendsto_zero : Tendsto δ atTop (𝓝 0)

theorem DecreasingBoxScales.tendsto_boxScaleFilter {δ : ℕ → ℝ} (hδ : DecreasingBoxScales δ) :
    Tendsto δ atTop boxScaleFilter :=
  tendsto_nhdsWithin_iff.2 ⟨hδ.tendsto_zero, Eventually.of_forall hδ.mem_scales⟩

private theorem exists_halving_boxScales (G : ℕ → ℝ → Prop)
    (hG : ∀ n, ∃ᶠ r in boxScaleFilter, G n r) :
    ∃ δ : ℕ → ℝ, DecreasingBoxScales δ ∧ (∀ n, δ (n + 1) < δ n / 2) ∧ ∀ n, G n (δ n) := by
  classical
  have hPick (n : ℕ) (t : Ioi (0 : ℝ)) :
      ∃ r : ℝ, r ∈ Ioo 0 1 ∧ r < t ∧ G n r := by
    have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
    have hNear : ∀ᶠ r in boxScaleFilter, r < (t : ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds t.property)
    obtain ⟨r, hgood, hr, hrt⟩ := ((hG n).and_eventually (hScales.and hNear)).exists
    exact ⟨r, hr, hrt, hgood⟩
  let pick (n : ℕ) (t : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
    ⟨(hPick n t).choose, (hPick n t).choose_spec.1.1⟩
  have hSpec (n : ℕ) (t : Ioi (0 : ℝ)) :
      (pick n t : ℝ) ∈ Ioo 0 1 ∧ (pick n t : ℝ) < t ∧ G n (pick n t) :=
    (hPick n t).choose_spec
  let start : Ioi (0 : ℝ) := ⟨1, by simp⟩
  let δpos : ℕ → Ioi (0 : ℝ) :=
    Nat.rec (pick 0 start) (fun n r => pick (n + 1) ⟨(r : ℝ) / 2,
      div_pos r.property (by norm_num : (0 : ℝ) < 2)⟩)
  let δ (n : ℕ) : ℝ := (δpos n).val
  have hPoint (n : ℕ) : δ n ∈ Ioo 0 1 ∧ G n (δ n) := by
    cases n with
    | zero =>
      have h := hSpec 0 start
      exact ⟨h.1, h.2.2⟩
    | succ j =>
      have h := hSpec (j + 1) ⟨δ j / 2, div_pos (δpos j).property (by norm_num : (0 : ℝ) < 2)⟩
      exact ⟨h.1, h.2.2⟩
  have hHalf (n : ℕ) : δ (n + 1) < δ n / 2 :=
    (hSpec (n + 1) ⟨δ n / 2, div_pos (δpos n).property (by norm_num : (0 : ℝ) < 2)⟩).2.1
  have hAnti : StrictAnti δ := strictAnti_nat_of_succ_lt fun n =>
    (hHalf n).trans (by linarith only [(hPoint n).1.1])
  have hGeom (n : ℕ) : δ n ≤ (1 / 2 : ℝ)^n := by
    induction n with
    | zero => simpa only [pow_zero] using (hPoint 0).1.2.le
    | succ j ih =>
      have h := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2 ih
      exact (hHalf j).le.trans (by simpa only [pow_succ, div_eq_mul_inv, one_mul] using h)
  have hZero : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun n => (hPoint n).1.1.le) hGeom
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact ⟨δ, ⟨fun n => (hPoint n).1, hAnti, hZero⟩, hHalf, fun n => (hPoint n).2⟩

private theorem exists_halving_boxScales_converging {f : ℝ → ℝ} {a : ℝ}
    (hNear : ∀ ε > 0, ∃ᶠ r in boxScaleFilter, a - ε < f r ∧ f r < a + ε) :
    ∃ δ : ℕ → ℝ, DecreasingBoxScales δ ∧ (∀ n, δ (n + 1) < δ n / 2) ∧
      Tendsto (fun n => f (δ n)) atTop (𝓝 a) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨δ, hδ, hHalf, hBounds⟩ :=
    exists_halving_boxScales (fun n r => a - ε n < f r ∧ f r < a + ε n)
      (fun n => hNear (ε n) (hε n))
  have hLower : Tendsto (fun n => a - ε n) atTop (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hεT
  have hUpper : Tendsto (fun n => a + ε n) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hεT
  exact ⟨δ, hδ, hHalf, hLower.squeeze hUpper (fun n => (hBounds n).1.le) (fun n => (hBounds n).2.le)⟩

private instance : NeBot boxScaleFilter := by
  rw [show boxScaleFilter = 𝓝[>] (0 : ℝ) from nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  infer_instance

/-- A bounded real exponent approaches its liminf on positive scales that
decrease by at least a factor of two at each step.

Math Workspace anchor: h-8bfc0fbccc1dc14c
-/
theorem exists_decreasing_boxScales_tendsto_liminf {f : ℝ → ℝ}
    (hAbove : boxScaleFilter.IsBoundedUnder (· ≤ ·) f)
    (hBelow : boxScaleFilter.IsBoundedUnder (· ≥ ·) f) :
    ∃ δ : ℕ → ℝ, DecreasingBoxScales δ ∧ (∀ n, δ (n + 1) < δ n / 2) ∧
      Tendsto (fun n => f (δ n)) atTop (𝓝 (liminf f boxScaleFilter)) := by
  refine exists_halving_boxScales_converging fun ε hε => ?_
  have hFreq := frequently_lt_of_liminf_lt hAbove.isCoboundedUnder_ge
    (lt_add_of_pos_right (liminf f boxScaleFilter) hε)
  have hEv := eventually_lt_of_lt_liminf (sub_lt_self (liminf f boxScaleFilter) hε) hBelow
  exact (hFreq.and_eventually hEv).mono fun _ h => ⟨h.2, h.1⟩

/-- The analogous strictly decreasing sequence approaching the limsup.

Math Workspace anchor: h-8bfc0fbccc1dc14c
-/
theorem exists_decreasing_boxScales_tendsto_limsup {f : ℝ → ℝ}
    (hAbove : boxScaleFilter.IsBoundedUnder (· ≤ ·) f)
    (hBelow : boxScaleFilter.IsBoundedUnder (· ≥ ·) f) :
    ∃ δ : ℕ → ℝ, DecreasingBoxScales δ ∧ (∀ n, δ (n + 1) < δ n / 2) ∧
      Tendsto (fun n => f (δ n)) atTop (𝓝 (limsup f boxScaleFilter)) := by
  refine exists_halving_boxScales_converging fun ε hε => ?_
  have hFreq := frequently_lt_of_lt_limsup hBelow.isCoboundedUnder_le
    (sub_lt_self (limsup f boxScaleFilter) hε)
  have hEv := eventually_lt_of_limsup_lt (lt_add_of_pos_right (limsup f boxScaleFilter) hε) hAbove
  exact hFreq.and_eventually hEv

/-- A limit along decreasing positive scales is at least the all-scale liminf. -/
theorem boxScale_liminf_le_of_tendsto {δ : ℕ → ℝ} (hδ : DecreasingBoxScales δ)
    {f : ℝ → ℝ} (hBelow : boxScaleFilter.IsBoundedUnder (· ≥ ·) f)
    {a : ℝ} (ha : Tendsto (fun n => f (δ n)) atTop (𝓝 a)) :
    liminf f boxScaleFilter ≤ a := by
  by_contra! h
  let c := (a + liminf f boxScaleFilter) / 2
  have hac : a < c := by dsimp [c]; linarith only [h]
  have hcl : c < liminf f boxScaleFilter := by dsimp [c]; linarith only [h]
  have h₁ := hδ.tendsto_boxScaleFilter.eventually (eventually_lt_of_lt_liminf hcl hBelow)
  have h₂ := ha.eventually (Iio_mem_nhds hac)
  obtain ⟨j, hj, hj'⟩ := (h₁.and h₂).exists
  exact (not_lt_of_ge hj.le) hj'

/-- A limit along decreasing positive scales is at most the all-scale limsup. -/
theorem le_boxScale_limsup_of_tendsto {δ : ℕ → ℝ} (hδ : DecreasingBoxScales δ)
    {f : ℝ → ℝ} (hAbove : boxScaleFilter.IsBoundedUnder (· ≤ ·) f)
    {a : ℝ} (ha : Tendsto (fun n => f (δ n)) atTop (𝓝 a)) :
    a ≤ limsup f boxScaleFilter := by
  by_contra! h
  let c := (a + limsup f boxScaleFilter) / 2
  have hca : c < a := by dsimp [c]; linarith only [h]
  have hlc : limsup f boxScaleFilter < c := by dsimp [c]; linarith only [h]
  have h₁ := hδ.tendsto_boxScaleFilter.eventually (eventually_lt_of_limsup_lt hlc hAbove)
  have h₂ := ha.eventually (Ioi_mem_nhds hca)
  obtain ⟨j, hj, hj'⟩ := (h₁.and h₂).exists
  exact (not_lt_of_ge hj'.le) hj

end MathLibrary.GeometricMeasureTheory
