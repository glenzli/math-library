import MathLibrary.InformationTheory.RelativeEntropyAtoms
import Mathlib.Analysis.Convex.Jensen

/-! Finite log-sum in bits, with a proportionality equality criterion. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {ι : Type*}

/-- For supported finite arrays and positive reference total, Jensen's inequality gives the
finite log-sum inequality. Equality means proportionality in every cell. -/
theorem finiteLogSumReal_positive (s : Finset ι) (a b : ι → ℝ≥0)
    (hB : 0 < ∑ i ∈ s, b i) (h : ∀ i ∈ s, b i = 0 → a i = 0) :
    let A := ∑ i ∈ s, a i
    let B := ∑ i ∈ s, b i
    relativeEntropyAtomReal A B ≤ ∑ i ∈ s, relativeEntropyAtomReal (a i) (b i) ∧
      (relativeEntropyAtomReal A B = ∑ i ∈ s, relativeEntropyAtomReal (a i) (b i) ↔
        ∀ i ∈ s, a i = (A / B) * b i) := by
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  let w (i : ι) : ℝ := (b i : ℝ) / (B : ℝ)
  let r (i : ι) : ℝ := (a i : ℝ) / (b i : ℝ)
  let k : ℝ := (B : ℝ) / Real.log 2
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hk : 0 < k := div_pos hB' (Real.log_pos (by norm_num))
  have hw (i : ι) (_ : i ∈ s) : 0 ≤ w i := div_nonneg (NNReal.coe_nonneg _) hB'.le
  have hr (i : ι) (_ : i ∈ s) : r i ∈ Set.Ici (0 : ℝ) := div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hs : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div, ← NNReal.coe_sum]
    exact div_self hB'.ne'
  have hwr (i : ι) (hi : i ∈ s) : w i * r i = (a i : ℝ) / (B : ℝ) := by
    by_cases hb : b i = 0
    · simp [w, r, hb, h i hi hb]
    · have hb' : (b i : ℝ) ≠ 0 := by exact_mod_cast hb
      dsimp only [w, r]
      field_simp
  have hmean : ∑ i ∈ s, w i * r i = (A : ℝ) / (B : ℝ) := by
    rw [Finset.sum_congr rfl hwr, ← Finset.sum_div, ← NNReal.coe_sum]
  have hterm (i : ι) (hi : i ∈ s) :
      k * (w i * (r i * Real.log (r i))) = relativeEntropyAtomReal (a i) (b i) := by
    calc
      _ = ((w i * r i) * (B : ℝ)) * Real.log (r i) / Real.log 2 := by dsimp only [k]; ring
      _ = _ := by rw [hwr i hi, div_mul_cancel₀ _ hB'.ne']; rfl
  have hterms :
      k * (∑ i ∈ s, w i * (r i * Real.log (r i))) = ∑ i ∈ s, relativeEntropyAtomReal (a i) (b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have htotal : k * (((A : ℝ) / (B : ℝ)) * Real.log ((A : ℝ) / (B : ℝ))) = relativeEntropyAtomReal A B := by
    dsimp only [k, relativeEntropyAtomReal]
    field_simp [hB'.ne']
  have hj := Real.strictConvexOn_mul_log.convexOn.map_sum_le hw hs hr
  have he := Real.strictConvexOn_mul_log.map_sum_eq_iff' hw hs hr
  simp only [smul_eq_mul, hmean] at hj he
  change relativeEntropyAtomReal A B ≤ _ ∧ (relativeEntropyAtomReal A B = _ ↔ _)
  rw [← htotal, ← hterms]
  refine ⟨mul_le_mul_of_nonneg_left hj hk.le, ?_⟩
  rw [mul_right_inj' hk.ne', he]
  have hw_ne (i : ι) : w i ≠ 0 ↔ b i ≠ 0 := by simp [w, div_eq_zero_iff, hB'.ne', NNReal.coe_eq_zero]
  constructor
  · intro hh i hi
    by_cases hb : b i = 0
    · simp [hb, h i hi hb]
    · have hb' : (b i : ℝ) ≠ 0 := by exact_mod_cast hb
      have hv := hh i hi ((hw_ne i).2 hb)
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_div]
      exact (div_eq_iff hb').1 hv
  · intro hh i hi hw₀
    have hb : b i ≠ 0 := (hw_ne i).1 hw₀
    have hb' : (b i : ℝ) ≠ 0 := by exact_mod_cast hb
    apply (div_eq_iff hb').2
    simpa only [NNReal.coe_mul, NNReal.coe_div] using congrArg ((↑) : ℝ≥0 → ℝ) (hh i hi)

private theorem logSum_mass_zero (s : Finset ι) (a : ι → ℝ≥0) (h : ∑ i ∈ s, a i = 0) (i : ι) (hi : i ∈ s) :
    a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => zero_le _).1 h i hi

/-- The finite real inequality includes zero total reference when numerator support is included. -/
theorem finiteLogSumReal (s : Finset ι) (a b : ι → ℝ≥0) (h : ∀ i ∈ s, b i = 0 → a i = 0) :
    relativeEntropyAtomReal (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, relativeEntropyAtomReal (a i) (b i) := by
  by_cases hB : ∑ i ∈ s, b i = 0
  · have hz (i : ι) (hi : i ∈ s) : a i = 0 := h i hi (logSum_mass_zero s b hB i hi)
    have hA : ∑ i ∈ s, a i = 0 := Finset.sum_eq_zero hz
    have hd : ∑ i ∈ s, relativeEntropyAtomReal (a i) (b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, relativeEntropyAtomReal_zero]
    rw [hA, hd, relativeEntropyAtomReal_zero]
  · exact (finiteLogSumReal_positive s a b (pos_of_ne_zero hB) h).1

/-- If the total reference mass is zero, the two sides of log-sum are both zero or both infinite. -/
theorem finiteLogSum_zero_reference (s : Finset ι) (a b : ι → ℝ≥0) (hB : ∑ i ∈ s, b i = 0) :
    relativeEntropyAtom (∑ i ∈ s, a i) (∑ i ∈ s, b i) = ∑ i ∈ s, relativeEntropyAtom (a i) (b i) ∧
      (∑ i ∈ s, relativeEntropyAtom (a i) (b i)) = if (∑ i ∈ s, a i) = 0 then 0 else ⊤ := by
  by_cases hA : ∑ i ∈ s, a i = 0
  · have hd : ∑ i ∈ s, relativeEntropyAtom (a i) (b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [logSum_mass_zero s a hA i hi, relativeEntropyAtom_zero]
    simp [hA, hd]
  · have hw : ∃ i ∈ s, a i ≠ 0 := by
      by_contra! hn
      exact hA (Finset.sum_eq_zero hn)
    obtain ⟨i, hi, ha⟩ := hw
    have ht := relativeEntropyAtom_sum_eq_top_of_witness s a b i hi ha (logSum_mass_zero s b hB i hi)
    rw [ht, (relativeEntropyAtom_eq_top_iff _ _).2 ⟨hA, hB⟩, if_neg hA]
    exact ⟨rfl, rfl⟩

/-- Log-sum with signed finite summands and an infinite value retained at any missing reference.
The equality condition for positive total reference holds without a support assumption. -/
theorem finiteLogSum (s : Finset ι) (a b : ι → ℝ≥0) :
    let A := ∑ i ∈ s, a i
    let B := ∑ i ∈ s, b i
    relativeEntropyAtom A B ≤ ∑ i ∈ s, relativeEntropyAtom (a i) (b i) ∧
      (0 < B → (relativeEntropyAtom A B = ∑ i ∈ s, relativeEntropyAtom (a i) (b i) ↔
        ∀ i ∈ s, a i = (A / B) * b i)) := by
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  by_cases hB : B = 0
  · refine ⟨(finiteLogSum_zero_reference s a b hB).1.le, ?_⟩
    intro hpos
    exact False.elim (hpos.ne' hB)
  · have hA := relativeEntropyAtom_eq_coe A B fun hb => False.elim (hB hb)
    by_cases h : ∀ i ∈ s, b i = 0 → a i = 0
    · have hf := finiteLogSumReal_positive s a b (pos_of_ne_zero hB) h
      have hs := relativeEntropyAtom_sum_eq_coe s a b h
      refine ⟨?_, fun _ => ?_⟩
      · change relativeEntropyAtom A B ≤ _
        rw [hA, hs, EReal.coe_le_coe_iff]
        exact hf.1
      · change relativeEntropyAtom A B = _ ↔ _
        rw [hA, hs, EReal.coe_eq_coe_iff]
        exact hf.2
    · push Not at h
      obtain ⟨i, hi, hb, ha⟩ := h
      have hs := relativeEntropyAtom_sum_eq_top_of_witness s a b i hi ha hb
      refine ⟨hs.symm ▸ le_top, fun _ => ?_⟩
      change relativeEntropyAtom A B = _ ↔ _
      rw [hA, hs]
      constructor
      · intro ht
        exact False.elim (EReal.coe_ne_top _ ht)
      · intro hh
        exact False.elim (ha (by simpa [hb] using hh i hi))

end

end MathLibrary.InformationTheory
