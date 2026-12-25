import MathLibrary.InformationTheory.FiniteMutualInformation
import Mathlib.Data.EReal.Operations

/-! Signed relative-entropy summands with a distinguished infinite value. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

/-- The real formula for a relative-entropy summand in bits. The extended summand below
uses this formula only away from a positive numerator with zero reference mass. -/
def relativeEntropyAtomReal (a b : ℝ≥0) : ℝ :=
  (a : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2

/-- An atom contributes zero at zero numerator, and positive infinity when its numerator is
positive but its reference mass is zero. Finite atoms can be negative. -/
def relativeEntropyAtom (a b : ℝ≥0) : EReal :=
  if a = 0 then 0 else if b = 0 then ⊤ else (relativeEntropyAtomReal a b : EReal)

@[simp] theorem relativeEntropyAtomReal_zero (b : ℝ≥0) : relativeEntropyAtomReal 0 b = 0 := by
  simp [relativeEntropyAtomReal]

@[simp] theorem relativeEntropyAtom_zero (b : ℝ≥0) : relativeEntropyAtom 0 b = 0 := by
  simp [relativeEntropyAtom]

theorem relativeEntropyAtom_eq_top_iff (a b : ℝ≥0) : relativeEntropyAtom a b = ⊤ ↔ a ≠ 0 ∧ b = 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [relativeEntropyAtom, ha, hb]

/-- No relative-entropy atom equals negative infinity. -/
theorem relativeEntropyAtom_ne_bot (a b : ℝ≥0) : relativeEntropyAtom a b ≠ ⊥ := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [relativeEntropyAtom, ha, hb]

/-- With no positive mass above a zero reference entry the extension agrees with the finite
log-ratio formula. -/
theorem relativeEntropyAtom_eq_coe (a b : ℝ≥0) (h : b = 0 → a = 0) :
    relativeEntropyAtom a b = (relativeEntropyAtomReal a b : EReal) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := fun hn => ha (h hn)
    simp [relativeEntropyAtom, ha, hb]

/-- Scaling two finite masses by the same factor scales their real log-ratio term. -/
theorem relativeEntropyAtomReal_scale (c a b : ℝ≥0) :
    relativeEntropyAtomReal (c * a) (c * b) = (c : ℝ) * relativeEntropyAtomReal a b := by
  by_cases hc : c = 0
  · simp [hc]
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    rw [relativeEntropyAtomReal, NNReal.coe_mul, NNReal.coe_mul, mul_div_mul_left _ _ hc',
      relativeEntropyAtomReal]
    ring

private theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, EReal.coe_add, ih]

private theorem ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]
      exact ⟨hf _ (Finset.mem_insert_self _ _), ih fun j hj => hf j (Finset.mem_insert_of_mem hj)⟩

/-- A sum of atoms is infinite if a positive numerator has a zero reference mass. -/
theorem relativeEntropyAtom_sum_eq_top_of_witness {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0)
    (i : ι) (hi : i ∈ s) (ha : a i ≠ 0) (hb : b i = 0) : (∑ j ∈ s, relativeEntropyAtom (a j) (b j)) = ⊤ := by
  classical
  rw [← Finset.sum_erase_add s _ hi, (relativeEntropyAtom_eq_top_iff _ _).2 ⟨ha, hb⟩]
  exact EReal.add_top_of_ne_bot (ereal_sum_ne_bot _ _ fun j _ => relativeEntropyAtom_ne_bot (a j) (b j))

/-- A supported finite sum of atoms is the coercion of the signed real sum. -/
theorem relativeEntropyAtom_sum_eq_coe {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0)
    (h : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, relativeEntropyAtom (a i) (b i)) = ((∑ i ∈ s, relativeEntropyAtomReal (a i) (b i) : ℝ) : EReal) := by
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl fun i hi => relativeEntropyAtom_eq_coe _ _ (h i hi)

/-- The extended sum is infinite precisely when at least one positive atom has zero reference. -/
theorem relativeEntropyAtom_sum_eq_top_iff {ι : Type*} (s : Finset ι) (a b : ι → ℝ≥0) :
    (∑ i ∈ s, relativeEntropyAtom (a i) (b i)) = ⊤ ↔ ∃ i ∈ s, a i ≠ 0 ∧ b i = 0 := by
  classical
  constructor
  · intro ht
    by_contra! h
    have hc : ∀ i ∈ s, b i = 0 → a i = 0 := by
      intro i hi hb
      by_contra ha
      exact h i hi ha hb
    rw [relativeEntropyAtom_sum_eq_coe s a b hc] at ht
    exact EReal.coe_ne_top _ ht
  · rintro ⟨i, hi, ha, hb⟩
    exact relativeEntropyAtom_sum_eq_top_of_witness s a b i hi ha hb

/-- The atomic formula agrees with the existing KL divergence for every finite PMF, including
missing reference atoms. -/
theorem klDivergence_ereal_sum {α : Type*} [Fintype α] (p q : PMF α) :
    (klDivergence p q : EReal) = ∑ x, relativeEntropyAtom (p x).toNNReal (q x).toNNReal := by
  classical
  have hzero (r : PMF α) (x : α) : (r x).toNNReal = 0 ↔ r x = 0 := by
    rw [ENNReal.toNNReal_eq_zero_iff, or_iff_left (r.apply_ne_top x)]
  by_cases h : p.support ⊆ q.support
  · have hq (x : α) (_ : x ∈ Finset.univ) (hx : (q x).toNNReal = 0) : (p x).toNNReal = 0 := by
      rw [hzero] at hx ⊢
      by_contra hp
      exact (q.mem_support_iff x).1 (h ((p.mem_support_iff x).2 hp)) hx
    rw [relativeEntropyAtom_sum_eq_coe _ _ _ hq]
    have hf := (klDivergence_ne_top_iff p q).2 h
    have he := EReal.coe_toReal ((EReal.coe_ennreal_eq_top_iff).not.mpr hf)
      (EReal.coe_ennreal_ne_bot (klDivergence p q))
    rw [← he, EReal.toReal_coe_ennreal, klDivergence_toReal p q h]
    congr 1
    simp only [relativeEntropyAtomReal, Finset.sum_div]
    rfl
  · have hi : ∃ x, x ∈ p.support ∧ x ∉ q.support := by
      by_contra! hn
      exact h hn
    obtain ⟨x, hp, hq⟩ := hi
    rw [PMF.mem_support_iff] at hp hq
    rw [not_ne_iff] at hq
    have hinf : klDivergence p q = ⊤ := not_ne_iff.mp fun hf => h ((klDivergence_ne_top_iff p q).1 hf)
    rw [hinf, EReal.coe_ennreal_top,
      relativeEntropyAtom_sum_eq_top_of_witness _ _ _ x (Finset.mem_univ _) ((hzero p x).not.mpr hp) ((hzero q x).2 hq)]

end

end MathLibrary.InformationTheory
