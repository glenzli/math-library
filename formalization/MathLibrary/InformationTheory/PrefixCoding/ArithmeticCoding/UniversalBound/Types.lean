import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.AddOne.Model
import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.Mismatch.Independent
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card

/-!
# Count vectors and likelihoods for add-one prediction
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

/-- The number of count vectors for words of length n on a finite alphabet. -/
def arithmeticTypeCount (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) : ℕ :=
  (Fintype.card α + n - 1).choose (Fintype.card α - 1)

variable {α : Type*} [Fintype α] [Nonempty α]

theorem arithmeticTypeCount_pos (n : ℕ) : 0 < arithmeticTypeCount α n := by
  unfold arithmeticTypeCount
  exact Nat.choose_pos (by omega)

open scoped Classical in
theorem card_sym_eq_arithmeticTypeCount (n : ℕ) :
    Fintype.card (Sym α n) = arithmeticTypeCount α n := by
  rw [Sym.card_sym_eq_choose, arithmeticTypeCount]
  have hk : 0 < Fintype.card α := Fintype.card_pos
  exact Nat.choose_symm_of_eq_add (by omega)

theorem arithmeticTypeCount_le (n : ℕ) :
    arithmeticTypeCount α n ≤ (n + 1) ^ (Fintype.card α - 1) := by
  classical
  let a₀ : α := Classical.choice (inferInstance : Nonempty α)
  let countsWithout (s : Sym α n) (a : {a : α // a ≠ a₀}) : Fin (n + 1) :=
    ⟨(s : Multiset α).count a.1, Nat.lt_succ_of_le (by
      simpa only [Sym.card_coe] using Multiset.count_le_card a.1 (s : Multiset α))⟩
  have hinj : Function.Injective countsWithout := by
    intro x y h
    have hd : ∀ a : α, a ≠ a₀ → (x : Multiset α).count a = (y : Multiset α).count a := by
      intro a ha
      exact congrArg Fin.val (congrFun h ⟨a, ha⟩)
    apply Sym.coe_injective
    apply Multiset.ext'
    intro a
    by_cases ha : a = a₀
    · subst a
      have ht (s : Sym α n) : ∑ b : α, (s : Multiset α).count b = n := by
        simpa only [Sym.card_coe] using
          (Multiset.sum_count_eq_card (s := Finset.univ) (m := (s : Multiset α)) (by simp))
      have hx := ht x
      have hy := ht y
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a₀)] at hx hy
      have he :
          ∑ b ∈ Finset.univ.erase a₀, (x : Multiset α).count b =
            ∑ b ∈ Finset.univ.erase a₀, (y : Multiset α).count b :=
        Finset.sum_congr rfl fun b hb => hd b (Finset.mem_erase.mp hb).1
      omega
    · exact hd a ha
  rw [← card_sym_eq_arithmeticTypeCount (α := α) n]
  calc
    _ ≤ Fintype.card ({a : α // a ≠ a₀} → Fin (n + 1)) :=
      Fintype.card_le_of_injective countsWithout hinj
    _ = _ := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl (fun a => a = a₀),
        Fintype.card_subtype_eq]

variable [DecidableEq α]

/-- The multinomial coefficient of the word's count vector. -/
def countMultiplicity (w : List α) : ℕ :=
  Nat.multinomial Finset.univ fun a => w.count a

theorem addOne_mass_mul_multiplicities (w : List α) :
    (countMultiplicity w : ℝ) * (arithmeticTypeCount α w.length : ℝ) *
      (addOneTable : ConditionalTable α).mass w = 1 := by
  have hk : 0 < Fintype.card α := Fintype.card_pos
  have hd : Fintype.card α + w.length - 1 - (Fintype.card α - 1) = w.length := by omega
  have hChoose := Nat.choose_mul_factorial_mul_factorial
    (n := Fintype.card α + w.length - 1) (k := Fintype.card α - 1) (by omega)
  rw [hd, ← arithmeticTypeCount] at hChoose
  have hChooseReal :
      (arithmeticTypeCount α w.length : ℝ) * ((Fintype.card α - 1).factorial : ℝ) *
        (w.length.factorial : ℝ) = ((Fintype.card α + w.length - 1).factorial : ℝ) := by
    exact_mod_cast hChoose
  have hMulti := Nat.multinomial_spec (Finset.univ : Finset α) (fun a => w.count a)
  rw [sum_history_counts, ← countMultiplicity] at hMulti
  have hMultiReal :
      (∏ a, ((w.count a).factorial : ℝ)) * (countMultiplicity w : ℝ) = (w.length.factorial : ℝ) := by
    exact_mod_cast hMulti
  have he :
      (countMultiplicity w : ℝ) * (arithmeticTypeCount α w.length : ℝ) *
           (((Fintype.card α - 1).factorial : ℝ) * ∏ a, ((w.count a).factorial : ℝ)) =
        ((Fintype.card α + w.length - 1).factorial : ℝ) := by
    calc
      _ = (arithmeticTypeCount α w.length : ℝ) * ((Fintype.card α - 1).factorial : ℝ) *
           ((∏ a, ((w.count a).factorial : ℝ)) * (countMultiplicity w : ℝ)) := by ring
      _ = _ := by rw [hMultiReal, hChooseReal]
  rw [addOne_mass_factorial, ← mul_div_assoc, he, div_self (by positivity)]

omit [Nonempty α] in
theorem iid_mass_eq_count_product (p : PMF α) {n : ℕ} (w : Fin n → α) :
    (iidLaw p n w).toReal = ∏ a, (p a).toReal ^ (List.ofFn w).count a := by
  calc
    _ = ((List.ofFn w).map fun a => (p a).toReal).prod := by
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, iidLaw_mass_real]
    _ = _ := by
      rw [Finset.prod_list_map_count]
      apply Finset.prod_subset (Finset.subset_univ _)
      intro a _ ha
      rw [List.count_eq_zero_of_not_mem (by simpa using ha), pow_zero]

omit [Nonempty α] in
private theorem iid_count_group_mass_le_one (p : PMF α) {n : ℕ} (w : Fin n → α) :
    (countMultiplicity (List.ofFn w) : ℝ) * (iidLaw p n w).toReal ≤ 1 := by
  let counts (a : α) : ℕ := (List.ofFn w).count a
  have hmem : counts ∈ Finset.piAntidiag (Finset.univ : Finset α) n := by
    rw [Finset.mem_piAntidiag]
    exact ⟨by simpa only [counts, List.length_ofFn] using sum_history_counts (List.ofFn w), by simp⟩
  have hsum := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset α) (fun a => (p a).toReal) n
  rw [sum_mass_toReal, one_pow] at hsum
  have hterm := Finset.single_le_sum
    (f := fun c : α → ℕ => (Nat.multinomial Finset.univ c : ℝ) * ∏ a, (p a).toReal ^ c a)
    (fun c _ => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a _ => pow_nonneg ENNReal.toReal_nonneg _))
    hmem
  rw [iid_mass_eq_count_product]
  exact hterm.trans_eq hsum.symm

/-- A word has at most the type-count factor of likelihood under any independent law. -/
theorem iid_mass_le_addOne (p : PMF α) {n : ℕ} (w : Fin n → α) :
    (iidLaw p n w).toReal ≤
      (arithmeticTypeCount α n : ℝ) * (addOneTable : ConditionalTable α).mass (List.ofFn w) := by
  have hpos : 0 < (countMultiplicity (List.ofFn w) : ℝ) := by
    exact_mod_cast (Nat.multinomial_pos (Finset.univ : Finset α) fun a => (List.ofFn w).count a)
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  have h := addOne_mass_mul_multiplicities (List.ofFn w)
  rw [List.length_ofFn, mul_assoc] at h
  exact (iid_count_group_mass_le_one p w).trans_eq h.symm

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
