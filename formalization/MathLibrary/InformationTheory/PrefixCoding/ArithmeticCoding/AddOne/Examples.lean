import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.AddOne.Model
import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.Mismatch.Independent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Sym.Card

/-!
# Two exact examples of add-one arithmetic coding
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

private def aab : Fin 3 → Fin 3 := ![0, 0, 1]
private def aba : Fin 3 → Fin 3 := ![0, 1, 0]
private def baa : Fin 3 → Fin 3 := ![1, 0, 0]

private def aabType : Finset (Fin 3 → Fin 3) := {aab, aba, baa}

private theorem aabType_eq :
    aabType = Finset.univ.filter (fun w : Fin 3 → Fin 3 =>
      (List.ofFn w).count 0 = 2 ∧ (List.ofFn w).count 1 = 1 ∧ (List.ofFn w).count 2 = 0) := by
  decide

private theorem aabType_card : aabType.card = 3 := by decide

private theorem aabType_mass (p : PMF (Fin 3)) :
    (∑ w ∈ aabType, (iidLaw p 3 w).toReal) = 3 * (iidLaw p 3 aab).toReal := by
  have hab : aab ∉ ({aba, baa} : Finset (Fin 3 → Fin 3)) := by decide
  have hbb : aba ≠ baa := by decide
  rw [aabType, Finset.sum_insert hab, Finset.sum_pair hbb]
  simp only [iidLaw_mass_real, Fin.prod_univ_three, aab, aba, baa]
  simp
  ring

/-- Math Workspace anchor: #h-41ab289c8edcad6c

The three conditional factors are 1/3, 2/4 and 1/5. The
three permutations of AAB have a common independent-source mass, which
bounds the likelihood ratio for this word by the number of ternary types.
-/
theorem addOne_aab_example :
    let Q : ConditionalTable (Fin 3) := addOneTable
    Q.probability [] 0 = 1 / 3 ∧ Q.probability [0] 0 = 2 / 4 ∧ Q.probability [0, 0] 1 = 1 / 5 ∧
      Q.mass [0, 0, 1] = 1 / 30 ∧
      (Finset.univ.filter (fun w : Fin 3 → Fin 3 =>
        (List.ofFn w).count 0 = 2 ∧ (List.ofFn w).count 1 = 1 ∧
          (List.ofFn w).count 2 = 0)).card = 3 ∧
      Fintype.card (Sym (Fin 3) 3) = Nat.choose 5 2 ∧
      ∀ p : PMF (Fin 3), (iidLaw p 3 ![0, 0, 1]).toReal / Q.mass [0, 0, 1] ≤ 10 := by
  have h₁ : (addOneTable : ConditionalTable (Fin 3)).probability [] 0 = 1 / 3 := by
    norm_num [addOneTable_probability]
  have h₂ : (addOneTable : ConditionalTable (Fin 3)).probability [0] 0 = 2 / 4 := by
    norm_num [addOneTable_probability]
  have h₃ : (addOneTable : ConditionalTable (Fin 3)).probability [0, 0] 1 = 1 / 5 := by
    norm_num [addOneTable_probability, List.count_cons]
  have hmass : (addOneTable : ConditionalTable (Fin 3)).mass [0, 0, 1] = 1 / 30 := by
    simp only [ConditionalTable.mass, ConditionalTable.massFrom, List.nil_append, List.cons_append,
      h₁, h₂, h₃]
    norm_num
  refine ⟨h₁, h₂, h₃, hmass, ?_, ?_, ?_⟩
  · rw [← aabType_eq, aabType_card]
  · rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    decide
  · intro p
    have hp := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ aabType) (fun w _ _ => ENNReal.toReal_nonneg (a := iidLaw p 3 w))
    rw [aabType_mass, sum_mass_toReal] at hp
    change (iidLaw p 3 aab).toReal / (addOneTable : ConditionalTable (Fin 3)).mass [0, 0, 1] ≤ 10
    rw [hmass, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 30)]
    linarith

theorem addOne_zero_probability (n : ℕ) :
    (addOneTable : ConditionalTable Bool).probability (List.replicate n false) false =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  norm_num [addOneTable_probability]

private theorem interval_append_bit (Q : ConditionalTable Bool) (w : List Bool) (a : Bool) :
    Q.interval (w ++ [a]) = Q.child w (Q.interval w) a := by
  simp [ConditionalTable.interval, ConditionalTable.intervalFrom_append, ConditionalTable.intervalFrom]

private theorem replicate_zero_succ (n : ℕ) :
    List.replicate (n + 1) false = List.replicate n false ++ [false] :=
  (List.replicate_append_replicate (n := n) (m := 1) (a := false)).symm

theorem addOne_zero_interval (n : ℕ) :
    (addOneTable : ConditionalTable Bool).interval (List.replicate n false) =
      ⟨0, 1 / ((n : ℝ) + 1)⟩ := by
  induction n with
  | zero => simp [ConditionalTable.interval, ConditionalTable.intervalFrom, ArithmeticInterval.unit]
  | succ n ih =>
      rw [replicate_zero_succ, interval_append_bit, ih, child_false, addOne_zero_probability]
      simp only [ArithmeticInterval.width, sub_zero, zero_add, Nat.cast_succ]
      congr 1
      field_simp
      ring

private theorem binaryValue_replicate_false (m : ℕ) : binaryValue (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, binaryValue, ih]

private theorem left_aligned_shortest (Q : ConditionalTable Bool) (w : List Bool)
    (hw : 0 < Q.mass w) (hzero : (Q.interval w).lower = 0) :
    let b := ⌈-Real.logb 2 (Q.mass w)⌉₊
    Q.codeLength w = b ∧ wordCell (List.replicate b false) ⊆ (Q.interval w).region := by
  let b := ⌈-Real.logb 2 (Q.mass w)⌉₊
  change Q.codeLength w = b ∧ wordCell (List.replicate b false) ⊆ (Q.interval w).region
  have hu : (Q.interval w).upper = Q.mass w := by
    simpa only [ArithmeticInterval.width, hzero, sub_zero] using Q.interval_width w
  have hpow : (Q.mass w)⁻¹ ≤ (2 : ℝ) ^ b := by
    have hlog : Real.logb 2 (Q.mass w)⁻¹ ≤ (b : ℝ) := by
      simpa only [Real.logb_inv] using Nat.le_ceil (-Real.logb 2 (Q.mass w))
    simpa only [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (b := 2) (by norm_num) (inv_pos.mpr hw)).mp hlog
  have hs : (1 : ℝ) ≤ Q.mass w * (2 : ℝ) ^ b := by
    simpa only [mul_inv_cancel₀ hw.ne'] using mul_le_mul_of_nonneg_left hpow hw.le
  have hfit : wordCell (List.replicate b false) ⊆ (Q.interval w).region := by
    rw [wordCell, List.length_replicate, binaryValue_replicate_false, ArithmeticInterval.region, hzero, hu]
    exact ((cellFits_iff 0 (Q.mass w) b 0).mpr
      ⟨by positivity, by simp, by simpa using (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ b)).mpr hs⟩).2
  have hlower : b ≤ Q.codeLength w := Nat.ceil_le.mpr (Q.codeLength_bounds w hw).1
  have hupper : Q.codeLength w ≤ b := by
    rw [ConditionalTable.codeLength, dif_pos hw]
    simpa only [List.length_replicate] using (Q.shortestBits_spec w hw).2.1 _ hfit
  exact ⟨le_antisymm hupper hlower, hfit⟩

/-- An encoder that knows the only possible symbol uses the empty bit word. -/
theorem known_zero_model_empty_code (n : ℕ) :
    ∃ Q : ConditionalTable Bool, (∀ history, Q.probability history false = 1) ∧
      Q.codeLength (List.replicate n false) = 0 := by
  let Q := binaryTable (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have hp (h : List Bool) : Q.probability h false = 1 := rfl
  have hi (m : ℕ) : Q.interval (List.replicate m false) = ArithmeticInterval.unit := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [replicate_zero_succ, interval_append_bit, ih, child_false, hp]
        simp [ArithmeticInterval.unit, ArithmeticInterval.width]
  let w := List.replicate n false
  have hm : Q.mass w = 1 := by
    rw [← Q.interval_width, hi n, ArithmeticInterval.unit_width]
  have hz : (Q.interval w).lower = 0 := by rw [hi n]; rfl
  have hpos : 0 < Q.mass w := by rw [hm]; exact zero_lt_one
  refine ⟨Q, hp, ?_⟩
  simpa [hm] using (left_aligned_shortest Q w hpos hz).1

/-- Math Workspace anchor: #h-2430828207dd950e

The interval of n successive zeros starts at zero and has width 1/(n+1).
Its shortest arithmetic length is the ceiling of log₂(n+1), achieved by
an all-zero word. The pure source has zero block entropy.
-/
theorem addOne_zeros_example (n : ℕ) :
    let Q : ConditionalTable Bool := addOneTable
    let w := List.replicate n false
    let b := ⌈Real.logb 2 ((n : ℝ) + 1)⌉₊
    Q.interval w = ⟨0, 1 / ((n : ℝ) + 1)⟩ ∧
      Q.codeLength w = b ∧ wordCell (List.replicate b false) ⊆ (Q.interval w).region ∧
      entropy (PMF.pure (fun _ : Fin n => false)) = 0 := by
  let Q : ConditionalTable Bool := addOneTable
  let w := List.replicate n false
  have hi : Q.interval w = ⟨0, 1 / ((n : ℝ) + 1)⟩ := addOne_zero_interval n
  have hm : Q.mass w = 1 / ((n : ℝ) + 1) := by
    rw [← Q.interval_width, hi, ArithmeticInterval.width, sub_zero]
  have hz : (Q.interval w).lower = 0 := by rw [hi]
  have hs := left_aligned_shortest Q w (addOne_mass_pos _) hz
  have hlog : -Real.logb 2 (Q.mass w) = Real.logb 2 ((n : ℝ) + 1) := by
    rw [hm, one_div, Real.logb_inv, neg_neg]
  dsimp only at hs
  rw [hlog] at hs
  exact ⟨hi, hs.1, hs.2, (entropy_eq_zero_iff _).mpr ⟨_, PMF.pure_apply_self _⟩⟩

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
