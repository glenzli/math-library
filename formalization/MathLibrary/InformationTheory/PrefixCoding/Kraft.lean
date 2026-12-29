import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Kraft's theorem for finite binary prefix codes

At depth `d` each codeword `w` occupies exactly `2^(d - w.length)` words.
Disjointness proves the Kraft bound. Conversely, removing a longest requested
codeword leaves a smaller instance; the bound reserves space at that depth
for the last word.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding

noncomputable section

private def wordsAtDepth (depth : ℕ) : Finset (List Bool) :=
  Finset.univ.map ⟨List.ofFn, List.ofFn_injective (n := depth)⟩

private theorem mem_wordsAtDepth {depth : ℕ} {w : List Bool} :
    w ∈ wordsAtDepth depth ↔ w.length = depth := by
  constructor
  · intro hw
    obtain ⟨f, -, rfl⟩ := Finset.mem_map.mp hw
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_map.mpr
      ⟨fun i : Fin w.length => w[i], Finset.mem_univ _, List.ofFn_getElem⟩

private theorem card_wordsAtDepth (depth : ℕ) :
    (wordsAtDepth depth).card = 2 ^ depth := by
  simp [wordsAtDepth]

private def wordExtensions (w : List Bool) (depth : ℕ) : Finset (List Bool) :=
  (wordsAtDepth (depth - w.length)).map ⟨fun suffix => w ++ suffix,
    List.append_right_injective w⟩

private theorem mem_wordExtensions {w u : List Bool} {depth : ℕ} (h : w.length ≤ depth) :
    u ∈ wordExtensions w depth ↔ w <+: u ∧ u.length = depth := by
  constructor
  · intro hu
    obtain ⟨suffix, hsuffix, rfl⟩ := Finset.mem_map.mp hu
    have hlength := mem_wordsAtDepth.mp hsuffix
    change w <+: w ++ suffix ∧ (w ++ suffix).length = depth
    refine ⟨List.prefix_append _ _, ?_⟩
    rw [List.length_append, hlength]
    omega
  · rintro ⟨⟨suffix, rfl⟩, hu⟩
    refine Finset.mem_map.mpr ⟨suffix, mem_wordsAtDepth.mpr ?_, rfl⟩
    rw [List.length_append] at hu
    omega

/-- Distinct labels receive distinct words, neither of which prefixes the other. -/
def IsPrefixCodeOn {ι : Type*} (s : Finset ι) (code : ι → List Bool) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ code i <+: code j

/-- The sum of the weights `2⁻ˡ` of the specified lengths. -/
def kraftSum {ι : Type*} (s : Finset ι) (len : ι → ℕ) : ℝ :=
  ∑ i ∈ s, (1 / 2 : ℝ) ^ len i

private theorem scale_weight {depth len : ℕ} (h : len ≤ depth) :
    (2 : ℝ) ^ depth * (1 / 2 : ℝ) ^ len = (2 : ℝ) ^ (depth - len) := by
  calc
    _ = (2 : ℝ) ^ ((depth - len) + len) * (1 / 2 : ℝ) ^ len := by
      rw [Nat.sub_add_cancel h]
    _ = _ := by
      rw [one_div, inv_pow, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private def occupiedWords {ι : Type*} (s : Finset ι) (code : ι → List Bool) (depth : ℕ) :
    Finset (List Bool) :=
  s.biUnion fun i => wordExtensions (code i) depth

private theorem occupiedWords_subset {ι : Type*} {s : Finset ι} {code : ι → List Bool}
    {depth : ℕ} (hdepth : ∀ i ∈ s, (code i).length ≤ depth) :
    occupiedWords s code depth ⊆ wordsAtDepth depth := by
  intro w hw
  obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
  exact mem_wordsAtDepth.mpr ((mem_wordExtensions (hdepth i hi)).mp hw).2

private theorem card_occupiedWords {ι : Type*} {s : Finset ι} {code : ι → List Bool}
    {depth : ℕ} (hcode : IsPrefixCodeOn s code)
    (hdepth : ∀ i ∈ s, (code i).length ≤ depth) :
    ((occupiedWords s code depth).card : ℝ) =
      (2 : ℝ) ^ depth * kraftSum s (fun i => (code i).length) := by
  have hdisjoint : (s : Set ι).PairwiseDisjoint (fun i => wordExtensions (code i) depth) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr ?_
    intro w hwi hwj
    have hp := ((mem_wordExtensions (hdepth i hi)).mp hwi).1
    have hq := ((mem_wordExtensions (hdepth j hj)).mp hwj).1
    rcases List.prefix_or_prefix_of_prefix hp hq with hpq | hqp
    · exact hcode i hi j hj hij hpq
    · exact hcode j hj i hi hij.symm hqp
  rw [occupiedWords, Finset.card_biUnion hdisjoint, Nat.cast_sum, kraftSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [wordExtensions, Finset.card_map, card_wordsAtDepth, Nat.cast_pow, Nat.cast_ofNat]
  exact (scale_weight (hdepth i hi)).symm

private theorem kraftSum_le_one_of_prefixCode {ι : Type*} {s : Finset ι}
    {code : ι → List Bool} (hcode : IsPrefixCodeOn s code) :
    kraftSum s (fun i => (code i).length) ≤ 1 := by
  let depth := s.sup fun i => (code i).length
  have hdepth : ∀ i ∈ s, (code i).length ≤ depth := fun _ hi =>
    Finset.le_sup (f := fun i => (code i).length) hi
  have hcard : ((occupiedWords s code depth).card : ℝ) ≤ (2 : ℝ) ^ depth := by
    exact_mod_cast (card_wordsAtDepth depth ▸ Finset.card_le_card (occupiedWords_subset hdepth))
  rw [card_occupiedWords hcode hdepth] at hcard
  exact le_of_mul_le_mul_left (hcard.trans_eq (mul_one _).symm) (by positivity)

private theorem exists_prefixCode_of_kraftSum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (len : ι → ℕ) (h : kraftSum s len ≤ 1) :
    ∃ code : ι → List Bool,
      (∀ i ∈ s, (code i).length = len i) ∧ IsPrefixCodeOn s code := by
  revert h
  refine Finset.strongInductionOn s ?_
  intro s ih h
  by_cases hnonempty : s.Nonempty
  · obtain ⟨last, hlast, hlongest⟩ := Finset.exists_max_image s len hnonempty
    let shorter := s.erase last
    have hinsert : insert last shorter = s := Finset.insert_erase hlast
    have hnotmem : last ∉ shorter := Finset.notMem_erase last s
    have hsum : kraftSum shorter len + (1 / 2 : ℝ) ^ len last = kraftSum s len := by
      rw [← hinsert]
      simp [kraftSum, Finset.sum_insert hnotmem, add_comm]
    have hshort : kraftSum shorter len ≤ 1 := by
      linarith [show 0 ≤ (1 / 2 : ℝ) ^ len last by positivity]
    obtain ⟨code, hlength, hprefix⟩ := ih shorter (Finset.erase_ssubset hlast) hshort
    have hdepth : ∀ i ∈ shorter, (code i).length ≤ len last := fun i hi =>
      (hlength i hi).le.trans (hlongest i (Finset.mem_of_mem_erase hi))
    have hweights : kraftSum shorter (fun i => (code i).length) = kraftSum shorter len :=
      Finset.sum_congr rfl fun i hi => by simp only [hlength i hi]
    have hspace :
        ((occupiedWords shorter code (len last)).card : ℝ) + 1 ≤ (2 : ℝ) ^ len last := by
      have hscale := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) ^ len last by positivity)
      rw [← hsum, mul_add, scale_weight le_rfl, Nat.sub_self, pow_zero, mul_one] at hscale
      rw [card_occupiedWords hprefix hdepth, hweights]
      exact hscale
    have hstrict : (occupiedWords shorter code (len last)).card < (wordsAtDepth (len last)).card := by
      rw [card_wordsAtDepth]
      exact_mod_cast (show ((occupiedWords shorter code (len last)).card : ℝ) <
        (2 : ℝ) ^ len last by linarith)
    obtain ⟨w, hw, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
    have hwlen := mem_wordsAtDepth.mp hw
    have hfree (i : ι) (hi : i ∈ shorter) : ¬ code i <+: w := by
      intro hp
      apply hfresh
      exact Finset.mem_biUnion.mpr
        ⟨i, hi, (mem_wordExtensions (hdepth i hi)).mpr ⟨hp, hwlen⟩⟩
    have hfreeRev (i : ι) (hi : i ∈ shorter) : ¬ w <+: code i := by
      intro hp
      have hbound : (code i).length ≤ w.length := hwlen ▸ hdepth i hi
      apply hfree i hi
      rw [hp.eq_of_length_le hbound]
    refine ⟨Function.update code last w, ?_, ?_⟩
    · intro i hi
      by_cases hilast : i = last
      · subst i
        simpa using hwlen
      · simpa [Function.update_of_ne hilast] using hlength i (Finset.mem_erase.mpr ⟨hilast, hi⟩)
    · intro i hi j hj hij
      by_cases hilast : i = last
      · subst i
        simpa [Function.update_of_ne hij.symm] using hfreeRev j (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
      · by_cases hjlast : j = last
        · subst j
          simpa [Function.update_of_ne hilast] using hfree i (Finset.mem_erase.mpr ⟨hilast, hi⟩)
        · simpa [Function.update_of_ne hilast, Function.update_of_ne hjlast] using
            hprefix i (Finset.mem_erase.mpr ⟨hilast, hi⟩) j (Finset.mem_erase.mpr ⟨hjlast, hj⟩) hij
  · have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    exact ⟨fun _ => [], by simp [hs, IsPrefixCodeOn]⟩

/-- Math Workspace anchor: #h-dca94d4fa5b01294

Kraft's inequality and its converse for labelled binary prefix codes of prescribed
lengths. The result includes the positive lengths of the textbook, and also the empty
code and the singleton code with the empty word.
-/
theorem kraft_binary {ι : Type*} (s : Finset ι) (len : ι → ℕ) :
    (∃ code : ι → List Bool, (∀ i ∈ s, (code i).length = len i) ∧ IsPrefixCodeOn s code)
      ↔ kraftSum s len ≤ 1 := by
  classical
  constructor
  · rintro ⟨code, hlength, hprefix⟩
    have hweights : kraftSum s (fun i => (code i).length) = kraftSum s len :=
      Finset.sum_congr rfl fun i hi => by simp only [hlength i hi]
    simpa only [hweights] using kraftSum_le_one_of_prefixCode hprefix
  · exact exists_prefixCode_of_kraftSum s len

/-- The code 0, 10, 110, 111 in the worked example of Kraft's theorem. -/
def fourWordCode : Fin 4 → List Bool :=
  ![[false], [true, false], [true, true, false], [true, true, true]]

/-- Math Workspace anchor: #h-0e93abd37607c354

The proposed code realizes the lengths (1, 2, 3, 3). Their Kraft sum is one.
The lengths (1, 1, 2) have Kraft sum 5/4 and have no prefix code.
Two different one-bit words between them prefix all two-bit words.
-/
theorem kraft_examples :
    (∀ i, (fourWordCode i).length = (![1, 2, 3, 3] : Fin 4 → ℕ) i) ∧
      IsPrefixCodeOn Finset.univ fourWordCode ∧
      kraftSum Finset.univ ![1, 2, 3, 3] = 1 ∧
      kraftSum Finset.univ ![1, 1, 2] = 5 / 4 ∧
      (¬ ∃ code : Fin 3 → List Bool,
        (∀ i, (code i).length = (![1, 1, 2] : Fin 3 → ℕ) i) ∧ IsPrefixCodeOn Finset.univ code) ∧
      (∀ a b w : List Bool, a.length = 1 → b.length = 1 → w.length = 2 → a ≠ b →
        a <+: w ∨ b <+: w) := by
  have himpossible : kraftSum Finset.univ ![1, 1, 2] = 5 / 4 := by
    norm_num [kraftSum, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_, himpossible, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i _ j _
    fin_cases i <;> fin_cases j <;> decide
  · norm_num [kraftSum, Fin.sum_univ_succ]
  · rintro ⟨code, hlength, hprefix⟩
    have h := (kraft_binary Finset.univ ![1, 1, 2]).mp
      ⟨code, fun i _ => hlength i, hprefix⟩
    rw [himpossible] at h
    norm_num at h
  · intro a b w ha hb hw
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hb
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hw
    cases x <;> cases y <;> cases u <;> cases v <;> decide

end

end MathLibrary.InformationTheory.PrefixCoding
