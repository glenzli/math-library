import MathLibrary.GeometricMeasureTheory.CantorGeometry.CantorCylinders
import MathLibrary.GeometricMeasureTheory.BoxCovers.DiameterCoveringNumber
import MathLibrary.GeometricMeasureTheory.RestrictedBinary.RestrictedBinaryGridCount

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MathLibrary.Analysis.Whitney
open scoped ENNReal

private def ternaryBit (d : Fin 2) : Bool := decide (d ≠ 0)

private def ternaryDigit (d : Fin 2) : Fin 3 := cond (ternaryBit d) 2 0

private theorem ternaryBit_injective : Function.Injective ternaryBit := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private theorem ternaryDigit_val (d : Fin 2) :
    ((ternaryDigit d : ℕ) : ℝ) = cond (ternaryBit d) 2 0 := by
  fin_cases d <;> norm_num [ternaryDigit, ternaryBit]

private noncomputable def ternaryValue (a : ℕ → Fin 2) : ℝ :=
  Real.ofDigits (fun j => ternaryDigit (a j))

private theorem ternaryValue_zero : ternaryValue (fun _ => 0) = 0 := by
  simp [ternaryValue, ternaryDigit, ternaryBit, Real.ofDigits, Real.ofDigitsTerm]

private theorem ternaryValue_one : ternaryValue (fun _ => 1) = 1 := by
  simpa [ternaryValue, ternaryDigit, ternaryBit] using Real.ofDigits_const_last_eq_one' (by decide : 1 < 3)

/-- All ternary sums using zero and two and allowing a nonzero digit only at
positions in `S`. The binary choice at index `j` specifies position `j + 1`.

Math Workspace anchor: h-f9b136a38aa9340b
-/
def restrictedTernarySet (S : Set ℕ) : Set ℝ := ternaryValue '' restrictedBinarySequences S

/-- The unfolding into the original weighted series, with the permitted and
fixed digits specified at each positive position.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem mem_restrictedTernarySet_iff {S : Set ℕ} {x : ℝ} :
    x ∈ restrictedTernarySet S ↔
      ∃ a : ℕ → Fin 3, (∀ j, a j = 0 ∨ a j = 2) ∧ (∀ j, j + 1 ∉ S → a j = 0) ∧
        x = ∑' j, ((a j : ℕ) : ℝ) / (3 : ℝ)^(j + 1) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun j => ternaryDigit (a j), ?_, ?_, ?_⟩
    · intro j
      change ternaryDigit (a j) = 0 ∨ ternaryDigit (a j) = 2
      generalize a j = d
      fin_cases d <;> decide
    · intro j hj
      change ternaryDigit (a j) = 0
      rw [ha j hj]
      decide
    · simp only [ternaryValue, Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv, Nat.cast_ofNat]
  · rintro ⟨a, hd, ha, rfl⟩
    classical
    let bits (j : ℕ) : Fin 2 := if a j = 0 then 0 else 1
    have hBit (j : ℕ) : ternaryDigit (bits j) = a j := by
      rcases hd j with h | h <;> simp [bits, ternaryDigit, ternaryBit, h]
    refine ⟨bits, fun j hj => if_pos (ha j hj), ?_⟩
    simp only [ternaryValue, hBit, Real.ofDigits, Real.ofDigitsTerm, Nat.cast_ofNat, div_eq_mul_inv]

/-- The all-zero choice gives the point zero, and all allowed values lie in the
closed real unit interval.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem restrictedTernarySet_zero_mem_subset_unit (S : Set ℕ) :
    0 ∈ restrictedTernarySet S ∧ restrictedTernarySet S ⊆ Icc 0 1 := by
  refine ⟨⟨fun _ => 0, fun _ _ => rfl, ternaryValue_zero⟩, ?_⟩
  rintro x ⟨a, _, rfl⟩
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private def ternaryWord {n : ℕ} (p : Fin n → Fin 2) : List Bool :=
  List.ofFn (fun i => ternaryBit (p i))

private theorem ternaryWord_length {n : ℕ} (p : Fin n → Fin 2) :
    (ternaryWord p).length = n := List.length_ofFn

/-- The actual finite ternary sum for a permitted prefix of length `n`.

Math Workspace anchor: h-f9b136a38aa9340b
-/
noncomputable def restrictedTernaryPrefixLeft {S : Set ℕ} {n : ℕ}
    (p : RestrictedBinaryPrefix S n) : ℝ := cantorPrefixValue 3 (ternaryWord p.val) 0

private theorem ternary_prefix_eq_sum {n : ℕ} (p : Fin n → Fin 2) :
    cantorPrefixValue 3 (ternaryWord p) 0 =
      ∑ i : Fin n, ((ternaryDigit (p i) : ℕ) : ℝ) / (3 : ℝ)^(i.val + 1) := by
  rw [cantor_prefix_three_eq_digit_sum, mul_zero, add_zero]
  refine Finset.sum_equiv (finCongr (ternaryWord_length p)) (by simp) ?_
  intro i _
  simp only [ternaryWord, List.get_eq_getElem, List.getElem_ofFn, ternaryDigit_val]
  rfl

private theorem ternary_value_eq_prefix_add_tail (a : ℕ → Fin 2) (n : ℕ) :
    ternaryValue a = cantorPrefixValue 3 (ternaryWord (fun i : Fin n => a i)) 0 +
      (3⁻¹ : ℝ)^n * ternaryValue (fun i => a (i+n)) := by
  rw [ternary_prefix_eq_sum, ternaryValue,
    Real.ofDigits_eq_sum_add_ofDigits (fun j => ternaryDigit (a j)) n, inv_pow]
  congr 1
  simp only [Real.ofDigitsTerm, div_eq_mul_inv, Nat.cast_ofNat]
  exact (Fin.sum_univ_eq_sum_range (fun j => ((ternaryDigit (a j) : ℕ) : ℝ) *
    ((3 : ℝ) ^ (j + 1))⁻¹) n).symm

/-- The all-two ternary tail following position `n` has total weight `3⁻ⁿ`.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem ternary_maximal_tail_weight (n : ℕ) :
    (∑' i : ℕ, (2 : ℝ) / (3 : ℝ)^(i + n + 1)) = (3⁻¹ : ℝ)^n := by
  have hOne : (∑' i : ℕ, (2 : ℝ) / (3 : ℝ)^(i + 1)) = 1 := by
    simpa [ternaryValue, ternaryDigit, ternaryBit, Real.ofDigits, Real.ofDigitsTerm, div_eq_mul_inv] using
      ternaryValue_one
  calc
    _ = ∑' i : ℕ, (3⁻¹ : ℝ)^n * ((2 : ℝ) / (3 : ℝ)^(i + 1)) := by
      apply tsum_congr
      intro i
      rw [show i+n+1 = n+(i+1) by omega, pow_add, inv_pow]
      ring
    _ = _ := by rw [tsum_mul_left, hOne, mul_one]

private theorem ternary_retained_interval_eq_left {n : ℕ} (p : Fin n → Fin 2) :
    cantorRetainedInterval (ternaryWord p) = Icc (cantorPrefixValue 3 (ternaryWord p) 0)
      (cantorPrefixValue 3 (ternaryWord p) 0 + (3⁻¹ : ℝ)^n) := by
  rw [cantor_retained_interval_eq_Icc_digit_sum, cantor_prefix_three_eq_digit_sum (ternaryWord p) 0]
  simp only [mul_zero, add_zero, ternaryWord_length]

private theorem ternary_value_mem_prefix_interval (a : ℕ → Fin 2) (n : ℕ) :
    ternaryValue a ∈ cantorRetainedInterval (ternaryWord (fun i : Fin n => a i)) := by
  rw [ternary_retained_interval_eq_left, ternary_value_eq_prefix_add_tail a n]
  have hNonneg : 0 ≤ ternaryValue (fun i => a (i+n)) := Real.ofDigits_nonneg _
  have hLeOne : ternaryValue (fun i => a (i+n)) ≤ 1 := Real.ofDigits_le_one _
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hNonneg), add_le_add le_rfl ?_⟩
  exact mul_le_of_le_one_right (by positivity) hLeOne

/-- Extending an allowed finite word by zeros gives its actual endpoint in the
restricted set.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem restrictedTernaryPrefixLeft_mem {S : Set ℕ} {n : ℕ} (p : RestrictedBinaryPrefix S n) :
    restrictedTernaryPrefixLeft p ∈ restrictedTernarySet S := by
  obtain ⟨a, ha, hPre, hTail⟩ := restrictedBinaryPrefix_extends_by_zero p
  have hPrefix : (fun i : Fin n => a i.val) = p.val := funext hPre
  have hZero : (fun i => a (i+n)) = fun _ => 0 := funext fun i => hTail _ (by omega)
  refine ⟨a, ha, ?_⟩
  rw [ternary_value_eq_prefix_add_tail a n, hPrefix, hZero, ternaryValue_zero, mul_zero, add_zero]
  rfl

/-- The closed intervals with the true allowed prefix left endpoints give a
cover at scale `3⁻ⁿ`, one interval per allowed word.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem exists_restrictedTernary_level_interval_cover (S : Set ℕ) (n : ℕ) :
    ∃ e : Fin (2 ^ restrictedBinaryPositionCount S n) ≃ RestrictedBinaryPrefix S n,
      DiameterCover ((3⁻¹ : ℝ)^n) (restrictedTernarySet S) (fun j =>
        Icc (restrictedTernaryPrefixLeft (e j))
          (restrictedTernaryPrefixLeft (e j) + (3⁻¹ : ℝ)^n)) := by
  classical
  letI : Finite (RestrictedBinaryPrefix S n) :=
    Finite.of_injective (fun p : RestrictedBinaryPrefix S n => p.val) Subtype.val_injective
  letI : Fintype (RestrictedBinaryPrefix S n) := Fintype.ofFinite _
  let e := (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans
    (card_restrictedBinaryPrefix S n))).symm
  refine ⟨e, ?_, ?_⟩
  · rintro x ⟨a, ha, rfl⟩
    let p : RestrictedBinaryPrefix S n := ⟨fun i => a i.val, fun i hi => ha i.val hi⟩
    have hx := ternary_value_mem_prefix_interval a n
    rw [ternary_retained_interval_eq_left] at hx
    exact mem_iUnion.2 ⟨e.symm p, by simpa only [e.apply_symm_apply] using hx⟩
  · intro j
    have hScale : 0 ≤ (3⁻¹ : ℝ)^n := by positivity
    refine ⟨⟨_, le_rfl, le_add_of_nonneg_right hScale⟩, ?_⟩
    rw [Real.ediam_Icc, add_sub_cancel_left]

private def padTernaryPrefix {n : ℕ} (p : Fin n → Fin 2) (tail : Fin 2) (i : ℕ) : Fin 2 :=
  if hi : i < n then p ⟨i, hi⟩ else tail

private theorem paddedTernaryPrefix_take {m n : ℕ} (p : Fin n → Fin 2) (tail : Fin 2) (hm : m ≤ n) :
    (fun i : Fin m => padTernaryPrefix p tail i.val) = fun i : Fin m => p ⟨i.val, i.isLt.trans_le hm⟩ :=
  funext fun i => dif_pos (i.isLt.trans_le hm)

private theorem ternaryValue_padPrefix {S : Set ℕ} {n : ℕ} (p : RestrictedBinaryPrefix S n)
    (tail : Fin 2) :
    ternaryValue (padTernaryPrefix p.val tail) =
      restrictedTernaryPrefixLeft p + (3⁻¹ : ℝ)^n * ternaryValue (fun _ => tail) := by
  rw [ternary_value_eq_prefix_add_tail _ n, paddedTernaryPrefix_take _ _ le_rfl]
  have hTail : (fun i => padTernaryPrefix p.val tail (i + n)) = fun _ => tail :=
    funext fun i => dif_neg (by omega)
  rw [hTail]
  rfl

private theorem restrictedTernaryPrefixLeft_gap_of_le {S : Set ℕ} {n : ℕ}
    {p q : RestrictedBinaryPrefix S n} {j : Fin n} (hj : p.val j ≠ q.val j)
    (hOrder : restrictedTernaryPrefixLeft p ≤ restrictedTernaryPrefixLeft q) :
    (3⁻¹ : ℝ)^(j.val + 1) + (3⁻¹ : ℝ)^n ≤
      dist (restrictedTernaryPrefixLeft p) (restrictedTernaryPrefixLeft q) := by
  let m := j.val + 1
  have hm : m ≤ n := j.isLt
  let trunc (u : RestrictedBinaryPrefix S n) (i : Fin m) := u.val ⟨i, i.isLt.trans_le hm⟩
  let wp := ternaryWord (trunc p)
  let wq := ternaryWord (trunc q)
  have hWords : wp ≠ wq := by
    intro heq
    have hBit := congrFun (List.ofFn_injective heq) (⟨j.val, by omega⟩ : Fin m)
    exact hj (ternaryBit_injective hBit)
  have hpLeft := ternary_value_mem_prefix_interval (padTernaryPrefix p.val 0) m
  rw [ternaryValue_padPrefix, ternaryValue_zero, mul_zero, add_zero, paddedTernaryPrefix_take _ _ hm] at hpLeft
  have hpRight := ternary_value_mem_prefix_interval (padTernaryPrefix p.val 1) m
  rw [ternaryValue_padPrefix, ternaryValue_one, mul_one, paddedTernaryPrefix_take _ _ hm] at hpRight
  have hqLeft := ternary_value_mem_prefix_interval (padTernaryPrefix q.val 0) m
  rw [ternaryValue_padPrefix, ternaryValue_zero, mul_zero, add_zero, paddedTernaryPrefix_take _ _ hm] at hqLeft
  have hWidth : 0 < (3⁻¹ : ℝ)^m := by positivity
  have hpBefore : restrictedTernaryPrefixLeft p + (3⁻¹ : ℝ)^n ≤ restrictedTernaryPrefixLeft q := by
    by_contra! hOverlap
    have hCommon : restrictedTernaryPrefixLeft q ∈ cantorRetainedInterval wp := by
      rw [show cantorRetainedInterval wp = _ from ternary_retained_interval_eq_left (trunc p)]
      rw [ternary_retained_interval_eq_left] at hpLeft hpRight
      exact ⟨hpLeft.1.trans hOrder, hOverlap.le.trans hpRight.2⟩
    have hGap := cantor_retained_interval_separation
      ((ternaryWord_length (trunc p)).trans (ternaryWord_length (trunc q)).symm) hWords hCommon hqLeft
    rw [dist_self, show wp.length = m from ternaryWord_length (trunc p)] at hGap
    exact hWidth.not_ge hGap
  have hGap := cantor_retained_interval_separation
    ((ternaryWord_length (trunc p)).trans (ternaryWord_length (trunc q)).symm) hWords hpRight hqLeft
  rw [ternaryWord_length] at hGap
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpBefore)] at hGap
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hOrder)]
  linarith only [hGap]

/-- If two allowed prefixes differ in positive position `j + 1`, their left
endpoints are separated by at least `3⁻⁽ʲ⁺¹⁾ + 3⁻ⁿ`. In particular this applies
at the first differing position.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem restrictedTernaryPrefixLeft_gap_at_ne_digit {S : Set ℕ} {n : ℕ}
    {p q : RestrictedBinaryPrefix S n} {j : Fin n} (hj : p.val j ≠ q.val j) :
    (3⁻¹ : ℝ)^(j.val + 1) + (3⁻¹ : ℝ)^n ≤
      dist (restrictedTernaryPrefixLeft p) (restrictedTernaryPrefixLeft q) := by
  rcases le_total (restrictedTernaryPrefixLeft p) (restrictedTernaryPrefixLeft q) with h | h
  · exact restrictedTernaryPrefixLeft_gap_of_le hj h
  · rw [dist_comm]
    exact restrictedTernaryPrefixLeft_gap_of_le hj.symm h

/-- At every level the exact least diameter cover count is the number of
permitted finite words. No diameter cover piece can contain two left endpoints.

Math Workspace anchor: h-f9b136a38aa9340b
-/
theorem restrictedTernary_diameterCoveringNumber_level (S : Set ℕ) (n : ℕ) :
    diameterCoveringNumber ((3⁻¹ : ℝ)^n) (restrictedTernarySet S) = 2 ^ restrictedBinaryPositionCount S n := by
  classical
  obtain ⟨e, hIntervals⟩ := exists_restrictedTernary_level_interval_cover S n
  refine le_antisymm (diameterCoveringNumber_le_of_cover hIntervals) ?_
  have hScale : 0 < (3⁻¹ : ℝ)^n := by positivity
  have hBounded : TotallyBounded (restrictedTernarySet S) :=
    isCompact_Icc.totallyBounded.subset (restrictedTernarySet_zero_mem_subset_unit S).2
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hScale hBounded
  choose ind hInd using fun w : RestrictedBinaryPrefix S n =>
    mem_iUnion.1 (hU.1 (restrictedTernaryPrefixLeft_mem w))
  have hInjective : Function.Injective ind := by
    intro p q hSame
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j : Fin n, p.val j ≠ q.val j := by
      by_contra! hh
      exact hne (Subtype.ext (funext hh))
    have hGap := restrictedTernaryPrefixLeft_gap_at_ne_digit hj
    have hQ : restrictedTernaryPrefixLeft q ∈ U (ind p) := hSame ▸ hInd q
    have hDist := ((diameterCover_iff hScale.le).1 hU).2 (ind p) |>.2
      (restrictedTernaryPrefixLeft p) (hInd p) (restrictedTernaryPrefixLeft q) hQ
    linarith only [hGap, hDist, show 0 < (3⁻¹ : ℝ)^(j.val + 1) by positivity]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (ind ∘ e) (hInjective.comp e.injective)

end MathLibrary.GeometricMeasureTheory
