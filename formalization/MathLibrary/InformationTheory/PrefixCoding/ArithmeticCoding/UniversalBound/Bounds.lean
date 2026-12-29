import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.UniversalBound.Types

/-!
# The universal redundancy bound for add-one arithmetic coding
-/

open scoped BigOperators ENNReal

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

variable {α : Type*} [Fintype α]

theorem ConditionalTable.sum_massFrom_words (Q : ConditionalTable α) (h : List α) (n : ℕ) :
    ∑ w : Fin n → α, Q.massFrom h (List.ofFn w) = 1 := by
  induction n generalizing h with
  | zero => simp [List.ofFn_zero, ConditionalTable.massFrom]
  | succ n ih =>
      calc
        _ = ∑ z : α × (Fin n → α), Q.massFrom h (z.1 :: List.ofFn z.2) := by
          symm
          refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α)) _ _ ?_
          rintro ⟨a, w⟩
          change Q.massFrom h (a :: List.ofFn w) = Q.massFrom h (List.ofFn (Fin.cons a w))
          rw [List.ofFn_cons]
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [ConditionalTable.massFrom, ← Finset.mul_sum, ih, mul_one, Q.total]

/-- The product of the successive conditional probabilities defines a block PMF. -/
def ConditionalTable.blockPMF (Q : ConditionalTable α) (n : ℕ) : PMF (Fin n → α) :=
  PMF.ofFintype (fun w => ENNReal.ofReal (Q.mass (List.ofFn w))) (by
    change (∑ w : Fin n → α, ENNReal.ofReal (Q.massFrom [] (List.ofFn w))) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => Q.massFrom_nonneg [] (List.ofFn w))]
    rw [Q.sum_massFrom_words, ENNReal.ofReal_one])

theorem ConditionalTable.blockPMF_mass (Q : ConditionalTable α) {n : ℕ} (w : Fin n → α) :
    (Q.blockPMF n w).toReal = Q.mass (List.ofFn w) :=
  ENNReal.toReal_ofReal (Q.massFrom_nonneg [] (List.ofFn w))

private theorem crossEntropy_self {β : Type*} [Fintype β] (p : PMF β) :
    crossEntropyBits p p = entropy p := by
  rw [crossEntropyBits_eq_entropy_add_kl p p (fun _ ha => ha),
    (klDivergence_eq_zero_iff p p).mpr rfl, ENNReal.toReal_zero, add_zero]

theorem iid_entropy_eq_mul (p : PMF α) (n : ℕ) :
    entropy (iidLaw p n) = (n : ℝ) * entropy p := by
  simpa only [crossEntropy_self] using crossEntropyBits_iid p p (fun _ ha => ha) n

variable [Nonempty α]

theorem arithmeticTypeCount_log_le (n : ℕ) :
    Real.logb 2 (arithmeticTypeCount α n : ℝ) ≤
      (Fintype.card α - 1 : ℕ) * Real.logb 2 ((n : ℝ) + 1) := by
  have ht : 0 < (arithmeticTypeCount α n : ℝ) := by exact_mod_cast arithmeticTypeCount_pos (α := α) n
  have hb : (arithmeticTypeCount α n : ℝ) ≤ ((n : ℝ) + 1) ^ (Fintype.card α - 1) := by
    exact_mod_cast arithmeticTypeCount_le (α := α) n
  simpa only [Real.logb_pow] using Real.logb_le_logb_of_le (b := 2) (by norm_num) ht hb

variable [LinearOrder α]

/-- Mean actual shortest arithmetic bit length under the independent source. -/
def addOneExpectedLength (p : PMF α) (n : ℕ) : ℝ :=
  ∑ w : Fin n → α, (iidLaw p n w).toReal *
    ((addOneTable : ConditionalTable α).codeLength (List.ofFn w) : ℝ)

theorem addOne_word_code_upper (p : PMF α) {n : ℕ} (w : Fin n → α)
    (hp : 0 < (iidLaw p n w).toReal) :
    ((addOneTable : ConditionalTable α).codeLength (List.ofFn w) : ℝ) <
      -Real.logb 2 (iidLaw p n w).toReal + Real.logb 2 (arithmeticTypeCount α n : ℝ) + 2 := by
  have ht : 0 < (arithmeticTypeCount α n : ℝ) := by exact_mod_cast arithmeticTypeCount_pos (α := α) n
  have hmodel := addOne_mass_pos (List.ofFn w)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp (iid_mass_le_addOne p w)
  rw [Real.logb_mul ht.ne' hmodel.ne'] at hlog
  have hbits := (addOneTable : ConditionalTable α).codeLength_bounds (List.ofFn w) hmodel
  linarith [hbits.2]

theorem addOne_expected_length_lower (p : PMF α) (n : ℕ) :
    (n : ℝ) * entropy p ≤ addOneExpectedLength p n := by
  let P := iidLaw p n
  let Q : ConditionalTable α := addOneTable
  let q := Q.blockPMF n
  have hs : P.support ⊆ q.support := by
    intro w _
    apply (q.mem_support_iff w).mpr
    intro hzero
    have hm : (q w).toReal = Q.mass (List.ofFn w) := Q.blockPMF_mass w
    rw [hzero, ENNReal.toReal_zero] at hm
    exact (addOne_mass_pos (List.ofFn w)).ne' hm.symm
  calc
    _ = entropy P := (iid_entropy_eq_mul p n).symm
    _ ≤ crossEntropyBits P q := by
      rw [crossEntropyBits_eq_entropy_add_kl P q hs]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [crossEntropyBits_eq_logb_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hm : (q w).toReal = Q.mass (List.ofFn w) := Q.blockPMF_mass w
      rw [hm]
      exact mul_le_mul_of_nonneg_left
        (Q.codeLength_bounds (List.ofFn w) (addOne_mass_pos _)).1 ENNReal.toReal_nonneg

theorem addOne_expected_length_upper (p : PMF α) (n : ℕ) :
    addOneExpectedLength p n < (n : ℝ) * entropy p + (Real.logb 2 (arithmeticTypeCount α n : ℝ) + 2) := by
  let P := iidLaw p n
  let ideal (w : Fin n → α) := -Real.logb 2 (P w).toReal
  let margin := Real.logb 2 (arithmeticTypeCount α n : ℝ) + 2
  have hs (w : Fin n → α) (hw : P w ≠ 0) :
      (P w).toReal * ((addOneTable : ConditionalTable α).codeLength (List.ofFn w) : ℝ) <
        (P w).toReal * (ideal w + margin) := by
    apply mul_lt_mul_of_pos_left _ (ENNReal.toReal_pos hw (P.apply_ne_top _))
    simpa only [ideal, margin, ← add_assoc] using
      addOne_word_code_upper p w (ENNReal.toReal_pos hw (P.apply_ne_top _))
  calc
    _ < ∑ w, (P w).toReal * (ideal w + margin) := by
      refine Finset.sum_lt_sum (fun w _ => ?_) ?_
      · by_cases hw : P w = 0
        · change (P w).toReal * _ ≤ (P w).toReal * _
          simp only [hw, ENNReal.toReal_zero, zero_mul, le_refl]
        · exact (hs w hw).le
      · obtain ⟨w, hw⟩ := P.support_nonempty
        exact ⟨w, Finset.mem_univ _, hs w ((P.mem_support_iff w).mp hw)⟩
    _ = crossEntropyBits P P + margin := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass_toReal, one_mul]
      rw [crossEntropyBits_eq_logb_sum]
    _ = _ := by rw [crossEntropy_self, iid_entropy_eq_mul]

/-- A one-symbol alphabet gives the unit interval and the empty codeword. -/
theorem addOne_singleton_length (hk : Fintype.card α = 1) (w : List α) :
    (addOneTable : ConditionalTable α).codeLength w = 0 := by
  let Q : ConditionalTable α := addOneTable
  have heq := Fintype.card_le_one_iff.mp hk.le
  have hchild (h : List α) (a : α) : Q.child h ArithmeticInterval.unit a = ArithmeticInterval.unit := by
    have hbefore : Finset.univ.filter (fun b : α => b < a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun b _ => by rw [heq b a]; exact lt_irrefl a)
    have hthrough : Finset.univ.filter (fun b : α => b ≤ a) = Finset.univ := by
      ext b
      simp [heq b a]
    rw [ConditionalTable.child, ConditionalTable.before, ConditionalTable.through, hbefore,
      hthrough, Finset.sum_empty, Q.total]
    norm_num [ArithmeticInterval.unit, ArithmeticInterval.width]
  have hregion (h v : List α) : Q.intervalFrom h ArithmeticInterval.unit v = ArithmeticInterval.unit := by
    induction v generalizing h with
    | nil => rfl
    | cons a v ih => rw [ConditionalTable.intervalFrom, hchild, ih]
  have hi : Q.interval w = ArithmeticInterval.unit := hregion [] w
  have he : wordCell [] ⊆ (Q.interval w).region := by
    rw [hi]
    simp [wordCell, dyadicCell, binaryValue, ArithmeticInterval.unit, ArithmeticInterval.region]
  have hp : 0 < Q.mass w := addOne_mass_pos w
  change Q.codeLength w = 0
  rw [ConditionalTable.codeLength, dif_pos hp]
  exact Nat.eq_zero_of_le_zero ((Q.shortestBits_spec w hp).2.1 [] he)

/-- Math Workspace anchor: #h-e54fc7dd7ad08151

The actual add-one arithmetic code has the pointwise universal bound and
mean excess over nH bounded by the logarithm of the number of count vectors
plus two bits. Dropping one coordinate bounds the count term uniformly.
-/
theorem addOne_universal_length (p : PMF α) (n : ℕ) :
    (∀ w : Fin n → α, 0 < (iidLaw p n w).toReal →
      ((addOneTable : ConditionalTable α).codeLength (List.ofFn w) : ℝ) <
        -Real.logb 2 (iidLaw p n w).toReal + Real.logb 2 (arithmeticTypeCount α n : ℝ) + 2) ∧
    0 ≤ addOneExpectedLength p n - (n : ℝ) * entropy p ∧
    addOneExpectedLength p n - (n : ℝ) * entropy p < Real.logb 2 (arithmeticTypeCount α n : ℝ) + 2 ∧
    Real.logb 2 (arithmeticTypeCount α n : ℝ) + 2 ≤
      (Fintype.card α - 1 : ℕ) * Real.logb 2 ((n : ℝ) + 1) + 2 := by
  refine ⟨fun w hw => addOne_word_code_upper p w hw, ?_, ?_, ?_⟩
  · exact sub_nonneg.mpr (addOne_expected_length_lower p n)
  · linarith [addOne_expected_length_upper p n]
  · linarith [arithmeticTypeCount_log_le (α := α) n]

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
