import MathLibrary.InformationTheory.FiniteMutualInformation
import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.GridCode.Encoder

/-!
# Expected length under a mismatched arithmetic model

The encoder uses the model's actual prefix intervals and shortest fitting
bit words. The source law only weights the resulting lengths.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

variable {β : Type*} [Fintype β]

/-- Cross entropy in bits, with zero-source-mass terms contributing zero. -/
def crossEntropyBits (p q : PMF β) : ℝ :=
  (∑ a, (p a).toReal * (-Real.log (q a).toReal)) / Real.log 2

theorem crossEntropyBits_eq_logb_sum (p q : PMF β) :
    crossEntropyBits p q = ∑ a, (p a).toReal * (-Real.logb 2 (q a).toReal) := by
  rw [crossEntropyBits, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Real.logb, div_eq_mul_inv]
  ring

/-- The source entropy and finite relative entropy equal cross entropy. -/
theorem crossEntropyBits_eq_entropy_add_kl (p q : PMF β) (hs : p.support ⊆ q.support) :
    crossEntropyBits p q = entropy p + (klDivergence p q).toReal := by
  rw [crossEntropyBits, entropy, klDivergence_toReal p q hs, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : p a = 0
  · simp [ha, Real.negMulLog]
  · have hq := (q.mem_support_iff a).mp (hs ((p.mem_support_iff a).mpr ha))
    have hp' := ENNReal.toReal_pos ha (p.apply_ne_top a)
    have hq' := ENNReal.toReal_pos hq (q.apply_ne_top a)
    rw [Real.negMulLog, Real.log_div hp'.ne' hq'.ne']
    ring

namespace FiniteBlockLaw

variable {α : Type*} [Fintype α] {n : ℕ}

/-- Represent a finite probability mass function as a fixed-length block law. -/
def ofPMF (p : PMF (Fin n → α)) : FiniteBlockLaw α n :=
  ⟨fun w => (p w).toReal, fun _ => ENNReal.toReal_nonneg, sum_mass_toReal p⟩

theorem ofPMF_conditional_mass [Nonempty α] (p : PMF (Fin n → α)) (w : Fin n → α) :
    (ofPMF p).conditionals.mass (List.ofFn w) = (p w).toReal := by
  rw [(ofPMF p).conditional_mass_eq_prefixMass _ (by simp), (ofPMF p).prefixMass_full]
  rfl

end FiniteBlockLaw

section Length

variable {α : Type*} [Fintype α] [Nonempty α] [LinearOrder α] {n : ℕ}

/-- Expected bit length when p generates the block and the encoder uses q. -/
def expectedBlockLength (p q : PMF (Fin n → α)) : ℝ :=
  ∑ w, (p w).toReal * ((FiniteBlockLaw.ofPMF q).conditionals.codeLength (List.ofFn w) : ℝ)

theorem blockLength_bounds (q : PMF (Fin n → α)) (w : Fin n → α) (hq : q w ≠ 0) :
    let len : ℝ := (FiniteBlockLaw.ofPMF q).conditionals.codeLength (List.ofFn w);
    -Real.logb 2 (q w).toReal ≤ len ∧ len < -Real.logb 2 (q w).toReal + 2 := by
  have hm := FiniteBlockLaw.ofPMF_conditional_mass q w
  have hp : 0 < (FiniteBlockLaw.ofPMF q).conditionals.mass (List.ofFn w) := by
    rw [hm]
    exact ENNReal.toReal_pos hq (q.apply_ne_top w)
  simpa only [hm] using (FiniteBlockLaw.ofPMF q).conditionals.codeLength_bounds (List.ofFn w) hp

/-- Every source-supported word has less than two excess bits over its model
information, so its expectation has the same strict bound. -/
theorem expectedBlockLength_crossEntropy (p q : PMF (Fin n → α)) (hs : p.support ⊆ q.support) :
    crossEntropyBits p q ≤ expectedBlockLength p q ∧
      expectedBlockLength p q < crossEntropyBits p q + 2 := by
  let len (w : Fin n → α) : ℝ := (FiniteBlockLaw.ofPMF q).conditionals.codeLength (List.ofFn w)
  let ideal (w : Fin n → α) : ℝ := -Real.logb 2 (q w).toReal
  have localBounds (w : Fin n → α) (hp : p w ≠ 0) :
      ideal w ≤ len w ∧ len w < ideal w + 2 :=
    blockLength_bounds q w ((q.mem_support_iff w).mp (hs ((p.mem_support_iff w).mpr hp)))
  rw [crossEntropyBits_eq_logb_sum]
  refine ⟨Finset.sum_le_sum (fun w _ => ?_), ?_⟩
  · by_cases hp : p w = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_left (localBounds w hp).1 ENNReal.toReal_nonneg
  · change (∑ w, (p w).toReal * len w) < (∑ w, (p w).toReal * ideal w) + 2
    have hstrict (w : Fin n → α) (hp : p w ≠ 0) :
        (p w).toReal * len w < (p w).toReal * (ideal w + 2) :=
      mul_lt_mul_of_pos_left (localBounds w hp).2 (ENNReal.toReal_pos hp (p.apply_ne_top w))
    calc
      _ < ∑ w, (p w).toReal * (ideal w + 2) := by
        refine Finset.sum_lt_sum (fun w _ => ?_) ?_
        · by_cases hp : p w = 0
          · simp [hp]
          · exact (hstrict w hp).le
        · obtain ⟨w, hw⟩ := p.support_nonempty
          exact ⟨w, Finset.mem_univ _, hstrict w ((p.mem_support_iff w).mp hw)⟩
      _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass_toReal, one_mul]

/-- Math Workspace anchor: #h-00fd47fd1777f706

The actual mean arithmetic code length for a finite block lies between
source entropy plus relative entropy and that quantity plus two bits.
The upper inequality is strict.
-/
theorem arithmetic_model_mismatch (p q : PMF (Fin n → α)) (hs : p.support ⊆ q.support) :
    entropy p + (klDivergence p q).toReal ≤ expectedBlockLength p q ∧
      expectedBlockLength p q < entropy p + (klDivergence p q).toReal + 2 := by
  simpa only [crossEntropyBits_eq_entropy_add_kl p q hs] using expectedBlockLength_crossEntropy p q hs

end Length

namespace ConditionalTable

variable {α : Type*} [Fintype α]

/-- Sum of the conditional information lengths along the shared history. -/
def informationFrom (Q : ConditionalTable α) : List α → List α → ℝ
  | _, [] => 0
  | h, a :: rest =>
      -Real.logb 2 (Q.probability h a) + Q.informationFrom (h ++ [a]) rest

theorem neg_log_massFrom_eq_information (Q : ConditionalTable α) (h w : List α)
    (hp : 0 < Q.massFrom h w) : -Real.logb 2 (Q.massFrom h w) = Q.informationFrom h w := by
  induction w generalizing h with
  | nil => simp [massFrom, informationFrom]
  | cons a rest ih =>
    change 0 < Q.probability h a * Q.massFrom (h ++ [a]) rest at hp
    have ha : 0 < Q.probability h a := by
      by_contra! hbad
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hbad (Q.massFrom_nonneg _ _))) hp
    have ht : 0 < Q.massFrom (h ++ [a]) rest := by
      by_contra! hbad
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Q.nonneg h a) hbad)) hp
    rw [massFrom, Real.logb_mul ha.ne' ht.ne', neg_add, ih _ ht, informationFrom]

end ConditionalTable

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
