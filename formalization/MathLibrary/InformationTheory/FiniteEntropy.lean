import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite Shannon entropy in bits

A finite law is a Mathlib `PMF`. Taking its real masses is lossless since no mass can be infinite.
Conditional laws are constructed only for rows of positive mass.
-/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α β γ : Type*}

/-- The Shannon entropy of a finite probability law, in bits. -/
def entropy [Fintype α] (p : PMF α) : ℝ :=
  (∑ a, Real.negMulLog (p a).toReal) / Real.log 2

/-- The real masses of a finite Mathlib probability mass function sum to one. -/
theorem sum_mass_toReal [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have total : (∑ a, p a) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), total, ENNReal.toReal_one]

private theorem atom_entropy_nonneg (p : PMF α) (a : α) :
    0 ≤ Real.negMulLog (p a).toReal := by
  exact Real.negMulLog_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using p.coe_le_one a))

theorem entropy_nonneg [Fintype α] (p : PMF α) : 0 ≤ entropy p :=
  div_nonneg (Finset.sum_nonneg fun a _ => atom_entropy_nonneg p a) (Real.log_nonneg (by norm_num))

/-- A finite law has zero entropy precisely when it is concentrated at one label. -/
theorem entropy_eq_zero_iff [Fintype α] (p : PMF α) : entropy p = 0 ↔ ∃ a, p a = 1 := by
  classical
  have logTwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor
  · intro h
    have hsum := (div_eq_zero_iff.mp h).resolve_right logTwo
    obtain ⟨a, ha⟩ := p.support_nonempty
    have hpos := ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => atom_entropy_nonneg p b).mp
      hsum a (Finset.mem_univ a)
    rw [Real.negMulLog, mul_eq_zero, neg_eq_zero] at hz
    refine ⟨a, (ENNReal.toReal_eq_one_iff _).mp ?_⟩
    by_contra hx
    exact Real.log_ne_zero_of_pos_of_ne_one hpos hx (hz.resolve_left hpos.ne')
  · rintro ⟨a, ha⟩
    have hs := (p.apply_eq_one_iff a).mp ha
    unfold entropy
    rw [Finset.sum_eq_zero, zero_div]
    intro b _
    by_cases hb : b = a
    · simp [hb, ha]
    · have hzero : p b = 0 := (p.apply_eq_zero_iff b).mpr (by simpa [hs] using hb)
      simp [hzero]

/-- Relabeling every possible outcome bijectively leaves its entropy unchanged. -/
theorem entropy_map_equiv [Fintype α] [Fintype β] (e : α ≃ β) (p : PMF α) :
    entropy (p.map e) = entropy p := by
  classical
  have mass (a : α) : p.map e (e a) = p a := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  unfold entropy
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  simpa using congrArg (fun q : ℝ≥0∞ => Real.negMulLog q.toReal) (mass (e.symm b))

/-- Projecting a finite joint law onto the first coordinate sums each row. -/
theorem fst_mass [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α) :
    p.map Prod.fst a = ∑ b, p (a, b) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Projecting a finite joint law onto the second coordinate sums each column. -/
theorem snd_mass [Fintype α] [Fintype β] (p : PMF (α × β)) (b : β) :
    p.map Prod.snd b = ∑ a, p (a, b) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- The law of the second coordinate at a supported value of the first. -/
def conditionalRow [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α)
    (ha : p.map Prod.fst a ≠ 0) : PMF β :=
  PMF.normalize (fun b => p (a, b))
    (by rwa [tsum_fintype, ← fst_mass])
    (by rw [tsum_fintype, ← fst_mass]; exact (p.map Prod.fst).apply_ne_top a)

theorem conditionalRow_mass [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α)
    (ha : p.map Prod.fst a ≠ 0) (b : β) :
    conditionalRow p a ha b = p (a, b) / p.map Prod.fst a := by
  rw [conditionalRow, PMF.normalize_apply, tsum_fintype, ← fst_mass, div_eq_mul_inv]

/-- Average conditional entropy of the second coordinate given the first.
The branch for a null row is zero and does not provide a conditional distribution. -/
def conditionalEntropy [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ := by
  classical
  exact ∑ a, if ha : p.map Prod.fst a ≠ 0 then
    (p.map Prod.fst a).toReal * entropy (conditionalRow p a ha) else 0

theorem conditionalEntropy_nonneg [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ conditionalEntropy p := by
  classical
  unfold conditionalEntropy
  refine Finset.sum_nonneg fun a _ => ?_
  split
  · exact mul_nonneg ENNReal.toReal_nonneg (entropy_nonneg _)
  · exact le_rfl

theorem cell_le_fst [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α) (b : β) :
    p (a, b) ≤ p.map Prod.fst a := by
  rw [fst_mass]
  exact Finset.single_le_sum (f := fun y => p (a, y)) (fun _ _ => zero_le _) (Finset.mem_univ b)

private theorem row_entropy [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α) :
    (∑ b, Real.negMulLog (p (a, b)).toReal) / Real.log 2 =
      Real.negMulLog (p.map Prod.fst a).toReal / Real.log 2 +
        (if ha : p.map Prod.fst a ≠ 0 then
          (p.map Prod.fst a).toReal * entropy (conditionalRow p a ha) else 0) := by
  classical
  by_cases ha : p.map Prod.fst a = 0
  · have hz (b : β) : p (a, b) = 0 :=
      le_antisymm (ha ▸ cell_le_fst p a b) (zero_le _)
    simp [ha, hz]
  · have hm := ENNReal.toReal_pos ha ((p.map Prod.fst).apply_ne_top a)
    have factor (b : β) : (p (a, b)).toReal =
        (p.map Prod.fst a).toReal * (conditionalRow p a ha b).toReal := by
      rw [conditionalRow_mass, ENNReal.toReal_div, mul_comm, div_mul_cancel₀ _ hm.ne']
    calc
      _ = (∑ b, ((conditionalRow p a ha b).toReal * Real.negMulLog (p.map Prod.fst a).toReal +
              (p.map Prod.fst a).toReal * Real.negMulLog (conditionalRow p a ha b).toReal)) /
            Real.log 2 := by
          congr 1
          exact Finset.sum_congr rfl fun b _ => by rw [factor b, Real.negMulLog_mul]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_mass_toReal, one_mul,
          add_div, dif_pos ha, entropy, mul_div_assoc]

/-- Shannon's chain rule for a finite joint law, with no independence assumption. -/
theorem entropy_pair_chain [Fintype α] [Fintype β] (p : PMF (α × β)) :
    entropy p = entropy (p.map Prod.fst) + conditionalEntropy p := by
  classical
  calc
    entropy p = ∑ a, (∑ b, Real.negMulLog (p (a, b)).toReal) / Real.log 2 := by
      unfold entropy
      rw [Fintype.sum_prod_type]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by
      simp_rw [row_entropy]
      rw [Finset.sum_add_distrib]
      simp only [entropy, conditionalEntropy, div_eq_mul_inv, Finset.sum_mul]

/-- Revealing the second coordinate first gives the same joint entropy. -/
theorem entropy_pair_chain_swap [Fintype α] [Fintype β] (p : PMF (α × β)) :
    entropy p = entropy (p.map Prod.snd) + conditionalEntropy (p.map Prod.swap) := by
  have h := entropy_pair_chain (p.map (Equiv.prodComm α β))
  rw [entropy_map_equiv, PMF.map_comp] at h
  exact h

/-- Pair first, then reveal the third coordinate of an arbitrary finite joint law. -/
theorem entropy_triple_chain [Fintype α] [Fintype β] [Fintype γ] (p : PMF ((α × β) × γ)) :
    entropy p = entropy ((p.map Prod.fst).map Prod.fst) +
      conditionalEntropy (p.map Prod.fst) + conditionalEntropy p := by
  rw [entropy_pair_chain p, entropy_pair_chain (p.map Prod.fst)]

end

end MathLibrary.InformationTheory
