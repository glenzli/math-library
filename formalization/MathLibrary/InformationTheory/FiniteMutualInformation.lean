import MathLibrary.InformationTheory.FiniteEntropy
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite relative entropy and mutual information

The finite label spaces carry their discrete measurable structures. The divergence in bits is
Mathlib's measure-theoretic divergence after change of base. A finite real value is extracted for
mutual information only after the joint support is shown to lie in the product support.
-/

namespace MathLibrary.InformationTheory

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

variable {α β : Type*}

local instance (α : Type*) : MeasurableSpace α := ⊤

local instance (α : Type*) : MeasurableSingletonClass α := ⟨fun _ => trivial⟩

private theorem toMeasure_ac_iff (p q : PMF α) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  constructor
  · intro hab a ha
    have ha' := (p.mem_support_iff a).mp ha
    refine (q.mem_support_iff a).mpr fun hz => ha' ?_
    have hq : q.toMeasure {a} = 0 := by rw [q.toMeasure_apply_singleton a (by trivial), hz]
    simpa only [p.toMeasure_apply_singleton a (by trivial)] using hab hq
  · intro h s hq
    have hd := (q.toMeasure_apply_eq_zero_iff (show MeasurableSet s from trivial)).mp hq
    exact (p.toMeasure_apply_eq_zero_iff (by trivial)).mpr (Disjoint.mono_left h hd)

/-- Extended, nonnegative KL divergence in bits, with infinity retained. -/
def klDivergence (p q : PMF α) : ℝ≥0∞ :=
  _root_.InformationTheory.klDiv p.toMeasure q.toMeasure / ENNReal.ofReal (Real.log 2)

private theorem log_two_weight_ne_zero : ENNReal.ofReal (Real.log 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'

/-- For finite laws the only obstruction to finite divergence is a missing reference atom. -/
theorem klDivergence_ne_top_iff [Fintype α] (p q : PMF α) :
    klDivergence p q ≠ ∞ ↔ p.support ⊆ q.support := by
  rw [← toMeasure_ac_iff]
  constructor
  · intro h
    by_contra hac
    apply h
    rw [klDivergence, _root_.InformationTheory.klDiv_of_not_ac hac]
    exact ENNReal.div_eq_top.mpr (Or.inr ⟨rfl, ENNReal.ofReal_ne_top⟩)
  · intro h
    exact ENNReal.div_ne_top (_root_.InformationTheory.klDiv_ne_top h Integrable.of_finite)
      log_two_weight_ne_zero

theorem klDivergence_eq_zero_iff (p q : PMF α) : klDivergence p q = 0 ↔ p = q := by
  simp only [klDivergence, ENNReal.div_eq_zero_iff, ENNReal.ofReal_ne_top, or_false,
    _root_.InformationTheory.klDiv_eq_zero_iff, PMF.toMeasure_inj]

private theorem rnDeriv_mass_ratio (p q : PMF α) (h : p.toMeasure ≪ q.toMeasure) (a : α)
    (ha : q a ≠ 0) : (p.toMeasure.rnDeriv q.toMeasure a).toReal = (p a).toReal / (q a).toReal := by
  have mass := congrArg (fun μ : Measure α => μ {a})
    (Measure.withDensity_rnDeriv_eq p.toMeasure q.toMeasure h)
  change q.toMeasure.withDensity (p.toMeasure.rnDeriv q.toMeasure) {a} = p.toMeasure {a} at mass
  rw [withDensity_apply _ (by trivial), lintegral_singleton,
    p.toMeasure_apply_singleton a (by trivial), q.toMeasure_apply_singleton a (by trivial)] at mass
  exact (eq_div_iff (ENNReal.toReal_pos ha (q.apply_ne_top a)).ne').mpr
    (by simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal mass)

/-- The finite log-ratio formula in bits. Zero numerator cells contribute zero.
The support assumption ensures that no positive numerator is divided by zero. -/
theorem klDivergence_toReal [Fintype α] (p q : PMF α) (h : p.support ⊆ q.support) :
    (klDivergence p q).toReal =
      (∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2 := by
  have hac := (toMeasure_ac_iff p q).mpr h
  rw [klDivergence, ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    _root_.InformationTheory.toReal_klDiv_of_measure_eq hac (by simp), PMF.integral_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hq := (q.mem_support_iff a).mp (h ((p.mem_support_iff a).mpr ha))
    rw [smul_eq_mul, llr, rnDeriv_mass_ratio p q hac a hq]

/-- Independent product of two finite probability laws. -/
def productLaw [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) : PMF (α × β) :=
  PMF.ofFintype (fun ab => p ab.1 * q ab.2) (by
    have hp : (∑ a, p a) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    have hq : (∑ b, q b) = 1 := by simpa only [tsum_fintype] using q.tsum_coe
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hq, mul_one, hp])

@[simp] theorem productLaw_mass [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) (ab : α × β) :
    productLaw p q ab = p ab.1 * q ab.2 := rfl

theorem productLaw_fst [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) :
    (productLaw p q).map Prod.fst = p := by
  have hq : (∑ b, q b) = 1 := by simpa only [tsum_fintype] using q.tsum_coe
  ext a
  simp only [fst_mass, productLaw_mass, ← Finset.mul_sum, hq, mul_one]

theorem productLaw_snd [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) :
    (productLaw p q).map Prod.snd = q := by
  have hp : (∑ a, p a) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  ext b
  simp only [snd_mass, productLaw_mass, ← Finset.sum_mul, hp, one_mul]

theorem support_joint_subset_product [Fintype α] [Fintype β] (p : PMF (α × β)) :
    p.support ⊆ (productLaw (p.map Prod.fst) (p.map Prod.snd)).support := by
  intro ab hab
  have hx : ab.1 ∈ (p.map Prod.fst).support :=
    (PMF.mem_support_map_iff Prod.fst p ab.1).mpr ⟨ab, hab, rfl⟩
  have hy : ab.2 ∈ (p.map Prod.snd).support :=
    (PMF.mem_support_map_iff Prod.snd p ab.2).mpr ⟨ab, hab, rfl⟩
  simp only [PMF.mem_support_iff, productLaw_mass, ne_eq, mul_eq_zero, not_or] at hx hy ⊢
  exact ⟨hx, hy⟩

/-- The extended divergence defining mutual information is always finite. -/
theorem mutualInformation_finite [Fintype α] [Fintype β] (p : PMF (α × β)) :
    klDivergence p (productLaw (p.map Prod.fst) (p.map Prod.snd)) ≠ ∞ :=
  (klDivergence_ne_top_iff _ _).mpr (support_joint_subset_product p)

/-- Finite mutual information, in bits, against the product of the two marginals. -/
def mutualInformation [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ :=
  (klDivergence p (productLaw (p.map Prod.fst) (p.map Prod.snd))).toReal

theorem mutualInformation_nonneg [Fintype α] [Fintype β] (p : PMF (α × β)) :
    0 ≤ mutualInformation p := ENNReal.toReal_nonneg

/-- Zero mutual information is exactly the finite joint-law factorization for independence. -/
theorem mutualInformation_eq_zero_iff [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation p = 0 ↔ ∀ a b, p (a, b) = p.map Prod.fst a * p.map Prod.snd b := by
  simp only [mutualInformation, ENNReal.toReal_eq_zero_iff,
    mutualInformation_finite p, or_false, klDivergence_eq_zero_iff]
  constructor
  · intro h a b
    simpa using congrArg (fun r : PMF (α × β) => r (a, b)) h
  · intro h
    exact PMF.ext fun ab => by simpa using h ab.1 ab.2

/-- On finite alphabets, factorization on all label rectangles is equivalent to factorization
of the individual cells. -/
theorem rectangle_factorization_iff [Fintype α] [Fintype β] (p : PMF (α × β)) :
    (∀ s : Finset α, ∀ t : Finset β,
      (∑ a ∈ s, ∑ b ∈ t, p (a, b)) =
        (∑ a ∈ s, p.map Prod.fst a) * (∑ b ∈ t, p.map Prod.snd b)) ↔
      ∀ a b, p (a, b) = p.map Prod.fst a * p.map Prod.snd b := by
  constructor
  · intro h a b
    simpa only [Finset.sum_singleton] using h {a} {b}
  · intro h s t
    simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem weighted_log_fst [Fintype α] [Fintype β] (p : PMF (α × β)) :
    (∑ ab, (p ab).toReal * Real.log (p.map Prod.fst ab.1).toReal) =
      ∑ a, (p.map Prod.fst a).toReal * Real.log (p.map Prod.fst a).toReal := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (∑ b, (p (a, b)).toReal * Real.log (p.map Prod.fst a).toReal) = _
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun b _ => p.apply_ne_top (a, b)), ← fst_mass]

private theorem weighted_log_snd [Fintype α] [Fintype β] (p : PMF (α × β)) :
    (∑ ab, (p ab).toReal * Real.log (p.map Prod.snd ab.2).toReal) =
      ∑ b, (p.map Prod.snd b).toReal * Real.log (p.map Prod.snd b).toReal := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ a, (p (a, b)).toReal * Real.log (p.map Prod.snd b).toReal) = _
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun a _ => p.apply_ne_top (a, b)), ← snd_mass]

/-- Mutual information is the sum of the marginal entropies less the joint entropy. -/
theorem mutualInformation_entropy_identity [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation p = entropy (p.map Prod.fst) + entropy (p.map Prod.snd) - entropy p := by
  have term (ab : α × β) :
      (p ab).toReal * Real.log ((p ab).toReal /
        (productLaw (p.map Prod.fst) (p.map Prod.snd) ab).toReal) =
        (p ab).toReal * Real.log (p ab).toReal -
          (p ab).toReal * Real.log (p.map Prod.fst ab.1).toReal -
          (p ab).toReal * Real.log (p.map Prod.snd ab.2).toReal := by
    by_cases hz : p ab = 0
    · simp [hz]
    · have hs := support_joint_subset_product p ((p.mem_support_iff ab).mpr hz)
      have hm := (PMF.mem_support_iff _ _).mp hs
      simp only [productLaw_mass, ne_eq, mul_eq_zero, not_or] at hm
      have hp := ENNReal.toReal_pos hz (p.apply_ne_top ab)
      have hx := ENNReal.toReal_pos hm.1 ((p.map Prod.fst).apply_ne_top ab.1)
      have hy := ENNReal.toReal_pos hm.2 ((p.map Prod.snd).apply_ne_top ab.2)
      rw [productLaw_mass, ENNReal.toReal_mul, Real.log_div hp.ne' (mul_ne_zero hx.ne' hy.ne'),
        Real.log_mul hx.ne' hy.ne']
      ring
  rw [mutualInformation, klDivergence_toReal _ _ (support_joint_subset_product p)]
  simp_rw [term, Finset.sum_sub_distrib, weighted_log_fst, weighted_log_snd, entropy,
    Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Swapping the coordinates of a joint law preserves mutual information. -/
theorem mutualInformation_swap [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation (p.map Prod.swap) = mutualInformation p := by
  have hswap : entropy (p.map Prod.swap) = entropy p := entropy_map_equiv (Equiv.prodComm α β) p
  rw [mutualInformation_entropy_identity (p.map Prod.swap), mutualInformation_entropy_identity p,
    hswap, PMF.map_comp, PMF.map_comp]
  change entropy (p.map Prod.snd) + entropy (p.map Prod.fst) - entropy p = _
  rw [add_comm]

/-- Observing either coordinate reduces the other coordinate's entropy by their mutual information. -/
theorem mutualInformation_conditional_entropy [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation p = entropy (p.map Prod.fst) - conditionalEntropy (p.map Prod.swap) ∧
      mutualInformation p = entropy (p.map Prod.snd) - conditionalEntropy p := by
  constructor
  · linarith only [mutualInformation_entropy_identity p, entropy_pair_chain_swap p]
  · linarith only [mutualInformation_entropy_identity p, entropy_pair_chain p]

theorem mutualInformation_le_min_entropy [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation p ≤ min (entropy (p.map Prod.fst)) (entropy (p.map Prod.snd)) := by
  obtain ⟨hx, hy⟩ := mutualInformation_conditional_entropy p
  exact le_min (hx ▸ sub_le_self _ (conditionalEntropy_nonneg _))
    (hy ▸ sub_le_self _ (conditionalEntropy_nonneg _))

end

end MathLibrary.InformationTheory
