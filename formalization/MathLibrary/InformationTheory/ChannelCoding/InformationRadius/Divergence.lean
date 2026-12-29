import MathLibrary.InformationTheory.FiniteChannelCapacity

/-!
# Divergence of channel rows against a common output law
-/

open scoped BigOperators ENNReal
open Set

namespace MathLibrary.InformationTheory.ChannelCoding

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Cross entropy for finite laws, using bits. Its comparison with divergence
is used only when the reference contains the support of the first law. -/
def crossEntropyBits (p q : PMF β) : ℝ :=
  ∑ y, (p y).toReal * (-Real.log (q y).toReal / Real.log 2)

theorem klDivergence_real_eq_crossEntropy_sub_entropy (p q : PMF β) (h : p.support ⊆ q.support) :
    (klDivergence p q).toReal = crossEntropyBits p q - entropy p := by
  rw [klDivergence_toReal p q h, crossEntropyBits, entropy]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : p y = 0
  · simp [hy, Real.negMulLog]
  · have hp := (ENNReal.toReal_pos hy (p.apply_ne_top y)).ne'
    have hq := (ENNReal.toReal_pos
      ((PMF.mem_support_iff q y).1 (h ((PMF.mem_support_iff p y).2 hy))) (q.apply_ne_top y)).ne'
    rw [Real.log_div hp hq, Real.negMulLog]
    ring

omit [Fintype β] in
theorem channelOutput_real_mass (p : PMF α) (W : α → PMF β) (y : β) :
    (p.bind W y).toReal = ∑ x, (p x).toReal * (W x y).toReal := by
  rw [← channelJoint_snd p W, channelOutput_mass, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · exact fun x _ => ENNReal.mul_ne_top (p.apply_ne_top x) ((W x).apply_ne_top y)

/-- The common reference assigns positive mass to all letters reachable from any row. -/
def CoversChannelOutput (W : α → PMF β) (q : PMF β) : Prop :=
  ∀ x, (W x).support ⊆ q.support

omit [Fintype β] in
theorem output_support_of_cover (p : PMF α) (W : α → PMF β) (q : PMF β)
    (h : CoversChannelOutput W q) : (p.bind W).support ⊆ q.support := by
  intro y hy
  by_contra hny
  have hrows (x : α) : W x y = 0 := (PMF.apply_eq_zero_iff _ _).2 fun hw => hny (h x hw)
  apply (PMF.mem_support_iff _ _).1 hy
  rw [← channelJoint_snd p W, channelOutput_mass]
  simp [hrows]

private theorem channel_crossEntropy_linear (p : PMF α) (W : α → PMF β) (q : PMF β) :
    crossEntropyBits (p.bind W) q =
      ∑ x, (p x).toReal * crossEntropyBits (W x) q := by
  simp only [crossEntropyBits, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [channelOutput_real_mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Average row divergence to the common reference splits into mutual information
and divergence of the actual output marginal to that reference. -/
theorem channel_average_divergence_decomposition (p : PMF α) (W : α → PMF β) (q : PMF β)
    (h : CoversChannelOutput W q) :
    (∑ x, (p x).toReal * (klDivergence (W x) q).toReal) =
      mutualInformation (channelJoint p W) + (klDivergence (p.bind W) q).toReal := by
  simp_rw [fun x => klDivergence_real_eq_crossEntropy_sub_entropy (W x) q (h x),
    mul_sub, Finset.sum_sub_distrib]
  rw [← channel_crossEntropy_linear, channel_mutualInformation_rows,
    klDivergence_real_eq_crossEntropy_sub_entropy (p.bind W) q (output_support_of_cover p W q h)]
  ring

end

end MathLibrary.InformationTheory.ChannelCoding
