import MathLibrary.InformationTheory.FiniteChannel
import MathLibrary.InformationTheory.MaximumEntropy
import Mathlib.Analysis.Convex.StdSimplex

/-! The single-use capacity of a finite channel is attained on a compact simplex. -/

namespace MathLibrary.InformationTheory

open Set
open scoped BigOperators ENNReal

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The capacity is the supremum of the mutual information over all input probability laws. -/
def channelCapacity (W : α → PMF β) : ℝ :=
  sSup (Set.range fun p : PMF α => mutualInformation (channelJoint p W))

/-- An input that maximizes the single-use information realizes the channel capacity. -/
theorem channelCapacity_eq_of_maximizer (W : α → PMF β) (p : PMF α)
    (h : ∀ q : PMF α, mutualInformation (channelJoint q W) ≤ mutualInformation (channelJoint p W)) :
    channelCapacity W = mutualInformation (channelJoint p W) := by
  have hp : mutualInformation (channelJoint p W) ∈
      Set.range (fun q : PMF α => mutualInformation (channelJoint q W)) := ⟨p, rfl⟩
  have hb : mutualInformation (channelJoint p W) ∈
      upperBounds (Set.range (fun q : PMF α => mutualInformation (channelJoint q W))) := by
    rintro _ ⟨q, rfl⟩
    exact h q
  exact le_antisymm (csSup_le ⟨_, hp⟩ hb) (le_csSup ⟨_, hb⟩ hp)

private def simplexPMF (w : α → ℝ) (hw : w ∈ stdSimplex ℝ α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw.1 a), hw.2, ENNReal.ofReal_one])

private theorem simplexPMF_weights (w : α → ℝ) (hw : w ∈ stdSimplex ℝ α) (a : α) :
    ((simplexPMF w hw) a).toReal = w a := ENNReal.toReal_ofReal (hw.1 a)

private theorem channelWeights_mem_simplex (p : PMF α) : (fun a => (p a).toReal) ∈ stdSimplex ℝ α :=
  ⟨fun _ => ENNReal.toReal_nonneg, sum_mass_toReal p⟩

private def channelInformationOnWeights (W : α → PMF β) (w : α → ℝ) : ℝ :=
  (∑ b, Real.negMulLog (∑ a, w a * (W a b).toReal)) / Real.log 2 - ∑ a, w a * entropy (W a)

private theorem continuous_channelInformationOnWeights (W : α → PMF β) :
    Continuous (channelInformationOnWeights W) := by
  unfold channelInformationOnWeights
  fun_prop

private theorem channelInformationOnWeights_agrees (W : α → PMF β) (p : PMF α) :
    channelInformationOnWeights W (fun a => (p a).toReal) = mutualInformation (channelJoint p W) := by
  have h (b : β) : (p.bind W b).toReal = ∑ a, (p a).toReal * (W a b).toReal := by
    rw [← channelJoint_snd p W, channelOutput_mass, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · exact fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((W a).apply_ne_top b)
  rw [channel_mutualInformation_rows, channelInformationOnWeights, entropy]
  simp_rw [h]

/-- The real-coordinate entropy formula is continuous on the standard simplex, so every finite
channel has a capacity-achieving input distribution. -/
theorem channelCapacity_attained [Nonempty α] (W : α → PMF β) :
    ∃ p : PMF α, mutualInformation (channelJoint p W) = channelCapacity W := by
  classical
  let p₀ : PMF α := PMF.pure (Classical.choice (inferInstance : Nonempty α))
  have hne : (stdSimplex ℝ α).Nonempty := ⟨_, channelWeights_mem_simplex p₀⟩
  obtain ⟨w, hw, hmax⟩ := (isCompact_stdSimplex ℝ α).exists_isMaxOn hne
    (continuous_channelInformationOnWeights W).continuousOn
  let p := simplexPMF w hw
  refine ⟨p, (channelCapacity_eq_of_maximizer W p fun q => ?_).symm⟩
  have hq := isMaxOn_iff.mp hmax (fun a => (q a).toReal) (channelWeights_mem_simplex q)
  rw [← channelInformationOnWeights_agrees W q, ← channelInformationOnWeights_agrees W p]
  have hp : (fun a => (p a).toReal) = w := funext (simplexPMF_weights w hw)
  rwa [hp]

end

end MathLibrary.InformationTheory
