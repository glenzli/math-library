import MathLibrary.InformationTheory.ChannelMutualInformation
import MathLibrary.InformationTheory.DeterministicChannel
import MathLibrary.InformationTheory.FiniteEntropyTables

/-! A fair three-bit experiment in which only one data-processing bound is attained. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal Classical

noncomputable section

variable {α θ β : Type*} [Fintype α] [Fintype θ] [Fintype β]

omit [Fintype β] in
private theorem information_deterministic_graph (p : PMF θ) (f : θ → α) :
    mutualInformation (p.map fun y => (y, f y)) = entropy (p.map f) := by
  have h : channelJoint p (deterministicChannel f) = p.map (fun y => (y, f y)) := by
    rw [channelJoint]
    simp only [deterministicChannel, PMF.pure_map]
    rfl
  rw [← h, deterministicChannel_information]

omit [Fintype β] in
private theorem information_deterministic_graph_swap (p : PMF θ) (f : θ → α) :
    mutualInformation (p.map fun y => (f y, y)) = entropy (p.map f) := by
  have h : p.map (fun y => (f y, y)) = (p.map fun y => (y, f y)).map Prod.swap :=
    (PMF.map_comp (fun y => (y, f y)) p Prod.swap).symm
  rw [h, mutualInformation_swap, information_deterministic_graph]

private theorem markov_two_functions (p : PMF θ) (f : θ → α) (g : θ → β) :
    FiniteMarkov (p.map fun y => (y, (f y, g y))) := by
  have h : appendObservedKernel (p.map fun y => (y, f y)) (fun y => PMF.pure (g y)) =
      p.map (fun y => (y, (f y, g y))) := by
    simp only [appendObservedKernel, PMF.bind_map, PMF.pure_map, Function.comp_def]
    rfl
  rw [← h]
  exact appendObservedKernel_markov _ _

/-- The observation consists of three independent fair bits, grouped as `(A,B),C`. -/
def threeFairObservationBits : PMF ((Bool × Bool) × Bool) := productLaw (productLaw fairCoin fairCoin) fairCoin

/-- The original and swapped three-bit experiments both satisfy the Markov relation. Swapping
the two endpoints exchanges the side on which the bound is attained. -/
theorem three_fair_bits_data_processing_sides :
    let T := threeFairObservationBits.map (fun a => (a, (a.1.1, a.1)))
    let S := threeFairObservationBits.map (fun a => (a, (a.1, a.1.1)))
    FiniteMarkov T ∧ FiniteMarkov S ∧
      mutualInformation (T.map fun a => (a.2.1, a.2.2)) = 1 ∧
      mutualInformation (T.map fun a => (a.2.1, a.1)) = 1 ∧
      mutualInformation (T.map fun a => (a.1, a.2.2)) = 2 ∧
      mutualInformation (S.map fun a => (a.2.1, a.2.2)) = 1 ∧
      mutualInformation (S.map fun a => (a.2.1, a.1)) = 2 ∧
      mutualInformation (S.map fun a => (a.1, a.2.2)) = 1 := by
  let Y := threeFairObservationBits
  let U := productLaw fairCoin fairCoin
  have hZ : Y.map Prod.fst = U := productLaw_fst _ _
  have hA : Y.map (fun a => a.1.1) = fairCoin := by
    change Y.map (Prod.fst ∘ Prod.fst) = _
    rw [← PMF.map_comp, hZ]
    exact productLaw_fst _ _
  have hU : entropy U = 2 := by
    change entropy (productLaw fairCoin fairCoin) = _
    rw [entropy_pair_chain, productLaw_fst, conditionalEntropy_productLaw, fairCoin_entropy]
    norm_num
  have hAZ : mutualInformation (Y.map fun a => (a.1.1, a.1)) = 1 := by
    have hm : Y.map (fun a => (a.1.1, a.1)) = U.map (fun z => (z.1, z)) := by
      rw [← hZ, PMF.map_comp]
      rfl
    rw [hm, information_deterministic_graph_swap]
    change entropy (U.map Prod.fst) = _
    rw [productLaw_fst, fairCoin_entropy]
  have hZA : mutualInformation (Y.map fun a => (a.1, a.1.1)) = 1 := by
    have hm : Y.map (fun a => (a.1, a.1.1)) = (Y.map fun a => (a.1.1, a.1)).map Prod.swap :=
      (PMF.map_comp (fun a => (a.1.1, a.1)) Y Prod.swap).symm
    rw [hm, mutualInformation_swap, hAZ]
  refine ⟨markov_two_functions Y _ _, markov_two_functions Y _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PMF.map_comp, Function.comp_def]
    exact hAZ
  · simp only [PMF.map_comp, Function.comp_def, information_deterministic_graph_swap]
    change entropy (Y.map fun y => y.1.1) = 1
    rw [hA, fairCoin_entropy]
  · simp only [PMF.map_comp, Function.comp_def, information_deterministic_graph]
    change entropy (Y.map Prod.fst) = 2
    rw [hZ, hU]
  · simp only [PMF.map_comp, Function.comp_def]
    exact hZA
  · simp only [PMF.map_comp, Function.comp_def, information_deterministic_graph_swap]
    change entropy (Y.map Prod.fst) = 2
    rw [hZ, hU]
  · simp only [PMF.map_comp, Function.comp_def, information_deterministic_graph]
    change entropy (Y.map fun y => y.1.1) = 1
    rw [hA, fairCoin_entropy]

end

end MathLibrary.InformationTheory
