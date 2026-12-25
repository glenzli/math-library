import MathLibrary.InformationTheory.DeterministicChannel
import MathLibrary.InformationTheory.FiniteExamples
import MathLibrary.InformationTheory.FiniteEntropyTables

/-! Three input labels with two actual outputs: the first two inputs become indistinguishable. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

/-- The original third input stays distinguishable; the first two give the same output. -/
def collisionChannelLabel (x : Fin 3) : Fin 3 := if x = 2 then 1 else 0

private def collisionOutputs : Finset (Fin 3) :=
  @Finset.image (Fin 3) (Fin 3) (fun a b => Classical.propDecidable (a = b))
    collisionChannelLabel Finset.univ

private theorem collision_image : collisionOutputs = {0, 1} := by
  have hd : (fun a b : Fin 3 => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin 3)) := Subsingleton.elim _ _
  rw [collisionOutputs, hd]
  ext y
  constructor
  · intro hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases h : x = 2 <;> simp [collisionChannelLabel, h]
  · intro hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [collisionChannelLabel, Fin.reduceEq]⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by simp [collisionChannelLabel]⟩

private theorem collision_input_complement (p : PMF (Fin 3)) : p 0 + p 1 = 1 - p 2 := by
  have hm : p 0 + p 1 + p 2 = 1 := by
    simpa only [tsum_fintype, Fin.sum_univ_three, add_assoc] using p.tsum_coe
  rw [← hm, ENNReal.add_sub_cancel_right (p.apply_ne_top 2)]

/-- The two possible outputs have probabilities `p(0) + p(1)` and `p(2)`. -/
theorem collision_channel_output (p : PMF (Fin 3)) :
    (p.map collisionChannelLabel) 0 = p 0 + p 1 ∧
      (p.map collisionChannelLabel) 1 = p 2 ∧ (p.map collisionChannelLabel) 2 = 0 := by
  have h₀ : channelFiber collisionChannelLabel 0 = {0, 1} := by
    ext x
    fin_cases x <;> norm_num [channelFiber, collisionChannelLabel, Fin.reduceEq] <;> decide
  have h₁ : channelFiber collisionChannelLabel 1 = {2} := by
    ext x
    fin_cases x <;> norm_num [channelFiber, collisionChannelLabel, Fin.reduceEq]
  have h₂ : channelFiber collisionChannelLabel 2 = ∅ := by
    ext x
    fin_cases x <;> norm_num [channelFiber, collisionChannelLabel, Fin.reduceEq] <;> decide
  simp only [channelFiber_mass, h₀, h₁, h₂, Finset.sum_singleton, Finset.sum_empty, and_true]
  norm_num [Finset.sum_insert, Fin.reduceEq]

private theorem collision_output_is_bernoulli (p : PMF (Fin 3)) (θ : ℝ≥0) (hθ : θ ≤ 1)
    (h : (θ : ℝ≥0∞) = p 2) :
    p.map collisionChannelLabel = (PMF.bernoulli θ hθ).map (fun b => if b then (1 : Fin 3) else 0) := by
  have ho := collision_channel_output p
  apply PMF.ext
  intro y
  rw [PMF.map_apply (p := PMF.bernoulli θ hθ), tsum_fintype, Fintype.sum_bool]
  fin_cases y
  · change (p.map collisionChannelLabel) 0 = _
    rw [ho.1, collision_input_complement]
    simp [PMF.bernoulli_apply, h]
  · change (p.map collisionChannelLabel) 1 = _
    simp [ho.2.1, PMF.bernoulli_apply, h]
  · change (p.map collisionChannelLabel) 2 = _
    simp [ho.2.2, Fin.reduceEq]

/-- The collision channel transmits the binary entropy of the third input's probability. -/
theorem collision_channel_information (p : PMF (Fin 3)) :
    let W := deterministicChannel collisionChannelLabel
    conditionalEntropy (channelJoint p W) = 0 ∧
      mutualInformation (channelJoint p W) = Real.binEntropy ((p 2).toReal) / Real.log 2 := by
  let θ := (p 2).toNNReal
  have hp : (θ : ℝ≥0∞) = p 2 := ENNReal.coe_toNNReal (p.apply_ne_top _)
  have hθ : θ ≤ 1 := by rw [← ENNReal.coe_le_coe, hp, ENNReal.coe_one]; exact p.coe_le_one _
  constructor
  · rw [channel_conditionalEntropy]
    have hr (x : Fin 3) : entropy (deterministicChannel collisionChannelLabel x) = 0 :=
      (entropy_eq_zero_iff _).2 ⟨collisionChannelLabel x, PMF.pure_apply_self _⟩
    simp [hr]
  · rw [deterministicChannel_information, collision_output_is_bernoulli p θ hθ hp]
    have hi : Function.Injective fun b : Bool => if b then (1 : Fin 3) else 0 := by
      intro a b h
      cases a <;> cases b <;> simp_all
    rw [(entropy_map_le_and_eq_iff _ _).2.2 hi.injOn, entropy_bernoulli]
    rfl

/-- The capacity is one bit, attained by exactly the priors with half their mass at the third input. -/
theorem collision_channel_capacity :
    let W := deterministicChannel collisionChannelLabel
    channelCapacity W = 1 ∧
      ∀ p : PMF (Fin 3), mutualInformation (channelJoint p W) = channelCapacity W ↔ p 2 = 1 / 2 := by
  have hS : collisionOutputs.card = 2 := by
    rw [collision_image]
    decide
  let U := PMF.uniformOfFinset collisionOutputs
    (deterministicImage_nonempty collisionChannelLabel)
  have hU (y : Fin 3) (hy : y ∈ ({0, 1} : Finset (Fin 3))) : U y = 1 / 2 := by
    change PMF.uniformOfFinset collisionOutputs _ y = _
    have hs : y ∈ collisionOutputs := collision_image.symm ▸ hy
    rw [PMF.uniformOfFinset_apply_of_mem _ hs, hS]
    norm_num
  have hU₂ : U 2 = 0 := by
    have hs : (2 : Fin 3) ∉ collisionOutputs := by
      rw [collision_image]
      decide
    exact PMF.uniformOfFinset_apply_of_notMem _ hs
  refine ⟨?_, fun p => ?_⟩
  · rw [(deterministicChannel_capacity collisionChannelLabel).1]
    change Real.logb 2 (collisionOutputs.card : ℝ) = 1
    rw [hS]
    norm_num [Real.logb_self_eq_one]
  · rw [(deterministicChannel_capacity collisionChannelLabel).2]
    have ho := collision_channel_output p
    have hU₀ := hU 0 (by decide)
    have hU₁ := hU 1 (by decide)
    change p.map collisionChannelLabel = U ↔ _
    constructor
    · intro h
      rw [← ho.2.1, h, hU₁]
    · intro h
      apply PMF.ext
      intro y
      fin_cases y
      · change (p.map collisionChannelLabel) 0 = U 0
        rw [ho.1, collision_input_complement, h, hU₀]
        norm_num
      · change (p.map collisionChannelLabel) 1 = U 1
        rw [ho.2.1, h, hU₁]
      · change (p.map collisionChannelLabel) 2 = U 2
        rw [ho.2.2, hU₂]

private theorem collision_uniform_thirds (x : Fin 3) :
    PMF.uniformOfFintype (Fin 3) x = ((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) := by
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
  norm_num

/-- The third input has probability one third under the uniform prior, which is therefore not
capacity-achieving. At the common output the two indistinguishable inputs each have probability
one half, giving two thirds of a bit of residual input uncertainty. -/
theorem uniform_collision_conditional_entropy :
    let p := PMF.uniformOfFintype (Fin 3)
    let J := channelJoint p (deterministicChannel collisionChannelLabel)
    conditionalEntropy (J.map Prod.swap) = 2 / 3 ∧ mutualInformation J ≠ 1 := by
  let p := PMF.uniformOfFintype (Fin 3)
  let W := deterministicChannel collisionChannelLabel
  let J := channelJoint p W
  let R := J.map Prod.swap
  have hm : R.map Prod.fst = p.map collisionChannelLabel := by
    change (J.map Prod.swap).map Prod.fst = _
    rw [PMF.map_comp]
    exact deterministicChannel_output p collisionChannelLabel
  have ho := collision_channel_output p
  have h₀ : R.map Prod.fst 0 = ((↑(2 / 3 : ℝ≥0)) : ℝ≥0∞) := by
    rw [hm, ho.1, collision_uniform_thirds, collision_uniform_thirds, ← ENNReal.coe_add]
    congr 1
    norm_num
  have h₁ : R.map Prod.fst 1 = ((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) := by
    rw [hm, ho.2.1, collision_uniform_thirds]
  have h₂ : R.map Prod.fst 2 = 0 := by rw [hm, ho.2.2]
  have hp₀ : R.map Prod.fst 0 ≠ 0 := by
    rw [h₀]
    exact ENNReal.coe_ne_zero.mpr (by norm_num)
  have hp₁ : R.map Prod.fst 1 ≠ 0 := by
    rw [h₁]
    exact ENNReal.coe_ne_zero.mpr (by norm_num)
  have hhalf : (((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) / ((↑(2 / 3 : ℝ≥0)) : ℝ≥0∞)) = ↑(1 / 2 : ℝ≥0) := by
    rw [← ENNReal.coe_div (show (2 / 3 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_inj]
    norm_num
  have hlabel₀ : collisionChannelLabel 0 = 0 := by decide
  have hlabel₁ : collisionChannelLabel 1 = 0 := by decide
  have hlabel₂ : collisionChannelLabel 2 = 1 := by decide
  have hr₀ : conditionalRow R 0 hp₀ = halfFirstTwo := by
    apply PMF.ext
    intro x
    rw [conditionalRow_mass, h₀]
    change (J.map Prod.swap) (0, x) / _ = _
    rw [channelJoint_swap_mass, collision_uniform_thirds]
    fin_cases x
    · change (((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) * W 0 0 / _) = halfFirstTwo 0
      rw [show W 0 0 = 1 by simp [W, deterministicChannel, hlabel₀], mul_one, hhalf]
      rfl
    · change (((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) * W 1 0 / _) = halfFirstTwo 1
      rw [show W 1 0 = 1 by simp [W, deterministicChannel, hlabel₁], mul_one, hhalf]
      rfl
    · change (((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) * W 2 0 / _) = halfFirstTwo 2
      rw [show W 2 0 = 0 by simp [W, deterministicChannel, hlabel₂], mul_zero, ENNReal.zero_div]
      rfl
  have hr₁ : conditionalRow R 1 hp₁ = PMF.pure 2 := by
    apply PMF.ext
    intro x
    rw [conditionalRow_mass, h₁]
    change (J.map Prod.swap) (1, x) / _ = _
    rw [channelJoint_swap_mass, collision_uniform_thirds]
    fin_cases x
    · change (((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) * W 0 1 / _) = PMF.pure (2 : Fin 3) 0
      simp [W, deterministicChannel, hlabel₀, show (0 : Fin 3) ≠ 2 by decide]
    · change (((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) * W 1 1 / _) = PMF.pure (2 : Fin 3) 1
      simp [W, deterministicChannel, hlabel₁, show (1 : Fin 3) ≠ 2 by decide]
    · change (((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) * W 2 1 / _) = PMF.pure (2 : Fin 3) 2
      rw [show W 2 1 = 1 by simp [W, deterministicChannel, hlabel₂], mul_one, PMF.pure_apply_self]
      exact ENNReal.div_self (ENNReal.coe_ne_zero.mpr (by norm_num)) ENNReal.coe_ne_top
  have hrH₀ : entropy halfFirstTwo = 1 := by
    have hs : (halfFirstTwo.support.ncard : ℝ) = 2 := by rw [three_law_supports.1]; simp
    have hh : entropy halfFirstTwo = Real.logb 2 (halfFirstTwo.support.ncard : ℝ) := by
      apply (entropy_eq_log_support_card_iff halfFirstTwo).2
      intro x hx
      rw [three_law_supports.1] at hx ⊢
      simp at hx
      rcases hx with rfl | rfl <;> norm_num [halfFirstTwo, PMF.ofFintype_apply, Fin.reduceEq]
    rw [hh, hs, Real.logb_self_eq_one (show 1 < (2 : ℝ) by norm_num)]
  have hrH₁ : entropy (PMF.pure (2 : Fin 3)) = 0 := (entropy_eq_zero_iff _).2 ⟨2, PMF.pure_apply_self _⟩
  refine ⟨?_, ?_⟩
  · change conditionalEntropy R = _
    rw [conditionalEntropy, Fin.sum_univ_three, dif_pos hp₀, dif_pos hp₁, dif_neg (not_not_intro h₂),
      hr₀, hr₁, hrH₀, hrH₁, h₀, h₁, ENNReal.coe_toReal, ENNReal.coe_toReal]
    norm_num
  · change mutualInformation (channelJoint p (deterministicChannel collisionChannelLabel)) ≠ 1
    intro h
    have hp := (collision_channel_capacity.2 p).1 (h.trans collision_channel_capacity.1.symm)
    rw [collision_uniform_thirds] at hp
    norm_num at hp

/-- Three distinct outputs would permit `log₂ 3` bits, above the one-bit collision capacity. -/
theorem three_label_noiseless_capacity :
    channelCapacity (deterministicChannel (id : Fin 3 → Fin 3)) = Real.logb 2 3 ∧
      channelCapacity (deterministicChannel collisionChannelLabel) < Real.logb 2 3 := by
  have hn : FiniteNoiseless (deterministicChannel (id : Fin 3 → Fin 3)) :=
    ⟨id, Function.injective_id, fun _ => PMF.pure_apply_self _⟩
  refine ⟨?_, ?_⟩
  · rw [(noiselessChannel_capacity _ hn).1, Fintype.card_fin]
    norm_num
  · rw [collision_channel_capacity.1, ← Real.logb_self_eq_one (show 1 < (2 : ℝ) by norm_num)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end

end MathLibrary.InformationTheory
