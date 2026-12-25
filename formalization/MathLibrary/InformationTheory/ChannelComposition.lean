import MathLibrary.InformationTheory.ChannelRecovery
import MathLibrary.InformationTheory.FiniteChannelCapacity
import MathLibrary.InformationTheory.ObservedKernel

/-! Composition of finite stochastic channels and the three marginals of the actual experiment. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal Classical

noncomputable section

variable {α θ β : Type*}

/-- Apply the second channel to the label produced by the first. -/
def channelCompose (W : α → PMF θ) (V : θ → PMF β) (x : α) : PMF β := (W x).bind V

/-- The output mass after two transitions sums over their intermediate label. -/
theorem channelCompose_mass [Fintype θ] (W : α → PMF θ) (V : θ → PMF β) (x : α) (z : β) :
    channelCompose W V x z = ∑ y, W x y * V y z := by
  rw [channelCompose, PMF.bind_apply, tsum_fintype]

/-- The law of the final output is the PMF obtained by applying the second transition to the
first output marginal. -/
theorem channelCompose_output (p : PMF α) (W : α → PMF θ) (V : θ → PMF β) :
    p.bind (channelCompose W V) = (p.bind W).bind V := (PMF.bind_bind p W V).symm

/-- The intermediate-output and final-output joint follows the second channel with the actual
intermediate prior. -/
theorem appendObservedKernel_observation_output (q : PMF (θ × α)) (V : θ → PMF β) :
    (appendObservedKernel q V).map (fun a => (a.1, a.2.2)) = channelJoint (q.map Prod.fst) V := by
  simp only [appendObservedKernel, PMF.map_bind, PMF.map_comp, channelJoint, PMF.bind_map,
    Function.comp_def]

/-- The three pair laws of the two-stage channel are the first experiment, its true cascade,
and the second experiment started from the first output marginal. -/
theorem channelCompose_joint_marginals [Fintype α] [Fintype θ] [Fintype β]
    (p : PMF α) (W : α → PMF θ) (V : θ → PMF β) :
    let T := appendObservedKernel ((channelJoint p W).map Prod.swap) V
    T.map (fun a => (a.2.1, a.1)) = channelJoint p W ∧
      T.map Prod.snd = channelJoint p (channelCompose W V) ∧
      T.map (fun a => (a.1, a.2.2)) = channelJoint (p.bind W) V := by
  let J := channelJoint p W
  let T := appendObservedKernel (J.map Prod.swap) V
  refine ⟨?_, ?_, ?_⟩
  · change T.map (fun a => (a.2.1, a.1)) = J
    calc
      _ = (T.map (fun a => (a.1, a.2.1))).map Prod.swap := (PMF.map_comp _ _ _).symm
      _ = (J.map Prod.swap).map Prod.swap := by rw [appendObservedKernel_pair]
      _ = J := by rw [PMF.map_comp]; exact PMF.map_id _
  · apply PMF.ext
    rintro ⟨x, z⟩
    change T.map Prod.snd (x, z) = _
    rw [appendObservedKernel_source_output_mass, channelJoint_mass, channelCompose_mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [channelJoint_swap_mass, mul_assoc]
  · change T.map (fun a => (a.1, a.2.2)) = _
    rw [appendObservedKernel_observation_output, PMF.map_comp]
    exact congrArg (fun r => channelJoint r V) (channelJoint_snd p W)

/-- Interpret an arbitrary pair law as a prior followed by its conditional transition.
An unsupported input uses the existing second marginal as its unused channel row. -/
def channelFromJoint [Fintype α] [Fintype β] (J : PMF (α × β)) (x : α) : PMF β :=
  if h : J.map Prod.fst x ≠ 0 then conditionalRow J x h else J.map Prod.snd

theorem channelJoint_fromJoint [Fintype α] [Fintype β] (J : PMF (α × β)) :
    channelJoint (J.map Prod.fst) (channelFromJoint J) = J := by
  apply PMF.ext
  rintro ⟨x, y⟩
  rw [channelJoint_mass, channelFromJoint]
  by_cases hx : J.map Prod.fst x = 0
  · have hz := le_antisymm ((cell_le_fst J x y).trans_eq hx) (zero_le _)
    rw [dif_neg (not_not_intro hx), hx, zero_mul, hz]
  · rw [dif_pos hx, conditionalRow_mass, mul_comm]
    exact ENNReal.div_mul_cancel hx ((J.map Prod.fst).apply_ne_top x)

/-- Any finite law with the textbook conditional factorization is one actual channel cascade. -/
theorem factorizedJoint_is_channelCompose [Fintype α] [Fintype θ] [Fintype β]
    (T : PMF (θ × (α × β))) (V : θ → PMF β)
    (h : ∀ y x z, T (y, (x, z)) = T.map (fun a => (a.1, a.2.1)) (y, x) * V y z) :
    let J := T.map (fun a => (a.2.1, a.1))
    T = appendObservedKernel ((channelJoint (J.map Prod.fst) (channelFromJoint J)).map Prod.swap) V := by
  let J := T.map (fun a => (a.2.1, a.1))
  change T = appendObservedKernel ((channelJoint (J.map Prod.fst) (channelFromJoint J)).map Prod.swap) V
  rw [channelJoint_fromJoint, PMF.map_comp]
  apply PMF.ext
  rintro ⟨y, x, z⟩
  rw [appendObservedKernel_mass]
  exact h y x z

/-- The reversed experiment is the original joint law with its coordinates exchanged. -/
theorem reverseChannelAgainst_joint [Fintype α] [Fintype β] (p : PMF α) (W : α → PMF β) :
    channelJoint (p.bind W) (reverseChannelAgainst p W) = (channelJoint p W).map Prod.swap := by
  apply PMF.ext
  rintro ⟨y, x⟩
  rw [channelJoint_mass, reverseChannelAgainst_mass, channelJoint_swap_mass]

/-- Reverse the two stages using their actual marginals. The final reversed pair is the
original endpoint pair with its coordinates exchanged. -/
theorem channelCompose_reverse_joint [Fintype α] [Fintype θ] [Fintype β]
    (p : PMF α) (W : α → PMF θ) (V : θ → PMF β) :
    let q := p.bind W
    let r := q.bind V
    channelJoint r (channelCompose (reverseChannelAgainst q V) (reverseChannelAgainst p W)) =
      (channelJoint p (channelCompose W V)).map Prod.swap := by
  let q := p.bind W
  let r := q.bind V
  change channelJoint r (channelCompose (reverseChannelAgainst q V) (reverseChannelAgainst p W)) = _
  apply PMF.ext
  rintro ⟨z, x⟩
  rw [channelJoint_mass, channelJoint_swap_mass, channelCompose_mass, channelCompose_mass, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = (r z * reverseChannelAgainst q V z y) * reverseChannelAgainst p W y x := by rw [mul_assoc]
    _ = (q y * reverseChannelAgainst p W y x) * V y z := by rw [reverseChannelAgainst_mass]; ac_rfl
    _ = _ := by rw [reverseChannelAgainst_mass, mul_assoc]

/-- Each input law realizes information at most the supremal single-use capacity. -/
theorem mutualInformation_le_channelCapacity [Fintype α] [Fintype β] (p : PMF α) (W : α → PMF β) :
    mutualInformation (channelJoint p W) ≤ channelCapacity W := by
  rw [channelCapacity]
  have hb : BddAbove (Set.range fun q : PMF α => mutualInformation (channelJoint q W)) := by
    refine ⟨Real.logb 2 (Fintype.card β), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact ((mutualInformation_le_min_entropy (channelJoint q W)).trans (min_le_right _ _)).trans
      ((entropy_support_upper_bounds ((channelJoint q W).map Prod.snd)).1.trans
        (entropy_support_upper_bounds ((channelJoint q W).map Prod.snd)).2)
  exact le_csSup hb ⟨p, rfl⟩

end

end MathLibrary.InformationTheory
