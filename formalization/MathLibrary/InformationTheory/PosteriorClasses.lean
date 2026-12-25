import MathLibrary.InformationTheory.ChannelMutualInformation
import MathLibrary.InformationTheory.DeterministicChannel
import MathLibrary.InformationTheory.ObservationCoarsening

/-! The posterior classes are the minimum-size alphabet of a lossless finite observation. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal Classical

noncomputable section

variable {α θ β : Type*} [Fintype α] [Fintype θ] [Fintype β]

omit [Fintype β] in
private def observedPosterior (p : PMF α) (W : α → PMF θ) (y : (p.bind W).support) : PMF α :=
  conditionalRow ((channelJoint p W).map Prod.swap) y.1 (by
    rw [PMF.map_comp]
    change (channelJoint p W).map Prod.snd y.1 ≠ 0
    rw [channelJoint_snd]
    exact ((p.bind W).mem_support_iff y.1).1 y.2)

omit [Fintype β] in
/-- The distinct source posteriors reached at positive-mass intermediate observations. -/
def posteriorClassSet (p : PMF α) (W : α → PMF θ) : Set (PMF α) := Set.range (observedPosterior p W)

omit [Fintype β] in
instance posteriorClassFintype (p : PMF α) (W : α → PMF θ) : Fintype (posteriorClassSet p W) :=
  (Set.finite_range (observedPosterior p W)).fintype

/-- Every lossless stochastic postprocessing has at least as many supported outputs as the
number of distinct supported source posteriors. -/
theorem posteriorClass_card_le_outputs (p : PMF α) (W : α → PMF θ) (V : θ → PMF β)
    (he : mutualInformation (channelJoint p (channelCompose W V)) = mutualInformation (channelJoint p W)) :
    Nat.card (posteriorClassSet p W) ≤ Nat.card (p.bind (channelCompose W V)).support := by
  let q := p.bind W
  let r := p.bind (channelCompose W V)
  let rep (c : posteriorClassSet p W) : q.support := Classical.choose c.2
  let dest (c : posteriorClassSet p W) : (V (rep c).1).support :=
    ⟨Classical.choose ((V (rep c).1).support_nonempty), Classical.choose_spec ((V (rep c).1).support_nonempty)⟩
  let out (c : posteriorClassSet p W) : r.support := ⟨(dest c).1, by
    change (dest c).1 ∈ (p.bind (channelCompose W V)).support
    rw [channelCompose_output]
    exact (PMF.mem_support_bind_iff q V (dest c).1).2 ⟨(rep c).1, (rep c).2, (dest c).2⟩⟩
  have hpost (c : posteriorClassSet p W) : observedPosterior p W (rep c) =
      observedPosterior p (channelCompose W V) (out c) := by
    have hxy : q (rep c).1 * V (rep c).1 (out c).1 ≠ 0 := mul_ne_zero
      ((q.mem_support_iff _).1 (rep c).2) (((V (rep c).1).mem_support_iff _).1 (dest c).2)
    obtain ⟨hy, hz, hh⟩ := (channelCompose_information_eq_iff_posteriors p W V).1 he (rep c).1 (out c).1 hxy
    exact hh
  apply Nat.card_le_card_of_injective out
  intro c d hcd
  apply Subtype.ext
  calc
    c.1 = observedPosterior p W (rep c) := (Classical.choose_spec c.2).symm
    _ = observedPosterior p (channelCompose W V) (out c) := hpost c
    _ = observedPosterior p (channelCompose W V) (out d) :=
      congrArg (observedPosterior p (channelCompose W V)) hcd
    _ = observedPosterior p W (rep d) := (hpost d).symm
    _ = d.1 := Classical.choose_spec d.2

omit [Fintype β] in
/-- Label a supported observation by its posterior, using any realized class for null labels. -/
def posteriorClassLabel (p : PMF α) (W : α → PMF θ) (y : θ) : posteriorClassSet p W :=
  let q := p.bind W
  let d : q.support := ⟨Classical.choose q.support_nonempty, Classical.choose_spec q.support_nonempty⟩
  if hy : y ∈ q.support then
    ⟨observedPosterior p W ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩⟩
  else ⟨observedPosterior p W d, ⟨d, rfl⟩⟩

omit [Fintype β] in
private theorem posteriorClassLabel_of_mem (p : PMF α) (W : α → PMF θ) (y : (p.bind W).support) :
    (posteriorClassLabel p W y.1).1 = observedPosterior p W y := by
  rw [posteriorClassLabel, dif_pos y.2]

omit [Fintype β] in
/-- Relabeling by the posterior is deterministic, preserves mutual information, and has a
positive-probability output for every class. -/
theorem posteriorClass_channel_attains (p : PMF α) (W : α → PMF θ) :
    let V := deterministicChannel (posteriorClassLabel p W)
    mutualInformation (channelJoint p (channelCompose W V)) = mutualInformation (channelJoint p W) ∧
      (p.bind (channelCompose W V)).support = Set.univ := by
  let f := posteriorClassLabel p W
  let V := deterministicChannel f
  let q := (channelJoint p W).map Prod.swap
  have hq : q.map Prod.fst = p.bind W :=
    (PMF.map_comp Prod.swap _ Prod.fst).trans (channelJoint_snd p W)
  have hstart : q.map Prod.swap = channelJoint p W := by
    change ((channelJoint p W).map Prod.swap).map Prod.swap = _
    rw [PMF.map_comp]
    exact PMF.map_id _
  have hnew : (q.map fun a => (a.2, f a.1)) = channelJoint p (channelCompose W V) := by
    rw [← (channelCompose_joint_marginals p W V).2.1]
    change (q.map fun a => (a.2, f a.1)) = (appendObservedKernel q V).map Prod.snd
    simp only [appendObservedKernel, PMF.map_bind, deterministicChannel, V, PMF.pure_map]
    rfl
  refine ⟨?_, ?_⟩
  · have he := coarsening_information_eq_iff q f
    rw [hnew, hstart] at he
    apply he.2
    intro y hy z hz h
    have hy' : y ∈ (p.bind W).support := ((p.bind W).mem_support_iff y).2 (hq ▸ hy)
    have hz' : z ∈ (p.bind W).support := ((p.bind W).mem_support_iff z).2 (hq ▸ hz)
    have hh := congrArg Subtype.val h
    rw [show (f y).1 = observedPosterior p W ⟨y, hy'⟩ from posteriorClassLabel_of_mem p W ⟨y, hy'⟩,
      show (f z).1 = observedPosterior p W ⟨z, hz'⟩ from posteriorClassLabel_of_mem p W ⟨z, hz'⟩] at hh
    exact hh
  · change (p.bind (channelCompose W V)).support = Set.univ
    rw [channelCompose_output]
    change ((p.bind W).bind (PMF.pure ∘ f)).support = Set.univ
    rw [PMF.bind_pure_comp]
    apply Set.eq_univ_of_forall
    intro c
    obtain ⟨y, hy⟩ := c.2
    have hf : f y.1 = c := Subtype.ext ((posteriorClassLabel_of_mem p W y).trans hy)
    exact (PMF.mem_support_map_iff f (p.bind W) c).2 ⟨y.1, y.2, hf⟩

end

end MathLibrary.InformationTheory
