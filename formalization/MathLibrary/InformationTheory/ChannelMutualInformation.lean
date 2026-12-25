import MathLibrary.InformationTheory.ChannelComposition
import MathLibrary.InformationTheory.ConditionalKLAverage

/-! Channel data processing via the KL row-average formula and posterior equality. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal Classical

noncomputable section

variable {α θ β : Type*}

/-- A positive input's transition row is supported in the actual output law. -/
theorem channelRow_support_subset_output (p : PMF α) (W : α → PMF θ) (x : α) (hx : p x ≠ 0) :
    (W x).support ⊆ (p.bind W).support := by
  intro y hy
  exact (PMF.mem_support_bind_iff p W y).2 ⟨x, (p.mem_support_iff x).2 hx, hy⟩

/-- Mutual information is the row-weighted divergence from the actual output marginal. -/
theorem channel_information_divergence_mean [Fintype α] [Fintype θ] (p : PMF α) (W : α → PMF θ) :
    mutualInformation (channelJoint p W) = ∑ x, (p x).toReal * (klDivergence (W x) (p.bind W)).toReal := by
  rw [mutualInformation_eq_conditionalKLAverage, conditionalKLAverage]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p x = 0
  · have hzero : (channelJoint p W).map Prod.fst x = 0 := (channelJoint_fst p W).symm ▸ hx
    rw [dif_neg (not_not_intro hzero), hx, ENNReal.toReal_zero, zero_mul]
  · have hnonzero : (channelJoint p W).map Prod.fst x ≠ 0 := (channelJoint_fst p W).symm ▸ hx
    rw [dif_pos hnonzero, channelJoint_row, channelJoint_fst, channelJoint_snd]

/-- Applying the same channel to each positive conditional row and to the output marginal
gives the first mutual-information bound. Equality requires equality in every positive row. -/
theorem channelCompose_information_by_KL [Fintype α] [Fintype θ] [Fintype β]
    (p : PMF α) (W : α → PMF θ) (V : θ → PMF β) :
    mutualInformation (channelJoint p (channelCompose W V)) ≤ mutualInformation (channelJoint p W) ∧
      (mutualInformation (channelJoint p (channelCompose W V)) = mutualInformation (channelJoint p W) ↔
        ∀ x, p x ≠ 0 → klDivergence ((W x).bind V) ((p.bind W).bind V) = klDivergence (W x) (p.bind W)) := by
  let a (x : α) := (p x).toReal * (klDivergence ((W x).bind V) ((p.bind W).bind V)).toReal
  let b (x : α) := (p x).toReal * (klDivergence (W x) (p.bind W)).toReal
  have hfin (x : α) (hx : p x ≠ 0) : klDivergence (W x) (p.bind W) ≠ ⊤ :=
    (klDivergence_ne_top_iff _ _).2 (channelRow_support_subset_output p W x hx)
  have hfin' (x : α) (hx : p x ≠ 0) : klDivergence ((W x).bind V) ((p.bind W).bind V) ≠ ⊤ :=
    (klDivergence_ne_top_iff _ _).2 (channel_support_mono _ _ V (channelRow_support_subset_output p W x hx))
  have hle (x : α) (_ : x ∈ Finset.univ) : a x ≤ b x := by
    by_cases hx : p x = 0
    · simp [a, b, hx]
    · exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_le_toReal (hfin' x hx) (hfin x hx)).2
        (channel_kl_contraction (W x) (p.bind W) V)) ENNReal.toReal_nonneg
  rw [channel_information_divergence_mean, channel_information_divergence_mean, channelCompose_output]
  change (∑ x, a x) ≤ (∑ x, b x) ∧ (((∑ x, a x) = (∑ x, b x)) ↔ _)
  refine ⟨Finset.sum_le_sum hle, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro hh x hx
    have hp := (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne'
    have heq : a x = b x := hh x (Finset.mem_univ _)
    exact (ENNReal.toReal_eq_toReal_iff' (hfin' x hx) (hfin x hx)).1 (mul_left_cancel₀ hp heq)
  · intro hh x _
    by_cases hx : p x = 0
    · simp [a, b, hx]
    · simp only [a, b, hh x hx]

private theorem process_positive_output (p : PMF α) (W : α → PMF θ) (V : θ → PMF β)
    (y : θ) (z : β) (hyz : p.bind W y * V y z ≠ 0) : p.bind (channelCompose W V) z ≠ 0 := by
  rw [channelCompose_output]
  obtain ⟨hy, hz⟩ := mul_ne_zero_iff.1 hyz
  exact (((p.bind W).bind V).mem_support_iff z).1
    ((PMF.mem_support_bind_iff (p.bind W) V z).2
      ⟨y, ((p.bind W).mem_support_iff y).2 hy, ((V y).mem_support_iff z).2 hz⟩)

/-- Equality with the first-stage information is equivalent to equal source posteriors for
every supported intermediate-output pair. -/
theorem channelCompose_information_eq_iff_posteriors [Fintype α] [Fintype θ] [Fintype β]
    (p : PMF α) (W : α → PMF θ) (V : θ → PMF β) :
    let J := (channelJoint p W).map Prod.swap
    let K := (channelJoint p (channelCompose W V)).map Prod.swap
    mutualInformation (channelJoint p (channelCompose W V)) = mutualInformation (channelJoint p W) ↔
      ∀ y z, p.bind W y * V y z ≠ 0 → ∃ (hy : J.map Prod.fst y ≠ 0) (hz : K.map Prod.fst z ≠ 0),
        conditionalRow J y hy = conditionalRow K z hz := by
  let q := p.bind W
  let r := p.bind (channelCompose W V)
  let J := (channelJoint p W).map Prod.swap
  let K := (channelJoint p (channelCompose W V)).map Prod.swap
  have hm₁ : J.map Prod.fst = q := (PMF.map_comp Prod.swap _ Prod.fst).trans (channelJoint_snd p W)
  have hm₂ : K.map Prod.fst = r :=
    (PMF.map_comp Prod.swap _ Prod.fst).trans (channelJoint_snd p (channelCompose W V))
  have hcell (x : α) (y : θ) (z : β) (hy : J.map Prod.fst y ≠ 0) (hz : K.map Prod.fst z ≠ 0) :
      conditionalRow J y hy x = conditionalRow K z hz x ↔
        (p x * W x y) * r z = (p x * channelCompose W V x z) * q y := by
    have hy' : q y ≠ 0 := hm₁ ▸ hy
    have hz' : r z ≠ 0 := hm₂ ▸ hz
    change conditionalRow ((channelJoint p W).map Prod.swap) y hy x =
      conditionalRow ((channelJoint p (channelCompose W V)).map Prod.swap) z hz x ↔ _
    rw [channelJoint_posterior, channelJoint_posterior]
    simpa only [mul_comm] using (ENNReal.div_eq_div_iff
      (c := p x * W x y) (d := p x * channelCompose W V x z)
      hz' (r.apply_ne_top z) hy' (q.apply_ne_top y))
  rw [(channelCompose_information_by_KL p W V).2]
  constructor
  · intro he y z hyz
    have hq : q y ≠ 0 := (mul_ne_zero_iff.1 hyz).1
    have hr : r z ≠ 0 := process_positive_output p W V y z hyz
    have hV : V y z ≠ 0 := (mul_ne_zero_iff.1 hyz).2
    have hy : J.map Prod.fst y ≠ 0 := hm₁.symm ▸ hq
    have hz : K.map Prod.fst z ≠ 0 := hm₂.symm ▸ hr
    refine ⟨hy, hz, PMF.ext fun x => (hcell x y z hy hz).2 ?_⟩
    by_cases hx : p x = 0
    · simp [hx]
    · have hh := (channel_kl_eq_iff_cross_products (W x) q V
        (channelRow_support_subset_output p W x hx)).1 (he x hx) z y
      rw [← channelCompose_output] at hh
      have hc : W x y * r z = channelCompose W V x z * q y := by
        apply (ENNReal.mul_left_inj hV ((V y).apply_ne_top z)).1
        calc
          _ = (W x y * V y z) * r z := by ac_rfl
          _ = (q y * V y z) * channelCompose W V x z := hh
          _ = _ := by ac_rfl
      rw [mul_assoc, mul_assoc, hc]
  · intro he x hx
    apply (channel_kl_eq_iff_cross_products (W x) q V (channelRow_support_subset_output p W x hx)).2
    intro z y
    by_cases hv : V y z = 0
    · simp [hv]
    · by_cases hq : q y = 0
      · have hw : W x y = 0 := by
          by_contra hw
          exact (q.mem_support_iff y).1 (channelRow_support_subset_output p W x hx
            (((W x).mem_support_iff y).2 hw)) hq
        simp [hq, hw]
      · obtain ⟨hy, hz, hh⟩ := he y z (mul_ne_zero hq hv)
        have hc := (hcell x y z hy hz).1 (congrArg (fun u : PMF α => u x) hh)
        rw [mul_assoc, mul_assoc] at hc
        have hp := (ENNReal.mul_right_inj hx (p.apply_ne_top x)).1 hc
        rw [← channelCompose_output]
        change (W x y * V y z) * r z = (q y * V y z) * channelCompose W V x z
        calc
          _ = (W x y * r z) * V y z := by ac_rfl
          _ = (channelCompose W V x z * q y) * V y z := by rw [hp]
          _ = _ := by ac_rfl

private theorem pmf_swap_swap (p : PMF (α × θ)) : (p.map Prod.swap).map Prod.swap = p := by
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- A finite two-stage observation has both information bounds. The first equality compares the
posteriors of the source at positive intermediate-output pairs. The second compares the true
final-output conditional rows for positive source-intermediate pairs. -/
theorem channelCompose_information_two_sides [Fintype α] [Fintype θ] [Fintype β]
    (p : PMF α) (W : α → PMF θ) (V : θ → PMF β) :
    let J := (channelJoint p W).map Prod.swap
    let K := (channelJoint p (channelCompose W V)).map Prod.swap
    let I₁ := mutualInformation (channelJoint p W)
    let I₂ := mutualInformation (channelJoint (p.bind W) V)
    let I := mutualInformation (channelJoint p (channelCompose W V))
    I ≤ min I₁ I₂ ∧
      (I = I₁ ↔ ∀ y z, p.bind W y * V y z ≠ 0 →
        ∃ (hy : J.map Prod.fst y ≠ 0) (hz : K.map Prod.fst z ≠ 0), conditionalRow J y hy = conditionalRow K z hz) ∧
      (I = I₂ ↔ ∀ x y, p x * W x y ≠ 0 → V y = channelCompose W V x) := by
  let q := p.bind W
  let r := q.bind V
  let R₁ := reverseChannelAgainst p W
  let R₂ := reverseChannelAgainst q V
  have hY : ((channelJoint r R₂).map Prod.swap) = channelJoint q V := by
    rw [reverseChannelAgainst_joint, pmf_swap_swap]
  have hX : ((channelJoint r (channelCompose R₂ R₁)).map Prod.swap) = channelJoint p (channelCompose W V) := by
    rw [channelCompose_reverse_joint, pmf_swap_swap]
  have hIY : mutualInformation (channelJoint r R₂) = mutualInformation (channelJoint q V) := by
    rw [← hY, mutualInformation_swap]
  have hIX : mutualInformation (channelJoint r (channelCompose R₂ R₁)) =
      mutualInformation (channelJoint p (channelCompose W V)) := by
    rw [← hX, mutualInformation_swap]
  have hq : r.bind R₂ = q := by
    have hzero := (klDivergence_eq_zero_iff r r).2 rfl
    have hqzero := (klDivergence_eq_zero_iff q q).2 rfl
    exact (reverseChannelAgainst_recovers q q V (fun _ hy => hy) (hzero.trans hqzero.symm)).1
  have hright := (channelCompose_information_by_KL r R₂ R₁).1
  rw [hIX, hIY] at hright
  refine ⟨le_min ((channelCompose_information_by_KL p W V).1) hright,
    channelCompose_information_eq_iff_posteriors p W V, ?_⟩
  have hrev := channelCompose_information_eq_iff_posteriors r R₂ R₁
  dsimp only at hrev
  rw [hIX, hIY, hq, hY, hX] at hrev
  change (mutualInformation (channelJoint p (channelCompose W V)) = mutualInformation (channelJoint q V)) ↔ _
  rw [hrev]
  constructor
  · intro hp x y hxy
    have hyx : q y * R₁ y x ≠ 0 := (reverseChannelAgainst_mass p W y x).symm ▸ hxy
    obtain ⟨hy, hx, he⟩ := hp y x hyx
    rw [channelJoint_row, channelJoint_row] at he
    exact he
  · intro hp y x hyx
    have hxy : p x * W x y ≠ 0 := reverseChannelAgainst_mass p W y x ▸ hyx
    have hpx : p x ≠ 0 := (mul_ne_zero_iff.1 hxy).1
    have hqy : q y ≠ 0 := (mul_ne_zero_iff.1 hyx).1
    have hy : (channelJoint q V).map Prod.fst y ≠ 0 := (channelJoint_fst q V).symm ▸ hqy
    have hx : (channelJoint p (channelCompose W V)).map Prod.fst x ≠ 0 :=
      (channelJoint_fst p (channelCompose W V)).symm ▸ hpx
    refine ⟨hy, hx, ?_⟩
    rw [channelJoint_row, channelJoint_row]
    exact hp x y hxy

/-- Both single-stage capacities bound the cascade. Equality with either bound requires one
input attaining the relevant single-stage capacity and retaining all its information. -/
theorem channelCompose_capacity [Fintype α] [Fintype θ] [Fintype β] [Nonempty α]
    (W : α → PMF θ) (V : θ → PMF β) :
    let U := channelCompose W V
    channelCapacity U ≤ min (channelCapacity W) (channelCapacity V) ∧
      (channelCapacity U = channelCapacity W ↔ ∃ p : PMF α,
        mutualInformation (channelJoint p U) = mutualInformation (channelJoint p W) ∧
        mutualInformation (channelJoint p W) = channelCapacity W) ∧
      (channelCapacity U = channelCapacity V ↔ ∃ p : PMF α,
        mutualInformation (channelJoint p U) = mutualInformation (channelJoint (p.bind W) V) ∧
        mutualInformation (channelJoint (p.bind W) V) = channelCapacity V) := by
  let U := channelCompose W V
  obtain ⟨p₀, hp₀⟩ := channelCapacity_attained U
  have hboth := (channelCompose_information_two_sides p₀ W V).1
  change mutualInformation (channelJoint p₀ U) ≤
    min (mutualInformation (channelJoint p₀ W)) (mutualInformation (channelJoint (p₀.bind W) V)) at hboth
  have hfirst := hboth.trans (min_le_left _ _)
  have hsecond := hboth.trans (min_le_right _ _)
  have hW := mutualInformation_le_channelCapacity p₀ W
  have hV := mutualInformation_le_channelCapacity (p₀.bind W) V
  have hcap₁ : channelCapacity U ≤ channelCapacity W := hp₀ ▸ hfirst.trans hW
  have hcap₂ : channelCapacity U ≤ channelCapacity V := hp₀ ▸ hsecond.trans hV
  refine ⟨le_min hcap₁ hcap₂, ?_, ?_⟩
  · change channelCapacity U = channelCapacity W ↔ _
    constructor
    · intro h
      have hf : mutualInformation (channelJoint p₀ U) = channelCapacity W := hp₀.trans h
      exact ⟨p₀, le_antisymm hfirst (hf.symm ▸ hW), le_antisymm hW (hf ▸ hfirst)⟩
    · rintro ⟨p, h₁, h₂⟩
      have hl := mutualInformation_le_channelCapacity p U
      exact le_antisymm hcap₁ ((h₁.trans h₂) ▸ hl)
  · change channelCapacity U = channelCapacity V ↔ _
    constructor
    · intro h
      have hf : mutualInformation (channelJoint p₀ U) = channelCapacity V := hp₀.trans h
      exact ⟨p₀, le_antisymm hsecond (hf.symm ▸ hV), le_antisymm hV (hf ▸ hsecond)⟩
    · rintro ⟨p, h₁, h₂⟩
      have hl := mutualInformation_le_channelCapacity p U
      exact le_antisymm hcap₂ ((h₁.trans h₂) ▸ hl)

end

end MathLibrary.InformationTheory
