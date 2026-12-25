import MathLibrary.InformationTheory.ChannelRelativeEntropy

/-! A common reverse channel for the equality case of finite KL contraction. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal Classical

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Use the reference posterior on supported outputs and the reference prior on unused outputs. -/
def reverseChannelAgainst (q : PMF α) (W : α → PMF β) (y : β) : PMF α :=
  let J := (channelJoint q W).map Prod.swap
  if h : J.map Prod.fst y ≠ 0 then conditionalRow J y h else q

/-- The reference output weight times the reverse row reproduces every joint cell. -/
theorem reverseChannelAgainst_mass (q : PMF α) (W : α → PMF β) (y : β) (x : α) :
    q.bind W y * reverseChannelAgainst q W y x = q x * W x y := by
  by_cases hy : q.bind W y = 0
  · have hz := hy
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero] at hz
    rw [hy, zero_mul, hz x]
  · have hm : ((channelJoint q W).map Prod.swap).map Prod.fst = q.bind W :=
      (PMF.map_comp Prod.swap (channelJoint q W) Prod.fst).trans (channelJoint_snd q W)
    have hy' : ((channelJoint q W).map Prod.swap).map Prod.fst y ≠ 0 := hm.symm ▸ hy
    unfold reverseChannelAgainst
    rw [dif_pos hy', channelJoint_posterior, mul_comm]
    exact ENNReal.div_mul_cancel hy ((q.bind W).apply_ne_top y)

omit [Fintype α] in
private theorem bind_of_reverse_mass (p : PMF α) (W : α → PMF β) (R : β → PMF α)
    (h : ∀ y x, p.bind W y * R y x = p x * W x y) : (p.bind W).bind R = p := by
  apply PMF.ext
  intro x
  rw [PMF.bind_apply, tsum_fintype]
  simp only [h, ← Finset.mul_sum]
  have hs := (W x).tsum_coe
  rw [tsum_fintype] at hs
  rw [hs, mul_one]

/-- At finite equality the same explicit reference reverse channel recovers both input laws. -/
theorem reverseChannelAgainst_recovers (p q : PMF α) (W : α → PMF β) (h : p.support ⊆ q.support)
    (he : klDivergence (p.bind W) (q.bind W) = klDivergence p q) :
    (p.bind W).bind (reverseChannelAgainst q W) = p ∧
      (q.bind W).bind (reverseChannelAgainst q W) = q := by
  have hc := (channel_kl_eq_iff_cross_products p q W h).1 he
  refine ⟨bind_of_reverse_mass p W _ ?_, bind_of_reverse_mass q W _ (reverseChannelAgainst_mass q W)⟩
  intro y x
  by_cases hy : q.bind W y = 0
  · have hp : p.bind W y = 0 := by
      by_contra hp
      exact ((q.bind W).mem_support_iff y).1
        (channel_support_mono p q W h (((p.bind W).mem_support_iff y).2 hp)) hy
    have hz := hp
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero] at hz
    rw [hp, zero_mul, hz x]
  · apply (ENNReal.mul_left_inj hy ((q.bind W).apply_ne_top y)).1
    calc
      _ = p.bind W y * (q.bind W y * reverseChannelAgainst q W y x) := by ac_rfl
      _ = p.bind W y * (q x * W x y) := by rw [reverseChannelAgainst_mass]
      _ = _ := by rw [mul_comm, ← hc y x]

/-- With supported inputs, equality is equivalent to recovery by a common stochastic channel. -/
theorem channel_kl_eq_iff_common_recovery (p q : PMF α) (W : α → PMF β) (h : p.support ⊆ q.support) :
    klDivergence (p.bind W) (q.bind W) = klDivergence p q ↔
      ∃ R : β → PMF α, (p.bind W).bind R = p ∧ (q.bind W).bind R = q := by
  constructor
  · intro he
    exact ⟨reverseChannelAgainst q W, reverseChannelAgainst_recovers p q W h he⟩
  · rintro ⟨R, hp, hq⟩
    have hb := channel_kl_contraction (p.bind W) (q.bind W) R
    rw [hp, hq] at hb
    exact le_antisymm (channel_kl_contraction p q W) hb

end

end MathLibrary.InformationTheory
