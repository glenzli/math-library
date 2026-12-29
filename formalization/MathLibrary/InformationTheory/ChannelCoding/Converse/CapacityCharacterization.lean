import MathLibrary.InformationTheory.ChannelCoding.Converse.ChannelConverse

/-!
# Operational capacity for deterministic finite block codes
-/

open scoped Topology
open Classical Filter Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]

/-- Reliable average-error rate with arbitrarily small rate and error slack
at every sufficiently large block length. -/
def ReliableAverageRate (W : α → PMF β) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (M : ℕ) (hM : 0 < M) (C : ChannelCode α β n M),
      r - ε ≤ C.rate ∧ C.rate ≤ r + ε ∧
        (letI : NeZero M := ⟨hM.ne'⟩; C.averageError W ≤ ε)

theorem channelCapacity_nonneg (W : α → PMF β) : 0 ≤ channelCapacity W := by
  obtain ⟨p,hp⟩ := channelCapacity_attained W
  rw [← hp]
  exact mutualInformation_nonneg _

omit [Fintype α] in
theorem zero_is_reliable_average_rate (W : α → PMF β) : ReliableAverageRate W 0 := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  let C : ChannelCode α β n 1 := ⟨fun _ _ => Classical.choice ‹Nonempty α›, fun _ => 0⟩
  have hr : C.rate = 0 := by simp [ChannelCode.rate, indexRate]
  have hEvent : {z : Fin 1 × (Fin n → β) | C.decode z.2 ≠ z.1} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
    exact ⟨fun h => h (Subsingleton.elim _ _), False.elim⟩
  have hErr : C.averageError W = 0 := by
    simp [ChannelCode.averageError, hEvent, eventProb]
  exact ⟨1, by decide, C, by linarith, by linarith, by rw [hErr]; exact hε.le⟩

theorem capacity_is_reliable_average_rate (W : α → PMF β) : ReliableAverageRate W (channelCapacity W) := by
  have hC := channelCapacity_nonneg W
  rcases eq_or_lt_of_le hC with hz | hp
  · rw [← hz]
    exact zero_is_reliable_average_rate W
  · intro ε hε
    let d := min (channelCapacity W / 2) (ε / 2)
    have hd : 0 < d := lt_min (half_pos hp) (half_pos hε)
    have hdc : d ≤ channelCapacity W / 2 := min_le_left _ _
    have hde : d ≤ ε / 2 := min_le_right _ _
    let r := channelCapacity W - d
    have hr : 0 < r := by dsimp [r]; linarith
    have hlt : r < channelCapacity W := by dsimp [r]; linarith
    obtain ⟨N,hN⟩ := finite_channel_achievable_below_capacity W r hr hlt (ε / 2) (half_pos hε)
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨M,hM,C,hlo,hhi,hErr⟩ := (hN n hn).1
    refine ⟨M,hM,C,?_,?_,hErr.trans (half_le_self hε.le)⟩
    · dsimp [r] at hlo
      linarith
    · linarith

theorem reliable_average_rate_le_capacity (W : α → PMF β) (r : ℝ)
    (h : ReliableAverageRate W r) : r ≤ channelCapacity W := by
  by_contra! hr
  let cap := channelCapacity W
  have hc : 0 ≤ cap := channelCapacity_nonneg W
  have hr₀ : 0 < r := hc.trans_lt hr
  let d := (r - cap) / 4
  have hd : 0 < d := by dsimp [d, cap]; linarith
  let ε := min d (d / r)
  have hε : 0 < ε := lt_min hd (div_pos hd hr₀)
  have hεd : ε ≤ d := min_le_left _ _
  have hεr : ε ≤ d / r := min_le_right _ _
  obtain ⟨N,hN⟩ := h ε hε
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hd)
  obtain ⟨N',hN'⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and hsmall)
  let n := max N N'
  obtain ⟨hn,hRecip⟩ := hN' n (le_max_right _ _)
  obtain ⟨M,hM,C,hRate,_,hErr⟩ := hN n (le_max_left _ _)
  letI : NeZero M := ⟨hM.ne'⟩
  have hRate' : r - d ≤ C.rate := by linarith
  have hm2 : 2 ≤ M := by
    by_contra! hsmallM
    have hOne : M = 1 := by omega
    have hz : C.rate = 0 := by simp [ChannelCode.rate,indexRate,hOne]
    rw [hz] at hRate'
    dsimp [d,cap] at hRate'
    dsimp [cap] at hc
    linarith
  let e := C.averageError W
  have he0 : 0 ≤ e := eventProb_nonneg _ _
  have he1 : e ≤ 1 := eventProb_le_one _ _
  have heR : e * r ≤ d := (le_div_iff₀ hr₀).1 (hErr.trans hεr)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := (finite_channel_weak_converse C W hm2).trans
    (add_le_add le_rfl (binaryEntropyBits_le_one e))
  have hWeak : (1-e) * C.rate ≤ cap + 1 / n := by
    have hx := div_le_div_of_nonneg_right hb hnR.le
    rw [add_div, mul_div_cancel_left₀ _ hnR.ne', mul_div_assoc] at hx
    exact hx
  have hx : r - d - d ≤ (1-e) * C.rate := by
    calc
      _ ≤ r - d - e * r := by linarith
      _ ≤ r - d - e * (r - d) := by
        have heprod := mul_le_mul_of_nonneg_left (show r - d ≤ r by linarith) he0
        linarith
      _ = (1-e) * (r-d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRate' (sub_nonneg.mpr he1)
  dsimp [d, cap] at hx hRecip hWeak
  linarith

/-- The greatest reliable average-error rate is the actual one-use capacity.
The constant one-message code covers the zero-capacity endpoint. -/
theorem channelCapacity_isGreatest_reliable_average_rate (W : α → PMF β) :
    IsGreatest {r | 0 ≤ r ∧ ReliableAverageRate W r} (channelCapacity W) :=
  ⟨⟨channelCapacity_nonneg W, capacity_is_reliable_average_rate W⟩,
    fun _ hr => reliable_average_rate_le_capacity W _ hr.2⟩

end

end MathLibrary.InformationTheory.ChannelCoding
