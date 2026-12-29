import MathLibrary.InformationTheory.BlockCoding.Operational.RightContinuity
import MathLibrary.InformationTheory.BlockCoding.Converse.Bounds
import MathLibrary.InformationTheory.BlockCoding.RandomCoding.Achievability

/-!
# Operational rate-distortion for finite independent sources
-/

open scoped ENNReal Topology
open Set Filter

namespace MathLibrary.InformationTheory.BlockCoding

open RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Rate and distortion are allowed the same arbitrary positive slack.
The encoder and decoder exist at every sufficiently large positive block length. -/
def HasOperationalRate (p : PMF α) (d : α → β → ℝ) (D r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
    ∃ (M : ℕ) (C : Code α β n M), 0 < M ∧
      indexRate n M ≤ r + ε ∧ C.expectedDistortion p d ≤ D + ε

variable [Nonempty β]

theorem hasOperationalRate_of_rateDistortion_le (p : PMF α) (d : α → β → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (D r : ℝ) (hD : minimumDistortion p d ≤ D)
    (hr : (rateDistortion p d D).toReal ≤ r) : HasOperationalRate p d D r := by
  intro ε hε
  obtain ⟨W, hW, hR⟩ := rateDistortion_attained p d hD
  have hI : mutualInformation (channelJoint p W) ≤ r := by
    simpa only [hR, ENNReal.toReal_ofReal (mutualInformation_nonneg _)] using hr
  obtain ⟨N, hN⟩ := lossy_block_achievability p d W hd ε hε
  refine ⟨N, fun n hnN => ?_⟩
  obtain ⟨hn, M, C, hM, hrate, hloss⟩ := hN n hnN
  exact ⟨hn, M, C, hM, hrate.trans (add_le_add hI le_rfl), hloss.trans (add_le_add hW le_rfl)⟩

private theorem right_slack_above (p : PMF α) (d : α → β → ℝ) (D : ℝ)
    (hD : minimumDistortion p d ≤ D) {r : ℝ} (hr : r < (rateDistortion p d D).toReal) :
    ∃ η : ℝ, 0 < η ∧ r < (rateDistortion p d (D + η)).toReal := by
  have hv : {E | r < (rateDistortion p d E).toReal} ∈ 𝓝[Ici D] D :=
    (rateDistortion_rightContinuous_real p d D hD).eventually (lt_mem_nhds hr)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hv
  let η := δ / 2
  have hη : 0 < η := half_pos hδ
  refine ⟨η, hη, hball ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    rw [add_sub_cancel_left, abs_of_pos hη]
    exact half_lt_self hδ
  · exact le_add_of_nonneg_right hη.le

/-- An asymptotic distortion bound controls all sufficiently late rates,
even if the rates or the distortions do not have limits. -/
theorem finite_budget_asymptotic_converse (p : PMF α) (d : α → β → ℝ) (D : ℝ)
    (hD : minimumDistortion p d ≤ D) (L M : ℕ → ℕ) (C : ∀ k, Code α β (L k) (M k))
    (hL : ∀ k, 0 < L k)
    (hbudget : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, (C k).expectedDistortion p d ≤ D + η)
    (r : ℝ) (hr : r < (rateDistortion p d D).toReal) :
    ∀ᶠ k in atTop, r < indexRate (L k) (M k) := by
  obtain ⟨η, hη, hthreshold⟩ := right_slack_above p d D hD hr
  filter_upwards [hbudget η hη] with k hk
  exact hthreshold.trans_le (finite_block_converse_budget (C k) p d (hL k) hk).2

theorem rateDistortion_le_of_hasOperationalRate (p : PMF α) (d : α → β → ℝ)
    (D r : ℝ) (hD : minimumDistortion p d ≤ D) (h : HasOperationalRate p d D r) :
    (rateDistortion p d D).toReal ≤ r := by
  by_contra! hr
  let s := (r + (rateDistortion p d D).toReal) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < (rateDistortion p d D).toReal := by dsimp [s]; linarith
  obtain ⟨η, hη, hthreshold⟩ := right_slack_above p d D hD hsR
  let ε := min η ((s - r) / 2)
  have hε : 0 < ε := lt_min hη (half_pos (sub_pos.mpr hrs))
  have hεη : ε ≤ η := min_le_left _ _
  have hεr : ε ≤ (s - r) / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := h ε hε
  obtain ⟨hn, M, C, _, hrate, hloss⟩ := hN N le_rfl
  have hlow := (finite_block_converse_budget C p d hn (hloss.trans (add_le_add le_rfl hεη))).2
  exact (hthreshold.trans_le (hlow.trans hrate)).not_ge (by linarith)

/-- Math Workspace anchor: #h-332d6ced39b3387c

For a feasible finite-source distortion budget, the actual rate-distortion
value is exactly the least operational rate for fixed-length block codes.
-/
theorem finite_operational_rateDistortion (p : PMF α) (d : α → β → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (D r : ℝ) (hD : minimumDistortion p d ≤ D) :
    HasOperationalRate p d D r ↔ (rateDistortion p d D).toReal ≤ r :=
  ⟨rateDistortion_le_of_hasOperationalRate p d D r hD,
    hasOperationalRate_of_rateDistortion_le p d hd D r hD⟩

/-- At the optimal rate the actual rates can be made to converge, with
unbounded block lengths and limiting distortion at most the requested budget. -/
theorem finite_operational_rate_attained (p : PMF α) (d : α → β → ℝ) (hd : ∀ x y, 0 ≤ d x y)
    (D : ℝ) (hD : minimumDistortion p d ≤ D) :
    ∃ (L M : ℕ → ℕ) (C : ∀ k, Code α β (L k) (M k)),
      (∀ k, k + 1 ≤ L k) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, (C k).expectedDistortion p d ≤ D + η) ∧
      Tendsto (fun k => indexRate (L k) (M k)) atTop (𝓝 ((rateDistortion p d D).toReal)) := by
  let r := (rateDistortion p d D).toReal
  have hOp : HasOperationalRate p d D r := (finite_operational_rateDistortion p d hd D r hD).2 le_rfl
  let slack (k : ℕ) : ℝ := 1 / (k + 1 : ℕ)
  have hs (k : ℕ) : 0 < slack k := by
    dsimp [slack]
    positivity
  have hSlack : Tendsto slack atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hCodes (k : ℕ) : ∃ (n m : ℕ) (C : Code α β n m), k + 1 ≤ n ∧
      indexRate n m ≤ r + slack k ∧ C.expectedDistortion p d ≤ D + slack k := by
    obtain ⟨N, hN⟩ := hOp (slack k) (hs k)
    let n := max N (k + 1)
    obtain ⟨_, m, C, _, hrate, hdist⟩ := hN n (le_max_left _ _)
    exact ⟨n, m, C, le_max_right _ _, hrate, hdist⟩
  choose L M C hL hRate hLoss using hCodes
  have hbudget (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, (C k).expectedDistortion p d ≤ D + η := by
    filter_upwards [hSlack.eventually (gt_mem_nhds hη)] with k hk
    exact (hLoss k).trans (add_le_add le_rfl hk.le)
  refine ⟨L, M, C, hL, hbudget, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    exact finite_budget_asymptotic_converse p d D hD L M C
      (fun k => (Nat.zero_lt_succ k).trans_le (hL k)) hbudget a ha
  · intro b hb
    have hv : Tendsto (fun k => r + slack k) atTop (𝓝 r) := by
      simpa only [add_zero] using hSlack.const_add r
    filter_upwards [hv.eventually (gt_mem_nhds hb)] with k hk
    exact (hRate k).trans_lt hk

end

end MathLibrary.InformationTheory.BlockCoding
