import MathLibrary.InformationTheory.BlockCoding.SupportExact.HammingSupport
import MathLibrary.InformationTheory.BlockCoding.Operational.CodingLimit
import MathLibrary.InformationTheory.DeterministicChannel

/-!
# Zero distortion and vanishing distortion for arbitrary finite alphabets
-/

open scoped BigOperators ENNReal Topology
open Classical Filter Set

namespace MathLibrary.InformationTheory.BlockCoding

open RateDistortion

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
private theorem reproduction_nonempty (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) : Nonempty β := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  obtain ⟨y, _⟩ := hcover x hx
  exact ⟨y⟩

private def exactSymbolMap (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) (x : α) : β :=
  if hx : x ∈ p.support then reproductionOfSupportedLetter p input output hcover ⟨x, hx⟩
  else Classical.choice (reproduction_nonempty p input output hcover)

omit [Fintype α] [Fintype β] in
private theorem exactSymbolMap_label (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) {x : α} (hx : x ∈ p.support) :
    input x = output (exactSymbolMap p input output hcover x) := by
  rw [exactSymbolMap, dif_pos hx]
  exact reproductionOfSupportedLetter_label p input output hcover ⟨x, hx⟩

private theorem labeledChannel_nonneg (p : PMF α) (input : α ↪ γ) (output : β ↪ γ) (W : α → PMF β) :
    0 ≤ channelDistortion p (labeledHamming input output) W := by
  rw [channelDistortion_rows]
  exact Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (labeledHamming_nonneg input output x y))

private theorem exactSymbolChannel_distortion (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) :
    channelDistortion p (labeledHamming input output) (deterministicChannel (exactSymbolMap p input output hcover)) = 0 := by
  change channelDistortion p (labeledHamming input output)
    (fun x => PMF.pure (exactSymbolMap p input output hcover x)) = 0
  rw [channelDistortion_deterministic]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ p.support
  · rw [(labeledHamming_eq_zero_iff input output _ _).2 (exactSymbolMap_label p input output hcover hx), mul_zero]
  · rw [(PMF.apply_eq_zero_iff p x).2 hx, ENNReal.toReal_zero, zero_mul]

theorem zero_hamming_channel_recovers_supported_labels (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (W : α → PMF β) (hzero : channelDistortion p (labeledHamming input output) W = 0)
    {x : α} {y : β} (hx : x ∈ p.support) (hy : y ∈ (W x).support) : input x = output y := by
  let d := labeledHamming input output
  have hrow (x : α) : 0 ≤ ∑ z, (W x z).toReal * d x z :=
    Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (labeledHamming_nonneg input output x z)
  rw [channelDistortion_rows] at hzero
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => mul_nonneg ENNReal.toReal_nonneg
    (hrow z))).1 hzero x (Finset.mem_univ x)
  have hpx := ENNReal.toReal_pos ((PMF.mem_support_iff p x).1 hx) (p.apply_ne_top x)
  have hs := (mul_eq_zero.mp hz).resolve_left hpx.ne'
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
    mul_nonneg ENNReal.toReal_nonneg (labeledHamming_nonneg input output x z))).1 hs y (Finset.mem_univ y)
  have hwy := ENNReal.toReal_pos ((PMF.mem_support_iff (W x) y).1 hy) ((W x).apply_ne_top y)
  exact (labeledHamming_eq_zero_iff input output x y).1 ((mul_eq_zero.mp hterm).resolve_left hwy.ne')

theorem zero_hamming_channel_information (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) (W : α → PMF β)
    (hzero : channelDistortion p (labeledHamming input output) W = 0) :
    mutualInformation (channelJoint p W) = entropy p := by
  let f := exactSymbolMap p input output hcover
  have hW : channelJoint p W = channelJoint p (deterministicChannel f) := by
    refine (channelJoint_eq_iff_rows p W _).2 (fun x hx₀ => ?_)
    have hx : x ∈ p.support := (PMF.mem_support_iff p x).2 hx₀
    have hsubset : (W x).support ⊆ {f x} := by
      intro y hy
      apply Set.mem_singleton_iff.mpr
      exact output.injective
        ((zero_hamming_channel_recovers_supported_labels p input output W hzero hx hy).symm.trans
          (exactSymbolMap_label p input output hcover hx))
    obtain ⟨y, hy⟩ := (W x).support_nonempty
    have hval : y = f x := Set.mem_singleton_iff.mp (hsubset hy)
    have hsup : (W x).support = {f x} :=
      hsubset.antisymm (Set.singleton_subset_iff.mpr (hval ▸ hy))
    have hone := ((W x).apply_eq_one_iff (f x)).2 hsup
    apply PMF.ext
    intro z
    by_cases hz : z = f x
    · rw [hz, hone, deterministicChannel, PMF.pure_apply_self]
    · rw [deterministicChannel, PMF.pure_apply_of_ne (f x) z hz]
      exact ((W x).apply_eq_zero_iff z).2 (fun h => hz (Set.mem_singleton_iff.mp (hsubset h)))
  rw [hW, deterministicChannel_information]
  refine (entropy_map_le_and_eq_iff p f).2.2 ?_
  intro x hx y hy he
  exact input.injective ((exactSymbolMap_label p input output hcover hx).trans
    ((congrArg output he).trans (exactSymbolMap_label p input output hcover hy).symm))

/-- Math Workspace anchor: #h-3078ea73d25fa11f

At zero distortion, mutual information equals the source entropy whenever
the reproduction alphabet contains the support. Supported words determine
the separate exact finite-block template count.
-/
theorem zero_hamming_rateDistortion_eq_entropy (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) :
    rateDistortion p (labeledHamming input output) 0 = ENNReal.ofReal (entropy p) := by
  let W := deterministicChannel (exactSymbolMap p input output hcover)
  have hW := exactSymbolChannel_distortion p input output hcover
  have hI := zero_hamming_channel_information p input output hcover W hW
  rw [rateDistortion_eq_of_optimal p (labeledHamming input output) W hW.le, hI]
  intro V hV
  rw [zero_hamming_channel_information p input output hcover V (hV.antisymm (labeledChannel_nonneg p input output V))]
  exact hI.le

theorem zero_hamming_vanishing_achievable (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) :
    ∃ (L M : ℕ → ℕ) (C : ∀ k, Code α β (L k) (M k)),
      (∀ k, k + 1 ≤ L k) ∧
      Tendsto (fun k => (C k).expectedDistortion p (labeledHamming input output)) atTop (𝓝 0) ∧
      Tendsto (fun k => indexRate (L k) (M k)) atTop (𝓝 (entropy p)) := by
  letI := reproduction_nonempty p input output hcover
  let d := labeledHamming input output
  have hf : minimumDistortion p d ≤ 0 :=
    (minimumDistortion_le p d _).trans_eq (exactSymbolChannel_distortion p input output hcover)
  obtain ⟨L, M, C, hL, hD, hR⟩ := finite_operational_rate_attained p d
    (labeledHamming_nonneg input output) 0 hf
  refine ⟨L, M, C, hL, tendsto_order.2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun k => ha.trans_le (expected_hamming_nonneg p input output (C k))
  · intro b hb
    filter_upwards [hD (b / 2) (half_pos hb)] with k hk
    rw [zero_add] at hk
    exact hk.trans_lt (half_lt_self hb)
  · simpa only [d, zero_hamming_rateDistortion_eq_entropy p input output hcover,
      ENNReal.toReal_ofReal (entropy_nonneg p)] using hR

theorem zero_hamming_vanishing_converse (p : PMF α) (input : α ↪ γ) (output : β ↪ γ)
    (hcover : ReproductionContainsSupport p input output) (L M : ℕ → ℕ) (C : ∀ k, Code α β (L k) (M k))
    (hL : ∀ k, 0 < L k)
    (hLoss : Tendsto (fun k => (C k).expectedDistortion p (labeledHamming input output)) atTop (𝓝 0))
    (r : ℝ) (hr : r < entropy p) : ∀ᶠ k in atTop, r < indexRate (L k) (M k) := by
  letI := reproduction_nonempty p input output hcover
  let d := labeledHamming input output
  have hf : minimumDistortion p d ≤ 0 :=
    (minimumDistortion_le p d _).trans_eq (exactSymbolChannel_distortion p input output hcover)
  have hb (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, (C k).expectedDistortion p d ≤ 0 + η := by
    filter_upwards [hLoss.eventually (gt_mem_nhds hη)] with k hk
    simpa only [zero_add] using hk.le
  refine finite_budget_asymptotic_converse p d 0 hf L M C hL hb r ?_
  simpa only [d, zero_hamming_rateDistortion_eq_entropy p input output hcover,
    ENNReal.toReal_ofReal (entropy_nonneg p)] using hr

end

end MathLibrary.InformationTheory.BlockCoding
