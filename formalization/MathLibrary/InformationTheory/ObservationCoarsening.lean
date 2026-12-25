import MathLibrary.InformationTheory.ObservedKernel
import MathLibrary.InformationTheory.FiniteEntropyTables

/-! A deterministic coarsening preserves information exactly when it groups identical posteriors. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal Classical

noncomputable section

variable {θ α β : Type*}

private def reverseCoarsening (q : PMF (θ × α)) (f : θ → β) : PMF (β × (α × θ)) :=
  q.map fun yx => (f yx.1, (yx.2, yx.1))

private theorem reverseCoarsening_fst (q : PMF (θ × α)) (f : θ → β) :
    (reverseCoarsening q f).map Prod.fst = (q.map Prod.fst).map f := by
  simp only [reverseCoarsening, PMF.map_comp, Function.comp_def]

private theorem reverseCoarsening_mass (q : PMF (θ × α)) (f : θ → β) (z : β) (x : α) (y : θ) :
    reverseCoarsening q f (z, (x, y)) = if z = f y then q (y, x) else 0 := by
  rw [reverseCoarsening, PMF.map_apply, tsum_eq_single (y, x)]
  · simp
  · intro a ha
    have hn : (z, (x, y)) ≠ (f a.1, (a.2, a.1)) := by
      intro h
      exact ha (congrArg (fun b : β × (α × θ) => (b.2.2, b.2.1)) h).symm
    rw [if_neg hn]

private theorem reverseCoarsening_positive (q : PMF (θ × α)) (f : θ → β)
    (y : θ) (hy : q.map Prod.fst y ≠ 0) : (reverseCoarsening q f).map Prod.fst (f y) ≠ 0 := by
  rw [reverseCoarsening_fst]
  exact (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff f (q.map Prod.fst) (f y)).mpr
    ⟨y, (PMF.mem_support_iff _ _).mpr hy, rfl⟩)

variable [Fintype θ] [Fintype α] [Fintype β]

private theorem reverseCoarsening_oldObservation_mass (q : PMF (θ × α)) (f : θ → β)
    (z : β) (hz : (reverseCoarsening q f).map Prod.fst z ≠ 0) (y : θ) :
    (conditionalRow (reverseCoarsening q f) z hz).map Prod.snd y =
      if z = f y then q.map Prod.fst y / (reverseCoarsening q f).map Prod.fst z else 0 := by
  rw [snd_mass]
  by_cases hf : z = f y
  · simp only [conditionalRow_mass, reverseCoarsening_mass, if_pos hf, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← fst_mass]
  · simp [conditionalRow_mass, reverseCoarsening_mass, hf]

private theorem reverseCoarsening_factor (q : PMF (θ × α)) (f : θ → β)
    (z : β) (hz : (reverseCoarsening q f).map Prod.fst z ≠ 0) (y : θ)
    (hy : q.map Prod.fst y ≠ 0) (hf : z = f y) (x : α) :
    conditionalRow (reverseCoarsening q f) z hz (x, y) =
      conditionalRow q y hy x * (conditionalRow (reverseCoarsening q f) z hz).map Prod.snd y := by
  rw [reverseCoarsening_oldObservation_mass, if_pos hf, conditionalRow_mass, conditionalRow_mass,
    reverseCoarsening_mass, if_pos hf]
  calc
    q (y, x) / (reverseCoarsening q f).map Prod.fst z =
        (q (y, x) / q.map Prod.fst y * q.map Prod.fst y) / (reverseCoarsening q f).map Prod.fst z := by
      rw [ENNReal.div_mul_cancel hy ((q.map Prod.fst).apply_ne_top y)]
    _ = _ := by rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]

private theorem reverseCoarsening_posteriors (q : PMF (θ × α)) (f : θ → β) :
    FiniteMarkov (reverseCoarsening q f) ↔
      ∀ y (hy : q.map Prod.fst y ≠ 0) y' (hy' : q.map Prod.fst y' ≠ 0),
        f y = f y' → conditionalRow q y hy = conditionalRow q y' hy' := by
  constructor
  · intro h y hy y' hy' hf
    let z := f y
    have hz : (reverseCoarsening q f).map Prod.fst z ≠ 0 := reverseCoarsening_positive q f y hy
    let r := conditionalRow (reverseCoarsening q f) z hz
    have hrow (a : θ) (ha : q.map Prod.fst a ≠ 0) (hfa : z = f a) :
        conditionalRow q a ha = r.map Prod.fst := by
      have hweight : r.map Prod.snd a ≠ 0 := by
        change (conditionalRow (reverseCoarsening q f) z hz).map Prod.snd a ≠ 0
        rw [reverseCoarsening_oldObservation_mass, if_pos hfa]
        exact fun hzero => (ENNReal.div_eq_zero_iff.mp hzero).elim ha
          (((reverseCoarsening q f).map Prod.fst).apply_ne_top z)
      have hfinite : r.map Prod.snd a ≠ ⊤ := (r.map Prod.snd).apply_ne_top a
      ext x
      have hx : conditionalRow q a ha x * r.map Prod.snd a =
          r.map Prod.fst x * r.map Prod.snd a :=
        (reverseCoarsening_factor q f z hz a ha hfa x).symm.trans (h z hz x a)
      have hquot := congrArg (fun u : ℝ≥0∞ => u / r.map Prod.snd a) hx
      calc
        _ = conditionalRow q a ha x * r.map Prod.snd a / r.map Prod.snd a :=
          (ENNReal.mul_div_cancel_right hweight hfinite).symm
        _ = r.map Prod.fst x * r.map Prod.snd a / r.map Prod.snd a := hquot
        _ = _ := ENNReal.mul_div_cancel_right hweight hfinite
    exact (hrow y hy rfl).trans (hrow y' hy' hf).symm
  · intro h z hz
    have hpre : z ∈ ((reverseCoarsening q f).map Prod.fst).support :=
      (PMF.mem_support_iff _ _).mpr hz
    rw [reverseCoarsening_fst] at hpre
    obtain ⟨y₀, hy₀, hf₀⟩ := (PMF.mem_support_map_iff f (q.map Prod.fst) z).mp hpre
    have hpos := (PMF.mem_support_iff _ _).mp hy₀
    let r := conditionalRow (reverseCoarsening q f) z hz
    let c := conditionalRow q y₀ hpos
    have hfactor (x : α) (y : θ) : r (x, y) = c x * r.map Prod.snd y := by
      by_cases hf : z = f y
      · by_cases hy : q.map Prod.fst y = 0
        · have hcell : q (y, x) = 0 := by
            exact le_antisymm (hy ▸ cell_le_fst q y x) (zero_le _)
          change conditionalRow (reverseCoarsening q f) z hz (x, y) =
            c x * (conditionalRow (reverseCoarsening q f) z hz).map Prod.snd y
          simp only [reverseCoarsening_oldObservation_mass, if_pos hf, hy, ENNReal.zero_div, mul_zero,
            conditionalRow_mass, reverseCoarsening_mass, hcell]
        · have he : conditionalRow q y hy = c := h y hy y₀ hpos (hf.symm.trans hf₀.symm)
          simpa only [he] using reverseCoarsening_factor q f z hz y hy hf x
      · change conditionalRow (reverseCoarsening q f) z hz (x, y) =
          c x * (conditionalRow (reverseCoarsening q f) z hz).map Prod.snd y
        simp only [reverseCoarsening_oldObservation_mass, if_neg hf, mul_zero,
          conditionalRow_mass, reverseCoarsening_mass, ENNReal.zero_div]
    have hm (x : α) : r.map Prod.fst x = c x := by
      rw [fst_mass]
      simp only [hfactor, ← Finset.mul_sum]
      have hs := (r.map Prod.snd).tsum_coe
      rw [tsum_fintype] at hs
      rw [hs, mul_one]
    intro x y
    exact (hfactor x y).trans (by rw [hm x])

/-- Two positive old observations may be merged exactly when their posteriors agree. -/
theorem coarsening_information_eq_iff (q : PMF (θ × α)) (f : θ → β) :
    mutualInformation (q.map fun yx => (yx.2, f yx.1)) = mutualInformation (q.map Prod.swap) ↔
      ∀ y (hy : q.map Prod.fst y ≠ 0) y' (hy' : q.map Prod.fst y' ≠ 0),
        f y = f y' → conditionalRow q y hy = conditionalRow q y' hy' := by
  let p := appendObservedKernel q (fun y => PMF.pure (f y))
  have hM : FiniteMarkov p := appendObservedKernel_markov _ _
  have hf : p.map (fun a => (a.2.1, a.1)) = q.map Prod.swap := by
    calc
      _ = (p.map fun a => (a.1, a.2.1)).map Prod.swap :=
        (PMF.map_comp (fun a => (a.1, a.2.1)) p Prod.swap).symm
      _ = _ := by rw [show (p.map fun a => (a.1, a.2.1)) = q from appendObservedKernel_pair _ _]
  have hg : p.map (fun a => (a.2.1, a.2.2)) = q.map (fun a => (a.2, f a.1)) := by
    simp only [p, appendObservedKernel, PMF.map_bind, PMF.pure_map]
    rfl
  have hr : p.map (fun a => (a.2.2, (a.2.1, a.1))) = reverseCoarsening q f := by
    simp only [p, appendObservedKernel, PMF.map_bind, PMF.pure_map]
    rfl
  have h := (finite_markov_data_processing p hM).2
  rw [hf, hg, hr] at h
  exact h.trans (reverseCoarsening_posteriors q f)

/-- Take the old observation to be both independent fair bits and the target to be the first. -/
def fairPairObservation : PMF ((Bool × Bool) × Bool) :=
  (productLaw fairCoin fairCoin).map fun xn => (xn, xn.1)

/-- Dropping the second bit merges two positive outcomes for each first bit and preserves a bit
of mutual information about the first bit. -/
theorem fairPairObservation_coarsening :
    (∀ x n, ((fairPairObservation.map Prod.fst) (x, n)).toReal = 1 / 4) ∧
      mutualInformation (fairPairObservation.map Prod.swap) = 1 ∧
      mutualInformation (fairPairObservation.map (fun a => (a.2, a.1.1))) = 1 := by
  have hOld : fairPairObservation.map Prod.fst = productLaw fairCoin fairCoin := by
    rw [fairPairObservation, PMF.map_comp]
    exact PMF.map_id _
  have hSource : fairPairObservation.map Prod.snd = fairCoin := by
    rw [fairPairObservation, PMF.map_comp]
    exact productLaw_fst fairCoin fairCoin
  have hNew : (fairPairObservation.map fun a => (a.2, a.1.1)) = fairCoin.map fun b => (b, b) := by
    have h := PMF.map_comp Prod.fst (productLaw fairCoin fairCoin) (fun b => (b, b))
    rw [productLaw_fst] at h
    rw [fairPairObservation, PMF.map_comp]
    exact h.symm
  have hCond : conditionalEntropy fairPairObservation = 0 := by
    apply (conditionalEntropy_eq_zero_iff_function _).mpr
    refine ⟨Prod.fst, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_⟩
    rw [fairPairObservation, PMF.support_map]
    rintro _ ⟨a, _, rfl⟩
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x n
    rw [hOld, productLaw_mass, fairCoin_mass, fairCoin_mass, ENNReal.toReal_mul]
    norm_num
  · rw [mutualInformation_swap, (mutualInformation_conditional_entropy _).2, hSource, hCond,
      fairCoin_entropy, sub_zero]
  · rw [hNew, mutualInformation_entropy_identity, copied_fair_coin_marginals.1,
      copied_fair_coin_marginals.2, independent_and_copied_coin_entropies.2.1, fairCoin_entropy]
    norm_num

end

end MathLibrary.InformationTheory
