import MathLibrary.InformationTheory.FiniteErasureChannel
import MathLibrary.InformationTheory.ObservedKernel

/-! A second erasure step acts on the visible labels and retains the already erased symbol. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {α : Type*}

/-- A second erasure step only acts on the first step's visible output. -/
def erasureContinuation (d : ℝ≥0) (hd : d ≤ 1) : Option α → PMF (Option α)
  | none => PMF.pure none
  | some x => erasureChannel d hd x

def successiveErasure (e d : ℝ≥0) : ℝ≥0 := e + (1 - e) * d

theorem successiveErasure_le_one {e d : ℝ≥0} (he : e ≤ 1) (hd : d ≤ 1) :
    successiveErasure e d ≤ 1 := by
  calc
    e + (1 - e) * d ≤ e + (1 - e) * 1 := add_le_add_right (mul_le_mul_of_nonneg_left hd (zero_le _)) _
    _ = 1 := by rw [mul_one, add_tsub_cancel_of_le he]

private theorem successiveErasure_visible_fraction {e d : ℝ≥0} (he : e ≤ 1) :
    1 - (successiveErasure e d : ℝ) = (1 - (e : ℝ)) * (1 - (d : ℝ)) := by
  simp only [successiveErasure, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub he, NNReal.coe_one]
  ring

/-- Summing the intermediate rows gives exactly the channel with the combined erasure rate. -/
theorem successiveErasure_channel [Fintype α] (e d : ℝ≥0) (he : e ≤ 1) (hd : d ≤ 1) (x : α) :
    (erasureChannel e he x).bind (erasureContinuation d hd) =
      erasureChannel (successiveErasure e d) (successiveErasure_le_one he hd) x := by
  let η := successiveErasure e d
  have hη := successiveErasure_le_one he hd
  have hs (y : Option α) : (∑ z : α, erasureChannel e he x (some z) * erasureContinuation d hd (some z) y) =
      ((1 - e : ℝ≥0) : ℝ≥0∞) * erasureChannel d hd x y := by
    rw [Finset.sum_eq_single x]
    · rw [erasureChannel_some_mass, if_pos rfl, erasureContinuation]
    · intro z _ hz
      rw [erasureChannel_some_mass, if_neg hz, zero_mul]
    · simp
  have hprod : (1 - η : ℝ≥0) = (1 - e) * (1 - d) := by
    apply NNReal.eq
    rw [NNReal.coe_sub hη, NNReal.coe_mul, NNReal.coe_sub he, NNReal.coe_sub hd, NNReal.coe_one]
    exact successiveErasure_visible_fraction he
  apply PMF.ext
  intro y
  change ((erasureChannel e he x).bind (erasureContinuation d hd)) y = erasureChannel η hη x y
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_option, erasureChannel_none_mass, hs]
  change (↑e : ℝ≥0∞) * PMF.pure none y + _ = _
  cases y with
  | none =>
      rw [PMF.pure_apply_self, mul_one, erasureChannel_none_mass, erasureChannel_none_mass]
      simp only [η, successiveErasure, ENNReal.coe_add, ENNReal.coe_mul]
  | some y =>
      rw [PMF.pure_apply_of_ne _ _ (Option.some_ne_none y), mul_zero, zero_add,
        erasureChannel_some_mass, erasureChannel_some_mass]
      by_cases h : y = x
      · rw [if_pos h, if_pos h, hprod, ENNReal.coe_mul]
      · rw [if_neg h, if_neg h, mul_zero]

/-- The actual two-step experiment uses only the intermediate label in the second draw.
Its source-to-final-output marginal is the single-use combined erasure channel. -/
theorem successiveErasure_joint [Fintype α] (p : PMF α) (e d : ℝ≥0) (he : e ≤ 1) (hd : d ≤ 1) :
    let U := channelJoint p (erasureChannel e he)
    let T := appendObservedKernel (U.map Prod.swap) (erasureContinuation d hd)
    (∀ x z y, T (z, (x, y)) = p x * erasureChannel e he x z * erasureContinuation d hd z y) ∧
      T.map Prod.snd = channelJoint p (erasureChannel (successiveErasure e d) (successiveErasure_le_one he hd)) := by
  let U := channelJoint p (erasureChannel e he)
  let T := appendObservedKernel (U.map Prod.swap) (erasureContinuation d hd)
  refine ⟨fun x z y => ?_, ?_⟩
  · change appendObservedKernel (U.map Prod.swap) _ (z, (x, y)) = _
    rw [appendObservedKernel_mass, channelJoint_swap_mass]
  · apply PMF.ext
    rintro ⟨x, y⟩
    change (appendObservedKernel (U.map Prod.swap) (erasureContinuation d hd)).map Prod.snd (x, y) = _
    rw [appendObservedKernel_source_output_mass, channelJoint_mass, ← successiveErasure_channel e d he hd x,
      PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [channelJoint_swap_mass, mul_assoc]

/-- Composition multiplies the two transmission fractions. Its optimizers include every prior
when either erasure stage is complete. -/
theorem successiveErasure_capacity (e d : ℝ≥0) (he : e ≤ 1) (hd : d ≤ 1) :
    let V : Bool → PMF (Option Bool) := fun x => (erasureChannel e he x).bind (erasureContinuation d hd)
    channelCapacity V = (1 - (e : ℝ)) * (1 - (d : ℝ)) ∧
      ∀ p : PMF Bool, mutualInformation (channelJoint p V) = channelCapacity V ↔
        e = 1 ∨ d = 1 ∨ p = fairCoin := by
  let η := successiveErasure e d
  have hη := successiveErasure_le_one he hd
  have hV : (fun x : Bool => (erasureChannel e he x).bind (erasureContinuation d hd)) = erasureChannel η hη :=
    funext (successiveErasure_channel e d he hd)
  have heq : η = 1 ↔ e = 1 ∨ d = 1 := by
    have hc (v : ℝ≥0) : v = 1 ↔ 1 - (v : ℝ) = 0 := by
      rw [sub_eq_zero]
      exact ⟨fun h => by exact_mod_cast h.symm, fun h => by exact_mod_cast h.symm⟩
    rw [hc η, successiveErasure_visible_fraction he, mul_eq_zero, ← hc e, ← hc d]
  dsimp only
  rw [hV, (binaryErasureChannel_capacity η hη).1, successiveErasure_visible_fraction he]
  refine ⟨rfl, fun p => ?_⟩
  rw [← successiveErasure_visible_fraction he, ← (binaryErasureChannel_capacity η hη).1,
    (binaryErasureChannel_capacity η hη).2, heq, or_assoc]

/-- The information loss is due to first-stage transmission followed by second-stage erasure.
It vanishes precisely in the cases listed in the exercise. -/
theorem successiveErasure_information_loss (e d θ : ℝ≥0) (he : e ≤ 1) (hd : d ≤ 1) (hθ : θ ≤ 1) :
    let p := PMF.bernoulli θ hθ
    let U := channelJoint p (erasureChannel e he)
    let T := appendObservedKernel (U.map Prod.swap) (erasureContinuation d hd)
    mutualInformation U - mutualInformation (T.map Prod.snd) =
        (1 - (e : ℝ)) * (d : ℝ) * (Real.binEntropy θ / Real.log 2) ∧
      (mutualInformation (T.map Prod.snd) = mutualInformation U ↔ e = 1 ∨ d = 0 ∨ θ = 0 ∨ θ = 1) := by
  let p := PMF.bernoulli θ hθ
  let U := channelJoint p (erasureChannel e he)
  let T := appendObservedKernel (U.map Prod.swap) (erasureContinuation d hd)
  have hdiff : mutualInformation U - mutualInformation (T.map Prod.snd) =
      (1 - (e : ℝ)) * (d : ℝ) * (Real.binEntropy θ / Real.log 2) := by
    rw [(successiveErasure_joint p e d he hd).2]
    rw [(binaryErasureChannel_information e θ he hθ).2,
      (binaryErasureChannel_information _ _ (successiveErasure_le_one he hd) hθ).2,
      successiveErasure_visible_fraction he]
    ring
  have hb : Real.binEntropy θ / Real.log 2 = 0 ↔ θ = 0 ∨ θ = 1 := by
    constructor
    · intro h
      by_contra hh
      push Not at hh
      have h₀ : (0 : ℝ) < θ := by exact_mod_cast (pos_of_ne_zero hh.1)
      have h₁ : (θ : ℝ) < 1 := by exact_mod_cast (lt_of_le_of_ne hθ hh.2)
      exact (div_pos (Real.binEntropy_pos h₀ h₁) (Real.log_pos (by norm_num))).ne' h
    · rintro (rfl | rfl) <;> simp
  refine ⟨hdiff, ?_⟩
  change mutualInformation (T.map Prod.snd) = mutualInformation U ↔ _
  have he₁ : (1 : ℝ) = (e : ℝ) ↔ e = 1 :=
    ⟨fun h => by exact_mod_cast h.symm, fun h => by exact_mod_cast h.symm⟩
  rw [eq_comm, ← sub_eq_zero, hdiff, mul_eq_zero, mul_eq_zero, hb, sub_eq_zero, NNReal.coe_eq_zero, he₁, or_assoc]

end

end MathLibrary.InformationTheory
