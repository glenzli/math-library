import MathLibrary.InformationTheory.ChannelCoding.RandomBound.LikelihoodBound
import MathLibrary.InformationTheory.ConditionalMaximumEntropy
import MathLibrary.InformationTheory.RateDistortion.Binary.ErrorModel

/-!
# Fano's inequality for the actual error event of a finite decoder
-/

open scoped BigOperators ENNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding RateDistortion

noncomputable section

variable {δ : Type*} [Fintype δ] {M : ℕ}

private def flagEncoding (g : δ → Fin M) (z : Fin M × δ) : (δ × Bool) × Fin M :=
  ((z.2,decide (g z.2 ≠ z.1)),z.1)

/-- Probability of the decoder assigning the wrong message. -/
def decoderError (J : PMF (Fin M × δ)) (g : δ → Fin M) : ℝ :=
  eventProb J {z | g z.2 ≠ z.1}

private def allowedMessages (g : δ → Fin M) (a : δ × Bool) : Finset (Fin M) :=
  if a.2 then Finset.univ.erase (g a.1) else {g a.1}

private theorem flagged_row_support (J : PMF (Fin M × δ)) (g : δ → Fin M) (a : δ × Bool)
    (ha : (J.map (flagEncoding g)).map Prod.fst a ≠ 0) :
    (conditionalRow (J.map (flagEncoding g)) a ha).support ⊆ (allowedMessages g a : Set (Fin M)) := by
  intro m hm
  have hz : (J.map (flagEncoding g)) (a,m) ≠ 0 := by
    intro h
    have hh := (PMF.mem_support_iff _ _).1 hm
    rw [conditionalRow_mass, h] at hh
    exact hh ENNReal.zero_div
  obtain ⟨z, _, hzm⟩ := (PMF.mem_support_map_iff (flagEncoding g) J (a,m)).1
    ((PMF.mem_support_iff _ _).2 hz)
  have hy : z.2 = a.1 := congrArg (fun t : (δ × Bool) × Fin M => t.1.1) hzm
  have hv : z.1 = m := congrArg Prod.snd hzm
  have he : decide (g a.1 ≠ m) = a.2 := by
    have hflag : decide (g z.2 ≠ z.1) = a.2 := congrArg (fun t : (δ × Bool) × Fin M => t.1.2) hzm
    rwa [hy, hv] at hflag
  cases hb : a.2
  · have he' : decide (g a.1 ≠ m) = false := he.trans hb
    have hsame : g a.1 = m := not_ne_iff.mp (of_decide_eq_false he')
    simp [allowedMessages, hb, hsame]
  · have he' : decide (g a.1 ≠ m) = true := he.trans hb
    have hne : m ≠ g a.1 := Ne.symm (of_decide_eq_true he')
    simp [allowedMessages, hb, hne]

omit [Fintype δ] in
private theorem flagPair_true_mass (J : PMF (Fin M × δ)) (g : δ → Fin M) :
    (((J.map (flagEncoding g)).map Prod.fst).map Prod.snd true).toReal = decoderError J g := by
  rw [← eventProb_singleton, PMF.map_comp, PMF.map_comp, eventProb_map_event, decoderError]
  congr 1
  ext z
  simp [Function.comp_def, flagEncoding]

/-- Math Workspace anchor: #h-ea4e4c0cb5552b54

The full finite Fano inequality, with the message error measured in the
actual joint law, holds for a deterministic decision on the observation.
-/
theorem finite_fano (J : PMF (Fin M × δ)) (g : δ → Fin M) :
    conditionalEntropy (J.map Prod.swap) ≤
      binaryEntropyBits (decoderError J g) + decoderError J g * Real.logb 2 ((M - 1 : ℕ) : ℝ) := by
  let K := J.map (flagEncoding g)
  let Q := K.map Prod.fst
  have hSupport (a : δ × Bool) (ha : K.map Prod.fst a ≠ 0) :=
    flagged_row_support J g a ha
  have hn (a : δ × Bool) (ha : K.map Prod.fst a ≠ 0) : (allowedMessages g a).Nonempty := by
    obtain ⟨m, hm⟩ := (conditionalRow K a ha).support_nonempty
    exact ⟨m, hSupport a ha hm⟩
  have ho := (conditionalEntropy_le_and_eq_iff_uniform_rows K (allowedMessages g) hn hSupport).1
  have hsum : (∑ a, (Q a).toReal * Real.logb 2 ((allowedMessages g a).card : ℝ)) =
      decoderError J g * Real.logb 2 ((M - 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, allowedMessages, Bool.false_eq_true, if_false, if_true,
      Finset.card_singleton, Nat.cast_one, Real.logb_one, mul_zero, add_zero,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul]
    rw [← flagPair_true_mass J g]
    change (∑ y, (Q (y,true)).toReal) * _ = (Q.map Prod.snd true).toReal * _
    congr 1
    rw [snd_mass, ENNReal.toReal_sum]
    exact fun y _ => Q.apply_ne_top (y,true)
  have hc : conditionalEntropy K ≤ decoderError J g * Real.logb 2 ((M - 1 : ℕ) : ℝ) :=
    ho.trans_eq hsum
  have hQ : conditionalEntropy Q ≤ binaryEntropyBits (decoderError J g) := by
    have hi := mutualInformation_nonneg Q
    rw [(mutualInformation_conditional_entropy Q).2, entropy_bool_true_mass, flagPair_true_mass J g] at hi
    linarith
  have hY : Q.map Prod.fst = J.map Prod.snd := by
    simp only [Q, K, PMF.map_comp]
    rfl
  have hjoint : entropy K = entropy J := by
    refine (entropy_map_le_and_eq_iff J (flagEncoding g)).2.2 ?_
    intro x _ y _ hxy
    exact Prod.ext (congrArg Prod.snd hxy) (congrArg (fun t : (δ × Bool) × Fin M => t.1.1) hxy)
  have hchain := entropy_triple_chain K
  rw [hjoint, show (K.map Prod.fst).map Prod.fst = J.map Prod.snd from hY] at hchain
  have hJ := entropy_pair_chain_swap J
  linarith

end

end MathLibrary.InformationTheory.ChannelCoding
