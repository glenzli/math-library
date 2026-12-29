import MathLibrary.InformationTheory.ChannelCoding.RandomBound.LikelihoodBound

/-!
# Expurgation using the original message-wise error probabilities
-/

open scoped BigOperators ENNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding

noncomputable section

variable {α β : Type*} [Fintype β] {n M K : ℕ}

/-- Keep precisely the messages in the embedding. Preserve old decoder
decisions when they are kept and use a fixed kept index otherwise. -/
def restrictCode (C : ChannelCode α β n M) (e : Fin K ↪ Fin M) (fallback : Fin K) :
    ChannelCode α β n K :=
  ⟨C.encode ∘ e, fun y => if h : ∃ m, e m = C.decode y then Classical.choose h else fallback⟩

omit [Fintype β] in
theorem restrictCode_decode_good (C : ChannelCode α β n M) (e : Fin K ↪ Fin M)
    (fallback m : Fin K) (y : Fin n → β) (h : C.decode y = e m) :
    (restrictCode C e fallback).decode y = m := by
  have he : ∃ m, e m = C.decode y := ⟨m,h.symm⟩
  change (if h : ∃ j, e j = C.decode y then Classical.choose h else fallback) = m
  rw [dif_pos he]
  exact e.injective ((Classical.choose_spec he).trans h)

theorem restrictCode_error_le (C : ChannelCode α β n M) (W : α → PMF β) (e : Fin K ↪ Fin M)
    (fallback m : Fin K) : (restrictCode C e fallback).messageError W m ≤ C.messageError W (e m) := by
  let P := C.outputLaw W (e m)
  change eventProb P {y | (restrictCode C e fallback).decode y ≠ m} ≤
    eventProb P {y | C.decode y ≠ e m}
  have h := eventProb_le_of_cover P {y | (restrictCode C e fallback).decode y ≠ m}
    {y | C.decode y ≠ e m} (∅ : Finset Unit) (fun _ => ∅)
    (fun y hy => Or.inl (fun h => hy (restrictCode_decode_good C e fallback m y h)))
  simpa only [Finset.sum_empty, add_zero] using h

private theorem card_good_add_card_bad {σ : Type*} [Fintype σ] (ε : σ → ℝ) (a : ℝ) :
    (Finset.univ.filter (fun m => ε m ≤ a)).card +
        (Finset.univ.filter (fun m => a < ε m)).card = Fintype.card σ := by
  simpa only [not_le, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset σ)) (fun m => ε m ≤ a)

private theorem bad_count_mul_lt_total {σ : Type*} [Fintype σ] (ε : σ → ℝ) (a : ℝ)
    (h₀ : ∀ m, 0 ≤ ε m) (hn : (Finset.univ.filter (fun m => a < ε m)).Nonempty) :
    ((Finset.univ.filter (fun m => a < ε m)).card : ℝ) * a < ∑ m, ε m := by
  let bad := Finset.univ.filter (fun m => a < ε m)
  have hlt : (∑ _m ∈ bad, a) < ∑ m ∈ bad, ε m :=
    Finset.sum_lt_sum_of_nonempty hn (fun m hm => (Finset.mem_filter.mp hm).2)
  have hle : (∑ m ∈ bad, ε m) ≤ ∑ m, ε m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ => h₀ m)
  simpa only [Finset.sum_const, nsmul_eq_mul] using hlt.trans_le hle

private theorem keep_below_threshold (C : ChannelCode α β n M) (W : α → PMF β) (a : ℝ)
    (hK : 0 < (Finset.univ.filter fun m => C.messageError W m ≤ a).card) :
    let K := (Finset.univ.filter fun m => C.messageError W m ≤ a).card
    ∃ e : Fin K ↪ Fin M, ∃ fallback : Fin K,
      (∀ m, C.messageError W (e m) ≤ a) ∧ (∀ m, (restrictCode C e fallback).messageError W m ≤ a) := by
  let good := Finset.univ.filter fun m => C.messageError W m ≤ a
  let e₀ : good ≃ Fin good.card := Fintype.equivFinOfCardEq (Fintype.card_coe good)
  let e : Fin good.card ↪ Fin M := e₀.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let fallback : Fin good.card := ⟨0,hK⟩
  have h (m : Fin good.card) : C.messageError W (e m) ≤ a :=
    (Finset.mem_filter.mp (e₀.symm m).property).2
  exact ⟨e, fallback, h, fun m => (restrictCode_error_le C W e fallback m).trans (h m)⟩

variable [NeZero M]

private theorem sum_error_eq_card_mul_avg (C : ChannelCode α β n M) (W : α → PMF β) :
    (∑ m, C.messageError W m) = (M : ℝ) * C.averageError W := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [C.averageError_eq_mean, mul_div_cancel₀ _ hM]

/-- At least half the messages can be kept while doubling the average error
as a bound on every new conditional error probability. -/
theorem expurgate_half_messages (C : ChannelCode α β n M) (W : α → PMF β) :
    ∃ (K : ℕ) (e : Fin K ↪ Fin M) (fallback : Fin K), M ≤ 2 * K ∧
      ∀ m, (restrictCode C e fallback).messageError W m ≤ 2 * C.averageError W := by
  let a := 2 * C.averageError W
  let K := (Finset.univ.filter fun m => C.messageError W m ≤ a).card
  let B := (Finset.univ.filter fun m => a < C.messageError W m).card
  have hcard : K + B = M := (card_good_add_card_bad (C.messageError W) a).trans (Fintype.card_fin M)
  have hhalf : M ≤ 2 * K := by
    by_cases hB : 0 < B
    · have hb := bad_count_mul_lt_total (C.messageError W) a (C.messageError_nonneg W)
        (Finset.card_pos.mp hB)
      rw [sum_error_eq_card_mul_avg C W] at hb
      have hnonneg : 0 ≤ C.averageError W := eventProb_nonneg _ _
      by_contra! hbad
      have hB2 : (M : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (show M ≤ 2 * B by omega)
      have hc := mul_le_mul_of_nonneg_right hB2 hnonneg
      nlinarith [hb]
    · omega
  have hK : 0 < K := by have := Nat.pos_of_ne_zero (NeZero.ne M); omega
  obtain ⟨e, fallback, _, hErr⟩ := keep_below_threshold C W a hK
  exact ⟨K, e, fallback, hhalf, hErr⟩

omit [Fintype β] [NeZero M] in
theorem restrictCode_rate_loss (C : ChannelCode α β n M) (e : Fin K ↪ Fin M) (fallback : Fin K)
    (hn : 0 < n) (hM : 0 < M) (hhalf : M ≤ 2 * K) :
    C.rate ≤ (restrictCode C e fallback).rate + 1 / n := by
  have hk : (0 : ℝ) < K := Nat.cast_pos.mpr fallback.isLt.pos
  have hmk : (M : ℝ) ≤ 2 * K := by exact_mod_cast hhalf
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl := (Real.logb_le_logb (b := 2) (by norm_num) (Nat.cast_pos.mpr hM)
    (mul_pos (by norm_num : (0 : ℝ) < 2) hk)).mpr hmk
  rw [Real.logb_mul (by norm_num) hk.ne', Real.logb_self_eq_one (by norm_num)] at hl
  change Real.logb 2 (M : ℝ) / n ≤ Real.logb 2 (K : ℝ) / n + 1 / n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by simpa only [add_comm] using hl) hnR.le

theorem hundred_messages_keeps_sixtyOne (C : ChannelCode α β n 100) (W : α → PMF β)
    (havg : C.averageError W = 4/100) :
    ∃ (K : ℕ) (e : Fin K ↪ Fin 100) (fallback : Fin K), 61 ≤ K ∧
      (∀ m, C.messageError W (e m) ≤ 1/10) ∧
      ∀ m, (restrictCode C e fallback).messageError W m ≤ 1/10 := by
  let a := (1/10 : ℝ)
  let K := (Finset.univ.filter fun m => C.messageError W m ≤ a).card
  let B := (Finset.univ.filter fun m => a < C.messageError W m).card
  have hcard : K + B = 100 := (card_good_add_card_bad (C.messageError W) a).trans (Fintype.card_fin 100)
  have hB : B < 40 := by
    by_cases hb : 0 < B
    · have hh := bad_count_mul_lt_total (C.messageError W) a (C.messageError_nonneg W) (Finset.card_pos.mp hb)
      rw [sum_error_eq_card_mul_avg C W, havg] at hh
      change (B : ℝ) * (1/10 : ℝ) < 100 * (4/100 : ℝ) at hh
      exact_mod_cast (show (B : ℝ) < 40 by linarith)
    · omega
  have hK : 0 < K := by omega
  obtain ⟨e, fallback, hOld, hNew⟩ := keep_below_threshold C W a hK
  exact ⟨K,e,fallback,by omega,hOld,hNew⟩

/-- Sharpness using only the list of old conditional error probabilities. -/
theorem hundred_message_error_list_sharp :
    ∃ errors : Fin 100 → ℝ, (∀ m, errors m ∈ Icc 0 1) ∧ (∑ m, errors m) = 4 ∧
      (Finset.univ.filter fun m => errors m ≤ 1/10).card = 61 := by
  let B := (Finset.univ : Finset (Fin 100)).filter (fun m : Fin 100 => m.val < 39)
  let errors (m : Fin 100) := if m ∈ B then (4/39 : ℝ) else 0
  let e : Fin 39 ≃ B :=
    { toFun := fun m => ⟨⟨m.val, m.isLt.trans (by decide)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.isLt⟩⟩
      invFun := fun m => ⟨m.val.val, (Finset.mem_filter.mp m.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hB : B.card = 39 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  refine ⟨errors, ?_, ?_, ?_⟩
  · intro m
    dsimp [errors]
    split <;> norm_num
  · change (∑ m, if m ∈ B then (4/39 : ℝ) else 0) = 4
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul,hB]
    norm_num
  · have hb : (Finset.univ.filter (fun m => (1/10 : ℝ) < errors m)) = B := by
      ext m
      by_cases hm : m ∈ B <;> norm_num [hm, errors]
    have hc := card_good_add_card_bad errors (1/10)
    rw [hb, hB, Fintype.card_fin] at hc
    omega

/-- Math Workspace anchor: #h-f1ecbc53494faee9

At least sixty-one messages survive using the given average, with a decoder
for the retained labels. The original probability list alone cannot
guarantee more messages below the prescribed conditional threshold.
-/
theorem hundred_messages_expurgation_exercise :
    (∀ {α β : Type*} [Fintype β] {n : ℕ} (C : ChannelCode α β n 100) (W : α → PMF β),
      C.averageError W = 4/100 →
      ∃ (K : ℕ) (e : Fin K ↪ Fin 100) (fallback : Fin K), 61 ≤ K ∧
        (∀ m, C.messageError W (e m) ≤ 1/10) ∧
        ∀ m, (restrictCode C e fallback).messageError W m ≤ 1/10) ∧
    (∃ errors : Fin 100 → ℝ, (∀ m, errors m ∈ Icc 0 1) ∧ (∑ m, errors m) = 4 ∧
      (Finset.univ.filter fun m => errors m ≤ 1/10).card = 61) :=
  ⟨hundred_messages_keeps_sixtyOne, hundred_message_error_list_sharp⟩

end

end MathLibrary.InformationTheory.ChannelCoding
