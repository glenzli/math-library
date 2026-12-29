import MathLibrary.InformationTheory.BlockCoding.RandomCoding.Typical

/-!
# A deterministic lossy block code from an independent random table
-/

open scoped BigOperators ENNReal
open Classical Filter MeasureTheory Topology

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] {n M : ℕ}

private theorem real_mass_sum_one {γ : Type*} [Fintype γ] (P : PMF γ) :
    ∑ y, (P y).toReal = 1 := by
  simpa only [eventProb_sum, Set.mem_univ, if_true] using eventProb_univ P

/-- Choose the least matching template index, or the first index on failure. -/
def firstTemplate (A : Set (Fin n → β)) (T : Fin M → Fin n → β) (hM : 0 < M) : Fin M :=
  let candidates := Finset.univ.filter fun j => T j ∈ A
  if h : candidates.Nonempty then candidates.min' h else ⟨0,hM⟩

omit [Fintype β] in
theorem firstTemplate_hits (A : Set (Fin n → β)) (T : Fin M → Fin n → β) (hM : 0 < M)
    (h : ∃ j, T j ∈ A) : T (firstTemplate A T hM) ∈ A := by
  let candidates := Finset.univ.filter fun j => T j ∈ A
  have hNonempty : candidates.Nonempty := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  change T (if h : candidates.Nonempty then candidates.min' h else ⟨0,hM⟩) ∈ A
  rw [dif_pos hNonempty]
  exact (Finset.mem_filter.mp (candidates.min'_mem hNonempty)).2

/-- The code with the given ordered decoding table and a first-match encoder. -/
def chooseTableCode (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) (η : ℝ)
    (T : Fin M → Fin n → β) (hM : 0 < M) : Code α β n M where
  encode x := firstTemplate (goodTemplates p d W η x) T hM
  decode := T

omit [Fintype α] [Fintype β] in
private theorem wordDistortion_le_max (d : α → β → ℝ) (dmax : ℝ) (hd : ∀ x y, d x y ≤ dmax)
    (hn : 0 < n) (x : Fin n → α) (y : Fin n → β) : wordDistortion d x y ≤ dmax := by
  rw [wordDistortion, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd (x i) (y i))

private theorem table_word_distortion_le (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) (η dmax : ℝ)
    (hn : 0 < n) (hD : 0 ≤ channelDistortion p d W + η) (hd : ∀ x y, d x y ≤ dmax)
    (T : Fin M → Fin n → β) (hM : 0 < M) (x : Fin n → α) :
    wordDistortion d x ((chooseTableCode p d W η T hM).reconstruct x) ≤
      channelDistortion p d W + η + (if ∀ j, T j ∉ goodTemplates p d W η x then dmax else 0) := by
  by_cases h : ∀ j, T j ∉ goodTemplates p d W η x
  · rw [if_pos h]
    exact (wordDistortion_le_max d dmax hd hn _ _).trans (le_add_of_nonneg_left hD)
  · rw [if_neg h, add_zero]
    push Not at h
    exact (firstTemplate_hits (goodTemplates p d W η x) T hM h).2.1

private theorem average_table_distortion_le
    (p : PMF α) (d : α → β → ℝ) (W : α → PMF β) (Q : PMF (Fin n → β)) (η dmax : ℝ)
    (hn : 0 < n) (hD : 0 ≤ channelDistortion p d W + η) (hd : ∀ x y, d x y ≤ dmax) (hM : 0 < M) :
    (∑ T, (iidLaw Q M T).toReal * (chooseTableCode p d W η T hM).expectedDistortion p d) ≤
      channelDistortion p d W + η + dmax *
        ∑ x, (iidLaw p n x).toReal * eventProb (iidLaw Q M) {T | ∀ j, T j ∉ goodTemplates p d W η x} := by
  let D := channelDistortion p d W + η
  let dist := fun (x : Fin n → α) (T : Fin M → Fin n → β) =>
    wordDistortion d x ((chooseTableCode p d W η T hM).reconstruct x)
  let miss := fun (x : Fin n → α) =>
    eventProb (iidLaw Q M) {T | ∀ j, T j ∉ goodTemplates p d W η x}
  have havg (x : Fin n → α) : (∑ T, (iidLaw Q M T).toReal * dist x T) ≤ D + dmax * miss x := by
    calc
      _ ≤ ∑ T, (iidLaw Q M T).toReal *
          (D + if ∀ j, T j ∉ goodTemplates p d W η x then dmax else 0) :=
        Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
          (table_word_distortion_le p d W η dmax hn hD hd T hM x) ENNReal.toReal_nonneg
      _ = _ := by
        simp only [miss, eventProb_sum, Set.mem_setOf_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [real_mass_sum_one, one_mul, Finset.mul_sum]
        refine congrArg (D + ·) (Finset.sum_congr rfl fun T _ => ?_)
        by_cases h : ∀ j, T j ∉ goodTemplates p d W η x
        · simp only [if_pos h, mul_comm]
        · simp only [if_neg h, mul_zero]
  calc
    _ = ∑ x, (iidLaw p n x).toReal * ∑ T, (iidLaw Q M T).toReal * dist x T := by
      simp only [Code.expectedDistortion, dist, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ => ?_
      ring
    _ ≤ ∑ x, (iidLaw p n x).toReal * (D + dmax * miss x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (havg x) ENNReal.toReal_nonneg
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, real_mass_sum_one, one_mul,
        Finset.mul_sum, miss, D]
      refine congrArg (channelDistortion p d W + η + ·) (Finset.sum_congr rfl fun x _ => ?_)
      ring

private theorem exists_below_average {γ : Type*} [Fintype γ] (P : PMF γ) (f : γ → ℝ) :
    ∃ z, f z ≤ ∑ y, (P y).toReal * f y := by
  have hNonempty : (Finset.univ : Finset γ).Nonempty := by
    obtain ⟨z,_⟩ := P.support_nonempty
    exact ⟨z, Finset.mem_univ z⟩
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ f hNonempty
  refine ⟨z, ?_⟩
  calc
    f z = ∑ y, (P y).toReal * f z := by rw [← Finset.sum_mul, real_mass_sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hz y hy) ENNReal.toReal_nonneg

theorem indexRate_randomTemplateCount (n : ℕ) (hn : 0 < n) (I η : ℝ) (hI : 0 ≤ I) (hη : 0 ≤ η) :
    indexRate n (randomTemplateCount n I η) ≤ I + 2 * η + 1 / n := by
  let x := (n : ℝ) * (I + 2 * η)
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hX : (1 : ℝ) ≤ 2 ^ x := by
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hbase.le hx)
  have hceil : (randomTemplateCount n I η : ℝ) ≤ (2 : ℝ) ^ (x + 1) := by
    calc
      _ ≤ (2 : ℝ) ^ x + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num) _)).le
      _ ≤ 2 ^ x + 2 ^ x := by linarith
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hlog : Real.logb 2 (randomTemplateCount n I η : ℝ) ≤ x + 1 :=
    (Real.logb_le_iff_le_rpow hbase (Nat.cast_pos.mpr (randomTemplateCount_pos n I η))).mpr hceil
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    indexRate n (randomTemplateCount n I η) ≤ (x + 1) / n := div_le_div_of_nonneg_right hlog hnR.le
    _ = _ := by
      rw [add_div]
      congr 1
      exact mul_div_cancel_left₀ (I + 2 * η) hnR.ne'

private theorem failure_exponential_tends_zero (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => Real.exp (-(2 : ℝ) ^ ((n : ℝ) * η) / 2)) atTop (𝓝 0) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * η)) atTop atTop := by
    have heq (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) * η) = ((2 : ℝ) ^ η) ^ n := by
      rw [mul_comm (n : ℝ) η, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    simpa only [heq] using tendsto_pow_atTop_atTop_of_one_lt hr
  have hscaled : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * η) / 2) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using hpow.atTop_mul_const (show (0 : ℝ) < 2⁻¹ by norm_num)
  simpa only [Function.comp_def, neg_div] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscaled))

/-- Math Workspace anchor: #h-63843bfad69e2f48

For any finite source, nonnegative distortion and test channel, every
sufficiently long block admits an actual deterministic code with rate and
expected distortion within the prescribed positive slack of the test channel.
-/
theorem lossy_block_achievability (p : PMF α) (d : α → β → ℝ) (W : α → PMF β)
    (hd : ∀ x y, 0 ≤ d x y) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      ∃ (M : ℕ) (C : Code α β n M), 0 < M ∧
        indexRate n M ≤ mutualInformation (channelJoint p W) + ε ∧
        C.expectedDistortion p d ≤ channelDistortion p d W + ε := by
  letI : MeasurableSpace (α × β) := ⊤
  letI : MeasurableSingletonClass (α × β) := ⟨fun _ => trivial⟩
  let η := ε / 5
  have hη : 0 < η := by dsimp [η]; positivity
  let I := mutualInformation (channelJoint p W)
  let D := channelDistortion p d W
  have hD : 0 ≤ D := by
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (hd x y)
  let dmax : ℝ := ∑ xy : α × β, d xy.1 xy.2
  have hmax : ∀ x y, d x y ≤ dmax := fun x y => by
    exact Finset.single_le_sum (f := fun z : α × β => d z.1 z.2) (fun z _ => hd z.1 z.2)
      (Finset.mem_univ (x,y))
  have hmax₀ : 0 ≤ dmax := Finset.sum_nonneg (fun z _ => hd z.1 z.2)
  let B := badInputsCoefficient p d W η
  have hfail : Tendsto (fun n : ℕ => dmax * (B / n + Real.exp (-(2 : ℝ) ^ ((n : ℝ) * η) / 2)))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((tendsto_const_div_atTop_nhds_zero_nat B).add
      (failure_exponential_tends_zero η hη)).const_mul dmax
  have hsmall : ∀ᶠ n : ℕ in atTop,
      dmax * (B / n + Real.exp (-(2 : ℝ) ^ ((n : ℝ) * η) / 2)) < ε - η :=
    hfail.eventually (gt_mem_nhds (by dsimp [η]; linarith))
  have hrate : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < ε - 2 * η :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds (by dsimp [η]; linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and (hsmall.and hrate))
  refine ⟨N, fun n hnN => ?_⟩
  obtain ⟨hn,hs,hr⟩ := hN n hnN
  let M := randomTemplateCount n I η
  have hM : 0 < M := randomTemplateCount_pos n I η
  let Q := iidLaw (p.bind W) n
  have hg (x : Fin n → α) (hx : x ∉ badInputs p d W η n) :
      (2 : ℝ) ^ (-(n : ℝ) * (I + η)) / 2 ≤ eventProb Q (goodTemplates p d W η x) := by
    change ¬ (iidLaw p n x = 0 ∨ eventProb (blockRows W x) (goodTemplates p d W η x) < 1 / 2) at hx
    rw [not_or, not_lt] at hx
    exact good_template_mass_lower p W hn x _ I η hx.1 (fun y hy => hy.1)
      (fun y hy => hy.2.2) hx.2
  have hmiss := random_template_covering_exercise (iidLaw p n) Q (goodTemplates p d W η)
    (badInputs p d W η n) n I η hg
  have hbad := bad_inputs_vanish_bound p d W η hη hn
  have havg := average_table_distortion_le p d W Q η dmax hn (add_nonneg hD hη.le) hmax hM
  obtain ⟨T,hT⟩ := exists_below_average (iidLaw Q M) (fun T => (chooseTableCode p d W η T hM).expectedDistortion p d)
  refine ⟨hn, M, chooseTableCode p d W η T hM, hM, ?_, ?_⟩
  · exact (indexRate_randomTemplateCount n hn I η (mutualInformation_nonneg _) hη.le).trans (by linarith)
  · have htotal := hmiss.trans (add_le_add hbad le_rfl)
    have hDcode := (hT.trans havg).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal hmax₀))
    exact hDcode.trans (by linarith)

end

end MathLibrary.InformationTheory.BlockCoding
