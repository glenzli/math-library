import MathLibrary.InformationTheory.ChannelCoding.AWGN.Achievability.RandomCodebook

/-!
# Real Gaussian capacity with per-codeword energy and maximal-error criteria
-/

open scoped BigOperators ENNReal NNReal Topology
open Classical Filter MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

/-- Operational achievability means a sequence of finite codes whose
liminf rate is at least the stated rate and whose maximal error tends to zero. -/
def AchievableRate (P N : ℝ≥0) (r : ℝ) : Prop :=
  ∃ (M : ℕ → ℕ) (C : ∀ n, Code n (M n)),
    (∀ n, 0 < M n) ∧ (∀ n, (C n).powerConstraint P) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, r-ε ≤ (C n).rate) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ m, (C n).messageError N m ≤ ε)

def operationalCapacity (P N : ℝ≥0) : ℝ :=
  sSup {r | 0 ≤ r ∧ AchievableRate P N r}

private def singleMessageCode (n : ℕ) : Code n 1 where
  encode := fun _ => 0
  decode := fun _ => 0
  measurable_decode := measurable_const

private theorem singleMessage_power (n : ℕ) (P : ℝ≥0) :
    (singleMessageCode n).powerConstraint P := by
  intro m
  change wordEnergy (0 : Word n) ≤ (n:ℝ)*P
  simpa [wordEnergy] using (mul_nonneg (Nat.cast_nonneg n) (NNReal.coe_nonneg P))

private theorem singleMessage_error (n : ℕ) (N : ℝ≥0) (m : Fin 1) :
    (singleMessageCode n).messageError N m = 0 := by
  have hm : m = 0 := Subsingleton.elim _ _
  subst m
  simp [Code.messageError,singleMessageCode,Measure.real]

theorem achievableRate_zero (P N : ℝ≥0) : AchievableRate P N 0 := by
  refine ⟨fun _ => 1,singleMessageCode,fun _ => Nat.one_pos,fun n => singleMessage_power n P,?_,?_⟩
  · intro ε hε
    exact .of_forall fun _ => by simpa [Code.rate] using hε.le
  · intro ε hε
    exact .of_forall fun n m => by simpa only [singleMessage_error] using hε.le

private theorem exists_smaller_gaussian_power (P N : ℝ≥0) (hN : 0 < N) {r : ℝ}
    (hr₀ : 0 < r) (hr : r < capacityValue P N) :
    ∃ S : ℝ≥0, 0 < S ∧ S < P ∧ r < capacityValue S N := by
  have hp : 0 < P := by
    by_contra! hz
    have h : P = 0 := le_antisymm hz (zero_le _)
    rw [h] at hr
    simp [capacityValue] at hr
    linarith only [hr,hr₀]
  let c (x : ℝ) := Real.log (1+x/(N:ℝ))/2
  have harg : 1+(P:ℝ)/(N:ℝ) ≠ 0 := by positivity
  have hcont : ContinuousAt c (P:ℝ) := by
    unfold c
    exact (((continuous_const.add (continuous_id.div_const _)).continuousAt).log harg).div_const _
  have he : r < c P := hr
  have hnear : ∀ᶠ y in 𝓝 (P:ℝ), r < c y :=
    continuousAt_const.eventually_lt hcont he
  have hpos : ∀ᶠ y in 𝓝 (P:ℝ), 0 < y := Ioi_mem_nhds (NNReal.coe_pos.mpr hp)
  have hleft : ∀ᶠ y in 𝓝[<] (P:ℝ), y ∈ Iio (P:ℝ) := eventually_mem_nhdsWithin
  obtain ⟨y,hlt,hy,hyc⟩ := (hleft.and ((hpos.and hnear).filter_mono nhdsWithin_le_nhds)).exists
  let S := Real.toNNReal y
  have hS : (S:ℝ) = y := Real.coe_toNNReal _ hy.le
  refine ⟨S,NNReal.coe_pos.mp (hS.symm ▸ hy),NNReal.coe_lt_coe.mp (hS.symm ▸ hlt),?_⟩
  change r < c (S:ℝ)
  rwa [hS]

private theorem randomPenaltyBound_tends_zero {S P N : ℝ≥0} {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => randomPenaltyBound n S P N τ) atTop (𝓝 0) := by
  have he (n : ℕ) : randomPenaltyBound n S P N τ =
      (((S:ℝ)/((S:ℝ)+N))/τ^2)/(n:ℝ) + Real.exp (-(n:ℝ)*τ) +
        ((2*(S:ℝ)^2)/((P:ℝ)-S)^2)/(n:ℝ) := by
    unfold randomPenaltyBound
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have h₁ := tendsto_const_div_atTop_nhds_zero_nat (((S:ℝ)/((S:ℝ)+N))/τ^2)
  have h₃ := tendsto_const_div_atTop_nhds_zero_nat ((2*(S:ℝ)^2)/((P:ℝ)-S)^2)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*τ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hτ
  have h₂ : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)*τ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ht)
  simpa only [he,add_zero] using (h₁.add h₂).add h₃

theorem awgn_below_capacityValue (P N : ℝ≥0) (hN : 0 < N) {r : ℝ}
    (hr₀ : 0 < r) (hr : r < capacityValue P N) : AchievableRate P N r := by
  obtain ⟨S,hS,hSP,hR⟩ := exists_smaller_gaussian_power P N hN hr₀ hr
  let τ := (capacityValue S N-r)/2
  have hτ : 0 < τ := div_pos (sub_pos.mpr hR) (by norm_num)
  have hgap : r+τ ≤ capacityValue S N-τ := by dsimp [τ]; linarith
  let η (n : ℕ) := randomPenaltyBound n S P N τ+1/(n:ℝ)
  let a (n : ℕ) := Real.sqrt (η n)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η,add_zero] using (randomPenaltyBound_tends_zero (S := S) (P := P) (N := N) hτ).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a,Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hη
  have hSmall : ∀ᶠ n in atTop, η n < 1/4 := hη.eventually (gt_mem_nhds (by norm_num))
  have hExp : Tendsto (fun n : ℕ => Real.exp ((n:ℝ)*r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr₀)
  have hLarge : ∀ᶠ n : ℕ in atTop, (2:ℝ) ≤ Real.exp ((n:ℝ)*r) := hExp.eventually (eventually_ge_atTop 2)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℕ)).and (hSmall.and hLarge))
  have hC (n : ℕ) :
      ∃ (M : ℕ) (C : Code n M), 0 < M ∧ C.powerConstraint P ∧
        (n₀ ≤ n → r-Real.log 4/n ≤ C.rate) ∧
        (n₀ ≤ n → ∀ j, C.messageError N j ≤ a n) := by
    by_cases hx : n₀ ≤ n
    · obtain ⟨hn',hηSmall,hE⟩ := hn₀ n hx
      have hn : 0 < n := by omega
      have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
      have hηPos : 0 < η n := by
        unfold η randomPenaltyBound
        positivity
      have haPos : 0 < a n := Real.sqrt_pos.mpr hηPos
      have haSquare : (a n)^2 = η n := Real.sq_sqrt hηPos.le
      have haSmall : a n < 1/2 := by
        by_contra! h
        nlinarith only [h,hηSmall,haSquare,sq_nonneg (a n-1/2)]
      have hηlt : η n < a n := by nlinarith only [haPos,haSmall,haSquare,mul_pos haPos (sub_pos.mpr haSmall)]
      let M := ⌊Real.exp ((n:ℝ)*r)⌋₊
      have hMNum : (Real.exp ((n:ℝ)*r))/2 ≤ (M:ℝ) := by
        have hm := Nat.lt_floor_add_one (Real.exp ((n:ℝ)*r))
        change Real.exp ((n:ℝ)*r) < (M:ℝ)+1 at hm
        linarith only [hm,hE]
      have hMpos : 0 < M := Nat.cast_pos.mp ((by positivity : 0 < Real.exp ((n:ℝ)*r)/2).trans_le hMNum)
      have hMupper : (M:ℝ) ≤ Real.exp ((n:ℝ)*r) := Nat.floor_le (Real.exp_nonneg _)
      have hWant : randomPenaltyBound n S P N τ < η n := by
        unfold η
        exact lt_add_of_pos_right _ (one_div_pos.mpr hnR)
      obtain ⟨D,hD⟩ := randomCode_exists_below_penalty hN hSP hn hMpos hτ hgap hMupper hWant
      obtain ⟨K,e,fallback,hKeeps,hPower,hError⟩ := D.expurgate_energy_and_error P N hMpos hηlt haPos
        (haSmall.trans (by norm_num)) hD
      have hKpos : 0 < K := fallback.isLt.pos
      have hRatio : η n/a n = a n := by rw [← haSquare,pow_two,mul_div_cancel_right₀ _ haPos.ne']
      have hHalf : (M:ℝ)/2 ≤ K := by
        rw [hRatio] at hKeeps
        calc
          (M:ℝ)/2 = (M:ℝ)*(1/2) := by ring
          _ ≤ (M:ℝ)*(1-a n) := mul_le_mul_of_nonneg_left (by linarith only [haSmall]) (Nat.cast_nonneg _)
          _ ≤ _ := hKeeps
      have hKexp : Real.exp ((n:ℝ)*r) ≤ 4*(K:ℝ) := by linarith only [hMNum,hHalf]
      have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hKpos
      have hlog := Real.log_le_log (Real.exp_pos _) hKexp
      rw [Real.log_exp,Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hk.ne'] at hlog
      refine ⟨K,D.restrict e fallback,hKpos,hPower,fun _ => ?_,fun _ => hError⟩
      change r-Real.log 4/(n:ℝ) ≤ Real.log (K:ℝ)/n
      apply (le_div_iff₀ hnR).mpr
      rw [sub_mul,div_mul_cancel₀ _ hnR.ne']
      linarith only [hlog]
    · exact ⟨1,singleMessageCode n,Nat.one_pos,singleMessage_power n P,
        fun h => (hx h).elim,fun h => (hx h).elim⟩
  choose M C hM hPow hRate hErr using hC
  refine ⟨M,C,hM,hPow,?_,?_⟩
  · intro ε hε
    have hLoss := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop n₀,hLoss] with n hn hh
    exact (sub_le_sub_left hh.le _).trans (hRate n hn)
  · intro ε hε
    have hThin := ha.eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop n₀,hThin] with n hn hh
    exact fun m => (hErr n hn m).trans hh.le

theorem achievableRate_le_capacityValue {P N : ℝ≥0} (hN : 0 < N) {r : ℝ}
    (h : AchievableRate P N r) : r ≤ capacityValue P N := by
  by_contra! hgt
  obtain ⟨M,C,hM,hP,hR,hE⟩ := h
  let δ := (r-capacityValue P N)/2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) (by norm_num)
  have hRate : ∀ᶠ n in atTop, capacityValue P N+δ ≤ (C n).rate := by
    filter_upwards [hR δ hδ] with n hn
    exact (by dsimp [δ]; linarith only [hgt] : capacityValue P N+δ ≤ r-δ).trans hn
  have hS := awgn_strong_converse hN hδ M C (.of_forall hM) (.of_forall hP) hRate
  have hh := hS.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨n,hSucc,hhErr⟩ := (hh.and (hE (1/4) (by norm_num))).exists
  have hAvg : (C n).averageError N ≤ 1/4 := by
    unfold Code.averageError
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hM n))).mpr
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (M n)))) fun j _ => hhErr j
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using ht
  rw [(C n).averageError_eq_one_sub_success N (hM n)] at hAvg
  linarith only [hSucc,hAvg]

/-- Math Workspace anchor: #h-724193d1ff215596

The real AWGN capacity under a per-codeword energy bound and vanishing
maximal error is the Gaussian formula. At a fixed positive gap above it,
the average success probability necessarily tends to zero. -/
theorem awgn_operational_capacity_and_strong_converse (P N : ℝ≥0) (hN : 0 < N) :
    operationalCapacity P N = capacityValue P N ∧
    ∀ δ > 0, ∀ (M : ℕ → ℕ) (C : ∀ n, Code n (M n)),
      (∀ᶠ n in atTop, 0 < M n) → (∀ᶠ n in atTop, (C n).powerConstraint P) →
      (∀ᶠ n in atTop, capacityValue P N+δ ≤ (C n).rate) →
      Tendsto (fun n => (C n).successProbability N) atTop (𝓝 0) := by
  refine ⟨?_,fun δ hδ M C hM hp hr => awgn_strong_converse hN hδ M C hM hp hr⟩
  let A := {r | 0 ≤ r ∧ AchievableRate P N r}
  have h0 : (0:ℝ) ∈ A := ⟨le_rfl,achievableRate_zero P N⟩
  have hB : ∀ r ∈ A, r ≤ capacityValue P N := fun _ hr => achievableRate_le_capacityValue hN hr.2
  change sSup A = capacityValue P N
  refine le_antisymm (csSup_le ⟨0,h0⟩ hB) ?_
  by_contra! ht
  have hb : BddAbove A := ⟨capacityValue P N,fun _ hr => hB _ hr⟩
  have hS0 : 0 ≤ sSup A := le_csSup hb h0
  let r := (sSup A+capacityValue P N)/2
  have hr₀ : 0 < r := by dsimp [r]; linarith only [hS0,ht]
  have hr : r < capacityValue P N := by dsimp [r]; linarith only [ht]
  have hSup : r ≤ sSup A := le_csSup hb ⟨hr₀.le,awgn_below_capacityValue P N hN hr₀ hr⟩
  dsimp [r] at hSup
  linarith only [hSup,ht]

/-- Math Workspace anchor: #h-174f93aa8197d8a4

The exact operational capacity is one bit per real use, and communicating
at two bits per use forces the average success probability to zero. -/
theorem awgn_capacity_bits_exercise_17_1 :
    operationalCapacity 3 1 / Real.log 2 = 1 ∧
    ∀ (M : ℕ → ℕ) (C : ∀ n, Code n (M n)),
      (∀ᶠ n in atTop, 0 < M n) → (∀ᶠ n in atTop, (C n).powerConstraint 3) →
      (∀ᶠ n in atTop, 2 ≤ (C n).rate / Real.log 2) →
      Tendsto (fun n => (C n).successProbability 1) atTop (𝓝 0) ∧
      Tendsto (fun n => (C n).averageError 1) atTop (𝓝 1) := by
  rw [(awgn_operational_capacity_and_strong_converse 3 1 (by norm_num)).1]
  exact awgn_capacityValue_bits_and_success

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN
