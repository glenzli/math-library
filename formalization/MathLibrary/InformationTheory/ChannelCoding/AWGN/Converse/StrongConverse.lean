import MathLibrary.InformationTheory.ChannelCoding.AWGN.Converse.LikelihoodMoments
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A strong converse for Gaussian codes with a per-word energy constraint
-/

open scoped BigOperators ENNReal NNReal Topology
open Classical Filter Function MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

theorem wordLogLikelihood_expansion {n : ℕ} (P N : ℝ≥0) (x z : Word n) :
    wordLogLikelihood P N x (x+z) =
      (n:ℝ)*capacityValue P N + wordEnergy (x+z)/(2*((P:ℝ)+N)) - wordEnergy z/(2*(N:ℝ)) := by
  unfold wordLogLikelihood letterLogLikelihood wordEnergy
  simp only [Pi.add_apply,add_sub_cancel_left,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem wordLikelihood_memLp {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) (x : Word n) :
    MemLp (wordLogLikelihood P N x) 2 (wordRow N x) := by
  unfold wordLogLikelihood wordRow
  apply memLp_finset_sum
  intro i _
  have hs := letterLikelihood_memLp P N hN (x i)
  rw [← (measurePreserving_eval (fun j : Fin n => gaussianReal (x j) N) i).map_eq] at hs
  exact hs.comp_of_map (measurable_pi_apply i).aemeasurable

theorem wordLikelihood_mean {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) (x : Word n) :
    (∫ y, wordLogLikelihood P N x y ∂wordRow N x) =
      (n:ℝ)*capacityValue P N + (wordEnergy x-(n:ℝ)*P)/(2*((P:ℝ)+N)) := by
  unfold wordLogLikelihood wordRow
  have hPos (i : Fin n) := measurePreserving_eval (fun j : Fin n => gaussianReal (x j) N) i
  have hm (i : Fin n) : Integrable (fun y : Word n => letterLogLikelihood P N (x i) (y i))
      (Measure.pi fun j : Fin n => gaussianReal (x j) N) := by
    have h := (letterLikelihood_memLp P N hN (x i)).integrable (by norm_num)
    rw [← (hPos i).map_eq] at h
    exact h.comp_measurable (measurable_pi_apply i)
  have hi (i : Fin n) :
      (∫ y : Word n, letterLogLikelihood P N (x i) (y i) ∂Measure.pi (fun j => gaussianReal (x j) N)) =
        capacityValue P N + ((x i)^2-(P:ℝ))/(2*((P:ℝ)+N)) := by
    have h := integral_map (μ := Measure.pi (fun j => gaussianReal (x j) N))
      (measurable_pi_apply i).aemeasurable (measurable_letterLogLikelihood_fixed P N (x i)).aestronglyMeasurable
    rw [(hPos i).map_eq,letterLikelihood_mean P N hN] at h
    exact h.symm
  rw [integral_finset_sum _ (fun i _ => hm i)]
  simp only [hi,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,wordEnergy]

theorem wordLikelihood_variance {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) (x : Word n) :
    Var[wordLogLikelihood P N x;wordRow N x] =
      (N:ℝ)*wordEnergy x/((P:ℝ)+N)^2+(n:ℝ)*(P:ℝ)^2/(2*((P:ℝ)+N)^2) := by
  have hsum : wordLogLikelihood P N x = ∑ i, (fun y : Word n => letterLogLikelihood P N (x i) (y i)) := by
    funext y
    rw [wordLogLikelihood,Finset.sum_apply]
  rw [hsum,wordRow,variance_sum_pi (fun i => letterLikelihood_memLp P N hN (x i))]
  simp only [letterLikelihood_variance P N hN,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,wordEnergy]

theorem real_measure_upper_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {u d : ℝ} (hd : 0 < d)
    (hmid : (∫ w, X w ∂μ)+d ≤ u) :
    μ.real {w | u < X w} ≤ Var[X;μ]/d^2 := by
  have hs : {w | u < X w} ⊆ {w | d ≤ |X w - ∫ z, X z ∂μ|} := by
    intro w hw
    have hx : u < X w := hw
    exact (show d ≤ X w - ∫ z, X z ∂μ by linarith only [hmid,hx.le]).trans (le_abs_self _)
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX hd)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hb
  exact (measureReal_mono hs).trans hb

theorem real_measure_lower_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {u d : ℝ} (hd : 0 < d)
    (hmid : u+d ≤ (∫ w, X w ∂μ)) :
    μ.real {w | X w ≤ u} ≤ Var[X;μ]/d^2 := by
  have hs : {w | X w ≤ u} ⊆ {w | d ≤ |X w - ∫ z, X z ∂μ|} := by
    intro w hw
    have hx : X w ≤ u := hw
    exact (show d ≤ -(X w - ∫ z, X z ∂μ) by linarith only [hmid,hx]).trans (neg_le_abs _)
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX hd)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hb
  exact (measureReal_mono hs).trans hb

private def decodingRegion {n M : ℕ} (C : Code n M) (m : Fin M) : Set (Word n) :=
  {y | C.decode y = m}

private theorem measurableSet_decodingRegion {n M : ℕ} (C : Code n M) (m : Fin M) :
    MeasurableSet (decodingRegion C m) :=
  measurableSet_eq_fun C.measurable_decode measurable_const

private theorem sum_decoder_regions {n M : ℕ} (C : Code n M)
    (Q : Measure (Word n)) [IsProbabilityMeasure Q] : ∑ m, Q.real (decodingRegion C m) = 1 := by
  have hd : Pairwise (Disjoint on decodingRegion C) := by
    intro i j hij
    refine Set.disjoint_left.2 fun y hyi hyj => hij ?_
    have hi : C.decode y = i := hyi
    have hj : C.decode y = j := hyj
    exact hi.symm.trans hj
  have hU : (⋃ m, decodingRegion C m) = univ := Set.eq_univ_of_forall fun y =>
    mem_iUnion.mpr ⟨C.decode y,rfl⟩
  have h := measureReal_iUnion_fintype (μ := Q) hd (measurableSet_decodingRegion C)
  rwa [hU,probReal_univ,eq_comm] at h

theorem measurable_wordLogLikelihood_fixed {n : ℕ} (P N : ℝ≥0) (x : Word n) :
    Measurable (wordLogLikelihood P N x) := by
  have hm : Measurable (fun y : Word n => (x,y)) := measurable_const.prodMk measurable_id
  change Measurable ((fun w : Word n × Word n => wordLogLikelihood P N w.1 w.2) ∘
    (fun y : Word n => (x,y)))
  exact (measurable_wordLogLikelihood (n := n) P N).comp hm

theorem Code.reference_success_bound {n M : ℕ} (C : Code n M) (P N : ℝ≥0) (hN : 0 < N)
    (γ : ℝ) :
    C.successProbability N ≤
      (∑ m, (wordRow N (C.encode m)).real {y | γ < wordLogLikelihood P N (C.encode m) y})/M +
        Real.exp γ/M := by
  let Q := gaussianWord n (P+N)
  let D := decodingRegion C
  let T (m : Fin M) := {y | γ < wordLogLikelihood P N (C.encode m) y}
  have ht (m : Fin M) : MeasurableSet (T m) := by
    change MeasurableSet (wordLogLikelihood P N (C.encode m) ⁻¹' Ioi γ)
    exact (measurable_wordLogLikelihood_fixed P N (C.encode m)) measurableSet_Ioi
  have hRow (m : Fin M) : (wordRow N (C.encode m)).real (D m) ≤
      (wordRow N (C.encode m)).real (T m) + Real.exp γ * Q.real (D m) := by
    let W := wordRow N (C.encode m)
    have hCover : D m ⊆ T m ∪ (D m ∩ (T m)ᶜ) := by
      intro y hy
      by_cases h : y ∈ T m
      · exact Or.inl h
      · exact Or.inr ⟨hy,h⟩
    have hLow := wordRow_measure_le_reference P N hN (C.encode m)
      ((measurableSet_decodingRegion C m).inter (ht m).compl)
      (s := D m ∩ (T m)ᶜ) (γ := γ) (fun _ hy => le_of_not_gt hy.2)
    calc
      _ ≤ W.real (T m ∪ (D m ∩ (T m)ᶜ)) := measureReal_mono hCover
      _ ≤ W.real (T m)+W.real (D m ∩ (T m)ᶜ) := measureReal_union_le _ _
      _ ≤ _ := by
        gcongr
        exact hLow.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) (Real.exp_nonneg _))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hRow m)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_decoder_regions,mul_one] at hsum
  rw [← add_div]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

theorem Code.zero_power_success {n M : ℕ} (C : Code n M) (N : ℝ≥0) (hp : C.powerConstraint 0) :
    C.successProbability N = 1/(M:ℝ) := by
  have hzero (m : Fin M) : C.encode m = 0 := by
    funext i
    have h := (Finset.single_le_sum (f := fun j => (C.encode m j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hp m)
    have hz : (C.encode m i)^2 = 0 := le_antisymm (by simpa using h) (sq_nonneg _)
    simpa using eq_zero_of_pow_eq_zero hz
  have hrow (m : Fin M) : wordRow N (C.encode m) = gaussianWord n N := by
    rw [hzero m]
    rfl
  unfold Code.successProbability
  simp_rw [hrow]
  exact congrArg (fun x : ℝ => x/M) (sum_decoder_regions C (gaussianWord n N))

theorem codeword_likelihood_tail {n : ℕ} (P N : ℝ≥0) (hN : 0 < N) (x : Word n)
    (hn : 0 < n) (hx : wordEnergy x ≤ (n:ℝ)*P) {δ : ℝ} (hδ : 0 < δ) :
    (wordRow N x).real {y | (n:ℝ)*(capacityValue P N+δ/2) < wordLogLikelihood P N x y} ≤
      4*dispersionBound P N/((n:ℝ)*δ^2) := by
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < (P:ℝ)+N := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr hN)
  have hm : (∫ y, wordLogLikelihood P N x y ∂wordRow N x) ≤ n*capacityValue P N := by
    rw [wordLikelihood_mean P N hN]
    have hm' := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (show 0 ≤ 2*((P:ℝ)+N) by positivity)
    linarith only [hm']
  have hv : Var[wordLogLikelihood P N x;wordRow N x] ≤ (n:ℝ)*dispersionBound P N := by
    rw [wordLikelihood_variance P N hN]
    calc
      _ ≤ (N:ℝ)*((n:ℝ)*P)/((P:ℝ)+N)^2+(n:ℝ)*(P:ℝ)^2/(2*((P:ℝ)+N)^2) := by
        gcongr
      _ = _ := by
        unfold dispersionBound
        field_simp [hden.ne']
        ring
  have hCheb := real_measure_upper_tail (wordLikelihood_memLp P N hN x)
    (d := (n:ℝ)*(δ/2)) (mul_pos hnR (by positivity))
    (u := (n:ℝ)*(capacityValue P N+δ/2)) (by linarith only [hm])
  refine hCheb.trans ((div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_)
  field_simp [hnR.ne',hδ.ne']
  ring

theorem Code.strong_converse_bound {n M : ℕ} (C : Code n M) (P N : ℝ≥0) (hN : 0 < N)
    (hn : 0 < n) (hM : 0 < M) (hp : C.powerConstraint P) {δ : ℝ} (hδ : 0 < δ)
    (hr : capacityValue P N+δ ≤ C.rate) :
    C.successProbability N ≤ 4*dispersionBound P N/((n:ℝ)*δ^2) + Real.exp (-(n:ℝ)*δ/2) := by
  let γ := (n:ℝ)*(capacityValue P N+δ/2)
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hMR : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hsum : (∑ m, (wordRow N (C.encode m)).real {y | γ < wordLogLikelihood P N (C.encode m) y})/M ≤
      4*dispersionBound P N/((n:ℝ)*δ^2) := by
    apply (div_le_iff₀ hMR).mpr
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ =>
      codeword_likelihood_tail P N hN (C.encode m) hn (hp m) hδ
    simpa only [γ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using h
  have hLog : (n:ℝ)*(capacityValue P N+δ) ≤ Real.log M := by
    simpa only [mul_comm] using (le_div_iff₀ hnR).mp hr
  have hRate : Real.exp ((n:ℝ)*(capacityValue P N+δ)) ≤ M := by
    simpa only [Real.exp_log hMR] using Real.exp_le_exp.mpr hLog
  have hPen : Real.exp γ/(M:ℝ) ≤ Real.exp (-(n:ℝ)*δ/2) := by
    apply (div_le_iff₀ hMR).mpr
    calc
      _ = Real.exp (-(n:ℝ)*δ/2)*Real.exp ((n:ℝ)*(capacityValue P N+δ)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [γ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRate (Real.exp_nonneg _)
  exact (C.reference_success_bound P N hN γ).trans (add_le_add hsum hPen)

def Code.averageError {n M : ℕ} (C : Code n M) (N : ℝ≥0) : ℝ :=
  (∑ m, C.messageError N m)/M

theorem Code.averageError_eq_one_sub_success {n M : ℕ} (C : Code n M) (N : ℝ≥0) (hM : 0 < M) :
    C.averageError N = 1 - C.successProbability N := by
  have he (m : Fin M) : C.messageError N m =
      1 - (wordRow N (C.encode m)).real (decodingRegion C m) := by
    change (wordRow N (C.encode m)).real (decodingRegion C m)ᶜ = _
    rw [measureReal_compl (measurableSet_decodingRegion C m),probReal_univ]
  unfold Code.averageError Code.successProbability
  rw [show ∑ m, (wordRow N (C.encode m)).real {y | C.decode y = m} =
      ∑ m, (wordRow N (C.encode m)).real (decodingRegion C m) from rfl]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one]
  rw [sub_div,div_self (Nat.cast_ne_zero.mpr hM.ne')]

theorem awgn_strong_converse {P N : ℝ≥0} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (M : ℕ → ℕ) (C : ∀ n, Code n (M n)) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hp : ∀ᶠ n in atTop, (C n).powerConstraint P)
    (hr : ∀ᶠ n in atTop, capacityValue P N+δ ≤ (C n).rate) :
    Tendsto (fun n => (C n).successProbability N) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => 4*dispersionBound P N/((n:ℝ)*δ^2)) atTop (𝓝 0) := by
    have he (n : ℕ) : 4*dispersionBound P N/((n:ℝ)*δ^2) =
        (4*dispersionBound P N/δ^2)/(n:ℝ) := by ring
    simpa only [he] using tendsto_const_div_atTop_nhds_zero_nat (4*dispersionBound P N/δ^2)
  have h₂ : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)*δ/2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)*(δ/2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    simpa only [neg_mul,neg_div,mul_div_assoc,Function.comp_def] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  refine squeeze_zero' (.of_forall fun n => (C n).successProbability_nonneg N) ?_
    (by simpa only [add_zero] using h₁.add h₂)
  filter_upwards [eventually_ge_atTop (1:ℕ),hM,hp,hr] with n hn hm hpow hrate
  exact (C n).strong_converse_bound P N hN (by omega) hm hpow hδ hrate

/-- For input power three and unit noise the Gaussian formula is one bit,
and a sequence at two bits has vanishing average success. -/
theorem awgn_capacityValue_bits_and_success :
    capacityValue 3 1 / Real.log 2 = 1 ∧
    ∀ (M : ℕ → ℕ) (C : ∀ n, Code n (M n)),
      (∀ᶠ n in atTop, 0 < M n) → (∀ᶠ n in atTop, (C n).powerConstraint 3) →
      (∀ᶠ n in atTop, 2 ≤ (C n).rate / Real.log 2) →
      Tendsto (fun n => (C n).successProbability 1) atTop (𝓝 0) ∧
      Tendsto (fun n => (C n).averageError 1) atTop (𝓝 1) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : capacityValue 3 1 = Real.log 2 := by
    have h4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    norm_num [capacityValue,h4]
  refine ⟨by rw [hC,div_self hlog.ne'], fun M C hM hp hr => ?_⟩
  have hs : Tendsto (fun n => (C n).successProbability 1) atTop (𝓝 0) := by
    apply awgn_strong_converse (by norm_num : (0:ℝ≥0) < 1) hlog M C hM hp
    filter_upwards [hr] with n hn
    rw [hC]
    have h := (le_div_iff₀ hlog).mp hn
    linarith only [h]
  refine ⟨hs,?_⟩
  have he : (fun n => (C n).averageError 1) =ᶠ[atTop] fun n => 1-(C n).successProbability 1 :=
    hM.mono fun n hn => (C n).averageError_eq_one_sub_success 1 hn
  exact (by simpa only [sub_zero] using hs.const_sub (1:ℝ) :
    Tendsto (fun n => 1-(C n).successProbability 1) atTop (𝓝 1)).congr' he.symm

/-- Math Workspace anchor: #h-7f197c7c9a4250f8

At the prescribed power, noise, rate, and block length the exact analytic
upper bound is three eighths plus exp(-10), below 0.37505. -/
theorem awgn_finite_success_exercise_17_2 {M : ℕ} (C : Code 100 M) (hM : 0 < M)
    (hp : C.powerConstraint 1) (hr : capacityValue 1 1+0.2 ≤ C.rate) :
    dispersionBound 1 1 = 3/8 ∧ C.successProbability 1 ≤ 3/8+Real.exp (-10) ∧
      3/8+Real.exp (-10) < 0.37505 := by
  have hb := C.strong_converse_bound 1 1 (by norm_num) (by norm_num) hM hp
    (δ := 0.2) (by norm_num) hr
  have hV : dispersionBound 1 1 = 3/8 := by norm_num [dispersionBound]
  rw [hV] at hb
  have hnum : 4*(3/8:ℝ)/(100*(0.2:ℝ)^2)+Real.exp (-100*(0.2:ℝ)/2) = 3/8+Real.exp (-10) := by
    norm_num
  change C.successProbability 1 ≤ 4*(3/8:ℝ)/(100*(0.2:ℝ)^2)+Real.exp (-100*(0.2:ℝ)/2) at hb
  rw [hnum] at hb
  refine ⟨hV,hb,?_⟩
  have h : (2.7:ℝ) < Real.exp 1 := (by norm_num : (2.7:ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have h₁ : (20000:ℝ) < Real.exp 10 := by
    calc
      _ < (2.7:ℝ)^10 := by norm_num
      _ ≤ (Real.exp 1)^10 := pow_le_pow_left₀ (by norm_num) h.le 10
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  have ht : (Real.exp 10)⁻¹ < (20000:ℝ)⁻¹ := (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h₁
  linarith only [ht]

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN
