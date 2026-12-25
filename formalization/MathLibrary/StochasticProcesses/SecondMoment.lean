import MathLibrary.StochasticProcesses.AbsorptionExamples

/-!
# Second moments of absorption times

The increments of the integer square give a weighted tail sum. A geometric bound on whole blocks
controls that sum, and shifting it one step separates the first and second moments.
-/

open Filter Finset MeasureTheory
open scoped BigOperators ENat ENNReal Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

private noncomputable def squareIncrement (n : ℕ) : ℝ≥0∞ := 2 * (n : ℝ≥0∞) + 1

private theorem sum_squareIncrements (N : ℕ) : (∑ n ∈ Finset.range N, squareIncrement n) = (N : ℝ≥0∞)^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, squareIncrement, Nat.cast_succ]
    ring

private theorem squareIncrement_ofReal (n : ℕ) :
    squareIncrement n = ENNReal.ofReal (2 * (n : ℝ) + 1) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  norm_num [squareIncrement]

private theorem squareIncrement_ge_one (n : ℕ) : 1 ≤ squareIncrement n := by
  unfold squareIncrement
  exact le_add_of_nonneg_left bot_le

private theorem enat_sq_eq_tsum (T : ℕ∞) :
    ((T : ℝ≥0∞)^2) = ∑' n : ℕ, if (n : ℕ∞) < T then squareIncrement n else 0 := by
  classical
  rcases eq_or_ne T ⊤ with rfl | hT
  · rw [ENat.toENNReal_top]
    apply le_antisymm ?_ le_top
    calc
      ∞ ^ 2 = ∑' _n : ℕ, (1 : ℝ≥0∞) := by simp [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => by
        rw [if_pos (show (n : ℕ∞) < ⊤ from WithTop.coe_lt_top n)]
        exact squareIncrement_ge_one n
  · lift T to ℕ using hT with m
    have hz (n : ℕ) (hn : n ∉ Finset.range m) :
        (if (n : ℕ∞) < (m : ℕ∞) then squareIncrement n else 0) = 0 :=
      if_neg fun h => hn (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp h))
    rw [ENat.toENNReal_coe, tsum_eq_sum hz, ← sum_squareIncrements]
    exact Finset.sum_congr rfl (fun n hn =>
      (if_pos (show (n : ℕ∞) < (m : ℕ∞) from WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn))).symm)

private theorem rounded_square_bound (T : ℕ∞) {M : ℕ} (hM : 0 < M) :
    ((T : ℝ≥0∞)^2) ≤ ∑' k : ℕ, if (↑(k * M) : ℕ∞) < T then
      (M : ℝ≥0∞)^2 * squareIncrement k else 0 := by
  classical
  rcases eq_or_ne T ⊤ with rfl | hT
  · rw [ENat.toENNReal_top]
    have hnonzero : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
    calc
      ∞ ^ 2 = ∑' _k : ℕ, (M : ℝ≥0∞)^2 := by
        rw [ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _ hnonzero)]
        simp
      _ ≤ _ := ENNReal.tsum_le_tsum fun k => by
        rw [if_pos (show (↑(k * M) : ℕ∞) < ⊤ from WithTop.coe_lt_top _)]
        exact (mul_one ((M : ℝ≥0∞)^2)).symm.le.trans (mul_le_mul_right (squareIncrement_ge_one k) _)
  · lift T to ℕ using hT with m
    by_cases hm : m = 0
    · simp [hm]
    let N := (m - 1) / M + 1
    have hmN : m ≤ N * M := by
      have h := (Nat.div_lt_iff_lt_mul hM).mp (show (m - 1) / M < N from Nat.lt_succ_self _)
      omega
    have hk (k : ℕ) (h : k ∈ Finset.range N) :
        (↑(k * M) : ℕ∞) < (m : ℕ∞) := by
      apply WithTop.coe_lt_coe.mpr
      have hq : k ≤ (m - 1) / M := by
        have := Finset.mem_range.mp h
        omega
      have := (Nat.le_div_iff_mul_le hM).mp hq
      omega
    calc
      (((m : ℕ∞) : ℝ≥0∞)^2) ≤ (((N * M : ℕ) : ℝ≥0∞)^2) :=
        pow_le_pow_left' (by rw [ENat.toENNReal_coe]; exact_mod_cast hmN) _
      _ = (M : ℝ≥0∞)^2 * (N : ℝ≥0∞)^2 := by rw [Nat.cast_mul, mul_pow, mul_comm]
      _ = ∑ k ∈ Finset.range N, (M : ℝ≥0∞)^2 * squareIncrement k := by
        rw [← sum_squareIncrements N, Finset.mul_sum]
      _ = ∑ k ∈ Finset.range N, if (↑(k * M) : ℕ∞) < (m : ℕ∞) then
          (M : ℝ≥0∞)^2 * squareIncrement k else 0 :=
        Finset.sum_congr rfl fun k h => (if_pos (hk k h)).symm
      _ ≤ _ := ENNReal.sum_le_tsum _

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → S} {P : Matrix S S ℝ} {A : Set S}

/-- The second moment is the weighted sum of actual tail probabilities, including the case of
an infinite nonnegative integral. -/
theorem IsFiniteHomogeneousMarkov.lintegral_hitting_sq_eq_tsum
    (h : IsFiniteHomogeneousMarkov μ X P) :
    (∫⁻ ω, (ENat.toENNReal (hittingAfter X A 0 ω))^2 ∂μ) =
      ∑' n : ℕ, (2 * (n : ℝ≥0∞) + 1) * μ {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω} := by
  let E (n : ℕ) : Set Ω := {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω}
  let f (n : ℕ) := (E n).indicator (fun _ => squareIncrement n)
  have hF (n : ℕ) : AEMeasurable (f n) μ :=
    (measurable_const.indicator (h.measurableSet_hittingTail A n)).aemeasurable
  have hf : (fun ω => (ENat.toENNReal (hittingAfter X A 0 ω))^2) = fun ω => ∑' n, f n ω := by
    funext ω
    have hg : (fun n => f n ω) = fun n : ℕ =>
        if (n : ℕ∞) < hittingAfter X A 0 ω then squareIncrement n else 0 := by
      funext n
      by_cases hn : (n : ℕ∞) < hittingAfter X A 0 ω
      · exact (Set.indicator_of_mem (show ω ∈ E n from hn) _).trans (if_pos hn).symm
      · exact (Set.indicator_of_notMem (show ω ∉ E n from hn) _).trans (if_neg hn).symm
    rw [hg]
    exact enat_sq_eq_tsum (hittingAfter X A 0 ω)
  rw [hf, lintegral_tsum hF]
  congr with n
  exact lintegral_indicator_const (h.measurableSet_hittingTail A n) _

/-- A geometric probability bound at every block boundary bounds the second hitting moment by
the square of the block length times `2 / ε²`. The same constants can be used as for the mean. -/
theorem hitting_sq_bound (h : IsFiniteHomogeneousMarkov μ X P)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hb : ∀ k : ℕ, μ.real {ω | (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω} ≤ (1 - ε)^k) :
    (∫⁻ ω, (ENat.toENNReal (hittingAfter X A 0 ω))^2 ∂μ) ≤ ENNReal.ofReal (2 * (M : ℝ)^2 / ε^2) := by
  letI := h.probability
  let E (k : ℕ) : Set Ω := {ω | (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω}
  let f (k : ℕ) := (E k).indicator (fun _ => (M : ℝ≥0∞)^2 * squareIncrement k)
  have hF (k : ℕ) : AEMeasurable (f k) μ :=
    (measurable_const.indicator (h.measurableSet_hittingTail A (k * M))).aemeasurable
  have hρ : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hnorm : ‖1 - ε‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ]; linarith
  have hsum : HasSum (fun k : ℕ => ((k : ℝ) + 1) * (1 - ε)^k) (1 / ε^2) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, sub_sub_cancel] using
      hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  calc
    (∫⁻ ω, (ENat.toENNReal (hittingAfter X A 0 ω))^2 ∂μ) ≤ ∫⁻ ω, ∑' k, f k ω ∂μ :=
      lintegral_mono fun ω => by
        have hg : (fun k => f k ω) = fun k : ℕ =>
            if (↑(k * M) : ℕ∞) < hittingAfter X A 0 ω then
              (M : ℝ≥0∞)^2 * squareIncrement k else 0 := by
          funext k
          by_cases hk : (↑(k * M) : ℕ∞) < hittingAfter X A 0 ω
          · exact (Set.indicator_of_mem (show ω ∈ E k from hk) _).trans (if_pos hk).symm
          · exact (Set.indicator_of_notMem (show ω ∉ E k from hk) _).trans (if_neg hk).symm
        rw [hg]
        exact rounded_square_bound (hittingAfter X A 0 ω) hM
    _ = ∑' k, (∫⁻ ω, f k ω ∂μ) := lintegral_tsum hF
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (M : ℝ)^2) * ENNReal.ofReal (((k : ℝ) + 1) * (1 - ε)^k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      dsimp only [f]
      rw [lintegral_indicator_const (h.measurableSet_hittingTail A (k * M)), squareIncrement_ofReal]
      have hMP : ((M : ℝ≥0∞)^2) = ENNReal.ofReal ((M : ℝ)^2) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      rw [hMP, ← ofReal_measureReal (measure_ne_top μ (E k)), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        ((M : ℝ)^2 * (2 * (k : ℝ) + 1)) * μ.real (E k) ≤
            ((M : ℝ)^2 * (2 * (k : ℝ) + 1)) * (1 - ε)^k :=
          mul_le_mul_of_nonneg_left (hb k) (by positivity)
        _ ≤ (2 * (M : ℝ)^2) * (((k : ℝ) + 1) * (1 - ε)^k) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ k)
          nlinarith [sq_nonneg (M : ℝ)]
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg (by positivity) (pow_nonneg hρ k)) hsum.summable,
        hsum.tsum_eq, ← ENNReal.ofReal_mul (by positivity)]
      simp [div_eq_mul_inv]

section PointStarts

variable {Space : S → Type*} [∀ i : S, MeasurableSpace (Space i)]
variable (laws : ∀ i, Measure (Space i)) (chains : ∀ i, ℕ → Space i → S)

/-- The real second moment on point-started laws with finite nonnegative squared hitting expectation. -/
noncomputable def secondMomentFirstHit (A : Set S) (i : S) : ℝ :=
  (∫⁻ ω, (ENat.toENNReal (hittingAfter (chains i) A 0 ω))^2 ∂laws i).toReal

private theorem hasSum_weighted_survivalMass (hA : IsAbsorbingSet P A) (i : S)
    (h : IsFiniteHomogeneousMarkov (laws i) (chains i) P)
    (hstart : marginal (laws i) (chains i) 0 = pointMass i)
    (hfinite : (∫⁻ ω, (ENat.toENNReal (hittingAfter (chains i) A 0 ω))^2 ∂laws i) ≠ ∞) :
    HasSum (fun n : ℕ => (2 * (n : ℝ) + 1) * survivalMass P A n i) (secondMomentFirstHit laws chains A i) := by
  letI := h.probability
  let F (n : ℕ) : ℝ≥0∞ :=
    (2 * (n : ℝ≥0∞) + 1) * laws i {ω | (n : WithTop ℕ) < hittingAfter (chains i) A 0 ω}
  have he : (∫⁻ ω, (ENat.toENNReal (hittingAfter (chains i) A 0 ω))^2 ∂laws i) = ∑' n, F n :=
    h.lintegral_hitting_sq_eq_tsum
  have hsum : (∑' n, F n) ≠ ∞ := he ▸ hfinite
  have hterm (n : ℕ) : (F n).toReal = (2 * (n : ℝ) + 1) * survivalMass P A n i := by
    have hw : ((2 * (n : ℝ≥0∞) + 1) : ℝ≥0∞).toReal = 2 * (n : ℝ) + 1 := by
      change (squareIncrement n).toReal = _
      rw [squareIncrement_ofReal, ENNReal.toReal_ofReal (by positivity)]
    dsimp only [F]
    rw [ENNReal.toReal_mul, hw]
    exact congrArg ((2 * (n : ℝ) + 1) * ·) (h.hitting_tail_eq_survivalMass hA i hstart n)
  rw [secondMomentFirstHit, he, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hsum)]
  simpa only [hterm] using ENNReal.hasSum_toReal hsum

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem hasSum_survival_after_step (P : Matrix S S ℝ) (A : Set S) (i : S)
    (weight : ℕ → ℝ) (value : S → ℝ)
    (h : ∀ j, HasSum (fun n => weight n * survivalMass P A n j) (value j)) :
    HasSum (fun n => weight n * survivalMass P A (n + 1) i) ((P *ᵥ value) i) := by
  change HasSum (fun n => weight n * survivalMass P A (n + 1) i) (∑ j, P i j * value j)
  have ht := hasSum_sum (s := Finset.univ)
    (f := fun j n => P i j * (weight n * survivalMass P A n j))
    (a := fun j => P i j * value j) (fun j _ => (h j).mul_left (P i j))
  convert ht using 1
  funext n
  rw [survivalMass_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The actual squared hitting time has finite expectation. The boundary value is zero and the
interior forcing is one plus twice the one-step mean waiting time. -/
theorem second_moment_first_step (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) P)
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    (∀ i, (∫⁻ ω, (ENat.toENNReal (hittingAfter (chains i) A 0 ω))^2 ∂laws i) < ∞) ∧
      (∀ a ∈ A, secondMomentFirstHit laws chains A a = 0) ∧
      ∀ i ∉ A, secondMomentFirstHit laws chains A i =
        1 + 2 * (P *ᵥ meanFirstHit laws chains A) i + (P *ᵥ secondMomentFirstHit laws chains A) i := by
  let V := secondMomentFirstHit laws chains A
  let M₁ := meanFirstHit laws chains A
  obtain ⟨M, hM, ε, hε, hε₁, _, htail⟩ := survivalMass_geometric hP hA
  have hfinite (i : S) : (∫⁻ ω, (ENat.toENNReal (hittingAfter (chains i) A 0 ω))^2 ∂laws i) < ∞ :=
    (hitting_sq_bound (h i) hM hε hε₁ (fun k =>
      ((h i).hitting_tail_eq_survivalMass hA i (hstart i) (k * M)).trans_le (htail k i))).trans_lt
        ENNReal.ofReal_lt_top
  have hv (i : S) := hasSum_weighted_survivalMass laws chains hA i (h i) (hstart i) (hfinite i).ne
  have hmean := (mean_first_step laws chains hP hA h hstart).1
  have hm (i : S) := hasSum_survivalMass laws chains hA i (h i) (hstart i) (hmean i).ne
  refine ⟨hfinite, fun a ha => ?_, fun i hi => ?_⟩
  · simpa only [survivalMass_eq_zero hP hA ha, mul_zero, tsum_zero] using (hv a).tsum_eq.symm
  · have htailv := hasSum_survival_after_step P A i (fun n => 2 * (n : ℝ) + 1) V hv
    have htailm := hasSum_survival_after_step P A i (fun _ => 1) M₁ (fun j => by simpa using hm j)
    have hshift : HasSum (fun n : ℕ => (2 * (↑(n + 1) : ℝ) + 1) * survivalMass P A (n + 1) i)
        ((P *ᵥ V) i + 2 * (P *ᵥ M₁) i) := by
      convert htailv.add (htailm.mul_left 2) using 1
      funext n
      push_cast
      ring
    have hfull := (hasSum_nat_add_iff
      (f := fun n : ℕ => (2 * (n : ℝ) + 1) * survivalMass P A n i) 1).mp hshift
    have he := (hv i).unique hfull
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
      one_mul, survivalMass_zero_outside P hi] at he
    linarith only [he]

/-- The actual second moment is the unique real solution of the stated second-moment system. -/
theorem second_moment_unique (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) P)
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    ∃! v : S → ℝ, (∀ a ∈ A, v a = 0) ∧
      ∀ i ∉ A, v i = 1 + 2 * (P *ᵥ meanFirstHit laws chains A) i + (P *ᵥ v) i := by
  let V := secondMomentFirstHit laws chains A
  have hV := (second_moment_first_step laws chains hP hA h hstart).2
  obtain ⟨w, _, huniq⟩ := first_step_unique hP hA (fun _ => 0)
    (fun i => 1 + 2 * (P *ᵥ meanFirstHit laws chains A) i)
  exact ⟨V, hV, fun v hv => (huniq v hv).trans (huniq V hV).symm⟩

end PointStarts

section ThreeCells

variable {Space : Fin 3 → Type*} [∀ i : Fin 3, MeasurableSpace (Space i)]
variable {laws : ∀ i, Measure (Space i)} {chains : ∀ i, ℕ → Space i → Fin 3}
variable {p q r : ℝ}

/-- The actual middle-cell second moment and variance after subtracting the squared mean. -/
theorem threeCell_second_moment_and_variance
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr₀ : 0 ≤ r) (hs : p + q + r = 1) (hr : r < 1)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) (threeCell p q r))
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    secondMomentFirstHit laws chains threeCellOutlets 1 = (1 + r) / (1 - r)^2 ∧
      secondMomentFirstHit laws chains threeCellOutlets 1 - (meanFirstHit laws chains threeCellOutlets 1)^2 =
        r / (1 - r)^2 := by
  let V := secondMomentFirstHit laws chains threeCellOutlets
  let M₁ := meanFirstHit laws chains threeCellOutlets
  have hP := threeCell_stochastic hp hq hr₀ hs
  have hA := threeCell_isAbsorbingSet hs hr
  obtain ⟨_, hboundary, hstep⟩ := second_moment_first_step laws chains hP hA h hstart
  obtain ⟨_, hm⟩ := threeCell_mean hp hq hr₀ hs hr h hstart
  have hd : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
  have he : p + q = 1 - r := by linarith
  have hv0 : V 0 = 0 := hboundary 0 (Or.inl rfl)
  have hv2 : V 2 = 0 := hboundary 2 (Or.inr rfl)
  have hm1 : M₁ 1 = 1/(1-r) := by simpa [M₁, he] using congrFun hm 1
  have hmP : (threeCell p q r *ᵥ M₁) 1 = r/(1-r) := by
    simp only [M₁, hm]
    norm_num [threeCell, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, he, div_eq_mul_inv]
  have hvP : (threeCell p q r *ᵥ V) 1 = r * V 1 := by
    norm_num [threeCell, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, hv0, hv2]
  have huv : V 1 = 1 + 2 * (threeCell p q r *ᵥ M₁) 1 + (threeCell p q r *ᵥ V) 1 :=
    hstep 1 (by change ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2); decide)
  rw [hmP, hvP] at huv
  have hv : V 1 = (1+r)/(1-r)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
    have hg : (r/(1-r))*(1-r) = r := div_mul_cancel₀ r hd
    linear_combination (1-r)*huv + 2*hg
  refine ⟨hv, ?_⟩
  change V 1 - (M₁ 1)^2 = _
  rw [hv, hm1, div_pow, one_pow, ← sub_div]
  ring

end ThreeCells

end MathLibrary.StochasticProcesses
