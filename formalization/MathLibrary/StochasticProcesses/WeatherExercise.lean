import MathLibrary.StochasticProcesses.FirstStep

/-!
# Three forecast days in the weather chain

The mean counts individual rainy days. The chance of rain by the horizon comes from
the complement of the disjoint union of dry histories.
-/

open MeasureTheory Set
open scoped BigOperators Matrix MeasureTheory

namespace MathLibrary.StochasticProcesses

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

/-- The state observable that counts one unit of rain. -/
def weatherRainIndicator : Fin 3 → ℝ := ![0, 0, 1]

/-- Number of rainy days at times one, two and three. -/
def weatherThreeDayRainCount (X : ℕ → Ω → Fin 3) (ω : Ω) : ℝ :=
  weatherRainIndicator (X 1 ω) + weatherRainIndicator (X 2 ω) + weatherRainIndicator (X 3 ω)

private theorem weatherRain_indicator_integrable (h : IsFiniteHomogeneousMarkov μ X weather) (t : ℕ) :
    Integrable (fun ω => weatherRainIndicator (X t ω)) μ := by
  letI := h.probability
  have he : (fun ω => weatherRainIndicator (X t ω)) =
      (stateEvent X t 2).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp only [Set.indicator, stateEvent, Set.mem_preimage, Set.mem_singleton_iff]
    generalize X t ω = j
    fin_cases j
    all_goals norm_num [weatherRainIndicator]
    all_goals decide
  rw [he]
  exact (integrable_const 1).indicator (h.measurable_state t (measurableSet_singleton _))

/-- The first two transfer vectors and the third transfer value at cloud. -/
theorem weatherRain_transfer_values :
    weather *ᵥ weatherRainIndicator = ![0, 1 / 4, 1 / 2] ∧
      weather ^ 2 *ᵥ weatherRainIndicator = ![1 / 16, 3 / 16, 5 / 16] ∧
        (weather ^ 3 *ᵥ weatherRainIndicator) 1 = 5 / 32 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [weather, weatherRainIndicator, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · funext i
    fin_cases i <;> norm_num [weather, weatherRainIndicator, pow_two, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [weather, weatherRainIndicator, pow_succ, Matrix.mul_apply, Matrix.mulVec, Matrix.one_apply,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The mean count is obtained by applying the weather transfer operator at all three times. -/
theorem weatherThreeDayRainCount_mean (h : IsFiniteHomogeneousMarkov μ X weather)
    (hi : marginal μ X 0 = pointMass 1) :
    (∫ ω, weatherThreeDayRainCount X ω ∂μ) = 19 / 32 := by
  unfold weatherThreeDayRainCount
  have h₁ := integral_add ((weatherRain_indicator_integrable h 1).add (weatherRain_indicator_integrable h 2)) (weatherRain_indicator_integrable h 3)
  have h₂ := integral_add (weatherRain_indicator_integrable h 1) (weatherRain_indicator_integrable h 2)
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁, h₂,
    h.integral_from_state 1 hi 1 weatherRainIndicator, h.integral_from_state 1 hi 2 weatherRainIndicator,
    h.integral_from_state 1 hi 3 weatherRainIndicator]
  simp only [← Matrix.toLin'_pow, Matrix.toLin'_apply, pow_one]
  rw [weatherRain_transfer_values.1, weatherRain_transfer_values.2.1, weatherRain_transfer_values.2.2]
  norm_num

/-- The first-step recursion retains only sun and cloud transitions. -/
noncomputable def weatherDry : ℕ → Fin 3 → ℝ
  | 0, _ => 1
  | n + 1, i => weather i 0 * weatherDry n 0 + weather i 1 * weatherDry n 1

private def dryHistory {n : ℕ} (i : Fin 3) (u : Fin n → Fin 2) : Fin (n + 1) → Fin 3 :=
  Fin.cons i (fun k => (u k).castSucc)

private theorem dryHistory_injective {n : ℕ} (i : Fin 3) :
    Function.Injective (dryHistory (n := n) i) := by
  intro u v h
  funext k
  have he : (u k).castSucc = (v k).castSucc := congrFun h k.succ
  exact Fin.castSucc_inj.mp he

private noncomputable def dryWeight : (n : ℕ) → Fin 3 → (Fin n → Fin 2) → ℝ
  | 0, _, _ => 1
  | n + 1, i, u => weather i (u 0).castSucc * dryWeight n (u 0).castSucc (fun k => u k.succ)

private theorem dryWeight_prod (n : ℕ) (i : Fin 3) (u : Fin n → Fin 2) :
    (∏ k : Fin n, weather (dryHistory i u k.castSucc) (dryHistory i u k.succ)) = dryWeight n i u := by
  induction n generalizing i with
  | zero => simp [dryWeight]
  | succ n ih =>
    have htail : (fun k : Fin (n + 1) => dryHistory i u k.succ) =
        dryHistory (u 0).castSucc (fun k => u k.succ) := by
      funext k
      refine Fin.cases rfl (fun j => rfl) k
    rw [Fin.prod_univ_succ, dryWeight, ← ih (u 0).castSucc (fun k => u k.succ)]
    apply congrArg (fun w => weather i (u 0).castSucc * w)
    apply Finset.prod_congr rfl
    intro k _
    rw [Fin.castSucc_succ]
    change weather ((fun j => dryHistory i u j.succ) k.castSucc) ((fun j => dryHistory i u j.succ) k.succ) = _
    rw [htail]

private theorem dryWeight_sum (n : ℕ) (i : Fin 3) :
    (∑ u : Fin n → Fin 2, dryWeight n i u) = weatherDry n i := by
  induction n generalizing i with
  | zero => simp [dryWeight, weatherDry]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)
    calc
      _ = ∑ p : Fin 2 × (Fin n → Fin 2), dryWeight (n + 1) i (e p) := (Equiv.sum_comp e _).symm
      _ = ∑ p : Fin 2 × (Fin n → Fin 2), weather i p.1.castSucc * dryWeight n p.1.castSucc p.2 := rfl
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ih, Fin.sum_univ_two]
        rfl

private def dryEvent (X : ℕ → Ω → Fin 3) (n : ℕ) : Set Ω :=
  {ω | ∀ k : Fin n, X ((k : ℕ) + 1) ω ≠ 2}

private theorem dryEvent_measurable (h : IsFiniteHomogeneousMarkov μ X weather) (n : ℕ) :
    MeasurableSet (dryEvent X n) := by
  have he : dryEvent X n = ⋂ k : Fin n, (stateEvent X ((k : ℕ) + 1) 2)ᶜ := by
    ext ω
    simp [dryEvent, stateEvent]
  rw [he]
  exact MeasurableSet.iInter fun k => (h.measurable_state _ (measurableSet_singleton _)).compl

private theorem dryEvent_ae (h : IsFiniteHomogeneousMarkov μ X weather) (i : Fin 3)
    (hi : marginal μ X 0 = pointMass i) (n : ℕ) :
    dryEvent X n =ᵐ[μ] ⋃ u : Fin n → Fin 2, historyEvent X (dryHistory i u) := by
  filter_upwards [ae_initial_state h i hi] with ω hω
  apply propext
  constructor
  · intro hd
    have hsmall (k : Fin n) : (X ((k : ℕ) + 1) ω : ℕ) < 2 := by
      have hne : X ((k : ℕ) + 1) ω ≠ 2 := hd k
      generalize hX : X ((k : ℕ) + 1) ω = j at hne ⊢
      fin_cases j <;> simp_all
    let u (k : Fin n) : Fin 2 := (X ((k : ℕ) + 1) ω).castLT (hsmall k)
    apply Set.mem_iUnion.mpr
    refine ⟨u, ?_⟩
    change history X n ω = dryHistory i u
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hω
    · exact Fin.ext rfl
  · intro hU
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hU
    change history X n ω = dryHistory i u at hu
    intro k
    have hv : X ((k : ℕ) + 1) ω = (u k).castSucc := congrFun hu k.succ
    rw [hv]
    intro htwo
    have he : (u k : ℕ) = 2 := congrArg Fin.val htwo
    exact (Nat.ne_of_lt (u k).isLt) he

/-- The recursion computes the actual no-rain probability from every point start. -/
theorem weatherDry_probability (h : IsFiniteHomogeneousMarkov μ X weather) (i : Fin 3)
    (hi : marginal μ X 0 = pointMass i) (n : ℕ) :
    μ.real {ω | ∀ k : Fin n, X ((k : ℕ) + 1) ω ≠ 2} = weatherDry n i := by
  letI := h.probability
  have hEach (u : Fin n → Fin 2) :
      μ.real (historyEvent X (dryHistory i u)) = dryWeight n i u := by
    rw [h.path_probability n, hi, dryWeight_prod]
    simp [dryHistory, pointMass]
  change μ.real (dryEvent X n) = _
  rw [measureReal_congr (dryEvent_ae h i hi n), measureReal_iUnion_fintype]
  · simp_rw [hEach]
    exact dryWeight_sum n i
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro ω hu hv
    change history X n ω = dryHistory i u at hu
    change history X n ω = dryHistory i v at hv
    exact huv (dryHistory_injective i (hu.symm.trans hv))
  · intro u
    exact (measurable_pi_lambda (history X n) (fun k => h.measurable_state k)) (measurableSet_singleton _)

theorem weatherDry_values :
    weatherDry 1 0 = 1 ∧ weatherDry 1 1 = 3 / 4 ∧ weatherDry 2 0 = 15 / 16 ∧
      weatherDry 2 1 = 11 / 16 ∧ weatherDry 3 1 = 41 / 64 := by
  norm_num [weatherDry, weather, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- Given cloud today, the chance of rain at least once in the next three days is `23/64`. -/
theorem weatherThreeDayRain_probability (h : IsFiniteHomogeneousMarkov μ X weather)
    (hi : marginal μ X 0 = pointMass 1) :
    μ.real {ω | ∃ k : Fin 3, X ((k : ℕ) + 1) ω = 2} = 23 / 64 := by
  letI := h.probability
  have he : {ω | ∃ k : Fin 3, X ((k : ℕ) + 1) ω = 2} = (dryEvent X 3)ᶜ := by
    ext ω
    simp [dryEvent]
  rw [he, measureReal_compl (dryEvent_measurable h 3), probReal_univ]
  change 1 - μ.real {ω | ∀ k : Fin 3, X ((k : ℕ) + 1) ω ≠ 2} = _
  rw [weatherDry_probability h 1 hi 3, weatherDry_values.2.2.2.2]
  norm_num

end MathLibrary.StochasticProcesses
