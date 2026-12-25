import MathLibrary.StochasticProcesses.StationaryReversal
import Mathlib.Probability.Independence.Basic

/-!
# Reversibilizing a stationary finite chain

Averaging the two transition kernels at each step is distinct from choosing
one whole path law with a fair coin.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MeasureTheory ENNReal

namespace MathLibrary.StochasticProcesses

section Kernels

variable {S : Type*} [Fintype S] [DecidableEq S]
  {P : Matrix S S ℝ} {p : S → ℝ}

/-- Average the forward and reverse transition probabilities at each step. -/
noncomputable def averagedReverseKernel (P : Matrix S S ℝ) (p : S → ℝ) : Matrix S S ℝ :=
  (1/2 : ℝ) • (P + reverseKernel P p)

theorem averagedReverseKernel_stochastic (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsStationaryRow P p) : averagedReverseKernel P p ∈ Matrix.rowStochastic ℝ S := by
  have hR := reverseKernel_stochastic hP hp
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    exact mul_nonneg (by norm_num) (add_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
      (Matrix.nonneg_of_mem_rowStochastic hR))
  · intro i
    simp only [averagedReverseKernel, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Matrix.sum_row_of_mem_rowStochastic hP,
      Matrix.sum_row_of_mem_rowStochastic hR]
    norm_num

theorem averagedReverseKernel_flow (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsStationaryRow P p) (i j : S) :
    p i * averagedReverseKernel P p i j = (p i * P i j + p j * P j i) / 2 := by
  rw [show p i * averagedReverseKernel P p i j =
    (p i * P i j + p i * reverseKernel P p i j) / 2 by
      simp only [averagedReverseKernel, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring, reverseKernel_flow hP hp]

theorem averagedReverseKernel_detailedBalance (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsStationaryRow P p) : DetailedBalance (averagedReverseKernel P p) p := by
  intro i j
  rw [averagedReverseKernel_flow hP hp, averagedReverseKernel_flow hP hp, add_comm]

theorem averagedReverseKernel_stationary (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsStationaryRow P p) : IsStationaryRow (averagedReverseKernel P p) p :=
  (averagedReverseKernel_detailedBalance hP hp).stationary (averagedReverseKernel_stochastic hP hp) hp.1

end Kernels

section FairChoice

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probability mixture obtained by drawing one fair coin before drawing the observation. -/
noncomputable def fairMixture (μ ν : Measure Ω) : Measure Ω :=
  (1/2 : ℝ≥0∞) • μ + (1/2 : ℝ≥0∞) • ν

theorem fairMixture_real (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : Set Ω) :
    (fairMixture μ ν).real E = (μ.real E + ν.real E) / 2 := by
  have hμ : ((1/2 : ℝ≥0∞) • μ) E ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ E)
  have hν : ((1/2 : ℝ≥0∞) • ν) E ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top ν E)
  rw [fairMixture, measureReal_add_apply hμ hν,
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  norm_num [ENNReal.toReal_div]
  ring

instance fairMixture_probability (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (fairMixture μ ν) :=
  isProbabilityMeasure_iff_real.mpr (by rw [fairMixture_real,probReal_univ,probReal_univ]; norm_num)

/-- Keep the coin value as well as the full observation. -/
noncomputable def fairTaggedMixture (μ ν : Measure Ω) : Measure (Bool × Ω) :=
  fairMixture (μ.map fun z => (false,z)) (ν.map fun z => (true,z))

private theorem measurable_tag (b : Bool) : Measurable (fun z : Ω => (b,z)) :=
  measurable_const.prodMk measurable_id

instance fairTaggedMixture_probability (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (fairTaggedMixture μ ν) := by
  unfold fairTaggedMixture
  letI : IsProbabilityMeasure (μ.map fun z => (false,z)) :=
    Measure.isProbabilityMeasure_map (measurable_tag false).aemeasurable
  letI : IsProbabilityMeasure (ν.map fun z => (true,z)) :=
    Measure.isProbabilityMeasure_map (measurable_tag true).aemeasurable
  infer_instance

theorem fairTaggedMixture_snd (μ ν : Measure Ω) :
    (fairTaggedMixture μ ν).map Prod.snd = fairMixture μ ν := by
  unfold fairTaggedMixture fairMixture
  rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
    Measure.map_map measurable_snd (measurable_tag false),
    Measure.map_map measurable_snd (measurable_tag true)]
  simp only [show Prod.snd ∘ (fun z : Ω => (false,z)) = id from rfl,
    show Prod.snd ∘ (fun z : Ω => (true,z)) = id from rfl, Measure.map_id]

theorem fairTaggedMixture_rectangle_mass (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (b : Bool) {E : Set Ω} (hE : MeasurableSet E) :
    (fairTaggedMixture μ ν).real ({b} ×ˢ E) =
      (if b then ν.real E else μ.real E) / 2 := by
  have hp (c : Bool) :
      (fun z : Ω => (c,z)) ⁻¹' ({b} ×ˢ E) = if c = b then E else ∅ := by
    ext z
    by_cases he : c = b <;> simp [he]
  have hm := (measurableSet_singleton b).prod hE
  rw [fairTaggedMixture, fairMixture_real, map_measureReal_apply (measurable_tag false) hm,
     map_measureReal_apply (measurable_tag true) hm, hp, hp]
  cases b <;> simp

theorem fairTaggedMixture_conditional (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : Bool) {E : Set Ω} (hE : MeasurableSet E) :
    (fairTaggedMixture μ ν).real ({b} ×ˢ E) /
      (fairTaggedMixture μ ν).real ({b} ×ˢ Set.univ) =
      if b then ν.real E else μ.real E := by
  rw [fairTaggedMixture_rectangle_mass μ ν b hE,
      fairTaggedMixture_rectangle_mass μ ν b MeasurableSet.univ]
  cases b <;> simp


/-- Mapping the observation retains the same coin tags and maps each branch. -/
theorem fairTaggedMixture_map {A : Type*} [MeasurableSpace A] (μ ν : Measure Ω) {f : Ω → A}
    (hf : Measurable f) :
    (fairTaggedMixture μ ν).map (fun w => (w.1,f w.2)) =
      fairTaggedMixture (μ.map f) (ν.map f) := by
  have hpair : Measurable (fun w : Bool × Ω => (w.1,f w.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  unfold fairTaggedMixture fairMixture
  rw [Measure.map_add _ _ hpair, Measure.map_smul, Measure.map_smul,
    Measure.map_map hpair (measurable_tag false), Measure.map_map hpair (measurable_tag true),
    Measure.map_map (measurable_tag false) hf, Measure.map_map (measurable_tag true) hf]
  rfl

/-- If both branches have the same law, retaining the coin gives the product law. -/
theorem fairTaggedMixture_same (ν : Measure Ω) [IsFiniteMeasure ν] :
    fairTaggedMixture ν ν = (fairMixture (Measure.dirac false) (Measure.dirac true)).prod ν := by
  unfold fairTaggedMixture fairMixture
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
    Measure.dirac_prod]

/-- A common projection law of both branches is independent of the fair coin tag. -/
theorem fairTaggedMixture_indep {A : Type*} [MeasurableSpace A]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → A} (hf : Measurable f) (hcommon : μ.map f = ν.map f) :
    IndepFun Prod.fst (f ∘ Prod.snd) (fairTaggedMixture μ ν) := by
  let coin := fairMixture (Measure.dirac false) (Measure.dirac true)
  let law := ν.map f
  letI : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map hf.aemeasurable
  letI : IsProbabilityMeasure coin := fairMixture_probability _ _
  have hpair : Measurable (fun w : Bool × Ω => (w.1,f w.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  have hjoint : (fairTaggedMixture μ ν).map (fun w => (w.1,f w.2)) = coin.prod law := by
    rw [fairTaggedMixture_map μ ν hf, hcommon]
    exact fairTaggedMixture_same law
  have hcoin : (fairTaggedMixture μ ν).map Prod.fst = coin := by
    calc
      _ = ((fairTaggedMixture μ ν).map (fun w => (w.1,f w.2))).map Prod.fst :=
        (Measure.map_map measurable_fst hpair).symm
      _ = _ := by rw [hjoint, Measure.map_fst_prod, measure_univ, one_smul]
  have hobs : (fairTaggedMixture μ ν).map (f ∘ Prod.snd) = law := by
    calc
      _ = ((fairTaggedMixture μ ν).map (fun w => (w.1,f w.2))).map Prod.snd :=
        (Measure.map_map measurable_snd hpair).symm
      _ = _ := by rw [hjoint, Measure.map_snd_prod, measure_univ, one_smul]
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    (hf.comp measurable_snd).aemeasurable, hcoin, hobs]
  exact hjoint

end FairChoice

section Observations

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {Y : ℕ → Ω → S}
  {P : Matrix S S ℝ} {p : S → ℝ}

/-- Each frame is read from the sampled path. The coin coordinate is hidden. -/
def oneCoinObserved {A : Type*} (t : ℕ) (w : Bool × (ℕ → A)) : A := w.2 t

private def pathCoordinate {A : Type*} (t : ℕ) (w : ℕ → A) : A := w t

/-- A single fair tag selects either the original path law or its reversed-kernel law.
The tag is held fixed while the entire trajectory is generated. -/
noncomputable def oneCoinLaw (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (p : S → ℝ) (hp : IsStationaryRow P p) : Measure (Bool × (ℕ → S)) :=
  fairTaggedMixture (chainMeasure P hP p hp.1)
    (chainMeasure (reverseKernel P p) (reverseKernel_stochastic hP hp) p hp.1)

instance oneCoinLaw_probability (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p) :
    IsProbabilityMeasure (oneCoinLaw P hP p hp) := by
  let hR := reverseKernel_stochastic hP hp
  unfold oneCoinLaw
  letI := (chainMeasure_spec P hP p hp.1).1.probability
  letI := (chainMeasure_spec (reverseKernel P p) hR p hp.1).1.probability
  infer_instance

theorem oneCoinLaw_coin_fair (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (b : Bool) : (oneCoinLaw P hP p hp).real ({b} ×ˢ Set.univ) = 1/2 := by
  letI := (chainMeasure_spec P hP p hp.1).1.probability
  letI := (chainMeasure_spec (reverseKernel P p) (reverseKernel_stochastic hP hp) p hp.1).1.probability
  rw [oneCoinLaw, fairTaggedMixture_rectangle_mass _ _ b MeasurableSet.univ]
  cases b <;> simp

/-- Conditional on the fair tag, the entire trajectory has the selected path law. -/
theorem oneCoinLaw_coin_conditional (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (b : Bool) {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    (oneCoinLaw P hP p hp).real ({b} ×ˢ A) /
      (oneCoinLaw P hP p hp).real ({b} ×ˢ Set.univ) =
        if b then (chainMeasure (reverseKernel P p) (reverseKernel_stochastic hP hp) p hp.1).real A
        else (chainMeasure P hP p hp.1).real A := by
  letI := (chainMeasure_spec P hP p hp.1).1.probability
  letI := (chainMeasure_spec (reverseKernel P p) (reverseKernel_stochastic hP hp) p hp.1).1.probability
  exact fairTaggedMixture_conditional _ _ b hA

/-- Events involving only the observed path average the two untagged path masses. -/
theorem oneCoinLaw_observation_mass (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    {A : Set (ℕ → S)} (hA : MeasurableSet A) :
    (oneCoinLaw P hP p hp).real (Prod.snd ⁻¹' A) =
      ((chainMeasure P hP p hp.1).real A +
        (chainMeasure (reverseKernel P p) (reverseKernel_stochastic hP hp) p hp.1).real A) / 2 := by
  letI := (chainMeasure_spec P hP p hp.1).1.probability
  letI := (chainMeasure_spec (reverseKernel P p) (reverseKernel_stochastic hP hp) p hp.1).1.probability
  rw [← map_measureReal_apply measurable_snd hA, oneCoinLaw, fairTaggedMixture_snd,
    fairMixture_real]

theorem oneCoinLaw_initial (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p) :
    marginal (oneCoinLaw P hP p hp) oneCoinObserved 0 = p := by
  let hR := reverseKernel_stochastic hP hp
  obtain ⟨_, hF0⟩ := chainMeasure_spec P hP p hp.1
  obtain ⟨_, hR0⟩ := chainMeasure_spec (reverseKernel P p) hR p hp.1
  funext i
  have hm : MeasurableSet (stateEvent pathCoordinate 0 i) :=
    measurable_pi_apply 0 (measurableSet_singleton i)
  change (oneCoinLaw P hP p hp).real (Prod.snd ⁻¹' stateEvent pathCoordinate 0 i) = p i
  rw [oneCoinLaw_observation_mass hP hp hm]
  change (marginal (chainMeasure P hP p hp.1) pathCoordinate 0 i +
    marginal (chainMeasure (reverseKernel P p) hR p hp.1) pathCoordinate 0 i) / 2 = p i
  rw [show marginal (chainMeasure P hP p hp.1) pathCoordinate 0 = p from hF0,
    show marginal (chainMeasure (reverseKernel P p) hR p hp.1) pathCoordinate 0 = p from hR0]
  ring

/-- The initial state is independent of the fair coin which selects the full path. -/
theorem oneCoinLaw_indep_initial (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p) :
    IndepFun Prod.fst (oneCoinObserved 0) (oneCoinLaw P hP p hp) := by
  let hR := reverseKernel_stochastic hP hp
  let F := chainMeasure P hP p hp.1
  let B := chainMeasure (reverseKernel P p) hR p hp.1
  obtain ⟨hF,hF0⟩ := chainMeasure_spec P hP p hp.1
  obtain ⟨hB,hB0⟩ := chainMeasure_spec (reverseKernel P p) hR p hp.1
  letI : IsProbabilityMeasure F := hF.probability
  letI : IsProbabilityMeasure B := hB.probability
  have hm : Measurable (pathCoordinate (A := S) 0) := measurable_pi_apply 0
  change IndepFun Prod.fst (pathCoordinate 0 ∘ Prod.snd) (fairTaggedMixture F B)
  apply fairTaggedMixture_indep F B hm
  apply ext_iff_measureReal_singleton.mpr
  intro i
  rw [map_measureReal_apply hm (measurableSet_singleton i), map_measureReal_apply hm (measurableSet_singleton i)]
  change marginal F pathCoordinate 0 i = marginal B pathCoordinate 0 i
  rw [show marginal F pathCoordinate 0 = p from hF0, show marginal B pathCoordinate 0 = p from hB0]

theorem averagedReverseKernel_reversible (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (hY : IsFiniteHomogeneousMarkov ν Y (averagedReverseKernel P p))
    (hstart : marginal ν Y 0 = p) : HasReversibleRecords ν Y :=
  (hY.reversible_records_iff (averagedReverseKernel_stationary hP hp) hstart).mpr
    (averagedReverseKernel_detailedBalance hP hp)

/-- The actual adjacent observation mass for the once-selected kernel. -/
theorem oneCoinLaw_adjacent_mass (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (t : ℕ) (i j : S) :
    (oneCoinLaw P hP p hp).real
      (stateEvent oneCoinObserved t i ∩ stateEvent oneCoinObserved (t + 1) j) =
        p i * averagedReverseKernel P p i j := by
  let hR := reverseKernel_stochastic hP hp
  obtain ⟨hF,hF0⟩ := chainMeasure_spec P hP p hp.1
  obtain ⟨hB,hB0⟩ := chainMeasure_spec (reverseKernel P p) hR p hp.1
  let A := stateEvent (fun t (w : ℕ → S) => w t) t i ∩
    stateEvent (fun t (w : ℕ → S) => w t) (t + 1) j
  have hm : MeasurableSet A := (hF.measurable_state t (measurableSet_singleton i)).inter
    (hF.measurable_state (t + 1) (measurableSet_singleton j))
  change (oneCoinLaw P hP p hp).real (Prod.snd ⁻¹' A) = _
  rw [oneCoinLaw_observation_mass hP hp hm]
  simp only [A, hF.state_next, hB.state_next, hF.stationary_marginal hp hF0 t,
    hB.stationary_marginal (reverseKernel_stationary hP hp) hB0 t,
    averagedReverseKernel, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem adjacent_observation_preimage {Ξ : Type*} (X : ℕ → Ξ → S) (t : ℕ) (i j : S) :
    (fun ω => (X t ω, X (t + 1) ω)) ⁻¹' {(i,j)} =
      stateEvent X t i ∩ stateEvent X (t + 1) j := by
  ext ω
  simp [stateEvent, Prod.ext_iff]

/-- At every fixed time the observed pair has the same law as a stationary chain
using the average transition at every step. -/
theorem oneCoinLaw_adjacent_distribution (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsStationaryRow P p) (hY : IsFiniteHomogeneousMarkov ν Y (averagedReverseKernel P p))
    (hstart : marginal ν Y 0 = p) (t : ℕ) :
    (oneCoinLaw P hP p hp).map (fun w => (oneCoinObserved t w, oneCoinObserved (t + 1) w)) =
      ν.map (fun w => (Y t w, Y (t + 1) w)) := by
  letI := hY.probability
  have hfirst (k : ℕ) : Measurable (oneCoinObserved (A := S) k) :=
    (measurable_pi_apply k).comp measurable_snd
  apply ext_iff_measureReal_singleton.mpr
  rintro ⟨i,j⟩
  rw [map_measureReal_apply ((hfirst t).prodMk (hfirst (t + 1))) (measurableSet_singleton _),
    map_measureReal_apply ((hY.measurable_state t).prodMk (hY.measurable_state (t + 1))) (measurableSet_singleton _),
    adjacent_observation_preimage, adjacent_observation_preimage, oneCoinLaw_adjacent_mass,
    hY.state_next, hY.stationary_marginal (averagedReverseKernel_stationary hP hp) hstart t]

end Observations

section FiveCycle

/-- Deterministic clockwise motion on the five-cycle. -/
noncomputable def fiveCycleForward : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if j = i + 1 then 1 else 0

/-- Deterministic counterclockwise motion on the same five states. -/
noncomputable def fiveCycleBackward : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if i = j + 1 then 1 else 0

noncomputable def fiveCycleUniform : Fin 5 → ℝ := fun _ => 1/5

theorem fiveCycleForward_stochastic : fiveCycleForward ∈ Matrix.rowStochastic ℝ (Fin 5) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    unfold fiveCycleForward
    split <;> norm_num
  · intro i
    simp [fiveCycleForward]

theorem fiveCycleForward_stationary : IsStationaryRow fiveCycleForward fiveCycleUniform := by
  refine ⟨⟨fun _ => by norm_num [fiveCycleUniform], by norm_num [fiveCycleUniform, Fin.sum_univ_succ]⟩,?_⟩
  funext j
  have he (i : Fin 5) : j = i + 1 ↔ i = j - 1 :=
    ⟨fun h => eq_sub_iff_add_eq.mpr h.symm, fun h => (eq_sub_iff_add_eq.mp h).symm⟩
  simp only [Matrix.vecMul, dotProduct, fiveCycleUniform, fiveCycleForward, he, mul_ite, mul_one, mul_zero]
  simp

theorem fiveCycle_reverse_eq : reverseKernel fiveCycleForward fiveCycleUniform = fiveCycleBackward := by
  ext i j
  rw [reverseKernel_of_pos _ _ (by norm_num [fiveCycleUniform] : 0 < fiveCycleUniform i)]
  simp only [fiveCycleUniform, fiveCycleForward, fiveCycleBackward]
  split <;> norm_num

theorem fiveCycle_backward_step (i j : Fin 5) :
    fiveCycleBackward i j = if j = i - 1 then 1 else 0 := by
  have he : i = j + 1 ↔ j = i - 1 :=
    ⟨fun h => eq_sub_iff_add_eq.mpr h.symm, fun h => (eq_sub_iff_add_eq.mp h).symm⟩
  simp only [fiveCycleBackward, he]

noncomputable def fiveCycleCoinLaw : Measure (Bool × (ℕ → Fin 5)) :=
  oneCoinLaw fiveCycleForward fiveCycleForward_stochastic fiveCycleUniform fiveCycleForward_stationary

private theorem fiveCycle_history_mass {n : ℕ} (u : Fin (n + 1) → Fin 5) :
    fiveCycleCoinLaw.real (historyEvent oneCoinObserved u) =
      ((1/5) * ∏ k : Fin n, fiveCycleForward (u k.castSucc) (u k.succ)) / 2 +
      ((1/5) * ∏ k : Fin n, fiveCycleBackward (u k.castSucc) (u k.succ)) / 2 := by
  let F := chainMeasure fiveCycleForward fiveCycleForward_stochastic fiveCycleUniform
    fiveCycleForward_stationary.1
  let hR := reverseKernel_stochastic fiveCycleForward_stochastic fiveCycleForward_stationary
  let B := chainMeasure (reverseKernel fiveCycleForward fiveCycleUniform) hR fiveCycleUniform
    fiveCycleForward_stationary.1
  obtain ⟨hF,hF0⟩ := chainMeasure_spec fiveCycleForward fiveCycleForward_stochastic
    fiveCycleUniform fiveCycleForward_stationary.1
  obtain ⟨hB,hB0⟩ := chainMeasure_spec (reverseKernel fiveCycleForward fiveCycleUniform) hR
    fiveCycleUniform fiveCycleForward_stationary.1
  let coord (t : ℕ) (w : ℕ → Fin 5) := w t
  have hm : MeasurableSet (historyEvent coord u) :=
    (measurable_pi_lambda (history coord n) (fun k => hF.measurable_state k)) (measurableSet_singleton u)
  change (oneCoinLaw _ _ _ _).real (Prod.snd ⁻¹' historyEvent coord u) = _
  rw [oneCoinLaw_observation_mass fiveCycleForward_stochastic fiveCycleForward_stationary hm]
  change (F.real (historyEvent coord u) + B.real (historyEvent coord u)) / 2 = _
  rw [hF.path_probability, hB.path_probability, hF0, hB0, fiveCycle_reverse_eq]
  simp only [fiveCycleUniform, add_div]

private theorem fiveCycle_tagged_history_mass {n : ℕ} (u : Fin (n + 1) → Fin 5) (b : Bool) :
    fiveCycleCoinLaw.real (historyEvent oneCoinObserved u ∩ Prod.fst ⁻¹' {b}) =
      (if b then (1/5) * ∏ k : Fin n, fiveCycleBackward (u k.castSucc) (u k.succ)
       else (1/5) * ∏ k : Fin n, fiveCycleForward (u k.castSucc) (u k.succ)) / 2 := by
  let hR := reverseKernel_stochastic fiveCycleForward_stochastic fiveCycleForward_stationary
  obtain ⟨hF,hF0⟩ := chainMeasure_spec fiveCycleForward fiveCycleForward_stochastic
    fiveCycleUniform fiveCycleForward_stationary.1
  obtain ⟨hB,hB0⟩ := chainMeasure_spec (reverseKernel fiveCycleForward fiveCycleUniform) hR
    fiveCycleUniform fiveCycleForward_stationary.1
  letI := hF.probability
  letI := hB.probability
  let coord (t : ℕ) (w : ℕ → Fin 5) := w t
  have hm : MeasurableSet (historyEvent coord u) :=
    (measurable_pi_lambda (history coord n) (fun k => hF.measurable_state k)) (measurableSet_singleton u)
  have hset : historyEvent oneCoinObserved u ∩ Prod.fst ⁻¹' {b} =
      {b} ×ˢ historyEvent coord u := by
    ext w
    exact and_comm
  rw [hset, fiveCycleCoinLaw, oneCoinLaw, fairTaggedMixture_rectangle_mass _ _ _ hm]
  rw [hF.path_probability, hB.path_probability, hF0, hB0, fiveCycle_reverse_eq]
  rfl

private theorem fiveCycle_selected_edges :
    fiveCycleForward 4 0 = 1 ∧ fiveCycleForward 1 0 = 0 ∧
    fiveCycleForward 0 1 = 1 ∧ fiveCycleForward 0 4 = 0 ∧
    fiveCycleBackward 4 0 = 0 ∧ fiveCycleBackward 1 0 = 1 ∧
    fiveCycleBackward 0 1 = 0 ∧ fiveCycleBackward 0 4 = 1 :=
  ⟨if_pos (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide)⟩

/-- Both histories end in zero and both conditioning events have mass one tenth. -/
theorem fiveCycle_two_histories :
    fiveCycleCoinLaw.real (historyEvent oneCoinObserved (![4,0] : Fin 2 → Fin 5)) = 1/10 ∧
    fiveCycleCoinLaw.real (historyEvent oneCoinObserved (![1,0] : Fin 2 → Fin 5)) = 1/10 := by
  obtain ⟨h40,h10,_,_,r40,r10,_,_⟩ := fiveCycle_selected_edges
  norm_num [fiveCycle_history_mass, Fin.prod_univ_one,h40,h10,r40,r10]

/-- The two observed histories exclude opposite coin tags. -/
theorem fiveCycle_latent_exclusion :
    fiveCycleCoinLaw.real (historyEvent oneCoinObserved (![4,0] : Fin 2 → Fin 5) ∩
      Prod.fst ⁻¹' {true}) = 0 ∧
    fiveCycleCoinLaw.real (historyEvent oneCoinObserved (![1,0] : Fin 2 → Fin 5) ∩
      Prod.fst ⁻¹' {false}) = 0 := by
  obtain ⟨_,h10,_,_,r40,_,_,_⟩ := fiveCycle_selected_edges
  norm_num [fiveCycle_tagged_history_mass, Fin.prod_univ_one,h10,r40]

private theorem historyEvent_two_append {Ω S : Type*} (X : ℕ → Ω → S) (i j k : S) :
    historyEvent X (![i,j] : Fin 2 → S) ∩ stateEvent X 2 k = historyEvent X (![i,j,k] : Fin 3 → S) := by
  ext w
  simp only [historyEvent, history, stateEvent, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨hu, hk⟩ l
    fin_cases l
    · exact hu 0
    · exact hu 1
    · exact hk
  · intro hw
    refine ⟨?_,hw 2⟩
    intro l
    fin_cases l
    · exact hw 0
    · exact hw 1

/-- Conditional on the two observed histories, the next observed state has different laws. -/
theorem fiveCycle_next_conditions :
    let A := historyEvent oneCoinObserved (![4,0] : Fin 2 → Fin 5)
    let B := historyEvent oneCoinObserved (![1,0] : Fin 2 → Fin 5)
    fiveCycleCoinLaw.real (A ∩ stateEvent oneCoinObserved 2 1) / fiveCycleCoinLaw.real A = 1 ∧
    fiveCycleCoinLaw.real (B ∩ stateEvent oneCoinObserved 2 1) / fiveCycleCoinLaw.real B = 0 ∧
    fiveCycleCoinLaw.real (B ∩ stateEvent oneCoinObserved 2 4) / fiveCycleCoinLaw.real B = 1 := by
  dsimp only
  obtain ⟨h40,h10,h01,h04,r40,r10,r01,r04⟩ := fiveCycle_selected_edges
  rw [historyEvent_two_append, historyEvent_two_append, historyEvent_two_append,
    fiveCycle_two_histories.1, fiveCycle_two_histories.2]
  norm_num [fiveCycle_history_mass, Fin.prod_univ_succ, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, h40,h10,h01,h04,r40,r10,r01,r04]

/-- No transition at time one can depend on just the latest observation.
The two conflicting histories occur at the same time and have the same ending state. -/
theorem fiveCycle_oneCoin_not_markov :
    ¬ ∃ Q : Matrix (Fin 5) (Fin 5) ℝ, ∀ (u : Fin 2 → Fin 5) (j : Fin 5),
      0 < fiveCycleCoinLaw.real (historyEvent oneCoinObserved u) →
      fiveCycleCoinLaw.real (historyEvent oneCoinObserved u ∩ stateEvent oneCoinObserved 2 j) /
        fiveCycleCoinLaw.real (historyEvent oneCoinObserved u) = Q (u 1) j := by
  rintro ⟨Q,hQ⟩
  have hpF : 0 < fiveCycleCoinLaw.real (historyEvent oneCoinObserved (![4,0] : Fin 2 → Fin 5)) := by
    rw [fiveCycle_two_histories.1]
    norm_num
  have hpB : 0 < fiveCycleCoinLaw.real (historyEvent oneCoinObserved (![1,0] : Fin 2 → Fin 5)) := by
    rw [fiveCycle_two_histories.2]
    norm_num
  have hF := hQ ![4,0] 1 hpF
  have hB := hQ ![1,0] 1 hpB
  rw [fiveCycle_next_conditions.1] at hF
  rw [fiveCycle_next_conditions.2.1] at hB
  exact one_ne_zero (hF.trans hB.symm)

end FiveCycle

end MathLibrary.StochasticProcesses
