import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite homogeneous Markov chains

The transition matrix is fixed also on states whose histories have probability zero.
The conditional probability axiom itself applies only to histories of positive probability.
-/

open Finset MeasureTheory
open Filter
open scoped BigOperators ENNReal Matrix Topology MeasureTheory

namespace MathLibrary.StochasticProcesses

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω]

/-- A probability row vector on the finite state space. -/
def IsProbabilityRow (p : S → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The distribution concentrated at one state. -/
def pointMass (i j : S) : ℝ := if j = i then 1 else 0

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pointMass_isProbabilityRow (i : S) : IsProbabilityRow (pointMass i) := by
  refine ⟨fun j => ?_, ?_⟩
  · simp [pointMass, apply_ite]
  · simp [pointMass]

/-- The observed states from time zero through time `t`, inclusive. -/
def history (X : ℕ → Ω → S) (t : ℕ) (ω : Ω) : Fin (t + 1) → S :=
  fun k => X k ω

/-- The event that the observed history equals `u`. -/
def historyEvent (X : ℕ → Ω → S) {t : ℕ} (u : Fin (t + 1) → S) : Set Ω :=
  history X t ⁻¹' {u}

/-- The event that the state at time `t` equals `j`. -/
def stateEvent (X : ℕ → Ω → S) (t : ℕ) (j : S) : Set Ω := X t ⁻¹' {j}

/-- The book's homogeneous Markov condition, with elementary conditional probabilities.
`Matrix.rowStochastic` imposes the row constraints even on states not reached under `μ`. -/
structure IsFiniteHomogeneousMarkov (μ : Measure Ω) (X : ℕ → Ω → S)
    (P : Matrix S S ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  measurable_state : ∀ t, Measurable (X t)
  stochastic : P ∈ Matrix.rowStochastic ℝ S
  conditional : ∀ (t : ℕ) (u : Fin (t + 1) → S) (j : S),
    0 < μ.real (historyEvent X u) →
    μ.real (historyEvent X u ∩ stateEvent X (t + 1) j) / μ.real (historyEvent X u) =
      P (u (Fin.last t)) j

/-- The time marginal in the book's real-valued row convention. -/
noncomputable def marginal (μ : Measure Ω) (X : ℕ → Ω → S) (t : ℕ) : S → ℝ :=
  fun j => μ.real (stateEvent X t j)

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
private theorem measurable_history (X : ℕ → Ω → S) (hX : ∀ t, Measurable (X t)) (t : ℕ) :
    Measurable (history X t) :=
  measurable_pi_lambda _ fun k => hX k

omit [Fintype S] [DecidableEq S] in
private theorem measurable_historyEvent (X : ℕ → Ω → S) (hX : ∀ t, Measurable (X t))
    {t : ℕ} (u : Fin (t + 1) → S) : MeasurableSet (historyEvent X u) :=
  measurable_history X hX t (measurableSet_singleton u)

omit [Fintype S] [DecidableEq S] in
private theorem measurable_stateEvent (X : ℕ → Ω → S) (hX : ∀ t, Measurable (X t))
    (t : ℕ) (j : S) : MeasurableSet (stateEvent X t j) :=
  hX t (measurableSet_singleton j)

variable {μ : Measure Ω} {X : ℕ → Ω → S} {P : Matrix S S ℝ}

namespace IsFiniteHomogeneousMarkov

omit [MeasurableSingletonClass S] in
/-- The conditional formula extends to a product identity for all histories.
For a zero-probability history, the extended event has zero probability by inclusion. -/
theorem history_next (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ)
    (u : Fin (t + 1) → S) (j : S) :
    μ.real (historyEvent X u ∩ stateEvent X (t + 1) j) =
      μ.real (historyEvent X u) * P (u (Fin.last t)) j := by
  letI := h.probability
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := historyEvent X u)) with hzero | hpos
  · have hnull : μ.real (historyEvent X u ∩ stateEvent X (t + 1) j) = 0 :=
      measureReal_mono_null Set.inter_subset_left hzero.symm
    simp [hnull, ← hzero]
  · have heq := (div_eq_iff hpos.ne').mp (h.conditional t u j hpos)
    simpa [mul_comm] using heq

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem historyEvent_zero (X : ℕ → Ω → S) (u : Fin 1 → S) :
    historyEvent X u = stateEvent X 0 (u 0) := by
  ext ω
  simp only [historyEvent, stateEvent, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  refine ⟨fun h => h 0, fun h k => ?_⟩
  have hk : k = (0 : Fin 1) := Fin.ext (by omega)
  simpa [hk, history] using h

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem historyEvent_succ (X : ℕ → Ω → S) {t : ℕ} (u : Fin (t + 2) → S) :
    historyEvent X u =
      historyEvent X (fun k : Fin (t + 1) => u k.castSucc) ∩
        stateEvent X (t + 1) (u (Fin.last (t + 1))) := by
  ext ω
  simp only [historyEvent, stateEvent, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
    funext_iff]
  exact ⟨fun h => ⟨fun k => h k.castSucc, h (Fin.last (t + 1))⟩,
    fun ⟨hp, ht⟩ k => Fin.lastCases ht (fun j => hp j) k⟩

omit [MeasurableSingletonClass S] in
/-- Finite path probability for a Markov chain, with its actual time-zero law. -/
theorem path_probability (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ)
    (u : Fin (t + 1) → S) :
    μ.real (historyEvent X u) =
      marginal μ X 0 (u 0) * ∏ k : Fin t, P (u k.castSucc) (u k.succ) := by
  induction t with
  | zero => simp [historyEvent_zero X u, marginal]
  | succ t ih =>
    rw [historyEvent_succ, h.history_next, ih, Fin.prod_univ_castSucc, mul_assoc]
    rfl

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
private theorem state_split_by_history (X : ℕ → Ω → S) (t : ℕ) (i : S)
    (E : Set Ω) :
    stateEvent X t i ∩ E =
      ⋃ u : Fin (t + 1) → S, if u (Fin.last t) = i then historyEvent X u ∩ E else ∅ := by
  classical
  ext ω
  constructor
  · rintro ⟨hi, he⟩
    exact Set.mem_iUnion.mpr ⟨history X t ω, by
      have hi' : history X t ω (Fin.last t) = i := hi
      simpa [hi', historyEvent] using he⟩
  · intro hm
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hm
    split at hu
    next hi =>
      obtain ⟨hu, he⟩ := hu
      exact ⟨show X t ω = i from (congrFun (show history X t ω = u from hu) (Fin.last t)).trans hi, he⟩
    next => exact False.elim hu

private theorem measurable_disjoint_histories (X : ℕ → Ω → S)
    (hX : ∀ t, Measurable (X t)) [IsFiniteMeasure μ] (t : ℕ) (i : S)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ.real (stateEvent X t i ∩ E) =
      ∑ u : Fin (t + 1) → S, if u (Fin.last t) = i then μ.real (historyEvent X u ∩ E) else 0 := by
  classical
  rw [state_split_by_history X t i E, measureReal_iUnion_fintype]
  · apply Finset.sum_congr rfl
    intro u _
    split <;> simp_all
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro ω hu hv
    change ω ∈ (if u (Fin.last t) = i then historyEvent X u ∩ E else ∅) at hu
    change ω ∈ (if v (Fin.last t) = i then historyEvent X v ∩ E else ∅) at hv
    split at hu
    next =>
      split at hv
      next =>
        exact huv ((show history X t ω = u from hu.1).symm.trans
          (show history X t ω = v from hv.1))
      next => exact hv
    next => exact hu
  · intro u
    split
    · exact (measurable_historyEvent X hX u).inter hE
    · exact MeasurableSet.empty

/-- The one-step joint law for all states, including those with zero marginal probability. -/
theorem state_next (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ) (i j : S) :
    μ.real (stateEvent X t i ∩ stateEvent X (t + 1) j) = marginal μ X t i * P i j := by
  letI := h.probability
  have hs := measurable_disjoint_histories X h.measurable_state (μ := μ) t i
    (measurable_stateEvent X h.measurable_state (t + 1) j)
  have hm := measurable_disjoint_histories X h.measurable_state (μ := μ) t i
    MeasurableSet.univ
  simp only [Set.inter_univ] at hm
  rw [hs, marginal, hm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  split
  next he =>
    simp [he, h.history_next]
  next => simp

omit [DecidableEq S] in
private theorem split_by_state (X : ℕ → Ω → S) (hX : ∀ t, Measurable (X t))
    [IsFiniteMeasure μ] (t : ℕ) {E : Set Ω} (hE : MeasurableSet E) :
    μ.real E = ∑ i, μ.real (stateEvent X t i ∩ E) := by
  have hs : E = ⋃ i : S, stateEvent X t i ∩ E := by
    ext ω
    constructor
    · intro he
      exact Set.mem_iUnion.mpr ⟨X t ω, rfl, he⟩
    · intro he
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
      exact hi.2
  conv_lhs => rw [hs]
  refine measureReal_iUnion_fintype ?_ ?_ (fun _ => measure_ne_top _ _)
  · intro i j hij
    exact Set.disjoint_left.mpr <| fun ω hi hj => hij <|
      (show X t ω = i from hi.1).symm.trans (show X t ω = j from hj.1)
  · exact fun i => (measurable_stateEvent X hX t i).inter hE

theorem marginal_isProbabilityRow (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ) :
    IsProbabilityRow (marginal μ X t) := by
  letI := h.probability
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  have hs := split_by_state X h.measurable_state (μ := μ) t MeasurableSet.univ
  simpa [marginal] using hs.symm

theorem marginal_succ (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ) :
    marginal μ X (t + 1) = marginal μ X t ᵥ* P := by
  letI := h.probability
  funext j
  change μ.real (stateEvent X (t + 1) j) = _
  rw [split_by_state X h.measurable_state t (measurable_stateEvent X h.measurable_state _ _)]
  simp [h.state_next, Matrix.vecMul, dotProduct]

/-- Distributions at every time, including time zero. The initial row is the actual marginal. -/
theorem marginal_eq_pow (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ) :
    marginal μ X t = marginal μ X 0 ᵥ* P ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [h.marginal_succ, ih, pow_succ, Matrix.vecMul_vecMul]

theorem marginal_add (h : IsFiniteHomogeneousMarkov μ X P) (m n : ℕ) :
    marginal μ X (m + n) = marginal μ X m ᵥ* P ^ n := by
  rw [h.marginal_eq_pow (m + n), h.marginal_eq_pow m, pow_add, Matrix.vecMul_vecMul]

/-- A chain started from a specified point has the corresponding row of the matrix power. -/
theorem marginal_from_state (h : IsFiniteHomogeneousMarkov μ X P) (i : S)
    (hstart : marginal μ X 0 = pointMass i) (t : ℕ) (j : S) :
    marginal μ X t j = (P ^ t) i j := by
  rw [h.marginal_eq_pow, hstart]
  simp [Matrix.vecMul, dotProduct, pointMass, ite_mul]

end IsFiniteHomogeneousMarkov

/-- The stationary laws are probability rows fixed by right multiplication by `P`. -/
def IsStationaryRow (P : Matrix S S ℝ) (p : S → ℝ) :=
  IsProbabilityRow p ∧ p ᵥ* P = p

theorem IsFiniteHomogeneousMarkov.stationary_iff_constant
    (h : IsFiniteHomogeneousMarkov μ X P) :
    IsStationaryRow P (marginal μ X 0) ↔ ∀ t, marginal μ X t = marginal μ X 0 := by
  constructor
  · intro hp t
    induction t with
    | zero => rfl
    | succ k ih => rw [h.marginal_succ, ih, hp.2]
  · intro hc
    exact ⟨h.marginal_isProbabilityRow 0, (h.marginal_succ 0).symm.trans (hc 1)⟩

/-- A coordinatewise limit of the marginals of a fixed homogeneous chain is stationary. -/
theorem IsFiniteHomogeneousMarkov.stationary_of_marginal_limit
    (h : IsFiniteHomogeneousMarkov μ X P) {q : S → ℝ}
    (hq : ∀ j, Tendsto (fun t => marginal μ X t j) atTop (𝓝 (q j))) :
    IsStationaryRow P q := by
  have hsum : Tendsto (fun t => ∑ j, marginal μ X t j) atTop (𝓝 (∑ j, q j)) :=
    tendsto_finset_sum _ (fun j _ => hq j)
  have hone : (fun t => ∑ j, marginal μ X t j) = fun _ => 1 :=
    funext fun t => (h.marginal_isProbabilityRow t).2
  rw [hone] at hsum
  refine ⟨⟨fun j => ge_of_tendsto' (hq j) (fun _ => measureReal_nonneg),
    tendsto_nhds_unique hsum tendsto_const_nhds⟩, ?_⟩
  funext j
  have hs : Tendsto (fun t => (marginal μ X t ᵥ* P) j) atTop (𝓝 ((q ᵥ* P) j)) :=
    tendsto_finset_sum _ (fun i _ => (hq i).mul_const (P i j))
  simp only [← h.marginal_succ] at hs
  exact tendsto_nhds_unique hs ((tendsto_add_atTop_iff_nat 1).mpr (hq j))

private theorem integral_state (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ) (f : S → ℝ) :
    (∫ ω, f (X t ω) ∂μ) = ∑ j, marginal μ X t j * f j := by
  letI := h.probability
  let ν := μ.map (X t)
  have hf : Measurable f := measurable_of_countable f
  have hi : Integrable f ν :=
    (show MemLp f 1 ν from ⟨hf.aestronglyMeasurable, eLpNorm_lt_top_of_finite⟩).integrable
      (by norm_num)
  rw [← integral_map (h.measurable_state t).aemeasurable hf.aestronglyMeasurable,
    integral_fintype hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_eq_mul, map_measureReal_apply (h.measurable_state t) (measurableSet_singleton j)]
  rfl

/-- The transfer operator iterated along a chain started at a point is the actual expectation. -/
theorem IsFiniteHomogeneousMarkov.integral_from_state (h : IsFiniteHomogeneousMarkov μ X P)
    (i : S) (hi : marginal μ X 0 = pointMass i) (t : ℕ) (f : S → ℝ) :
    (∫ ω, f (X t ω) ∂μ) = (P.toLin' ^ t) f i := by
  rw [integral_state h t f, ← Matrix.toLin'_pow, Matrix.toLin'_apply]
  simp only [h.marginal_from_state i hi, Matrix.mulVec, dotProduct]

/-- The initial-law average of the transfer operator is the actual chain expectation. -/
theorem IsFiniteHomogeneousMarkov.integral_eq_initial_average (h : IsFiniteHomogeneousMarkov μ X P)
    (t : ℕ) (f : S → ℝ) :
    (∫ ω, f (X t ω) ∂μ) = ∑ i, marginal μ X 0 i * (P.toLin' ^ t) f i := by
  rw [integral_state h t f, h.marginal_eq_pow, ← Matrix.toLin'_pow, Matrix.toLin'_apply]
  exact (Matrix.dotProduct_mulVec (marginal μ X 0) (P ^ t) f).symm

section Construction

open ProbabilityTheory ProbabilityTheory.Kernel Preorder

private noncomputable def rowMeasure (p : S → ℝ) (hp : IsProbabilityRow p) : Measure S :=
  (PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one])).toMeasure

private instance rowMeasure_isProbability (p : S → ℝ) (hp : IsProbabilityRow p) :
    IsProbabilityMeasure (rowMeasure p hp) :=
  PMF.toMeasure.isProbabilityMeasure _

omit [DecidableEq S] in
private theorem rowMeasure_singleton (p : S → ℝ) (hp : IsProbabilityRow p) (i : S) :
    rowMeasure p hp {i} = ENNReal.ofReal (p i) := by
  simp [rowMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem transition_row (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) (i : S) :
    IsProbabilityRow (P i) :=
  ⟨fun _ => Matrix.nonneg_of_mem_rowStochastic hP, Matrix.sum_row_of_mem_rowStochastic hP i⟩

private noncomputable def pastKernel (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (t : ℕ) : Kernel (Finset.Iic t → S) S :=
  Kernel.ofFunOfCountable fun w => rowMeasure (P (w ⟨t, Finset.mem_Iic.mpr le_rfl⟩))
    (transition_row P hP _)

private instance pastKernel_isMarkov (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (t : ℕ) : IsMarkovKernel (pastKernel P hP t) where
  isProbabilityMeasure w := rowMeasure_isProbability _
    (transition_row P hP (w ⟨t, Finset.mem_Iic.mpr le_rfl⟩))

/-- The path measure on \(S^{\mathbb N}\) derived from the finite probability rows. -/
noncomputable def chainMeasure (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (p : S → ℝ) (hp : IsProbabilityRow p) : Measure (ℕ → S) :=
  Kernel.trajMeasure (rowMeasure p hp) (pastKernel P hP)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem frestrictLe_history (t : ℕ) (u : Fin (t + 1) → S) :
    (frestrictLe (π := fun _ : ℕ => S) t) ⁻¹'
      {fun k : Finset.Iic t => u ⟨k.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp k.property)⟩} =
      historyEvent (fun k (w : ℕ → S) => w k) u := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff, historyEvent, funext_iff]
  constructor
  · intro h k
    exact h ⟨k.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)⟩
  · intro h k
    exact h ⟨k.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp k.property)⟩

private theorem canonical_joint (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (p : S → ℝ) (hp : IsProbabilityRow p) (t : ℕ) (u : Fin (t + 1) → S) (j : S) :
    chainMeasure P hP p hp
      (historyEvent (fun k (w : ℕ → S) => w k) u ∩ stateEvent (fun k w => w k) (t + 1) j) =
      chainMeasure P hP p hp (historyEvent (fun k w => w k) u) *
        ENNReal.ofReal (P (u (Fin.last t)) j) := by
  let ν := chainMeasure P hP p hp
  let v : Finset.Iic t → S :=
    fun k => u ⟨k.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp k.property)⟩
  have hs : (fun w : ℕ → S => (frestrictLe (π := fun _ : ℕ => S) t w, w (t + 1))) ⁻¹'
      (({v} : Set (Finset.Iic t → S)) ×ˢ ({j} : Set S)) =
        historyEvent (fun k w => w k) u ∩ stateEvent (fun k w => w k) (t + 1) j := by
    rw [← frestrictLe_history t u]
    rfl
  have hprod : (ν.map (frestrictLe (π := fun _ : ℕ => S) t)) ⊗ₘ pastKernel P hP t =
      ν.map (fun w => (frestrictLe (π := fun _ : ℕ => S) t w, w (t + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hv : MeasurableSet ({v} : Set (Finset.Iic t → S)) := measurableSet_singleton v
  have hj : MeasurableSet ({j} : Set S) := measurableSet_singleton j
  change ν _ = ν _ * _
  rw [← hs, ← Measure.map_apply (by fun_prop) (hv.prod hj), ← hprod,
    Measure.compProd_apply_prod hv hj, lintegral_singleton,
    Measure.map_apply (measurable_frestrictLe t) hv, frestrictLe_history]
  rw [mul_comm]
  congr 1
  exact rowMeasure_singleton _ (transition_row P hP _) _

/-- Every probability row and row-stochastic matrix produce a homogeneous chain.
Its path space has all nonnegative integer coordinates and its time-zero law is exactly `p`. -/
theorem chainMeasure_spec (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (p : S → ℝ) (hp : IsProbabilityRow p) :
    IsFiniteHomogeneousMarkov (chainMeasure P hP p hp) (fun k w => w k) P ∧
      marginal (chainMeasure P hP p hp) (fun k w => w k) 0 = p := by
  constructor
  · refine ⟨by unfold chainMeasure; infer_instance, measurable_pi_apply, hP, ?_⟩
    intro t u j hpos
    rw [measureReal_def, canonical_joint, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hP)]
    exact mul_div_cancel_left₀ _ hpos.ne'
  · let ν := chainMeasure P hP p hp
    let e : (Finset.Iic 0 → S) ≃ᵐ S := MeasurableEquiv.piUnique (fun _ => S)
    have hprefix : ν.map (frestrictLe (π := fun _ : ℕ => S) 0) = (rowMeasure p hp).map e.symm := by
      change ((Kernel.traj _ 0) ∘ₘ _).map _ = _
      rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp]
    have he : (e : (Finset.Iic 0 → S) → S) ∘ frestrictLe 0 = (fun w : ℕ → S => w 0) := by
      funext w
      rfl
    have hmap : ν.map (fun w : ℕ → S => w 0) = rowMeasure p hp := by
      rw [← he, ← Measure.map_map e.measurable (measurable_frestrictLe 0), hprefix,
        Measure.map_map e.measurable e.symm.measurable]
      simp only [Function.comp_def, e.apply_symm_apply]
      exact Measure.map_id
    funext i
    change (ν (stateEvent (fun k (w : ℕ → S) => w k) 0 i)).toReal = _
    rw [stateEvent, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton i),
      hmap, rowMeasure_singleton, ENNReal.toReal_ofReal (hp.1 i)]

end Construction

/-- The positive return lengths used by the period, including repeated returns. -/
def returnLengths (P : Matrix S S ℝ) (i : S) : Set ℕ := {n | 0 < n ∧ 0 < (P ^ n) i i}

private def commonReturnDivisors (P : Matrix S S ℝ) (i : S) : Set ℕ :=
  {d | 0 < d ∧ ∀ n ∈ returnLengths P i, d ∣ n}

/-- A state has no period when its set of positive return lengths is empty. -/
noncomputable def statePeriod (P : Matrix S S ℝ) (i : S) : Option ℕ :=
  open Classical in
  if (returnLengths P i).Nonempty then some (sSup (commonReturnDivisors P i)) else none

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem statePeriod_eq_none_iff (P : Matrix S S ℝ) (i : S) :
    statePeriod P i = none ↔ returnLengths P i = ∅ := by
  classical
  simp only [statePeriod, Set.nonempty_iff_ne_empty]
  split <;> simp_all

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- If a positive return exists, the period is the greatest positive common divisor. -/
theorem statePeriod_eq_some_iff (P : Matrix S S ℝ) (i : S) (d : ℕ) :
    statePeriod P i = some d ↔
      (returnLengths P i).Nonempty ∧ IsGreatest {e : ℕ | 0 < e ∧ ∀ n ∈ returnLengths P i, e ∣ n} d := by
  classical
  by_cases h : (returnLengths P i).Nonempty
  · have hn : (commonReturnDivisors P i).Nonempty := ⟨1, Nat.one_pos, fun n _ => one_dvd n⟩
    have hb : BddAbove (commonReturnDivisors P i) :=
      ⟨h.choose, fun e he => Nat.le_of_dvd h.choose_spec.1 (he.2 _ h.choose_spec)⟩
    have hg : IsGreatest (commonReturnDivisors P i) (sSup (commonReturnDivisors P i)) :=
      ⟨Nat.sSup_mem hn hb, fun _ he => le_csSup hb he⟩
    simp only [statePeriod, h, if_true, Option.some.injEq, true_and]
    exact ⟨fun hd => hd ▸ hg, fun hd => hg.unique hd⟩
  · simp [statePeriod, h]

section Weather

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

/-- Rows and columns are indexed by sun, cloud, rain. -/
noncomputable def weather : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3/4, 1/4, 0; 1/2, 1/4, 1/4; 1/4, 1/4, 1/2]

theorem weather_row_stochastic : weather ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weather]
  · intro i
    fin_cases i <;> norm_num [weather, Fin.sum_univ_succ]

theorem weather_sum_sun_column : (∑ i, weather i 0) = 3 / 2 := by
  norm_num [weather, Fin.sum_univ_succ]

theorem weather_rain_to_sun (h : IsFiniteHomogeneousMarkov μ X weather)
    (hstart : marginal μ X 0 = pointMass 2) : marginal μ X 2 0 = 7 / 16 := by
  rw [h.marginal_from_state 2 hstart]
  norm_num [pow_two, Matrix.mul_apply, weather, Fin.sum_univ_succ, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

theorem weather_rain_cost (h : IsFiniteHomogeneousMarkov μ X weather)
    (hstart : marginal μ X 0 = pointMass 2) :
    weather *ᵥ ![0, 1, 2] = ![1 / 4, 3 / 4, 5 / 4] ∧
      (∫ ω, (![0, 1, 2] : Fin 3 → ℝ) (X 2 ω) ∂μ) = 7 / 8 := by
  have hcost : weather *ᵥ ![0, 1, 2] = ![1 / 4, 3 / 4, 5 / 4] := by
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, weather, Fin.sum_univ_succ]
  refine ⟨hcost, ?_⟩
  rw [h.integral_from_state 2 hstart, ← Matrix.toLin'_pow, Matrix.toLin'_apply, pow_two,
    ← Matrix.mulVec_mulVec, hcost]
  norm_num [Matrix.mulVec, dotProduct, weather, Fin.sum_univ_succ, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

theorem weather_sun_marginals (h : IsFiniteHomogeneousMarkov μ X weather)
    (hstart : marginal μ X 0 = pointMass 0) :
    marginal μ X 1 = ![3 / 4, 1 / 4, 0] ∧ marginal μ X 2 = ![11 / 16, 1 / 4, 1 / 16] := by
  constructor <;> funext j <;> rw [h.marginal_from_state 0 hstart] <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, weather, Fin.sum_univ_succ]

theorem weather_sun_rain_histories (h : IsFiniteHomogeneousMarkov μ X weather)
    (hstart : marginal μ X 0 = pointMass 0) (j : Fin 3) :
    μ.real (historyEvent X (![0, j, 2] : Fin 3 → Fin 3)) = if j = 1 then 1 / 16 else 0 := by
  rw [h.path_probability 2, hstart]
  fin_cases j <;> norm_num [pointMass, weather, Fin.prod_univ_succ, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

theorem weather_inverse_marginal (p : Fin 3 → ℝ) (hp : IsProbabilityRow p) :
    p ᵥ* weather = ![1 / 2, 1 / 4, 1 / 4] ↔
      ∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), p = ![s, 1 - 2 * s, s] := by
  have hsum : p 0 + (p 1 + p 2) = 1 := by simpa [Fin.sum_univ_succ] using hp.2
  constructor
  · intro h
    have hv : p 1 * (1 / 4) + p 2 * (1 / 2) = 1 / 4 := by
      have hv' := congrFun h 2
      norm_num [Matrix.vecMul, dotProduct, weather, Fin.sum_univ_succ, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail] at hv'
      exact hv'
    have h0 : p 0 = p 2 := by linarith
    have h1 : p 1 = 1 - 2 * p 2 := by linarith
    refine ⟨p 2, ⟨hp.1 2, by linarith [hp.1 1]⟩, ?_⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · rfl
  · rintro ⟨s, _, rfl⟩
    funext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, weather, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem weather_inverse_family (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsProbabilityRow (![s, 1 - 2 * s, s] : Fin 3 → ℝ) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact hs.1
    · change 0 ≤ 1 - 2 * s
      linarith [hs.2]
    · exact hs.1
  · simp [Fin.sum_univ_succ]
    ring

end Weather

section TwoStates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 2}

/-- The two-state chain with transition probabilities `a` from 0 to 1 and `b` from 1 to 0. -/
noncomputable def twoState (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - a, a; b, 1 - b]

theorem twoState_stochastic {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : twoState a b ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · exact sub_nonneg.mpr ha.2
    · exact ha.1
    · exact hb.1
    · exact sub_nonneg.mpr hb.2
  · intro i
    fin_cases i <;> simp [twoState, Fin.sum_univ_two]

private theorem two_row_form {p : Fin 2 → ℝ} (hp : IsProbabilityRow p) : p = ![1 - p 1, p 1] := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  funext i
  fin_cases i
  · change p 0 = 1 - p 1
    linarith
  · rfl

theorem twoState_row_update (a b : ℝ) {p : Fin 2 → ℝ} (hp : IsProbabilityRow p) :
    (p ᵥ* twoState a b) 1 = a + (1 - a - b) * p 1 := by
  have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have h0 : p 0 = 1 - p 1 := by linarith
  simp [Matrix.vecMul, dotProduct, twoState, Fin.sum_univ_two, h0]
  ring

theorem twoState_stationary_iff (a b : ℝ) {p : Fin 2 → ℝ} (hp : IsProbabilityRow p) :
    IsStationaryRow (twoState a b) p ↔ (a + b) * p 1 = a := by
  constructor
  · intro h
    have h1 := congrFun h.2 1
    rw [twoState_row_update a b hp] at h1
    linarith
  · intro h
    refine ⟨hp, ?_⟩
    have hsum : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
    have h0 : p 0 = 1 - p 1 := by linarith
    funext i
    fin_cases i
    · change (p ᵥ* twoState a b) 0 = p 0
      simp [twoState, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0]
      linarith
    · change (p ᵥ* twoState a b) 1 = p 1
      rw [twoState_row_update a b hp]
      linarith

theorem twoState_zero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    twoState a b = 1 := by
  have h₁ : a = 0 := by linarith
  have h₂ : b = 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twoState, h₁, h₂, Matrix.one_apply]

/-- The unique stationary row in the nonidentity two-state regime. -/
theorem twoState_stationary (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b)
    (p : Fin 2 → ℝ) :
    IsStationaryRow (twoState a b) p ↔ p = ![b / (a + b), a / (a + b)] := by
  have he : b / (a + b) + a / (a + b) = 1 := by
    rw [← add_div, add_comm b a, div_self hs.ne']
  constructor
  · intro hp
    have hr := (twoState_stationary_iff a b hp.1).mp hp
    have h1 : p 1 = a / (a + b) := (eq_div_iff hs.ne').mpr (by simpa [mul_comm] using hr)
    rw [two_row_form hp.1, h1]
    congr 1
    linarith
  · rintro rfl
    have hp : IsProbabilityRow (![b / (a + b), a / (a + b)] : Fin 2 → ℝ) := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [div_nonneg, hb, ha, hs.le]
      · simpa [Fin.sum_univ_two] using he
    apply (twoState_stationary_iff a b hp).mpr
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp

/-- The closed form includes time zero and the two-cycle boundary. -/
theorem twoState_marginal_formula (a b : ℝ) (h : IsFiniteHomogeneousMarkov μ X (twoState a b))
    (hs : 0 < a + b) (n : ℕ) :
    marginal μ X n 1 = a / (a + b) + (1 - a - b) ^ n * (marginal μ X 0 1 - a / (a + b)) := by
  have hfix : a + (1 - a - b) * (a / (a + b)) = a / (a + b) := by
    field_simp
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h.marginal_succ, twoState_row_update a b (h.marginal_isProbabilityRow n), ih, pow_succ]
    linear_combination hfix

theorem twoState_marginal_limit (a b : ℝ) (h : IsFiniteHomogeneousMarkov μ X (twoState a b))
    (hs : 0 < a + b) (hlt : a + b < 2) (j : Fin 2) :
    Tendsto (fun n => marginal μ X n j) atTop (𝓝 (![b / (a + b), a / (a + b)] j)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |1 - a - b| < 1 by rw [abs_lt]; constructor <;> linarith)
  have h1 : Tendsto (fun n => marginal μ X n 1) atTop (𝓝 (a / (a + b))) := by
    have he : (fun n => marginal μ X n 1) =
        fun n => a / (a + b) + (1 - a - b) ^ n * (marginal μ X 0 1 - a / (a + b)) :=
      funext (twoState_marginal_formula a b h hs)
    rw [he]
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hpow.mul_const (marginal μ X 0 1 - a / (a + b)))
  fin_cases j
  · have hsum : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
    have he (n : ℕ) : marginal μ X n 0 = 1 - marginal μ X n 1 :=
      congrFun (two_row_form (h.marginal_isProbabilityRow n)) 0
    change Tendsto (fun n => marginal μ X n 0) atTop (𝓝 (b / (a + b)))
    have h0 : Tendsto (fun n => (1 : ℝ) - marginal μ X n 1) atTop (𝓝 (1 - a / (a + b))) :=
      tendsto_const_nhds.sub h1
    simpa only [he, hsum] using h0
  · exact h1

theorem flip_marginals (h : IsFiniteHomogeneousMarkov μ X (twoState 1 1)) (k : ℕ) :
    marginal μ X (2 * k) = ![1 - marginal μ X 0 1, marginal μ X 0 1] ∧
    marginal μ X (2 * k + 1) = ![marginal μ X 0 1, 1 - marginal μ X 0 1] := by
  have heven : marginal μ X (2 * k) 1 = marginal μ X 0 1 := by
    rw [twoState_marginal_formula 1 1 h (by norm_num)]
    norm_num [pow_mul]
  have hodd : marginal μ X (2 * k + 1) 1 = 1 - marginal μ X 0 1 := by
    rw [h.marginal_succ, twoState_row_update 1 1 (h.marginal_isProbabilityRow _), heven]
    ring
  constructor
  · exact (two_row_form (h.marginal_isProbabilityRow _)).trans (by rw [heven])
  · rw [two_row_form (h.marginal_isProbabilityRow _), hodd]
    congr 1
    ring

theorem flip_converges_iff (h : IsFiniteHomogeneousMarkov μ X (twoState 1 1)) :
    (∃ q : Fin 2 → ℝ, ∀ j, Tendsto (fun n => marginal μ X n j) atTop (𝓝 (q j))) ↔
      marginal μ X 0 1 = 1 / 2 := by
  constructor
  · rintro ⟨q, hq⟩
    have he : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun k hk => by omega
    have ho : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun k hk => by omega
    have hEven (k : ℕ) : marginal μ X (2 * k) 1 = marginal μ X 0 1 :=
      congrFun (flip_marginals h k).1 1
    have hOdd (k : ℕ) : marginal μ X (2 * k + 1) 1 = 1 - marginal μ X 0 1 :=
      congrFun (flip_marginals h k).2 1
    have h₁ : Tendsto (fun _ : ℕ => marginal μ X 0 1) atTop (𝓝 (q 1)) := by
      simpa only [Function.comp_def, hEven] using (hq 1).comp he
    have h₂ : Tendsto (fun _ : ℕ => 1 - marginal μ X 0 1) atTop (𝓝 (q 1)) := by
      simpa only [Function.comp_def, hOdd] using (hq 1).comp ho
    have hq₁ := tendsto_nhds_unique h₁ tendsto_const_nhds
    have hq₂ := tendsto_nhds_unique h₂ tendsto_const_nhds
    linarith
  · intro hr
    have hs := (twoState_stationary_iff 1 1 (h.marginal_isProbabilityRow 0)).mpr
      (by rw [hr]; norm_num)
    exact ⟨marginal μ X 0, fun j => by
      simp only [h.stationary_iff_constant.mp hs]
      exact tendsto_const_nhds⟩

end TwoStates

end MathLibrary.StochasticProcesses
