import MathLibrary.Probability.DiscreteDistributions.GeometricWaiting
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance

/-!
# Four-ball sampling and boundary examples for waiting time
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability.DiscreteDistributions

/-- An ordered draw of two distinct balls from four distinguishable balls. -/
abbrev DistinctBallPair := {z : Fin 4 × Fin 4 // z.1 ≠ z.2}

private instance : Nonempty DistinctBallPair := ⟨⟨(0, 1), by decide⟩⟩

/-- The first two ball indices carry label one and the other two carry label zero. -/
def ballLabel (b : Fin 4) : ℕ := if (b : ℕ) < 2 then 1 else 0

/-- The number of balls with label one in an ordered pair. -/
def labeledPairSum (pair : Fin 4 × Fin 4) : ℕ := ballLabel pair.1 + ballLabel pair.2

private theorem uniform_event {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Ω → Prop) [DecidablePred P] :
    (PMF.uniformOfFintype Ω).toMeasure.real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hset : {ω | P ω} = (Finset.univ.filter P : Set Ω) := by ext ω; simp
  rw [hset, measureReal_def, PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private theorem uniform_nat_mean {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (f : Ω → ℕ) :
    (∫ ω, (f ω : ℝ) ∂(PMF.uniformOfFintype Ω).toMeasure) =
      ((∑ ω, f ω : ℕ) : ℝ) / Fintype.card Ω := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.mul_sum]
  push_cast
  rw [div_eq_inv_mul]

private theorem uniform_nat_variance {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (f : Ω → ℕ) :
    Var[fun ω ↦ (f ω : ℝ); (PMF.uniformOfFintype Ω).toMeasure] =
      ((∑ ω, f ω ^ 2 : ℕ) : ℝ) / Fintype.card Ω -
        (((∑ ω, f ω : ℕ) : ℝ) / Fintype.card Ω) ^ 2 := by
  let g : Ω → ℝ := fun ω ↦ (f ω : ℝ)
  have hsq : g ^ (2 : ℕ) = fun ω ↦ ((f ω ^ 2 : ℕ) : ℝ) := by
    funext ω
    simp [g, Pi.pow_apply]
  change Var[g; _] = _
  rw [variance_eq_sub MemLp.of_discrete, hsq, uniform_nat_mean]
  change _ - (∫ ω, (f ω : ℝ) ∂(PMF.uniformOfFintype Ω).toMeasure) ^ 2 = _
  rw [uniform_nat_mean]

/-- The finite ordered model for the four balls drawn without replacement. -/
theorem four_ball_without_replacement :
    let μ := (PMF.uniformOfFintype DistinctBallPair).toMeasure
    let Y : DistinctBallPair → ℕ := fun z ↦ labeledPairSum z.1
    let A : Set DistinctBallPair := {z | ballLabel z.1.1 = 1}
    let B : Set DistinctBallPair := {z | ballLabel z.1.2 = 1}
    μ.real {z | Y z = 0} = 1 / 6 ∧ μ.real {z | Y z = 1} = 2 / 3 ∧
      μ.real {z | Y z = 2} = 1 / 6 ∧
      (∫ z, (Y z : ℝ) ∂μ) = 1 ∧ Var[fun z ↦ (Y z : ℝ); μ] = 1 / 3 ∧
      μ.real A = 1 / 2 ∧ μ.real B = 1 / 2 ∧ (μ[|A]).real B = 1 / 3 ∧ ¬ IndepSet A B μ := by
  let μ := (PMF.uniformOfFintype DistinctBallPair).toMeasure
  let Y : DistinctBallPair → ℕ := fun z ↦ labeledPairSum z.1
  let A : Set DistinctBallPair := {z | ballLabel z.1.1 = 1}
  let B : Set DistinctBallPair := {z | ballLabel z.1.2 = 1}
  have hN : Fintype.card DistinctBallPair = 12 := by decide
  have h0 : (Finset.univ.filter (fun z : DistinctBallPair ↦ Y z = 0)).card = 2 := by decide
  have h1 : (Finset.univ.filter (fun z : DistinctBallPair ↦ Y z = 1)).card = 8 := by decide
  have h2 : (Finset.univ.filter (fun z : DistinctBallPair ↦ Y z = 2)).card = 2 := by decide
  have hAcard : (Finset.univ.filter (fun z : DistinctBallPair ↦ ballLabel z.1.1 = 1)).card = 6 := by
    decide
  have hBcard : (Finset.univ.filter (fun z : DistinctBallPair ↦ ballLabel z.1.2 = 1)).card = 6 := by
    decide
  have hABcard : (Finset.univ.filter
      (fun z : DistinctBallPair ↦ ballLabel z.1.1 = 1 ∧ ballLabel z.1.2 = 1)).card = 2 := by
    decide
  have hA : μ.real A = 1 / 2 := by
    change (PMF.uniformOfFintype DistinctBallPair).toMeasure.real {z | ballLabel z.1.1 = 1} = _
    rw [uniform_event, hAcard, hN]
    norm_num
  have hB : μ.real B = 1 / 2 := by
    change (PMF.uniformOfFintype DistinctBallPair).toMeasure.real {z | ballLabel z.1.2 = 1} = _
    rw [uniform_event, hBcard, hN]
    norm_num
  have hAB : μ.real (A ∩ B) = 1 / 6 := by
    change (PMF.uniformOfFintype DistinctBallPair).toMeasure.real
      {z | ballLabel z.1.1 = 1 ∧ ballLabel z.1.2 = 1} = _
    rw [uniform_event, hABcard, hN]
    norm_num
  have hsum : (∑ z : DistinctBallPair, Y z) = 12 := by decide
  have hsumSq : (∑ z : DistinctBallPair, Y z ^ 2) = 16 := by decide
  change μ.real {z | Y z = 0} = 1 / 6 ∧ μ.real {z | Y z = 1} = 2 / 3 ∧
      μ.real {z | Y z = 2} = 1 / 6 ∧
      (∫ z, (Y z : ℝ) ∂μ) = 1 ∧ Var[fun z ↦ (Y z : ℝ); μ] = 1 / 3 ∧
      μ.real A = 1 / 2 ∧ μ.real B = 1 / 2 ∧ (μ[|A]).real B = 1 / 3 ∧ ¬ IndepSet A B μ
  refine ⟨?_, ?_, ?_, ?_, ?_, hA, hB, ?_, ?_⟩
  · dsimp only [μ]
    rw [uniform_event, h0, hN]
    norm_num
  · dsimp only [μ]
    rw [uniform_event, h1, hN]
    norm_num
  · dsimp only [μ]
    rw [uniform_event, h2, hN]
    norm_num
  · dsimp only [μ]
    rw [uniform_nat_mean, hsum, hN]
    norm_num
  · dsimp only [μ]
    rw [uniform_nat_variance, hsum, hsumSq, hN]
    norm_num
  · have hRatio : (μ[|A]).real B = μ.real (A ∩ B) / μ.real A := by
      simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
        ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
    rw [hRatio, hAB, hA]
    norm_num
  · intro h
    have he := congrArg ENNReal.toReal h.measure_inter_eq_mul
    simp only [ENNReal.toReal_mul, ← measureReal_def] at he
    rw [hAB, hA, hB] at he
    norm_num at he

/-- The uniform law on all sixteen ordered pairs is the product of the one-ball laws. -/
theorem four_ball_with_replacement_product :
    (PMF.uniformOfFintype (Fin 4 × Fin 4)).toMeasure =
      (PMF.uniformOfFintype (Fin 4)).toMeasure.prod (PMF.uniformOfFintype (Fin 4)).toMeasure := by
  let single := (PMF.uniformOfFintype (Fin 4)).toMeasure
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hs (i : Fin 4) : single.real {i} = 1 / 4 := by
    change (PMF.uniformOfFintype (Fin 4)).toMeasure.real {j | j = i} = _
    rw [uniform_event, show Finset.univ.filter (fun j : Fin 4 ↦ j = i) = {i} by ext j; simp]
    norm_num
  have hp : (PMF.uniformOfFintype (Fin 4 × Fin 4)).toMeasure.real {(a, b)} = 1 / 16 := by
    change (PMF.uniformOfFintype (Fin 4 × Fin 4)).toMeasure.real {z | z = (a, b)} = _
    rw [uniform_event, show Finset.univ.filter (fun z : Fin 4 × Fin 4 ↦ z = (a, b)) = {(a, b)} by
      ext z
      simp]
    norm_num
  change (PMF.uniformOfFintype (Fin 4 × Fin 4)).toMeasure.real {(a, b)} =
    (single.prod single).real {(a, b)}
  rw [hp, measureReal_def, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hs, hs]
  norm_num

/-- The corresponding moments and masses when both label draws are independent. -/
theorem four_ball_with_replacement :
    let μ := (PMF.uniformOfFintype (Fin 4 × Fin 4)).toMeasure
    μ.real {z | labeledPairSum z = 0} = 1 / 4 ∧
      μ.real {z | labeledPairSum z = 1} = 1 / 2 ∧
      μ.real {z | labeledPairSum z = 2} = 1 / 4 ∧
      (∫ z, (labeledPairSum z : ℝ) ∂μ) = 1 ∧
      Var[fun z ↦ (labeledPairSum z : ℝ); μ] = 1 / 2 ∧
      IndepFun (ballLabel ∘ Prod.fst) (ballLabel ∘ Prod.snd) μ := by
  let Ω := Fin 4 × Fin 4
  have hN : Fintype.card Ω = 16 := by decide
  have h0 : (Finset.univ.filter (fun z : Ω ↦ labeledPairSum z = 0)).card = 4 := by decide
  have h1 : (Finset.univ.filter (fun z : Ω ↦ labeledPairSum z = 1)).card = 8 := by decide
  have h2 : (Finset.univ.filter (fun z : Ω ↦ labeledPairSum z = 2)).card = 4 := by decide
  have hsum : (∑ z : Ω, labeledPairSum z) = 16 := by decide
  have hsumSq : (∑ z : Ω, labeledPairSum z ^ 2) = 24 := by decide
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uniform_event, h0, hN]
    norm_num
  · rw [uniform_event, h1, hN]
    norm_num
  · rw [uniform_event, h2, hN]
    norm_num
  · rw [uniform_nat_mean, hsum, hN]
    norm_num
  · rw [uniform_nat_variance, hsum, hsumSq, hN]
    norm_num
  · rw [four_ball_with_replacement_product]
    exact indepFun_prod (Measurable.of_discrete (f := ballLabel)) Measurable.of_discrete


/-- On ordered pairs of distinct balls, the first draw is uniform and the second
is uniform among the three remaining balls. -/
theorem four_ball_without_replacement_step (first second : Fin 4) :
    let μ := (PMF.uniformOfFintype DistinctBallPair).toMeasure
    let A : Set DistinctBallPair := {z | z.1.1 = first}
    let B : Set DistinctBallPair := {z | z.1.2 = second}
    μ.real A = 1 / 4 ∧ (μ[|A]).real B = if first = second then 0 else 1 / 3 := by
  let μ := (PMF.uniformOfFintype DistinctBallPair).toMeasure
  let A : Set DistinctBallPair := {z | z.1.1 = first}
  let B : Set DistinctBallPair := {z | z.1.2 = second}
  have hN : Fintype.card DistinctBallPair = 12 := by decide
  have hCount : (Finset.univ.filter (fun z : DistinctBallPair ↦ z.1.1 = first)).card = 3 := by
    fin_cases first <;> decide
  have hA : μ.real A = 1 / 4 := by
    change (PMF.uniformOfFintype DistinctBallPair).toMeasure.real {z | z.1.1 = first} = _
    rw [uniform_event, hCount, hN]
    norm_num
  change μ.real A = 1 / 4 ∧ (μ[|A]).real B = if first = second then 0 else 1 / 3
  refine ⟨hA, ?_⟩
  have hRatio : (μ[|A]).real B = μ.real (A ∩ B) / μ.real A := by
    simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rw [hRatio, hA]
  by_cases he : first = second
  · have hEmpty : A ∩ B = ∅ := by
      ext z
      change (z.1.1 = first ∧ z.1.2 = second) ↔ False
      exact iff_false_intro (fun hz ↦ z.2 (hz.1.trans (he.trans hz.2.symm)))
    simp [hEmpty, he]
  · let pair : DistinctBallPair := ⟨(first, second), he⟩
    have hSingle : A ∩ B = {pair} := by
      ext z
      change (z.1.1 = first ∧ z.1.2 = second) ↔ z = pair
      exact ⟨fun h ↦ Subtype.ext (Prod.ext h.1 h.2), fun h ↦ by subst z; exact ⟨rfl, rfl⟩⟩
    have hMass : μ.real {pair} = 1 / 12 := by
      change (PMF.uniformOfFintype DistinctBallPair).toMeasure.real {z | z = pair} = _
      rw [uniform_event, show Finset.univ.filter (fun z : DistinctBallPair ↦ z = pair) = {pair}
        by ext z; simp, hN]
      norm_num
    rw [hSingle, hMass, if_neg he]
    norm_num

/-- Countably many zero-probability success events still produce no success almost surely. -/
theorem never_success_of_zero_marginals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → Bool)
    (hZero : ∀ j, μ.real {ω | X j ω = true} = 0) :
    ∀ᵐ ω ∂μ, ∀ j, X j ω = false := by
  rw [ae_all_iff]
  intro j
  apply ae_iff.mpr
  have hset : {ω | ¬X j ω = false} = {ω | X j ω = true} := by
    ext ω
    cases X j ω <;> simp
  rw [hset]
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (hZero j)

/-- Copying one nondegenerate Bernoulli record preserves each marginal but defeats independence. -/
theorem copied_bernoulli_never_success {p : ℝ≥0} (hp₀ : 0 < p) (hp₁ : p < 1) :
    let μ := (PMF.bernoulli p hp₁.le).toMeasure
    let X : ℕ → Bool → Bool := fun _ b ↦ b
    (∀ j : ℕ, μ.real {b | X j b = true} = (p : ℝ)) ∧
      μ.real {b | ∀ j, X j b = false} = 1 - (p : ℝ) ∧ ¬ iIndepFun X μ := by
  let μ := (PMF.bernoulli p hp₁.le).toMeasure
  let X : ℕ → Bool → Bool := fun _ b ↦ b
  have hT : μ.real {true} = (p : ℝ) := by
    change (PMF.bernoulli p hp₁.le).toMeasure.real {true} = _
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp
  have hF : μ.real {b | ∀ j, X j b = false} = 1 - (p : ℝ) := by
    have hAll : {b | ∀ j, X j b = false} = ({true} : Set Bool)ᶜ := by
      ext b
      cases b <;> simp [X]
    rw [hAll, measureReal_compl (measurableSet_singleton _), probReal_univ, hT]
  change (∀ j : ℕ, μ.real {b | X j b = true} = (p : ℝ)) ∧
      μ.real {b | ∀ j, X j b = false} = 1 - (p : ℝ) ∧ ¬ iIndepFun X μ
  refine ⟨fun _ ↦ hT, hF, fun hi ↦ ?_⟩
  have hInd : X 0 ⟂ᵢ[μ] X 1 := hi.indepFun (show (0 : ℕ) ≠ 1 by decide)
  have hMass : μ {true} = μ {true} * μ {true} := by
    simpa [X] using hInd.measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton _) (measurableSet_singleton _)
  have hReal := congrArg ENNReal.toReal hMass
  simp only [ENNReal.toReal_mul, ← measureReal_def, hT] at hReal
  have hp : 0 < (p : ℝ) := by exact_mod_cast hp₀
  have hq : (p : ℝ) < 1 := by exact_mod_cast hp₁
  exact (mul_lt_of_lt_one_right hp hq).ne hReal.symm

end MathLibrary.Probability.DiscreteDistributions
