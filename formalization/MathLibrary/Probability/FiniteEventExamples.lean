import MathLibrary.Probability.FiniteConditioning
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators MeasureTheory ENNReal NNReal ProbabilityTheory

namespace MathLibrary.Probability

noncomputable section

/-- Face labels are stored one below their actual value. -/
def sixFaceValue (i : Fin 6) : ℕ := i.val + 1

private def sixFaceWeight (i : Fin 6) : ℝ≥0 := sixFaceValue i

private theorem sixFaceWeight_sum : (∑ i : Fin 6, sixFaceWeight i) = 21 := by
  norm_num [sixFaceWeight, sixFaceValue, Fin.sum_univ_succ]

/-- Total point mass one fixes the common weight coefficient. -/
theorem weightedSix_normalization (c : ℝ) :
    (∑ i : Fin 6, c * (sixFaceValue i : ℝ)) = 1 ↔ c = 1 / 21 := by
  rw [← Finset.mul_sum]
  have h : (∑ i : Fin 6, (sixFaceValue i : ℝ)) = 21 := by
    norm_num [sixFaceValue, Fin.sum_univ_succ]
  rw [h]
  constructor <;> intro h <;> linarith

/-- The normalized nonuniform law on six different faces. -/
def weightedSixPMF : PMF (Fin 6) :=
  (exists_pmf_real_apply_eq_weight_sum_div sixFaceWeight (by rw [sixFaceWeight_sum]; norm_num)).choose

private theorem weightedSix_finset (s : Finset (Fin 6)) :
    weightedSixPMF.toMeasure.real (s : Set (Fin 6)) = (∑ i ∈ s, (sixFaceValue i : ℝ)) / 21 := by
  have h : weightedSixPMF.toMeasure.real (s : Set (Fin 6)) =
      (∑ i ∈ s, (sixFaceWeight i : ℝ)) / ∑ i, (sixFaceWeight i : ℝ) :=
    (exists_pmf_real_apply_eq_weight_sum_div sixFaceWeight (by rw [sixFaceWeight_sum]; norm_num))
      |>.choose_spec s
  have hsum : (∑ i : Fin 6, (sixFaceWeight i : ℝ)) = 21 := by
    exact_mod_cast sixFaceWeight_sum
  rw [hsum] at h
  simpa [sixFaceWeight] using h

theorem weightedSix_cell (i : Fin 6) :
    weightedSixPMF.toMeasure.real {i} = (sixFaceValue i : ℝ) / 21 := by
  simpa using weightedSix_finset {i}

/-- The even-face event in the six-face example. -/
def sixEven : Finset (Fin 6) := Finset.univ.filter (fun i ↦ 2 ∣ sixFaceValue i)

/-- The event that the shown face is at least four. -/
def sixAtLeastFour : Finset (Fin 6) := Finset.univ.filter (fun i ↦ 4 ≤ sixFaceValue i)

/-- The two events, their intersection, union and complement have the requested
probabilities; the fair counting fraction for the even event is different. -/
theorem weightedSix_events :
    let μ := weightedSixPMF.toMeasure
    let A : Set (Fin 6) := sixEven
    let B : Set (Fin 6) := sixAtLeastFour
    μ.real A = 4 / 7 ∧ μ.real B = 5 / 7 ∧ μ.real (A ∩ B) = 10 / 21 ∧
      μ.real (A ∪ B) = 17 / 21 ∧ μ.real Aᶜ = 3 / 7 ∧
      (sixEven.card : ℝ) / Fintype.card (Fin 6) = 1 / 2 ∧
      μ.real A ≠ (sixEven.card : ℝ) / Fintype.card (Fin 6) := by
  dsimp only
  have hA : sixEven = {1,3,5} := by decide
  have hB : sixAtLeastFour = {3,4,5} := by decide
  have hAB : sixEven ∩ sixAtLeastFour = {3,5} := by decide
  have pA : weightedSixPMF.toMeasure.real (sixEven : Set (Fin 6)) = 4 / 7 := by
    rw [hA, weightedSix_finset]
    rw [Finset.sum_insert (show (1 : Fin 6) ∉ ({3,5} : Finset (Fin 6)) by decide),
      Finset.sum_pair (show (3 : Fin 6) ≠ 5 by decide)]
    norm_num [sixFaceValue]
  have pB : weightedSixPMF.toMeasure.real (sixAtLeastFour : Set (Fin 6)) = 5 / 7 := by
    rw [hB, weightedSix_finset]
    rw [Finset.sum_insert (show (3 : Fin 6) ∉ ({4,5} : Finset (Fin 6)) by decide),
      Finset.sum_pair (show (4 : Fin 6) ≠ 5 by decide)]
    norm_num [sixFaceValue]
  have pAB : weightedSixPMF.toMeasure.real ((sixEven : Set (Fin 6)) ∩ ↑sixAtLeastFour) = 10 / 21 := by
    rw [← Finset.coe_inter, hAB, weightedSix_finset,
      Finset.sum_pair (show (3 : Fin 6) ≠ 5 by decide)]
    norm_num [sixFaceValue]
  have pUnion := measureReal_union_add_inter (μ := weightedSixPMF.toMeasure)
    (s := (sixEven : Set (Fin 6))) (t := (sixAtLeastFour : Set (Fin 6)))
    MeasurableSet.of_discrete
  have hCount : sixEven.card = 3 := by decide
  rw [pA,pB,pAB]
  simp only [hCount, Fintype.card_fin, Nat.cast_ofNat]
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, pA]
  norm_num
  linarith

/-- The uniform draw is from the integers one through sixty via the shift by one. -/
def sixtyDrawPMF : PMF (Fin 60) := PMF.uniformOfFintype _

/-- Whether the displayed integer is divisible by the prescribed divisor. -/
def sixtyDivides (d : ℕ) (i : Fin 60) : Bool := decide (d ∣ i.val + 1)

/-- The number of labels satisfying a Boolean event. -/
def sixtyEventCount (p : Fin 60 → Bool) : ℝ :=
  ((Finset.univ.filter (fun i ↦ (p i : Prop))).card : ℝ)

/-- The real indicator of a Boolean. -/
def boolEventIndicator (p : Bool) : ℝ := if p then 1 else 0

private theorem sixtyEventCount_sum (p : Fin 60 → Bool) :
    sixtyEventCount p = ∑ i, boolEventIndicator (p i) := by
  simp [sixtyEventCount, boolEventIndicator, Finset.sum_boole]

/-- A pointwise calculation records the exact multiplicity of every Boolean pattern. -/
theorem three_event_indicators (a b c : Bool) :
    boolEventIndicator (a || b || c) =
      boolEventIndicator a + boolEventIndicator b + boolEventIndicator c -
        boolEventIndicator (a && b) - boolEventIndicator (a && c) - boolEventIndicator (b && c) +
        boolEventIndicator (a && b && c) ∧
    boolEventIndicator (a.toNat + b.toNat + c.toNat == 1) =
      boolEventIndicator a + boolEventIndicator b + boolEventIndicator c -
        2 * (boolEventIndicator (a && b) + boolEventIndicator (a && c) + boolEventIndicator (b && c)) +
        3 * boolEventIndicator (a && b && c) := by
  cases a <;> cases b <;> cases c <;> norm_num [boolEventIndicator, Bool.toNat]

private theorem three_event_counts (a b c : Fin 60 → Bool) :
    sixtyEventCount (fun i ↦ a i || b i || c i) =
      sixtyEventCount a + sixtyEventCount b + sixtyEventCount c -
        sixtyEventCount (fun i ↦ a i && b i) - sixtyEventCount (fun i ↦ a i && c i) -
        sixtyEventCount (fun i ↦ b i && c i) + sixtyEventCount (fun i ↦ a i && b i && c i) ∧
    sixtyEventCount (fun i ↦ (a i).toNat + (b i).toNat + (c i).toNat == 1) =
      sixtyEventCount a + sixtyEventCount b + sixtyEventCount c -
        2 * (sixtyEventCount (fun i ↦ a i && b i) + sixtyEventCount (fun i ↦ a i && c i) +
          sixtyEventCount (fun i ↦ b i && c i)) +
        3 * sixtyEventCount (fun i ↦ a i && b i && c i) := by
  simp only [sixtyEventCount_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_congr rfl (fun i _ ↦ (three_event_indicators (a i) (b i) (c i)).1),
    Finset.sum_congr rfl (fun i _ ↦ (three_event_indicators (a i) (b i) (c i)).2)⟩

private theorem sixtyDraw_mass (p : Fin 60 → Bool) :
    sixtyDrawPMF.toMeasure.real {i | p i} = sixtyEventCount p / 60 := by
  rw [sixtyDrawPMF, PMF.uniformOfFintype, measureReal_def,
    PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_fin]
  congr 2
  apply congrArg Finset.card
  ext i
  simp

private theorem sixtyEventCount_of_card (p : Fin 60 → Bool) {n : ℕ}
    (h : (Finset.univ.filter fun i ↦ p i).card = n) : sixtyEventCount p = n := by
  unfold sixtyEventCount
  exact_mod_cast h

set_option maxRecDepth 2048 in
/-- The same seven counts give both the union probability and the exactly-one probability. -/
theorem sixtyDraw_divisibility :
    let a := sixtyDivides 2
    let b := sixtyDivides 3
    let c := sixtyDivides 5
    sixtyEventCount a = 30 ∧ sixtyEventCount b = 20 ∧ sixtyEventCount c = 12 ∧
      sixtyEventCount (fun i ↦ a i && b i) = 10 ∧
      sixtyEventCount (fun i ↦ a i && c i) = 6 ∧
      sixtyEventCount (fun i ↦ b i && c i) = 4 ∧
      sixtyEventCount (fun i ↦ a i && b i && c i) = 2 ∧
      sixtyDrawPMF.toMeasure.real {i | a i || b i || c i} = 11 / 15 ∧
      sixtyDrawPMF.toMeasure.real {i | (a i).toNat + (b i).toNat + (c i).toNat == 1} = 7 / 15 := by
  let a := sixtyDivides 2
  let b := sixtyDivides 3
  let c := sixtyDivides 5
  have ha : sixtyEventCount a = 30 :=
    sixtyEventCount_of_card _ (n := 30) (by decide)
  have hb : sixtyEventCount b = 20 :=
    sixtyEventCount_of_card _ (n := 20) (by decide)
  have hc : sixtyEventCount c = 12 :=
    sixtyEventCount_of_card _ (n := 12) (by decide)
  have hab : sixtyEventCount (fun i ↦ a i && b i) = 10 :=
    sixtyEventCount_of_card _ (n := 10) (by decide)
  have hac : sixtyEventCount (fun i ↦ a i && c i) = 6 :=
    sixtyEventCount_of_card _ (n := 6) (by decide)
  have hbc : sixtyEventCount (fun i ↦ b i && c i) = 4 :=
    sixtyEventCount_of_card _ (n := 4) (by decide)
  have habc : sixtyEventCount (fun i ↦ a i && b i && c i) = 2 :=
    sixtyEventCount_of_card _ (n := 2) (by decide)
  obtain ⟨hUnion,hOnce⟩ := three_event_counts a b c
  rw [ha,hb,hc,hab,hac,hbc,habc] at hUnion hOnce
  refine ⟨ha,hb,hc,hab,hac,hbc,habc, ?_, ?_⟩
  · rw [sixtyDraw_mass,hUnion]
    norm_num
  · rw [sixtyDraw_mass,hOnce]
    norm_num

/-- The three outcomes remain available in the sample space, with uniform mass
on the first two outcomes only. -/
def twoOfThreePMF : PMF (Fin 3) := PMF.uniformOfFinset {0,1} (by simp)

private theorem twoOfThree_cell_ennreal (i : Fin 3) :
    twoOfThreePMF.toMeasure {i} = if i = 2 then 0 else (1 / 2 : ℝ≥0∞) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), twoOfThreePMF,
    PMF.uniformOfFinset_apply]
  fin_cases i <;> norm_num [one_div, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  all_goals decide

/-- The empty intersections have different independence outcomes, and only the
conditioning event of positive mass defines the requested conditional ratio. -/
theorem twoOfThree_null_atom :
    let μ := twoOfThreePMF.toMeasure
    let A : Set (Fin 3) := {0}
    let B : Set (Fin 3) := {1}
    let N : Set (Fin 3) := {2}
    μ.real A = 1 / 2 ∧ μ.real B = 1 / 2 ∧ μ.real N = 0 ∧
      Disjoint A B ∧ Disjoint A N ∧ N.Nonempty ∧
      ¬ IndepSet A B μ ∧ IndepSet A N μ ∧
      0 < μ.real A ∧ (μ[|A]).real N = 0 ∧ ¬ 0 < μ.real N := by
  dsimp only
  let μ := twoOfThreePMF.toMeasure
  let A : Set (Fin 3) := {0}
  let B : Set (Fin 3) := {1}
  let N : Set (Fin 3) := {2}
  have hA : μ A = 1 / 2 := by
    change twoOfThreePMF.toMeasure {0} = _
    rw [twoOfThree_cell_ennreal, if_neg (by decide)]
  have hB : μ B = 1 / 2 := by
    change twoOfThreePMF.toMeasure {1} = _
    rw [twoOfThree_cell_ennreal, if_neg (by decide)]
  have hN : μ N = 0 := by
    change twoOfThreePMF.toMeasure {2} = _
    rw [twoOfThree_cell_ennreal, if_pos rfl]
  have hrA : μ.real A = 1 / 2 := by norm_num [measureReal_def,hA,ENNReal.toReal_div]
  have hrB : μ.real B = 1 / 2 := by norm_num [measureReal_def,hB,ENNReal.toReal_div]
  have hrN : μ.real N = 0 := by simp [measureReal_def,hN]
  have hab : Disjoint A B := disjoint_singleton.mpr (by decide)
  have han : Disjoint A N := disjoint_singleton.mpr (by decide)
  have hab0 := Set.disjoint_iff_inter_eq_empty.mp hab
  have han0 := Set.disjoint_iff_inter_eq_empty.mp han
  refine ⟨hrA,hrB,hrN,hab,han,Set.singleton_nonempty _,?_,?_,?_,?_,?_⟩
  · change ¬ IndepSet A B μ
    rw [indepSet_iff_measure_inter_eq_mul MeasurableSet.of_discrete MeasurableSet.of_discrete μ,
      hab0,measure_empty,hA,hB]
    exact (mul_ne_zero (by norm_num) (by norm_num)).symm
  · change IndepSet A N μ
    rw [indepSet_iff_measure_inter_eq_mul MeasurableSet.of_discrete MeasurableSet.of_discrete μ,
      han0,measure_empty,hN,mul_zero]
  · rw [hrA]
    norm_num
  · rw [measureReal_def, cond_apply MeasurableSet.of_discrete, han0, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  · rw [hrN]
    exact lt_irrefl 0

end

end MathLibrary.Probability
