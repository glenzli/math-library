import MathLibrary.Probability.FiniteConditioning
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability

/-- The first, second and third choices are ranks among 5, 4 and 3 remaining balls. -/
abbrev UrnRanks := Fin 5 × Fin 4 × Fin 3

/-- The second ball skips the first chosen label. -/
def urnSecondBall (w : UrnRanks) : Fin 5 := w.1.succAbove w.2.1

/-- The third ball skips the two labels eliminated by the previous draws. -/
def urnThirdBall (w : UrnRanks) : Fin 5 := w.1.succAbove (w.2.1.succAbove w.2.2)

theorem urn_ball_distinct (w : UrnRanks) :
    urnSecondBall w ≠ w.1 ∧ urnThirdBall w ≠ w.1 ∧ urnThirdBall w ≠ urnSecondBall w := by
  exact ⟨Fin.succAbove_ne _ _, Fin.succAbove_ne _ _,
    fun h ↦ Fin.succAbove_ne _ _ (Fin.succAbove_right_inj.mp h)⟩

/-- Every distinct ordered triple of ball labels is represented by exactly one rank record. -/
theorem urn_unique_rank_record (i j k : Fin 5) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    ∃! w : UrnRanks, w.1 = i ∧ urnSecondBall w = j ∧ urnThirdBall w = k := by
  obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq hji
  obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq hki
  have hsr : s ≠ r := by
    intro h
    exact hkj (hs.symm.trans (h ▸ hr))
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hsr
  refine ⟨(i,r,t), ⟨rfl,hr,?_⟩, ?_⟩
  · change i.succAbove (r.succAbove t) = _
    rw [ht,hs]
  · rintro ⟨i',r',t'⟩ ⟨hi',hr',ht'⟩
    change i' = i at hi'
    subst i'
    change i.succAbove r' = j at hr'
    have hrank := Fin.succAbove_right_inj.mp (hr'.trans hr.symm)
    subst r'
    change i.succAbove (r.succAbove t') = k at ht'
    have hthird := Fin.succAbove_right_inj.mp (ht'.trans hs.symm)
    have heq := Fin.succAbove_right_inj.mp (hthird.trans ht.symm)
    rw [heq]

/-- Uniform rank records give the sequential uniform sampling law. -/
noncomputable def urnRanksLaw : Measure UrnRanks := (PMF.uniformOfFintype UrnRanks).toMeasure

instance urnRanksLaw_isProbabilityMeasure : IsProbabilityMeasure urnRanksLaw :=
  inferInstanceAs (IsProbabilityMeasure ((PMF.uniformOfFintype UrnRanks).toMeasure))

private theorem urn_real_event (p : UrnRanks → Prop) [DecidablePred p] :
    urnRanksLaw.real {w | p w} = ((Finset.univ.filter p).card : ℝ) / 60 := by
  rw [urnRanksLaw, PMF.uniformOfFintype, measureReal_def,
    PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ]
  have hTotal : (Fintype.card UrnRanks : ℝ) = 60 := by norm_num [UrnRanks, Fintype.card_prod]
  rw [hTotal]
  congr 2
  apply congrArg Finset.card
  ext w
  simp

private theorem urn_real_event_of_card (p : UrnRanks → Prop) [DecidablePred p]
    {n : ℕ} (hn : (Finset.univ.filter p).card = n) :
    urnRanksLaw.real {w | p w} = (n : ℝ) / 60 := by
  rw [urn_real_event p, hn]

private theorem urn_cond_ratio (S T : Set UrnRanks) :
    (urnRanksLaw[|S]).real T = urnRanksLaw.real (S ∩ T) / urnRanksLaw.real S := by
  simp only [measureReal_def, cond_apply MeasurableSet.of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]

private def firstRankFiber (i : Fin 5) : {w : UrnRanks // w.1 = i} ≃ Fin 4 × Fin 3 where
  toFun w := w.1.2
  invFun rs := ⟨(i,rs),rfl⟩
  left_inv := by
    rintro ⟨⟨j,rs⟩,h⟩
    change j = i at h
    subst j
    rfl
  right_inv _ := rfl

private def twoRankFiber (i : Fin 5) (r : Fin 4) : {w : UrnRanks // w.1 = i ∧ w.2.1 = r} ≃ Fin 3 where
  toFun w := w.1.2.2
  invFun s := ⟨(i,r,s),rfl,rfl⟩
  left_inv := by
    rintro ⟨⟨j,r',s⟩,h₁,h₂⟩
    change j = i at h₁
    change r' = r at h₂
    subst j
    subst r'
    rfl
  right_inv _ := rfl

private theorem urn_first_rank (i : Fin 5) :
    urnRanksLaw.real {w | w.1 = i} = 1 / 5 := by
  have hCount : (Finset.univ.filter fun w : UrnRanks ↦ w.1 = i).card = 12 := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (firstRankFiber i)]
    norm_num [Fintype.card_prod]
  rw [urn_real_event_of_card _ hCount]
  norm_num

private theorem urn_two_ranks (i : Fin 5) (r : Fin 4) :
    urnRanksLaw.real {w | w.1 = i ∧ w.2.1 = r} = 1 / 20 := by
  have hCount : (Finset.univ.filter fun w : UrnRanks ↦ w.1 = i ∧ w.2.1 = r).card = 3 := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (twoRankFiber i r)]
    norm_num
  rw [urn_real_event_of_card _ hCount]
  norm_num

/-- Every admissible ordered triple is a single equiprobable record. -/
theorem urn_record_mass (w : UrnRanks) : urnRanksLaw.real {w} = 1 / 60 := by
  rw [urnRanksLaw, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num [UrnRanks, Fintype.card_prod, ENNReal.toReal_inv, one_div]

/-- Each rank is uniform conditional on the preceding ranks, with positive conditioning masses. -/
theorem urn_rank_transitions (i : Fin 5) (r : Fin 4) (s : Fin 3) :
    let A : Set UrnRanks := {w | w.1 = i}
    let B : Set UrnRanks := {w | w.2.1 = r}
    let C : Set UrnRanks := {w | w.2.2 = s}
    urnRanksLaw.real A = 1 / 5 ∧ urnRanksLaw.real (A ∩ B) = 1 / 20 ∧
      (urnRanksLaw[|A]).real B = 1 / 4 ∧ (urnRanksLaw[|A ∩ B]).real C = 1 / 3 := by
  let A : Set UrnRanks := {w | w.1 = i}
  let B : Set UrnRanks := {w | w.2.1 = r}
  let C : Set UrnRanks := {w | w.2.2 = s}
  have hA : urnRanksLaw.real A = 1 / 5 := urn_first_rank i
  have hAB : urnRanksLaw.real (A ∩ B) = 1 / 20 := urn_two_ranks i r
  have hABC : (A ∩ B) ∩ C = {(i,r,s)} := by
    ext ⟨a,b,c⟩
    simp only [A,B,C, mem_inter_iff, mem_setOf_eq, mem_singleton_iff, Prod.mk.injEq]
    tauto
  refine ⟨hA,hAB,?_,?_⟩
  · change (urnRanksLaw[|A]).real B = _
    rw [urn_cond_ratio,hAB,hA]
    norm_num
  · change (urnRanksLaw[|A ∩ B]).real C = _
    rw [urn_cond_ratio,hABC,urn_record_mass,hAB]
    norm_num

/-- The three smallest labels are red, and the other two are blue. -/
def urnRed (i : Fin 5) : Bool := decide (i.val < 3)

def urnColorFirst (a : Bool) : Set UrnRanks := {w | urnRed w.1 = a}

def urnColorSecond (b : Bool) : Set UrnRanks := {w | urnRed (urnSecondBall w) = b}

def urnColorThird (c : Bool) : Set UrnRanks := {w | urnRed (urnThirdBall w) = c}

def urnColorWord (a b c : Bool) : Set UrnRanks := (urnColorFirst a ∩ urnColorSecond b) ∩ urnColorThird c

private theorem urn_first_color_mass (a : Bool) :
    urnRanksLaw.real (urnColorFirst a) = if a then 3/5 else 2/5 := by
  cases a
  · rw [urnColorFirst, urn_real_event_of_card _ (n := 24) (by decide)]
    norm_num
  · rw [urnColorFirst, urn_real_event_of_card _ (n := 36) (by decide)]
    norm_num

private theorem urn_first_two_color_mass (a b : Bool) :
    urnRanksLaw.real (urnColorFirst a ∩ urnColorSecond b) =
      if !a && !b then 1/10 else 3/10 := by
  change urnRanksLaw.real {w | urnRed w.1 = a ∧ urnRed (urnSecondBall w) = b} = _
  cases a <;> cases b
  · rw [urn_real_event_of_card _ (n := 6) (by decide)]
    norm_num
  all_goals
    rw [urn_real_event_of_card _ (n := 18) (by decide)]
    norm_num

private theorem urn_word_card_formula (a b c : Bool) :
    urnRanksLaw.real (urnColorWord a b c) =
      (if a.toNat + b.toNat + c.toNat = 3 then 6 else
        if a.toNat + b.toNat + c.toNat = 2 then 12 else
        if a.toNat + b.toNat + c.toNat = 1 then 6 else 0) / 60 := by
  change urnRanksLaw.real {w | (urnRed w.1 = a ∧ urnRed (urnSecondBall w) = b) ∧
    urnRed (urnThirdBall w) = c} = _
  cases a <;> cases b <;> cases c
  all_goals
    first
    | rw [urn_real_event_of_card _ (n := 0) (by decide)]; norm_num [Bool.toNat]
    | rw [urn_real_event_of_card _ (n := 6) (by decide)]; norm_num [Bool.toNat]
    | rw [urn_real_event_of_card _ (n := 12) (by decide)]; norm_num [Bool.toNat]

/-- The actual color transition probabilities are the remaining color counts
divided by four and three, respectively. -/
theorem urn_color_transitions (a b c : Bool) :
    (urnRanksLaw[|urnColorFirst a]).real (urnColorSecond b) =
      ((if b then 3 else 2) - (if a = b then 1 else 0)) / 4 ∧
    (urnRanksLaw[|urnColorFirst a ∩ urnColorSecond b]).real (urnColorThird c) =
      ((if c then 3 else 2) - (if a = c then 1 else 0) - (if b = c then 1 else 0)) / 3 := by
  rw [urn_cond_ratio, urn_cond_ratio, ← urnColorWord, urn_first_color_mass,
    urn_first_two_color_mass, urn_word_card_formula]
  cases a <;> cases b <;> cases c <;> norm_num [Bool.toNat]

/-- The three color events satisfy the multiplication formula with positive prefixes. -/
theorem urn_color_multiplication (a b c : Bool) :
    urnRanksLaw.real (urnColorWord a b c) =
      urnRanksLaw.real (urnColorFirst a) * (urnRanksLaw[|urnColorFirst a]).real (urnColorSecond b) *
        (urnRanksLaw[|urnColorFirst a ∩ urnColorSecond b]).real (urnColorThird c) := by
  let A := urnColorFirst a
  let B := urnColorSecond b
  let C := urnColorThird c
  let E : ℕ → Set UrnRanks := fun j ↦ match j with | 0 => A | 1 => B | _ => C
  have h0 : (⋂ i < 0, E i) = univ := by simp
  have h1 : (⋂ i < 1, E i) = A := by
    change (⋂ i < 0 + 1, E i) = A
    rw [Set.biInter_lt_succ, h0, univ_inter]
  have h2 : (⋂ i < 2, E i) = A ∩ B := by
    change (⋂ i < 1 + 1, E i) = _
    rw [Set.biInter_lt_succ, h1]
  have h3 : (⋂ i < 3, E i) = (A ∩ B) ∩ C := by
    change (⋂ i < 2 + 1, E i) = _
    rw [Set.biInter_lt_succ, h2]
  have hPos : ∀ j < 3, 0 < urnRanksLaw.real (⋂ i < j, E i) := by
    intro j hj
    interval_cases j
    · rw [h0,probReal_univ]
      norm_num
    · rw [h1, show A = urnColorFirst a from rfl, urn_first_color_mass]
      cases a <;> norm_num
    · rw [h2, show A ∩ B = urnColorFirst a ∩ urnColorSecond b from rfl, urn_first_two_color_mass]
      cases a <;> cases b <;> norm_num
  have h := measure_real_prefix_inter_eq_prod_cond urnRanksLaw E
    (fun _ ↦ MeasurableSet.of_discrete) 3 hPos
  let F (j : ℕ) := (urnRanksLaw[|⋂ i < j, E i]).real (E j)
  change urnRanksLaw.real (⋂ i < 3, E i) = ∏ j ∈ Finset.range 3, F j at h
  rw [h3, Finset.prod_range_succ F 2, Finset.prod_range_succ F 1, Finset.prod_range_succ F 0,
    Finset.prod_range_zero, one_mul] at h
  simpa only [F, h0, h1, h2, cond_univ] using h

/-- The four histories used by the solution, computed by the multiplication formula. -/
theorem urn_requested_histories :
    urnRanksLaw.real (urnColorWord true true true) = 1/10 ∧
    urnRanksLaw.real (urnColorWord true false true) = 1/5 ∧
    urnRanksLaw.real (urnColorWord true true false) = 1/5 ∧
    urnRanksLaw.real (urnColorWord false true true) = 1/5 := by
  have hSecond (a b : Bool) := (urn_color_transitions a b false).1
  simp only [urn_color_multiplication, urn_first_color_mass, hSecond, (urn_color_transitions _ _ _).2]
  norm_num

def urnExactlyTwoRed : Set UrnRanks :=
  {w | (urnRed w.1).toNat + (urnRed (urnSecondBall w)).toNat +
    (urnRed (urnThirdBall w)).toNat = 2}

/-- The two-red event is the union of the three possible color histories. -/
theorem urn_exactlyTwoRed_eq :
    urnExactlyTwoRed = (urnColorWord true true false ∪ urnColorWord true false true) ∪
      urnColorWord false true true := by
  ext w
  cases hA : urnRed w.1 <;> cases hB : urnRed (urnSecondBall w) <;> cases hC : urnRed (urnThirdBall w) <;>
    simp [urnExactlyTwoRed, urnColorWord, urnColorFirst, urnColorSecond, urnColorThird, hA, hB, hC,
      Bool.toNat]

/-- Distinct color histories of the same three draws are disjoint. -/
theorem urn_words_disjoint (a b c a' b' c' : Bool) (h : (a,b,c) ≠ (a',b',c')) :
    Disjoint (urnColorWord a b c) (urnColorWord a' b' c') := by
  rw [Set.disjoint_left]
  intro w hw hw'
  simp only [urnColorWord, urnColorFirst, urnColorSecond, urnColorThird, mem_inter_iff,
    mem_setOf_eq] at hw hw'
  exact h (Prod.ext (hw.1.1.symm.trans hw'.1.1)
    (Prod.ext (hw.1.2.symm.trans hw'.1.2) (hw.2.symm.trans hw'.2)))

/-- Conditioning on exactly two red balls gives probability one third for blue in the middle. -/
theorem urn_middle_blue_given_two_red :
    urnRanksLaw.real urnExactlyTwoRed = 3 / 5 ∧ 0 < urnRanksLaw.real urnExactlyTwoRed ∧
      (urnRanksLaw[|urnExactlyTwoRed]).real (urnColorSecond false) = 1 / 3 := by
  have hPair := urn_words_disjoint true true false true false true (by decide)
  have hUnion := disjoint_union_left.mpr
    ⟨urn_words_disjoint true true false false true true (by decide),
      urn_words_disjoint true false true false true true (by decide)⟩
  have hMass : urnRanksLaw.real urnExactlyTwoRed = 3 / 5 := by
    rw [urn_exactlyTwoRed_eq, measureReal_union hUnion MeasurableSet.of_discrete,
      measureReal_union hPair MeasurableSet.of_discrete, urn_requested_histories.2.1,
      urn_requested_histories.2.2.1, urn_requested_histories.2.2.2]
    norm_num
  have hInt : urnExactlyTwoRed ∩ urnColorSecond false = urnColorWord true false true := by
    ext w
    cases hA : urnRed w.1 <;> cases hB : urnRed (urnSecondBall w) <;>
      cases hC : urnRed (urnThirdBall w) <;>
        simp [urnExactlyTwoRed, urnColorWord, urnColorFirst, urnColorSecond, urnColorThird, hA, hB, hC,
          Bool.toNat]
  refine ⟨hMass,?_,?_⟩
  · rw [hMass]
    norm_num
  · rw [urn_cond_ratio, hInt, hMass, urn_requested_histories.2.1]
    norm_num

end MathLibrary.Probability
