import MathLibrary.StochasticProcesses.FirstStep

/-!
# Finite absorption examples

The two-endpoint chain has a single transient candidate, so a delayed exit has only one possible
history. Its endpoint probabilities and mean also solve the actual first-step equations.
-/

open Filter Finset MeasureTheory
open scoped BigOperators ENat ENNReal Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

/-- The middle cell moves right with probability `p`, left with `q`, and holds with `r`. -/
noncomputable def threeCell (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; q, r, p; 0, 0, 1]

/-- The outside cells are the designated outlets. -/
def threeCellOutlets : Set (Fin 3) := {i | i = 0 ∨ i = 2}

private theorem not_mem_threeCellOutlets_iff (i : Fin 3) : i ∉ threeCellOutlets ↔ i = 1 := by
  change ¬ (i = 0 ∨ i = 2) ↔ i = 1
  fin_cases i <;> decide

private theorem threeCell_self_loop (p q r : ℝ) (i : Fin 3) (hi : i ∈ threeCellOutlets) :
    threeCell p q r i i = 1 := by
  rcases hi with rfl | rfl
  · rfl
  · rfl

theorem threeCell_stochastic {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : p + q + r = 1) : threeCell p q r ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [threeCell, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, hp, hq, hr]
  · intro i
    fin_cases i
    · norm_num [threeCell, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · norm_num [threeCell, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
      linarith
    · norm_num [threeCell, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeCell_isAbsorbingSet {p q r : ℝ} (hs : p + q + r = 1) (hr : r < 1) :
    IsAbsorbingSet (threeCell p q r) threeCellOutlets := by
  refine ⟨⟨0, Or.inl rfl⟩, threeCell_self_loop p q r, ?_⟩
  intro i hi
  rw [not_mem_threeCellOutlets_iff] at hi
  subst i
  have hpos : 0 < p ∨ 0 < q := by
    by_cases hp : 0 < p
    · exact Or.inl hp
    · exact Or.inr (by linarith)
  rcases hpos with hp | hq
  · exact ⟨1, Nat.one_pos, 2, Or.inr rfl, 2, hp, rfl⟩
  · exact ⟨1, Nat.one_pos, 0, Or.inl rfl, 0, hq, rfl⟩

section Paths

variable {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → Fin 3} {p q r : ℝ}

/-- The middle-cell history up to and including the final step to the outlet. -/
def middleUntilLast (n : ℕ) (j : Fin 3) : Fin (n + 2) → Fin 3 :=
  Fin.lastCases j (fun _ => 1)

/-- A first hit at the indicated finite time and outlet. -/
def threeCellExitAt (X : ℕ → Ω → Fin 3) (n : ℕ) (j : Fin 3) : Set Ω :=
  {ω | hittingAfter X threeCellOutlets 0 ω = (n : WithTop ℕ) ∧ X n ω = j}

omit [MeasurableSpace Ω] in
private theorem threeCell_tail_event (X : ℕ → Ω → Fin 3) (n : ℕ) :
    {ω | (n : WithTop ℕ) < hittingAfter X threeCellOutlets 0 ω} =
      historyEvent X (fun _ : Fin (n + 1) => 1) := by
  ext ω
  change (n : WithTop ℕ) < hittingAfter X threeCellOutlets 0 ω ↔
    history X n ω = fun _ => 1
  constructor
  · intro hn
    funext k
    have hk : (k.val : WithTop ℕ) < hittingAfter X threeCellOutlets 0 ω :=
      (WithTop.coe_le_coe.mpr (Nat.le_of_lt_succ k.isLt)).trans_lt hn
    exact (not_mem_threeCellOutlets_iff (X k ω)).mp (notMem_of_lt_hittingAfter hk (Nat.zero_le _))
  · intro hm
    rw [← not_le]
    intro ht
    obtain ⟨k, hk, ha⟩ := hittingAfter_le_iff.mp ht
    have he : X k ω = 1 := congrFun hm ⟨k, Nat.lt_succ_of_le hk.2⟩
    exact ((not_mem_threeCellOutlets_iff (X k ω)).mpr he) ha

omit [MeasurableSpace Ω] in
private theorem threeCell_joint_event (X : ℕ → Ω → Fin 3) (n : ℕ) (j : Fin 3)
    (hj : j ∈ threeCellOutlets) :
    threeCellExitAt X (n + 1) j = historyEvent X (middleUntilLast n j) := by
  ext ω
  change (hittingAfter X threeCellOutlets 0 ω = ↑(n + 1) ∧ X (n + 1) ω = j) ↔
    history X (n + 1) ω = middleUntilLast n j
  constructor
  · rintro ⟨ht, he⟩
    funext k
    induction k using Fin.lastCases with
    | last => simpa only [history, Fin.val_last, middleUntilLast, Fin.lastCases_last] using he
    | cast k =>
      have hk : (k.val : WithTop ℕ) < hittingAfter X threeCellOutlets 0 ω :=
        ht.symm ▸ WithTop.coe_lt_coe.mpr k.isLt
      simpa only [history, Fin.val_castSucc, middleUntilLast, Fin.lastCases_castSucc] using
        (not_mem_threeCellOutlets_iff (X k ω)).mp (notMem_of_lt_hittingAfter hk (Nat.zero_le _))
  · intro h
    have he : X (n + 1) ω = j := by
      simpa only [history, Fin.val_last, middleUntilLast, Fin.lastCases_last] using
        congrFun h (Fin.last (n + 1))
    have hA : X (n + 1) ω ∈ threeCellOutlets := he.symm ▸ hj
    refine ⟨le_antisymm (hittingAfter_le_of_mem (Nat.zero_le _) hA) (not_lt.mp ?_), he⟩
    intro ht
    obtain ⟨k, hk, ha⟩ := hittingAfter_lt_iff.mp ht
    have he' : X k ω = 1 := by
      simpa only [history, Fin.val_castSucc, middleUntilLast, Fin.lastCases_castSucc] using
        congrFun h ((⟨k, hk.2⟩ : Fin (n + 1)).castSucc)
    exact ((not_mem_threeCellOutlets_iff (X k ω)).mpr he') ha

/-- At each time the surviving mass from the middle is exactly `r^n`. -/
theorem threeCell_tail (h : IsFiniteHomogeneousMarkov μ X (threeCell p q r))
    (hstart : marginal μ X 0 = pointMass 1) (n : ℕ) :
    μ.real {ω | (n : WithTop ℕ) < hittingAfter X threeCellOutlets 0 ω} = r ^ n := by
  rw [threeCell_tail_event, h.path_probability n, hstart]
  simp [pointMass, threeCell]

/-- A first exit at step `n+1` through outlet `j` consists of `n` holds and one move. -/
theorem threeCell_joint (h : IsFiniteHomogeneousMarkov μ X (threeCell p q r))
    (hstart : marginal μ X 0 = pointMass 1) (n : ℕ) (j : Fin 3) (hj : j ∈ threeCellOutlets) :
    μ.real (threeCellExitAt X (n + 1) j) = r ^ n * threeCell p q r 1 j := by
  have h0 : middleUntilLast n j 0 = 1 := by
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl]
    simp only [middleUntilLast, Fin.lastCases_castSucc]
  rw [threeCell_joint_event X n j hj, h.path_probability, hstart, h0, Fin.prod_univ_castSucc]
  simp only [middleUntilLast, Fin.succ_castSucc, Fin.succ_last, Fin.lastCases_castSucc,
    Fin.lastCases_last, pointMass, if_true, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- For a middle-cell start, the distribution of the finite positive absorption time sums the
two exit routes. -/
theorem threeCell_exit_time (h : IsFiniteHomogeneousMarkov μ X (threeCell p q r))
    (hstart : marginal μ X 0 = pointMass 1) (n : ℕ) :
    μ.real {ω | hittingAfter X threeCellOutlets 0 ω = ↑(n + 1)} = (p + q) * r ^ n := by
  letI := h.probability
  have he : {ω | hittingAfter X threeCellOutlets 0 ω = ↑(n + 1)} =
      threeCellExitAt X (n + 1) 0 ∪ threeCellExitAt X (n + 1) 2 := by
    ext ω
    change hittingAfter X threeCellOutlets 0 ω = ↑(n + 1) ↔
      (hittingAfter X threeCellOutlets 0 ω = ↑(n + 1) ∧ X (n + 1) ω = 0) ∨
      (hittingAfter X threeCellOutlets 0 ω = ↑(n + 1) ∧ X (n + 1) ω = 2)
    constructor
    · intro ht
      have hne : hittingAfter X threeCellOutlets 0 ω ≠ ⊤ := ht.symm ▸ WithTop.coe_ne_top
      have ha := hittingAfter_mem_set_of_ne_top hne
      rw [ht] at ha
      have ha' : X (n + 1) ω ∈ threeCellOutlets := by simpa using ha
      rcases ha' with he | he
      · exact Or.inl ⟨ht, he⟩
      · exact Or.inr ⟨ht, he⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hd : Disjoint (threeCellExitAt X (n + 1) 0) (threeCellExitAt X (n + 1) 2) :=
    Set.disjoint_left.mpr fun _ h0 h2 => (by decide : (0 : Fin 3) ≠ 2) (h0.2.symm.trans h2.2)
  have hm : MeasurableSet (threeCellExitAt X (n + 1) 2) := by
    rw [threeCell_joint_event X n 2 (Or.inr rfl)]
    exact (measurable_pi_lambda (history X (n + 1)) (fun k => h.measurable_state k))
      (measurableSet_singleton (middleUntilLast n 2))
  rw [he, measureReal_union hd hm, threeCell_joint h hstart n 0 (Or.inl rfl),
    threeCell_joint h hstart n 2 (Or.inr rfl)]
  change r ^ n * q + r ^ n * p = _
  ring

private theorem threeCell_ae_start (h : IsFiniteHomogeneousMarkov μ X (threeCell p q r))
    (i : Fin 3) (hi : marginal μ X 0 = pointMass i) : ∀ᵐ ω ∂μ, X 0 ω = i := by
  letI := h.probability
  have hm : MeasurableSet (stateEvent X 0 i) := h.measurable_state 0 (measurableSet_singleton i)
  have hmass : μ.real (stateEvent X 0 i) = 1 := by
    change marginal μ X 0 i = 1
    simp [hi, pointMass]
  apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr
  rw [measure_univ, ← ofReal_measureReal (measure_ne_top μ (stateEvent X 0 i)), hmass, ENNReal.ofReal_one]

/-- A point start at an outlet gives zero waiting time and that same outlet almost surely. -/
theorem threeCell_endpoint_zero (h : IsFiniteHomogeneousMarkov μ X (threeCell p q r))
    (i : Fin 3) (hi : i ∈ threeCellOutlets) (hstart : marginal μ X 0 = pointMass i) :
    ∀ᵐ ω ∂μ, hittingAfter X threeCellOutlets 0 ω = ((0 : ℕ) : WithTop ℕ) ∧ X 0 ω = i := by
  filter_upwards [threeCell_ae_start h i hstart] with ω hω
  exact ⟨le_antisymm (hittingAfter_le_of_mem le_rfl (hω.symm ▸ hi)) bot_le, hω⟩

/-- Holding forever in the middle means the designated outlets are never hit. -/
theorem threeCell_stuck (h : IsFiniteHomogeneousMarkov μ X (threeCell p q 1))
    (hstart : marginal μ X 0 = pointMass 1) : ∀ᵐ ω ∂μ, hittingAfter X threeCellOutlets 0 ω = ⊤ := by
  filter_upwards [threeCell_ae_start h 1 hstart, h.ae_stays_at_absorbing_state] with ω hw hpersist
  apply hittingAfter_eq_top_iff.mpr
  intro n _
  exact (not_mem_threeCellOutlets_iff (X n ω)).mpr
    (hpersist 1 (by rfl) 0 n (Nat.zero_le _) hw)

theorem threeCell_stuck_outlet_probability (h : IsFiniteHomogeneousMarkov μ X (threeCell p q 1))
    (hstart : marginal μ X 0 = pointMass 1) (B : Set (Fin 3)) :
    μ.real (firstHitIn X threeCellOutlets B) = 0 := by
  have he : firstHitIn X threeCellOutlets B =ᵐ[μ] (∅ : Set Ω) := by
    filter_upwards [threeCell_stuck h hstart] with ω hω
    apply propext
    change (∃ n : ℕ, hittingAfter X threeCellOutlets 0 ω = ↑n ∧ X n ω ∈ B) ↔ False
    simp [hω]
  simpa using measureReal_congr he

theorem threeCell_no_hold (h : IsFiniteHomogeneousMarkov μ X (threeCell p q 0))
    (hstart : marginal μ X 0 = pointMass 1) (hs : p + q = 1) :
    μ.real {ω | hittingAfter X threeCellOutlets 0 ω = (1 : WithTop ℕ)} = 1 := by
  simpa [hs] using threeCell_exit_time h hstart 0

end Paths

section PointStarts

variable {Space : Fin 3 → Type*} [∀ i : Fin 3, MeasurableSpace (Space i)]
variable {laws : ∀ i, Measure (Space i)} {chains : ∀ i, ℕ → Space i → Fin 3}
variable {p q r : ℝ}

private theorem threeCell_middle_update (p q r : ℝ) (f : Fin 3 → ℝ) :
    (threeCell p q r *ᵥ f) 1 = q * f 0 + r * f 1 + p * f 2 := by
  norm_num [threeCell, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The three starting points' probabilities of absorption in any designated subset of the two
outlets. Taking singleton subsets gives the left and right exit probabilities. -/
theorem threeCell_outlet_probabilities (hs : p + q + r = 1) (hr : r < 1)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) (threeCell p q r))
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i)
    (B : Set (Fin 3)) (hB : B ⊆ threeCellOutlets) :
    outletProbability laws chains threeCellOutlets B =
      ![B.indicator 1 0, (q * B.indicator 1 0 + p * B.indicator 1 2) / (p + q), B.indicator 1 2] := by
  let H := outletProbability laws chains threeCellOutlets B
  obtain ⟨hbound, hstep⟩ := outlet_first_step laws chains (threeCell_self_loop p q r) hB h hstart
  have h0 : H 0 = B.indicator 1 0 := hbound 0 (Or.inl rfl)
  have h2 : H 2 = B.indicator 1 2 := hbound 2 (Or.inr rfl)
  have hc : H 1 = q * B.indicator 1 0 + r * H 1 + p * B.indicator 1 2 := by
    have he : H 1 = (threeCell p q r *ᵥ H) 1 := hstep 1 ((not_mem_threeCellOutlets_iff 1).mpr rfl)
    simpa only [threeCell_middle_update, h0, h2] using he
  have h1 : H 1 = (q * B.indicator 1 0 + p * B.indicator 1 2) / (p + q) := by
    have hpos : 0 < p + q := by linarith
    apply (eq_div_iff hpos.ne').mpr
    rw [show p + q = 1 - r by linarith]
    linear_combination hc
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem threeCell_left_and_right (hs : p + q + r = 1) (hr : r < 1)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) (threeCell p q r))
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    outletProbability laws chains threeCellOutlets {0} = ![1, q / (p + q), 0] ∧
      outletProbability laws chains threeCellOutlets {2} = ![0, p / (p + q), 1] := by
  constructor
  · have hB : ({0} : Set (Fin 3)) ⊆ threeCellOutlets := Set.singleton_subset_iff.mpr (Or.inl rfl)
    simpa [Set.indicator] using threeCell_outlet_probabilities hs hr h hstart {0} hB
  · have hB : ({2} : Set (Fin 3)) ⊆ threeCellOutlets := Set.singleton_subset_iff.mpr (Or.inr rfl)
    simpa [Set.indicator] using threeCell_outlet_probabilities hs hr h hstart {2} hB

/-- Absorption occurs eventually for `r < 1`, and the three actual mean waits are the
boundary value zero and the middle-cell mean `1/(p+q)`. -/
theorem threeCell_mean (hp : 0 ≤ p) (hq : 0 ≤ q) (hr₀ : 0 ≤ r) (hs : p + q + r = 1) (hr : r < 1)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) (threeCell p q r))
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    (∀ i, ∀ᵐ ω ∂laws i, hittingAfter (chains i) threeCellOutlets 0 ω ≠ ⊤) ∧
      meanFirstHit laws chains threeCellOutlets = ![0, 1 / (p + q), 0] := by
  let M := meanFirstHit laws chains threeCellOutlets
  have hP := threeCell_stochastic hp hq hr₀ hs
  have hA := threeCell_isAbsorbingSet hs hr
  obtain ⟨_, hbound, hstep⟩ := mean_first_step laws chains hP hA h hstart
  have h0 : M 0 = 0 := hbound 0 (Or.inl rfl)
  have h2 : M 2 = 0 := hbound 2 (Or.inr rfl)
  have hc : M 1 = 1 + r * M 1 := by
    have he : M 1 = 1 + (threeCell p q r *ᵥ M) 1 := hstep 1 ((not_mem_threeCellOutlets_iff 1).mpr rfl)
    simpa only [threeCell_middle_update, h0, h2, mul_zero, zero_add, add_zero] using he
  have h1 : M 1 = 1 / (p + q) := by
    have hpos : 0 < p + q := by linarith
    apply (eq_div_iff hpos.ne').mpr
    rw [show p + q = 1 - r by linarith]
    linear_combination hc
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, hactual⟩ := finite_absorption_geometric (Ω := Space i) hP hA
    exact (hactual i (laws i) (chains i) (h i) (hstart i)).2.2.1
  · funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- With two equally likely exits, each of probability one quarter per step, the mean wait is two. -/
theorem threeCell_quarter_steps
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) (threeCell (1/4) (1/4) (1/2)))
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    outletProbability laws chains threeCellOutlets {0} 1 = 1/2 ∧
      outletProbability laws chains threeCellOutlets {2} 1 = 1/2 ∧
      meanFirstHit laws chains threeCellOutlets 1 = 2 := by
  obtain ⟨hl, hr⟩ := threeCell_left_and_right (by norm_num) (by norm_num) h hstart
  obtain ⟨_, hm⟩ := threeCell_mean (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h hstart
  rw [hl, hr, hm]
  norm_num

end PointStarts

section FourCells

/-- The four-state chain in which state 2 first moves deterministically to state 1. -/
noncomputable def fourCell : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 1/2, 0, 1/3, 1/6; 0, 1, 0, 0; 0, 0, 0, 1]

def fourCellOutlets : Set (Fin 4) := {i | i = 0 ∨ i = 3}

theorem fourCell_stochastic : fourCell ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fourCell, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;> norm_num [fourCell, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem fourCell_isAbsorbingSet : IsAbsorbingSet fourCell fourCellOutlets := by
  refine ⟨⟨0, Or.inl rfl⟩, ?_, ?_⟩
  · rintro _ (rfl | rfl) <;> rfl
  · intro i hi
    fin_cases i
    · exact (hi (Or.inl rfl)).elim
    · exact ⟨1, Nat.one_pos, 0, Or.inl rfl, 0, by norm_num [fourCell], rfl⟩
    · exact ⟨2, by decide, 0, Or.inl rfl, 1, by norm_num [fourCell, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail], 0, by norm_num [fourCell], rfl⟩
    · exact (hi (Or.inr rfl)).elim

private theorem fourCell_update_one (f : Fin 4 → ℝ) :
    (fourCell *ᵥ f) 1 = (1/2) * f 0 + (1/3) * f 2 + (1/6) * f 3 := by
  norm_num [fourCell, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem fourCell_update_two (f : Fin 4 → ℝ) : (fourCell *ᵥ f) 2 = f 1 := by
  norm_num [fourCell, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem fourCell_survival_calculations :
    survivalMass fourCell fourCellOutlets 1 = ![0, 1/3, 1, 0] ∧
      survivalMass fourCell fourCellOutlets 2 = ![0, 1/3, 1/3, 0] := by
  classical
  have he : (fun i : Fin 4 => if i ∈ fourCellOutlets then (0 : ℝ) else 1) = ![0, 1, 1, 0] := by
    funext i
    fin_cases i
    · exact if_pos (show (0 : Fin 4) ∈ fourCellOutlets from Or.inl rfl)
    · exact if_neg (show (1 : Fin 4) ∉ fourCellOutlets from fun h => by
        rcases h with h | h <;> contradiction)
    · exact if_neg (show (2 : Fin 4) ∉ fourCellOutlets from fun h => by
        rcases h with h | h <;> contradiction)
    · exact if_pos (show (3 : Fin 4) ∈ fourCellOutlets from Or.inr rfl)
  have hone : fourCell *ᵥ ![0, 1, 1, 0] = ![0, 1/3, 1, 0] := by
    funext i
    fin_cases i <;> norm_num [fourCell, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  constructor
  · change fourCell ^ 1 *ᵥ (fun i => if i ∈ fourCellOutlets then (0 : ℝ) else 1) = _
    rwa [pow_one, he]
  · change fourCell ^ 2 *ᵥ (fun i => if i ∈ fourCellOutlets then (0 : ℝ) else 1) = _
    rw [pow_two, he, ← Matrix.mulVec_mulVec, hone]
    funext i
    fin_cases i <;> norm_num [fourCell, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

variable {Space : Fin 4 → Type*} [∀ i : Fin 4, MeasurableSpace (Space i)]
variable (laws : ∀ i, Measure (Space i)) (chains : ∀ i, ℕ → Space i → Fin 4)

/-- The probability of reaching either designated outlet by the given time. -/
noncomputable def fourCellHitBy (n : ℕ) (i : Fin 4) : ℝ :=
  (laws i).real {ω | hittingAfter (chains i) fourCellOutlets 0 ω ≤ (n : WithTop ℕ)}

variable (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) fourCell)
  (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i)

include h hstart

private theorem fourCell_hitBy_eq (n : ℕ) (i : Fin 4) :
    fourCellHitBy laws chains n i = 1 - survivalMass fourCell fourCellOutlets n i := by
  letI := (h i).probability
  let τ := hittingAfter (chains i) fourCellOutlets 0
  let E : Set (Space i) := {ω | τ ω ≤ (n : WithTop ℕ)}
  have he : E = ⋃ k : Set.Icc (0 : ℕ) n, chains i k ⁻¹' fourCellOutlets := by
    ext ω
    simp only [E, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, SetCoe.exists, exists_prop]
    exact hittingAfter_le_iff
  have hmeas : MeasurableSet E := by
    rw [he]
    exact MeasurableSet.iUnion fun k : Set.Icc (0 : ℕ) n =>
      (h i).measurable_state k.val (Set.to_countable fourCellOutlets).measurableSet
  have hcompl : Eᶜ = {ω | (n : WithTop ℕ) < τ ω} := by ext; simp [E]
  have hmass := measureReal_add_measureReal_compl (μ := laws i) hmeas
  rw [probReal_univ, hcompl] at hmass
  have htail : (laws i).real {ω | (n : WithTop ℕ) < τ ω} = survivalMass fourCell fourCellOutlets n i :=
    (h i).hitting_tail_eq_survivalMass fourCell_isAbsorbingSet i (hstart i) n
  rw [htail] at hmass
  change (laws i).real E = _
  linarith

/-- The exact first and second horizon probabilities from all four starts. -/
theorem fourCell_first_two_horizons :
    fourCellHitBy laws chains 1 = ![1, 2/3, 0, 1] ∧
      fourCellHitBy laws chains 2 = ![1, 2/3, 2/3, 1] := by
  constructor <;> funext i <;> rw [fourCell_hitBy_eq laws chains h hstart]
  · rw [fourCell_survival_calculations.1]
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · rw [fourCell_survival_calculations.2]
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- The minimal positive block permitting a positive uniform lower bound is two, and the
largest lower bound at that block is two thirds. -/
theorem fourCell_optimal_block :
    (∀ i, 2 / 3 ≤ fourCellHitBy laws chains 2 i) ∧
      (∀ M : ℕ, 0 < M → ∀ ε : ℝ, 0 < ε → (∀ i, ε ≤ fourCellHitBy laws chains M i) → 2 ≤ M) ∧
      ∀ ε : ℝ, (∀ i, ε ≤ fourCellHitBy laws chains 2 i) → ε ≤ 2 / 3 := by
  obtain ⟨hone, htwo⟩ := fourCell_first_two_horizons laws chains h hstart
  refine ⟨fun i => ?_, fun M hM ε hε hb => ?_, fun ε hb => ?_⟩
  · rw [htwo]
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · by_contra hf
    have hM1 : M = 1 := by omega
    have hbad := hb 2
    rw [hM1, hone] at hbad
    exact (not_le_of_gt hε) hbad
  · have h₁ := hb 1
    rwa [htwo] at h₁

/-- The right-outlet probabilities and the actual means, including equality in the block bound
for the start at state two. -/
theorem fourCell_outlet_and_means :
    outletProbability laws chains fourCellOutlets {3} = ![0, 1/4, 1/4, 1] ∧
      meanFirstHit laws chains fourCellOutlets = ![0, 2, 3, 0] ∧
      meanFirstHit laws chains fourCellOutlets 2 = 2 / (2 / 3) := by
  let H := outletProbability laws chains fourCellOutlets {3}
  let M := meanFirstHit laws chains fourCellOutlets
  have hs (a : Fin 4) (ha : a ∈ fourCellOutlets) : fourCell a a = 1 :=
    fourCell_isAbsorbingSet.self_loop a ha
  have hB : ({3} : Set (Fin 4)) ⊆ fourCellOutlets := Set.singleton_subset_iff.mpr (Or.inr rfl)
  obtain ⟨hH, hh⟩ := outlet_first_step laws chains hs hB h hstart
  obtain ⟨_, hM, hm⟩ := mean_first_step laws chains fourCell_stochastic fourCell_isAbsorbingSet h hstart
  have hH0 : H 0 = 0 := by simpa [H, Set.indicator] using hH 0 (Or.inl rfl)
  have hH3 : H 3 = 1 := by simpa [H, Set.indicator] using hH 3 (Or.inr rfl)
  have hM0 : M 0 = 0 := hM 0 (Or.inl rfl)
  have hM3 : M 3 = 0 := hM 3 (Or.inr rfl)
  have hi1 : (1 : Fin 4) ∉ fourCellOutlets := by change ¬ (1 = 0 ∨ (1 : Fin 4) = 3); decide
  have hi2 : (2 : Fin 4) ∉ fourCellOutlets := by change ¬ (2 = 0 ∨ (2 : Fin 4) = 3); decide
  have hH1' : H 1 = (fourCell *ᵥ H) 1 := hh 1 hi1
  have hH2' : H 2 = (fourCell *ᵥ H) 2 := hh 2 hi2
  rw [fourCell_update_one, hH0, hH3] at hH1'
  rw [fourCell_update_two] at hH2'
  have hH1 : H 1 = 1/4 := by linarith
  have hH2 : H 2 = 1/4 := by linarith
  have hM1' : M 1 = 1 + (fourCell *ᵥ M) 1 := hm 1 hi1
  have hM2' : M 2 = 1 + (fourCell *ᵥ M) 2 := hm 2 hi2
  rw [fourCell_update_one, hM0, hM3] at hM1'
  rw [fourCell_update_two] at hM2'
  have hM1 : M 1 = 2 := by linarith
  have hM2 : M 2 = 3 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · exact hH0
    · exact hH1
    · exact hH2
    · exact hH3
  · funext i
    fin_cases i
    · exact hM0
    · exact hM1
    · exact hM2
    · exact hM3
  · change M 2 = _
    norm_num [hM2]

end FourCells

end MathLibrary.StochasticProcesses
