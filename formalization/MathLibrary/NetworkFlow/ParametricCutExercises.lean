import MathLibrary.NetworkFlow.ParametricCutBranches
import MathLibrary.NetworkFlow.ParametricCutBreakpoints

/-! # The paired exercises on parametric cuts -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.ParametricBranches

/-- A two-entry capacity function tagged by the original two internal vertices.

Math Workspace anchor: h-be8d25fdc9c78aec -/
def two (a b : ℝ) (i : Fin 2) : ℝ := if i = 0 then a else b

private theorem two_zero (a b : ℝ) : two a b 0 = a := by simp [two]
private theorem two_one (a b : ℝ) : two a b 1 = b := by simp [two]

private theorem leastSide_two_eq (incoming outgoing : Fin 2 → ℝ) (S : Finset (Vertex (Fin 2)))
    (hs : source ∈ S) (ht : sink ∉ S)
    (first : internal 0 ∈ S ↔ outgoing 0 < incoming 0)
    (second : internal 1 ∈ S ↔ outgoing 1 < incoming 1) :
    leastSide incoming outgoing = S := by
  apply legalSides_ext (source_mem_leastSide incoming outgoing) (sink_not_mem_leastSide incoming outgoing) hs ht
  intro i
  rw [internal_mem_leastSide]
  fin_cases i
  · exact first.symm
  · exact second.symm

/-- Exercise 10.1: the four original arcs are evaluated at this parameter.

Math Workspace anchor: h-be8d25fdc9c78aec -/
def thresholdCap (x : ℝ) : Arc (Fin 2) → ℝ :=
  capacities (two (1 + x) (1 + 2 * x)) (two 3 (4 - x))

/-- The first interval includes the first tie, where the least source side omits both internal points.

Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem threshold_first (x : ℝ) (upper : x ≤ 1) :
    IsLeast {S | (network (Fin 2)).IsMinimumCut source sink (thresholdCap x) S} {source} ∧
      (network (Fin 2)).cut_capacity (thresholdCap x) {source} = 2 + 3 * x := by
  let inCap := two (1 + x) (1 + 2 * x)
  let outCap := two 3 (4 - x)
  have first : (1 + x : ℝ) ≤ 3 := by linarith only [upper]
  have second : (1 + 2 * x : ℝ) ≤ 4 - x := by linarith only [upper]
  have side : leastSide inCap outCap = {source} := by
    apply leastSide_two_eq inCap outCap {source} (by decide) (by decide)
    · simp [inCap, outCap, two_zero, source, internal, not_lt_of_ge first]
    · simp [inCap, outCap, two_one, source, internal, not_lt_of_ge second]
  refine ⟨by simpa only [thresholdCap, ← side] using leastSide_isLeast inCap outCap, ?_⟩
  change (network (Fin 2)).cut_capacity (capacities inCap outCap) {source} = _
  rw [← side, leastSide_capacity_eq, Fin.sum_univ_two]
  simp only [inCap, outCap, two_zero, two_one, min_eq_left first, min_eq_left second]
  ring

/-- Just the second vertex belongs to the least source side up to and including the second tie.

Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem threshold_middle (x : ℝ) (lower : 1 < x) (upper : x ≤ 2) :
    IsLeast {S | (network (Fin 2)).IsMinimumCut source sink (thresholdCap x) S}
      {source, internal 1} ∧
    (network (Fin 2)).cut_capacity (thresholdCap x) {source, internal 1} = 5 := by
  let inCap := two (1 + x) (1 + 2 * x)
  let outCap := two 3 (4 - x)
  have first : (1 + x : ℝ) ≤ 3 := by linarith only [upper]
  have second : (4 - x : ℝ) < 1 + 2 * x := by linarith only [lower]
  have side : leastSide inCap outCap = {source, internal 1} := by
    apply leastSide_two_eq inCap outCap {source, internal 1} (by decide) (by decide)
    · simp [inCap, outCap, two_zero, source, internal, not_lt_of_ge first]
    · simp [inCap, outCap, two_one, source, internal, second]
  refine ⟨by simpa only [thresholdCap, ← side] using leastSide_isLeast inCap outCap, ?_⟩
  change (network (Fin 2)).cut_capacity (capacities inCap outCap) {source, internal 1} = _
  rw [← side, leastSide_capacity_eq, Fin.sum_univ_two]
  simp only [inCap, outCap, two_zero, two_one, min_eq_left first, min_eq_right second.le]
  ring

/-- Both vertices enter strictly after the second threshold.

Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem threshold_last (x : ℝ) (lower : 2 < x) :
    IsLeast {S | (network (Fin 2)).IsMinimumCut source sink (thresholdCap x) S}
      {source, internal 0, internal 1} ∧
    (network (Fin 2)).cut_capacity (thresholdCap x) {source, internal 0, internal 1} = 7 - x := by
  let inCap := two (1 + x) (1 + 2 * x)
  let outCap := two 3 (4 - x)
  have first : (3 : ℝ) < 1 + x := by linarith only [lower]
  have second : (4 - x : ℝ) < 1 + 2 * x := by linarith only [lower]
  have side : leastSide inCap outCap = {source, internal 0, internal 1} := by
    apply leastSide_two_eq inCap outCap {source, internal 0, internal 1} (by decide) (by decide)
    · simp [inCap, outCap, two_zero, source, internal, first]
    · simp [inCap, outCap, two_one, source, internal, second]
  refine ⟨by simpa only [thresholdCap, ← side] using leastSide_isLeast inCap outCap, ?_⟩
  change (network (Fin 2)).cut_capacity (capacities inCap outCap) {source, internal 0, internal 1} = _
  rw [← side, leastSide_capacity_eq, Fin.sum_univ_two]
  simp only [inCap, outCap, two_zero, two_one, min_eq_right first.le, min_eq_right second.le]
  ring

/-- Math Workspace anchor: h-be8d25fdc9c78aec -/
theorem threshold_nonnegative {x : ℝ} (inside : x ∈ Set.Icc (0 : ℝ) 3) (e : Arc (Fin 2)) :
    0 ≤ thresholdCap x e := by
  have lower := inside.1
  have upper := inside.2
  rcases e with i | i
  · fin_cases i
    · change 0 ≤ 1 + x
      linarith only [lower]
    · change 0 ≤ 1 + 2 * x
      linarith only [lower]
  · fin_cases i
    · change (0 : ℝ) ≤ 3
      norm_num
    · change 0 ≤ 4 - x
      linarith only [upper]

/-- Exercise 10.2: the original incoming and outgoing slopes are reversed.

Math Workspace anchor: h-11f602c6b80ccfb9 -/
def reverseCap (x : ℝ) : Arc Unit → ℝ :=
  capacities (fun _ => 3 - x) (fun _ => 1 + x)

/-- Math Workspace anchor: h-11f602c6b80ccfb9 -/
theorem reverse_leastSide (x : ℝ) :
    IsLeast {S | (network Unit).IsMinimumCut source sink (reverseCap x) S}
      (if x < 1 then {source, internal ()} else {source}) := by
  let incoming : Unit → ℝ := fun _ => 3 - x
  let outgoing : Unit → ℝ := fun _ => 1 + x
  have side : leastSide incoming outgoing = (if x < 1 then {source, internal ()} else {source}) := by
    by_cases h : x < 1
    · rw [if_pos h]
      apply legalSides_ext (source_mem_leastSide incoming outgoing) (sink_not_mem_leastSide incoming outgoing)
        (by decide) (by decide)
      intro i
      cases i
      have chooses : (1 + x : ℝ) < 3 - x := by linarith only [h]
      rw [internal_mem_leastSide]
      simp [incoming, outgoing, chooses]
    · rw [if_neg h]
      apply legalSides_ext (source_mem_leastSide incoming outgoing) (sink_not_mem_leastSide incoming outgoing)
        (by decide) (by decide)
      intro i
      cases i
      have excludes : ¬ (1 + x : ℝ) < 3 - x := by linarith only [le_of_not_gt h]
      rw [internal_mem_leastSide]
      simp [incoming, outgoing, excludes, source, internal]
  change IsLeast {S | (network Unit).IsMinimumCut source sink (capacities incoming outgoing) S} _
  simpa only [← side] using leastSide_isLeast incoming outgoing

/-- Math Workspace anchor: h-11f602c6b80ccfb9 -/
theorem reverse_tie :
    (network Unit).IsMinimumCut source sink (reverseCap 1) {source, internal ()} ∧
    (network Unit).IsMinimumCut source sink (reverseCap 1) {source} := by
  have lower : ¬ (1 : ℝ) < 1 := lt_irrefl _
  have least := reverse_leastSide 1
  rw [if_neg lower] at least
  have first : source ∈ ({source, internal ()} : Finset (Vertex Unit)) := by decide
  have last : sink ∉ ({source, internal ()} : Finset (Vertex Unit)) := by decide
  refine ⟨⟨first, last, fun S hs ht => ?_⟩, least.1⟩
  have equal : (network Unit).cut_capacity (reverseCap 1) {source, internal ()} =
      (network Unit).cut_capacity (reverseCap 1) {source} := by
    unfold reverseCap
    rw [cut_capacity_eq _ _ first last, cut_capacity_eq _ _
      (show source ∈ ({source} : Finset (Vertex Unit)) by decide)
      (show sink ∉ ({source} : Finset (Vertex Unit)) by decide)]
    norm_num [Fintype.sum_unique, source, internal]
  rw [equal]
  exact least.1.2.2 S hs ht


/-- Math Workspace anchor: h-11f602c6b80ccfb9 -/
theorem reverse_unique_away_from_tie (x : ℝ) (away : x ≠ 1) (S : Finset (Vertex Unit)) :
    (network Unit).IsMinimumCut source sink (reverseCap x) S ↔
      S = (if x < 1 then {source, internal ()} else {source}) := by
  have h := reverse_leastSide x
  constructor
  · intro minCut
    have casesS : S = {source} ∨ S = {source, internal ()} := by
      by_cases inside : internal () ∈ S
      · right
        apply legalSides_ext minCut.1 minCut.2.1 (by decide) (by decide)
        rintro ⟨⟩
        exact iff_of_true inside (by decide)
      · left
        apply legalSides_ext minCut.1 minCut.2.1 (by decide) (by decide)
        rintro ⟨⟩
        exact iff_of_false inside (by decide)
    by_cases small : x < 1
    · rw [if_pos small] at h ⊢
      rcases casesS with rfl | rfl
      · have illegal : (internal () : Vertex Unit) ∈ ({source} : Finset (Vertex Unit)) :=
          h.2 minCut (by decide)
        exact (show internal () ∉ ({source} : Finset (Vertex Unit)) by decide).elim illegal
      · rfl
    · rw [if_neg small] at h ⊢
      rcases casesS with rfl | rfl
      · rfl
      · have bound := minCut.2.2 {source} (by decide) (by decide)
        unfold reverseCap at bound
        rw [cut_capacity_eq _ _ minCut.1 minCut.2.1, cut_capacity_eq _ _
          (show source ∈ ({source} : Finset (Vertex Unit)) by decide)
          (show sink ∉ ({source} : Finset (Vertex Unit)) by decide)] at bound
        simp [source, internal] at bound
        have large : 1 < x := lt_of_le_of_ne (le_of_not_gt small) away.symm
        exfalso
        linarith only [bound, large]
  · rintro rfl
    exact h.1

/-- Math Workspace anchor: h-11f602c6b80ccfb9 -/
theorem reverse_parametric_capacity (x : ℝ) :
    Network.parametricCapacity (capacities (fun _ : Unit => 3) (fun _ => 1))
      (capacities (fun _ => -1) (fun _ => 1)) 0 x = reverseCap x := by
  funext e
  cases e with
  | inl i => simp [Network.parametricCapacity, reverseCap, capacities, sub_eq_add_neg]
  | inr i => simp [Network.parametricCapacity, reverseCap, capacities]

/-- Math Workspace anchor: h-11f602c6b80ccfb9 -/
theorem reverse_slopes_violate_profile :
    ¬ (network Unit).TerminalSlopeProfile source sink
      (capacities (fun _ => -1) (fun _ => 1)) := by
  intro profile
  have bad := profile.source_nonneg (Sum.inl ()) (by
    simp [Network.sourceParametricArc, network, source, sink, internal])
  norm_num [capacities] at bad

/-- Math Workspace anchor: h-11f602c6b80ccfb9 -/
theorem reverse_nonnegative {x : ℝ} (inside : x ∈ Set.Icc (0 : ℝ) 3) (e : Arc Unit) :
    0 ≤ reverseCap x e := by
  have lower := inside.1
  have upper := inside.2
  cases e <;> simp only [reverseCap, capacities, Sum.elim_inl, Sum.elim_inr] <;>
    linarith only [lower, upper]

/-- Exercise 10.3: all four original capacities are one for every parameter.

Math Workspace anchor: h-6bd414c5595babd8 -/
def tiedCap (_x : ℝ) : Arc (Fin 2) → ℝ := capacities (fun _ => 1) (fun _ => 1)

/-- Math Workspace anchor: h-6bd414c5595babd8 -/
theorem tied_cut_value (x : ℝ) {S : Finset (Vertex (Fin 2))}
    (hs : source ∈ S) (ht : sink ∉ S) : (network (Fin 2)).cut_capacity (tiedCap x) S = 2 := by
  unfold tiedCap
  rw [cut_capacity_eq _ _ hs ht]
  simp [ite_self]

/-- Math Workspace anchor: h-6bd414c5595babd8 -/
theorem tied_all_minimum (x : ℝ) (S : Finset (Vertex (Fin 2))) :
    (network (Fin 2)).IsMinimumCut source sink (tiedCap x) S ↔
      S = {source} ∨ S = {source, internal 0} ∨ S = {source, internal 1} ∨
        S = {source, internal 0, internal 1} := by
  constructor
  · intro given
    by_cases a : internal (I := Fin 2) 0 ∈ S <;> by_cases b : internal (I := Fin 2) 1 ∈ S
    · right; right; right
      apply legalSides_ext given.1 given.2.1 (by decide) (by decide)
      intro i
      fin_cases i
      · exact iff_of_true a (by decide)
      · exact iff_of_true b (by decide)
    · right; left
      apply legalSides_ext given.1 given.2.1 (by decide) (by decide)
      intro i
      fin_cases i
      · exact iff_of_true a (by decide)
      · exact iff_of_false b (by decide)
    · right; right; left
      apply legalSides_ext given.1 given.2.1 (by decide) (by decide)
      intro i
      fin_cases i
      · exact iff_of_false a (by decide)
      · exact iff_of_true b (by decide)
    · left
      apply legalSides_ext given.1 given.2.1 (by decide) (by decide)
      intro i
      fin_cases i
      · exact iff_of_false a (by decide)
      · exact iff_of_false b (by decide)
  · intro listed
    have legal : source ∈ S ∧ sink ∉ S := by
      rcases listed with rfl | rfl | rfl | rfl <;> decide
    refine ⟨legal.1, legal.2, fun U hs ht => ?_⟩
    rw [tied_cut_value x legal.1 legal.2, tied_cut_value x hs ht]

/-- Math Workspace anchor: h-6bd414c5595babd8 -/
theorem tied_least_fixed (x : ℝ) :
    IsLeast {S | (network (Fin 2)).IsMinimumCut source sink (tiedCap x) S} {source} := by
  refine ⟨(tied_all_minimum x _).mpr (Or.inl rfl), ?_⟩
  intro S minimum
  exact Finset.singleton_subset_iff.mpr minimum.1

/-- Math Workspace anchor: h-6bd414c5595babd8 -/
theorem tied_incomparable (a b : ℝ) :
    (network (Fin 2)).IsMinimumCut source sink (tiedCap a) {source, internal 0} ∧
    (network (Fin 2)).IsMinimumCut source sink (tiedCap b) {source, internal 1} ∧
    ¬ ({source, internal 0} : Finset (Vertex (Fin 2))) ⊆ {source, internal 1} ∧
    ¬ ({source, internal 1} : Finset (Vertex (Fin 2))) ⊆ {source, internal 0} := by
  exact ⟨(tied_all_minimum a _).mpr (Or.inr (Or.inl rfl)),
    (tied_all_minimum b _).mpr (Or.inr (Or.inr (Or.inl rfl))), by decide, by decide⟩


/-- Exercise 10.4 has input capacity x on both branches and outputs 3 and 1.

Math Workspace anchor: h-b603fd04909e49da -/
def missedMiddle : TerminalParametricProblem (network (Fin 2)) where
  source := source
  sink := sink
  distinct := source_ne_sink
  origin := 0
  finish := 4
  ordered := by norm_num
  base := capacities (fun _ => 0) (two 3 1)
  slope := capacities (fun _ => 1) (fun _ => 0)
  profile := terminal_profile _ _ (fun _ => by norm_num) (fun _ => le_rfl)
  nonnegative := by
    intro x hx e
    have lower : 0 ≤ x := hx.1
    rcases e with i | i
    · change 0 ≤ 0 + (x - 0) * 1
      linarith only [lower]
    · fin_cases i
      · change 0 ≤ (3 : ℝ) + (x - 0) * 0
        simp
      · change 0 ≤ (1 : ℝ) + (x - 0) * 0
        simp

private theorem missedMiddle_current_cap (x : ℝ) :
    Network.parametricCapacity missedMiddle.base missedMiddle.slope missedMiddle.origin x =
      capacities (fun _ : Fin 2 => x) (two 3 1) := by
  funext e
  cases e <;> simp [missedMiddle, Network.parametricCapacity, capacities]

private theorem missedMiddle_least_eq (x : missedMiddle.Params) :
    missedMiddle.leastSide x = leastSide (fun _ : Fin 2 => (x : ℝ)) (two 3 1) := by
  have minimum := missedMiddle.leastSide_spec x
  rw [missedMiddle_current_cap] at minimum
  have branch := leastSide_isLeast (fun _ : Fin 2 => (x : ℝ)) (two 3 1)
  exact Finset.Subset.antisymm (minimum.2 branch.1) (branch.2 minimum.1)

private abbrev beforeSide : Finset (Vertex (Fin 2)) := {source}
private abbrev middleSide : Finset (Vertex (Fin 2)) := {source, internal 1}
private abbrev afterSide : Finset (Vertex (Fin 2)) := {source, internal 0, internal 1}

private abbrev atZero : missedMiddle.Params := ⟨0, by norm_num [missedMiddle]⟩
private abbrev atTwo : missedMiddle.Params := ⟨2, by norm_num [missedMiddle]⟩
private abbrev atFour : missedMiddle.Params := ⟨4, by norm_num [missedMiddle]⟩

private theorem missedMiddle_side_zero : missedMiddle.leastSide atZero = beforeSide := by
  rw [missedMiddle_least_eq]
  apply leastSide_two_eq _ _ _ (by decide) (by decide)
  · change internal (I := Fin 2) 0 ∈ beforeSide ↔ two 3 1 0 < (0 : ℝ)
    norm_num [source, internal, two_zero]
    decide
  · change internal (I := Fin 2) 1 ∈ beforeSide ↔ two 3 1 1 < (0 : ℝ)
    norm_num [source, internal, two_one]
    decide

private theorem missedMiddle_side_two : missedMiddle.leastSide atTwo = middleSide := by
  rw [missedMiddle_least_eq]
  apply leastSide_two_eq _ _ _ (by decide) (by decide)
  · change internal (I := Fin 2) 0 ∈ middleSide ↔ two 3 1 0 < (2 : ℝ)
    norm_num [source, internal, two_zero]
    decide
  · change internal (I := Fin 2) 1 ∈ middleSide ↔ two 3 1 1 < (2 : ℝ)
    norm_num [source, internal, two_one]

private theorem missedMiddle_side_four : missedMiddle.leastSide atFour = afterSide := by
  rw [missedMiddle_least_eq]
  apply leastSide_two_eq _ _ _ (by decide) (by decide)
  · change internal (I := Fin 2) 0 ∈ afterSide ↔ two 3 1 0 < (4 : ℝ)
    norm_num [source, internal, two_zero]
  · change internal (I := Fin 2) 1 ∈ afterSide ↔ two 3 1 1 < (4 : ℝ)
    norm_num [source, internal, two_one]

/-- The actual cut lines used by the exercise's three explored source sides.

Math Workspace anchor: h-b603fd04909e49da -/
theorem missedMiddle_cut_lines (x : ℝ) :
    missedMiddle.line beforeSide x = 2 * x ∧
    missedMiddle.line middleSide x = x + 1 ∧
    missedMiddle.line afterSide x = 4 := by
  have cutEq (S : Finset (Vertex (Fin 2))) (hs : source ∈ S) (ht : sink ∉ S) :
      missedMiddle.line S x = ∑ i, if internal i ∈ S then two 3 1 i else x := by
    rw [TerminalParametricProblem.line, Network.cutLine_eq_capacity, missedMiddle_current_cap]
    exact cut_capacity_eq _ _ hs ht
  constructor
  · rw [cutEq beforeSide (by decide) (by decide), Fin.sum_univ_two,
      if_neg (show internal 0 ∉ beforeSide by decide), if_neg (show internal 1 ∉ beforeSide by decide)]
    ring
  constructor
  · rw [cutEq middleSide (by decide) (by decide), Fin.sum_univ_two,
      if_neg (show internal 0 ∉ middleSide by decide), if_pos (show internal 1 ∈ middleSide by decide),
      two_one]
  · rw [cutEq afterSide (by decide) (by decide), Fin.sum_univ_two,
      if_pos (show internal 0 ∈ afterSide by decide), if_pos (show internal 1 ∈ afterSide by decide),
      two_zero, two_one]
    norm_num

/-- All three exact value intervals of Exercise 10.4.

Math Workspace anchor: h-b603fd04909e49da -/
theorem missedMiddle_value_formula (x : ℝ) :
    missedMiddle.value x = if x ≤ 1 then 2 * x else if x ≤ 3 then x + 1 else 4 := by
  change (network (Fin 2)).parametricMinimumValue source_ne_sink (capacities (fun _ => 0) (two 3 1))
    (capacities (fun _ => 1) (fun _ => 0)) 0 x = _
  rw [parametricMinimumValue_eq_sum_min, Fin.sum_univ_two]
  simp only [sub_zero, mul_one, zero_add, mul_zero, add_zero, two_zero, two_one]
  by_cases low : x ≤ 1
  · rw [if_pos low, min_eq_left (show x ≤ 3 by linarith only [low]), min_eq_left low]
    ring
  · by_cases high : x ≤ 3
    · rw [if_neg low, if_pos high, min_eq_left high, min_eq_right (le_of_not_ge low)]
    · rw [if_neg low, if_neg high, min_eq_right (le_of_not_ge high),
        min_eq_right (show 1 ≤ x by linarith only [le_of_not_ge high])]
      norm_num

private theorem missedMiddle_left_run (u : missedMiddle.Params) (hu : (u : ℝ) = 2)
    (order : atZero ≤ u) :
    ((missedMiddle.solveBreakpoints atZero u order).queries.map Subtype.val) = [1] := by
  have eq : u = atTwo := Subtype.ext hu
  subst u
  have distinct : missedMiddle.leastSide atZero ≠ missedMiddle.leastSide atTwo := by
    rw [missedMiddle_side_zero, missedMiddle_side_two]
    decide
  let query := missedMiddle.crossing order distinct
  have whereAt : (query.point : ℝ) = 1 := by
    have eq := query.lines
    rw [missedMiddle_side_zero, missedMiddle_side_two, (missedMiddle_cut_lines query.point).1,
      (missedMiddle_cut_lines query.point).2.1] at eq
    linarith only [eq]
  have hits : missedMiddle.value query.point = missedMiddle.line (missedMiddle.leastSide atZero) query.point := by
    rw [missedMiddle_side_zero, (missedMiddle_cut_lines query.point).1, missedMiddle_value_formula, whereAt]
    norm_num
  rw [TerminalParametricProblem.solveBreakpoints, dif_neg distinct, dif_pos hits]
  change [(query.point : ℝ)] = [1]
  rw [whereAt]

private theorem missedMiddle_right_run (u : missedMiddle.Params) (hu : (u : ℝ) = 2)
    (order : u ≤ atFour) :
    ((missedMiddle.solveBreakpoints u atFour order).queries.map Subtype.val) = [3] := by
  have eq : u = atTwo := Subtype.ext hu
  subst u
  have distinct : missedMiddle.leastSide atTwo ≠ missedMiddle.leastSide atFour := by
    rw [missedMiddle_side_two, missedMiddle_side_four]
    decide
  let query := missedMiddle.crossing order distinct
  have whereAt : (query.point : ℝ) = 3 := by
    have eq := query.lines
    rw [missedMiddle_side_two, missedMiddle_side_four, (missedMiddle_cut_lines query.point).2.1,
      (missedMiddle_cut_lines query.point).2.2] at eq
    linarith only [eq]
  have hits : missedMiddle.value query.point = missedMiddle.line (missedMiddle.leastSide atTwo) query.point := by
    rw [missedMiddle_side_two, (missedMiddle_cut_lines query.point).2.1,
      missedMiddle_value_formula, whereAt]
    norm_num
  rw [TerminalParametricProblem.solveBreakpoints, dif_neg distinct, dif_pos hits]
  change [(query.point : ℝ)] = [3]
  rw [whereAt]

/-- The actual recursive procedure queries 2, discovers the lower intermediate
line, and makes exactly the two additional queries 1 and 3.

Math Workspace anchor: h-b603fd04909e49da -/
theorem missedMiddle_query_trace (order : atZero ≤ atFour) :
    ((missedMiddle.solveBreakpoints atZero atFour order).queries.map Subtype.val) = [2, 1, 3] := by
  have distinct : missedMiddle.leastSide atZero ≠ missedMiddle.leastSide atFour := by
    rw [missedMiddle_side_zero, missedMiddle_side_four]
    decide
  let query := missedMiddle.crossing order distinct
  have whereAt : (query.point : ℝ) = 2 := by
    have eq := query.lines
    rw [missedMiddle_side_zero, missedMiddle_side_four, (missedMiddle_cut_lines query.point).1,
      (missedMiddle_cut_lines query.point).2.2] at eq
    linarith only [eq]
  have better : missedMiddle.value query.point < missedMiddle.line (missedMiddle.leastSide atZero) query.point := by
    rw [missedMiddle_side_zero, (missedMiddle_cut_lines query.point).1,
      missedMiddle_value_formula, whereAt]
    norm_num
  rw [TerminalParametricProblem.solveBreakpoints, dif_neg distinct, dif_neg better.ne]
  change ((query.point :: ((missedMiddle.solveBreakpoints atZero query.point query.lower).queries ++
      (missedMiddle.solveBreakpoints query.point atFour query.upper).queries)).map Subtype.val) = _
  rw [List.map_cons, List.map_append, whereAt, missedMiddle_left_run query.point whereAt query.lower,
    missedMiddle_right_run query.point whereAt query.upper]
  rfl


/-- Exercise 10.5: the output capacity of branch i is its one-based vertex index.

Math Workspace anchor: h-4b0c42af80672a1f -/
def staircaseOutput {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) + 1

/-- Math Workspace anchor: h-4b0c42af80672a1f -/
def staircase (n : ℕ) : TerminalParametricProblem (network (Fin n)) where
  source := source
  sink := sink
  distinct := source_ne_sink
  origin := 0
  finish := (n : ℝ) + 1
  ordered := by positivity
  base := capacities (fun _ => 0) staircaseOutput
  slope := capacities (fun _ => 1) (fun _ => 0)
  profile := terminal_profile _ _ (fun _ => by norm_num) (fun _ => le_rfl)
  nonnegative := by
    intro x hx e
    have lower : 0 ≤ x := hx.1
    rcases e with i | i
    · change 0 ≤ 0 + (x - 0) * 1
      linarith only [lower]
    · change 0 ≤ (i.val : ℝ) + 1 + (x - 0) * 0
      simp only [mul_zero, add_zero]
      positivity

/-- Math Workspace anchor: h-4b0c42af80672a1f -/
theorem staircase_internal_count (n : ℕ) : Fintype.card (Vertex (Fin n)) = n + 2 := by
  simp [Vertex, Fintype.card_sum, Nat.add_comm]

/-- Math Workspace anchor: h-4b0c42af80672a1f -/
theorem staircase_value_sum (n : ℕ) (x : ℝ) :
    (staircase n).value x = ∑ i : Fin n, min x (staircaseOutput i) := by
  change (network (Fin n)).parametricMinimumValue source_ne_sink
    (capacities (fun _ => 0) staircaseOutput) (capacities (fun _ => 1) (fun _ => 0)) 0 x = _
  rw [parametricMinimumValue_eq_sum_min]
  simp

private theorem staircase_count_ge {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun i => ¬ i.val < k).card = n - k := by
  have filtered : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < k) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  have parts := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (fun i => i.val < k)
  rw [filtered, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin] at parts
  omega

/-- On the k-th unit interval exactly n-k branches still contribute slope one.

Math Workspace anchor: h-4b0c42af80672a1f -/
theorem staircase_piece (n k : ℕ) (hk : k ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    (staircase n).value x = (∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val < k), staircaseOutput i) +
      ((n - k : ℕ) : ℝ) * x := by
  rw [staircase_value_sum]
  calc
    (∑ i : Fin n, min x (staircaseOutput i)) =
        ∑ i : Fin n, if i.val < k then staircaseOutput i else x := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases lower : i.val < k
      · have cast : ((i.val : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt lower
        have below : staircaseOutput i ≤ x := cast.trans hx.1
        rw [if_pos lower, min_eq_right below]
      · have cast : (k : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.le_of_not_gt lower
        have above : x ≤ staircaseOutput i := by
          change x ≤ (i.val : ℝ) + 1
          linarith only [cast, hx.2]
        rw [if_neg lower, min_eq_left above]
    _ = _ := by
      rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, staircase_count_ge hk]

private theorem staircase_unit_change (n k : ℕ) (hk : k ≤ n) :
    (staircase n).value ((k : ℝ) + 1) - (staircase n).value k = ((n - k : ℕ) : ℝ) := by
  rw [staircase_piece n k hk ⟨by linarith, le_rfl⟩, staircase_piece n k hk ⟨le_rfl, by linarith⟩]
  ring

/-- Successive unit pieces differ by one in slope, so each internal integer
is a genuine breakpoint and no two adjacent pieces can be merged.

Math Workspace anchor: h-4b0c42af80672a1f -/
theorem staircase_genuine_breakpoint (n k : ℕ) (hk : k < n) :
    ¬ ∃ offset slope : ℝ, ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 2),
      (staircase n).value x = offset + slope * x := by
  rintro ⟨offset, slope, same⟩
  have atLeft := same k ⟨le_rfl, by linarith⟩
  have atCenter := same ((k : ℝ) + 1) ⟨by linarith, by linarith⟩
  have atRight := same ((k : ℝ) + 2) ⟨by linarith, le_rfl⟩
  have changeLeft := staircase_unit_change n k hk.le
  have changeRight := staircase_unit_change n (k + 1) (Nat.succ_le_of_lt hk)
  push_cast at changeRight
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at changeRight
  have distinct : ((n - (k + 1) : ℕ) : ℝ) < ((n - k : ℕ) : ℝ) := by
    exact_mod_cast (show n - (k + 1) < n - k by omega)
  linarith only [atLeft, atCenter, atRight, changeLeft, changeRight, distinct]

/-- The n+1 consecutively indexed closed unit intervals form the whole domain.
Their affine pieces have the prescribed slopes and cannot merge at any internal knot.

Math Workspace anchor: h-4b0c42af80672a1f -/
theorem staircase_exact_pieces (n : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) ((n : ℝ) + 1), ∃ k : Fin (n + 1),
      x ∈ Set.Icc (k.val : ℝ) ((k.val : ℝ) + 1)) ∧
    (∀ k : Fin (n + 1), ∀ x ∈ Set.Icc (k.val : ℝ) ((k.val : ℝ) + 1),
      (staircase n).value x =
        (∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val < k.val), staircaseOutput i) +
          ((n - k.val : ℕ) : ℝ) * x) ∧
    (∀ k < n, ¬ ∃ offset slope : ℝ, ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 2),
      (staircase n).value x = offset + slope * x) := by
  refine ⟨?_, fun k x hx => staircase_piece n k.val (Nat.le_of_lt_succ k.isLt) hx,
    staircase_genuine_breakpoint n⟩
  intro x hx
  by_cases endPoint : x = (n : ℝ) + 1
  · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
    rw [endPoint]
    exact ⟨by linarith, le_rfl⟩
  · let k := ⌊x⌋₊
    have beforeEnd := lt_of_le_of_ne hx.2 endPoint
    have inRange : k < n + 1 := (Nat.floor_lt hx.1).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using beforeEnd)
    exact ⟨⟨k, inRange⟩, ⟨Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩⟩

end MathLibrary.NetworkFlow.ParametricBranches
