import MathLibrary.NetworkFlow.FundamentalCycleDirections

/-! # Maximal network simplex pivots and their basis updates -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

variable [Fintype E]

/-- Only the nonzero coordinates of the fundamental direction can impose limits.

Math Workspace anchor: h-608e4712afeac56f -/
noncomputable def pivotMovingArcs (d : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter fun a => d a ≠ 0

/-- Math Workspace anchor: h-608e4712afeac56f -/
theorem mem_pivotMovingArcs {d : E → ℝ} {a : E} : a ∈ pivotMovingArcs d ↔ d a ≠ 0 := by
  classical
  simp [pivotMovingArcs]

/-- Available motion in the sign of a nonzero unit coordinate.

Math Workspace anchor: h-608e4712afeac56f -/
noncomputable def pivotSlack (lower upper f d : E → ℝ) (a : E) : ℝ :=
  if 0 < d a then upper a - f a else f a - lower a

/-- The actual minimum over all labelled moving arcs. The empty case is unused
for a fundamental direction, which always moves the entering arc.

Math Workspace anchor: h-608e4712afeac56f -/
noncomputable def pivotLimit (lower upper f d : E → ℝ) : ℝ := by
  classical
  exact if h : (pivotMovingArcs d).Nonempty then
    (pivotMovingArcs d).inf' h (pivotSlack lower upper f d)
  else 0

/-- Math Workspace anchor: h-608e4712afeac56f -/
noncomputable def pivotedFlow (lower upper f d : E → ℝ) : E → ℝ :=
  f + pivotLimit lower upper f d • d

/-- Math Workspace anchor: h-608e4712afeac56f -/
theorem pivotLimit_le_slack {lower upper f d : E → ℝ} {a : E} (moving : d a ≠ 0) :
    pivotLimit lower upper f d ≤ pivotSlack lower upper f d a := by
  classical
  have member := mem_pivotMovingArcs.mpr moving
  rw [pivotLimit, dif_pos ⟨a, member⟩]
  exact Finset.inf'_le _ member

/-- Math Workspace anchor: h-608e4712afeac56f -/
theorem le_pivotLimit_iff {lower upper f d : E → ℝ} (nonempty : (pivotMovingArcs d).Nonempty)
    (value : ℝ) :
    value ≤ pivotLimit lower upper f d ↔ ∀ a, d a ≠ 0 → value ≤ pivotSlack lower upper f d a := by
  classical
  rw [pivotLimit, dif_pos nonempty, Finset.le_inf'_iff]
  simp [mem_pivotMovingArcs]

/-- Math Workspace anchor: h-608e4712afeac56f -/
theorem exists_pivot_blocker {lower upper f d : E → ℝ} (nonempty : (pivotMovingArcs d).Nonempty) :
    ∃ a, d a ≠ 0 ∧ pivotLimit lower upper f d = pivotSlack lower upper f d a := by
  classical
  rw [pivotLimit, dif_pos nonempty]
  obtain ⟨a, ha, equal⟩ := Finset.exists_mem_eq_inf' nonempty (pivotSlack lower upper f d)
  exact ⟨a, mem_pivotMovingArcs.mp ha, equal⟩

/-- Math Workspace anchor: h-608e4712afeac56f -/
theorem pivotLimit_eq_at_minimum {lower upper f d : E → ℝ} {a : E} (moving : d a ≠ 0)
    (least : ∀ b, d b ≠ 0 → pivotSlack lower upper f d a ≤ pivotSlack lower upper f d b) :
    pivotLimit lower upper f d = pivotSlack lower upper f d a :=
  (pivotLimit_le_slack moving).antisymm
    ((le_pivotLimit_iff ⟨a, mem_pivotMovingArcs.mpr moving⟩ _).mpr least)

variable [DecidableEq V]

/-- All nonnegative feasible motion along a signed-unit circulation is governed
exactly by the slack inequalities of its nonzero original arc coordinates.

Math Workspace anchor: h-608e4712afeac56f -/
theorem feasible_pivot_movement_iff {lower upper flow d : E → ℝ} {supply : V → ℝ} {arcs : Set E}
    (feasible : G.FeasibleDemandFlow lower upper supply flow)
    (direction : G.BalancedDirection arcs d) (signed : ∀ a, d a = -1 ∨ d a = 0 ∨ d a = 1)
    {step : ℝ} (nonnegative : 0 ≤ step) :
    G.FeasibleDemandFlow lower upper supply (flow + step • d) ↔
      ∀ a, d a ≠ 0 → step ≤ pivotSlack lower upper flow d a := by
  constructor
  · intro next a moves
    have bound := next.1 a
    change lower a ≤ flow a + step * d a ∧ flow a + step * d a ≤ upper a at bound
    rcases signed a with reverse | idle | forward
    · rw [reverse] at bound
      norm_num [pivotSlack, reverse]
      linarith [bound.1]
    · exact (moves idle).elim
    · rw [forward] at bound
      simp [pivotSlack, forward]
      linarith [bound.2]
  · intro allowable
    apply G.feasible_add_smul_of_bounds feasible direction
    intro a
    change lower a ≤ flow a + step * d a ∧ flow a + step * d a ≤ upper a
    have bounds := feasible.1 a
    rcases signed a with reverse | idle | forward
    · have limit := allowable a (by rw [reverse]; norm_num)
      norm_num [pivotSlack, reverse] at limit ⊢
      constructor <;> linarith [bounds.1, bounds.2]
    · simpa [idle] using bounds
    · have limit := allowable a (by rw [forward]; norm_num)
      simp [pivotSlack, forward] at limit ⊢
      constructor <;> linarith [bounds.1, bounds.2]

variable [Fintype V]

/-- The exact network simplex step is feasible, maximal, and has an actual
minimizing original arc.

Math Workspace anchor: h-608e4712afeac56f -/
theorem fundamental_pivot_bottleneck {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {lower upper flow : E → ℝ} {supply : V → ℝ} (feasible : G.FeasibleDemandFlow lower upper supply flow)
    {entering : E} (outside : entering ∉ tree) (forward : Bool) :
    let d := G.fundamentalDirection tree entering forward
    let θ := pivotLimit lower upper flow d
    0 ≤ θ ∧ G.FeasibleDemandFlow lower upper supply (pivotedFlow lower upper flow d) ∧
      (∀ step : ℝ, 0 ≤ step → (G.FeasibleDemandFlow lower upper supply (flow + step • d) ↔ step ≤ θ)) ∧
      ∃ a, d a ≠ 0 ∧ θ = pivotSlack lower upper flow d a := by
  let d := G.fundamentalDirection tree entering forward
  have correct : G.BalancedDirection (insert entering tree) d ∧ d entering = orientationSign forward :=
    G.fundamental_direction_correct spanning outside forward
  have nonempty : (pivotMovingArcs d).Nonempty :=
    ⟨entering, mem_pivotMovingArcs.mpr (correct.2 ▸ orientationSign_ne_zero forward)⟩
  let θ := pivotLimit lower upper flow d
  have nonnegative : 0 ≤ θ := by
    apply (le_pivotLimit_iff nonempty _).mpr
    intro a _
    unfold pivotSlack
    split_ifs
    · exact sub_nonneg.mpr (feasible.1 a).2
    · exact sub_nonneg.mpr (feasible.1 a).1
  have criterion (step : ℝ) (h : 0 ≤ step) :
      G.FeasibleDemandFlow lower upper supply (flow + step • d) ↔ step ≤ θ :=
    (G.feasible_pivot_movement_iff feasible correct.1
      (G.fundamental_direction_unit_values spanning outside forward) h).trans
      (le_pivotLimit_iff nonempty _).symm
  exact ⟨nonnegative, (criterion θ nonnegative).mpr le_rfl, criterion, exists_pivot_blocker nonempty⟩

omit [DecidableEq V] [Fintype V] in
/-- Math Workspace anchor: h-608e4712afeac56f -/
theorem pivot_cost_add_smul (cost flow d : E → ℝ) (θ : ℝ) :
    flow_cost cost (flow + θ • d) = flow_cost cost flow + θ * flow_cost cost d := by
  simp only [flow_cost, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The total change is step length times the entering directional reduced cost.

Math Workspace anchor: h-608e4712afeac56f -/
theorem fundamental_pivot_cost {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {lower upper flow cost : E → ℝ} {potential : V → ℝ} (treeCosts : G.TreePotential tree cost potential)
    {entering : E} (outside : entering ∉ tree) (forward : Bool) :
    let d := G.fundamentalDirection tree entering forward
    let θ := pivotLimit lower upper flow d
    flow_cost cost (pivotedFlow lower upper flow d) =
      flow_cost cost flow + θ * (G.reduced_cost cost potential entering * orientationSign forward) := by
  intro d θ
  change flow_cost cost (flow + θ • d) = _
  rw [pivot_cost_add_smul]
  congr 1
  congr 1
  exact G.fundamental_direction_cost spanning outside forward treeCosts

/-- A positive pivot with a negative entering reduced cost strictly lowers the
total original-arc cost.

Math Workspace anchor: h-608e4712afeac56f -/
theorem fundamental_pivot_improves_of_pos {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {lower upper flow cost : E → ℝ} {potential : V → ℝ} (treeCosts : G.TreePotential tree cost potential)
    {entering : E} (outside : entering ∉ tree) {forward : Bool}
    (improving : G.ImprovingEnteringDirection lower upper cost flow potential entering forward)
    (positive : 0 < pivotLimit lower upper flow (G.fundamentalDirection tree entering forward)) :
    flow_cost cost (pivotedFlow lower upper flow (G.fundamentalDirection tree entering forward)) <
      flow_cost cost flow := by
  rw [G.fundamental_pivot_cost spanning treeCosts outside forward]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg positive improving.2)

/-- Exchanging a genuinely used tree arc for the entering arc gives an actual
spanning tree on the same original vertex and arc types.

Math Workspace anchor: h-b80b527e21b32995 -/
theorem exchange_tree_of_fundamental_arc {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {entering leaving : E} (outside : entering ∉ tree) (inside : leaving ∈ tree)
    (forward : Bool) (used : G.fundamentalDirection tree entering forward leaving ≠ 0) :
    G.IsSpanningArcTree (insert entering (tree \ {leaving})) := by
  classical
  let d := G.fundamentalDirection tree entering forward
  let next := insert entering (tree \ {leaving})
  have correct : G.BalancedDirection (insert entering tree) d ∧ d entering = orientationSign forward :=
    G.fundamental_direction_correct spanning outside forward
  have entryNonzero : d entering ≠ 0 := by rw [correct.2]; exact orientationSign_ne_zero forward
  have leaveNonzero : d leaving ≠ 0 := used
  have different : leaving ≠ entering := fun same => outside (same ▸ inside)
  have noLeave : leaving ∉ next := by simp [next, different]
  have incl : next ⊆ insert entering tree := by
    intro e he
    rcases Set.mem_insert_iff.mp he with same | old
    · exact Set.mem_insert_iff.mpr (.inl same)
    · exact Set.mem_insert_iff.mpr (.inr old.1)
  refine ⟨(G.undirectedForest_iff_balanced_directions_zero next).mpr ?_, ?_⟩
  · intro f hf
    let r := f entering / d entering
    let difference := f - r • d
    have zeroTree : difference = 0 := by
      apply G.balanced_direction_eq_zero_of_forest spanning.forest
      refine ⟨fun a aOutside => ?_, fun v => ?_⟩
      · change f a - r * d a = 0
        by_cases equal : a = entering
        · subst a
          simp [r, div_mul_cancel₀ _ entryNonzero]
        · have notEnlarged : a ∉ insert entering tree := by simp [equal, aOutside]
          rw [hf.1 a (fun mem => notEnlarged (incl mem)), correct.1.1 a notEnlarged, mul_zero, sub_zero]
      · change G.divergence (f - r • d) v = 0
        rw [G.divergence_sub, G.divergence_smul, hf.2, correct.1.2, mul_zero, sub_self]
    have atLeave := congrFun zeroTree leaving
    change f leaving - r * d leaving = 0 at atLeave
    rw [hf.1 leaving noLeave, zero_sub, neg_eq_zero] at atLeave
    have rZero : r = 0 := (mul_eq_zero.mp atLeave).resolve_right leaveNonzero
    simpa [difference, rZero] using zeroTree
  · intro u v
    obtain ⟨f, support, net⟩ := G.exists_undirected_transport_direction (spanning.connected u v)
    let r := f leaving / d leaving
    let transferred := f - r • d
    refine G.reachable_of_supported_transport (amount := 1) one_ne_zero
      (f := transferred) (fun a excluded => ?_) (fun w => ?_)
    · change f a - r * d a = 0
      by_cases equal : a = leaving
      · subst a
        simp [r, div_mul_cancel₀ _ leaveNonzero]
      · have oldOutside : a ∉ tree :=
          fun h => excluded (Set.mem_insert_iff.mpr (.inr ⟨h, by simpa using equal⟩))
        have notEnlarged : a ∉ insert entering tree := by
          rintro mem
          rcases Set.mem_insert_iff.mp mem with entry | old
          · exact excluded (Set.mem_insert_iff.mpr (.inl entry))
          · exact oldOutside old
        rw [support a oldOutside, correct.1.1 a notEnlarged, mul_zero, sub_zero]
    · change G.divergence (f - r • d) w = _
      rw [G.divergence_sub, G.divergence_smul, correct.1.2, mul_zero, sub_zero]
      exact net w

/-- Math Workspace anchor: h-b80b527e21b32995 -/
theorem pivot_blocker_at_bound {lower upper flow d : E → ℝ} {a : E}
    (units : d a = -1 ∨ d a = 0 ∨ d a = 1) (moving : d a ≠ 0)
    (blocks : pivotLimit lower upper flow d = pivotSlack lower upper flow d a) :
    pivotedFlow lower upper flow d a = lower a ∨ pivotedFlow lower upper flow d a = upper a := by
  rcases units with reverse | idle | forward
  · left
    change flow a + pivotLimit lower upper flow d * d a = lower a
    norm_num [blocks, pivotSlack, reverse]
  · exact (moving idle).elim
  · right
    change flow a + pivotLimit lower upper flow d * d a = upper a
    norm_num [blocks, pivotSlack, forward]

/-- Any original tree arc attaining the minimum can leave, including ties.

Math Workspace anchor: h-b80b527e21b32995 -/
theorem pivot_with_tree_blocker {tree : Set E} {lower upper flow : E → ℝ} {supply : V → ℝ}
    (basis : G.IsFeasibleTreeBasis tree lower upper supply flow)
    {entering leaving : E} (outside : entering ∉ tree) (inside : leaving ∈ tree) (forward : Bool)
    (moving : G.fundamentalDirection tree entering forward leaving ≠ 0)
    (blocks : let d := G.fundamentalDirection tree entering forward
      pivotLimit lower upper flow d = pivotSlack lower upper flow d leaving) :
    G.IsFeasibleTreeBasis (insert entering (tree \ {leaving})) lower upper supply
      (pivotedFlow lower upper flow (G.fundamentalDirection tree entering forward)) := by
  classical
  let d := G.fundamentalDirection tree entering forward
  have direction : G.BalancedDirection (insert entering tree) d :=
    (G.fundamental_direction_correct basis.spanning outside forward).1
  have next := G.fundamental_pivot_bottleneck basis.spanning basis.feasible outside forward
  refine ⟨G.exchange_tree_of_fundamental_arc basis.spanning outside inside forward moving, next.2.1, ?_⟩
  intro a notNext
  by_cases equal : a = leaving
  · subst a
    exact pivot_blocker_at_bound
      (G.fundamental_direction_unit_values basis.spanning outside forward leaving) moving blocks
  · have notTree : a ∉ tree :=
      fun h => notNext (Set.mem_insert_iff.mpr (.inr ⟨h, by simpa using equal⟩))
    have noDirection : a ∉ insert entering tree := by
      rintro h
      rcases Set.mem_insert_iff.mp h with entry | mem
      · exact notNext (Set.mem_insert_iff.mpr (.inl entry))
      · exact notTree mem
    change pivotedFlow lower upper flow d a = lower a ∨ pivotedFlow lower upper flow d a = upper a
    simpa [pivotedFlow, direction.1 a noDirection] using basis.nonTreeBounds a notTree

/-- If the entering arc is a blocker, it reaches its opposite bound. The old
tree and all other non-tree bounds can be retained.

Math Workspace anchor: h-b80b527e21b32995 -/
theorem pivot_flip_entering_bound {tree : Set E} {lower upper flow cost : E → ℝ}
    {supply : V → ℝ} {potential : V → ℝ} (basis : G.IsFeasibleTreeBasis tree lower upper supply flow)
    {entering : E} (outside : entering ∉ tree) {forward : Bool}
    (improving : G.ImprovingEnteringDirection lower upper cost flow potential entering forward)
    (blocks : let d := G.fundamentalDirection tree entering forward
      pivotLimit lower upper flow d = pivotSlack lower upper flow d entering) :
    let d := G.fundamentalDirection tree entering forward
    let next := pivotedFlow lower upper flow d
    (if forward then flow entering = lower entering ∧ next entering = upper entering
      else flow entering = upper entering ∧ next entering = lower entering) ∧
      G.IsFeasibleTreeBasis tree lower upper supply next := by
  let d := G.fundamentalDirection tree entering forward
  have correct : G.BalancedDirection (insert entering tree) d ∧ d entering = orientationSign forward :=
    G.fundamental_direction_correct basis.spanning outside forward
  have flipped : if forward then pivotedFlow lower upper flow d entering = upper entering
      else pivotedFlow lower upper flow d entering = lower entering := by
    have h : pivotLimit lower upper flow d = pivotSlack lower upper flow d entering := blocks
    simp only [pivotedFlow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, pivotSlack, correct.2]
    cases forward <;> norm_num [orientationSign]
  have next := G.fundamental_pivot_bottleneck basis.spanning basis.feasible outside forward
  refine ⟨?_, basis.spanning, next.2.1, fun a notTree => ?_⟩
  · cases forward <;> exact ⟨improving.1, flipped⟩
  · by_cases equal : a = entering
    · subst a
      cases forward
      · exact .inl flipped
      · exact .inr flipped
    · have fixed := correct.1.1 a (by simp [equal, notTree])
      change pivotedFlow lower upper flow d a = lower a ∨ pivotedFlow lower upper flow d a = upper a
      simpa [pivotedFlow, fixed] using basis.nonTreeBounds a notTree

/-- Every pivot is blocked by at least one tree arc or, if there are none,
by the entering arc itself.

Math Workspace anchor: h-b80b527e21b32995 -/
theorem fundamental_pivot_blocker_cases {tree : Set E} {lower upper flow : E → ℝ} {supply : V → ℝ}
    (basis : G.IsFeasibleTreeBasis tree lower upper supply flow)
    {entering : E} (outside : entering ∉ tree) (forward : Bool) :
    let d := G.fundamentalDirection tree entering forward
    let θ := pivotLimit lower upper flow d
    (∃ a ∈ tree, d a ≠ 0 ∧ θ = pivotSlack lower upper flow d a) ∨
      θ = pivotSlack lower upper flow d entering := by
  let d := G.fundamentalDirection tree entering forward
  have correct : G.BalancedDirection (insert entering tree) d :=
    (G.fundamental_direction_correct basis.spanning outside forward).1
  obtain ⟨a, moving, blocks⟩ :=
    (G.fundamental_pivot_bottleneck basis.spanning basis.feasible outside forward).2.2.2
  by_cases inside : a ∈ tree
  · exact .inl ⟨a, inside, moving, blocks⟩
  · have same : a = entering := by
      by_contra different
      exact moving (correct.1 a (by simp [different, inside]))
    exact .inr (by simpa [same] using blocks)

/-- An improving entering arc has positive slack whenever its two bounds differ.

Math Workspace anchor: h-b80b527e21b32995 -/
theorem entering_pivot_slack_pos {tree : Set E} {lower upper flow cost : E → ℝ}
    {supply : V → ℝ} {potential : V → ℝ} (basis : G.IsFeasibleTreeBasis tree lower upper supply flow)
    {entering : E} (outside : entering ∉ tree) {forward : Bool}
    (improving : G.ImprovingEnteringDirection lower upper cost flow potential entering forward)
    (strict : lower entering < upper entering) :
    0 < pivotSlack lower upper flow (G.fundamentalDirection tree entering forward) entering := by
  have amount := (G.fundamental_direction_correct basis.spanning outside forward).2
  have start := improving.1
  cases forward <;> norm_num [pivotSlack, amount, orientationSign] at start ⊢ <;> linarith

/-- At a zero step a real tree blocker exists; the tree can change with the
original arc flows and their objective value fixed.

Math Workspace anchor: h-b80b527e21b32995 -/
theorem degenerate_fundamental_pivot {tree : Set E} {lower upper flow cost : E → ℝ}
    {supply : V → ℝ} {potential : V → ℝ} (basis : G.IsFeasibleTreeBasis tree lower upper supply flow)
    {entering : E} (outside : entering ∉ tree) {forward : Bool}
    (improving : G.ImprovingEnteringDirection lower upper cost flow potential entering forward)
    (strict : lower entering < upper entering)
    (zero : pivotLimit lower upper flow (G.fundamentalDirection tree entering forward) = 0) :
    let d := G.fundamentalDirection tree entering forward
    let next := pivotedFlow lower upper flow d
    next = flow ∧ flow_cost cost next = flow_cost cost flow ∧
      ∃ leaving ∈ tree, G.IsFeasibleTreeBasis (insert entering (tree \ {leaving})) lower upper supply next := by
  let d := G.fundamentalDirection tree entering forward
  have unchanged : pivotedFlow lower upper flow d = flow := by
    have h : pivotLimit lower upper flow d = 0 := zero
    simp [pivotedFlow, h]
  refine ⟨unchanged, congrArg (flow_cost cost) unchanged, ?_⟩
  rcases G.fundamental_pivot_blocker_cases basis outside forward with ⟨a, ha, mov, hit⟩ | entryHit
  · exact ⟨a, ha, G.pivot_with_tree_blocker basis outside ha forward mov hit⟩
  · have positive := G.entering_pivot_slack_pos basis outside improving strict
    exact ((ne_of_gt positive) (entryHit.symm.trans zero)).elim

end MathLibrary.NetworkFlow.Network
