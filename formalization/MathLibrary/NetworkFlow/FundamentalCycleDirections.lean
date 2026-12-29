import MathLibrary.NetworkFlow.TreeFlowConstruction

/-! # The signed fundamental cycle and its reduced cost -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- The sign of an original arc's chosen orientation.

Math Workspace anchor: h-92b479cb59fadee2 -/
def orientationSign (forward : Bool) : ℝ := if forward then 1 else -1

/-- Math Workspace anchor: h-92b479cb59fadee2 -/
theorem orientationSign_ne_zero (forward : Bool) : orientationSign forward ≠ 0 := by
  cases forward <;> norm_num [orientationSign]

/-- An arc vector with only the specified original label possibly nonzero.

Math Workspace anchor: h-92b479cb59fadee2 -/
noncomputable def flowOnArc (e : E) (amount : ℝ) : E → ℝ := by
  classical
  exact fun a => if a = e then amount else 0

variable [Fintype E] [DecidableEq V]

/-- Math Workspace anchor: h-92b479cb59fadee2 -/
theorem divergence_flowOnArc (e : E) (amount : ℝ) (v : V) :
    G.divergence (flowOnArc e amount) v =
      (if G.tail e = v then amount else 0) - (if G.head e = v then amount else 0) := by
  classical
  have evaluate (endpoint : E → V) :
      (∑ a, if endpoint a = v then flowOnArc e amount a else 0) =
        if endpoint e = v then amount else 0 := by
    rw [Fintype.sum_eq_single e]
    · simp [flowOnArc]
    · intro a distinct
      simp [flowOnArc, distinct]
  simp only [divergence, inflow, outflow, evaluate]

variable [Fintype V]

/-- Existence of any supported, nonzero signed transfer forces connection in the
actual set of original arc labels.

Math Workspace anchor: h-92b479cb59fadee2 -/
theorem reachable_of_supported_transport {allowed : Set E} {u v : V} {amount : ℝ}
    (nonzero : amount ≠ 0) {f : E → ℝ} (support : ∀ a ∉ allowed, f a = 0)
    (net : ∀ w, G.divergence f w = (if u = w then amount else 0) - (if v = w then amount else 0)) :
    G.UndirectedArcReachable allowed u v := by
  classical
  by_contra missing
  let S := G.arcComponent allowed u
  have inside : u ∈ S := G.mem_arcComponent.mpr .refl
  have outside : v ∉ S := fun h => missing (G.mem_arcComponent.mp h)
  have outZero : ∑ a ∈ G.leaving S, f a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have ends : G.tail a ∈ S ∧ G.head a ∉ S := by simpa [leaving] using ha
    exact support a fun belongs => ends.2 ((G.arcComponent_closed u belongs).mp ends.1)
  have inZero : ∑ a ∈ G.entering S, f a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have ends : G.tail a ∉ S ∧ G.head a ∈ S := by simpa [entering] using ha
    exact support a fun belongs => ends.1 ((G.arcComponent_closed u belongs).mpr ends.2)
  have zero : (∑ w ∈ S, G.divergence f w) = 0 := by
    rw [G.sum_divergence_eq_cut, outZero, inZero, sub_zero]
  apply nonzero
  simpa [net, Finset.sum_sub_distrib, Finset.sum_ite_eq, inside, outside] using zero

/-- Put a signed unit on the entering arc and use the checked real tree-flow
formula to restore balance. All other non-tree arcs have zero change.

Math Workspace anchor: h-92b479cb59fadee2 -/
noncomputable def fundamentalDirection (tree : Set E) (entering : E) (forward : Bool) : E → ℝ :=
  G.fillTreeFlow tree (flowOnArc entering (orientationSign forward)) 0

/-- Math Workspace anchor: h-92b479cb59fadee2 -/
theorem fundamental_direction_correct {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {entering : E} (outside : entering ∉ tree) (forward : Bool) :
    let d := G.fundamentalDirection tree entering forward
    G.BalancedDirection (insert entering tree) d ∧ d entering = orientationSign forward := by
  classical
  have h := G.fillTreeFlow_correct spanning (G.tail entering)
    (flowOnArc entering (orientationSign forward)) 0 (by simp)
  refine ⟨⟨fun a notAllowed => ?_, h.2⟩, ?_⟩
  · have notTree : a ∉ tree := fun mem => notAllowed (Set.mem_insert_iff.mpr (.inr mem))
    have different : a ≠ entering := fun same => notAllowed (Set.mem_insert_iff.mpr (.inl same))
    simpa [flowOnArc, different] using h.1 a notTree
  · simpa [flowOnArc] using h.1 entering outside

/-- Math Workspace anchor: h-92b479cb59fadee2 -/
theorem fundamental_direction_unique {tree : Set E} (forest : G.UndirectedForest tree)
    {entering : E} (forward : Bool) {d : E → ℝ}
    (direction : G.BalancedDirection (insert entering tree) d)
    (oriented : d entering = orientationSign forward) :
    d = G.fundamentalDirection tree entering forward := by
  classical
  apply G.fillTreeFlow_eq_of_divergence forest _ direction.2
  intro a outside
  by_cases equals : a = entering
  · subst a
    simpa [flowOnArc] using oriented
  · have none : a ∉ insert entering tree := by simp [equals, outside]
    simpa [flowOnArc, equals] using direction.1 a none

/-- The signed amount on a tree arc is determined by which endpoints of the
entering arc lie in the tail component of that deleted tree arc.

Math Workspace anchor: h-92b479cb59fadee2 -/
theorem fundamental_tree_coefficient {tree : Set E} {entering a : E} (outside : entering ∉ tree)
    (mem : a ∈ tree) (forward : Bool) :
    let S := G.arcComponent (tree \ {a}) (G.tail a)
    G.fundamentalDirection tree entering forward a =
      (if G.head entering ∈ S then orientationSign forward else 0) -
        (if G.tail entering ∈ S then orientationSign forward else 0) := by
  classical
  let fixed := flowOnArc entering (orientationSign forward)
  have onlyNonTree : fixedNonTreeFlow tree fixed = fixed := by
    funext e
    by_cases same : e = entering
    · subst e
      simp [fixedNonTreeFlow, outside]
    · simp [fixedNonTreeFlow, fixed, flowOnArc, same]
  change G.fillTreeFlow tree fixed 0 a = _
  simp only [fillTreeFlow, mem, if_pos, onlyNonTree, Pi.zero_apply, zero_sub, Finset.sum_neg_distrib]
  simp [fixed, G.divergence_flowOnArc, Finset.sum_sub_distrib, Finset.sum_ite_eq]

/-- A tree arc carries a cycle coefficient exactly when the tree return route
cannot avoid that original arc. This keeps parallel labels distinct.

Math Workspace anchor: h-92b479cb59fadee2 -/
theorem fundamental_uses_tree_arc_iff {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {entering a : E} (outside : entering ∉ tree) (mem : a ∈ tree) (forward : Bool) :
    G.fundamentalDirection tree entering forward a ≠ 0 ↔
      ¬ G.UndirectedArcReachable (tree \ {a}) (G.tail entering) (G.head entering) := by
  classical
  let S := G.arcComponent (tree \ {a}) (G.tail a)
  constructor
  · intro used route
    have sameSide : G.tail entering ∈ S ↔ G.head entering ∈ S := by
      change _ ∈ G.arcComponent _ _ ↔ _ ∈ G.arcComponent _ _
      rw [G.mem_arcComponent, G.mem_arcComponent]
      exact ⟨fun h => h.trans route, fun h => h.trans (G.reachable_undirected_symm route)⟩
    have formula := G.fundamental_tree_coefficient outside mem forward
    change G.fundamentalDirection tree entering forward a =
      (if G.head entering ∈ S then orientationSign forward else 0) -
        (if G.tail entering ∈ S then orientationSign forward else 0) at formula
    apply used
    rw [formula]
    by_cases same : G.tail entering ∈ S
    · simp [same, sameSide.mp same]
    · have outsideHead : G.head entering ∉ S := fun h => same (sameSide.mpr h)
      simp [same, outsideHead]
  · intro forced zero
    let d := G.fundamentalDirection tree entering forward
    let returnFlow := d - flowOnArc entering (orientationSign forward)
    have valid : G.BalancedDirection (insert entering tree) d ∧ d entering = orientationSign forward :=
      G.fundamental_direction_correct spanning outside forward
    have support (e : E) (notAllowed : e ∉ tree \ {a}) : returnFlow e = 0 := by
      by_cases entry : e = entering
      · subst e
        change d entering - flowOnArc entering (orientationSign forward) entering = 0
        rw [valid.2]
        simp [flowOnArc]
      · have absent : d e = 0 := by
          by_cases deleted : e = a
          · simpa [deleted] using zero
          · apply valid.1.1 e
            rintro belongs
            rcases Set.mem_insert_iff.mp belongs with equal | treeMem
            · exact entry equal
            · exact notAllowed ⟨treeMem, by simpa using deleted⟩
        simp [returnFlow, absent, flowOnArc, entry]
    have net (v : V) :
        G.divergence returnFlow v =
          (if G.head entering = v then orientationSign forward else 0) -
            (if G.tail entering = v then orientationSign forward else 0) := by
      rw [G.divergence_sub, valid.1.2, G.divergence_flowOnArc, zero_sub, neg_sub]
    apply forced
    exact G.reachable_undirected_symm
      (G.reachable_of_supported_transport (orientationSign_ne_zero forward) support net)

/-- Every coefficient in the genuine fundamental circulation is zero or a
signed unit.

Math Workspace anchor: h-92b479cb59fadee2 -/
theorem fundamental_direction_unit_values {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {entering : E} (outside : entering ∉ tree) (forward : Bool) (a : E) :
    let x := G.fundamentalDirection tree entering forward a
    x = -1 ∨ x = 0 ∨ x = 1 := by
  classical
  dsimp only
  have correct := G.fundamental_direction_correct spanning outside forward
  by_cases same : a = entering
  · subst a
    rw [correct.2]
    cases forward <;> norm_num [orientationSign]
  · by_cases mem : a ∈ tree
    · let S := G.arcComponent (tree \ {a}) (G.tail a)
      have formula := G.fundamental_tree_coefficient outside mem forward
      change G.fundamentalDirection tree entering forward a =
        (if G.head entering ∈ S then orientationSign forward else 0) -
          (if G.tail entering ∈ S then orientationSign forward else 0) at formula
      rw [formula]
      by_cases hi : G.head entering ∈ S <;> by_cases ti : G.tail entering ∈ S <;>
        cases forward <;> norm_num [hi, ti, orientationSign]
    · exact .inr (.inl (correct.1.1 a (by simp [same, mem])))

/-- The flow-cost derivative equals the reduced cost in the entering direction.

Math Workspace anchor: h-92b479cb59fadee2 -/
theorem fundamental_direction_cost {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {entering : E} (outside : entering ∉ tree) (forward : Bool)
    {cost : E → ℝ} {potential : V → ℝ} (treeCosts : G.TreePotential tree cost potential) :
    flow_cost cost (G.fundamentalDirection tree entering forward) =
      G.reduced_cost cost potential entering * orientationSign forward := by
  classical
  let d := G.fundamentalDirection tree entering forward
  have facts : G.BalancedDirection (insert entering tree) d ∧ d entering = orientationSign forward :=
    G.fundamental_direction_correct spanning outside forward
  change flow_cost cost d = _
  have sumEq := G.sum_reduced_cost_eq cost d potential
  simp [facts.1.2] at sumEq
  rw [← sumEq, Fintype.sum_eq_single entering]
  · rw [facts.2]
  · intro a distinct
    by_cases belongs : a ∈ tree
    · simp [treeCosts a belongs]
    · simp [facts.1.1 a (by simp [distinct, belongs])]

/-- The entering direction crosses away from the arc's current bound and has
negative reduced cost in that direction.

Math Workspace anchor: h-92b479cb59fadee2 -/
def ImprovingEnteringDirection (lower upper cost flow : E → ℝ) (potential : V → ℝ)
    (e : E) (forward : Bool) : Prop :=
  (if forward then flow e = lower e else flow e = upper e) ∧
    G.reduced_cost cost potential e * orientationSign forward < 0

omit [Fintype E] [DecidableEq V] [Fintype V] in
/-- Math Workspace anchor: h-92b479cb59fadee2 -/
theorem improving_direction_of_bad_sign {lower upper cost flow : E → ℝ}
    {potential : V → ℝ} {e : E}
    (bad : ¬ ((flow e = lower e → 0 ≤ G.reduced_cost cost potential e) ∧
      (flow e = upper e → G.reduced_cost cost potential e ≤ 0))) :
    ∃ forward, G.ImprovingEnteringDirection lower upper cost flow potential e forward := by
  by_cases lowerSign : flow e = lower e → 0 ≤ G.reduced_cost cost potential e
  · have upperFailure : ¬ (flow e = upper e → G.reduced_cost cost potential e ≤ 0) :=
      fun h => bad ⟨lowerSign, h⟩
    push Not at upperFailure
    refine ⟨false, ?_⟩
    simpa [ImprovingEnteringDirection, orientationSign] using upperFailure
  · push Not at lowerSign
    refine ⟨true, ?_⟩
    simpa [ImprovingEnteringDirection, orientationSign] using lowerSign

end MathLibrary.NetworkFlow.Network
