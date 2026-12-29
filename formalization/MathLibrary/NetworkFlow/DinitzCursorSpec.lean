import MathLibrary.NetworkFlow.DinitzCursor
import MathLibrary.NetworkFlow.DinitzLayerPush

/-! # Correctness of the current-arc stack, with a fixed layer graph -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.DinitzCursor

variable {n m : Nat}

/-- The stack is recorded from the current vertex back towards the source. -/
inductive Trail (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool) (source : Fin n) :
    List (ResidualLabel m) → Prop
  | nil : Trail G keep live source []
  | push {stack : List (ResidualLabel m)} (path : Trail G keep live source stack) (a : ResidualLabel m)
      (layer : keep a = true) (positive : live a = true)
      (tail : G.network.cost_residual_network.tail a = current G source stack) :
      Trail G keep live source (a :: stack)

private theorem Trail.previous {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {source : Fin n} {a : ResidualLabel m} {rest : List (ResidualLabel m)}
    (path : Trail G keep live source (a :: rest)) :
    Trail G keep live source rest ∧ G.network.cost_residual_network.tail a = current G source rest := by
  cases path with
  | push path _ _ _ tail => exact ⟨path, tail⟩

private theorem Trail.length_rank {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {source : Fin n} {stack : List (ResidualLabel m)} (path : Trail G keep live source stack)
    (rank : Fin n → Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1) :
    rank (current G source stack) = rank source + stack.length := by
  induction path with
  | nil => simp [current]
  | push path a kept _ tail ih =>
      simp only [current, List.length_cons]
      rw [layers a kept, tail, ih, Nat.add_assoc]

private theorem Trail.tail_lt {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {source : Fin n} {stack : List (ResidualLabel m)} (path : Trail G keep live source stack)
    (rank : Fin n → Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1)
    (a : ResidualLabel m) (ha : a ∈ stack) :
    rank (G.network.cost_residual_network.tail a) < rank (current G source stack) := by
  induction path with
  | nil => simp at ha
  | push path b kept _ tail ih =>
      simp only [current]
      rw [layers b kept, tail]
      rcases List.mem_cons.mp ha with rfl | earlier
      · rw [tail]
        exact Nat.lt_succ_self _
      · exact (ih earlier).trans (Nat.lt_succ_self _)

structure RowsValid (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool) (target : Fin n)
    (state : Cursor n m) : Prop where
  stored : ∀ v a, a ∈ state.rows.get v → a ∈ (layerRows G.preprocess.1 keep).get v
  skipped : ∀ v a, a ∈ (layerRows G.preprocess.1 keep).get v → a ∉ state.rows.get v →
    live a = false ∨ state.dead.get (G.network.cost_residual_network.head a) = true
  deadEmpty : ∀ v, state.dead.get v = true → state.rows.get v = []
  sinkAlive : state.dead.get target = false

private theorem RowsValid.setDead {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {target : Fin n} {state : Cursor n m} (ok : RowsValid G keep live target state)
    (v : Fin n) (empty : state.rows.get v = []) (different : v ≠ target) :
    RowsValid G keep live target (setDead state v) := by
  refine ⟨ok.stored, ?_, ?_, ?_⟩
  · intro w a original gone
    apply (ok.skipped w a original gone).imp_right
    intro dead
    by_cases eq : v = G.network.cost_residual_network.head a
    · rw [setDead_get, if_pos eq]
    · rwa [setDead_get, if_neg eq]
  · intro w dead
    by_cases eq : v = w
    · exact eq ▸ empty
    · rw [setDead_get, if_neg eq] at dead
      exact ok.deadEmpty w dead
  · rw [setDead_get, if_neg different]
    exact ok.sinkAlive

private theorem RowsValid.trim {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {target : Fin n} {state : Cursor n m} (ok : RowsValid G keep live target state)
    (v : Fin n) (a : ResidualLabel m) (rest : List (ResidualLabel m))
    (row : state.rows.get v = a :: rest)
    (why : live a = false ∨ state.dead.get (G.network.cost_residual_network.head a) = true) :
    RowsValid G keep live target (replaceRow state v rest) := by
  refine ⟨?_, ?_, ?_, ok.sinkAlive⟩
  · intro w b hb
    rw [replaceRow_get] at hb
    by_cases same : v = w
    · subst w
      rw [if_pos rfl] at hb
      exact ok.stored v b (row.symm ▸ List.mem_cons_of_mem _ hb)
    · rw [if_neg same] at hb
      exact ok.stored w b hb
  · intro w b original gone
    rw [replaceRow_get] at gone
    by_cases same : v = w
    · subst w
      rw [if_pos rfl] at gone
      by_cases before : b ∈ state.rows.get v
      · rw [row, List.mem_cons] at before
        rcases before with rfl | contrary
        · exact why
        · exact (gone contrary).elim
      · exact ok.skipped v b original before
    · rw [if_neg same] at gone
      exact ok.skipped w b original gone
  · intro w dead
    have before := ok.deadEmpty w dead
    by_cases same : v = w
    · subst w
      rw [row] at before
      contradiction
    · rwa [replaceRow_get, if_neg same]

private theorem RowsValid.withStack {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {target : Fin n} {state : Cursor n m} (ok : RowsValid G keep live target state)
    (stack : List (ResidualLabel m)) : RowsValid G keep live target { state with stack := stack } :=
  ⟨ok.stored, ok.skipped, ok.deadEmpty, ok.sinkAlive⟩

structure Valid (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool) (source target : Fin n)
    (state : Cursor n m) : Prop where
  rows : RowsValid G keep live target state
  path : Trail G keep live source state.stack
  aligned : ∀ a ∈ state.stack,
    (state.rows.get (G.network.cost_residual_network.tail a)).head? = some a

theorem initial_valid (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool)
    (source target : Fin n) : Valid G keep live source target (initial (layerRows G.preprocess.1 keep)) := by
  refine ⟨⟨fun _ _ h => h, fun _ _ h missing => (missing h).elim, ?_, by simp [initial, Vector.get]⟩,
    .nil, by simp [initial]⟩
  intro v dead
  simp [initial, Vector.get] at dead

/-- Decreasing slack preserves skipped entries and dead certificates across a successful restart.

Math Workspace anchor: h-00ee04de348feb6c -/
theorem restart_valid {G : IndexedNetwork n m} {keep live nextLive : ResidualLabel m → Bool}
    {source target : Fin n} {state : Cursor n m} (ok : Valid G keep live source target state)
    (onlyDecreases : ∀ a, nextLive a = true → live a = true) :
    Valid G keep nextLive source target (restart state) := by
  refine ⟨⟨ok.rows.stored, ?_, ok.rows.deadEmpty, ok.rows.sinkAlive⟩, .nil, by simp [restart]⟩
  intro v a belongs gone
  apply (ok.rows.skipped v a belongs gone).imp_left
  intro closed
  cases thisRound : nextLive a with
  | false => rfl
  | true => exact (Bool.false_ne_true (closed.symm.trans (onlyDecreases a thisRound))).elim

private theorem alignment_of_trim (G : IndexedNetwork n m) {keep live : ResidualLabel m → Bool}
    {source : Fin n} (rank : Fin n → Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1)
    {stack : List (ResidualLabel m)} (path : Trail G keep live source stack) (state : Cursor n m)
    (rest : List (ResidualLabel m)) (aligned : ∀ a ∈ stack,
      (state.rows.get (G.network.cost_residual_network.tail a)).head? = some a) :
    ∀ a ∈ stack, ((replaceRow state (current G source stack) rest).rows.get
      (G.network.cost_residual_network.tail a)).head? = some a := by
  intro a ha
  have lt := path.tail_lt rank layers a ha
  have ne : current G source stack ≠ G.network.cost_residual_network.tail a :=
    fun equal => (Nat.ne_of_lt lt) (congrArg rank equal.symm)
  rw [replaceRow_get, if_neg ne]
  exact aligned a ha

structure Verified (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool)
    (source target : Fin n) (out : Run n m) : Prop where
  invariant : Valid G keep live source target out.cursor
  found : out.reason = .found → current G source out.cursor.stack = target
  exhausted : out.reason = .exhausted → out.cursor.stack = [] ∧ out.cursor.dead.get source = true
  consistent : out.reason ≠ .inconsistent

theorem run_verified (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool)
    (source target : Fin n) (rank : Fin n → Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1)
    (fuel : Nat) (state : Cursor n m) (ok : Valid G keep live source target state) :
    Verified G keep live source target (run G live source target fuel state) := by
  induction fuel generalizing state with
  | zero => exact ⟨ok, by simp [run], by simp [run], by simp [run]⟩
  | succ fuel ih =>
      have event := step_event G live source target state
      rw [run]
      generalize step G live source target state = action at event ⊢
      cases event with
      | found atTarget =>
          exact ⟨ok, fun _ => atTarget, by simp, by simp⟩
      | exhausted emptyRow emptyStack notTarget =>
          have safe := ok.rows.setDead _ emptyRow notTarget
          refine ⟨⟨safe, ok.path, ok.aligned⟩, by simp, fun _ => ⟨emptyStack, ?_⟩, by simp⟩
          change (setDead state (current G source state.stack)).dead.get source = true
          simp [setDead_get, emptyStack, current]
      | inconsistent a rest path mismatch =>
          exact (mismatch (ok.aligned a (path.symm ▸ List.mem_cons_self))).elim
      | push a remaining row available =>
          have ha : a ∈ state.rows.get (current G source state.stack) :=
            row.symm ▸ List.mem_cons_self
          have hr := (mem_layerRows G keep _ _).mp (ok.rows.stored _ _ ha)
          have positive : live a = true := by
            cases h : live a <;> simp_all
          have nextPath : Trail G keep live source (a :: state.stack) :=
            .push ok.path a hr.2 positive hr.1
          have nextValid : Valid G keep live source target { state with stack := a :: state.stack } := by
            refine ⟨ok.rows.withStack _, nextPath, ?_⟩
            intro b hb
            rcases List.mem_cons.mp hb with same | earlier
            · subst b
              change (state.rows.get (G.network.cost_residual_network.tail a)).head? = some a
              rw [hr.1, row]
              rfl
            · exact ok.aligned _ earlier
          have later := ih _ nextValid
          exact ⟨later.invariant, later.found, later.exhausted, later.consistent⟩
      | skip a remaining row unavailable =>
          have blocked : live a = false ∨ state.dead.get (G.network.cost_residual_network.head a) = true := by
            cases hl : live a <;>
              cases hd : state.dead.get (G.network.cost_residual_network.head a) <;>
              simp_all
          have nextRows := ok.rows.trim _ a remaining row blocked
          have kept := alignment_of_trim G rank layers ok.path state remaining ok.aligned
          have later := ih _ ⟨nextRows, ok.path, kept⟩
          exact ⟨later.invariant, later.found, later.exhausted, later.consistent⟩
      | backtrack a rest remaining stack emptyRow notTarget parentRow =>
          let here := current G source state.stack
          let parent := G.network.cost_residual_network.tail a
          let marked := setDead state here
          have marks := ok.rows.setDead here emptyRow notTarget
          have liveHead : marked.dead.get (G.network.cost_residual_network.head a) = true := by
            have equal : here = G.network.cost_residual_network.head a := by simp [here, stack, current]
            rw [show marked = setDead state here from rfl, setDead_get, if_pos equal]
          have nextRows := marks.trim parent a remaining parentRow (Or.inr liveHead)
          have path : Trail G keep live source (a :: rest) := stack ▸ ok.path
          have earlier := path.previous
          have earlierAligned (b : ResidualLabel m) (hb : b ∈ rest) :
              (marked.rows.get (G.network.cost_residual_network.tail b)).head? = some b :=
            ok.aligned b (stack.symm ▸ List.mem_cons_of_mem _ hb)
          have kept := alignment_of_trim G rank layers earlier.1 marked remaining earlierAligned
          rw [← earlier.2] at kept
          let next := { replaceRow marked parent remaining with stack := rest }
          have nextValid : Valid G keep live source target next := ⟨nextRows.withStack _, earlier.1, kept⟩
          have later := ih next nextValid
          exact ⟨later.invariant, later.found, later.exhausted, later.consistent⟩


/-- A single usable, labelled step in the old layer graph. -/
def OpenStep (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool) (v w : Fin n) : Prop :=
  ∃ a, keep a = true ∧ live a = true ∧ G.network.cost_residual_network.tail a = v ∧
    G.network.cost_residual_network.head a = w

private theorem dead_closed {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {target : Fin n} {state : Cursor n m} (ok : RowsValid G keep live target state)
    {v w : Fin n} (route : Relation.ReflTransGen (OpenStep G keep live) v w)
    (dead : state.dead.get v = true) : state.dead.get w = true := by
  induction route with
  | refl => exact dead
  | tail prior event ih =>
      obtain ⟨a, kept, usable, tail, head⟩ := event
      have inRow := (mem_layerRows G keep _ a).mpr ⟨tail, kept⟩
      have absent : a ∉ state.rows.get (G.network.cost_residual_network.tail a) := by
        rw [tail, ok.deadEmpty _ ih]
        simp
      have h := ok.skipped _ a (tail.symm ▸ inRow) absent
      rw [head] at h
      exact h.resolve_left (fun closed => Bool.false_ne_true (closed.symm.trans usable))

/-- Search with a reusable upper bound on the number of as-yet-unexamined row entries. -/
def search (G : IndexedNetwork n m) (live : ResidualLabel m → Bool) (source target : Fin n)
    (limit budget : Nat) (state : Cursor n m) : Run n m :=
  run G live source target (2 * budget + limit + 1) (restart state)

private theorem stack_bound {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {source : Fin n} {stack : List (ResidualLabel m)} (path : Trail G keep live source stack)
    (rank : Fin n → Nat) (limit : Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1)
    (atMost : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) ≤ limit) :
    stack.length ≤ limit := by
  have length := path.length_rank rank layers
  cases path with
  | nil => simp
  | push path a kept _ _ =>
      have bound := atMost a kept
      change rank (G.network.cost_residual_network.head a) = _ at length
      omega

/-- With cached current arcs, the stack search either returns a genuine old-layer path or
certifies that no such path with positive slack remains. The operation bound debits discarded
row entries and charges each retained stack label at most once in that search.

Math Workspace anchor: h-00ee04de348feb6c -/
theorem search_verified (G : IndexedNetwork n m) (keep live : ResidualLabel m → Bool)
    (source target : Fin n) (rank : Fin n → Nat) (limit budget : Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1)
    (atMost : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) ≤ limit)
    (state : Cursor n m) (valid : Valid G keep live source target state) (hbudget : entries state ≤ budget) :
    let out := search G live source target limit budget state
    Valid G keep live source target out.cursor ∧
      out.moves + 2 * entries out.cursor ≤ 2 * entries state + out.cursor.stack.length ∧
      out.work ≤ 24 * (out.moves + 1) ∧ out.cursor.stack.length ≤ limit ∧
      ((out.reason = .found ∧ current G source out.cursor.stack = target) ∨
        (out.reason = .exhausted ∧ out.cursor.stack = [] ∧
          ¬ Relation.ReflTransGen (OpenStep G keep live) source target)) := by
  let init := restart state
  let count := 2 * budget + limit + 1
  let out := search G live source target limit budget state
  have initValid : Valid G keep live source target init := restart_valid valid (fun _ h => h)
  have cert : Verified G keep live source target out :=
    run_verified G keep live source target rank layers count init initValid
  obtain ⟨hmove, hwork, htime⟩ := run_budget G live source target count init
  change out.moves + 2 * entries out.cursor + 0 ≤ 2 * entries state + out.cursor.stack.length at hmove
  have hdepth : out.cursor.stack.length ≤ limit := stack_bound cert.invariant.path rank limit layers atMost
  have notTime : out.reason ≠ .timeout := by
    intro timeout
    have moves : out.moves = 2 * budget + limit + 1 := htime timeout
    omega
  refine ⟨cert.invariant, by omega, hwork, hdepth, ?_⟩
  cases result : out.reason with
  | found => exact Or.inl ⟨rfl, cert.found result⟩
  | exhausted =>
      obtain ⟨empty, dead⟩ := cert.exhausted result
      refine Or.inr ⟨rfl, empty, fun route => ?_⟩
      exact Bool.false_ne_true (cert.invariant.rows.sinkAlive.symm.trans
        (dead_closed cert.invariant.rows route dead))
  | inconsistent => exact (cert.consistent result).elim
  | timeout => exact (notTime result).elim

/-- The initial layer rows fit the adjacency-table budget used by the loop. -/
theorem initial_entries (G : IndexedNetwork n m) (keep : ResidualLabel m → Bool) :
    entries (initial (layerRows G.preprocess.1 keep)) ≤ 2 * m := by
  rw [← G.preprocess_entries]
  unfold entries
  apply Finset.sum_le_sum
  intro v _
  change ((layerRows G.preprocess.1 keep).get v).length ≤ _
  have h : (layerRows G.preprocess.1 keep).get v = (G.preprocess.1.get v).filter keep := by
    simp [layerRows, Vector.get]
  rw [h]
  exact List.length_filter_le _ _

/-- One recorded search with the actual current cursors retained for the next search.
Its live-label tests are supplied by the phase's current slack values. -/
def CountedSearch (G : IndexedNetwork n m) (keep : ResidualLabel m → Bool)
    (source target : Fin n) (limit budget : Nat) (x y : Cursor n m × Nat) : Prop :=
  ∃ live : ResidualLabel m → Bool,
    Valid G keep live source target x.1 ∧ entries x.1 ≤ budget ∧
      let actual := search G live source target limit budget x.1
      y = (actual.cursor, x.2 + actual.work)

private theorem counted_step (G : IndexedNetwork n m) (keep : ResidualLabel m → Bool)
    (source target : Fin n) (rank : Fin n → Nat) (limit budget : Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1)
    (atMost : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) ≤ limit)
    (x y : Cursor n m × Nat) (h : CountedSearch G keep source target limit budget x y) :
    y.2 + 48 * entries y.1 ≤ x.2 + 48 * entries x.1 + 24 * (limit + 1) := by
  obtain ⟨live, valid, room, rfl⟩ := h
  let actual := search G live source target limit budget x.1
  have checked := search_verified G keep live source target rank limit budget layers atMost x.1 valid room
  have moves : actual.moves + 2 * entries actual.cursor ≤
      2 * entries x.1 + actual.cursor.stack.length := checked.2.1
  have work : actual.work ≤ 24 * (actual.moves + 1) := checked.2.2.1
  have size : actual.cursor.stack.length ≤ limit := checked.2.2.2.1
  change x.2 + actual.work + 48 * entries actual.cursor ≤ _
  omega

/-- Across repeated actual stack searches, the cursor debit telescopes: row entries
are paid for once and each search is charged at most one new stack of length limit.

Math Workspace anchor: h-00ee04de348feb6c -/
theorem phase_search_work (G : IndexedNetwork n m) (keep : ResidualLabel m → Bool)
    (source target : Fin n) (rank : Fin n → Nat) (limit budget : Nat)
    (layers : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) =
      rank (G.network.cost_residual_network.tail a) + 1)
    (atMost : ∀ a, keep a = true → rank (G.network.cost_residual_network.head a) ≤ limit)
    {x y : Cursor n m × Nat} {k : Nat}
    (steps : TransitionRun (CountedSearch G keep source target limit budget) k x y) :
    y.2 + 48 * entries y.1 ≤ x.2 + 48 * entries x.1 + (24 * (limit + 1)) * k := by
  induction steps with
  | nil => simp
  | @cons x mid y k step _ ih =>
      have first := counted_step G keep source target rank limit budget layers atMost x mid step
      rw [Nat.mul_succ]
      omega

/-- Arc selection uses the cached old breadth-first ranks and the original positive residual test. -/
def layerMask {K : Type*} [LT K] [DecidableLT K] [Zero K]
    (G : IndexedNetwork n m) (cap flow : Vector K m) (ranks : Vector Nat n) (limit : Nat)
    (a : ResidualLabel m) : Bool :=
  let tail := G.network.cost_residual_network.tail a
  let head := G.network.cost_residual_network.head a
  IndexedNetwork.residualOpen cap flow a &&
    decide (ranks.get head = ranks.get tail + 1 ∧ ranks.get head ≤ limit)

/-- Exact finite breadth-first ranks give precisely the textbook's old positive layer labels. -/
theorem layerMask_exact (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (source : Fin n) (ranks : Vector Nat n) (limit : Nat) (finite : limit < n)
    (cache : ∀ v, ranks.get v = G.network.residualRank cap.get flow.get source v)
    (a : ResidualLabel m) :
    layerMask G cap flow ranks limit a = true ↔
      G.network.LayeredResidualArc cap.get flow.get source limit a := by
  let v := G.network.cost_residual_network.tail a
  let w := G.network.cost_residual_network.head a
  change (IndexedNetwork.residualOpen cap flow a &&
    decide (ranks.get w = ranks.get v + 1 ∧ ranks.get w ≤ limit)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, IndexedNetwork.residualOpen_eq_true_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨succ, bounded⟩
    have lessV : ranks.get v < n := by omega
    have lessW : ranks.get w < n := by omega
    obtain forever | ⟨k, _, tail⟩ := G.network.residual_distance_infty_or_small cap.get flow.get source v
    · have large : ranks.get v = n := by
        rw [cache, Network.residualRank, forever, Fintype.card_fin]
        rfl
      omega
    · obtain forever | ⟨j, _, head⟩ := G.network.residual_distance_infty_or_small cap.get flow.get source w
      · have large : ranks.get w = n := by
          rw [cache, Network.residualRank, forever, Fintype.card_fin]
          rfl
        omega
      · have hv : ranks.get v = k := by simp [cache, Network.residualRank, tail]
        have hw : ranks.get w = j := by simp [cache, Network.residualRank, head]
        have next : j = k + 1 := by omega
        exact ⟨k, tail, by rwa [← next], by omega⟩
  · rintro ⟨k, tail, head, upper⟩
    change G.network.residual_distance cap.get flow.get source v = (k : ℕ∞) at tail
    change G.network.residual_distance cap.get flow.get source w = ((k + 1 : Nat) : ℕ∞) at head
    have hv : ranks.get v = k := by simp [cache, Network.residualRank, tail]
    have hw : ranks.get w = k + 1 := by
      rw [cache, Network.residualRank, head]
      rfl
    exact ⟨hw.trans (congrArg (· + 1) hv.symm), hw ▸ upper⟩

/-- A phase flow keeps the positive and negative original labels in separate buffers. -/
def phaseValue {K : Type*} (used : Vector K m × Vector K m) : ResidualLabel m → K
  | .inl e => used.1.get e
  | .inr e => used.2.get e

def slackOpen {K : Type*} [Sub K] [LT K] [DecidableLT K]
    (cap flow : Vector K m) (used : Vector K m × Vector K m) : ResidualLabel m → Bool
  | .inl e => decide (used.1.get e < cap.get e - flow.get e)
  | .inr e => decide (used.2.get e < flow.get e)

private theorem slackOpen_iff [DecidableLT ℝ] (cap flow : Vector ℝ m)
    (used : Vector ℝ m × Vector ℝ m) (a : ResidualLabel m) :
    slackOpen cap flow used a = true ↔
      phaseValue used a < Network.cost_residual_capacity (fun _ => 0) cap.get flow.get a := by
  cases a <;> simp [slackOpen, phaseValue, Network.cost_residual_capacity]

/-- With actual old distance ranks and current signed-label flow buffers, the decision and
dead-end certificates refer to the original book's forward-only slack graph.

Math Workspace anchor: h-00ee04de348feb6c -/
theorem search_old_layer (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (used : Vector ℝ m × Vector ℝ m) (ranks : Vector Nat n)
    (source target : Fin n) (limit budget : Nat) (finite : limit < n)
    (cache : ∀ v, ranks.get v = G.network.residualRank cap.get flow.get source v)
    (state : Cursor n m)
    (valid : Valid G (layerMask G cap flow ranks limit) (slackOpen cap flow used) source target state)
    (hbudget : entries state ≤ budget) :
    let keep := layerMask G cap flow ranks limit
    let live := slackOpen cap flow used
    let out := search G live source target limit budget state
    Valid G keep live source target out.cursor ∧
    out.moves + 2 * entries out.cursor ≤ 2 * entries state + out.cursor.stack.length ∧
    out.work ≤ 24 * (out.moves + 1) ∧ out.cursor.stack.length ≤ limit ∧
    ((out.reason = .found ∧ current G source out.cursor.stack = target) ∨
      (out.reason = .exhausted ∧ out.cursor.stack = [] ∧
        ¬ Relation.ReflTransGen (G.network.LayerSlackStep cap.get flow.get source limit (phaseValue used))
          source target)) := by
  let keep := layerMask G cap flow ranks limit
  let live := slackOpen cap flow used
  have rankTest (a : ResidualLabel m) (ha : keep a = true) :
      ranks.get (G.network.cost_residual_network.head a) =
        ranks.get (G.network.cost_residual_network.tail a) + 1 ∧
      ranks.get (G.network.cost_residual_network.head a) ≤ limit := by
    change (IndexedNetwork.residualOpen cap flow a &&
      decide (ranks.get (G.network.cost_residual_network.head a) =
        ranks.get (G.network.cost_residual_network.tail a) + 1 ∧
        ranks.get (G.network.cost_residual_network.head a) ≤ limit)) = true at ha
    rw [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.2
  obtain ⟨hvalid, debit, work, length, found | exhaust⟩ :=
    search_verified G keep live source target ranks.get limit budget
      (fun a h => (rankTest a h).1) (fun a h => (rankTest a h).2) state valid hbudget
  · exact ⟨hvalid, debit, work, length, Or.inl found⟩
  · refine ⟨hvalid, debit, work, length, Or.inr ⟨exhaust.1, exhaust.2.1, fun path => exhaust.2.2 ?_⟩⟩
    apply Relation.ReflTransGen.mono ?_ path
    rintro v w ⟨a, old, tail, head, slack⟩
    exact ⟨a, (layerMask_exact G cap flow source ranks limit finite cache a).mpr old,
      (slackOpen_iff cap flow used a).mpr slack, tail, head⟩

end MathLibrary.NetworkFlow.DinitzCursor
