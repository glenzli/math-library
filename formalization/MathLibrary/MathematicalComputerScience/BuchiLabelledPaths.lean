import MathLibrary.MathematicalComputerScience.BuchiInfiniteRuns
import MathLibrary.MathematicalComputerScience.BuchiPathBounds

/-! The directed quiver of an NFA retains the input letter of every edge. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

open Quiver

variable {α Q : Type*}

/-- Math Workspace anchor: h-0a39ab21c6337a27 (TransitionState). -/
def TransitionState (_ : NFA α Q) := Q

instance transitionStateFinite (M : NFA α Q) [Fintype Q] : Fintype (TransitionState M) :=
  inferInstanceAs (Fintype Q)

/-- Math Workspace anchor: h-0a39ab21c6337a27 (transition_state_card). -/
theorem transition_state_card (M : NFA α Q) [Fintype Q] :
    Fintype.card (TransitionState M) = Fintype.card Q := rfl

instance transitionQuiver (M : NFA α Q) : Quiver (TransitionState M) :=
  ⟨fun s t => {a : α // (t : Q) ∈ M.step (s : Q) a}⟩

/-- Math Workspace anchor: h-0a39ab21c6337a27 (LabelledPath). -/
abbrev LabelledPath (M : NFA α Q) (start finish : Q) :=
  @Path (TransitionState M) (transitionQuiver M) start finish

variable {M : NFA α Q} {s f : TransitionState M}

/-- Math Workspace anchor: h-0a39ab21c6337a27 (pathLabels). -/
def pathLabels {start finish : TransitionState M} : Path start finish → List α
  | .nil => []
  | .cons prefixPath edge => pathLabels prefixPath ++ [edge.val]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (path_labels_length). -/
theorem path_labels_length (p : LabelledPath M s f) : (pathLabels p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p edge ih =>
    change (pathLabels p ++ [edge.val]).length = @Path.length (TransitionState M) (transitionQuiver M) _ _ p + 1
    simp [ih]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (path_labels_comp). -/
theorem path_labels_comp {q : TransitionState M} (first : LabelledPath M s q) (second : LabelledPath M q f) :
    pathLabels (first.comp second) = pathLabels first ++ pathLabels second := by
  induction second with
  | nil => change pathLabels first = pathLabels first ++ []; simp
  | cons p edge ih =>
    change pathLabels (first.comp p) ++ [edge.val] = pathLabels first ++ (pathLabels p ++ [edge.val])
    rw [ih, List.append_assoc]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (labelledVertex). -/
def labelledVertex (path : LabelledPath M s f) (i : ℕ) : Q :=
  @vertexAt (TransitionState M) (transitionQuiver M) s f path i

/-- Math Workspace anchor: h-0a39ab21c6337a27 (labelled_vertex_start). -/
theorem labelled_vertex_start (path : LabelledPath M s f) : labelledVertex path 0 = s :=
  vertex_at_start path

/-- Math Workspace anchor: h-0a39ab21c6337a27 (labelled_vertex_finish). -/
theorem labelled_vertex_finish (path : LabelledPath M s f) : labelledVertex path path.length = f :=
  vertex_at_finish path

private theorem vertex_at_cons_before {q : TransitionState M} (p : LabelledPath M s q)
    (edge : {a : α // f ∈ M.step q a}) {i : ℕ} (inside : i ≤ p.length) :
    labelledVertex (p.cons edge) i = labelledVertex p i := by
  have oldBound : i < p.vertices.length := by rw [Path.vertices_length]; omega
  simp only [labelledVertex, vertexAt, Path.vertices_cons, List.concat_eq_append,
    List.getD_eq_getElem?_getD, List.getElem?_append_left oldBound, List.getElem?_eq_getElem oldBound, Option.getD_some]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (path_step_at). -/
theorem path_step_at (p : LabelledPath M s f) {i : ℕ} (inside : i < p.length) :
    labelledVertex p (i + 1) ∈ M.step (labelledVertex p i)
      ((pathLabels p)[i]'(by simpa only [path_labels_length] using inside)) := by
  induction p generalizing i with
  | nil => change i < 0 at inside; omega
  | @cons q f p edge ih =>
    let pre : LabelledPath M s q := p
    let arrow : {a : α // f ∈ M.step q a} := edge
    have fits : i < pre.length + 1 := inside
    by_cases before : i < pre.length
    · rw [vertex_at_cons_before pre arrow (Nat.succ_le_of_lt before),
        vertex_at_cons_before pre arrow (Nat.le_of_lt before)]
      change labelledVertex pre (i + 1) ∈ M.step (labelledVertex pre i) ((pathLabels pre ++ [arrow.val])[i]'(by
        simp only [List.length_append, path_labels_length, List.length_cons, List.length_nil]; omega))
      rw [List.getElem_append_left (by simpa only [path_labels_length] using before)]
      exact ih before
    · have atEnd : i = pre.length := by omega
      subst i
      rw [vertex_at_cons_before pre arrow (Nat.le_refl _), labelled_vertex_finish pre]
      change labelledVertex (pre.cons arrow) (pre.cons arrow).length ∈
        M.step q ((pathLabels pre ++ [arrow.val])[pre.length]'(by simp [path_labels_length]))
      rw [labelled_vertex_finish, List.getElem_append_right (by simp [path_labels_length])]
      simpa [path_labels_length] using arrow.property

/-- Math Workspace anchor: h-0a39ab21c6337a27 (runSegment). -/
def runSegment (word : InfiniteWord α) (states : ℕ → Q)
    (moves : ∀ t, states (t + 1) ∈ M.step (states t) (word t)) (offset : ℕ) :
    (length : ℕ) → LabelledPath M (states offset) (states (offset + length))
  | 0 => .nil
  | n + 1 => .cons (runSegment word states moves offset n) ⟨word (offset + n), moves (offset + n)⟩

/-- Math Workspace anchor: h-0a39ab21c6337a27 (run_segment_length). -/
theorem run_segment_length (word : InfiniteWord α) (states : ℕ → Q)
    (moves : ∀ t, states (t + 1) ∈ M.step (states t) (word t)) (offset length : ℕ) :
    (runSegment word states moves offset length).length = length := by
  induction length with
  | zero => rfl
  | succ n ih => simp [runSegment, ih]

/-- Math Workspace anchor: h-242fa4eb26135e5f (run_segment_labels). -/
theorem run_segment_labels (word : InfiniteWord α) (states : ℕ → Q)
    (moves : ∀ t, states (t + 1) ∈ M.step (states t) (word t)) (offset length : ℕ) :
    pathLabels (runSegment word states moves offset length) = List.ofFn (fun i : Fin length => word (offset + i.val)) := by
  induction length with
  | zero => simp [runSegment, pathLabels]
  | succ n ih =>
    rw [runSegment, pathLabels, ih, List.ofFn_succ_last]
    rfl

/-- Math Workspace anchor: h-242fa4eb26135e5f (ofNFAPath). -/
def ofNFAPath : {start finish : Q} → {word : List α} → M.Path start finish word → LabelledPath M start finish
  | _, _, _, .nil _ => .nil
  | _, _, _, .cons next current _ a _ moves tail =>
    ((Path.nil : LabelledPath M current current).cons (⟨a, moves⟩ : {b : α // next ∈ M.step current b})).comp
      (ofNFAPath tail)

/-- Math Workspace anchor: h-242fa4eb26135e5f (of_nfa_path_labels). -/
theorem of_nfa_path_labels {word : List α} (p : M.Path s f word) : pathLabels (ofNFAPath p) = word := by
  induction p with
  | nil => rfl
  | cons next current last a rest moves tail ih =>
    let edge : LabelledPath M current next :=
      (Path.nil : LabelledPath M current current).cons ⟨a, moves⟩
    change pathLabels (edge.comp (ofNFAPath tail)) = a :: rest
    rw [path_labels_comp, ih]
    rfl

/-- Math Workspace anchor: h-242fa4eb26135e5f (path_end_mem_evalFrom). -/
theorem path_end_mem_evalFrom (p : LabelledPath M s f) :
    f ∈ M.evalFrom {s} (pathLabels p) := by
  induction p with
  | nil => exact (show (s : Q) ∈ ({(s : Q)} : Set Q) from rfl)
  | @cons q f p edge ih =>
    change f ∈ M.evalFrom {s} (pathLabels p ++ [edge.val])
    rw [NFA.evalFrom_append, NFA.evalFrom_cons, NFA.evalFrom_nil]
    exact (NFA.mem_stepSet (M := M)).mpr ⟨q, ih, edge.property⟩

/-- Math Workspace anchor: h-242fa4eb26135e5f (path_end_mem_eval). -/
theorem path_end_mem_eval (p : LabelledPath M s f) (starts : s ∈ M.start) :
    f ∈ M.eval (pathLabels p) :=
  NFA.mem_evalFrom_iff_exists.mpr ⟨s, starts, path_end_mem_evalFrom p⟩

/-- Math Workspace anchor: h-0a39ab21c6337a27 (prependRun). -/
def prependRun (path : LabelledPath M s f) (tail : ℕ → Q) : ℕ → Q :=
  prepend path.vertices.dropLast tail

/-- Math Workspace anchor: h-0a39ab21c6337a27 (prepend_run_before). -/
theorem prepend_run_before (path : LabelledPath M s f) (tail : ℕ → Q) {t : ℕ} (early : t < path.length) :
    prependRun path tail t = labelledVertex path t := by
  have before : t < path.vertices.dropLast.length := by simpa [Path.vertices_length] using early
  calc
    _ = path.vertices.dropLast[t] := @prepend_before Q path.vertices.dropLast tail t before
    _ = path.vertices[t]'(by simp [Path.vertices_length]; omega) := List.getElem_dropLast before
    _ = _ := (vertex_at_index path _).symm

/-- Math Workspace anchor: h-0a39ab21c6337a27 (prepend_run_after). -/
theorem prepend_run_after (path : LabelledPath M s f) (tail : ℕ → Q) (offset : ℕ) :
    prependRun path tail (path.length + offset) = tail offset := by
  simpa only [prependRun, List.length_dropLast, Path.vertices_length, Nat.add_sub_cancel] using
    prepend_after path.vertices.dropLast tail offset

/-- Math Workspace anchor: h-0a39ab21c6337a27 (prepend_run_initial). -/
theorem prepend_run_initial (path : LabelledPath M s f) (tail : ℕ → Q) (joined : tail 0 = f) :
    prependRun path tail 0 = s := by
  by_cases positive : 0 < path.length
  · rw [prepend_run_before _ _ positive, labelled_vertex_start]
  · have empty : path.length = 0 := by omega
    have same := Path.eq_of_length_zero path empty
    simpa only [empty, Nat.zero_add, joined, ← same] using prepend_run_after path tail 0

/-- Math Workspace anchor: h-0a39ab21c6337a27 (prepend_run_steps). -/
theorem prepend_run_steps (path : LabelledPath M s f) {tailWord : InfiniteWord α} {tail : ℕ → Q}
    (joined : tail 0 = f)
    (tailMoves : ∀ t, tail (t + 1) ∈ M.step (tail t) (tailWord t)) :
    ∀ t, prependRun path tail (t + 1) ∈
      M.step (prependRun path tail t) (prepend (pathLabels path) tailWord t) := by
  intro t
  by_cases early : t < path.length
  · rw [prepend_run_before _ _ early, prepend_before _ _ (by simpa only [path_labels_length] using early)]
    by_cases beforeBoundary : t + 1 < path.length
    · rw [prepend_run_before _ _ beforeBoundary]
      exact path_step_at path early
    · have atBoundary : t + 1 = path.length := by omega
      have next : prependRun path tail (t + 1) = labelledVertex path (t + 1) := by
        rw [atBoundary, labelled_vertex_finish]
        simpa only [Nat.add_zero, joined] using prepend_run_after path tail 0
      rw [next]
      exact path_step_at path early
  · have offset : path.length + (t - path.length) = t := by omega
    have nextOffset : path.length + (t - path.length + 1) = t + 1 := by omega
    have readTail : prepend (pathLabels path) tailWord t = tailWord (t - path.length) := by
      simpa only [path_labels_length, offset] using prepend_after (pathLabels path) tailWord (t - path.length)
    have current : prependRun path tail t = tail (t - path.length) := by
      simpa only [offset] using prepend_run_after path tail (t - path.length)
    have next : prependRun path tail (t + 1) = tail (t - path.length + 1) := by
      simpa only [nextOffset] using prepend_run_after path tail (t - path.length + 1)
    rw [current, next, readTail]
    exact tailMoves (t - path.length)

end MathLibrary.MathematicalComputerScience.Buchi
