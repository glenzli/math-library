import MathLibrary.MathematicalComputerScience.BuchiLabelledPaths
import Mathlib.Order.Filter.Finite

/-! The nonempty-language criterion and the precise adjacent bounds for a Büchi lasso. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

open Filter Quiver

variable {α Q : Type*} {M : NFA α Q} {s f : Q}

/-- Math Workspace anchor: h-0a39ab21c6337a27 (loopStates). -/
def loopStates (path : LabelledPath M f f) : ℕ → Q :=
  fun t => labelledVertex path (t % (pathLabels path).length)

/-- Math Workspace anchor: h-0a39ab21c6337a27 (loop_run_steps). -/
theorem loop_run_steps (path : LabelledPath M f f) (positive : 0 < (pathLabels path).length) :
    ∀ t, loopStates path (t + 1) ∈
      M.step (loopStates path t) (repeatWord (pathLabels path) positive t) := by
  intro t
  let period := (pathLabels path).length
  have phaseSmall : t % period < period := Nat.mod_lt _ positive
  have inside : t % period < path.length := by simpa only [period, path_labels_length] using phaseSmall
  have actualStep := path_step_at path inside
  have next : (t + 1) % period = (t % period + 1) % period := (Nat.mod_add_mod t period 1).symm
  have after : labelledVertex path ((t + 1) % period) = labelledVertex path (t % period + 1) := by
    rw [next]
    by_cases beforeReturn : t % period + 1 < period
    · rw [Nat.mod_eq_of_lt beforeReturn]
    · have atReturn : t % period + 1 = period := by omega
      rw [atReturn, Nat.mod_self, labelled_vertex_start]
      change f = labelledVertex path (pathLabels path).length
      rw [path_labels_length, labelled_vertex_finish]
  change labelledVertex path ((t + 1) % period) ∈
    M.step (labelledVertex path (t % period)) ((pathLabels path)[t % period]'phaseSmall)
  rw [after]
  exact actualStep

/-- Math Workspace anchor: h-0a39ab21c6337a27 (accepts_periodic_of_lasso). -/
theorem accepts_periodic_of_lasso (stem : LabelledPath M s f) (loop : LabelledPath M f f)
    (starts : s ∈ M.start) (accepts : f ∈ M.accept) (positive : 0 < (pathLabels loop).length) :
    Accepts M (ultimatelyPeriodic (pathLabels stem) (pathLabels loop) positive) := by
  rw [accepts_iff_unbounded_visits]
  have joins : loopStates loop 0 = f := by simp [loopStates, labelled_vertex_start]
  refine ⟨prependRun stem (loopStates loop), ?_,
    prepend_run_steps stem joins (loop_run_steps loop positive), ?_⟩
  · rw [prepend_run_initial stem _ joins]
    exact starts
  · intro N
    let period := (pathLabels loop).length
    have enough : N ≤ period * N := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right N (Nat.succ_le_of_lt positive)
    refine ⟨stem.length + period * N, by omega, ?_⟩
    rw [prepend_run_after]
    simpa [loopStates, period, labelled_vertex_start] using accepts

/-- Math Workspace anchor: h-0a39ab21c6337a27 (HasAcceptingCycle). -/
def HasAcceptingCycle (M : NFA α Q) : Prop :=
  ∃ s ∈ M.start, ∃ f ∈ M.accept, Nonempty (LabelledPath M s f) ∧ ∃ loop : LabelledPath M f f, 0 < loop.length

variable [Fintype Q]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (exists_accepting_cycle). -/
theorem exists_accepting_cycle (word : InfiniteWord α) (accepted : Accepts M word) :
    HasAcceptingCycle M := by
  obtain ⟨states, run, visits⟩ := accepted
  have often : ∃ᶠ t in atTop, ∃ f ∈ M.accept, states t = f :=
    visits.mono (fun t member => ⟨states t, member, rfl⟩)
  obtain ⟨f, final, repeats⟩ := (Set.toFinite M.accept).frequently_exists.mp often
  obtain ⟨i, _, first⟩ := Filter.frequently_atTop.mp repeats 0
  obtain ⟨j, later, second⟩ := Filter.frequently_atTop.mp repeats (i + 1)
  have endStem : states (0 + i) = f := by simpa using first
  have endLoop : states (i + (j - i)) = f := by rw [Nat.add_sub_of_le (by omega), second]
  let stem : LabelledPath M (states 0) f :=
    @pathWithEndpoints (TransitionState M) (transitionQuiver M) _ _ _ _ rfl endStem
      (runSegment word states run.2 0 i)
  let loop : LabelledPath M f f :=
    @pathWithEndpoints (TransitionState M) (transitionQuiver M) _ _ _ _ first endLoop
      (runSegment word states run.2 i (j - i))
  refine ⟨states 0, run.1, f, final, ⟨stem⟩, loop, ?_⟩
  simpa only [loop, path_with_endpoints_length, run_segment_length] using (show 0 < j - i by omega)

/-- Math Workspace anchor: h-0a39ab21c6337a27 (nonempty_iff_accepting_cycle). -/
theorem nonempty_iff_accepting_cycle :
    (∃ word : InfiniteWord α, Accepts M word) ↔ HasAcceptingCycle M := by
  constructor
  · rintro ⟨word, accepted⟩
    exact exists_accepting_cycle word accepted
  · rintro ⟨start, initial, finish, final, ⟨stem⟩, loop, positive⟩
    have periodPositive : 0 < (pathLabels loop).length := by simpa only [path_labels_length] using positive
    exact ⟨_, accepts_periodic_of_lasso stem loop initial final periodPositive⟩

/-- Math Workspace anchor: h-0a39ab21c6337a27 (HasBoundedPeriodicWord). -/
def HasBoundedPeriodicWord (M : NFA α Q) [Fintype Q] : Prop :=
  ∃ stem period : List α, ∃ positive : 0 < period.length,
    stem.length ≤ Fintype.card Q - 1 ∧ period.length ≤ Fintype.card Q ∧
      Accepts M (ultimatelyPeriodic stem period positive)

/-- Math Workspace anchor: h-0a39ab21c6337a27 (bounded_periodic_word_of_cycle). -/
theorem bounded_periodic_word_of_cycle (lasso : HasAcceptingCycle M) : HasBoundedPeriodicWord M := by
  obtain ⟨start, initial, finish, final, reachable, closed⟩ := lasso
  obtain ⟨stem, stemBound⟩ := short_path_of_reachable reachable
  obtain ⟨loop, positive, loopBound⟩ := short_positive_closed_walk closed
  have periodPositive : 0 < (pathLabels loop).length := by simpa only [path_labels_length] using positive
  exact ⟨pathLabels stem, pathLabels loop, periodPositive,
    by simpa only [path_labels_length, transition_state_card] using stemBound,
    by simpa only [path_labels_length, transition_state_card] using loopBound,
    accepts_periodic_of_lasso stem loop initial final periodPositive⟩

/-- Math Workspace anchor: h-0a39ab21c6337a27 (nonempty_iff_bounded_periodic). -/
theorem nonempty_iff_bounded_periodic :
    (∃ word : InfiniteWord α, Accepts M word) ↔ HasBoundedPeriodicWord M := by
  constructor
  · intro nonempty
    exact bounded_periodic_word_of_cycle (nonempty_iff_accepting_cycle.mp nonempty)
  · rintro ⟨stem, period, positive, _, _, accepts⟩
    exact ⟨ultimatelyPeriodic stem period positive, accepts⟩

end MathLibrary.MathematicalComputerScience.Buchi
