import MathLibrary.MathematicalComputerScience.BuchiLasso
import Mathlib.Data.Nat.ModEq

/-! The phase graph recognizes the specified ultimately periodic input. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

variable {α Q : Type*}

/-- Math Workspace anchor: h-242fa4eb26135e5f (phaseMachine). -/
def phaseMachine (M : NFA α Q) (stem period : List α) : NFA Unit (Q × Fin period.length) where
  start := {v | v.1 ∈ M.eval stem ∧ v.2.val = 0}
  accept := {v | v.1 ∈ M.accept}
  step v _ := {w | w.1 ∈ M.step v.1 period[v.2.val] ∧ w.2.val = (v.2.val + 1) % period.length}

/-- Math Workspace anchor: h-242fa4eb26135e5f (phaseAt). -/
def phaseAt {period : List α} (positive : 0 < period.length) (t : ℕ) : Fin period.length :=
  ⟨t % period.length, Nat.mod_lt t positive⟩

/-- Math Workspace anchor: h-242fa4eb26135e5f (phase_at_next). -/
theorem phase_at_next {period : List α} (positive : 0 < period.length) (t : ℕ) :
    (phaseAt positive (t + 1)).val = ((phaseAt positive t).val + 1) % period.length :=
  (Nat.mod_add_mod t period.length 1).symm

private theorem stem_reached (M : NFA α Q) (stem period : List α) (positive : 0 < period.length)
    {states : ℕ → Q} (run : IsRun M (ultimatelyPeriodic stem period positive) states) :
    states stem.length ∈ M.eval stem := by
  let path := runSegment (ultimatelyPeriodic stem period positive) states run.2 0 stem.length
  have exactLabels : pathLabels path = stem := by
    unfold path
    rw [run_segment_labels]
    calc
      _ = List.ofFn (fun i : Fin stem.length => stem[i.val]) := by
        apply congrArg List.ofFn
        funext i
        simpa only [Nat.zero_add, ultimatelyPeriodic] using
          prepend_before stem (repeatWord period positive) i.isLt
      _ = stem := List.ofFn_getElem
  simpa only [Nat.zero_add, exactLabels] using path_end_mem_eval path run.1

/-- Math Workspace anchor: h-242fa4eb26135e5f (phase_accepts_iff). -/
theorem phase_accepts_iff (M : NFA α Q) (stem period : List α) (positive : 0 < period.length) :
    Accepts M (ultimatelyPeriodic stem period positive) ↔
      Accepts (phaseMachine M stem period) (fun _ => ()) := by
  simp only [accepts_iff_unbounded_visits]
  constructor
  · rintro ⟨states, initial, moves, often⟩
    let times : ℕ → Q × Fin period.length := fun t => (states (stem.length + t), phaseAt positive t)
    refine ⟨times, ⟨stem_reached M stem period positive ⟨initial, moves⟩, rfl⟩, ?_, ?_⟩
    · intro t
      have letter := prepend_after stem (repeatWord period positive) t
      have edge := moves (stem.length + t)
      change ultimatelyPeriodic stem period positive (stem.length + t) = _ at letter
      rw [letter, Nat.add_assoc] at edge
      exact ⟨edge, phase_at_next positive t⟩
    · intro N
      obtain ⟨atTime, late, final⟩ := often (stem.length + N)
      refine ⟨atTime - stem.length, by omega, ?_⟩
      change states (stem.length + (atTime - stem.length)) ∈ M.accept
      rwa [Nat.add_sub_of_le (by omega : stem.length ≤ atTime)]
  · rintro ⟨times, initial, moves, often⟩
    have phases (t : ℕ) : (times t).2 = phaseAt positive t := by
      induction t with
      | zero => exact Fin.ext initial.2
      | succ t ih =>
        apply Fin.ext
        have stepPhase : (times (t + 1)).2.val = ((times t).2.val + 1) % period.length := (moves t).2
        rw [stepPhase, ih, phase_at_next]
    let tail : ℕ → Q := fun t => (times t).1
    have tailMoves (t : ℕ) : tail (t + 1) ∈ M.step (tail t) (repeatWord period positive t) := by
      have stepLetter : tail (t + 1) ∈ M.step (tail t) period[(times t).2.val] := (moves t).1
      simpa only [phases t, phaseAt, repeatWord] using stepLetter
    have reaches : tail 0 ∈ M.eval stem := initial.1
    obtain ⟨start, initialState, pathInEval⟩ := NFA.mem_evalFrom_iff_exists.mp reaches
    obtain ⟨finitePath⟩ := NFA.mem_evalFrom_iff_nonempty_path.mp pathInEval
    let path := ofNFAPath finitePath
    have labels : pathLabels path = stem := of_nfa_path_labels finitePath
    refine ⟨prependRun path tail, ?_, ?_, ?_⟩
    · rw [prepend_run_initial path tail rfl]
      exact initialState
    · simpa only [ultimatelyPeriodic, labels] using prepend_run_steps path rfl tailMoves
    · intro N
      obtain ⟨t, late, final⟩ := often N
      refine ⟨path.length + t, by omega, ?_⟩
      rw [prepend_run_after]
      exact final

/-- Math Workspace anchor: h-242fa4eb26135e5f (phase_cycle_criterion). -/
theorem phase_cycle_criterion (M : NFA α Q) [Fintype Q] (stem period : List α) (positive : 0 < period.length) :
    Accepts M (ultimatelyPeriodic stem period positive) ↔ HasAcceptingCycle (phaseMachine M stem period) := by
  rw [phase_accepts_iff]
  constructor
  · exact fun accepted => exists_accepting_cycle _ accepted
  · intro cycle
    obtain ⟨word, accepted⟩ := (nonempty_iff_accepting_cycle (M := phaseMachine M stem period)).mpr cycle
    have same : word = fun _ => () := funext fun t => Subsingleton.elim (word t) ()
    exact same ▸ accepted

/-- Math Workspace anchor: h-242fa4eb26135e5f (phase_path_advance). -/
theorem phase_path_advance {M : NFA α Q} {stem period : List α} {s t : Q × Fin period.length}
    (path : LabelledPath (phaseMachine M stem period) s t) :
    Nat.ModEq period.length t.2.val (s.2.val + path.length) := by
  induction path with
  | nil => rfl
  | @cons middle last path edge ih =>
    have next : (last : Q × Fin period.length).2.val =
        ((middle : Q × Fin period.length).2.val + 1) % period.length := edge.property.2
    have edgeMod : Nat.ModEq period.length (last : Q × Fin period.length).2.val
        ((middle : Q × Fin period.length).2.val + 1) := by
      rw [next]
      exact Nat.mod_mod _ _
    exact edgeMod.trans (by simpa only [Nat.add_assoc] using ih.add_right 1)

/-- Math Workspace anchor: h-242fa4eb26135e5f (phase_loop_length_multiple). -/
theorem phase_loop_length_multiple {M : NFA α Q} {stem period : List α} {s : Q × Fin period.length}
    (loop : LabelledPath (phaseMachine M stem period) s s) : period.length ∣ loop.length := by
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' s.2.val
  simpa only [Nat.add_zero] using (phase_path_advance loop).symm

end MathLibrary.MathematicalComputerScience.Buchi
