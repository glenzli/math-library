import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-! # Shortest-path potentials for finite weighted directed graphs

The edge-typed Mathlib paths retain arrow identity even for parallel arcs. Starting at any
vertex with initial cost zero gives the same distance problem as adding a zero-cost super-source.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow

open Quiver

variable {V : Type*} [Quiver V]

/-- A nonempty closed path with no repeated vertices apart from its first and last vertex.

Math Workspace anchor: h-38cedf815566614a -/
def DirectedCycle {v : V} (p : Path v v) : Prop :=
  0 < p.length ∧ p.vertices.tail.Nodup

/-- The cost of each directed cycle is nonnegative.

Math Workspace anchor: h-38cedf815566614a -/
def NoNegativeCycles (cost : ∀ {v w : V}, (v ⟶ w) → ℝ) : Prop :=
  ∀ {v : V} (p : Path v v), DirectedCycle p → 0 ≤ p.addWeight cost

private theorem cycle_of_simple_return {v w : V} (p : Path w v) (e : v ⟶ w)
    (simple : p.vertices.Nodup) : DirectedCycle (p.cons e) := by
  have split : w :: p.vertices.tail = p.vertices := by
    calc
      _ = p.vertices.head p.vertices_ne_nil :: p.vertices.tail := by
        rw [p.vertices_head_eq p.vertices_ne_nil]
      _ = p.vertices := List.cons_head_tail p.vertices_ne_nil
  have rotate : (p.vertices.tail ++ [w]).Nodup :=
    List.nodup_append_comm.mp (show ([w] ++ p.vertices.tail).Nodup by simpa [split] using simple)
  refine ⟨by simp, ?_⟩
  rw [Path.vertices_cons, List.concat_eq_append, ← split]
  exact rotate

/-- In the absence of negative cycles a path can be made simple without increasing its cost.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem exists_simple_path_le_weight {cost : ∀ {v w : V}, (v ⟶ w) → ℝ}
    (hn : NoNegativeCycles cost) {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.vertices.Nodup ∧ q.addWeight cost ≤ p.addWeight cost := by
  classical
  induction p with
  | nil => exact ⟨Path.nil, by simp, le_rfl⟩
  | @cons v w p e ih =>
      obtain ⟨q, simple, cheaper⟩ := ih
      by_cases repeated : w ∈ q.vertices
      · obtain ⟨initial, suffix, rfl⟩ := q.exists_eq_comp_of_mem_vertices repeated
        have parts : (initial.vertices.dropLast ++ suffix.vertices).Nodup := by simpa using simple
        have tail_simple : suffix.vertices.Nodup := parts.of_append_right
        have first_simple : initial.vertices.Nodup := by
          have included : List.Sublist (initial.vertices.dropLast ++ [w])
              (initial.vertices.dropLast ++ suffix.vertices) :=
            (List.singleton_sublist.mpr suffix.start_mem_vertices).append_left _
          rw [← initial.dropLast_append_end_eq]
          exact parts.sublist included
        have cycle_value := hn (suffix.cons e) (cycle_of_simple_return suffix e tail_simple)
        refine ⟨initial, first_simple, ?_⟩
        simp only [Path.addWeight_comp, Path.addWeight_cons] at cycle_value cheaper ⊢
        linarith
      · refine ⟨q.cons e, ?_, ?_⟩
        · simp [List.concat_eq_append, List.nodup_append, simple]
          exact fun a ha he => repeated (he ▸ ha)
        · rw [Path.addWeight_cons, Path.addWeight_cons]
          linarith

private def short_path_weights (cost : ∀ {v w : V}, (v ⟶ w) → ℝ) (k : ℕ) (t : V) : Set ℝ :=
  {x | ∃ (s : V) (p : Path s t), p.length ≤ k ∧ p.addWeight cost = x}

private theorem finite_short_path_weights [Finite V] [∀ v w : V, Finite (v ⟶ w)]
    (cost : ∀ {v w : V}, (v ⟶ w) → ℝ) (k : ℕ) (t : V) :
    (short_path_weights cost k t).Finite := by
  induction k generalizing t with
  | zero =>
      apply (Set.finite_singleton (0 : ℝ)).subset
      rintro x ⟨s, p, hp, rfl⟩
      cases p with
      | nil => simp
      | cons p e => simp at hp
  | succ k ih =>
      have finite_extensions :
          (⋃ v : V, ⋃ e : v ⟶ t, (fun x : ℝ => x + cost e) '' short_path_weights cost k v).Finite :=
        Set.finite_iUnion fun v => Set.finite_iUnion fun e => (ih v).image _
      apply ((Set.finite_singleton (0 : ℝ)).union finite_extensions).subset
      rintro x ⟨s, p, hp, rfl⟩
      cases p with
      | nil => exact Or.inl (by simp)
      | @cons v t p e =>
          apply Or.inr
          refine Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨e, ?_⟩⟩
          exact ⟨p.addWeight cost, ⟨s, p, Nat.le_of_succ_le_succ hp, rfl⟩, by simp⟩

/-- A potential with nonnegative reduced costs bounds every path cost below by the endpoint
potential difference. -/
theorem potential_difference_le_path_cost {cost : ∀ {v w : V}, (v ⟶ w) → ℝ}
    {potential : V → ℝ} (nonnegative : ∀ {v w : V} (e : v ⟶ w),
      0 ≤ cost e + potential v - potential w) {a b : V} (p : Path a b) :
    potential b - potential a ≤ p.addWeight cost := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [Path.addWeight_cons]
      linarith [nonnegative e]

/-- The absence of negative directed cycles is equivalent to the existence of a potential making
every reduced arrow cost nonnegative. The proof takes minima over a finite set of path costs.

Math Workspace anchor: h-2dbe16b2cec2d92f -/
theorem exists_potential_iff_no_negative_cycles [Fintype V]
    [∀ v w : V, Finite (v ⟶ w)] (cost : ∀ {v w : V}, (v ⟶ w) → ℝ) :
    (∃ potential : V → ℝ, ∀ {v w : V} (e : v ⟶ w),
      0 ≤ cost e + potential v - potential w) ↔ NoNegativeCycles cost := by
  classical
  constructor
  · rintro ⟨p, hp⟩ v q _
    simpa using potential_difference_le_path_cost hp q
  · intro no_negative
    let n := Fintype.card V
    have least (t : V) : ∃ x, x ∈ short_path_weights cost n t ∧
        ∀ y ∈ short_path_weights cost n t, x ≤ y := by
      have hn : (short_path_weights cost n t).Nonempty :=
        ⟨0, t, Path.nil, Nat.zero_le n, by simp⟩
      exact Set.exists_min_image _ id (finite_short_path_weights cost n t) hn
    choose potential realized minimal using least
    refine ⟨potential, fun {v w} e => ?_⟩
    obtain ⟨start, p, _, hp⟩ := realized v
    obtain ⟨q, simple, cheaper⟩ := exists_simple_path_le_weight no_negative (p.cons e)
    have card_eq : q.vertices.toFinset.card = q.vertices.length :=
      List.toFinset_card_of_nodup simple
    have bound := Finset.card_le_univ q.vertices.toFinset
    rw [card_eq, Path.vertices_length] at bound
    have qlen : q.length ≤ n := (Nat.le_succ q.length).trans bound
    have lower := minimal w (q.addWeight cost) ⟨start, q, qlen, rfl⟩
    rw [Path.addWeight_cons, hp] at cheaper
    linarith

end MathLibrary.NetworkFlow
