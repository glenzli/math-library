import MathLibrary.MathematicalComputerScience.StablePartitionDFA
import MathLibrary.MathematicalComputerScience.ResidualLanguageExamples

/-!
# Two examples of the refinement bound

One partition is stable at the initial round because an independent bit never
affects acceptance. A five-state unary chain requires all three rounds allowed
by the general bound.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

def independent_bit_flips : DFA Bool (Bool × Bool) where
  start := (false, false)
  step := fun q a => if a then (q.1, !q.2) else (!q.1, q.2)
  accept := {q | q.1 = false}

def first_bit_flip : DFA Bool Bool where
  start := false
  step := fun q a => if a then q else !q
  accept := {q | q = false}

theorem bit_flips_initial_partition (p q : Bool × Bool) :
    SameThrough independent_bit_flips 0 p q ↔ p.1 = q.1 := by
  rw [same_through_zero_iff]
  change (p.1 = false ↔ q.1 = false) ↔ p.1 = q.1
  cases p.1 <;> cases q.1 <;> simp

/-- Math Workspace anchor: h-85d652ed6c65566a (Independent second-bit flips do not refine the partition). -/
theorem bit_flips_first_round (p q : Bool × Bool) :
    SameThrough independent_bit_flips 1 p q ↔ p.1 = q.1 := by
  constructor
  · exact fun result => (bit_flips_initial_partition p q).mp
      (same_through_of_le independent_bit_flips (by decide) result)
  · intro first
    apply (same_through_succ_iff independent_bit_flips 0 p q).mpr
    refine ⟨(same_through_zero_iff _ _ _).mp ((bit_flips_initial_partition p q).mpr first), ?_⟩
    intro a
    apply (bit_flips_initial_partition _ _).mpr
    change (if a then (p.1, !p.2) else (!p.1, p.2)).1 =
      (if a then (q.1, !q.2) else (!q.1, q.2)).1
    rw [first]
    cases a <;> rfl

theorem bit_flips_stable_initial_round : StableRefinement independent_bit_flips 0 :=
  fun p q same => (bit_flips_first_round p q).mpr ((bit_flips_initial_partition p q).mp same)

theorem bit_flips_first_bit_eval (word : List Bool) :
    (independent_bit_flips.eval word).1 = first_bit_flip.eval word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ← ih]
    cases a <;> rfl

/-- Math Workspace anchor: h-85d652ed6c65566a (The first-bit machine is minimal). -/
theorem bit_flips_minimal_first_bit :
    independent_bit_flips.accepts = first_bit_flip.accepts ∧
      Nat.card (Set.range independent_bit_flips.accepts.leftQuotient) = 2 := by
  have languages : independent_bit_flips.accepts = first_bit_flip.accepts := by
    ext word
    change (independent_bit_flips.eval word).1 = false ↔ first_bit_flip.eval word = false
    rw [bit_flips_first_bit_eval]
  refine ⟨languages, ?_⟩
  rw [languages, residual_card_of_reachable_distinct]
  · simp
  · intro q
    cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩
  · intro q r eq
    have flags : q = false ↔ r = false :=
      Iff.of_eq (congrArg (fun L : Language Bool => ([] : List Bool) ∈ L) eq)
    cases q <;> cases r <;> simp_all

def unary_five_chain : DFA Unit (Fin 5) where
  start := 0
  step := fun q _ => ⟨min (q.val + 1) 4, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)⟩
  accept := {4}

theorem unary_five_chain_eval (q : Fin 5) (word : List Unit) :
    (unary_five_chain.evalFrom q word).val = min (q.val + word.length) 4 := by
  induction word using List.reverseRecOn with
  | nil =>
    change q.val = min (q.val + 0) 4
    rw [Nat.add_zero, Nat.min_eq_left (by have := q.isLt; omega)]
  | append_singleton word a ih =>
    rw [DFA.evalFrom_append_singleton]
    change min ((unary_five_chain.evalFrom q word).val + 1) 4 = min (q.val + (word ++ [a]).length) 4
    rw [ih]
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
    by_cases within : q.val + word.length ≤ 4
    · rw [Nat.min_eq_left within]
    · rw [Nat.min_eq_right (by omega : 4 ≤ q.val + word.length)]
      rw [Nat.min_eq_right (by omega : 4 ≤ q.val + word.length + 1)]
      rfl

theorem unary_five_chain_accepts_from (q : Fin 5) (word : List Unit) :
    word ∈ unary_five_chain.acceptsFrom q ↔ 4 ≤ q.val + word.length := by
  change unary_five_chain.evalFrom q word = 4 ↔ _
  rw [← Fin.val_inj, unary_five_chain_eval]
  change min (q.val + word.length) 4 = 4 ↔ 4 ≤ q.val + word.length
  omega

theorem unary_five_chain_all_states_reachable : Function.Surjective unary_five_chain.eval := by
  intro q
  refine ⟨List.replicate q.val (), ?_⟩
  apply Fin.ext
  change (unary_five_chain.evalFrom 0 _).val = q.val
  rw [unary_five_chain_eval, List.length_replicate]
  change min (0 + q.val) 4 = q.val
  have lt := q.isLt
  omega

theorem unary_five_chain_partition (k : ℕ) (p q : Fin 5) :
    SameThrough unary_five_chain k p q ↔ max p.val (3 - k) = max q.val (3 - k) := by
  rw [same_through_iff]
  have pBound := p.isLt
  have qBound := q.isLt
  constructor
  · intro agrees
    by_cases same : p.val = q.val
    · rw [same]
    · by_cases ordered : p.val < q.val
      · by_cases long : 4 - q.val ≤ k
        · have witness := agrees (List.replicate (4 - q.val) ()) (by simpa using long)
          rw [unary_five_chain_accepts_from, unary_five_chain_accepts_from, List.length_replicate]
            at witness
          omega
        · omega
      · by_cases long : 4 - p.val ≤ k
        · have witness := agrees (List.replicate (4 - p.val) ()) (by simpa using long)
          rw [unary_five_chain_accepts_from, unary_five_chain_accepts_from, List.length_replicate]
            at witness
          omega
        · omega
  · intro same word short
    rw [unary_five_chain_accepts_from, unary_five_chain_accepts_from]
    omega

/-- Math Workspace anchor: h-1606881c1ddf5699 (The four explicit partitions of the five-state chain). -/
theorem unary_five_chain_rounds :
    ((List.finRange 5).map fun q => max q.val (3 - 0)) = [3, 3, 3, 3, 4] ∧
    ((List.finRange 5).map fun q => max q.val (3 - 1)) = [2, 2, 2, 3, 4] ∧
    ((List.finRange 5).map fun q => max q.val (3 - 2)) = [1, 1, 2, 3, 4] ∧
    ((List.finRange 5).map fun q => max q.val (3 - 3)) = [0, 1, 2, 3, 4] ∧
    StableRefinement unary_five_chain 3 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro p q same
  have values := (unary_five_chain_partition 3 p q).mp same
  have states : p = q := Fin.ext (by simpa using values)
  rw [states]

/-- Math Workspace anchor: h-1606881c1ddf5699 (The unary chain has a shortest distinguishing word of length three). -/
theorem unary_five_chain_shortest_separator :
    let witness := List.replicate 3 ()
    witness ∉ unary_five_chain.acceptsFrom 0 ∧ witness ∈ unary_five_chain.acceptsFrom 1 ∧
      ∀ other : List Unit, (¬ (other ∈ unary_five_chain.acceptsFrom 0 ↔
        other ∈ unary_five_chain.acceptsFrom 1)) → witness.length ≤ other.length := by
  dsimp only
  rw [unary_five_chain_accepts_from, unary_five_chain_accepts_from, List.length_replicate]
  refine ⟨by decide, by decide, ?_⟩
  intro other differs
  rw [unary_five_chain_accepts_from, unary_five_chain_accepts_from] at differs
  change ¬ (4 ≤ 0 + other.length ↔ 4 ≤ 1 + other.length) at differs
  omega

end MathLibrary.MathematicalComputerScience
