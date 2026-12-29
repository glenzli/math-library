import MathLibrary.MathematicalComputerScience.ParityProducts

/-!
# Products of unary residue automata

Both components read the same word. A common multiple of the moduli supplies
a finite list of lengths that exhausts the reachable product states.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience

/-- A one-letter automaton which accepts at the specified residue of the length. -/
def unary_residue_dfa (m : ℕ) [NeZero m] (target : Fin m) : DFA Unit (Fin m) :=
  count_dfa m (fun _ => true) target

theorem unary_residue_eval (m : ℕ) [NeZero m] (target : Fin m) (word : List Unit) :
    (unary_residue_dfa m target).eval word = Fin.ofNat m word.length := by
  apply Fin.ext
  simpa [unary_residue_dfa] using count_dfa_eval_val m (fun _ => true) target word

theorem unary_residue_accepts (m : ℕ) [NeZero m] (target : Fin m) (word : List Unit) :
    word ∈ (unary_residue_dfa m target).accepts ↔ word.length % m = target.val := by
  change (unary_residue_dfa m target).eval word = target ↔ _
  rw [unary_residue_eval, ← Fin.val_inj, Fin.val_ofNat]

theorem unary_residue_product_eval {m n : ℕ} [NeZero m] [NeZero n] (r : Fin m) (s : Fin n)
    (accepting : Set (Fin m × Fin n)) (word : List Unit) :
    (product_dfa (unary_residue_dfa m r) (unary_residue_dfa n s) accepting).eval word =
      (Fin.ofNat m word.length, Fin.ofNat n word.length) := by
  rw [product_dfa_eval, unary_residue_eval, unary_residue_eval]

theorem unary_residue_product_range {m n period : ℕ} [NeZero m] [NeZero n] (positive : 0 < period)
    (divM : m ∣ period) (divN : n ∣ period) (r : Fin m) (s : Fin n)
    (accepting : Set (Fin m × Fin n)) :
    let machine := product_dfa (unary_residue_dfa m r) (unary_residue_dfa n s) accepting
    Set.range machine.eval =
      Set.range (fun i : Fin period => machine.eval (List.replicate i.val ())) := by
  dsimp
  ext q
  constructor
  · rintro ⟨word, rfl⟩
    let index : Fin period := ⟨word.length % period, Nat.mod_lt _ positive⟩
    refine ⟨index, ?_⟩
    simp only [unary_residue_product_eval, List.length_replicate, index]
    exact Prod.ext (Fin.ext (Nat.mod_mod_of_dvd _ divM)) (Fin.ext (Nat.mod_mod_of_dvd _ divN))
  · rintro ⟨i, rfl⟩
    exact ⟨List.replicate i.val (), rfl⟩

theorem unary_two_four_cycle (accepting : Set (Fin 2 × Fin 4)) :
    let machine := product_dfa (unary_residue_dfa 2 0) (unary_residue_dfa 4 1) accepting
    Set.range machine.eval = {(0, 0), (1, 1), (0, 2), (1, 3)} ∧
      (List.range 5).map (fun i => machine.eval (List.replicate i ())) =
        [(0, 0), (1, 1), (0, 2), (1, 3), (0, 0)] := by
  dsimp
  constructor
  · rw [unary_residue_product_range (period := 4) (by decide) (by decide) (by decide)]
    ext pair
    change (∃ i : Fin 4,
      (product_dfa (unary_residue_dfa 2 0) (unary_residue_dfa 4 1) accepting).eval
        (List.replicate i.val ()) = pair) ↔
      pair = (0, 0) ∨ pair = (1, 1) ∨ pair = (0, 2) ∨ pair = (1, 3)
    simp only [unary_residue_product_eval, List.length_replicate]
    rcases pair with ⟨p, q⟩
    fin_cases p <;> fin_cases q <;> decide
  · rfl

/-- Math Workspace anchor: h-128571f92c41a67d ( unary two four languages ). -/
theorem unary_two_four_languages (word : List Unit) :
    word ∉ ((unary_residue_dfa 2 0).inter (unary_residue_dfa 4 1)).accepts ∧
      (word ∈ ((unary_residue_dfa 2 0).union (unary_residue_dfa 4 1)).accepts ↔ word.length % 4 ≠ 3) := by
  constructor
  · rw [DFA.accepts_inter, Language.mem_inf, unary_residue_accepts, unary_residue_accepts]
    change ¬ (word.length % 2 = 0 ∧ word.length % 4 = 1)
    omega
  · rw [DFA.accepts_union]
    change (word ∈ (unary_residue_dfa 2 0).accepts ∨ word ∈ (unary_residue_dfa 4 1).accepts) ↔ _
    rw [unary_residue_accepts, unary_residue_accepts]
    change (word.length % 2 = 0 ∨ word.length % 4 = 1) ↔ word.length % 4 ≠ 3
    omega

theorem unary_two_three_cycle (accepting : Set (Fin 2 × Fin 3)) :
    let machine := product_dfa (unary_residue_dfa 2 1) (unary_residue_dfa 3 1) accepting
    Set.range machine.eval = Set.univ ∧
      (List.range 7).map (fun i => machine.eval (List.replicate i ())) =
        [(0, 0), (1, 1), (0, 2), (1, 0), (0, 1), (1, 2), (0, 0)] := by
  dsimp
  constructor
  · rw [unary_residue_product_range (period := 6) (by decide) (by decide) (by decide)]
    ext pair
    change (∃ i : Fin 6,
      (product_dfa (unary_residue_dfa 2 1) (unary_residue_dfa 3 1) accepting).eval
        (List.replicate i.val ()) = pair) ↔ True
    simp only [unary_residue_product_eval, List.length_replicate]
    rcases pair with ⟨p, q⟩
    fin_cases p <;> fin_cases q <;> decide
  · rfl

/-- Math Workspace anchor: h-345a04256e497855 ( unary two three languages ). -/
theorem unary_two_three_languages (word : List Unit) :
    (word ∈ ((unary_residue_dfa 2 1).inter (unary_residue_dfa 3 1)).accepts ↔ word.length % 6 = 1) ∧
      (word ∈ ((unary_residue_dfa 2 1).union (unary_residue_dfa 3 1)).accepts ↔
       word.length % 6 = 1 ∨ word.length % 6 = 3 ∨ word.length % 6 = 4 ∨ word.length % 6 = 5) := by
  constructor
  · rw [DFA.accepts_inter, Language.mem_inf, unary_residue_accepts, unary_residue_accepts]
    change (word.length % 2 = 1 ∧ word.length % 3 = 1) ↔ word.length % 6 = 1
    omega
  · rw [DFA.accepts_union]
    change (word ∈ (unary_residue_dfa 2 1).accepts ∨ word ∈ (unary_residue_dfa 3 1).accepts) ↔ _
    rw [unary_residue_accepts, unary_residue_accepts]
    change (word.length % 2 = 1 ∨ word.length % 3 = 1) ↔ _
    omega

end MathLibrary.MathematicalComputerScience
