import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm
import Mathlib.Data.Fintype.Prod

/-!
# CYK on consecutive positions

The table is indexed by the left endpoint and length. Each layer reads
only strictly shorter intervals. Membership in a cell means that the
corresponding real Mathlib grammar has a complete tree for the slice.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

def Parses (g : ContextFreeGrammar T) (a : g.NT) (word : List T) : Prop :=
  ∃ tree : ParseTree g (.nonterminal a), tree.yield = word

theorem parses_singleton_iff (normal : InChomskyNormalForm g) (a : g.NT) (x : T) :
    Parses g a [x] ↔ lexicalProduction g a x ∈ g.rules := by
  constructor
  · intro accepts
    obtain ⟨tree, reads⟩ := accepts
    rcases cnf_tree_cases normal tree with ⟨_,present,rfl⟩ | ⟨y,present,rfl⟩ | ⟨b,c,present,left,right,rfl⟩
    · rw [emptyTree_yield] at reads
      contradiction
    · rw [lexicalTree_yield] at reads
      cases (List.cons.inj reads).1
      exact present
    · rw [binaryTree_yield] at reads
      have total := congrArg List.length reads
      have nonempty := cnf_child_nonempty normal present left right
      have l := List.length_pos_of_ne_nil nonempty.1
      have r := List.length_pos_of_ne_nil nonempty.2
      simp only [List.length_append, List.length_singleton] at total
      omega
  · exact fun present => ⟨lexicalTree present,rfl⟩

theorem parses_long_iff_split (normal : InChomskyNormalForm g) (a : g.NT) (word : List T)
    (long : 2 ≤ word.length) : Parses g a word ↔
      ∃ k : ℕ, 0 < k ∧ k < word.length ∧
        ∃ b c : g.NT, binaryProduction g a b c ∈ g.rules ∧
          Parses g b (word.take k) ∧ Parses g c (word.drop k) := by
  constructor
  · rintro ⟨tree, rfl⟩
    rcases cnf_tree_cases normal tree with ⟨_,present,rfl⟩ | ⟨x,present,rfl⟩ | ⟨b,c,present,left,right,rfl⟩
    · simp at long
    · simp at long
    · rw [binaryTree_yield]
      have nonempty := cnf_child_nonempty normal present left right
      refine ⟨left.yield.length, List.length_pos_of_ne_nil nonempty.1, ?_, b,c,present,?_,?_⟩
      · rw [List.length_append]
        have := List.length_pos_of_ne_nil nonempty.2
        omega
      · rw [List.take_left]
        exact ⟨left,rfl⟩
      · rw [List.drop_left]
        exact ⟨right,rfl⟩
  · rintro ⟨k, _, _, b,c,present,⟨left,readsLeft⟩,⟨right,readsRight⟩⟩
    exact ⟨binaryTree present left right, by rw [binaryTree_yield, readsLeft, readsRight, List.take_append_drop]⟩

def slice (word : List T) (i length : ℕ) : List T := (word.drop i).take length

theorem slice_length (word : List T) {i length : ℕ} (within : i + length ≤ word.length) :
    (slice word i length).length = length := by
  rw [slice, List.length_take, List.length_drop, Nat.min_eq_left]
  omega

theorem slice_take (word : List T) {i length cut : ℕ} (within : cut ≤ length) :
    (slice word i length).take cut = slice word i cut := by
  rw [slice, List.take_take, Nat.min_eq_left within]
  rfl

theorem slice_drop (word : List T) (i length cut : ℕ) :
    (slice word i length).drop cut = slice word (i + cut) (length - cut) := by
  rw [slice, List.drop_take, List.drop_drop]
  rfl

def binaryChoices (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]
    (a : g.NT) : Finset (g.NT × g.NT) :=
  Finset.univ.filter (fun (bc : g.NT × g.NT) => binaryProduction g a bc.1 bc.2 ∈ g.rules)

@[simp] theorem mem_binaryChoices [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T] (a b c : g.NT) :
    (b,c) ∈ binaryChoices g a ↔ binaryProduction g a b c ∈ g.rules := by
  simp [binaryChoices]

def cutOffsets (length : ℕ) : List ℕ := (List.range (length - 1)).map Nat.succ

@[simp] theorem mem_cutOffsets {length cut : ℕ} : cut ∈ cutOffsets length ↔ 0 < cut ∧ cut < length := by
  rw [cutOffsets, List.mem_map]
  constructor
  · rintro ⟨i, within, rfl⟩
    rw [List.mem_range] at within
    omega
  · rintro ⟨positive, within⟩
    exact ⟨cut-1, List.mem_range.mpr (by omega), by omega⟩

abbrev CYKTable (g : ContextFreeGrammar T) := ℕ → ℕ → g.NT → Bool

def cykCell [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T] (word : List T) (earlier : CYKTable g)
    (i length : ℕ) (a : g.NT) : Bool :=
  if i + length ≤ word.length then
    match length with
    | 0 => false
    | 1 => (slice word i 1).any (fun letter => decide (lexicalProduction g a letter ∈ g.rules))
    | n + 2 => (cutOffsets (n + 2)).any (fun cut =>
      decide (∃ bc ∈ binaryChoices g a,
        earlier i cut bc.1 = true ∧ earlier (i + cut) (n + 2 - cut) bc.2 = true))
  else false

/-- Math Workspace anchor: h-e4c4ad8d3d0897a7 (cykFill). -/
def cykFill [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T] (word : List T) : ℕ → CYKTable g
  | 0 => fun _ _ _ => false
  | depth + 1 =>
    let earlier := cykFill word depth
    fun i length a => if length = depth + 1 then cykCell word earlier i length a else earlier i length a

theorem cykCell_spec [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T] (normal : InChomskyNormalForm g)
    (word : List T) (earlier : CYKTable g) {i length : ℕ} (a : g.NT) (positive : 0 < length)
    (within : i + length ≤ word.length)
    (lookup : ∀ j span b, 0 < span → span < length → j + span ≤ word.length →
      (earlier j span b = true ↔ Parses g b (slice word j span))) :
    cykCell word earlier i length a = true ↔ Parses g a (slice word i length) := by
  cases length with
  | zero => exact (Nat.lt_irrefl 0 positive).elim
  | succ n =>
    cases n with
    | zero =>
      simp only [cykCell, if_pos within]
      obtain ⟨letter, one⟩ := List.length_eq_one_iff.mp (slice_length word within)
      rw [one, parses_singleton_iff normal]
      simp
    | succ n =>
      have lengthEq := slice_length word within
      rw [parses_long_iff_split normal a (slice word i (n+1+1)) (by omega)]
      simp only [cykCell, if_pos within, List.any_eq_true, decide_eq_true_eq, mem_cutOffsets]
      constructor
      · rintro ⟨cut, ⟨nonzero,shorter⟩, ⟨⟨b,c⟩, present, left, right⟩⟩
        refine ⟨cut, nonzero, by omega, b,c,(mem_binaryChoices _ _ _).mp present,?_,?_⟩
        · rw [slice_take word shorter.le]
          exact (lookup i cut b nonzero shorter (by omega)).mp left
        · rw [slice_drop]
          exact (lookup (i+cut) (n+1+1-cut) c (by omega) (by omega) (by omega)).mp right
      · rintro ⟨cut, nonzero,shorter,b,c,present,left,right⟩
        have cutSmall : cut < n + 1 + 1 := by omega
        refine ⟨cut,⟨nonzero,cutSmall⟩,⟨(b,c),(mem_binaryChoices _ _ _).mpr present,?_,?_⟩⟩
        · rw [slice_take word cutSmall.le] at left
          exact (lookup i cut b nonzero cutSmall (by omega)).mpr left
        · rw [slice_drop] at right
          exact (lookup (i+cut) (n+1+1-cut) c (by omega) (by omega) (by omega)).mpr right

/-- Math Workspace anchor: h-864b530da824faa3 (cykFill spec). -/
theorem cykFill_spec [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]
    (normal : InChomskyNormalForm g) (word : List T) (depth : ℕ) {i length : ℕ} (a : g.NT)
    (positive : 0 < length) (available : length ≤ depth) (within : i + length ≤ word.length) :
    cykFill word depth i length a = true ↔ Parses g a (slice word i length) := by
  induction depth generalizing i length a with
  | zero => omega
  | succ depth ih =>
    by_cases ready : length = depth + 1
    · subst length
      simp only [cykFill, if_pos rfl]
      exact cykCell_spec normal word (cykFill word depth) a positive within
        (fun _ span b grows earlier inside => ih (a := b) grows (Nat.le_of_lt_succ earlier) inside)
    · simp only [cykFill, if_neg ready]
      exact ih a positive (by omega) within

def cykRecognizes (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]
    (word : List T) : Bool :=
  match word with
  | [] => decide (emptyProduction g g.initial ∈ g.rules)
  | _ :: _ => cykFill word word.length 0 word.length g.initial

/-- Math Workspace anchor: h-864b530da824faa3 (cykRecognizes spec). -/
theorem cykRecognizes_spec [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]
    (normal : InChomskyNormalForm g) (word : List T) :
    cykRecognizes g word = true ↔ word ∈ g.language := by
  cases word with
  | nil => simpa [cykRecognizes] using (cnf_empty_word_iff_initial_rule normal).symm
  | cons x tail =>
    unfold cykRecognizes
    rw [cykFill_spec normal _ _ _ (by simp) le_rfl (by simp)]
    have full : slice (x :: tail) 0 (x :: tail).length = x :: tail := by simp [slice]
    rw [full]
    exact (language_iff_parse_tree _).symm

end MathLibrary.MathematicalComputerScience.ContextFree
