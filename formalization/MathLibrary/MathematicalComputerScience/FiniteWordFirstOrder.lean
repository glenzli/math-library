import MathLibrary.MathematicalComputerScience.FiniteWordOrderGames
import MathLibrary.MathematicalComputerScience.FiniteWordMSO
import MathLibrary.MathematicalComputerScience.SyntacticMonoidExamples

/-!
# First-order word formulas and aperiodicity

The syntax has only positions, equality, order and letter predicates.
Finite-round game strategies preserve truth up to the corresponding
quantifier rank. Applying the strategy in every context gives the
uniform power identity in the actual syntactic quotient.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.FiniteWordFO

open WordEF

universe u

inductive Formula (α : Type u) : ℕ → Type u
  | truth {n : ℕ} : Formula α n
  | same {n : ℕ} (x y : Fin n) : Formula α n
  | before {n : ℕ} (x y : Fin n) : Formula α n
  | letter {n : ℕ} (a : α) (x : Fin n) : Formula α n
  | conj {n : ℕ} (left right : Formula α n) : Formula α n
  | neg {n : ℕ} (body : Formula α n) : Formula α n
  | existsPoint {n : ℕ} (body : Formula α (n + 1)) : Formula α n

variable {α : Type u}

/-- Math Workspace anchor: h-ddf91f1459003a0c (Formula.rank). -/
def Formula.rank : {n : ℕ} → Formula α n → ℕ
  | _, .truth => 0
  | _, .same _ _ => 0
  | _, .before _ _ => 0
  | _, .letter _ _ => 0
  | _, .conj left right => max left.rank right.rank
  | _, .neg body => body.rank
  | _, .existsPoint body => body.rank + 1

/-- Math Workspace anchor: h-ddf91f1459003a0c (Formula.Holds). -/
def Formula.Holds : {n : ℕ} → Formula α n → (A : Positions α) → (Fin n → A.Point) → Prop
  | _, .truth, _, _ => True
  | _, .same x y, _, assign => assign x = assign y
  | _, .before x y, A, assign => A.before (assign x) (assign y)
  | _, .letter a x, A, assign => A.color (assign x) = a
  | _, .conj left right, A, assign => left.Holds A assign ∧ right.Holds A assign
  | _, .neg body, A, assign => ¬ body.Holds A assign
  | _, .existsPoint body, A, assign => ∃ x : A.Point, body.Holds A (Fin.lastCases x assign)

def Formula.forallPoint {n : ℕ} (body : Formula α (n + 1)) : Formula α n :=
  .neg (.existsPoint (.neg body))

def Formula.implies {n : ℕ} (premise conclusion : Formula α n) : Formula α n :=
  .neg (.conj premise (.neg conclusion))

theorem Formula.holds_forallPoint {n : ℕ} (f : Formula α (n + 1)) (A : Positions α) (p : Fin n → A.Point) :
    (f.forallPoint).Holds A p ↔ ∀ x : A.Point, f.Holds A (Fin.lastCases x p) := by
  classical
  change (¬ ∃ x : A.Point, ¬ f.Holds A (Fin.lastCases x p)) ↔ _
  simp

theorem Formula.holds_implies {n : ℕ} (f g : Formula α n) (A : Positions α) (p : Fin n → A.Point) :
    (f.implies g).Holds A p ↔ (f.Holds A p → g.Holds A p) := by
  classical
  change (¬ (f.Holds A p ∧ ¬ g.Holds A p)) ↔ _
  simp

def sentenceLanguage (sentence : Formula α 0) : Language α :=
  {word | sentence.Holds (wordPositions word) (fun x => x.elim0)}

variable {A B : Positions α}

theorem exists_extension_paired {n : ℕ} {R : Pairing A B}
    {p : Fin n → A.Point} {q : Fin n → B.Point}
    (paired : ∀ i, R (p i) (q i)) (a : A.Point) (b : B.Point) :
    ∀ i, withPair R a b (Fin.lastCases a p i) (Fin.lastCases b q i) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Or.inl ⟨by rw [Fin.lastCases_last], by rw [Fin.lastCases_last]⟩
  · exact Or.inr (by simp only [Fin.lastCases_castSucc]; exact paired j)

/-- Math Workspace anchor: h-5f22e47e1947418b (formula equivalence of game). -/
theorem formula_equivalence_of_game {n : ℕ} (f : Formula α n)
    {rounds : ℕ} {R : Pairing A B} (rank : f.rank ≤ rounds) (game : Wins rounds R)
    {p : Fin n → A.Point} {q : Fin n → B.Point} (paired : ∀ i, R (p i) (q i)) :
    f.Holds A p ↔ f.Holds B q := by
  induction f generalizing rounds R with
  | truth => rfl
  | same x y => exact game.agrees.equal (paired x) (paired y)
  | before x y => exact game.agrees.before (paired x) (paired y)
  | letter a x =>
    change (A.color (p x) = a ↔ B.color (q x) = a)
    rw [game.agrees.color (paired x)]
  | conj left right ihLeft ihRight =>
    exact and_congr
      (ihLeft (le_max_left _ _ |>.trans rank) game paired)
      (ihRight (le_max_right _ _ |>.trans rank) game paired)
  | neg body ih => exact not_congr (ih rank game paired)
  | existsPoint body ih =>
    cases rounds with
    | zero => exact (Nat.not_succ_le_zero _ rank).elim
    | succ r =>
      have sufficient : body.rank ≤ r := Nat.le_of_succ_le_succ rank
      constructor
      · rintro ⟨a, witness⟩
        obtain ⟨b, continued⟩ := game.2.1 a
        exact ⟨b, (ih sufficient continued (exists_extension_paired paired a b)).mp witness⟩
      · rintro ⟨b, witness⟩
        obtain ⟨a, continued⟩ := game.2.2 b
        exact ⟨a, (ih sufficient continued (exists_extension_paired paired a b)).mpr witness⟩

/-- Math Workspace anchor: h-3dcc33e4bb16ff79 (repeated words agree on sentences). -/
theorem repeated_words_agree_on_sentences (r m : ℕ) (x u y : List α) (large : threshold r ≤ m)
    (sentence : Formula α 0) (rank : sentence.rank ≤ r) :
    x ++ word_power u m ++ y ∈ sentenceLanguage sentence ↔
      x ++ word_power u (m + 1) ++ y ∈ sentenceLanguage sentence :=
  formula_equivalence_of_game sentence rank (repeated_word_game r m x u y large) (fun i => i.elim0)

def Formula.toMSO : {n : ℕ} → Formula α n → FiniteWordMSO α n 0
  | _, .truth => .truth
  | _, .same x y => .same x y
  | _, .before x y => .before x y
  | _, .letter a x => .letter a x
  | _, .conj left right => .and left.toMSO right.toMSO
  | _, .neg body => .not body.toMSO
  | _, .existsPoint body => .existsPosition body.toMSO

theorem Formula.holds_toMSO {n : ℕ} (f : Formula α n) (word : List α)
    (p : Fin n → Fin word.length) (sets : Fin 0 → Fin word.length → Bool) :
    f.toMSO.Holds word p sets ↔ f.Holds (wordPositions word) p := by
  induction f with
  | truth => rfl
  | same => rfl
  | before => rfl
  | letter => rfl
  | conj _ _ ihLeft ihRight => exact and_congr (ihLeft p) (ihRight p)
  | neg _ ih => exact not_congr (ih p)
  | existsPoint _ ih => exact exists_congr (fun i => ih (Fin.lastCases i p))

theorem first_order_sentence_regular [DecidableEq α] (sentence : Formula α 0) :
    (sentenceLanguage sentence).IsRegular := by
  let f := sentence.toMSO
  have regular := isRegular_of_letter_projection f.markedLanguage_regular (Prod.fst : MSOMarkedLetter α 0 0 → α)
  have projectsExactly : Language.map Prod.fst f.markedLanguage = sentenceLanguage sentence := by
    ext word
    constructor
    · rintro ⟨marked, member, projects⟩
      obtain ⟨p, sets, encoded⟩ :=
        valid_marked_is_encoding_of_plain marked word projects (f.markedLanguage_valid marked member)
      have holds := (f.encoding_accepts_iff word p sets).mp (by rwa [encoded])
      have agrees : p = (fun i => i.elim0) := funext (fun i => i.elim0)
      have sentenceHolds := (sentence.holds_toMSO word p sets).mp holds
      rw [agrees] at sentenceHolds
      exact sentenceHolds
    · intro member
      let p : Fin 0 → Fin word.length := fun i => i.elim0
      let sets : Fin 0 → Fin word.length → Bool := fun i => i.elim0
      have holds := (sentence.holds_toMSO word p sets).mpr member
      exact ⟨encode_mso_valuation word p sets, (f.encoding_accepts_iff word p sets).mpr holds,
        encode_mso_plain_word word p sets⟩
  exact projectsExactly ▸ regular

theorem syntactic_word_class_power (L : Language α) (word : List α) (n : ℕ) :
    syntactic_word_class L (word_power word n) = syntactic_word_class L word ^ n := by
  induction n with
  | zero => exact syntactic_word_empty_class L
  | succ n ih => rw [word_power_succ, syntactic_word_class_append, ih, pow_succ]

/-- Math Workspace anchor: h-127ec64ed4c0b4f4 (first order uniform syntactic power). -/
theorem first_order_uniform_syntactic_power (sentence : Formula α 0) {m : ℕ}
    (large : max 1 (threshold sentence.rank) ≤ m) (t : SyntacticWordMonoid (sentenceLanguage sentence)) :
    t ^ m = t ^ (m + 1) := by
  obtain ⟨u, rfl⟩ := syntactic_word_class_surjective _ t
  rw [← syntactic_word_class_power, ← syntactic_word_class_power, syntactic_word_class_eq_iff]
  exact fun x y => repeated_words_agree_on_sentences sentence.rank m x u y
    ((le_max_right _ _).trans large) sentence le_rfl

/-- Math Workspace anchor: h-127ec64ed4c0b4f4 (first order definable regular and aperiodic). -/
theorem first_order_definable_regular_and_aperiodic [DecidableEq α] (L : Language α)
    (defines : ∃ sentence : Formula α 0, sentenceLanguage sentence = L) :
    L.IsRegular ∧ ∃ m : ℕ, 0 < m ∧ ∀ t : SyntacticWordMonoid L, t ^ m = t ^ (m + 1) := by
  obtain ⟨sentence, rfl⟩ := defines
  refine ⟨first_order_sentence_regular sentence, max 1 (threshold sentence.rank), ?_, ?_⟩
  · exact (Nat.zero_lt_succ 0).trans_le (le_max_left _ _)
  · exact first_order_uniform_syntactic_power sentence le_rfl

end MathLibrary.MathematicalComputerScience.FiniteWordFO
