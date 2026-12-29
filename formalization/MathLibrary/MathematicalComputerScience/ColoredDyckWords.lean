import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Coloring matched parenthesis pairs

For a fixed uncolored Dyck word and a list of opening colors, the stack
determines every closing color. Erasing colors and retaining the opening
colors is an equivalence, including empty words and an empty color set.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open DyckStep

universe u

inductive ColoredBracket (A : Type u)
  | opening (color : A) | closing (color : A)
  deriving DecidableEq

variable {A : Type u}

def eraseBracket : ColoredBracket A → DyckStep
  | .opening _ => U
  | .closing _ => D

def openingColors : List (ColoredBracket A) → List A
  | [] => []
  | .opening a :: tail => a :: openingColors tail
  | .closing _ :: tail => openingColors tail

theorem openingColors_length (word : List (ColoredBracket A)) :
    (openingColors word).length = (word.map eraseBracket).count U := by
  induction word with
  | nil => rfl
  | cons head tail ih => cases head <;> simp [openingColors,eraseBracket,ih]

def readColored [DecidableEq A] : List (ColoredBracket A) → List A → Option (List A)
  | [], stack => some stack
  | .opening a :: tail, stack => readColored tail (a :: stack)
  | .closing a :: tail, top :: stack => if a = top then readColored tail stack else none
  | .closing _ :: _, [] => none

theorem readColored_append [DecidableEq A] (w v : List (ColoredBracket A)) (stack : List A) :
    readColored (w ++ v) stack = (readColored w stack).bind (readColored v) := by
  induction w generalizing stack with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | opening a => exact ih (a :: stack)
    | closing a =>
      cases stack with
      | nil => rfl
      | cons top rest =>
        simp only [List.cons_append,readColored]
        split <;> simp [ih]

theorem readColored_lengths [DecidableEq A] {word : List (ColoredBracket A)}
    {before after : List A} (success : readColored word before = some after) :
    after.length + (word.map eraseBracket).count D = before.length + (word.map eraseBracket).count U := by
  induction word generalizing before with
  | nil =>
    have eq : before = after := Option.some.inj success
    rw [eq]
    rfl
  | cons head tail ih =>
    cases head with
    | opening a =>
      have eq := ih (before := a :: before) success
      simp [eraseBracket] at eq ⊢
      omega
    | closing a =>
      cases before with
      | nil => contradiction
      | cons top stack =>
        by_cases equal : a = top
        · simp only [readColored,if_pos equal] at success
          have eq := ih success
          simp [eraseBracket] at eq ⊢
          omega
        · simp [readColored,equal] at success

def BracketFeasible (shape : List DyckStep) (depth : ℕ) : Prop :=
  ∀ i : ℕ, (shape.take i).count D ≤ depth + (shape.take i).count U

theorem readColored_feasible [DecidableEq A] {word : List (ColoredBracket A)}
    {before after : List A} (success : readColored word before = some after) :
    BracketFeasible (word.map eraseBracket) before.length := by
  intro i
  have split : readColored (word.take i ++ word.drop i) before = some after := by
    rwa [List.take_append_drop]
  rw [readColored_append] at split
  cases current : readColored (word.take i) before with
  | none => simp [current] at split
  | some middle =>
    have lengthEq := readColored_lengths current
    rw [← List.map_take]
    omega

theorem BracketFeasible.opening {shape : List DyckStep} {depth : ℕ}
    (reachable : BracketFeasible (U :: shape) depth) : BracketFeasible shape (depth+1) := by
  intro i
  have condition := reachable (i+1)
  simp at condition
  omega

theorem BracketFeasible.closing {shape : List DyckStep} {depth : ℕ}
    (reachable : BracketFeasible (D :: shape) (depth+1)) : BracketFeasible shape depth := by
  intro i
  have condition := reachable (i+1)
  simp at condition
  omega

def decorateBrackets :
    List DyckStep → List A → List A → Option (List (ColoredBracket A) × List A × List A)
  | [], colors, stack => some ([],colors,stack)
  | U :: rest, c :: colors, stack =>
    (decorateBrackets rest colors (c :: stack)).map (fun data => (.opening c :: data.1,data.2))
  | D :: rest, colors, c :: stack =>
    (decorateBrackets rest colors stack).map (fun data => (.closing c :: data.1,data.2))
  | _, _, _ => none

theorem decorate_succeeds (shape : List DyckStep) (colors stack : List A)
    (enough : shape.count U ≤ colors.length) (feasible : BracketFeasible shape stack.length) :
    ∃ result, decorateBrackets shape colors stack = some result := by
  induction shape generalizing colors stack with
  | nil => exact ⟨_,rfl⟩
  | cons head tail ih =>
    cases head with
    | U =>
      cases colors with
      | nil => simp at enough
      | cons c colors =>
        obtain ⟨result,success⟩ := ih colors (c :: stack) (by simp at enough; omega) feasible.opening
        exact ⟨(.opening c :: result.1,result.2), by simp [decorateBrackets,success]⟩
    | D =>
      cases stack with
      | nil =>
        have impossible := feasible 1
        simp at impossible
      | cons c stack =>
        obtain ⟨result,success⟩ := ih colors stack (by simpa using enough) feasible.closing
        exact ⟨(.closing c :: result.1,result.2), by simp [decorateBrackets,success]⟩

theorem decorate_semantics [DecidableEq A] {shape : List DyckStep} {colors stack : List A}
    {encoded : List (ColoredBracket A)} {unused final : List A}
    (success : decorateBrackets shape colors stack = some (encoded,unused,final)) :
    encoded.map eraseBracket = shape ∧ openingColors encoded ++ unused = colors ∧
      readColored encoded stack = some final := by
  induction shape generalizing colors stack encoded unused final with
  | nil =>
    cases success
    exact ⟨rfl,rfl,rfl⟩
  | cons head tail ih =>
    cases head with
    | U =>
      cases colors with
      | nil => contradiction
      | cons a rest =>
        cases result : decorateBrackets tail rest (a :: stack) with
        | none => simp [decorateBrackets,result] at success
        | some found =>
          rcases found with ⟨word,leftover,out⟩
          simp only [decorateBrackets,result,Option.map_some,Option.some.injEq,Prod.mk.injEq] at success
          obtain ⟨rfl,rfl,rfl⟩ := success
          obtain ⟨erased,labels,scan⟩ := ih result
          exact ⟨congrArg (List.cons U) erased,congrArg (List.cons a) labels,scan⟩
    | D =>
      cases stack with
      | nil => contradiction
      | cons a stack =>
        cases result : decorateBrackets tail colors stack with
        | none => simp [decorateBrackets,result] at success
        | some found =>
          rcases found with ⟨word,leftover,out⟩
          simp only [decorateBrackets,result,Option.map_some,Option.some.injEq,Prod.mk.injEq] at success
          obtain ⟨rfl,rfl,rfl⟩ := success
          obtain ⟨erased,labels,scan⟩ := ih result
          exact ⟨congrArg (List.cons D) erased,labels,by simpa [readColored] using scan⟩

theorem decorate_inverts_scan [DecidableEq A] {word : List (ColoredBracket A)} {stack final : List A}
    (success : readColored word stack = some final) :
    decorateBrackets (word.map eraseBracket) (openingColors word) stack = some (word,[],final) := by
  induction word generalizing stack with
  | nil =>
    cases success
    rfl
  | cons head tail ih =>
    cases head with
    | opening c =>
      have back := ih (stack := c :: stack) success
      simp only [List.map_cons,eraseBracket,openingColors,decorateBrackets,back,Option.map_some]
    | closing c =>
      cases stack with
      | nil => contradiction
      | cons top rest =>
        by_cases equal : c = top
        · subst top
          simp only [readColored] at success
          simp only [List.map_cons,eraseBracket,openingColors,decorateBrackets,ih success,Option.map_some]
        · simp [readColored,equal] at success

def ColoredDyckDegree (A : Type u) [DecidableEq A] (n : ℕ) :=
  {word : List (ColoredBracket A) // readColored word [] = some [] ∧ (word.map eraseBracket).count U = n}

def erasedDyckOfColored [DecidableEq A] {n : ℕ} (word : ColoredDyckDegree A n) : DyckWord :=
  ⟨word.val.map eraseBracket, by simpa using (readColored_lengths word.property.1).symm,
    by simpa only [BracketFeasible,List.length_nil,Nat.zero_add] using readColored_feasible word.property.1⟩

noncomputable def decorationEquivalence [DecidableEq A] (n : ℕ) :
    ColoredDyckDegree A n ≃ {d : DyckWord // d.semilength = n} × {colors : List A // colors.length = n} :=
  Equiv.ofBijective (fun w =>
    (⟨erasedDyckOfColored w,w.property.2⟩, ⟨openingColors w.val,(openingColors_length w.val).trans w.property.2⟩))
    (by
      constructor
      · intro first second equality
        have shape : first.val.map eraseBracket = second.val.map eraseBracket :=
          congrArg (fun data => data.1.val.toList) equality
        have palette : openingColors first.val = openingColors second.val :=
          congrArg (fun data => data.2.val) equality
        have firstCode := decorate_inverts_scan first.property.1
        rw [shape,palette,decorate_inverts_scan second.property.1] at firstCode
        exact Subtype.ext (congrArg Prod.fst (Option.some.inj firstCode).symm)
      · rintro ⟨⟨shape, degree⟩,⟨palette,length⟩⟩
        have count : shape.toList.count U = n := degree
        have enough : shape.toList.count U ≤ palette.length := by omega
        have feasible : BracketFeasible shape.toList 0 := by
          simpa only [BracketFeasible,Nat.zero_add] using shape.count_D_le_count_U
        obtain ⟨⟨encoded,unused,stack⟩,computes⟩ := decorate_succeeds shape.toList palette [] enough feasible
        obtain ⟨erased,opens,scan⟩ := decorate_semantics computes
        have openCount := openingColors_length encoded
        rw [erased,count] at openCount
        have unusedEmpty : unused = [] := by
          have lengths := congrArg List.length opens
          rw [List.length_append,openCount,length] at lengths
          exact List.length_eq_zero_iff.mp (by omega)
        have stackEmpty : stack = [] := by
          have balance := readColored_lengths scan
          rw [erased,shape.count_U_eq_count_D,List.length_nil,Nat.zero_add] at balance
          exact List.length_eq_zero_iff.mp (by omega)
        rw [stackEmpty] at scan
        refine ⟨⟨encoded,scan,(congrArg (List.count U) erased).trans count⟩,?_⟩
        apply Prod.ext
        · exact Subtype.ext (DyckWord.ext erased)
        · exact Subtype.ext (by simpa only [unusedEmpty,List.append_nil] using opens))

def colorListEquivalence (A : Type u) (n : ℕ) :
    (Fin n → A) ≃ {colors : List A // colors.length = n} where
  toFun f := ⟨List.ofFn f,List.length_ofFn⟩
  invFun colors i := colors.val.get (i.cast colors.property.symm)
  left_inv f := by funext i; simp
  right_inv colors := by
    apply Subtype.ext
    rcases colors with ⟨word, rfl⟩
    exact List.ofFn_get word

theorem colored_dyck_degree_card (k n : ℕ) :
    Nat.card (ColoredDyckDegree (Fin k) n) = k ^ n * catalan n := by
  have shapes : Nat.card {d : DyckWord // d.semilength = n} = catalan n := by
    rw [Nat.card_eq_fintype_card,DyckWord.card_dyckWord_semilength_eq_catalan]
  have palettes : Nat.card {colors : List (Fin k) // colors.length = n} = k^n := by
    rw [← Nat.card_congr (colorListEquivalence (Fin k) n),Nat.card_eq_fintype_card]
    simp [Fintype.card_pi]
  rw [Nat.card_congr (decorationEquivalence (A := Fin k) n),Nat.card_prod,shapes,palettes,Nat.mul_comm]

theorem colored_dyck_total_length [DecidableEq A] {n : ℕ} (word : ColoredDyckDegree A n) :
    word.val.length = 2*n := by
  let d := erasedDyckOfColored word
  have parity := d.two_mul_semilength_eq_length
  change 2 * (word.val.map eraseBracket).count U = (word.val.map eraseBracket).length at parity
  rw [word.property.2,List.length_map] at parity
  exact parity.symm

theorem colored_dyck_binomial_count (k n : ℕ) :
    Nat.card (ColoredDyckDegree (Fin k) n) = k ^ n * (2*n).choose n / (n+1) := by
  rw [colored_dyck_degree_card,← Nat.centralBinom]
  rw [← succ_mul_catalan_eq_centralBinom]
  rw [← Nat.mul_assoc,Nat.mul_comm (k^n) (n+1),Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.zero_lt_succ _)]

end MathLibrary.MathematicalComputerScience.ContextFree
