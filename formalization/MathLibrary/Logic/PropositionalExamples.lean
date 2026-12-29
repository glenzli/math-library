import MathLibrary.Logic.PropositionalTruth
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

namespace MathLibrary.Logic.PropositionalExamples

open MathLibrary.Logic.PropositionalTruth

universe u

abbrev Atoms := Fin 3
def p : Formula Atoms := .atom 0
def q : Formula Atoms := .atom 1
def r : Formula Atoms := .atom 2

def F : Formula Atoms := .impl (.disj p q) (.conj p q)
def G : Formula Atoms := .impl .top .bot
def S2 : Finset Atoms := {0,1}

def assign (a b c : Bool) : Atoms → Bool :=
  fun i => if i=0 then a else if i=1 then b else c

/-- Math Workspace anchor: h-bb5fc1494ec8184a

 The exact syntax support, the actual four two-atom rows and unique
empty row, with satisfiability and tautology distinctions. -/
theorem concrete_truth_tables :
    F = .impl (.disj p q) (.conj p q) ∧
    G = .impl .top .bot ∧ vars F = S2 ∧ vars G = ∅ ∧
    Fintype.card (↥S2 → Bool) = 4 ∧ Fintype.card (↥(∅ : Finset Atoms) → Bool) = 1 ∧
    (∀ v : Atoms → Bool, eval v F = (v 0 == v 1)) ∧
    (∀ c, [eval (assign true true c) F,eval (assign true false c) F,
      eval (assign false true c) F,eval (assign false false c) F] = [true,false,false,true]) ∧
    (∀ row : ↥S2 → Bool, tableValue F S2 row = (row ⟨0,by decide⟩ == row ⟨1,by decide⟩)) ∧
    (∀ row : ↥(∅ : Finset Atoms) → Bool, tableValue G ∅ row = false) ∧
    (∃ v : Atoms → Bool, eval v F = true) ∧ ¬ Taut F ∧ Unsat G ∧ ¬ Taut G := by
  have hF : vars F = S2 := by decide
  have hG : vars G = ∅ := by decide
  have hrow : Fintype.card (↥S2 → Bool) = 4 := by
    rw [(finite_truth_table F S2 (by rw [hF])).2.1]
    decide
  have he : ∀ v : Atoms → Bool, eval v F = (v 0 == v 1) := by
    intro v
    simp only [F,p,q,eval]
    cases v 0 <;> cases v 1 <;> rfl
  refine ⟨rfl,rfl,hF,hG,hrow,?_,he,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (finite_truth_table G ∅ (by rw [hG])).2.2.2.2 rfl
  · intro c
    simp [he,assign]
  · intro row
    unfold tableValue
    rw [he]
    simp [extend,S2]
  · intro row
    rfl
  · exact ⟨assign true true false,by decide⟩
  · intro h
    have hh := h (assign true false false)
    contradiction
  · rintro ⟨v,hv⟩
    contradiction
  · intro h
    have hh := h (assign false false false)
    contradiction

def AImpl : Formula Atoms := .impl p q
def BImpl : Formula Atoms := .impl (.conj p r) q

/-- Math Workspace anchor: h-f49b71b42e29ad75

 Direct implication proof and exact sole countermodel of the reverse. -/
theorem implication_counterrow :
    Taut (.impl AImpl BImpl) ∧ ¬ Taut (.impl BImpl AImpl) ∧
    (∀ v : Atoms → Bool, eval v (.impl BImpl AImpl) = false ↔
      v 0 = true ∧ v 1 = false ∧ v 2 = false) := by
  have h : ∀ v : Atoms → Bool, eval v (.impl BImpl AImpl) = false ↔
      v 0 = true ∧ v 1 = false ∧ v 2 = false := by
    intro v
    simp only [BImpl,AImpl,p,q,r,eval]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> simp
  refine ⟨?_,?_,h⟩
  · intro v
    simp only [AImpl,BImpl,p,q,r,eval]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  · intro ht
    have hh := ht (assign true false false)
    have hf := (h (assign true false false)).mpr (by decide)
    rw [hf] at hh
    contradiction

def negatedF : Formula Atoms := .neg (.disj (.impl p q) (.neg r))
def nnfF : Formula Atoms := .conj (.conj p (.neg q)) r
def falseNNF : Formula Atoms := .conj (.disj p (.neg q)) r

def NegLiteralForm : Formula Atoms → Prop
  | .atom _ | .top | .bot => True
  | .neg (.atom _) => True
  | .neg _ => False
  | .conj A B | .disj A B => NegLiteralForm A ∧ NegLiteralForm B
  | .impl _ _ => False

/-- Math Workspace anchor: h-75b569c2f813094c

 The precise rewritten expression, syntactic negation-only-on-atoms,
and the countervaluation for the alternative. -/
theorem negation_normal_example :
    SemEquiv negatedF nnfF ∧ NegLiteralForm nnfF ∧
    ¬ SemEquiv negatedF falseNNF ∧
    eval (assign false false true) negatedF = false ∧
    eval (assign false false true) falseNNF = true := by
  refine ⟨?_,⟨⟨trivial,trivial⟩,trivial⟩,?_,by decide,by decide⟩
  · intro v
    simp only [negatedF,nnfF,p,q,r,eval]
    simp
  · intro h
    have hh := h (assign false false true)
    contradiction

section DualRows
variable {Atom : Type u} [DecidableEq Atom]

theorem vars_dual (A : Formula Atom) (h : ImpFree A) : vars (dual A h) = vars A := by
  induction A with
  | atom x => rfl
  | top => rfl
  | bot => rfl
  | neg A ih => exact ih h
  | conj A B ihA ihB => simp only [dual,vars,ihA h.1,ihB h.2]
  | disj A B ihA ihB => simp only [dual,vars,ihA h.1,ihB h.2]
  | impl A B => exact False.elim h

def flipRow (S : Finset Atom) (row : ↥S → Bool) : ↥S → Bool := fun x => !row x

omit [DecidableEq Atom] in
theorem flipRow_involutive (S : Finset Atom) (row : ↥S → Bool) :
    flipRow S (flipRow S row) = row := by
  funext x
  simp [flipRow]

/-- Actual row complement map, using support agreement outside the row. -/
theorem dualTableValue (A : Formula Atom) (hA : ImpFree A) (S : Finset Atom)
    (hS : vars A ⊆ S) (row : ↥S → Bool) :
    tableValue (dual A hA) S row = !tableValue A S (flipRow S row) := by
  unfold tableValue
  rw [(duality A hA).1]
  congr 1
  apply (finite_truth_table A S hS).1
  intro x hx
  simp [extend,complement,flipRow,hx]

abbrev TrueRows (A : Formula Atom) (S : Finset Atom) :=
  {row : ↥S → Bool // tableValue A S row = true}

abbrev FalseRows (A : Formula Atom) (S : Finset Atom) :=
  {row : ↥S → Bool // ¬ tableValue A S row = true}

/-- Explicit involution identifies the actual dual true rows with original
false rows. Neither card is assumed in the definition. -/
def trueDualEquiv (A : Formula Atom) (hA : ImpFree A) (S : Finset Atom)
    (hS : vars A ⊆ S) : TrueRows (dual A hA) S ≃ FalseRows A S where
  toFun x := ⟨flipRow S x.1,by
    intro h
    have hx := x.2
    rw [dualTableValue A hA S hS x.1,h] at hx
    contradiction⟩
  invFun x := ⟨flipRow S x.1,by
    rw [dualTableValue A hA S hS,flipRow_involutive]
    cases he : tableValue A S x.1
    · rfl
    · exact (x.2 he).elim⟩
  left_inv x := Subtype.ext (flipRow_involutive S x.1)
  right_inv x := Subtype.ext (flipRow_involutive S x.1)

theorem dual_count (A : Formula Atom) (hA : ImpFree A) (S : Finset Atom) (hS : vars A ⊆ S) :
    Fintype.card (TrueRows (dual A hA) S) =
      2^S.card - Fintype.card (TrueRows A S) := by
  rw [Fintype.card_congr (trueDualEquiv A hA S hS),
    Fintype.card_subtype_compl (fun row : ↥S → Bool => tableValue A S row = true),
    (finite_truth_table A S hS).2.1]

end DualRows

def balancedA : Formula Atoms := .disj (.conj p q) (.conj (.neg p) (.neg q))
def balancedD : Formula Atoms := .conj (.disj p q) (.disj (.neg p) (.neg q))
theorem balanced_impfree : ImpFree balancedA := ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩

/-- Math Workspace anchor: h-0a0a7e26725f3614

 The full generic row-cardinal identity, including one-row empty domain
and the specific equal-cardinality but nonequivalent source formulas. -/
theorem dual_row_count_example :
    (∀ (Atom : Type u) [DecidableEq Atom] (A : Formula Atom) (hA : ImpFree A) (S : Finset Atom),
      vars A ⊆ S → vars (dual A hA) = vars A ∧
      Fintype.card (TrueRows (dual A hA) S) = 2^S.card - Fintype.card (TrueRows A S)) ∧
    (∀ (Atom : Type u) [DecidableEq Atom] (A : Formula Atom) (hA : ImpFree A),
      vars A ⊆ ∅ →
      Fintype.card (TrueRows (dual A hA) (∅ : Finset Atom)) =
        1 - Fintype.card (TrueRows A (∅ : Finset Atom))) ∧
    dual balancedA balanced_impfree = balancedD ∧ vars balancedA = S2 ∧
    Fintype.card (TrueRows balancedA S2) = 2 ∧
    Fintype.card (TrueRows balancedD S2) = 2 ∧
    ¬ SemEquiv balancedA balancedD := by
  refine ⟨?_,?_,rfl,by decide,?_,?_,?_⟩
  · intro Atom _ A hA S hS
    exact ⟨vars_dual A hA,dual_count A hA S hS⟩
  · intro Atom _ A hA hS
    simpa using dual_count A hA ∅ hS
  · decide
  · decide
  · intro he
    have hh := he (assign true true false)
    contradiction

def Γ : Finset (Formula Atoms) := {p,.impl p q,.impl q r}
def Δ : Finset (Formula Atoms) := {.bot}

def lineExample : List (Formula Atoms) := [p,.impl p q,q,.impl q r,r]

theorem exampleLineProof : LineProof Γ lineExample := by
  apply LineProof.snoc (prev := [p,.impl p q,q,.impl q r]) (C := r)
  · apply LineProof.snoc (prev := [p,.impl p q,q]) (C := .impl q r)
    · apply LineProof.snoc (prev := [p,.impl p q]) (C := q)
      · apply LineProof.snoc (prev := [p]) (C := .impl p q)
        · apply LineProof.snoc (prev := []) (C := p)
          · exact LineProof.nil
          · exact Or.inl (by simp [Γ])
        · exact Or.inl (by simp [Γ])
      · exact Or.inr ⟨p,by simp,by simp⟩
    · exact Or.inl (by simp [Γ])
  · exact Or.inr ⟨q,by simp,by simp⟩

theorem only_bot_lines {L : List (Formula Atoms)} (h : LineProof Δ L) :
    ∀ A ∈ L, A = .bot := by
  induction h with
  | nil => simp
  | snoc h step ih =>
    intro A hA
    rcases List.mem_append.mp hA with hm|hm
    · exact ih A hm
    · simp only [List.mem_singleton] at hm
      subst A
      rcases step with hs|⟨B,hB,hi⟩
      · simpa [Δ] using hs
      · have hfalse := ih _ hi
        contradiction

/-- Math Workspace anchor: h-41e0f8ab0f0c167c

 Actual line proof with precisely the permitted rule, including two
different nonderivability tests (semantic countermodel and syntactic closure). -/
theorem modus_ponens_only_example :
    LineProof Γ lineExample ∧ lineExample.getLast (by decide) = r ∧
    (∀ A ∈ Γ, eval (assign true true true) A = true) ∧
    eval (assign true true true) (.neg p) = false ∧
    (¬ ∃ (L : List (Formula Atoms)) (hL : L ≠ []), LineProof Γ L ∧ L.getLast hL = .neg p) ∧
    Entails Δ r ∧
    (∀ L, LineProof Δ L → ∀ A ∈ L, A=.bot) ∧
    (¬ ∃ (L : List (Formula Atoms)) (hL : L ≠ []), LineProof Δ L ∧ L.getLast hL=r) := by
  have ht : ∀ A ∈ Γ, eval (assign true true true) A = true := by
    intro A hA
    simp only [Γ,Finset.mem_insert,Finset.mem_singleton] at hA
    rcases hA with rfl|rfl|rfl <;> decide
  refine ⟨exampleLineProof,rfl,ht,by decide,?_,?_,fun _ h => only_bot_lines h,?_⟩
  · rintro ⟨L,hL,hProof,he⟩
    have hf := (lineproof_sound hProof hL) (assign true true true) ht
    rw [he] at hf
    contradiction
  · intro v h
    have hf := h .bot (by simp [Δ])
    contradiction
  · rintro ⟨L,hL,hProof,he⟩
    have hf := only_bot_lines hProof _ (List.getLast_mem hL)
    rw [he] at hf
    contradiction

end MathLibrary.Logic.PropositionalExamples

#print axioms MathLibrary.Logic.PropositionalExamples.concrete_truth_tables
#print axioms MathLibrary.Logic.PropositionalExamples.implication_counterrow
#print axioms MathLibrary.Logic.PropositionalExamples.negation_normal_example
#print axioms MathLibrary.Logic.PropositionalExamples.dual_row_count_example
#print axioms MathLibrary.Logic.PropositionalExamples.modus_ponens_only_example
