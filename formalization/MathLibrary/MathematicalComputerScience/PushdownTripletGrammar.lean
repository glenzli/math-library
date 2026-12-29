import MathLibrary.MathematicalComputerScience.PushdownStackDecomposition
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# From an empty-stack pushdown machine to a context-free grammar

The variable (q, X, q') describes exactly the words that remove one stack
symbol from q to q'. Each transition gives actual finite productions indexed
by the intermediate states encountered while removing its pushed symbols.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

open PushdownMachine.StackRun

universe u

variable {T : Type u} {Q Γ : Type}

abbrev PopVariable (Q Γ : Type) := Option (Q × Γ × Q)

inductive PopLabels (T : Type u) {Q Γ : Type} :
    Q → List Γ → Q → List (Symbol T (PopVariable Q Γ)) → Prop where
  | nil (q : Q) : PopLabels T q [] q []
  | cons {q middle finish : Q} {symbol : Γ} {stack : List Γ}
      {rhs : List (Symbol T (PopVariable Q Γ))} (rest : PopLabels T middle stack finish rhs) :
    PopLabels T q (symbol :: stack) finish (.nonterminal (some (q,symbol,middle)) :: rhs)

def popVariableRows (T : Type u) [Fintype Q] [DecidableEq Q] [DecidableEq Γ] [DecidableEq T] :
    List Γ → Q → Finset (Q × List (Symbol T (PopVariable Q Γ)))
  | [], q => {(q,[])}
  | top :: tail, q => Finset.univ.biUnion fun middle : Q =>
    (popVariableRows T tail middle).image fun row =>
      (row.1,.nonterminal (some (q,top,middle)) :: row.2)

variable [Fintype Q] [DecidableEq Q] [DecidableEq Γ] [DecidableEq T]

theorem mem_popVariableRows {q finish : Q} {stack : List Γ}
    {rhs : List (Symbol T (PopVariable Q Γ))} :
    (finish,rhs) ∈ popVariableRows T stack q ↔ PopLabels T q stack finish rhs := by
  induction stack generalizing q finish rhs with
  | nil =>
    constructor
    · intro h
      have eq : (finish,rhs) = (q,[]) := Finset.mem_singleton.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .nil _
    · intro labels
      cases labels
      exact Finset.mem_singleton_self _
  | cons top tail ih =>
    rw [popVariableRows,Finset.mem_biUnion]
    constructor
    · rintro ⟨middle,_,mem⟩
      obtain ⟨⟨endState,rest⟩,present,eq⟩ := Finset.mem_image.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .cons (ih.mp present)
    · intro labels
      cases labels with
      | @cons _ middle _ _ _ rhs rest =>
        exact ⟨middle,Finset.mem_univ _,Finset.mem_image.mpr ⟨(_,rhs),ih.mpr rest,rfl⟩⟩

def popProduction (r : PushdownRule T Q Γ) (finish : Q)
    (rhs : List (Symbol T (PopVariable Q Γ))) : ContextFreeRule T (PopVariable Q Γ) :=
  ⟨some (r.sourceState,r.top,finish), r.input.toList.map Symbol.terminal ++ rhs⟩

def popStartProduction (p : PushdownMachine T Q Γ) (q : Q) :
    ContextFreeRule T (PopVariable Q Γ) :=
  ⟨none,[.nonterminal (some (p.initial,p.initialSymbol,q))]⟩

def tripletGrammar (p : PushdownMachine T Q Γ) : ContextFreeGrammar T where
  NT := PopVariable Q Γ
  initial := none
  rules := (p.rules.biUnion fun r =>
    (popVariableRows T r.push r.nextState).image fun row => popProduction r row.1 row.2) ∪
    Finset.univ.image (popStartProduction p)

theorem triplet_grammar_nonterminals_finite [Finite Γ] (p : PushdownMachine T Q Γ) :
    Finite (tripletGrammar p).NT := by
  change Finite (PopVariable Q Γ)
  infer_instance

variable {p : PushdownMachine T Q Γ}

theorem popProduction_mem {r : PushdownRule T Q Γ} (present : r ∈ p.rules) {finish : Q}
    {rhs : List (Symbol T (PopVariable Q Γ))} (labels : PopLabels T r.nextState r.push finish rhs) :
    popProduction r finish rhs ∈ (tripletGrammar p).rules :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨r,present,Finset.mem_image.mpr ⟨(finish,rhs),mem_popVariableRows.mpr labels,rfl⟩⟩)

theorem popStartProduction_mem (p : PushdownMachine T Q Γ) (q : Q) :
    popStartProduction p q ∈ (tripletGrammar p).rules :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩)

private theorem popProduction_view {q finish : Q} {top : Γ}
    {rhs : List (Symbol T (PopVariable Q Γ))}
    (present : (⟨some (q,top,finish),rhs⟩ : ContextFreeRule T (PopVariable Q Γ)) ∈ (tripletGrammar p).rules) :
    ∃ r ∈ p.rules, ∃ vars, r.sourceState = q ∧ r.top = top ∧
      rhs = r.input.toList.map Symbol.terminal ++ vars ∧ PopLabels T r.nextState r.push finish vars := by
  rcases Finset.mem_union.mp present with fromPop | fromStart
  · obtain ⟨r,member,contains⟩ := Finset.mem_biUnion.mp fromPop
    obtain ⟨⟨last,vars⟩,row,equality⟩ := Finset.mem_image.mp contains
    change popProduction r last vars = _ at equality
    simp only [popProduction,ContextFreeRule.mk.injEq,Option.some.injEq,Prod.mk.injEq] at equality
    obtain ⟨⟨state,symbol,rfl⟩,reads⟩ := equality
    exact ⟨r,member,vars,state,symbol,reads.symm,mem_popVariableRows.mp row⟩
  · obtain ⟨_,_,equality⟩ := Finset.mem_image.mp fromStart
    cases congrArg ContextFreeRule.input equality

private theorem popStartProduction_view {rhs : List (Symbol T (PopVariable Q Γ))}
    (present : (⟨none,rhs⟩ : ContextFreeRule T (PopVariable Q Γ)) ∈ (tripletGrammar p).rules) :
    ∃ q : Q, rhs = [.nonterminal (some (p.initial,p.initialSymbol,q))] := by
  rcases Finset.mem_union.mp present with fromPop | fromStart
  · obtain ⟨r,_,contains⟩ := Finset.mem_biUnion.mp fromPop
    obtain ⟨⟨last,vars⟩,_,equality⟩ := Finset.mem_image.mp contains
    change popProduction r last vars = _ at equality
    cases congrArg ContextFreeRule.input equality
  · obtain ⟨q,_,equality⟩ := Finset.mem_image.mp fromStart
    exact ⟨q,(congrArg ContextFreeRule.output equality).symm⟩

private theorem pops_to_forest {q finish : Q} {stack : List Γ} {word : List T} {count : ℕ}
    (pops : Pops p q stack word count finish)
    (smaller : ∀ {q' finish' : Q} {top : Γ} {word' : List T} {steps : ℕ},
      steps ≤ count → p.StackRun q' [top] word' steps finish' [] →
        ∃ t : ParseTree (tripletGrammar p) (.nonterminal (some (q',top,finish'))), t.yield = word') :
    ∃ rhs, PopLabels T q stack finish rhs ∧
      ∃ trees : ParseForest (tripletGrammar p) rhs, trees.yield = word := by
  induction pops with
  | nil => exact ⟨[],.nil _,.nil,rfl⟩
  | cons first rest ih =>
    obtain ⟨front,frontReads⟩ := smaller (by omega) first
    obtain ⟨rhs,labels,trees,reads⟩ := ih (fun bound run => smaller (by omega) run)
    exact ⟨_,.cons labels,.cons front trees,congrArg₂ List.append frontReads reads⟩

/-- Math Workspace anchor: h-0c0f2c142fb0e0ef (triplet_tree_of_stackRun). -/
theorem triplet_tree_of_stackRun {q finish : Q} {top : Γ} {word : List T} {count : ℕ}
    (run : p.StackRun q [top] word count finish []) :
    ∃ t : ParseTree (tripletGrammar p) (.nonterminal (some (q,top,finish))), t.yield = word := by
  induction count using Nat.strong_induction_on generalizing q finish top word with
  | h count smaller =>
    cases run with
    | @step rule member tail word count finish final rest =>
      simp only [List.append_nil] at rest
      have pops := rest.toPops
      obtain ⟨rhs,labels,children,reads⟩ := pops_to_forest pops
        (fun bound shorter => smaller _ (by omega) shorter)
      let initialLetters := ParseForest.terminals (tripletGrammar p) rule.input.toList
      refine ⟨.production _ _ (popProduction_mem member labels) (initialLetters.append children),?_⟩
      change (initialLetters.append children).yield = _
      rw [ParseForest.append_yield,ParseForest.terminals_yield,reads]


private theorem triplet_forest_nil (trees : ParseForest (tripletGrammar p) []) :
    trees = .nil := by cases trees; rfl

private theorem triplet_forest_cons {symbol : SententialSymbol (tripletGrammar p)}
    {rhs : List (SententialSymbol (tripletGrammar p))}
    (trees : ParseForest (tripletGrammar p) (symbol :: rhs)) :
    ∃ first tail, trees = .cons first tail := by cases trees; exact ⟨_,_,rfl⟩

private theorem triplet_terminal {letter : T}
    (tree : ParseTree (tripletGrammar p) (.terminal letter)) :
    tree = .terminal letter := by cases tree; rfl

private theorem single_terminal_prefix {initialLetters : List T} {rhs : List (Symbol T (PopVariable Q Γ))}
    (trees : ParseForest (tripletGrammar p) (initialLetters.map Symbol.terminal ++ rhs)) :
    ∃ tail : ParseForest (tripletGrammar p) rhs, trees.yield = initialLetters ++ tail.yield ∧
      trees.rules = tail.rules := by
  induction initialLetters with
  | nil => exact ⟨trees,rfl,rfl⟩
  | cons first rest ih =>
    obtain ⟨head,children,rfl⟩ := triplet_forest_cons trees
    rw [triplet_terminal head]
    obtain ⟨tail,reads,rules⟩ := ih children
    exact ⟨tail,congrArg (List.cons first) reads,rules⟩

private theorem forest_to_pops {q finish : Q} {stack : List Γ}
    {rhs : List (Symbol T (PopVariable Q Γ))} (labels : PopLabels T q stack finish rhs)
    (trees : ParseForest (tripletGrammar p) rhs)
    (smaller : ∀ {q' finish' : Q} {top : Γ}
      (child : ParseTree (tripletGrammar p) (.nonterminal (some (q',top,finish')))),
      child.rules.length ≤ trees.rules.length →
        ∃ steps, p.StackRun q' [top] child.yield steps finish' []) :
    ∃ count, Pops p q stack trees.yield count finish := by
  induction labels with
  | nil => rw [triplet_forest_nil trees]; exact ⟨0,.nil _⟩
  | cons rest ih =>
    obtain ⟨head,tail,rfl⟩ := triplet_forest_cons trees
    obtain ⟨n,first⟩ := smaller head (by
      simp only [ParseForest.rules,List.length_append]
      exact Nat.le_add_right _ _)
    obtain ⟨m,last⟩ := ih tail (fun child bound => smaller child (by
      simp only [ParseForest.rules,List.length_append]
      exact bound.trans (Nat.le_add_left _ _)))
    exact ⟨n+m,.cons first last⟩

/-- Math Workspace anchor: h-0c0f2c142fb0e0ef (stackRun_of_triplet_tree). -/
theorem stackRun_of_triplet_tree {q finish : Q} {top : Γ}
    (tree : ParseTree (tripletGrammar p) (.nonterminal (some (q,top,finish)))) :
    ∃ count, p.StackRun q [top] tree.yield count finish [] := by
  have proof (budget : ℕ) : ∀ {q' finish' : Q} {top' : Γ}
      (t : ParseTree (tripletGrammar p) (.nonterminal (some (q',top',finish')))),
      t.rules.length ≤ budget → ∃ steps, p.StackRun q' [top'] t.yield steps finish' [] := by
    induction budget using Nat.strong_induction_on with
    | h budget ih =>
      intro q' finish' top' t bounded
      cases t with
      | production _ rhs present trees =>
        obtain ⟨r,member,vars,state,symbol,rfl,labels⟩ := popProduction_view present
        subst q'
        subst top'
        obtain ⟨tail,reads,rules⟩ := single_terminal_prefix trees
        change trees.rules.length + 1 ≤ budget at bounded
        obtain ⟨count,pops⟩ := forest_to_pops labels tail (fun child smaller =>
          ih child.rules.length (by rw [rules] at bounded; omega) child le_rfl)
        refine ⟨count + 1,?_⟩
        change p.StackRun _ [_] trees.yield _ _ []
        rw [reads]
        exact .step r member (by simpa only [List.append_nil] using pops.toStackRun)
  exact proof tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-0c0f2c142fb0e0ef (triplet_grammar_language). -/
theorem triplet_grammar_language (p : PushdownMachine T Q Γ) :
    (tripletGrammar p).language = p.emptyStackLanguage := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,reads⟩
    cases tree with
    | production _ _ present trees =>
      obtain ⟨finish,rfl⟩ := popStartProduction_view present
      obtain ⟨child,tail,rfl⟩ := triplet_forest_cons trees
      rw [triplet_forest_nil tail] at reads
      obtain ⟨count,run⟩ := stackRun_of_triplet_tree child
      have readEq : child.yield = word := by simpa only [ParseTree.yield,ParseForest.yield,List.append_nil] using reads
      refine ⟨finish,?_⟩
      rw [← readEq]
      simpa only [List.append_nil] using run.toRun []
  · rintro ⟨q,run⟩
    obtain ⟨letters,count,readEq,stackRun⟩ := PushdownMachine.StackRun.fromRun run
    change word = letters ++ [] at readEq
    rw [List.append_nil] at readEq
    obtain ⟨tree,reads⟩ := triplet_tree_of_stackRun stackRun
    exact ⟨.production _ _ (popStartProduction_mem p q) (.cons tree .nil),by
      simpa only [ParseTree.yield,ParseForest.yield,List.append_nil,readEq] using reads⟩

end MathLibrary.MathematicalComputerScience.ContextFree
