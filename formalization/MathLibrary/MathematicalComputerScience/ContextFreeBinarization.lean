import MathLibrary.MathematicalComputerScience.ContextFreeTerminalIsolation
import Mathlib.Data.Finite.Sum
import Mathlib.Data.List.Infix

/-!
# Binary splitting of long production right sides

Each proper suffix of length at least two is tagged by its original rule.
The finite rule index prevents different chains from sharing a variable.
Expanding a tag means expanding its original suffix in the original order.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {T : Type} {g : ContextFreeGrammar T}
variable [DecidableEq T] [DecidableEq g.NT]

def binarySuffixes (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (ContextFreeRule T g.NT × List (Symbol T g.NT)) :=
  g.rules.biUnion fun rule =>
    (rule.output.tails.toFinset.filter (fun tail => 2 ≤ tail.length ∧ tail.length < rule.output.length)).image
      (fun tail => (rule,tail))

theorem mem_binarySuffixes {r : ContextFreeRule T g.NT} {rhs : List (Symbol T g.NT)} :
    (r,rhs) ∈ binarySuffixes g ↔ r ∈ g.rules ∧ rhs <:+ r.output ∧
      2 ≤ rhs.length ∧ rhs.length < r.output.length := by
  rw [binarySuffixes,Finset.mem_biUnion]
  constructor
  · rintro ⟨rule,present,appears⟩
    obtain ⟨suffix,mem,equality⟩ := Finset.mem_image.mp appears
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equality
    obtain ⟨h,comp⟩ := Finset.mem_filter.mp mem
    exact ⟨present,List.mem_tails _ _ |>.mp (List.mem_toFinset.mp h),comp⟩
  · rintro ⟨present,suffix,long,proper⟩
    exact ⟨r,present,Finset.mem_image.mpr ⟨rhs,Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((List.mem_tails _ _).mpr suffix),long,proper⟩,rfl⟩⟩

abbrev BinarySuffix (g : ContextFreeGrammar T) [DecidableEq g.NT] :=
  {pair : ContextFreeRule T g.NT × List (Symbol T g.NT) // pair ∈ binarySuffixes g}

abbrev BinaryName (g : ContextFreeGrammar T) [DecidableEq g.NT] := g.NT ⊕ BinarySuffix g

def binaryKeep : Symbol T g.NT → Symbol T (BinaryName g)
  | .terminal a => .terminal a
  | .nonterminal b => .nonterminal (.inl b)

def binaryUnfold : Symbol T (BinaryName g) → List (Symbol T g.NT)
  | .terminal a => [.terminal a]
  | .nonterminal (.inl b) => [.nonterminal b]
  | .nonterminal (.inr tag) => tag.val.2

@[simp] theorem binaryUnfold_keep (s : Symbol T g.NT) :
    binaryUnfold (binaryKeep s) = [s] := by cases s <;> rfl

@[simp] theorem binaryUnfold_keepList (rhs : List (Symbol T g.NT)) :
    (rhs.map binaryKeep).flatMap binaryUnfold = rhs := by
  induction rhs with
  | nil => rfl
  | cons first rest ih => simp [ih]

omit [DecidableEq T] [DecidableEq g.NT] in
private theorem suffix_after_head {r : ContextFreeRule T g.NT} {x : Symbol T g.NT} {xs : List (Symbol T g.NT)}
    (fits : x :: xs <:+ r.output) : xs <:+ r.output :=
  List.IsSuffix.trans ⟨[x],rfl⟩ fits

def nextBinarySuffix (r : ContextFreeRule T g.NT) (present : r ∈ g.rules)
    (x : Symbol T g.NT) (tail : List (Symbol T g.NT)) (fits : x :: tail <:+ r.output)
    (long : 2 ≤ tail.length) : BinarySuffix g :=
  ⟨(r,tail),mem_binarySuffixes.mpr
    ⟨present,suffix_after_head fits,long,by
      have len := fits.length_le
      rw [List.length_cons] at len
      omega⟩⟩

def binaryOutput (r : ContextFreeRule T g.NT) (present : r ∈ g.rules)
    (rhs : List (Symbol T g.NT)) (fits : rhs <:+ r.output) : List (Symbol T (BinaryName g)) :=
  match rhs with
  | x :: y :: z :: rest =>
    [binaryKeep x,.nonterminal (.inr (nextBinarySuffix r present x (y :: z :: rest) fits (by simp)))]
  | [] => []
  | [x] => [binaryKeep x]
  | [x,y] => [binaryKeep x,binaryKeep y]

theorem binaryOutput_unfold (r : ContextFreeRule T g.NT) (present : r ∈ g.rules)
    (rhs : List (Symbol T g.NT)) (fits : rhs <:+ r.output) :
    (binaryOutput r present rhs fits).flatMap binaryUnfold = rhs := by
  match rhs with
  | [] => rfl
  | [x] => simp [binaryOutput]
  | [x,y] => simp [binaryOutput]
  | x :: y :: z :: rest =>
    simp only [binaryOutput,List.flatMap_cons,List.flatMap_nil,binaryUnfold_keep,List.append_nil]
    rfl

def binarizeMainRule (r : {r : ContextFreeRule T g.NT // r ∈ g.rules}) :
    ContextFreeRule T (BinaryName g) :=
  ⟨.inl r.val.input,binaryOutput r.val r.property r.val.output (by exact ⟨[],rfl⟩)⟩

def binarizeAuxRule (tag : BinarySuffix g) : ContextFreeRule T (BinaryName g) :=
  ⟨.inr tag,binaryOutput tag.val.1 (mem_binarySuffixes.mp tag.property).1
    tag.val.2 (mem_binarySuffixes.mp tag.property).2.1⟩

def binarizeGrammar (g : ContextFreeGrammar T) [DecidableEq g.NT] : ContextFreeGrammar T where
  NT := BinaryName g
  initial := .inl g.initial
  rules := g.rules.attach.image binarizeMainRule ∪ (binarySuffixes g).attach.image binarizeAuxRule

theorem binarize_main_mem (r : {r : ContextFreeRule T g.NT // r ∈ g.rules}) :
    binarizeMainRule r ∈ (binarizeGrammar g).rules :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,Finset.mem_attach _ _,rfl⟩)

theorem binarize_aux_mem (tag : BinarySuffix g) : binarizeAuxRule tag ∈ (binarizeGrammar g).rules :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tag,Finset.mem_attach _ _,rfl⟩)

theorem binarize_rule_view {r : ContextFreeRule T (BinaryName g)} (present : r ∈ (binarizeGrammar g).rules) :
    (∃ old, r = binarizeMainRule (g := g) old) ∨ (∃ tag, r = binarizeAuxRule (g := g) tag) := by
  rcases Finset.mem_union.mp present with main | aux
  · obtain ⟨old,_,eq⟩ := Finset.mem_image.mp main
    exact Or.inl ⟨old,eq.symm⟩
  · obtain ⟨tag,_,eq⟩ := Finset.mem_image.mp aux
    exact Or.inr ⟨tag,eq.symm⟩

theorem binarize_derives_old {start finish : List (SententialSymbol (binarizeGrammar g))}
    (derives : (binarizeGrammar g).Derives start finish) :
    g.Derives (start.flatMap binaryUnfold) (finish.flatMap binaryUnfold) := by
  apply derives_flatMap_of_rules (source := binarizeGrammar g) (target := g) binaryUnfold ?_ derives
  intro r present
  rcases binarize_rule_view present with ⟨old,rfl⟩ | ⟨tag,rfl⟩
  · change g.Derives [.nonterminal old.val.input]
      ((binaryOutput old.val old.property old.val.output (by exact ⟨[],rfl⟩)).flatMap binaryUnfold)
    rw [binaryOutput_unfold]
    exact (show g.Produces [.nonterminal old.val.input] old.val.output from
      ⟨old.val,old.property,ContextFreeRule.Rewrites.input_output⟩).single
  · change g.Derives tag.val.2 ((binaryOutput tag.val.1 _ tag.val.2 _).flatMap binaryUnfold)
    rw [binaryOutput_unfold]

theorem binary_output_expands (r : ContextFreeRule T g.NT) (present : r ∈ g.rules)
    (rhs : List (Symbol T g.NT)) (fits : rhs <:+ r.output) :
    (binarizeGrammar g).Derives (binaryOutput r present rhs fits) (rhs.map binaryKeep) := by
  have expansion (size : ℕ) : ∀ (rhs : List (Symbol T g.NT)) (fits : rhs <:+ r.output),
      rhs.length ≤ size →
        (binarizeGrammar g).Derives (binaryOutput r present rhs fits) (rhs.map binaryKeep) := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro rhs fits bound
      match rhs with
      | [] => exact .refl _
      | [x] => exact .refl _
      | [x,y] => exact .refl _
      | x :: y :: z :: rest =>
        let tail := y :: z :: rest
        let tag := nextBinarySuffix r present x tail fits (by simp [tail])
        have tailFits := suffix_after_head fits
        have shorter : tail.length < size := by
          exact Nat.lt_of_succ_le (show tail.length + 1 ≤ size from bound)
        have sub := smaller tail.length shorter tail tailFits le_rfl
        have step : (binarizeGrammar g).Produces [.nonterminal (.inr tag)]
            (binaryOutput r present tail tailFits) :=
          ⟨binarizeAuxRule tag,binarize_aux_mem tag,ContextFreeRule.Rewrites.input_output⟩
        exact (step.single.trans sub).append_left [binaryKeep x]
  exact expansion rhs.length rhs fits le_rfl

theorem binarize_lifts_derives {start finish : List (SententialSymbol g)} (derives : g.Derives start finish) :
    (binarizeGrammar g).Derives (start.map binaryKeep) (finish.map binaryKeep) := by
  apply derives_map_of_rules (source := g) (target := binarizeGrammar g) binaryKeep ?_ derives
  intro r present
  have step : (binarizeGrammar g).Produces [.nonterminal (.inl r.input)]
      (binaryOutput r present r.output (by exact ⟨[],rfl⟩)) :=
    ⟨binarizeMainRule ⟨r,present⟩,binarize_main_mem ⟨r,present⟩,ContextFreeRule.Rewrites.input_output⟩
  exact step.single.trans (binary_output_expands r present r.output (by exact ⟨[],rfl⟩))

private theorem binary_unfold_terminal_word (word : List T) :
    (word.map (Symbol.terminal : T → SententialSymbol (binarizeGrammar g))).flatMap
      (binaryUnfold (g := g)) = word.map Symbol.terminal := by
  induction word with
  | nil => rfl
  | cons first rest ih =>
    change Symbol.terminal first :: ((rest.map Symbol.terminal).flatMap binaryUnfold) =
      Symbol.terminal first :: rest.map Symbol.terminal
    exact congrArg (List.cons (Symbol.terminal first)) ih

private theorem binary_keep_terminal_word (word : List T) :
    (word.map (Symbol.terminal : T → SententialSymbol g)).map (binaryKeep (g := g)) =
      (word.map Symbol.terminal : List (SententialSymbol (binarizeGrammar g))) := by
  induction word with
  | nil => rfl
  | cons first rest ih => exact congrArg (List.cons (Symbol.terminal first)) ih

/-- Math Workspace anchor: h-6dd846e09874bdc6 (binarize_language). -/
theorem binarize_language : (binarizeGrammar g).language = g.language := by
  ext word
  rw [ContextFreeGrammar.mem_language_iff,ContextFreeGrammar.mem_language_iff]
  constructor
  · intro fromBinary
    have simulated := binarize_derives_old fromBinary
    exact Eq.mp (congrArg (g.Derives [.nonterminal g.initial]) (binary_unfold_terminal_word (g := g) word)) simulated
  · intro original
    have simulated := binarize_lifts_derives original
    exact Eq.mp (congrArg ((binarizeGrammar g).Derives [.nonterminal (.inl g.initial)])
      (binary_keep_terminal_word (g := g) word)) simulated

theorem binarize_fresh (fresh : FreshStart g) : FreshStart (binarizeGrammar g) := by
  intro rule present
  have excludes (r : ContextFreeRule T g.NT) (mem : r ∈ g.rules) (rhs : List (Symbol T g.NT))
      (fits : rhs <:+ r.output) : Symbol.nonterminal (.inl g.initial) ∉ binaryOutput r mem rhs fits := by
    intro bad
    have unfolded : Symbol.nonterminal g.initial ∈ (binaryOutput r mem rhs fits).flatMap binaryUnfold :=
      List.mem_flatMap.mpr ⟨.nonterminal (.inl g.initial),bad,List.mem_singleton_self _⟩
    rw [binaryOutput_unfold] at unfolded
    exact fresh r mem (fits.subset unfolded)
  rcases binarize_rule_view present with ⟨old,rfl⟩ | ⟨tag,rfl⟩
  · exact excludes old.val old.property old.val.output (by exact ⟨[],rfl⟩)
  · exact excludes tag.val.1 (mem_binarySuffixes.mp tag.property).1 _ (mem_binarySuffixes.mp tag.property).2.1

theorem binaryOutput_pair_of_long (r : ContextFreeRule T g.NT) (present : r ∈ g.rules)
    (rhs : List (Symbol T g.NT)) (fits : rhs <:+ r.output) (long : 2 ≤ rhs.length)
    (allNonterminal : ∀ symbol ∈ rhs, ∃ n : g.NT, symbol = .nonterminal n) :
    ∃ a b, binaryOutput r present rhs fits = [.nonterminal a,.nonterminal b] := by
  match rhs with
  | [] => simp at long
  | [x] => simp at long
  | [x,y] =>
    obtain ⟨a,rfl⟩ := allNonterminal x (by simp)
    obtain ⟨b,rfl⟩ := allNonterminal y (by simp)
    exact ⟨_,_,rfl⟩
  | x :: y :: z :: tail =>
    obtain ⟨a,rfl⟩ := allNonterminal x (by simp)
    exact ⟨_,_,rfl⟩

private theorem binaryOutput_short (r : ContextFreeRule T g.NT) (mem : r ∈ g.rules)
    (rhs : List (Symbol T g.NT)) (fits : rhs <:+ r.output) (few : rhs.length ≤ 1) :
    binaryOutput r mem rhs fits = rhs.map binaryKeep := by
  match rhs with
  | [] => rfl
  | [x] => rfl
  | x :: y :: tail => simp at few

/-- Math Workspace anchor: h-6dd846e09874bdc6 (binarize_normal). -/
theorem binarize_normal (fresh : FreshStart g) (only : OnlyInitialEmpty g)
    (noUnit : ∀ r ∈ g.rules, ¬ IsUnitProduction r)
    (longOnly : ∀ r ∈ g.rules, 2 ≤ r.output.length →
      ∀ symbol ∈ r.output, ∃ n : g.NT, symbol = .nonterminal n) :
    InChomskyNormalForm (binarizeGrammar g) := by
  refine ⟨binarize_fresh fresh,?_⟩
  intro rule present
  rcases binarize_rule_view present with ⟨⟨old,mem⟩,rfl⟩ | ⟨tag,rfl⟩
  · cases rhs : old.output with
    | nil =>
      have mapped := binaryOutput_short old mem old.output (by exact ⟨[],rfl⟩) (by simp [rhs])
      exact Or.inl ⟨congrArg Sum.inl (only old mem rhs),
        mapped.trans (congrArg (List.map (binaryKeep (g := g))) rhs)⟩
    | cons head tail =>
      cases tail with
      | nil =>
        cases head with
        | terminal a =>
          have mapped := binaryOutput_short old mem old.output (by exact ⟨[],rfl⟩) (by simp [rhs])
          exact Or.inr (Or.inl ⟨a,mapped.trans (congrArg (List.map (binaryKeep (g := g))) rhs)⟩)
        | nonterminal b => exact (noUnit old mem ⟨b,rhs⟩).elim
      | cons next tail =>
        have length : 2 ≤ old.output.length := by rw [rhs]; simp
        exact Or.inr (Or.inr (binaryOutput_pair_of_long old mem old.output (by exact ⟨[],rfl⟩)
          length (longOnly old mem length)))
  · obtain ⟨mem,fits,long,_⟩ := mem_binarySuffixes.mp tag.property
    have originLong : 2 ≤ tag.val.1.output.length := long.trans fits.length_le
    exact Or.inr (Or.inr (binaryOutput_pair_of_long tag.val.1 mem tag.val.2 fits long
      (fun symbol occurs => longOnly tag.val.1 mem originLong symbol (fits.subset occurs))))

theorem binarize_finite_nonterminals [Finite g.NT] : Finite (binarizeGrammar g).NT := by
  change Finite (BinaryName g)
  infer_instance

end MathLibrary.MathematicalComputerScience.ContextFree
