import MathLibrary.MathematicalComputerScience.CYKParseCardinality

/-! The finite sets of ordered parse trees with a prescribed yield length. -/

set_option autoImplicit false
open scoped BigOperators

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

abbrev DegreeParses (g : ContextFreeGrammar T) (a : g.NT) (n : ℕ) :=
  {tree : ParseTree g (.nonterminal a) // tree.yield.length = n}

def degreeZeroParseEquiv (a : g.NT) : DegreeParses g a 0 ≃ CompleteParses g a [] where
  toFun tree := ⟨tree.val,List.length_eq_zero_iff.mp tree.property⟩
  invFun tree := ⟨tree.val,List.length_eq_zero_iff.mpr tree.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype T] [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]

def lexicalChoices (g : ContextFreeGrammar T) [Fintype T] [DecidableEq g.NT] [DecidableEq T]
    (a : g.NT) : Finset T :=
  Finset.univ.filter (fun letter => lexicalProduction g a letter ∈ g.rules)

omit [Fintype g.NT] in
@[simp] theorem mem_lexicalChoices {a : g.NT} {letter : T} :
    letter ∈ lexicalChoices g a ↔ lexicalProduction g a letter ∈ g.rules := by simp [lexicalChoices]

omit [Fintype g.NT] in
noncomputable def degreeOneParseEquiv (normal : InChomskyNormalForm g) (a : g.NT) :
    DegreeParses g a 1 ≃ ↥(lexicalChoices g a) := by
  let assemble (word : ↥(lexicalChoices g a)) : DegreeParses g a 1 :=
    ⟨lexicalTree (mem_lexicalChoices.mp word.property),rfl⟩
  refine (Equiv.ofBijective assemble ⟨?_,?_⟩).symm
  · intro first second same
    have word := congrArg (fun t : DegreeParses g a 1 => t.val.yield) same
    exact Subtype.ext (List.cons.inj word).1
  · intro tree
    obtain ⟨letter,reads⟩ := List.length_eq_one_iff.mp tree.property
    obtain ⟨present,treeEq⟩ := singleton_parse_is_lexical normal ⟨tree.val,reads⟩
    exact ⟨⟨letter,mem_lexicalChoices.mpr present⟩,Subtype.ext treeEq.symm⟩

abbrev DegreeSplitPieces (a : g.NT) (n : ℕ) :=
  Σ pair : ↥(binaryChoices g a), Σ cut : ↥(cykCutSet n),
    DegreeParses g pair.val.1 cut.val × DegreeParses g pair.val.2 (n-cut.val)

def assembleDegreeParse {a : g.NT} {n : ℕ} : DegreeSplitPieces a n → DegreeParses g a n
  | ⟨⟨(b,c),row⟩,⟨cut,within⟩,⟨left,leftLen⟩,⟨right,rightLen⟩⟩ =>
    ⟨binaryTree ((mem_binaryChoices a b c).mp row) left right,by
      rw [binaryTree_yield,List.length_append,leftLen,rightLen]
      change cut + (n-cut) = n
      have bound := (mem_cykCutSet.mp within).2
      omega⟩

omit [Fintype T] in
theorem assembleDegreeParse_injective (a : g.NT) (n : ℕ) :
    Function.Injective (assembleDegreeParse (a := a) (n := n)) := by
  rintro ⟨⟨⟨b,c⟩,row⟩,⟨cut,within⟩,⟨left,leftLen⟩,⟨right,rightLen⟩⟩
    ⟨⟨⟨b',c'⟩,row'⟩,⟨cut',within'⟩,⟨left',leftLen'⟩,⟨right',rightLen'⟩⟩ equal
  have same := congrArg Subtype.val equal
  change binaryTree ((mem_binaryChoices a b c).mp row) left right =
    binaryTree ((mem_binaryChoices a b' c').mp row') left' right' at same
  unfold binaryTree at same
  have output := (ParseTree.production.inj same).1
  have leftLabel : b = b' := Symbol.nonterminal.inj (List.cons.inj output).1
  have rightLabel : c = c' := Symbol.nonterminal.inj (List.cons.inj (List.cons.inj output).2).1
  subst b'
  subst c'
  have forest := eq_of_heq (ParseTree.production.inj same).2
  have leftEq := (ParseForest.cons.inj forest).1
  have rightEq := (ParseForest.cons.inj (ParseForest.cons.inj forest).2).1
  subst left'
  subst right'
  obtain rfl := leftLen.symm.trans leftLen'
  rfl

omit [Fintype T] in
theorem assembleDegreeParse_surjective (normal : InChomskyNormalForm g) (a : g.NT) (n : ℕ)
    (long : 2 ≤ n) : Function.Surjective (assembleDegreeParse (a := a) (n := n)) := by
  rintro ⟨tree,reads⟩
  rcases cnf_tree_cases normal tree with ⟨_,present,rfl⟩ | ⟨letter,present,rfl⟩ |
    ⟨b,c,present,left,right,rfl⟩
  · rw [emptyTree_yield,List.length_nil] at reads
    omega
  · rw [lexicalTree_yield,List.length_singleton] at reads
    omega
  · rw [binaryTree_yield,List.length_append] at reads
    have nonempty := cnf_child_nonempty normal present left right
    have rightSize := List.length_pos_of_ne_nil nonempty.2
    have within : left.yield.length ∈ cykCutSet n :=
      mem_cykCutSet.mpr ⟨List.length_pos_of_ne_nil nonempty.1,by omega⟩
    have rightLength : right.yield.length = n-left.yield.length := by omega
    exact ⟨⟨⟨(b,c),(mem_binaryChoices a b c).mpr present⟩,⟨left.yield.length,within⟩,
      ⟨left,rfl⟩,⟨right,rightLength⟩⟩,Subtype.ext rfl⟩

/-- Math Workspace anchor: h-cc66b7e530f7c4e5 (cnfDegreeSplitEquiv). -/
noncomputable def cnfDegreeSplitEquiv (normal : InChomskyNormalForm g) (a : g.NT) (n : ℕ)
    (long : 2 ≤ n) : DegreeParses g a n ≃ DegreeSplitPieces a n :=
  (Equiv.ofBijective assembleDegreeParse ⟨assembleDegreeParse_injective a n,
    assembleDegreeParse_surjective normal a n long⟩).symm

/-- Math Workspace anchor: h-cc66b7e530f7c4e5 (finite_cnf_degree_parses). -/
theorem finite_cnf_degree_parses (normal : InChomskyNormalForm g) (a : g.NT) (n : ℕ) :
    Finite (DegreeParses g a n) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n smaller =>
    cases n with
    | zero =>
      letI := finite_cnf_parses normal a []
      exact Finite.of_equiv _ (degreeZeroParseEquiv a).symm
    | succ n =>
      cases n with
      | zero => exact Finite.of_equiv _ (degreeOneParseEquiv normal a).symm
      | succ n =>
        let degree := n+2
        letI fibers : ∀ (pair : ↥(binaryChoices g a)) (cut : ↥(cykCutSet degree)),
            Finite (DegreeParses g pair.val.1 cut.val × DegreeParses g pair.val.2 (degree-cut.val)) := by
          intro pair cut
          obtain ⟨positive,less⟩ := mem_cykCutSet.mp cut.property
          letI := smaller cut.val less pair.val.1
          letI := smaller (degree-cut.val) (by omega) pair.val.2
          infer_instance
        letI rows : ∀ pair : ↥(binaryChoices g a),
            Finite (Σ cut : ↥(cykCutSet degree),
              DegreeParses g pair.val.1 cut.val × DegreeParses g pair.val.2 (degree-cut.val)) :=
          fun _ => inferInstance
        exact Finite.of_equiv (DegreeSplitPieces a degree) (cnfDegreeSplitEquiv normal a degree (by omega)).symm

noncomputable def degreeParseCount (g : ContextFreeGrammar T) (a : g.NT) (n : ℕ) : ℕ :=
  Nat.card (DegreeParses g a n)

omit [Fintype T] [Fintype g.NT] in
theorem degree_parse_count_zero (normal : InChomskyNormalForm g) (a : g.NT) :
    degreeParseCount g a 0 = if emptyProduction g a ∈ g.rules then 1 else 0 :=
  (Nat.card_congr (degreeZeroParseEquiv a)).trans (cnf_parse_count_empty normal a)

omit [Fintype g.NT] in
theorem degree_parse_count_one (normal : InChomskyNormalForm g) (a : g.NT) :
    degreeParseCount g a 1 = (lexicalChoices g a).card := by
  rw [degreeParseCount,Nat.card_congr (degreeOneParseEquiv normal a),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem degree_parse_count_split (normal : InChomskyNormalForm g) (a : g.NT) (n : ℕ)
    (long : 2 ≤ n) : degreeParseCount g a n =
      ∑ pair ∈ binaryChoices g a, ∑ cut ∈ cykCutSet n,
        degreeParseCount g pair.1 cut * degreeParseCount g pair.2 (n-cut) := by
  letI fibers : ∀ (pair : ↥(binaryChoices g a)) (cut : ↥(cykCutSet n)),
      Finite (DegreeParses g pair.val.1 cut.val × DegreeParses g pair.val.2 (n-cut.val)) := by
    intro pair cut
    letI := finite_cnf_degree_parses normal pair.val.1 cut.val
    letI := finite_cnf_degree_parses normal pair.val.2 (n-cut.val)
    infer_instance
  letI rows : ∀ pair : ↥(binaryChoices g a),
      Finite (Σ cut : ↥(cykCutSet n), DegreeParses g pair.val.1 cut.val × DegreeParses g pair.val.2 (n-cut.val)) :=
    fun _ => inferInstance
  calc
    _ = Nat.card (DegreeSplitPieces a n) := Nat.card_congr (cnfDegreeSplitEquiv normal a n long)
    _ = ∑ pair : ↥(binaryChoices g a), ∑ cut : ↥(cykCutSet n),
        degreeParseCount g pair.val.1 cut.val * degreeParseCount g pair.val.2 (n-cut.val) := by
      simp only [DegreeSplitPieces,Nat.card_sigma,Nat.card_prod,degreeParseCount]
    _ = _ := by
      rw [Finset.sum_subtype (binaryChoices g a) (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro pair _
      rw [Finset.sum_subtype (cykCutSet n) (fun _ => Iff.rfl)]

end MathLibrary.MathematicalComputerScience.ContextFree
