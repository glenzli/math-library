import MathLibrary.MathematicalComputerScience.ColoredDyckWords
import MathLibrary.MathematicalComputerScience.ContextFreeDyckGrammars

/-! The actual unambiguous first-return grammar for colored Dyck words. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open DyckStep
universe u
variable {A : Type u}

def coloredTreeWord : Tree A → List (ColoredBracket A)
  | .nil => []
  | .node a left right => .opening a :: (coloredTreeWord left ++ .closing a :: coloredTreeWord right)

def preorderColors : Tree A → List A
  | .nil => []
  | .node a left right => a :: (preorderColors left ++ preorderColors right)

theorem read_colored_tree_word [DecidableEq A] (tree : Tree A) (stack : List A) :
    readColored (coloredTreeWord tree) stack = some stack := by
  induction tree generalizing stack with
  | nil => rfl
  | node a left right lhs rhs =>
    simp [coloredTreeWord,readColored,readColored_append,lhs,rhs]

theorem openingColors_append (w v : List (ColoredBracket A)) :
    openingColors (w++v) = openingColors w ++ openingColors v := by
  induction w with
  | nil => rfl
  | cons first rest ih => cases first <;> simp [openingColors,ih]

theorem colored_tree_word_openings (tree : Tree A) :
    openingColors (coloredTreeWord tree) = preorderColors tree := by
  induction tree with
  | nil => rfl
  | node a left right lhs rhs =>
    simp [coloredTreeWord,openingColors,openingColors_append,preorderColors,lhs,rhs]

theorem colored_tree_word_erases (tree : Tree A) :
    (coloredTreeWord tree).map eraseBracket = (DyckWord.ofTree (tree.map fun _ => ())).toList := by
  induction tree with
  | nil => rfl
  | node a left right lhs rhs =>
    simp only [coloredTreeWord,List.map_cons,List.map_append,eraseBracket]
    change U :: ((coloredTreeWord left).map eraseBracket ++ D :: (coloredTreeWord right).map eraseBracket) =
      (U :: ((DyckWord.ofTree (left.map fun _ => ())).toList ++ [D])) ++ (DyckWord.ofTree (right.map fun _ => ())).toList
    rw [lhs,rhs,List.cons_append,List.append_assoc,List.singleton_append]

theorem preorder_length (tree : Tree A) : (preorderColors tree).length = (tree.map fun _ => ()).numNodes := by
  induction tree with
  | nil => rfl
  | node a left right lhs rhs =>
    simp [preorderColors,Tree.map,Tree.numNodes,lhs,rhs]

theorem colored_tree_of_shape_palette (shape : Tree Unit) (palette : List A) (size : palette.length = shape.numNodes) :
    ∃ tree : Tree A, tree.map (fun _ => ()) = shape ∧ preorderColors tree = palette := by
  induction shape generalizing palette with
  | nil =>
    have empty : palette = [] := List.length_eq_zero_iff.mp size
    subst palette
    exact ⟨.nil,rfl,rfl⟩
  | node tag left right lhs rhs =>
    cases tag
    cases palette with
    | nil => simp [Tree.numNodes] at size
    | cons head tail =>
      have length : tail.length = left.numNodes + right.numNodes := by
        simp [Tree.numNodes] at size
        omega
      obtain ⟨l,lShape,lReads⟩ := lhs (tail.take left.numNodes) (by rw [List.length_take,length]; omega)
      obtain ⟨r,rShape,rReads⟩ := rhs (tail.drop left.numNodes) (by rw [List.length_drop,length]; omega)
      refine ⟨.node head l r,?_ ,?_⟩
      · exact congrArg₂ (Tree.node ()) lShape rShape
      · simp only [preorderColors,lReads,rReads,List.take_append_drop]

theorem colored_tree_by_shape_palette {first second : Tree A}
    (shape : (first.map fun _ => ()) = (second.map fun _ => ()))
    (palette : preorderColors first = preorderColors second) : first = second := by
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | node => cases shape
  | node a left right lhs rhs =>
    cases second with
    | nil => cases shape
    | node b l r =>
      obtain ⟨_,leftShape,rightShape⟩ := Tree.node.inj shape
      obtain ⟨rfl,colors⟩ := List.cons.inj palette
      have length : (preorderColors left).length = (preorderColors l).length := by
        rw [preorder_length,preorder_length,leftShape]
      obtain ⟨leftColors,rightColors⟩ := List.append_inj colors length
      exact congrArg₂ (Tree.node a) (lhs leftShape leftColors) (rhs rightShape rightColors)

abbrev coloredEmptyRule (A : Type u) : ContextFreeRule (ColoredBracket A) Unit := ⟨(),[]⟩

abbrev coloredReturnRule (a : A) : ContextFreeRule (ColoredBracket A) Unit :=
  ⟨(),[.terminal (.opening a),.nonterminal (),.terminal (.closing a),.nonterminal ()]⟩

abbrev coloredBracketGrammar (A : Type u) [Fintype A] [DecidableEq A] : ContextFreeGrammar (ColoredBracket A) where
  NT := Unit
  initial := ()
  rules := insert (coloredEmptyRule A) (Finset.univ.image coloredReturnRule)

variable [Fintype A] [DecidableEq A]

theorem colored_empty_mem : coloredEmptyRule A ∈ (coloredBracketGrammar A).rules :=
  Finset.mem_insert_self _ _

theorem colored_return_mem (a : A) : coloredReturnRule a ∈ (coloredBracketGrammar A).rules :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)

def coloredParseOfTree : Tree A → ParseTree (coloredBracketGrammar A) (.nonterminal ())
  | .nil => ParseTree.production (g := coloredBracketGrammar A) () [] colored_empty_mem .nil
  | .node a l r => ParseTree.production (g := coloredBracketGrammar A) () (coloredReturnRule a).output (colored_return_mem a)
    (.cons (.terminal (ColoredBracket.opening a)) (.cons (coloredParseOfTree l)
      (.cons (.terminal (ColoredBracket.closing a)) (.cons (coloredParseOfTree r) .nil))))

theorem colored_parse_yield (tree : Tree A) : (coloredParseOfTree tree).yield = coloredTreeWord tree := by
  induction tree with
  | nil => rfl
  | node a l r lhs rhs =>
    change .opening a :: ((coloredParseOfTree l).yield ++ .closing a :: ((coloredParseOfTree r).yield ++ [])) =
      .opening a :: (coloredTreeWord l ++ .closing a :: coloredTreeWord r)
    rw [lhs,rhs,List.append_nil]

theorem colored_parse_surjective : Function.Surjective (coloredParseOfTree (A := A)) := by
  have sizeProof (size : ℕ) : ∀ t : ParseTree (coloredBracketGrammar A) (.nonterminal ()),
      t.rules.length ≤ size → ∃ tree, coloredParseOfTree tree = t := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro t bounded
      cases t with
      | production input rhs present children =>
        cases input
        rcases Finset.mem_insert.mp present with empty | nonempty
        · have output : rhs = [] := congrArg ContextFreeRule.output empty
          subst rhs
          cases children
          exact ⟨.nil,rfl⟩
        · obtain ⟨a,_,same⟩ := Finset.mem_image.mp nonempty
          have output : rhs = (coloredReturnRule a).output := (congrArg ContextFreeRule.output same).symm
          subst rhs
          change ParseForest (coloredBracketGrammar A)
            [.terminal (.opening a),.nonterminal (),.terminal (.closing a),.nonterminal ()] at children
          cases children with
          | cons opening children =>
            cases opening
            cases children with
            | cons left children =>
              cases children with
              | cons closing children =>
                cases closing
                cases children with
                | cons right endTrees =>
                  cases endTrees
                  simp only [ParseTree.rules,ParseForest.rules,List.length_cons,List.append_nil,List.length_append,
                    List.nil_append] at bounded
                  obtain ⟨l,rfl⟩ := smaller left.rules.length (by omega) left le_rfl
                  obtain ⟨r,rfl⟩ := smaller right.rules.length (by omega) right le_rfl
                  exact ⟨.node a l r,rfl⟩
  exact fun tree => sizeProof tree.rules.length tree le_rfl

omit [Fintype A] [DecidableEq A] in
theorem colored_tree_word_injective : Function.Injective (coloredTreeWord (A := A)) := by
  intro first second equality
  apply colored_tree_by_shape_palette
  · have shape := congrArg (List.map eraseBracket) equality
    rw [colored_tree_word_erases,colored_tree_word_erases] at shape
    have rooted := congrArg DyckWord.toTree (DyckWord.ext shape)
    simpa only [DyckWord.toTree_ofTree] using rooted
  · exact (colored_tree_word_openings first).symm.trans
      ((congrArg openingColors equality).trans (colored_tree_word_openings second))

omit [Fintype A] in
theorem colored_word_has_tree (word : List (ColoredBracket A)) (reads : readColored word [] = some []) :
    ∃ tree : Tree A, coloredTreeWord tree = word := by
  let degree := (word.map eraseBracket).count U
  let plain := erasedDyckOfColored (⟨word,reads,rfl⟩ : ColoredDyckDegree A degree)
  have paletteSize : (openingColors word).length = plain.toTree.numNodes :=
    (openingColors_length word).trans plain.numNodes_toTree.symm
  obtain ⟨tree,shape,palette⟩ := colored_tree_of_shape_palette plain.toTree (openingColors word) paletteSize
  have sameShape : (coloredTreeWord tree).map eraseBracket = word.map eraseBracket := by
    rw [colored_tree_word_erases,shape,DyckWord.ofTree_toTree]
    rfl
  have samePalette : openingColors (coloredTreeWord tree) = openingColors word :=
    (colored_tree_word_openings tree).trans palette
  have code := decorate_inverts_scan (read_colored_tree_word tree [])
  rw [sameShape,samePalette,decorate_inverts_scan reads] at code
  exact ⟨tree,congrArg Prod.fst (Option.some.inj code).symm⟩

/-- Math Workspace anchor: h-df30c6c9f219dc76 (colored_grammar_language). -/
theorem colored_grammar_language (word : List (ColoredBracket A)) :
    word ∈ (coloredBracketGrammar A).language ↔ readColored word [] = some [] := by
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    obtain ⟨t,rfl⟩ := colored_parse_surjective tree
    exact (congrArg (fun w => readColored w []) (colored_parse_yield (A := A) t)).trans
      (read_colored_tree_word t [])
  · intro good
    obtain ⟨tree,same⟩ := colored_word_has_tree word good
    exact ⟨coloredParseOfTree tree,(colored_parse_yield tree).trans same⟩

/-- Math Workspace anchor: h-df30c6c9f219dc76 (colored_grammar_unambiguous). -/
theorem colored_grammar_unambiguous : Unambiguous (coloredBracketGrammar A) := by
  intro first second equal
  obtain ⟨l,rfl⟩ := colored_parse_surjective first
  obtain ⟨r,rfl⟩ := colored_parse_surjective second
  have words := (colored_parse_yield l).symm.trans (equal.trans (colored_parse_yield r))
  exact congrArg coloredParseOfTree (colored_tree_word_injective words)

end MathLibrary.MathematicalComputerScience.ContextFree
