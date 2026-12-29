import MathLibrary.MathematicalComputerScience.ColoredPushdownBlockScans
import MathLibrary.MathematicalComputerScience.ColoredDyckRegularImage

/-! The Dyck representation with a positive, numbered color alphabet. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {A B : Type}

def relabelBracket (f : A → B) : ColoredBracket A → ColoredBracket B
  | .opening a => .opening (f a)
  | .closing a => .closing (f a)

theorem relabel_bracket_inverse (names : A ≃ B) (letter : ColoredBracket A) :
    relabelBracket names.symm (relabelBracket names letter) = letter := by
  cases letter <;> simp [relabelBracket]

theorem read_relabel_brackets [DecidableEq A] [DecidableEq B] (names : A ≃ B)
    (word : List (ColoredBracket A)) (stack : List A) :
    readColored (word.map (relabelBracket names)) (stack.map names) =
      (readColored word stack).map (List.map names) := by
  induction word generalizing stack with
  | nil => rfl
  | cons letter rest ih =>
    cases letter with
    | opening color => exact ih (color :: stack)
    | closing color =>
      cases stack with
      | nil => rfl
      | cons top tail =>
        by_cases matchColor : color = top
        · subst top
          simpa only [List.map_cons,relabelBracket,readColored,if_pos rfl] using ih tail
        · have mismatch : names color ≠ names top := fun equal => matchColor (names.injective equal)
          simp only [List.map_cons,relabelBracket,readColored,if_neg matchColor,if_neg mismatch,Option.map_none]

def HasDyckRegularRepresentation {T : Type} (L : Language T) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ R : Language (ColoredBracket (Fin k)), R.IsRegular ∧
    ∃ m : ColoredBracket (Fin k) → List T, (L : Set (List T)) =
      (fun word => word.flatMap m) '' ((coloredDyckLanguage (Fin k) ⊓ R : Language (ColoredBracket (Fin k))) :
        Set (List (ColoredBracket (Fin k))))

/-- Math Workspace anchor: h-dff6850bb73e9be2 (finite_grammar_has_dyck_regular_representation). -/
theorem finite_grammar_has_dyck_regular_representation {T : Type} [Finite T]
    (grammar : ContextFreeGrammar T) [Finite grammar.NT] :
    HasDyckRegularRepresentation grammar.language := by
  classical
  letI : Fintype T := Fintype.ofFinite _
  let p := grammarPushdown grammar
  letI : Finite (SententialSymbol grammar) := grammar_stack_alphabet_finite (g := grammar)
  letI : Finite (BlockColors p) := by
    change Finite (SententialSymbol grammar ⊕ RecordedRule p)
    infer_instance
  letI : Fintype (BlockColors p) := Fintype.ofFinite _
  letI : Nonempty (BlockColors p) := ⟨.inl p.initialSymbol⟩
  letI : Finite (BlockControlState p) := block_control_finite p
  let k := Fintype.card (BlockColors p)
  let names : BlockColors p ≃ Fin k := Fintype.equivFin _
  let write := relabelBracket names
  let read := relabelBracket names.symm
  let control := (blockControlDFA p).comap read
  let letterImage := fun letter => blockInput p (read letter)
  have inverse (code : List (BlockLetter p)) : (code.map write).map read = code := by
    induction code with
    | nil => rfl
    | cons letter rest ih =>
      have undoes : read (write letter) = letter := relabel_bracket_inverse names letter
      rw [List.map_cons,List.map_cons,undoes,ih]
  have readsState (code : List (ColoredBracket (Fin k))) :
      code ∈ control.accepts ↔ code.map read ∈ (blockControlDFA p).accepts := by
    change code ∈ ((blockControlDFA p).comap read).accepts ↔ _
    rw [DFA.accepts_comap]
    rfl
  have readsInput (code : List (ColoredBracket (Fin k))) :
      code.flatMap letterImage = (code.map read).flatMap (blockInput p) :=
    (List.flatMap_map read (blockInput p) code).symm
  refine ⟨k,Fintype.card_pos,control.accepts,⟨_,Fintype.ofFinite _,control,rfl⟩,letterImage,?_⟩
  ext word
  change word ∈ grammar.language ↔
    word ∈ (fun code => code.flatMap letterImage) '' ((coloredDyckLanguage (Fin k) ⊓ control.accepts :
      Language (ColoredBracket (Fin k))) : Set (List (ColoredBracket (Fin k))))
  rw [← grammar_pushdown_language (g := grammar)]
  constructor
  · intro accepts
    obtain ⟨code,regular,scan,reads⟩ := (empty_stack_language_via_blocks p word).mp accepts
    refine ⟨code.map write,⟨?_,(readsState _).mpr ((inverse code).symm ▸ regular)⟩,?_⟩
    · change readColored (code.map write) [] = some []
      simpa only [List.map_nil,scan,Option.map_some] using read_relabel_brackets names code []
    · change (code.map write).flatMap letterImage = word
      rwa [readsInput,inverse]
  · rintro ⟨code,⟨scan,regular⟩,reads⟩
    change readColored code [] = some [] at scan
    refine (empty_stack_language_via_blocks p word).mpr ⟨code.map read,(readsState _).mp regular,?_,?_⟩
    · simpa only [List.map_nil,scan,Option.map_some] using read_relabel_brackets names.symm code []
    · exact (readsInput code).symm.trans reads

/-- Math Workspace anchor: h-dff6850bb73e9be2 (dyck_regular_representation_iff_finite_grammar). -/
theorem dyck_regular_representation_iff_finite_grammar {T : Type} [Finite T] (L : Language T) :
    HasDyckRegularRepresentation L ↔ ∃ grammar : ContextFreeGrammar T, Finite grammar.NT ∧ grammar.language = L := by
  constructor
  · rintro ⟨_,_,R,regular,m,equal⟩
    obtain ⟨grammar,finiteGrammar,language⟩ := dyck_regular_homomorphic_image (R := R) m regular
    exact ⟨grammar,finiteGrammar,language.trans equal.symm⟩
  · rintro ⟨grammar,finite,rfl⟩
    letI : Finite grammar.NT := finite
    exact finite_grammar_has_dyck_regular_representation grammar

end MathLibrary.MathematicalComputerScience.ContextFree
