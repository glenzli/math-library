import MathLibrary.Logic.ModalLocality

/-!
# Public announcements

An announcement restricts the frame to its truth set. Its postcondition is an event
on that subtype. Propositional truth and the positive modal fragment survive this
restriction, while the Moore announcement changes its own truth value.
-/

set_option autoImplicit false

namespace MathLibrary.Logic

universe u v w

variable {Agent : Type u} {Atom : Type v} {World : Type w}

/-- An accessibility relation restricted to the surviving worlds. -/
def restrictAccess (access : Agent → World → World → Prop) (worlds : Set World)
    (a : Agent) (x y : worlds) : Prop :=
  access a x.val y.val

/-- A valuation on the surviving worlds keeps exactly the original atom values. -/
def restrictValuation (value : Atom → Set World) (worlds : Set World)
    (p : Atom) : Set worlds :=
  {x | x.val ∈ value p}

/-- When the world survives, evaluate the postcondition using that world in the subtype. -/
def publicAnnouncement (worlds : Set World) (post : Set worlds) : Set World :=
  {x | ∀ h : x ∈ worlds, (⟨x, h⟩ : worlds) ∈ post}

theorem announcement_holds_outside {worlds : Set World} {post : Set worlds}
    {x : World} (removed : x ∉ worlds) : x ∈ publicAnnouncement worlds post :=
  fun h => (removed h).elim

theorem announcement_iff_of_survives {worlds : Set World} {post : Set worlds}
    {x : World} (survives : x ∈ worlds) :
    x ∈ publicAnnouncement worlds post ↔ (⟨x, survives⟩ : worlds) ∈ post :=
  ⟨fun h => h survives, fun h _ => h⟩

/-- Math Workspace anchor: h-5344c452982f3e43 (Announcements preserving their truth).
Truth at all surviving worlds entails common knowledge after the announcement. -/
theorem announcement_yields_common_knowledge
    (access : Agent → World → World → Prop) (group : Set Agent)
    {worlds : Set World} {post : Set worlds} (kept : ∀ x : worlds, x ∈ post) (start : World) :
    start ∈ publicAnnouncement worlds
      (commonKnowledge (groupAccessibility (restrictAccess access worlds) group) post) :=
  fun _ _ _ => kept _

/-- The propositional fragment is the basic language with no agent symbols. -/
def propositionalEvent (value : Atom → Set World) (formula : BasicFormula Empty Atom) : Set World :=
  BasicFormula.event (fun a => a.elim) value formula

theorem propositional_event_restrict_iff
    (value : Atom → Set World) (worlds : Set World)
    (formula : BasicFormula Empty Atom) (x : worlds) :
    x ∈ propositionalEvent (restrictValuation value worlds) formula ↔
      x.val ∈ propositionalEvent value formula := by
  induction formula with
  | falsity => rfl
  | truth => rfl
  | atom _ => rfl
  | neg _ ih => exact not_congr ih
  | conj _ _ left right => exact and_congr left right
  | disj _ _ left right => exact or_congr left right
  | knows a _ _ => exact a.elim

/-- Math Workspace anchor: h-5344c452982f3e43 (Announcements preserving their truth).
Each propositional formula becomes common knowledge after it is publicly announced. -/
theorem propositional_announcement
    (access : Agent → World → World → Prop) (group : Set Agent)
    (value : Atom → Set World) (formula : BasicFormula Empty Atom) (start : World) :
    let worlds := propositionalEvent value formula
    start ∈ publicAnnouncement worlds
      (commonKnowledge (groupAccessibility (restrictAccess access worlds) group)
        (propositionalEvent (restrictValuation value worlds) formula)) :=
  announcement_yields_common_knowledge access group
    (fun x => (propositional_event_restrict_iff value _ formula x).mpr x.property) start

/-- Negation is allowed on atoms. Knowledge and common knowledge belong to the positive syntax. -/
inductive PositiveFormula (Agent : Type u) (Atom : Type v)
  | falsity
  | truth
  | pos (p : Atom)
  | neg (p : Atom)
  | conj (left right : PositiveFormula Agent Atom)
  | disj (left right : PositiveFormula Agent Atom)
  | knows (agent : Agent) (child : PositiveFormula Agent Atom)
  | common (group : Set Agent) (child : PositiveFormula Agent Atom)

namespace PositiveFormula

/-- Evaluate a positive formula to its truth set on the frame. -/
def event (access : Agent → World → World → Prop) (value : Atom → Set World) :
    PositiveFormula Agent Atom → Set World
  | .falsity => ∅
  | .truth => Set.univ
  | .pos p => value p
  | .neg p => (value p)ᶜ
  | .conj left right => event access value left ∩ event access value right
  | .disj left right => event access value left ∪ event access value right
  | .knows a child => knowledge (access a) (event access value child)
  | .common group child => commonKnowledge (groupAccessibility access group) (event access value child)

/-- Math Workspace anchor: h-b0e85e1f76d08efe (Positive formulas survive restriction).
Every path in the restriction is a path in the original model after forgetting subtype proofs. -/
theorem event_of_restriction
    (access : Agent → World → World → Prop) (value : Atom → Set World) (worlds : Set World)
    (formula : PositiveFormula Agent Atom) (start : worlds)
    (original : start.val ∈ event access value formula) :
    start ∈ event (restrictAccess access worlds) (restrictValuation value worlds) formula := by
  induction formula generalizing start with
  | falsity => exact original
  | truth => exact original
  | pos _ => exact original
  | neg _ => exact original
  | conj _ _ left right => exact ⟨left start original.1, right start original.2⟩
  | disj _ _ left right =>
      exact original.elim (fun h => Or.inl (left start h)) (fun h => Or.inr (right start h))
  | knows _ _ ih =>
      intro target edge
      exact ih target (original target.val edge)
  | common group _ ih =>
      intro target reaches
      have in_original : Relation.ReflTransGen (groupAccessibility access group)
          start.val target.val :=
        Relation.ReflTransGen.lift Subtype.val (fun _ _ edge => edge) reaches
      exact ih target (original target.val in_original)

/-- Math Workspace anchor: h-b0e85e1f76d08efe (Positive formulas survive restriction).
Since a positive announcement preserves truth at each survivor, it yields common knowledge. -/
theorem announcement_common_knowledge
    (access : Agent → World → World → Prop) (value : Atom → Set World) (group : Set Agent)
    (formula : PositiveFormula Agent Atom) (start : World) :
    let worlds := event access value formula
    start ∈ publicAnnouncement worlds
      (commonKnowledge (groupAccessibility (restrictAccess access worlds) group)
        (event (restrictAccess access worlds) (restrictValuation value worlds) formula)) :=
  announcement_yields_common_knowledge access group
    (fun x => event_of_restriction access value _ formula x x.property) start

end PositiveFormula

namespace MooreAnnouncement

/-- Both agents consider both worlds possible. -/
def access (_agent _x _y : Bool) : Prop := True

/-- The atom holds only at the true world. -/
def atom : Set Bool := {x | x = true}

/-- The announcement says that the atom is true and the false agent does not know it. -/
def before : Set Bool := atom ∩ (knowledge (access false) atom)ᶜ

/-- Re-evaluation of the same sentence after deleting the non-surviving world. -/
def after : Set before :=
  {x | x.val ∈ atom} ∩ (knowledge (restrictAccess access before false) {x | x.val ∈ atom})ᶜ

private theorem atom_at_each_survivor (x : before) : x.val ∈ atom :=
  x.property.1

/-- Math Workspace anchor: h-459a4b08b6b2d894 (The Moore announcement).
Exactly the true world survives because the agent considers the false world possible. -/
theorem single_survivor : before = ({true} : Set Bool) := by
  ext x
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    intro knows_atom
    have impossible : false = true := knows_atom false trivial
    exact Bool.noConfusion impossible

/-- Math Workspace anchor: h-459a4b08b6b2d894 (The Moore announcement).
The agent knows the atom everywhere in the updated model. -/
theorem after_false (x : before) : x ∉ after :=
  fun h => h.2 (fun y _ => atom_at_each_survivor y)

/-- Math Workspace anchor: h-459a4b08b6b2d894 (The Moore announcement).
At the true world the sentence and its common knowledge fail after the update.
The atom itself becomes common knowledge. -/
theorem at_true :
    true ∉ publicAnnouncement before after ∧
    true ∉ publicAnnouncement before
      (commonKnowledge (groupAccessibility (restrictAccess access before) Set.univ) after) ∧
    true ∈ publicAnnouncement before
      (commonKnowledge (groupAccessibility (restrictAccess access before) Set.univ) {x | x.val ∈ atom}) := by
  have survives : true ∈ before := by rw [single_survivor]; exact Set.mem_singleton _
  refine ⟨?_, ?_, ?_⟩
  · intro post
    exact after_false ⟨true, survives⟩ (post survives)
  · intro post
    exact after_false ⟨true, survives⟩ (post survives ⟨true, survives⟩ .refl)
  · exact announcement_yields_common_knowledge access Set.univ atom_at_each_survivor true

/-- Math Workspace anchor: h-e6333b7165f204a9 (Moore announcement truth table).
Both formulas hold vacuously at the removed world; the first fails at the survivor. -/
theorem truth_table :
    true ∉ publicAnnouncement before after ∧
    true ∈ publicAnnouncement before
      (commonKnowledge (groupAccessibility (restrictAccess access before) Set.univ) {x | x.val ∈ atom}) ∧
    false ∈ publicAnnouncement before after ∧
    false ∈ publicAnnouncement before
      (commonKnowledge (groupAccessibility (restrictAccess access before) Set.univ) {x | x.val ∈ atom}) := by
  have removed : false ∉ before := by
    rw [single_survivor]
    decide
  exact ⟨at_true.1, at_true.2.2, announcement_holds_outside removed,
    announcement_holds_outside removed⟩

end MooreAnnouncement

end MathLibrary.Logic
