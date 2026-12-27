import MathLibrary.Logic.PublicAnnouncements

/-!
# Finite frames and iterated announcements

Finite conjunction expresses the group operator in the basic language. The examples
compute two knowledge strings on the four-world chain, a two-bit observation model
after an announcement, and the effect of announcing two atoms in sequence.
-/

set_option autoImplicit false

namespace MathLibrary.Logic

universe u v w
variable {Agent : Type u} {Atom : Type v} {World : Type w}

/-- Conjoin the individual knowledge formulas for a finite list of agents. -/
def everyoneFormula (agents : List Agent) (child : BasicFormula Agent Atom) :
    BasicFormula Agent Atom :=
  agents.foldr (fun a rest => .conj (.knows a child) rest) .truth

theorem event_everyone_formula (access : Agent → World → World → Prop)
    (value : Atom → Set World) (agents : List Agent) (child : BasicFormula Agent Atom) :
    BasicFormula.event access value (everyoneFormula agents child) =
      knowledge (groupAccessibility access {a | a ∈ agents}) (BasicFormula.event access value child) := by
  ext start
  rw [group_knowledge_iff]
  induction agents with
  | nil => simp [everyoneFormula, BasicFormula.event]
  | cons a rest ih =>
      change (start ∈ knowledge (access a) (BasicFormula.event access value child) ∧
          start ∈ BasicFormula.event access value (everyoneFormula rest child)) ↔
        ∀ b ∈ a :: rest, start ∈ knowledge (access b) (BasicFormula.event access value child)
      rw [ih]
      constructor
      · rintro ⟨head, tail⟩ b hb
        rcases List.mem_cons.mp hb with rfl | in_tail
        · exact head
        · exact tail b in_tail
      · intro h
        exact ⟨h a (by simp), fun b hb => h b (List.mem_cons.mpr (.inr hb))⟩

theorem neighborhood_edge_subset (access : Agent → World → World → Prop)
    {a : Agent} {start next : World} (edge : access a start next) (d : ℕ) :
    BasicFormula.neighborhood access d next ⊆ BasicFormula.neighborhood access (d + 1) start := by
  rintro z ⟨n, hn, path⟩
  exact ⟨n + 1, Nat.succ_le_succ hn, .cons ⟨a, Set.mem_univ a, edge⟩ path⟩

/-- Math Workspace anchor: h-d42afe3bf58e1b69 (Two strings of three knowledge operators).
The alternating word reaches the false endpoint. The constant word stays in the first pair. -/
theorem alternating_three_steps :
    let event : Set (Fin 4) := {x | x ≠ 3}
    (0 : Fin 4) ∉ knowledge (alternatingAccess 3 false)
      (knowledge (alternatingAccess 3 true) (knowledge (alternatingAccess 3 false) event)) ∧
    (0 : Fin 4) ∈ knowledge (alternatingAccess 3 false)
      (knowledge (alternatingAccess 3 false) (knowledge (alternatingAccess 3 false) event)) := by
  dsimp only
  constructor
  · intro h
    have first : alternatingAccess 3 false 0 1 := rfl
    have second : alternatingAccess 3 true 1 2 := rfl
    have third : alternatingAccess 3 false 2 3 := rfl
    exact h 1 first 2 second 3 third rfl
  · intro x first y second z third heq
    subst z
    have equiv := alternating_access_equivalence 3 false
    have no_edge := equiv.trans first (equiv.trans second third)
    change (0 : ℕ) / 2 = 3 / 2 at no_edge
    omega

/-- The two-agent group iteration as a basic formula. -/
def iteratedEveryone (p : Atom) : ℕ → BasicFormula Bool Atom
  | 0 => .atom p
  | n + 1 => everyoneFormula [false, true] (iteratedEveryone p n)

theorem event_iterated_everyone (access : Bool → World → World → Prop)
    (value : Atom → Set World) (p : Atom) (n : ℕ) :
    BasicFormula.event access value (iteratedEveryone p n) =
      (knowledge (groupAccessibility access Set.univ))^[n] (value p) := by
  have both : ({a : Bool | a ∈ [false, true]} : Set Bool) = Set.univ := by
    ext a
    cases a <;> simp
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iteratedEveryone, event_everyone_formula, both,
        ih, Function.iterate_succ_apply']

/-- Math Workspace anchor: h-a4e64f7facf71a14 (Fixed world-count bound).
With at most N worlds a basic formula of the indicated iteration depth suffices. -/
theorem iterated_everyone_defines_bounded [Fintype World]
    (access : Bool → World → World → Prop) (s5 : ∀ a, Equivalence (access a))
    (value : Atom → Set World) (p : Atom) (N : ℕ) (bound : Fintype.card World ≤ N)
    (start : World) :
    start ∈ BasicFormula.event access value (iteratedEveryone p (N - 1)) ↔
      start ∈ commonKnowledge (groupAccessibility access Set.univ) (value p) := by
  rw [event_iterated_everyone]
  have reflexive : Reflexive (groupAccessibility access Set.univ) :=
    group_accessibility_reflexive ⟨false, Set.mem_univ _⟩ (fun a _ => (s5 a).refl)
  have symmetric : Symmetric (groupAccessibility access Set.univ) :=
    group_accessibility_symmetric (fun a _ _ _ edge => (s5 a).symm edge)
  exact (common_knowledge_finite_bound reflexive symmetric bound (value p) start).symm

/-- Math Workspace anchor: h-a4e64f7facf71a14 (Fixed world-count bound).
The same formula fails on the alternating model with one additional world. -/
theorem iterated_everyone_fails_next_size (N : ℕ) (positive : 0 < N) :
    let value : Unit → Set (Fin (N + 1)) := fun _ => {x | x ≠ chainEnd N}
    chainStart N ∈ BasicFormula.event (alternatingAccess N) value (iteratedEveryone () (N - 1)) ∧
    chainStart N ∉ commonKnowledge (alternatingEdges N) (value ()) := by
  dsimp only
  rw [event_iterated_everyone]
  exact ⟨(alternating_chain_sharp N).2.2.1 (N - 1) (by omega), (alternating_chain_sharp N).2.2.2⟩

namespace BitObservations

abbrev Bits := Bool × Bool

/-- Each agent sees one of the two coordinates. -/
def access (a : Bool) (x y : Bits) : Prop :=
  if a then x.2 = y.2 else x.1 = y.1

def firstBit : Set Bits := {x | x.1 = true}

def secondBit : Set Bits := {x | x.2 = true}

def actual : firstBit := ⟨(true, true), rfl⟩

def alternative : firstBit := ⟨(true, false), rfl⟩

/-- Math Workspace anchor: h-7d9d52233f1d2dc3 (The two-bit model after announcing the first bit).
The public announcement keeps exactly the points whose first coordinate is true. -/
theorem surviving_worlds : firstBit = ({(true, false), (true, true)} : Set Bits) := by
  ext x
  rcases x with ⟨first, second⟩
  cases first <;> cases second <;> simp [firstBit]

/-- Math Workspace anchor: h-7d9d52233f1d2dc3 (The two-bit model after announcing the first bit).
The updated information classes yield the stated common and individual knowledge values. -/
theorem updated_knowledge :
    (∀ x : firstBit, restrictAccess access firstBit false actual x) ∧
    (∀ x : firstBit, restrictAccess access firstBit true actual x ↔ x = actual) ∧
    actual ∈ commonKnowledge (groupAccessibility (restrictAccess access firstBit) Set.univ)
      {x | x.val ∈ firstBit} ∧
    actual ∉ commonKnowledge (groupAccessibility (restrictAccess access firstBit) Set.univ)
      {x | x.val ∈ secondBit} ∧
    actual ∈ knowledge (restrictAccess access firstBit true) {x | x.val ∈ secondBit} := by
  have first_class (x : firstBit) : restrictAccess access firstBit false actual x := x.property.symm
  have second_class (x : firstBit) : restrictAccess access firstBit true actual x ↔ x = actual := by
    constructor
    · intro comparable
      exact Subtype.ext (Prod.ext x.property comparable.symm)
    · rintro rfl
      rfl
  refine ⟨first_class, second_class, fun x _ => x.property, ?_, ?_⟩
  · intro common_second
    have reachable := Relation.ReflTransGen.single (r := groupAccessibility
      (restrictAccess access firstBit) Set.univ)
        (a := actual) (b := alternative) ⟨false, Set.mem_univ _, first_class alternative⟩
    have impossible : false = true := common_second alternative reachable
    exact Bool.noConfusion impossible
  · intro x comparable
    rw [(second_class x).mp comparable]
    rfl

end BitObservations

/-- Math Workspace anchor: h-b64da242299ffd17 (Sequential announcements of two atom values).
The resulting worlds are the intersection, and the conjunction is then common knowledge. -/
theorem successive_atomic_announcements
    (access : Agent → World → World → Prop) (group : Set Agent)
    (p q : Set World) (start : World) :
    let second : Set p := {x | x.val ∈ q}
    Set.range (fun x : second => x.val.val) = p ∩ q ∧
      start ∈ publicAnnouncement p (publicAnnouncement second
        (commonKnowledge
          (groupAccessibility (restrictAccess (restrictAccess access p) second) group)
          {x | x.val.val ∈ p ∧ x.val.val ∈ q})) := by
  dsimp only
  constructor
  · ext x
    constructor
    · rintro ⟨survivor, rfl⟩
      exact ⟨survivor.val.property, survivor.property⟩
    · rintro ⟨hp, hq⟩
      exact ⟨⟨⟨x, hp⟩, hq⟩, rfl⟩
  · intro _ _ survivor _
    exact ⟨survivor.val.property, survivor.property⟩

end MathLibrary.Logic
