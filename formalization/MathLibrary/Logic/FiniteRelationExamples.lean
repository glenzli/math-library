import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases

namespace MathLibrary.Logic.FiniteRelationExamples

/-- Labels 0,1,2 mean 1,2,3, and false,true mean p,q. -/
abbrev A := Fin 3
abbrev B := Bool
abbrev P := A × B

def original : Finset P := {(0,false),(0,true),(1,true)}

def Total (G : Finset P) : Prop := ∀ x : A, ∃ y : B, (x,y) ∈ G
def SingleValued (G : Finset P) : Prop :=
  ∀ x : A, ∀ a b : B, (x,a) ∈ G → (x,b) ∈ G → a=b
def FunctionGraph (G : Finset P) : Prop := Total G ∧ SingleValued G

instance (G : Finset P) : Decidable (Total G) := by unfold Total; infer_instance
instance (G : Finset P) : Decidable (SingleValued G) := by unfold SingleValued; infer_instance
instance (G : Finset P) : Decidable (FunctionGraph G) := by unfold FunctionGraph; infer_instance

def repair (old new : P) : Finset P := insert new (original.erase old)

def choiceMap (a b : Bool) (i : A) : B := if i=0 then a else if i=1 then true else b

def graph (f : A → B) : Finset P := Finset.univ.image (fun i => (i,f i))

instance (f : A → B) : Decidable (Function.Injective f) :=
  inferInstanceAs (Decidable (∀ a b, f a = f b → a = b))
instance (f : A → B) : Decidable (Function.Surjective f) :=
  inferInstanceAs (Decidable (∀ b, ∃ a, f a = b))

theorem original_not_total : ¬ Total original := by decide
theorem original_not_single : ¬ SingleValued original := by decide

/-- Exhaustive finite characterization of actual deletion and insertion pairs.
The conditions that the first input be singled and the third be given an
image force precisely these four repairs. -/
theorem repair_iff (old new : P) (ho : old ∈ original) (hn : new ∉ original) :
    FunctionGraph (repair old new) ↔ (old.1 = 0 ∧ new.1=2) := by
  rcases old with ⟨i,a⟩
  rcases new with ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp_all [original,repair,FunctionGraph,Total,SingleValued] <;> decide

theorem graph_choice_function (a b : Bool) : FunctionGraph (graph (choiceMap a b)) := by
  cases a <;> cases b <;> decide

theorem choiceGraph_realized (a b : Bool) :
    (0,!a) ∈ original ∧ (2,b) ∉ original ∧
      repair (0,!a) (2,b) = graph (choiceMap a b) := by
  cases a <;> cases b <;> decide

theorem every_valid_repair (old new : P) (ho : old ∈ original) (hn : new ∉ original)
    (hf : FunctionGraph (repair old new)) :
    ∃ a b : Bool, repair old new = graph (choiceMap a b) := by
  obtain ⟨h1,h2⟩ := (repair_iff old new ho hn).mp hf
  rcases old with ⟨i,a⟩
  rcases new with ⟨j,b⟩
  change i=0 at h1
  change j=2 at h2
  subst i
  subst j
  refine ⟨!a,b,?_⟩
  simpa using (choiceGraph_realized (!a) b).2.2

theorem choiceMap_properties (a b : Bool) :
    ¬ Function.Injective (choiceMap a b) ∧
    (Function.Surjective (choiceMap a b) ↔ a=false ∨ b=false) := by
  cases a <;> cases b <;> decide

/-- Original violation and exhaustive four concrete function graphs
with precise injectivity/surjectivity classification. -/
theorem graph_choices_distinct (a b c d : Bool) :
    graph (choiceMap a b) = graph (choiceMap c d) → a=c ∧ b=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Math Workspace anchor: h-40340ce45076f917 -/
theorem finite_relation_repair_example :
    ¬ Total original ∧ ¬ SingleValued original ∧
    (¬ ∃ y : B, (2,y) ∈ original) ∧ (0,false) ∈ original ∧ (0,true) ∈ original ∧
    (∀ old new : P, old ∈ original → new ∉ original →
      (FunctionGraph (repair old new) ↔ old.1=0 ∧ new.1=2)) ∧
    (∀ old new : P, old ∈ original → new ∉ original →
      FunctionGraph (repair old new) →
      ∃ a b, repair old new = graph (choiceMap a b)) ∧
    (∀ a b : Bool, (0,!a) ∈ original ∧ (2,b) ∉ original ∧
      repair (0,!a) (2,b) = graph (choiceMap a b) ∧ FunctionGraph (graph (choiceMap a b))) ∧
    (∀ a b, ¬ Function.Injective (choiceMap a b) ∧
      (Function.Surjective (choiceMap a b) ↔ a=false ∨ b=false)) ∧
    (∀ a b c d, graph (choiceMap a b) = graph (choiceMap c d) → a=c ∧ b=d) ∧
    (∀ a b, choiceMap a b 0=a ∧ choiceMap a b 1=true ∧ choiceMap a b 2=b) := by
  refine ⟨original_not_total,original_not_single,by decide,by decide,by decide,repair_iff,every_valid_repair,?_,choiceMap_properties,graph_choices_distinct,?_⟩
  · intro a b
    obtain ⟨h1,h2,h3⟩ := choiceGraph_realized a b
    exact ⟨h1,h2,h3,graph_choice_function a b⟩
  · intro a b
    exact ⟨rfl,rfl,rfl⟩

/-- Labels 0–4 stand for 1–5 in the source.
Representatives record the three actual partitions. -/
abbrev Five := Fin 5

def repOne (i : Five) : Five := if i=3 then 3 else 0
def repTwo (i : Five) : Five := if i=3 ∨ i=4 then 3 else 0
def repThree (i : Five) : Five := if i=3 then 3 else if i=4 then 4 else 0

def blockEquiv (rep : Five → Five) (x y : Five) : Prop := rep x = rep y
instance (rep : Five → Five) (x y : Five) : Decidable (blockEquiv rep x y) :=
  inferInstanceAs (Decidable (rep x = rep y))

theorem block_equivalence (rep : Five → Five) : Equivalence (blockEquiv rep) :=
  ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩

theorem relate_representatives (r : Five → Five → Prop) (hr : Equivalence r)
    (rep : Five → Five) (hrep : ∀ i, r i (rep i))
    (hsep : ∀ x y, r (rep x) (rep y) ↔ rep x=rep y) :
    r = blockEquiv rep := by
  funext x y
  apply propext
  change r x y ↔ rep x=rep y
  rw [← hsep]
  exact ⟨fun h => hr.trans (hr.symm (hrep x)) (hr.trans h (hrep y)),
    fun h => hr.trans (hrep x) (hr.trans h (hr.symm (hrep y)))⟩

theorem repOne_range (i : Five) : repOne i=0 ∨ repOne i=3 := by
  fin_cases i <;> decide
theorem repTwo_range (i : Five) : repTwo i=0 ∨ repTwo i=3 := by
  fin_cases i <;> decide
theorem repThree_range (i : Five) : repThree i=0 ∨ repThree i=3 ∨ repThree i=4 := by
  fin_cases i <;> decide

theorem two_reps_separate (r : Five → Five → Prop) (hr : Equivalence r)
    (h03 : ¬ r 0 3) (a b : Five)
    (ha : a=0 ∨ a=3) (hb : b=0 ∨ b=3) : r a b ↔ a=b := by
  have h30 : ¬ r 3 0 := fun h => h03 (hr.symm h)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [h03,h30,hr.refl]

theorem three_reps_separate (r : Five → Five → Prop) (hr : Equivalence r)
    (h03 : ¬ r 0 3) (h04 : ¬ r 0 4) (h34 : ¬ r 3 4) (a b : Five)
    (ha : a=0 ∨ a=3 ∨ a=4) (hb : b=0 ∨ b=3 ∨ b=4) : r a b ↔ a=b := by
  have h30 : ¬ r 3 0 := fun h => h03 (hr.symm h)
  have h40 : ¬ r 4 0 := fun h => h04 (hr.symm h)
  have h43 : ¬ r 4 3 := fun h => h34 (hr.symm h)
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    simp [h03,h04,h34,h30,h40,h43,hr.refl]

/-- Every equivalence satisfying 1R2, 2R3, not 1R4 is one of the three
actual partitions. The proof handles arbitrary Prop-valued relations. -/
theorem partition_cases (r : Five → Five → Prop) (hr : Equivalence r)
    (h01 : r 0 1) (h12 : r 1 2) (h03 : ¬ r 0 3) :
    r = blockEquiv repOne ∨ r = blockEquiv repTwo ∨ r = blockEquiv repThree := by
  have h10 := hr.symm h01
  have h20 := hr.symm (hr.trans h01 h12)
  by_cases h04 : r 0 4
  · left
    have hrep (i : Five) : r i (repOne i) := by
      fin_cases i
      · exact hr.refl _
      · exact h10
      · exact h20
      · exact hr.refl _
      · exact hr.symm h04
    exact relate_representatives r hr repOne hrep (fun x y =>
      two_reps_separate r hr h03 _ _ (repOne_range x) (repOne_range y))
  · by_cases h34 : r 3 4
    · right; left
      have hrep (i : Five) : r i (repTwo i) := by
        fin_cases i
        · exact hr.refl _
        · exact h10
        · exact h20
        · exact hr.refl _
        · exact hr.symm h34
      exact relate_representatives r hr repTwo hrep (fun x y =>
        two_reps_separate r hr h03 _ _ (repTwo_range x) (repTwo_range y))
    · right; right
      have hrep (i : Five) : r i (repThree i) := by
        fin_cases i
        · exact hr.refl _
        · exact h10
        · exact h20
        · exact hr.refl _
        · exact hr.refl _
      exact relate_representatives r hr repThree hrep (fun x y =>
        three_reps_separate r hr h03 h04 h34 _ _ (repThree_range x) (repThree_range y))

theorem listed_partitions_distinct :
    blockEquiv repOne ≠ blockEquiv repTwo ∧
    blockEquiv repOne ≠ blockEquiv repThree ∧
    blockEquiv repTwo ≠ blockEquiv repThree := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have hh : blockEquiv repOne 0 4 := by decide
    rw [h] at hh
    exact (by decide : ¬ blockEquiv repTwo 0 4) hh
  · intro h
    have hh : blockEquiv repOne 0 4 := by decide
    rw [h] at hh
    exact (by decide : ¬ blockEquiv repThree 0 4) hh
  · intro h
    have hh : blockEquiv repTwo 3 4 := by decide
    rw [h] at hh
    exact (by decide : ¬ blockEquiv repThree 3 4) hh

def partition (rep : Five → Five) : Finset (Finset Five) :=
  Finset.univ.image (fun i => Finset.univ.filter (fun j => blockEquiv rep j i))

theorem actual_partition_lists :
    partition repOne = {{0,1,2,4},{3}} ∧ partition repTwo = {{0,1,2},{3,4}} ∧
    partition repThree = {{0,1,2},{3},{4}} := by decide

/-- Math Workspace anchor: h-824e878533c4144d -/
theorem equivalence_partition_example (r : Five → Five → Prop) :
    (Equivalence r ∧ r 0 1 ∧ r 1 2 ∧ ¬ r 0 3 ↔
      r = blockEquiv repOne ∨ r = blockEquiv repTwo ∨ r = blockEquiv repThree) ∧
    (blockEquiv repOne ≠ blockEquiv repTwo ∧ blockEquiv repOne ≠ blockEquiv repThree ∧
      blockEquiv repTwo ≠ blockEquiv repThree) ∧
    partition repOne = {{0,1,2,4},{3}} ∧ partition repTwo = {{0,1,2},{3,4}} ∧
    partition repThree = {{0,1,2},{3},{4}} := by
  refine ⟨?_,listed_partitions_distinct,actual_partition_lists⟩
  constructor
  · rintro ⟨hr,h01,h12,h03⟩
    exact partition_cases r hr h01 h12 h03
  · rintro (rfl|rfl|rfl)
    · exact ⟨block_equivalence _,by decide,by decide,by decide⟩
    · exact ⟨block_equivalence _,by decide,by decide,by decide⟩
    · exact ⟨block_equivalence _,by decide,by decide,by decide⟩

end MathLibrary.Logic.FiniteRelationExamples

#print axioms MathLibrary.Logic.FiniteRelationExamples.finite_relation_repair_example
#print axioms MathLibrary.Logic.FiniteRelationExamples.equivalence_partition_example
