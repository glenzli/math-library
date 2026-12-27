import MathLibrary.Topology.SimplicialPrism.WordPrism
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Repeated vertices and orientation on word chains
-/

namespace MathLibrary.Topology.SimplicialPrism

variable {V W : Type*}

private inductive OrientationRelation : Chains V → Prop
  | duplicate (pref : List V) (a : V) (rest : List V) :
      OrientationRelation (word (pref ++ a :: a :: rest))
  | swap (pref : List V) (a b : V) (rest : List V) :
      OrientationRelation (word (pref ++ a :: b :: rest) + word (pref ++ b :: a :: rest))

/-- Relations declaring repeated vertices zero and adjacent transpositions negative. -/
def orientationRelations (V : Type*) : AddSubgroup (Chains V) :=
  AddSubgroup.closure {c | OrientationRelation c}

private theorem duplicate_mem (pref : List V) (a : V) (rest : List V) :
    word (pref ++ a :: a :: rest) ∈ orientationRelations V :=
  AddSubgroup.subset_closure (OrientationRelation.duplicate pref a rest)

private theorem swap_mem (pref : List V) (a b : V) (rest : List V) :
    word (pref ++ a :: b :: rest) + word (pref ++ b :: a :: rest) ∈ orientationRelations V :=
  AddSubgroup.subset_closure (OrientationRelation.swap pref a b rest)

private theorem cone_mem (a : V) {c : Chains V} (hc : c ∈ orientationRelations V) :
    cone a c ∈ orientationRelations V := by
  have h : orientationRelations V ≤ (orientationRelations V).comap (cone a) := by
    apply (AddSubgroup.closure_le _).2
    intro x hx
    change cone a x ∈ orientationRelations V
    cases hx with
    | duplicate pref v rest =>
      rw [cone_word]
      exact duplicate_mem (a :: pref) v rest
    | swap pref v w rest =>
      rw [map_add, cone_word, cone_word]
      exact swap_mem (a :: pref) v w rest
  exact h hc

private theorem double_cone_mem (a : V) (c : Chains V) :
    cone a (cone a c) ∈ orientationRelations V := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    rw [cone_word, cone_word]
    exact duplicate_mem [] a xs
  | neg xs ih => simpa only [map_neg] using (orientationRelations V).neg_mem ih
  | add x y hx hy => simpa only [map_add] using (orientationRelations V).add_mem hx hy

private theorem swap_cones_mem (a b : V) (c : Chains V) :
    cone a (cone b c) + cone b (cone a c) ∈ orientationRelations V := by
  induction c using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    rw [cone_word, cone_word, cone_word, cone_word]
    exact swap_mem [] a b xs
  | neg xs ih => simpa only [map_neg, neg_add] using (orientationRelations V).neg_mem ih
  | add x y hx hy =>
    simpa only [map_add, add_add_add_comm] using (orientationRelations V).add_mem hx hy

private theorem boundary_duplicate_mem (pref : List V) (a : V) (rest : List V) :
    boundary (word (pref ++ a :: a :: rest)) ∈ orientationRelations V := by
  induction pref with
  | nil =>
    change boundary (cone a (cone a (word rest))) ∈ orientationRelations V
    rw [boundary_cone, boundary_cone, map_sub]
    have eq : cone a (word rest) -
        (cone a (word rest) - cone a (cone a (boundary (word rest)))) =
        cone a (cone a (boundary (word rest))) := by abel
    rw [eq]
    exact double_cone_mem a _
  | cons v pref ih =>
    change boundary (cone v (word (pref ++ a :: a :: rest))) ∈ orientationRelations V
    rw [boundary_cone]
    exact (orientationRelations V).sub_mem (duplicate_mem pref a rest) (cone_mem v ih)

private theorem boundary_swap_mem (pref : List V) (a b : V) (rest : List V) :
    boundary (word (pref ++ a :: b :: rest) + word (pref ++ b :: a :: rest)) ∈
      orientationRelations V := by
  induction pref with
  | nil =>
    change boundary (cone a (cone b (word rest)) + cone b (cone a (word rest))) ∈
      orientationRelations V
    simp only [map_add, boundary_cone, map_sub]
    have eq : cone b (word rest) - (cone a (word rest) - cone a (cone b (boundary (word rest)))) +
        (cone a (word rest) - (cone b (word rest) - cone b (cone a (boundary (word rest))))) =
        cone a (cone b (boundary (word rest))) + cone b (cone a (boundary (word rest))) := by abel
    rw [eq]
    exact swap_cones_mem a b _
  | cons v pref ih =>
    have eq : word ((v :: pref) ++ a :: b :: rest) + word ((v :: pref) ++ b :: a :: rest) =
        cone v (word (pref ++ a :: b :: rest) + word (pref ++ b :: a :: rest)) := by
      simp only [map_add, cone_word, List.cons_append]
    rw [eq, boundary_cone]
    exact (orientationRelations V).sub_mem (swap_mem pref a b rest) (cone_mem v ih)

/-- The alternating boundary descends through both kinds of orientation relation.

Math Workspace anchor: h-528ed72130dda7c9 -/
theorem boundary_respects_orientation :
    orientationRelations V ≤ (orientationRelations V).comap (boundary : Chains V →+ Chains V) := by
  apply (AddSubgroup.closure_le _).2
  intro c hc
  change boundary c ∈ orientationRelations V
  cases hc with
  | duplicate pref a rest => exact boundary_duplicate_mem pref a rest
  | swap pref a b rest => exact boundary_swap_mem pref a b rest

private theorem repeated_head_mem (a : V) (xs : List V) (ha : a ∈ xs) :
    word (a :: xs) ∈ orientationRelations V := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact duplicate_mem [] a xs
    · have farther : word (b :: a :: xs) ∈ orientationRelations V := by
        simpa only [cone_word] using cone_mem b (ih ht)
      have ht := (orientationRelations V).sub_mem (swap_mem [] a b xs) farther
      simpa using ht

private theorem repeated_word_mem (xs : List V) (h : ¬xs.Nodup) :
    word xs ∈ orientationRelations V := by
  classical
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · exact repeated_head_mem a xs ha
    · have hn : ¬xs.Nodup := fun hn => h (List.nodup_cons.mpr ⟨ha, hn⟩)
      simpa only [cone_word] using cone_mem a (ih hn)

/-- Word chains modulo the ordinary orientation relations. -/
abbrev OrientedChains (V : Type*) := Chains V ⧸ orientationRelations V

def normalize : Chains V →+ OrientedChains V :=
  QuotientAddGroup.mk' _

/-- A bracket with any repeated vertex is zero, even when repeats are nonadjacent.

Math Workspace anchor: h-528ed72130dda7c9 -/
theorem normalize_word_repeated (xs : List V) (h : ¬xs.Nodup) :
    normalize (word xs) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (repeated_word_mem xs h)

/-- Transposing adjacent vertices changes the orientation sign.

Math Workspace anchor: h-528ed72130dda7c9 -/
theorem normalize_word_swap (pref : List V) (a b : V) (rest : List V) :
    normalize (word (pref ++ a :: b :: rest)) = -normalize (word (pref ++ b :: a :: rest)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add]
  exact (QuotientAddGroup.eq_zero_iff _).2 (swap_mem pref a b rest)

/-- The boundary on the orientation quotient. -/
def orientedBoundary : OrientedChains V →+ OrientedChains V :=
  QuotientAddGroup.map _ _ boundary boundary_respects_orientation

@[simp] theorem orientedBoundary_normalize (c : Chains V) :
    orientedBoundary (normalize c) = normalize (boundary c) :=
  rfl

theorem orientedBoundary_squared (c : OrientedChains V) :
    orientedBoundary (orientedBoundary c) = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (orientationRelations V) c
  change orientedBoundary (orientedBoundary (normalize x)) = 0
  rw [orientedBoundary_normalize, orientedBoundary_normalize, boundary_squared, map_zero]

/-- The prism identity evaluated in the ordinary orientation quotient.

Math Workspace anchor: h-528ed72130dda7c9 -/
theorem normalized_prism_chain_identity (f g : V → W) (c : Chains V) :
    orientedBoundary (normalize (prism f g c)) + normalize (prism f g (boundary c)) =
      normalize (mapWord g c) - normalize (mapWord f c) := by
  rw [orientedBoundary_normalize, ← map_add, ← map_sub, prism_chain_identity]

end MathLibrary.Topology.SimplicialPrism
