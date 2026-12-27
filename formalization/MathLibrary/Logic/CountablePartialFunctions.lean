import Mathlib.Data.Set.Countable
import Mathlib.Order.Monotone.Basic

namespace MathLibrary.Logic.CountablePartialFunctions

open Set
universe u v
variable {I : Type u} {X : Type v}

/-- An actual single-valued partial graph with countable domain. No
injectivity is required: several indices may have the same value. -/
structure Condition (I : Type u) (X : Type v) where
  graph : Set (I × X)
  single : ∀ i x y, (i,x) ∈ graph → (i,y) ∈ graph → x = y
  countable : (Prod.fst '' graph).Countable

def Domain (p : Condition I X) : Set I := Prod.fst '' p.graph

def Stronger (q p : Condition I X) : Prop := p.graph ⊆ q.graph

/-- The literal union of an actual descending sequence is a countable-domain
condition, because the functions agree and countable unions are countable. -/
def chainUnion (p : ℕ → Condition I X) (hstep : ∀ n, Stronger (p (n+1)) (p n)) :
    Condition I X where
  graph := ⋃ n, (p n).graph
  single := by
    have hmono : Monotone (fun n => (p n).graph) := monotone_nat_of_le_succ hstep
    intro i x y hx hy
    obtain ⟨n,hxn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m,hym⟩ := Set.mem_iUnion.mp hy
    exact (p (max n m)).single i x y
      (hmono (le_max_left _ _) hxn) (hmono (le_max_right _ _) hym)
  countable := by
    rw [Set.image_iUnion]
    exact Set.countable_iUnion fun n => (p n).countable

theorem countably_closed (p : ℕ → Condition I X) (hstep : ∀ n, Stronger (p (n+1)) (p n)) :
    ∃ q : Condition I X, ∀ n, Stronger q (p n) :=
  ⟨chainUnion p hstep,fun n _ hx => Set.mem_iUnion.mpr ⟨n,hx⟩⟩

/-- Extend at a genuinely unused index. -/
def insertAt (p : Condition I X) (i : I) (x : X) (hi : i ∉ Domain p) : Condition I X where
  graph := insert (i,x) p.graph
  single := by
    intro j y z hy hz
    rcases Set.mem_insert_iff.mp hy with he | hy <;> rcases Set.mem_insert_iff.mp hz with he' | hz
    · exact (congrArg Prod.snd he).trans (congrArg Prod.snd he').symm
    · have hj : j = i := congrArg Prod.fst he
      exact False.elim (hi ⟨(j,z),hz,hj⟩)
    · have hj : j = i := congrArg Prod.fst he'
      exact False.elim (hi ⟨(j,y),hy,hj⟩)
    · exact p.single _ _ _ hy hz
  countable := by
    rw [Set.image_insert_eq]
    exact p.countable.insert i

theorem insertAt_stronger (p : Condition I X) (i : I) (x : X) (hi : i ∉ Domain p) :
    Stronger (insertAt p i x hi) p := Set.subset_insert _ _

/-- Local closure of a permitted old family under these single-coordinate
extensions, separate from the ambient countably-closed condition space. -/
def InsertClosed (P : Set (Condition I X)) : Prop :=
  ∀ p ∈ P, ∀ i x (hi : i ∉ Domain p), insertAt p i x hi ∈ P

/-- The unused-index property is stated directly for the permitted old family.
It need not assert ambient uncountability of an old model's ordinal. -/
def Fresh (P : Set (Condition I X)) : Prop := ∀ p ∈ P, ∃ i, i ∉ Domain p

theorem fresh_of_uncountable (hI : ¬ Countable I) (P : Set (Condition I X)) :
    Fresh P := by
  intro p _
  have hns : ¬ (univ : Set I) ⊆ Domain p := by
    intro h
    exact hI (Set.countable_univ_iff.mp (p.countable.mono h))
  obtain ⟨i,_,hi⟩ := Set.not_subset.mp hns
  exact ⟨i,hi⟩

def Coordinate (i : I) : Set (Condition I X) := {p | ∃ x, (i,x) ∈ p.graph}

def RangeValue (x : X) : Set (Condition I X) := {p | ∃ i, (i,x) ∈ p.graph}

def DenseOn (P D : Set (Condition I X)) : Prop :=
  ∀ p ∈ P, ∃ q ∈ P, q ∈ D ∧ Stronger q p

theorem coordinate_dense [Nonempty X] (P : Set (Condition I X)) (hP : InsertClosed P) (i : I) :
    DenseOn P (Coordinate i) := by
  intro p hp
  by_cases hi : i ∈ Domain p
  · obtain ⟨⟨j,x⟩,hg,hj⟩ := hi
    change j = i at hj
    subst j
    exact ⟨p,hp,⟨x,hg⟩,Set.Subset.rfl⟩
  · let x : X := Classical.choice inferInstance
    exact ⟨insertAt p i x hi,hP p hp i x hi,⟨x,Set.mem_insert _ _⟩,insertAt_stronger p i x hi⟩

theorem range_dense (P : Set (Condition I X)) (hP : InsertClosed P)
    (hF : Fresh P) (x : X) : DenseOn P (RangeValue x) := by
  intro p hp
  obtain ⟨i,hi⟩ := hF p hp
  exact ⟨insertAt p i x hi,hP p hp i x hi,⟨i,Set.mem_insert _ _⟩,insertAt_stronger p i x hi⟩

structure IsFilterOn (P G : Set (Condition I X)) : Prop where
  nonempty : G.Nonempty
  allowed : G ⊆ P
  weakClosed : ∀ ⦃p q⦄, p ∈ P → q ∈ G → Stronger q p → p ∈ G
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, Stronger r p ∧ Stronger r q

def GenericOn (P : Set (Condition I X)) (𝒟 : Set (Set (Condition I X)))
    (G : Set (Condition I X)) : Prop :=
  IsFilterOn P G ∧ ∀ D ∈ 𝒟, DenseOn P D → ∃ p ∈ G, p ∈ D

/-- Graph equality with the literal union, not just a compatible function. -/
def IsUnion (G : Set (Condition I X)) (f : I → X) : Prop :=
  ∀ i x, f i = x ↔ ∃ p ∈ G, (i,x) ∈ p.graph

private theorem generic_union [Nonempty X] (P : Set (Condition I X)) (hP : InsertClosed P)
    (hF : Fresh P) (𝒟 : Set (Set (Condition I X)))
    (hcoord : ∀ i, Coordinate i ∈ 𝒟) (hrange : ∀ x, RangeValue x ∈ 𝒟)
    (G : Set (Condition I X)) (hG : GenericOn P 𝒟 G) :
    ∃! f : I → X, IsUnion G f ∧ Function.Surjective f := by
  have hpoint (i : I) : ∃ x : X, ∃ p ∈ G, (i,x) ∈ p.graph := by
    obtain ⟨p,hp,x,hx⟩ := hG.2 (Coordinate i) (hcoord i) (coordinate_dense P hP i)
    exact ⟨x,p,hp,hx⟩
  let f (i : I) := Classical.choose (hpoint i)
  have hfpoint (i : I) : ∃ p ∈ G, (i,f i) ∈ p.graph := Classical.choose_spec (hpoint i)
  have hf : IsUnion G f := by
    intro i x
    constructor
    · intro h
      rw [← h]
      exact hfpoint i
    · rintro ⟨p,hp,hx⟩
      obtain ⟨q,hq,hfq⟩ := hfpoint i
      obtain ⟨r,_,hrp,hrq⟩ := hG.1.directed hp hq
      exact r.single i _ _ (hrq hfq) (hrp hx)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨p,hp,i,hi⟩ := hG.2 (RangeValue x) (hrange x) (range_dense P hP hF x)
    exact ⟨i,(hf i x).mpr ⟨p,hp,hi⟩⟩
  refine ⟨f,⟨hf,hs⟩,?_⟩
  intro g hg
  funext i
  exact (hg.1 i (f i)).mpr ((hf i (f i)).mp rfl)

/-- Math Workspace anchor: h-81f07b1c0d0017e8

The combinatorial proof component of the textbook's countable-domain
partial-function construction, external and separated from the old model.
Ambient closure is on actual sequences; unused indices and insertion/local
requirements for any permitted old subfamily are explicit. -/
theorem countable_partial_function_construction [Nonempty X] :
    (∀ (p : ℕ → Condition I X), (∀ n, Stronger (p (n+1)) (p n)) →
      ∃ q, ∀ n, Stronger q (p n)) ∧
    (¬ Countable I → ∀ P : Set (Condition I X), Fresh P) ∧
    (∀ (P : Set (Condition I X)), InsertClosed P → Fresh P →
      (∀ i, DenseOn P (Coordinate i)) ∧
      (∀ x, DenseOn P (RangeValue x)) ∧
      ∀ (𝒟 : Set (Set (Condition I X))), (∀ i, Coordinate i ∈ 𝒟) → (∀ x, RangeValue x ∈ 𝒟) →
        ∀ G, GenericOn P 𝒟 G → ∃! f : I → X, IsUnion G f ∧ Function.Surjective f) := by
  refine ⟨countably_closed,fresh_of_uncountable,?_⟩
  intro P hP hF
  exact ⟨coordinate_dense P hP,range_dense P hP hF,generic_union P hP hF⟩

end MathLibrary.Logic.CountablePartialFunctions
