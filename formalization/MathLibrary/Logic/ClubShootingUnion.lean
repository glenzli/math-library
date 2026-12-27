import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Data.Set.Countable

namespace MathLibrary.Logic.ClubShootingUnion

open Set Ordinal Order
universe u

/-- Closure at nonzero limit ordinals below a genuine ordinal cutoff. -/
def ClosedBelow (θ : Ordinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  ∀ δ < θ, IsSuccLimit δ →
    (∀ β < δ, ∃ a ∈ C, β < a ∧ a < δ) → δ ∈ C

def UnboundedBelow (θ : Ordinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  ∀ β < θ, ∃ a ∈ C, β < a

/-- The actual countable closed bounded conditions inside S. For a nonempty
condition its greatest ordinal is included, as in the textbook. -/
structure Condition (θ : Ordinal.{u}) (S : Set Ordinal.{u}) where
  carrier : Set Ordinal.{u}
  countable : carrier.Countable
  subsetS : carrier ⊆ S
  below : carrier ⊆ Iio θ
  closed : ClosedBelow θ carrier
  maxOrEmpty : carrier = ∅ ∨ ∃ m, IsGreatest carrier m

variable {θ : Ordinal.{u}} {S : Set Ordinal.{u}}

/-- q is stronger than p exactly when q includes p without changing any
initial segment ending at a member of p. The empty condition is weakest. -/
def EndExt (q p : Condition θ S) : Prop :=
  p.carrier ⊆ q.carrier ∧
    ∀ a ∈ p.carrier, ∀ b ∈ q.carrier, b ≤ a → b ∈ p.carrier

theorem end_ext_max_iff (p q : Condition θ S) (m : Ordinal.{u})
    (hm : IsGreatest p.carrier m) :
    EndExt q p ↔ q.carrier ∩ Iic m = p.carrier := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · intro b hb
      exact h.2 m hm.1 b hb.1 hb.2
    · intro b hb
      exact ⟨h.1 hb,hm.2 hb⟩
  · intro h
    refine ⟨fun _ hb => (show _ ∈ q.carrier ∩ Iic m from h.symm ▸ hb).1,?_⟩
    intro a ha b hb hba
    exact h ▸ (show b ∈ q.carrier ∩ Iic m from ⟨hb,hba.trans (hm.2 ha)⟩)

/-- Adding one genuinely larger point preserves countability, closure, bounds
and membership in S. -/
def append (p : Condition θ S) (a : Ordinal.{u})
    (haS : a ∈ S) (haθ : a < θ) (hnew : ∀ b ∈ p.carrier, b < a) : Condition θ S where
  carrier := insert a p.carrier
  countable := p.countable.insert a
  subsetS := by
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact haS
    · exact p.subsetS hb
  below := by
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact haθ
    · exact p.below hb
  closed := by
    intro δ hδ hlim hcof
    by_cases had : a < δ
    · obtain ⟨b,hb,hab,_⟩ := hcof a had
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact False.elim (lt_irrefl _ hab)
      · exact False.elim ((not_lt_of_ge (hnew b hb).le) hab)
    · apply Set.mem_insert_of_mem
      apply p.closed δ hδ hlim
      intro β hβ
      obtain ⟨b,hb,hβb,hbδ⟩ := hcof β hβ
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact False.elim (had hbδ)
      · exact ⟨b,hb,hβb,hbδ⟩
  maxOrEmpty := by
    right
    refine ⟨a,Set.mem_insert a p.carrier,?_⟩
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact le_rfl
    · exact (hnew b hb).le

theorem append_stronger (p : Condition θ S) (a : Ordinal.{u})
    (haS : a ∈ S) (haθ : a < θ) (hnew : ∀ b ∈ p.carrier, b < a) :
    EndExt (append p a haS haθ hnew) p := by
  constructor
  · exact Set.subset_insert _ _
  · intro c hc b hb hbc
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact False.elim ((not_lt_of_ge hbc) (hnew c hc))
    · exact hb

/-- The permitted old conditions need only be closed under the explicit
one-point extensions used in the proof. This permits an old subfamily of
the ambient actual closed bounded countable conditions. -/
def AppendClosed (P : Set (Condition θ S)) : Prop :=
  ∀ p ∈ P, ∀ a (haS : a ∈ S) (haθ : a < θ) (hnew : ∀ b ∈ p.carrier, b < a),
    append p a haS haθ hnew ∈ P

def Tail (α : Ordinal.{u}) : Set (Condition θ S) :=
  {p | ∃ a ∈ p.carrier, α < a}

def DenseOn (P D : Set (Condition θ S)) : Prop :=
  ∀ p ∈ P, ∃ q ∈ P, q ∈ D ∧ EndExt q p

/-- Real generic filters relative to the permitted conditions and old dense
requirements, without asserting existence of any model or of such a filter. -/
structure IsFilterOn (P G : Set (Condition θ S)) : Prop where
  nonempty : G.Nonempty
  allowed : G ⊆ P
  weakClosed : ∀ ⦃p q⦄, p ∈ P → q ∈ G → EndExt q p → p ∈ G
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, EndExt r p ∧ EndExt r q

def GenericOn (P : Set (Condition θ S)) (𝒟 : Set (Set (Condition θ S)))
    (G : Set (Condition θ S)) : Prop :=
  IsFilterOn P G ∧ ∀ D ∈ 𝒟, DenseOn P D → ∃ p ∈ G, p ∈ D

theorem tail_dense (hS : S ⊆ Iio θ) (hub : UnboundedBelow θ S)
    (P : Set (Condition θ S)) (hP : AppendClosed P) {α : Ordinal.{u}} (hα : α < θ) :
    DenseOn P (Tail α) := by
  intro p hp
  have hB : ∃ β < θ, α ≤ β ∧ ∀ b ∈ p.carrier, b ≤ β := by
    rcases p.maxOrEmpty with he | ⟨m,hm⟩
    · exact ⟨α,hα,le_rfl,by simp [he]⟩
    · refine ⟨max α m,max_lt_iff.mpr ⟨hα,p.below hm.1⟩,le_max_left _ _,?_⟩
      exact fun b hb => (hm.2 hb).trans (le_max_right _ _)
  obtain ⟨β,hβ,hαβ,hbound⟩ := hB
  obtain ⟨a,haS,hβa⟩ := hub β hβ
  have hnew : ∀ b ∈ p.carrier, b < a := fun b hb => (hbound b hb).trans_lt hβa
  let q := append p a haS (hS haS) hnew
  refine ⟨q,hP p hp a haS (hS haS) hnew,?_,append_stronger _ _ _ _ _⟩
  exact ⟨a,Set.mem_insert _ _,hαβ.trans_lt hβa⟩

/-- The actual set union of the carriers of the filter's conditions. -/
def Union (G : Set (Condition θ S)) : Set Ordinal.{u} :=
  {b | ∃ p ∈ G, b ∈ p.carrier}

/-- Every condition permanently fixes the union's initial segment through
each of its points. This is the end-extension property, not ordinary inclusion. -/
theorem union_initial {P G : Set (Condition θ S)} (hG : IsFilterOn P G)
    {p : Condition θ S} (hp : p ∈ G) {a : Ordinal.{u}} (ha : a ∈ p.carrier) :
    Union G ∩ Iic a = p.carrier ∩ Iic a := by
  ext b
  constructor
  · rintro ⟨⟨q,hq,hbq⟩,hba⟩
    obtain ⟨r,_,hrp,hrq⟩ := hG.directed hp hq
    exact ⟨hrp.2 a ha b (hrq.1 hbq) hba,hba⟩
  · rintro ⟨hb,hba⟩
    exact ⟨⟨p,hp,hb⟩,hba⟩

/-- Math Workspace anchor: h-c498b45c6470d05d

Generic union for club shooting. The cutoff is an external ordinal, not
necessarily an ambient uncountable cardinal; the old family and its local
append/tail closure are explicit. -/
theorem generic_union_club (hS : S ⊆ Iio θ) (hub : UnboundedBelow θ S)
    (P : Set (Condition θ S)) (hP : AppendClosed P)
    (𝒟 : Set (Set (Condition θ S))) (hT : ∀ α < θ, Tail α ∈ 𝒟)
    (G : Set (Condition θ S)) (hG : GenericOn P 𝒟 G) :
    ClosedBelow θ (Union G) ∧ UnboundedBelow θ (Union G) ∧
      Union G ⊆ S ∧ Union G ⊆ Iio θ := by
  have reach : ∀ α < θ, ∃ p ∈ G, ∃ a ∈ p.carrier, α < a := by
    intro α hα
    obtain ⟨p,hp,ha⟩ := hG.2 (Tail α) (hT α hα) (tail_dense hS hub P hP hα)
    exact ⟨p,hp,ha⟩
  have unbd : UnboundedBelow θ (Union G) := by
    intro α hα
    obtain ⟨p,hp,a,ha,haα⟩ := reach α hα
    exact ⟨a,⟨p,hp,ha⟩,haα⟩
  have sub : Union G ⊆ S := by
    rintro b ⟨p,_,hb⟩
    exact p.subsetS hb
  refine ⟨?_,unbd,sub,sub.trans hS⟩
  intro δ hδ hlim hcof
  obtain ⟨p,hp,a,ha,hδa⟩ := reach δ hδ
  have hinit := union_initial hG.1 hp ha
  have hδp : δ ∈ p.carrier := by
    apply p.closed δ hδ hlim
    intro β hβ
    obtain ⟨b,hb,hβb,hbδ⟩ := hcof β hβ
    have hb' : b ∈ Union G ∩ Iic a := ⟨hb,(hbδ.trans hδa).le⟩
    exact ⟨b,(hinit ▸ hb').1,hβb,hbδ⟩
  exact ⟨p,hp,hδp⟩

end MathLibrary.Logic.ClubShootingUnion
