import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

namespace MathLibrary.Logic.CohenReal

open Set

/-- A genuine finite partial function from ℕ to Bool. No arbitrary values
outside its domain are part of a condition. -/
structure Condition where
  dom : Finset ℕ
  value : dom → Bool

def Holds (p : Condition) (n : ℕ) (b : Bool) : Prop :=
  ∃ hn : n ∈ p.dom, p.value ⟨n,hn⟩ = b

/-- Stronger q p means q extends p; this is the forcing direction q ≤ p. -/
def Stronger (q p : Condition) : Prop := ∀ n b, Holds p n b → Holds q n b

def Dense (D : Set Condition) : Prop := ∀ p, ∃ q ∈ D, Stronger q p

/-- The three filter conditions in the source: nonempty, closed towards weaker
conditions, and any two conditions admit a common stronger member. -/
structure IsFilter (G : Set Condition) : Prop where
  nonempty : G.Nonempty
  weakClosed : ∀ ⦃p q⦄, q ∈ G → Stronger q p → p ∈ G
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, Stronger r p ∧ Stronger r q

def Generic (𝒟 : Set (Set Condition)) (G : Set Condition) : Prop :=
  IsFilter G ∧ ∀ D ∈ 𝒟, Dense D → ∃ p ∈ G, p ∈ D

def Coordinate (n : ℕ) : Set Condition := {p | n ∈ p.dom}

def Diagonal (x : ℕ → Bool) : Set Condition :=
  {p | ∃ n, Holds p n (!x n)}

def Fragment (p : Condition) (c : ℕ → Bool) : Prop :=
  ∀ n b, Holds p n b → c n = b

def Fragments (c : ℕ → Bool) : Set Condition := {p | Fragment p c}

def Meets (𝒟 : Set (Set Condition)) (c : ℕ → Bool) : Prop :=
  ∀ D ∈ 𝒟, Dense D → ∃ p ∈ D, Fragment p c

/-- A full sequence whose graph is literally the union of the filter's graphs. -/
def IsUnion (G : Set Condition) (c : ℕ → Bool) : Prop :=
  ∀ n b, c n = b ↔ ∃ p ∈ G, Holds p n b

private theorem holds_unique {p : Condition} {n : ℕ} {b b' : Bool}
    (h : Holds p n b) (h' : Holds p n b') : b = b' := by
  rcases h with ⟨hn,hb⟩
  rcases h' with ⟨hn',hb'⟩
  exact hb.symm.trans hb'

/-- Add a coordinate without changing any value already specified. -/
private def extendAt (p : Condition) (n : ℕ) (b : Bool) : Condition :=
  ⟨insert n p.dom, fun i => if hi : i.1 ∈ p.dom then p.value ⟨i.1,hi⟩ else b⟩

private theorem extendAt_stronger (p : Condition) (n : ℕ) (b : Bool) :
    Stronger (extendAt p n b) p := by
  intro m a h
  rcases h with ⟨hm,ha⟩
  refine ⟨Finset.mem_insert_of_mem hm, ?_⟩
  simpa [extendAt,hm] using ha

theorem coordinate_dense (n : ℕ) : Dense (Coordinate n) := by
  intro p
  exact ⟨extendAt p n false,Finset.mem_insert_self n p.dom,extendAt_stronger p n false⟩

theorem diagonal_dense (x : ℕ → Bool) : Dense (Diagonal x) := by
  intro p
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset p.dom
  refine ⟨extendAt p n (!x n), ?_,extendAt_stronger p n (!x n)⟩
  exact ⟨n,Finset.mem_insert_self n p.dom,by simp [extendAt,hn]⟩

private theorem bit_from_generic (𝒟 : Set (Set Condition)) (G : Set Condition)
    (hcoord : ∀ n, Coordinate n ∈ 𝒟) (hG : Generic 𝒟 G) (n : ℕ) :
    ∃ b : Bool, ∃ p ∈ G, Holds p n b := by
  obtain ⟨p,hp,hn⟩ := hG.2 (Coordinate n) (hcoord n) (coordinate_dense n)
  exact ⟨p.value ⟨n,hn⟩,p,hp,hn,rfl⟩

private theorem generic_union (𝒟 : Set (Set Condition)) (G : Set Condition)
    (hcoord : ∀ n, Coordinate n ∈ 𝒟) (hG : Generic 𝒟 G) :
    ∃ c : ℕ → Bool, IsUnion G c := by
  classical
  let c (n : ℕ) := Classical.choose (bit_from_generic 𝒟 G hcoord hG n)
  have hc (n : ℕ) : ∃ p ∈ G, Holds p n (c n) :=
    Classical.choose_spec (bit_from_generic 𝒟 G hcoord hG n)
  refine ⟨c, ?_⟩
  intro n b
  constructor
  · intro h
    rw [← h]
    exact hc n
  · rintro ⟨p,hp,hb⟩
    obtain ⟨q,hq,hc'⟩ := hc n
    obtain ⟨r,_,hrp,hrq⟩ := hG.1.directed hp hq
    exact holds_unique (hrq n _ hc') (hrp n _ hb)

private theorem fragment_of_union {G : Set Condition} {c : ℕ → Bool}
    (hU : IsUnion G c) {p : Condition} (hp : p ∈ G) : Fragment p c := by
  intro n b hb
  exact (hU n b).mpr ⟨p,hp,hb⟩

private theorem recover_fragments {G : Set Condition} {c : ℕ → Bool}
    (hG : IsFilter G) (hU : IsUnion G c) : G = Fragments c := by
  ext p
  constructor
  · exact fragment_of_union hU
  · intro hp
    have combine (s : Finset ℕ) :
        ∃ q ∈ G, ∀ n ∈ s, Holds q n (c n) := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨q,hq⟩ := hG.nonempty
        exact ⟨q,hq,by simp⟩
      | insert n s _ ih =>
        obtain ⟨q,hq,hqs⟩ := ih
        obtain ⟨r,hr,hrn⟩ := (hU n (c n)).mp rfl
        obtain ⟨t,ht,htq,htr⟩ := hG.directed hq hr
        refine ⟨t,ht,?_⟩
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hms
        · exact htr m (c m) hrn
        · exact htq m (c m) (hqs m hms)
    obtain ⟨q,hq,hall⟩ := combine p.dom
    apply hG.weakClosed hq
    intro n b hb
    obtain ⟨hn,hv⟩ := hb
    have he : c n = b := hp n b ⟨hn,hv⟩
    exact he ▸ hall n hn

private theorem not_old {𝒟 : Set (Set Condition)} {O : Set (ℕ → Bool)}
    (hdiag : ∀ x ∈ O, Diagonal x ∈ 𝒟)
    {G : Set Condition} (hG : Generic 𝒟 G)
    {c : ℕ → Bool} (hU : IsUnion G c) : c ∉ O := by
  intro hc
  obtain ⟨p,hp,n,hn⟩ := hG.2 (Diagonal c) (hdiag c hc) (diagonal_dense c)
  have he := (hU n (!c n)).mpr ⟨p,hp,hn⟩
  exact Bool.not_ne_self (c n) he.symm

private def fromSequence (s : Finset ℕ) (c : ℕ → Bool) : Condition :=
  ⟨s,fun i => c i.1⟩

private theorem fromSequence_fragment (s : Finset ℕ) (c : ℕ → Bool) :
    Fragment (fromSequence s c) c := by
  intro n b hb
  exact hb.choose_spec

private theorem fragments_filter (c : ℕ → Bool) : IsFilter (Fragments c) := by
  constructor
  · exact ⟨fromSequence ∅ c,fromSequence_fragment _ _⟩
  · intro p q hq hqp n b hb
    exact hq n b (hqp n b hb)
  · intro p q hp hq
    let r := fromSequence (p.dom ∪ q.dom) c
    refine ⟨r,fromSequence_fragment _ _,?_,?_⟩
    · intro n b hb
      exact ⟨Finset.mem_union.mpr (Or.inl hb.choose),hp n b hb⟩
    · intro n b hb
      exact ⟨Finset.mem_union.mpr (Or.inr hb.choose),hq n b hb⟩

/-- Math Workspace anchor: h-1e2966dba5f4542b

The conditional external Cohen-real correspondence. The collection of
old sets must contain all coordinate requirements and the diagonal requirement
for each old real; these are the local closure facts used from the old model.
No old model, generic filter existence, or forcing truth lemma is postulated. -/
theorem cohen_real_correspondence (𝒟 : Set (Set Condition)) (O : Set (ℕ → Bool))
    (hcoord : ∀ n, Coordinate n ∈ 𝒟)
    (hdiag : ∀ x ∈ O, Diagonal x ∈ 𝒟) :
    (∀ G, Generic 𝒟 G → ∃! c, IsUnion G c ∧ c ∉ O ∧ G = Fragments c) ∧
    (∀ c, Meets 𝒟 c → Generic 𝒟 (Fragments c)) := by
  constructor
  · intro G hG
    obtain ⟨c,hU⟩ := generic_union 𝒟 G hcoord hG
    refine ⟨c,⟨hU,not_old hdiag hG hU,recover_fragments hG.1 hU⟩,?_⟩
    intro d hd
    funext n
    exact (hd.1 n (c n)).mpr ((hU n (c n)).mp rfl)
  · intro c hm
    refine ⟨fragments_filter c,?_⟩
    intro D hD hDense
    obtain ⟨p,hp,hmatch⟩ := hm D hD hDense
    exact ⟨p,hmatch,hp⟩

end MathLibrary.Logic.CohenReal
