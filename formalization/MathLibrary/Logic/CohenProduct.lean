import MathLibrary.Logic.CohenReal
import Mathlib.Data.Finset.Preimage

namespace MathLibrary.Logic.CohenProduct

open Set
open MathLibrary.Logic.CohenReal
open scoped Classical

private def stride (k : ℕ) : ℕ ↪ ℕ :=
  ⟨fun n => 2*n+k, by intro a b h; change 2*a+k = 2*b+k at h; omega⟩

/-- Restrict an actual finite partial function along n ↦ 2n+k. -/
noncomputable def part (k : ℕ) (p : Condition) : Condition :=
  let d := p.dom.preimage (stride k) (stride k).injective.injOn
  ⟨d, fun n => p.value ⟨(stride k) n.1, by
    have h : n.1 ∈ d := n.2
    exact Finset.mem_preimage.mp h⟩⟩

@[simp]
theorem part_holds (k : ℕ) (p : Condition) (n : ℕ) (b : Bool) :
    Holds (part k p) n b ↔ Holds p (2*n+k) b := by
  constructor
  · rintro ⟨hn,hb⟩
    exact ⟨(Finset.mem_preimage (f := stride k) (s := p.dom) (hf := (stride k).injective.injOn) (x := n)).mp hn,hb⟩
  · rintro ⟨hn,hb⟩
    exact ⟨(Finset.mem_preimage (f := stride k) (s := p.dom) (hf := (stride k).injective.injOn) (x := n)).mpr hn,hb⟩

private def total (p : Condition) (n : ℕ) : Bool :=
  if hn : n ∈ p.dom then p.value ⟨n,hn⟩ else false

/-- Interleave finite conditions on genuinely disjoint even and odd positions. -/
def merge (p q : Condition) : Condition :=
  ⟨p.dom.map (stride 0) ∪ q.dom.map (stride 1),
    fun n => if n.1 % 2 = 0 then total p (n.1 / 2) else total q (n.1 / 2)⟩

private theorem mem_merge_even (p q : Condition) (n : ℕ) :
    2*n ∈ (merge p q).dom ↔ n ∈ p.dom := by
  change 2*n ∈ p.dom.map (stride 0) ∪ q.dom.map (stride 1) ↔ n ∈ p.dom
  simp only [Finset.mem_union,Finset.mem_map]
  constructor
  · rintro (⟨a,ha,he⟩ | ⟨a,ha,he⟩)
    · change 2*a+0 = 2*n at he
      have : a = n := by omega
      exact this ▸ ha
    · change 2*a+1 = 2*n at he
      omega
  · intro hn
    exact Or.inl ⟨n,hn,by simp [stride]⟩

private theorem mem_merge_odd (p q : Condition) (n : ℕ) :
    2*n+1 ∈ (merge p q).dom ↔ n ∈ q.dom := by
  change 2*n+1 ∈ p.dom.map (stride 0) ∪ q.dom.map (stride 1) ↔ n ∈ q.dom
  simp only [Finset.mem_union,Finset.mem_map]
  constructor
  · rintro (⟨a,ha,he⟩ | ⟨a,ha,he⟩)
    · change 2*a+0 = 2*n+1 at he
      omega
    · change 2*a+1 = 2*n+1 at he
      have : a = n := by omega
      exact this ▸ ha
  · intro hn
    exact Or.inr ⟨n,hn,rfl⟩

@[simp]
theorem merge_even_holds (p q : Condition) (n : ℕ) (b : Bool) :
    Holds (merge p q) (2*n) b ↔ Holds p n b := by
  constructor
  · rintro ⟨hn,hb⟩
    have hn' := (mem_merge_even p q n).mp hn
    refine ⟨hn',?_⟩
    simpa [merge,total,hn'] using hb
  · rintro ⟨hn,hb⟩
    refine ⟨(mem_merge_even p q n).mpr hn,?_⟩
    simpa [merge,total,hn] using hb

@[simp]
theorem merge_odd_holds (p q : Condition) (n : ℕ) (b : Bool) :
    Holds (merge p q) (2*n+1) b ↔ Holds q n b := by
  have hmod : (2*n+1) % 2 = 1 := by omega
  have hdiv : (2*n+1) / 2 = n := by omega
  constructor
  · rintro ⟨hn,hb⟩
    have hn' := (mem_merge_odd p q n).mp hn
    refine ⟨hn',?_⟩
    simpa [merge,total,hmod,hdiv,hn'] using hb
  · rintro ⟨hn,hb⟩
    refine ⟨(mem_merge_odd p q n).mpr hn,?_⟩
    simpa [merge,total,hmod,hdiv,hn] using hb

private theorem condition_ext {p q : Condition}
    (h : ∀ n b, Holds p n b ↔ Holds q n b) : p = q := by
  have hd : p.dom = q.dom := by
    apply Finset.ext
    intro n
    constructor
    · intro hn
      exact ((h n (p.value ⟨n,hn⟩)).mp ⟨hn,rfl⟩).choose
    · intro hn
      exact ((h n (q.value ⟨n,hn⟩)).mpr ⟨hn,rfl⟩).choose
  cases p with
  | mk pd pv =>
    cases q with
    | mk qd qv =>
      change pd = qd at hd
      subst qd
      congr
      funext i
      obtain ⟨_,he⟩ := (h i.1 (pv i)).mp ⟨i.2,rfl⟩
      exact he.symm

private theorem parity (n : ℕ) : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega

noncomputable def split (p : Condition) : Condition × Condition := (part 0 p,part 1 p)

private theorem split_merge (p q : Condition) : split (merge p q) = (p,q) := by
  apply Prod.ext
  · apply condition_ext
    intro n b
    simp [split]
  · apply condition_ext
    intro n b
    simp [split]

private theorem merge_split (p : Condition) : merge (split p).1 (split p).2 = p := by
  apply condition_ext
  intro n b
  obtain he | he := parity n
  · conv_lhs => rw [he]
    rw [merge_even_holds]
    simp [split,← he]
  · conv_lhs => rw [he]
    rw [merge_odd_holds]
    simp [split,← he]

/-- Actual equivalence of condition types. -/
noncomputable def splitEquiv : Condition ≃ Condition × Condition where
  toFun := split
  invFun := fun pq => merge pq.1 pq.2
  left_inv := merge_split
  right_inv := fun pq => split_merge pq.1 pq.2

def ProductStronger (q p : Condition × Condition) : Prop :=
  Stronger q.1 p.1 ∧ Stronger q.2 p.2

/-- This equivalence preserves AND reflects the actual stronger relation. -/
theorem split_stronger_iff (p q : Condition) :
    ProductStronger (split q) (split p) ↔ Stronger q p := by
  constructor
  · intro h n b hb
    obtain he | he := parity n
    · have h' : Holds (part 0 p) (n/2) b := by simpa [← he] using hb
      have := h.1 (n/2) b h'
      simpa [split,← he] using this
    · have h' : Holds (part 1 p) (n/2) b := by simpa [← he] using hb
      have := h.2 (n/2) b h'
      simpa [split,← he] using this
  · intro h
    exact ⟨fun n b hb => (part_holds _ _ _ _).mpr (h _ _ ((part_holds _ _ _ _).mp hb)),
      fun n b hb => (part_holds _ _ _ _).mpr (h _ _ ((part_holds _ _ _ _).mp hb))⟩

def Even (c : ℕ → Bool) : ℕ → Bool := fun n => c (2*n)
def Odd (c : ℕ → Bool) : ℕ → Bool := fun n => c (2*n+1)

private theorem split_fragment {c : ℕ → Bool} {p : Condition} (hp : Fragment p c) :
    Fragment (split p).1 (Even c) ∧ Fragment (split p).2 (Odd c) := by
  constructor
  · intro n b hb
    exact hp (2*n) b (by simpa [split] using hb)
  · intro n b hb
    exact hp (2*n+1) b (by simpa [split] using hb)

def ProductDense (D : Set (Condition × Condition)) : Prop :=
  ∀ p, ∃ q ∈ D, ProductStronger q p

/-- The pair's all finite fragments meets every dense product-member of the
specified old product family. -/
def ProductMeets (𝒟₂ : Set (Set (Condition × Condition))) (c d : ℕ → Bool) : Prop :=
  ∀ D ∈ 𝒟₂, ProductDense D → ∃ p ∈ D, Fragment p.1 c ∧ Fragment p.2 d

/-- The actual product-condition filter generated by two complete sequences. -/
def PairFragments (c d : ℕ → Bool) : Set (Condition × Condition) :=
  {p | Fragment p.1 c ∧ Fragment p.2 d}

structure IsProductFilter (G : Set (Condition × Condition)) : Prop where
  nonempty : G.Nonempty
  weakClosed : ∀ ⦃p q⦄, q ∈ G → ProductStronger q p → p ∈ G
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, ProductStronger r p ∧ ProductStronger r q

def ProductGeneric (𝒟₂ : Set (Set (Condition × Condition))) (G : Set (Condition × Condition)) : Prop :=
  IsProductFilter G ∧ ∀ D ∈ 𝒟₂, ProductDense D → ∃ p ∈ G, p ∈ D

private def restrict (s : Finset ℕ) (c : ℕ → Bool) : Condition :=
  ⟨s,fun i => c i.1⟩

private theorem restrict_fragment (s : Finset ℕ) (c : ℕ → Bool) :
    Fragment (restrict s c) c := fun _ _ h => h.choose_spec

private theorem common_fragment (c : ℕ → Bool) (p q : Condition)
    (hp : Fragment p c) (hq : Fragment q c) :
    ∃ r, Fragment r c ∧ Stronger r p ∧ Stronger r q := by
  refine ⟨restrict (p.dom ∪ q.dom) c,restrict_fragment _ _,?_,?_⟩
  · intro n b hb
    exact ⟨Finset.mem_union.mpr (Or.inl hb.choose),hp n b hb⟩
  · intro n b hb
    exact ⟨Finset.mem_union.mpr (Or.inr hb.choose),hq n b hb⟩

private theorem pair_fragments_filter (c d : ℕ → Bool) : IsProductFilter (PairFragments c d) := by
  constructor
  · exact ⟨(restrict ∅ c,restrict ∅ d),restrict_fragment _ _,restrict_fragment _ _⟩
  · intro p q hq hqp
    exact ⟨fun n b hb => hq.1 n b (hqp.1 n b hb),fun n b hb => hq.2 n b (hqp.2 n b hb)⟩
  · intro p q hp hq
    obtain ⟨r,hr,hrp,hrq⟩ := common_fragment c p.1 q.1 hp.1 hq.1
    obtain ⟨s,hs,hsp,hsq⟩ := common_fragment d p.2 q.2 hp.2 hq.2
    exact ⟨(r,s),⟨hr,hs⟩,⟨hrp,hsp⟩,⟨hrq,hsq⟩⟩

theorem pair_generic_iff_meets (𝒟₂ : Set (Set (Condition × Condition))) (c d : ℕ → Bool) :
    ProductGeneric 𝒟₂ (PairFragments c d) ↔ ProductMeets 𝒟₂ c d := by
  constructor
  · intro h D hD hd
    obtain ⟨p,hp,hpD⟩ := h.2 D hD hd
    exact ⟨p,hpD,hp⟩
  · intro h
    refine ⟨pair_fragments_filter c d,?_⟩
    intro D hD hd
    obtain ⟨p,hpD,hp⟩ := h D hD hd
    exact ⟨p,hp,hpD⟩

private theorem pullback_dense (D : Set (Condition × Condition)) (hD : ProductDense D) :
    Dense (split ⁻¹' D) := by
  intro p
  obtain ⟨q,hq,hqp⟩ := hD (split p)
  refine ⟨splitEquiv.symm q, ?_,?_⟩
  · change splitEquiv (splitEquiv.symm q) ∈ D
    simpa using hq
  · apply (split_stronger_iff p _).mp
    change ProductStronger (splitEquiv (splitEquiv.symm q)) (split p)
    simpa using hqp

private theorem even_odd_meets (𝒟 : Set (Set Condition)) (𝒟₂ : Set (Set (Condition × Condition)))
    (hpull : ∀ D ∈ 𝒟₂, split ⁻¹' D ∈ 𝒟)
    (c : ℕ → Bool) (hc : Meets 𝒟 c) : ProductMeets 𝒟₂ (Even c) (Odd c) := by
  intro D hD hd
  obtain ⟨p,hp,hf⟩ := hc _ (hpull D hD) (pullback_dense D hd)
  exact ⟨split p,hp,split_fragment hf⟩

def Different : Set (Condition × Condition) :=
  {p | ∃ n b, Holds p.1 n b ∧ Holds p.2 n (!b)}

private def extendFresh (p : Condition) (n : ℕ) (b : Bool) : Condition :=
  ⟨insert n p.dom,fun i => if i.1 = n then b else total p i.1⟩

private theorem extendFresh_stronger (p : Condition) (n : ℕ) (b : Bool) (hn : n ∉ p.dom) :
    Stronger (extendFresh p n b) p := by
  intro m a hm
  obtain ⟨hm,ha⟩ := hm
  have hne : m ≠ n := fun he => hn (he ▸ hm)
  exact ⟨Finset.mem_insert_of_mem hm,by simpa [extendFresh,hne,total,hm] using ha⟩

private theorem extendFresh_holds (p : Condition) (n : ℕ) (b : Bool) :
    Holds (extendFresh p n b) n b :=
  ⟨Finset.mem_insert_self n p.dom,by simp [extendFresh]⟩

theorem different_dense : ProductDense Different := by
  intro p
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (p.1.dom ∪ p.2.dom)
  have h₁ : n ∉ p.1.dom := fun h => hn (Finset.mem_union.mpr (Or.inl h))
  have h₂ : n ∉ p.2.dom := fun h => hn (Finset.mem_union.mpr (Or.inr h))
  exact ⟨(extendFresh p.1 n false,extendFresh p.2 n true),
    ⟨n,false,extendFresh_holds _ _ _,extendFresh_holds _ _ _⟩,
    extendFresh_stronger _ _ _ h₁,extendFresh_stronger _ _ _ h₂⟩

private theorem repeated_not_product (𝒟₂ : Set (Set (Condition × Condition)))
    (hd : Different ∈ 𝒟₂) (c : ℕ → Bool) : ¬ ProductMeets 𝒟₂ c c := by
  intro h
  obtain ⟨p,⟨n,b,h₁,h₂⟩,hc₁,hc₂⟩ := h Different hd different_dense
  exact Bool.not_ne_self b ((hc₂ n (!b) h₂).symm.trans (hc₁ n b h₁))

/-- Math Workspace anchor: h-7250ac62d3699b18

The external product result: actual condition equivalence and order,
transfer from one sequence to its even/odd pair under requirement pullback,
and failure of a repeated sequence when the old product family contains the
genuine dense differing-coordinate requirement. -/
theorem cohen_even_odd_product :
    Function.Bijective split ∧
    (∀ p q, ProductStronger (split q) (split p) ↔ Stronger q p) ∧
    (∀ (𝒟 : Set (Set Condition)) (𝒟₂ : Set (Set (Condition × Condition))),
      (∀ D ∈ 𝒟₂, split ⁻¹' D ∈ 𝒟) → ∀ c, Meets 𝒟 c →
        ProductGeneric 𝒟₂ (PairFragments (Even c) (Odd c))) ∧
    (ProductDense Different ∧ ∀ 𝒟₂, Different ∈ 𝒟₂ → ∀ c,
      ¬ ProductGeneric 𝒟₂ (PairFragments c c)) := by
  refine ⟨splitEquiv.bijective,split_stronger_iff,?_,different_dense,?_⟩
  · intro 𝒟 𝒟₂ hpull c hc
    exact (pair_generic_iff_meets 𝒟₂ _ _).mpr (even_odd_meets 𝒟 𝒟₂ hpull c hc)
  · intro 𝒟₂ hd c h
    exact repeated_not_product 𝒟₂ hd c ((pair_generic_iff_meets 𝒟₂ c c).mp h)

end MathLibrary.Logic.CohenProduct
