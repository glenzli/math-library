import MathLibrary.Logic.ClubShootingUnion

namespace MathLibrary.Logic.ClubShootingCap

open Set Ordinal Order
open MathLibrary.Logic.ClubShootingUnion (Condition EndExt ClosedBelow DenseOn)
universe u
variable {θ : Ordinal.{u}} {S : Set Ordinal.{u}}

theorem end_refl (p : Condition θ S) : EndExt p p :=
  ⟨Set.Subset.rfl,fun _ _ _ h _ => h⟩

theorem end_trans {p q r : Condition θ S} (hrq : EndExt r q) (hqp : EndExt q p) :
    EndExt r p := by
  refine ⟨hqp.1.trans hrq.1,?_⟩
  intro a ha b hb hba
  exact hqp.2 a ha b (hrq.2 a (hqp.1 ha) b hb hba) hba

/-- All later terms of a descending end-extension sequence preserve every
earlier actual initial segment. -/
theorem end_of_le (seq : ℕ → Condition θ S)
    (h : ∀ n, EndExt (seq (n+1)) (seq n)) {m n : ℕ} (hmn : m ≤ n) :
    EndExt (seq n) (seq m) := by
  induction hmn with
  | refl => exact end_refl _
  | @step n hn ih => exact end_trans (h n) ih

def ChainUnion (seq : ℕ → Condition θ S) : Set Ordinal.{u} := ⋃ n, (seq n).carrier

theorem chain_initial (seq : ℕ → Condition θ S) (h : ∀ n, EndExt (seq (n+1)) (seq n))
    (n : ℕ) (a : Ordinal.{u}) (ha : a ∈ (seq n).carrier) (b : Ordinal.{u})
    (hb : b ∈ ChainUnion seq) (hba : b ≤ a) : b ∈ (seq n).carrier := by
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hb
  rcases le_total m n with hmn|hnm
  · exact (end_of_le seq h hmn).1 hm
  · exact (end_of_le seq h hnm).2 a ha b hm hba

/-- The exact source cap carrier. Its inclusion of δ is essential. -/
def CapCarrier (δ : Ordinal.{u}) (seq : ℕ → Condition θ S) : Set Ordinal.{u} :=
  insert δ (ChainUnion seq)

/-- The actual capped union is a genuine condition. The only possible new
limit above all preserved initial segments is the chosen δ in S. -/
def capCondition (δ : Ordinal.{u}) (hδS : δ ∈ S) (hδθ : δ < θ)
    (seq : ℕ → Condition θ S) (hdesc : ∀ n, EndExt (seq (n+1)) (seq n))
    (hbelow : ∀ n, ∀ a ∈ (seq n).carrier, a < δ)
    (hcofinal : ∀ β < δ, ∃ a ∈ ChainUnion seq, β < a) : Condition θ S where
  carrier := CapCarrier δ seq
  countable := (Set.countable_iUnion fun n => (seq n).countable).insert δ
  subsetS := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact hδS
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
      exact (seq n).subsetS hn
  below := by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact hδθ
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
      exact (hbelow n a hn).trans hδθ
  maxOrEmpty := by
    right
    refine ⟨δ,Set.mem_insert _ _,?_⟩
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact le_rfl
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
      exact (hbelow n a hn).le
  closed := by
    intro lam hlamθ hlamLim hc
    rcases lt_trichotomy lam δ with hlt|he|hgt
    · obtain ⟨a,ha,hla⟩ := hcofinal lam hlt
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
      apply Set.mem_insert_of_mem
      apply Set.mem_iUnion.mpr
      refine ⟨n,(seq n).closed lam hlamθ hlamLim ?_⟩
      intro β hβ
      obtain ⟨b,hb,hβb,hbl⟩ := hc β hβ
      have hbU : b ∈ ChainUnion seq := by
        rcases Set.mem_insert_iff.mp hb with rfl|hb
        · exact ((not_lt_of_ge hlt.le) hbl).elim
        · exact hb
      exact ⟨b,chain_initial seq hdesc n a hn b hbU (hbl.trans hla).le,hβb,hbl⟩
    · exact he.symm ▸ Set.mem_insert _ _
    · obtain ⟨b,hb,hδb,_⟩ := hc δ hgt
      rcases Set.mem_insert_iff.mp hb with rfl|hb
      · exact (lt_irrefl _ hδb).elim
      · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hb
        exact ((not_lt_of_ge (hbelow n b hn).le) hδb).elim

/-- The actual cap is a precise end-extension of every chain condition,
not merely a superset. -/
theorem cap_stronger (δ : Ordinal.{u}) (hδS : δ ∈ S) (hδθ : δ < θ)
    (seq : ℕ → Condition θ S) (hdesc : ∀ n, EndExt (seq (n+1)) (seq n))
    (hbelow : ∀ n, ∀ a ∈ (seq n).carrier, a < δ)
    (hcofinal : ∀ β < δ, ∃ a ∈ ChainUnion seq, β < a) (n : ℕ) :
    EndExt (capCondition δ hδS hδθ seq hdesc hbelow hcofinal) (seq n) := by
  constructor
  · intro a ha
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨n,ha⟩)
  · intro a ha b hb hba
    rcases Set.mem_insert_iff.mp hb with rfl|hb
    · exact ((not_le_of_gt (hbelow n a ha)) hba).elim
    · exact chain_initial seq hdesc n a ha b hb hba

variable {P : Set (Condition θ S)} {D : ℕ → Set (Condition θ S)}

/-- The local data from the source's chosen countable elementary hull and
stationary point. The old internal proof of existence of such a hull and
point is deliberately not part of this external conditional theorem. -/
structure LocalCap (P : Set (Condition θ S)) (D : ℕ → Set (Condition θ S))
    (p : Condition θ S) where
  δ : Ordinal.{u}
  δS : δ ∈ S
  δθ : δ < θ
  β : ℕ → Ordinal.{u}
  βbelow : ∀ n, β n < δ
  βcofinal : ∀ γ < δ, ∃ n, γ ≤ β n
  small : Set (Condition θ S)
  smallOld : small ⊆ P
  start : p ∈ small
  below : ∀ q ∈ small, ∀ a ∈ q.carrier, a < δ
  tail : ∀ q ∈ small, ∀ γ < δ, ∃ t ∈ small, EndExt t q ∧ ∃ a ∈ t.carrier, γ < a
  dense : ∀ n, ∀ q ∈ small, ∃ t ∈ small, EndExt t q ∧ t ∈ D n

variable {p : Condition θ S}
variable (C : LocalCap P D p)

/-- First extend far enough and then apply the next dense requirement;
actual strengthening preserves the large point, so these local properties
do not have to be assumed simultaneously. -/
theorem step_exists (q : Condition θ S) (hq : q ∈ C.small) (n : ℕ) :
    ∃ t ∈ C.small, EndExt t q ∧ t ∈ D n ∧ ∃ a ∈ t.carrier, C.β n < a := by
  obtain ⟨r,hr,hrq,a,ha,hba⟩ := C.tail q hq (C.β n) (C.βbelow n)
  obtain ⟨t,ht,htr,htD⟩ := C.dense n r hr
  exact ⟨t,ht,end_trans htr hrq,htD,a,htr.1 ha,hba⟩

noncomputable def step (q : C.small) (n : ℕ) : C.small :=
  ⟨Classical.choose (step_exists C q.1 q.2 n),(Classical.choose_spec (step_exists C q.1 q.2 n)).1⟩

theorem step_spec (q : C.small) (n : ℕ) :
    EndExt (step C q n).1 q.1 ∧ (step C q n).1 ∈ D n ∧
      ∃ a ∈ (step C q n).1.carrier, C.β n < a :=
  (Classical.choose_spec (step_exists C q.1 q.2 n)).2

/-- Real countable recursion starting at the specified p in the small family. -/
noncomputable def prior : ℕ → C.small
  | 0 => ⟨p,C.start⟩
  | n+1 => step C (prior n) n

noncomputable def chain (n : ℕ) : Condition θ S := (prior C (n+1)).1

theorem chain_first : EndExt (chain C 0) p := (step_spec C (prior C 0) 0).1
theorem chain_descending (n : ℕ) : EndExt (chain C (n+1)) (chain C n) :=
  (step_spec C (prior C (n+1)) (n+1)).1

theorem chain_allowed (n : ℕ) : chain C n ∈ P := C.smallOld (prior C (n+1)).2

theorem chain_meets (n : ℕ) : chain C n ∈ D n := (step_spec C (prior C n) n).2.1

theorem chain_below (n : ℕ) (a : Ordinal.{u}) (ha : a ∈ (chain C n).carrier) : a < C.δ :=
  C.below _ (prior C (n+1)).2 a ha

theorem chain_cofinal (γ : Ordinal.{u}) (hγ : γ < C.δ) :
    ∃ a ∈ ChainUnion (chain C), γ < a := by
  obtain ⟨n,hn⟩ := C.βcofinal γ hγ
  obtain ⟨a,ha,hba⟩ := (step_spec C (prior C n) n).2.2
  exact ⟨a,Set.mem_iUnion.mpr ⟨n,ha⟩,hn.trans_lt hba⟩

noncomputable def chosenCap : Condition θ S :=
  capCondition C.δ C.δS C.δθ (chain C) (chain_descending C) (chain_below C) (chain_cofinal C)

theorem chosenCap_stronger (n : ℕ) : EndExt (chosenCap C) (chain C n) :=
  cap_stronger C.δ C.δS C.δθ (chain C) (chain_descending C) (chain_below C) (chain_cofinal C) n

theorem chosenCap_start : EndExt (chosenCap C) p := end_trans (chosenCap_stronger C 0) (chain_first C)

def OpenOn (P D : Set (Condition θ S)) : Prop :=
  ∀ q ∈ P, ∀ r ∈ P, EndExt r q → q ∈ D → r ∈ D

/-- Exact old membership of the particular cap is the local old
formation/closure premise. Under openness, the actual cap is in each
dense-open set. No arbitrary external chain closure is postulated. -/
theorem chosenCap_meets (hOpen : ∀ n, OpenOn P (D n)) (hCap : chosenCap C ∈ P) :
    ∀ n, chosenCap C ∈ D n := by
  intro n
  exact hOpen n (chain C n) (chain_allowed C n) (chosenCap C) hCap (chosenCap_stronger C n) (chain_meets C n)

/-- Math Workspace anchor: h-cda3d860b2f705ff

The actual capped-chain construction of source 27.3. The existence
of a suitable old local family and membership of its exact cap in the
old allowed condition set are explicit local hypotheses. -/
theorem capped_dense_open_intersection
    (hOpen : ∀ n, OpenOn P (D n))
    (hLocal : ∀ p ∈ P, ∃ C : LocalCap P D p, chosenCap C ∈ P) :
    (∀ p : Condition θ S, ∀ C : LocalCap P D p,
      EndExt (chain C 0) p ∧ (∀ n, EndExt (chain C (n+1)) (chain C n)) ∧
      (∀ n, chain C n ∈ P ∧ chain C n ∈ D n) ∧
      (∀ n a, a ∈ (chain C n).carrier → a < C.δ) ∧
      (∀ γ < C.δ, ∃ a ∈ ChainUnion (chain C), γ < a) ∧
      (chosenCap C).carrier = insert C.δ (ChainUnion (chain C)) ∧
      (∀ n, EndExt (chosenCap C) (chain C n)) ∧
      EndExt (chosenCap C) p ∧
      (chosenCap C ∈ P → ∀ n, chosenCap C ∈ D n)) ∧
    DenseOn P (⋂ n, D n) := by
  refine ⟨?_,?_⟩
  · intro p C
    exact ⟨chain_first C,chain_descending C,fun n => ⟨chain_allowed C n,chain_meets C n⟩,
      chain_below C,chain_cofinal C,rfl,chosenCap_stronger C,chosenCap_start C,chosenCap_meets C hOpen⟩
  · intro p hp
    obtain ⟨C,hCap⟩ := hLocal p hp
    exact ⟨chosenCap C,hCap,Set.mem_iInter.mpr (chosenCap_meets C hOpen hCap),chosenCap_start C⟩

end MathLibrary.Logic.ClubShootingCap
