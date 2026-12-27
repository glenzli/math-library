import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.WellFoundedSet

namespace MathLibrary.Logic.AtomicForcingTruth

open Set Ordinal ZFSet
universe u

/-- A well-founded presentation of names: each name has actual labelled
children, with a strictly smaller ordinal rank. Old names form a type, so
all recursive calls remain in the presented collection. -/
structure Names (N P : Type u) where
  children : N → Set (N × P)
  rank : N → Ordinal.{u}
  lower : ∀ τ ρ r, (ρ,r) ∈ children τ → rank ρ < rank τ

variable {N P : Type u}
variable (A : Names N P)

/-- Actual ZF sets, recursively retaining exactly those children whose
conditions are in G. -/
noncomputable def value (G : Set P) (τ : N) : ZFSet.{u} :=
  ZFSet.range fun a : {a : N × P // a ∈ A.children τ ∧ a.2 ∈ G} =>
    value G a.1.1
termination_by A.rank τ
decreasing_by exact A.lower τ a.1.1 a.1.2 a.2.1

theorem mem_value (G : Set P) (τ : N) (x : ZFSet.{u}) :
    x ∈ value A G τ ↔ ∃ ρ r, (ρ,r) ∈ A.children τ ∧ r ∈ G ∧ value A G ρ = x := by
  rw [value,ZFSet.mem_range]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.1.1,a.1.2,a.2.1,a.2.2,ha⟩,
    fun ⟨ρ,r,hρ,hr,he⟩ => ⟨⟨(ρ,r),hρ,hr⟩,he⟩⟩

private noncomputable def sortedRank (x : N × N) : Ordinal.{u} × Ordinal.{u} :=
  (max (A.rank x.1) (A.rank x.2),min (A.rank x.1) (A.rank x.2))

private def PairLt (x y : N × N) : Prop :=
  Prod.Lex (· < ·) (· < ·) (sortedRank A x) (sortedRank A y)

private theorem pairWF : WellFounded (PairLt A) :=
  InvImage.wf (sortedRank A) (Ordinal.lt_wf.prod_lex Ordinal.lt_wf)

private theorem sorted_left {a b c : Ordinal.{u}} (h : a < b) :
    Prod.Lex (· < ·) (· < ·) (max a c,min a c) (max b c,min b c) := by
  by_cases hc : c < b
  · rw [max_eq_left hc.le]
    exact Prod.Lex.left _ _ (max_lt_iff.mpr ⟨h,hc⟩)
  · have hbc : b ≤ c := le_of_not_gt hc
    rw [max_eq_right hbc,max_eq_right (h.le.trans hbc),min_eq_left hbc,
      min_eq_left (h.le.trans hbc)]
    exact Prod.Lex.right _ h

private theorem pair_left {τ σ ρ : N} {r : P} (h : (ρ,r) ∈ A.children τ) :
    PairLt A (ρ,σ) (τ,σ) :=
  sorted_left (A.lower τ ρ r h)

private theorem pair_right {τ σ ρ : N} {r : P} (h : (ρ,r) ∈ A.children σ) :
    PairLt A (τ,ρ) (τ,σ) := by
  simpa [PairLt,sortedRank,max_comm,min_comm] using
    (sorted_left (c := A.rank τ) (A.lower σ ρ r h))

private theorem pair_right_swapped {τ σ ρ : N} {r : P} (h : (ρ,r) ∈ A.children σ) :
    PairLt A (ρ,τ) (τ,σ) := by
  simpa [PairLt,sortedRank,max_comm,min_comm] using
    (sorted_left (c := A.rank τ) (A.lower σ ρ r h))

variable [Preorder P]

private structure AtomicData (P : Type u) where
  member : P → Prop
  subLR : P → Prop
  subRL : P → Prop

private def AtomicData.equal (d : AtomicData P) (p : P) : Prop := d.subLR p ∧ d.subRL p

/-- The three atomic relations, defined by a *single* well-founded recursion
on the sorted pair of name ranks. Each recursive argument has smaller pair;
the equal relation reads the two already constructed subset directions. -/
private def atomicStep (v : N × N)
    (rec : ∀ w, PairLt A w v → AtomicData P) : AtomicData P :=
  { member := fun p => ∀ t ≤ p, ∃ q ≤ t, ∃ ρ r, ∃ h : (ρ,r) ∈ A.children v.2,
        q ≤ r ∧ (rec (v.1,ρ) (pair_right A h)).equal q
    subLR := fun p => ∀ ρ r, ∀ h : (ρ,r) ∈ A.children v.1,
        ∀ q ≤ p, q ≤ r → ∃ s ≤ q, (rec (ρ,v.2) (pair_left A h)).member s
    subRL := fun p => ∀ ρ r, ∀ h : (ρ,r) ∈ A.children v.2,
        ∀ q ≤ p, q ≤ r → ∃ s ≤ q, (rec (ρ,v.1) (pair_right_swapped A h)).member s }

private def atomic (v : N × N) : AtomicData P :=
  (pairWF A).fix (atomicStep A) v

private theorem atomic_eq (v : N × N) :
    atomic A v = atomicStep A v (fun w _ => atomic A w) :=
  WellFounded.fix_eq _ _ v

def ForcesMem (p : P) (τ σ : N) : Prop := (atomic A (τ,σ)).member p

def ForcesSub (p : P) (τ σ : N) : Prop := (atomic A (τ,σ)).subLR p

def ForcesEq (p : P) (τ σ : N) : Prop := (atomic A (τ,σ)).equal p

/-- Source (22.2), with its full dense-below condition. -/
theorem forcesMem_iff (p : P) (τ σ : N) :
    ForcesMem A p τ σ ↔ ∀ t ≤ p, ∃ q ≤ t, ∃ ρ r,
      (ρ,r) ∈ A.children σ ∧ q ≤ r ∧ ForcesEq A q τ ρ := by
  unfold ForcesMem
  rw [atomic_eq]
  constructor
  · intro h t ht
    obtain ⟨q,hq,ρ,r,hρ,hr,he⟩ := h t ht
    exact ⟨q,hq,ρ,r,hρ,hr,he⟩
  · intro h t ht
    obtain ⟨q,hq,ρ,r,hρ,hr,he⟩ := h t ht
    exact ⟨q,hq,ρ,r,hρ,hr,he⟩

/-- Source (22.3), with both strength inequalities and actual direct children. -/
theorem forcesSub_iff (p : P) (τ σ : N) :
    ForcesSub A p τ σ ↔ ∀ ρ r, (ρ,r) ∈ A.children τ →
      ∀ q ≤ p, q ≤ r → ∃ s ≤ q, ForcesMem A s ρ σ := by
  unfold ForcesSub
  rw [atomic_eq]
  rfl

private theorem subRL_eq (p : P) (τ σ : N) :
    (atomic A (τ,σ)).subRL p ↔ ForcesSub A p σ τ := by
  rw [forcesSub_iff,atomic_eq]
  rfl

theorem forcesEq_iff (p : P) (τ σ : N) :
    ForcesEq A p τ σ ↔ ForcesSub A p τ σ ∧ ForcesSub A p σ τ := by
  unfold ForcesEq AtomicData.equal ForcesSub
  exact and_congr_right fun _ => subRL_eq A p τ σ

theorem mem_stronger {p q : P} {τ σ : N} (hqp : q ≤ p)
    (h : ForcesMem A p τ σ) : ForcesMem A q τ σ := by
  rw [forcesMem_iff] at h ⊢
  exact fun t ht => h t (ht.trans hqp)

theorem sub_stronger {p q : P} {τ σ : N} (hqp : q ≤ p)
    (h : ForcesSub A p τ σ) : ForcesSub A q τ σ := by
  rw [forcesSub_iff] at h ⊢
  exact fun ρ r hρ t ht hr => h ρ r hρ t (ht.trans hqp) hr

theorem eq_stronger {p q : P} {τ σ : N} (hqp : q ≤ p)
    (h : ForcesEq A p τ σ) : ForcesEq A q τ σ := by
  rw [forcesEq_iff] at h ⊢
  exact ⟨sub_stronger A hqp h.1,sub_stronger A hqp h.2⟩

/-- Dense means every condition has a stronger member of D. -/
def Dense (D : Set P) : Prop := ∀ q : P, ∃ r ∈ D, r ≤ q

def DenseBelow (p : P) (D : Set P) : Prop :=
  ∀ q ≤ p, ∃ r ∈ D, r ≤ q

def Incompatible (p : P) : Set P := {q | ¬ ∃ r, r ≤ q ∧ r ≤ p}

structure IsFilter (G : Set P) : Prop where
  nonempty : G.Nonempty
  weakClosed : ∀ ⦃p q⦄, q ∈ G → q ≤ p → p ∈ G
  directed : ∀ ⦃p q⦄, p ∈ G → q ∈ G → ∃ r ∈ G, r ≤ p ∧ r ≤ q

def Generic (𝒟 : Set (Set P)) (G : Set P) : Prop :=
  IsFilter G ∧ ∀ D ∈ 𝒟, Dense D → ∃ p ∈ G, p ∈ D

/-- Relative density is realized as an actual globally dense set by adjoining
conditions incompatible with the fixed lower cone. -/
theorem local_to_global_dense {D : Set P} {p : P} (h : DenseBelow p D) :
    Dense (D ∪ Incompatible p) := by
  intro q
  by_cases hcompat : ∃ r, r ≤ q ∧ r ≤ p
  · obtain ⟨r,hrq,hrp⟩ := hcompat
    obtain ⟨s,hs,hsr⟩ := h r hrp
    exact ⟨s,Or.inl hs,hsr.trans hrq⟩
  · exact ⟨q,Or.inr hcompat,le_rfl⟩

theorem local_meet {𝒟 : Set (Set P)} {G : Set P}
    (hG : Generic 𝒟 G) (hclose : ∀ p D, D ∈ 𝒟 → D ∪ Incompatible p ∈ 𝒟)
    {p : P} (hp : p ∈ G) {D : Set P} (hD : D ∈ 𝒟) (hd : DenseBelow p D) :
    ∃ q ∈ G, q ∈ D := by
  obtain ⟨q,hq,hqd⟩ := hG.2 _ (hclose p D hD) (local_to_global_dense hd)
  rcases hqd with hd | hinc
  · exact ⟨q,hq,hd⟩
  · obtain ⟨r,_,hrq,hrp⟩ := hG.1.directed hq hp
    exact False.elim (hinc ⟨r,hrq,hrp⟩)

/-- The actual witness set used by membership forcing. -/
def MemWitness (p : P) (τ σ : N) : Set P :=
  {q | q ≤ p ∧ ∃ ρ r, (ρ,r) ∈ A.children σ ∧ q ≤ r ∧ ForcesEq A q τ ρ}

/-- The actual forcing-membership set restricted to one lower cone. -/
def BelowMember (p : P) (τ σ : N) : Set P :=
  {q | q ≤ p ∧ ForcesMem A q τ σ}

/-- A condition either forces subset, or makes a specified child of τ
present and prevents every stronger condition from forcing its membership σ. -/
def SubDecision (τ σ : N) : Set P :=
  {p | ForcesSub A p τ σ ∨ ∃ ρ r, (ρ,r) ∈ A.children τ ∧ p ≤ r ∧
    ∀ s ≤ p, ¬ ForcesMem A s ρ σ}

/-- Explicit old-family closure facts for this external proof. No semantic
truth conclusion is assumed, and the required sets' density is proved. -/
structure OldAtomicRequirements (𝒟 : Set (Set P)) : Prop where
  localClosure : ∀ p D, D ∈ 𝒟 → D ∪ Incompatible p ∈ 𝒟
  memWitness : ∀ p τ σ, MemWitness A p τ σ ∈ 𝒟
  belowMember : ∀ p τ σ, BelowMember A p τ σ ∈ 𝒟
  subDecision : ∀ τ σ, SubDecision A τ σ ∈ 𝒟

theorem memWitness_dense {p : P} {τ σ : N} (h : ForcesMem A p τ σ) :
    DenseBelow p (MemWitness A p τ σ) := by
  intro t ht
  obtain ⟨q,hqt,ρ,r,hρ,hqr,he⟩ := (forcesMem_iff A p τ σ).mp h t ht
  exact ⟨q,⟨hqt.trans ht,ρ,r,hρ,hqr,he⟩,hqt⟩

theorem belowMember_dense {p r q : P} {τ σ ρ : N}
    (h : ForcesSub A p τ σ) (hρ : (ρ,r) ∈ A.children τ)
    (hqp : q ≤ p) (hqr : q ≤ r) : DenseBelow q (BelowMember A q ρ σ) := by
  intro t ht
  obtain ⟨s,hst,hs⟩ := (forcesSub_iff A p τ σ).mp h ρ r hρ t (ht.trans hqp) (ht.trans hqr)
  exact ⟨s,⟨hst.trans ht,hs⟩,hst⟩

theorem subDecision_dense (τ σ : N) : Dense (SubDecision A τ σ) := by
  classical
  intro q
  by_cases h : ForcesSub A q τ σ
  · exact ⟨q,Or.inl h,le_rfl⟩
  · rw [forcesSub_iff] at h
    push Not at h
    obtain ⟨ρ,r,hρ,p,hpq,hpr,hno⟩ := h
    exact ⟨p,Or.inr ⟨ρ,r,hρ,hpr,hno⟩,hpq⟩

private theorem membership_truth_of_children {𝒟 : Set (Set P)} {G : Set P}
    (hG : Generic 𝒟 G) (hOld : OldAtomicRequirements A 𝒟)
    (τ σ : N)
    (ih : ∀ ρ r, (ρ,r) ∈ A.children σ →
      (value A G τ = value A G ρ ↔ ∃ p ∈ G, ForcesEq A p τ ρ)) :
    value A G τ ∈ value A G σ ↔ ∃ p ∈ G, ForcesMem A p τ σ := by
  constructor
  · intro hm
    obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value A G σ _).mp hm
    obtain ⟨q,hq,hqe⟩ := (ih ρ r hρ).mp he.symm
    obtain ⟨p,hp,hpq,hpr⟩ := hG.1.directed hq hr
    refine ⟨p,hp,(forcesMem_iff A p τ σ).mpr ?_⟩
    intro t ht
    exact ⟨t,le_rfl,ρ,r,hρ,ht.trans hpr,eq_stronger A (ht.trans hpq) hqe⟩
  · rintro ⟨p,hp,hmem⟩
    obtain ⟨q,hq,_,ρ,r,hρ,hqr,he⟩ := local_meet hG hOld.localClosure hp
      (hOld.memWitness p τ σ) (memWitness_dense A hmem)
    have hr : r ∈ G := hG.1.weakClosed hq hqr
    have he' : value A G τ = value A G ρ := (ih ρ r hρ).mpr ⟨q,hq,he⟩
    exact (mem_value A G σ _).mpr ⟨ρ,r,hρ,hr,he'.symm⟩

private theorem subset_truth_of_children {𝒟 : Set (Set P)} {G : Set P}
    (hG : Generic 𝒟 G) (hOld : OldAtomicRequirements A 𝒟)
    (τ σ : N)
    (ih : ∀ ρ r, (ρ,r) ∈ A.children τ →
      (value A G ρ ∈ value A G σ ↔ ∃ p ∈ G, ForcesMem A p ρ σ)) :
    value A G τ ⊆ value A G σ ↔ ∃ p ∈ G, ForcesSub A p τ σ := by
  constructor
  · intro hsub
    obtain ⟨p,hp,hD⟩ := hG.2 (SubDecision A τ σ) (hOld.subDecision τ σ) (subDecision_dense A τ σ)
    rcases hD with hyes | ⟨ρ,r,hρ,hpr,hno⟩
    · exact ⟨p,hp,hyes⟩
    · have hr : r ∈ G := hG.1.weakClosed hp hpr
      have hm : value A G ρ ∈ value A G τ := (mem_value A G τ _).mpr ⟨ρ,r,hρ,hr,rfl⟩
      obtain ⟨q,hq,hqm⟩ := (ih ρ r hρ).mp (hsub hm)
      obtain ⟨s,_,hsp,hsq⟩ := hG.1.directed hp hq
      exact False.elim (hno s hsp (mem_stronger A hsq hqm))
  · rintro ⟨p,hp,hsub⟩ x hx
    obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value A G τ x).mp hx
    obtain ⟨q,hq,hqp,hqr⟩ := hG.1.directed hp hr
    obtain ⟨s,hs,_,hsm⟩ := local_meet hG hOld.localClosure hq
      (hOld.belowMember q ρ σ) (belowMember_dense A hsub hρ hqp hqr)
    have hm := (ih ρ r hρ).mpr ⟨s,hs,hsm⟩
    exact he ▸ hm

private theorem equality_truth_of_subsets {G : Set P} (hG : IsFilter G) (τ σ : N)
    (h₁ : value A G τ ⊆ value A G σ ↔ ∃ p ∈ G, ForcesSub A p τ σ)
    (h₂ : value A G σ ⊆ value A G τ ↔ ∃ p ∈ G, ForcesSub A p σ τ) :
    value A G τ = value A G σ ↔ ∃ p ∈ G, ForcesEq A p τ σ := by
  constructor
  · intro he
    obtain ⟨p,hp,hp'⟩ := h₁.mp (by rw [he])
    obtain ⟨q,hq,hq'⟩ := h₂.mp (by rw [he])
    obtain ⟨r,hr,hrp,hrq⟩ := hG.directed hp hq
    exact ⟨r,hr,(forcesEq_iff A r τ σ).mpr ⟨sub_stronger A hrp hp',sub_stronger A hrq hq'⟩⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨hsub,hsup⟩ := (forcesEq_iff A p τ σ).mp he
    have hsub' := h₁.mpr ⟨p,hp,hsub⟩
    have hsup' := h₂.mpr ⟨p,hp,hsup⟩
    exact ZFSet.ext fun x => ⟨fun h => hsub' h, fun h => hsup' h⟩

private def TruthAt (G : Set P) (τ σ : N) : Prop :=
  (value A G τ ∈ value A G σ ↔ ∃ p ∈ G, ForcesMem A p τ σ) ∧
  (value A G τ ⊆ value A G σ ↔ ∃ p ∈ G, ForcesSub A p τ σ) ∧
  (value A G τ = value A G σ ↔ ∃ p ∈ G, ForcesEq A p τ σ)

/-- Math Workspace anchor: h-29d14ebc01852606

Atomic truth, simultaneously proved by well-founded induction on the
sorted ranks of the pair. Actual ZFSet membership, inclusion and equality
are all equivalent to a condition in the actual generic filter forcing them
by the recursively defined dense relations. -/
theorem atomic_truth (𝒟 : Set (Set P)) (G : Set P)
    (hG : Generic 𝒟 G) (hOld : OldAtomicRequirements A 𝒟) (τ σ : N) :
    (value A G τ ∈ value A G σ ↔ ∃ p ∈ G, ForcesMem A p τ σ) ∧
    (value A G τ ⊆ value A G σ ↔ ∃ p ∈ G, ForcesSub A p τ σ) ∧
    (value A G τ = value A G σ ↔ ∃ p ∈ G, ForcesEq A p τ σ) := by
  change TruthAt A G τ σ
  exact (pairWF A).induction (τ,σ) (C := fun v => TruthAt A G v.1 v.2) (by
    intro v ih
    obtain ⟨τ,σ⟩ := v
    have hm := membership_truth_of_children A hG hOld τ σ
      (fun ρ r h => (ih (τ,ρ) (pair_right A h)).2.2)
    have hs := subset_truth_of_children A hG hOld τ σ
      (fun ρ r h => (ih (ρ,σ) (pair_left A h)).1)
    have hs' := subset_truth_of_children A hG hOld σ τ
      (fun ρ r h => (ih (ρ,τ) (pair_right_swapped A h)).1)
    exact ⟨hm,hs,equality_truth_of_subsets A hG.1 τ σ hs hs'⟩)

end MathLibrary.Logic.AtomicForcingTruth
