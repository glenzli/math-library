import MathLibrary.Logic.FullForcingTruth
import Mathlib.Order.Zorn

namespace MathLibrary.Logic.ForcingMaximum

open Set ZFSet Ordinal Order
open MathLibrary.Logic.FiniteLevyReflection (Formula)
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth
universe u
variable {N P : Type u} [Preorder P]
variable (A : Names N P)

/-- Compatibility is the existence of a genuinely common stronger condition. -/
def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

def Antichain (B : Set P) : Prop := B.Pairwise (fun p q => ¬ Compatible p q)

def Predense (p : P) (B : Set P) : Prop := ∀ q ≤ p, ∃ b ∈ B, Compatible q b

def Downward (B : Set P) : Set P := {q | ∃ b ∈ B, q ≤ b}

private theorem compatible_symm {p q : P} (h : Compatible p q) : Compatible q p := by
  obtain ⟨r,hrp,hrq⟩ := h
  exact ⟨r,hrq,hrp⟩

theorem predense_downward_dense {p : P} {B : Set P} (h : Predense p B) :
    DenseBelow p (Downward B) := by
  intro q hq
  obtain ⟨b,hb,r,hrq,hrb⟩ := h q hq
  exact ⟨r,⟨b,hb,hrb⟩,hrq⟩

/-- An actual dense-below witness set admits a predense antichain of its
members by Zorn's lemma. No internal membership of the selected antichain
in an old model is inferred from this external choice. -/
theorem predense_antichain_of_dense {p : P} {W : Set P} (hW : DenseBelow p W) :
    ∃ B ⊆ W, Antichain B ∧ Predense p B := by
  classical
  let S : Set (Set P) := {B | B ⊆ W ∧ Antichain B}
  obtain ⟨B,hB⟩ := zorn_subset S (by
    intro c hc hchain
    refine ⟨⋃₀ c,⟨?_,?_⟩,?_⟩
    · intro b hb
      obtain ⟨E,hE,hbE⟩ := Set.mem_sUnion.mp hb
      exact (hc hE).1 hbE
    · intro b hb d hd hbd
      obtain ⟨E,hE,hbE⟩ := Set.mem_sUnion.mp hb
      obtain ⟨F,hF,hdF⟩ := Set.mem_sUnion.mp hd
      rcases hchain.total hE hF with h | h
      · exact (hc hF).2 (h hbE) hdF hbd
      · exact (hc hE).2 hbE (h hdF) hbd
    · intro E hE b hb
      exact Set.mem_sUnion.mpr ⟨E,hE,hb⟩)
  have hBW : B ⊆ W := hB.1.1
  have hanti : Antichain B := hB.1.2
  refine ⟨B,hBW,hanti,?_⟩
  intro q hq
  by_contra hn
  push Not at hn
  obtain ⟨r,hrW,hrq⟩ := hW q hq
  have hnot (b : P) (hb : b ∈ B) : ¬ Compatible r b := by
    rintro ⟨s,hsr,hsb⟩
    exact hn b hb ⟨s,hsr.trans hrq,hsb⟩
  have hrB : r ∉ B := fun hr => hnot r hr ⟨r,le_rfl,le_rfl⟩
  have hnew : insert r B ∈ S := by
    refine ⟨?_,?_⟩
    · intro b hb
      rcases Set.mem_insert_iff.mp hb with rfl | hb
      · exact hrW
      · exact hBW hb
    · intro b hb d hd hbd
      rcases Set.mem_insert_iff.mp hb with he | hb
      · subst b
        rcases Set.mem_insert_iff.mp hd with he | hd
        · exact False.elim (hbd he.symm)
        · exact hnot d hd
      · rcases Set.mem_insert_iff.mp hd with he | hd
        · subst d
          exact fun h => hnot b hb (compatible_symm h)
        · exact hanti hb hd hbd
  exact hrB (hB.2 hnew (fun _ h => Or.inr h) (Or.inl rfl))

/-- The witnesses on a predense antichain, with each actual witness chosen
from its own stronger condition. -/
structure Branches {n : ℕ} (p : P) (φ : Formula (n+1)) (s : Fin n → N) where
  carrier : Set P
  below : carrier ⊆ Iic p
  anti : Antichain carrier
  predense : Predense p carrier
  witness : carrier → N
  forces : ∀ b : carrier, Forces A φ (Fin.cons (witness b) s) b.1

theorem branches_exist {n : ℕ} (p : P) (φ : Formula (n+1)) (s : Fin n → N)
    (hex : Forces A (.ex φ) s p) : Nonempty (Branches A p φ s) := by
  let W : Set P := {b | b ≤ p ∧ ∃ τ, Forces A φ (Fin.cons τ s) b}
  have hd : DenseBelow p W := by
    intro q hq
    obtain ⟨r,hr,τ,hτ⟩ := hex q hq
    exact ⟨r,⟨hr.trans hq,τ,hτ⟩,hr⟩
  obtain ⟨B,hBW,hanti,hpre⟩ := predense_antichain_of_dense hd
  have hw (b : B) : ∃ τ, Forces A φ (Fin.cons τ s) b.1 := (hBW b.2).2
  exact ⟨⟨B,fun b hb => (hBW hb).1,hanti,hpre,fun b => Classical.choose (hw b),
    fun b => Classical.choose_spec (hw b)⟩⟩

/-- The exact actual mixed name child graph of source (23.4).
Every entry uses a condition simultaneously strengthening the branch
condition and the corresponding child's original condition. -/
def MixedChildren (B : Set P) (f : B → N) : Set (N × P) :=
  {a | ∃ b : B, ∃ r, (a.1,r) ∈ A.children (f b) ∧ a.2 ≤ b.1 ∧ a.2 ≤ r}

/-- If a presentation contains this exact mixed child graph as a name, its
value in any filter meeting an antichain branch is that branch's value. -/
theorem mixed_value (B : Set P) (hB : Antichain B) (f : B → N)
    (τ : N) (hτ : A.children τ = MixedChildren A B f)
    (G : Set P) (hG : IsFilter G) (b : B) (hb : b.1 ∈ G) :
    value A G τ = value A G (f b) := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,q,hρ,hq,he⟩ := (mem_value A G τ x).mp hx
    rw [hτ] at hρ
    obtain ⟨d,r,hρ',hqd,hqr⟩ := hρ
    have hdG : d.1 ∈ G := hG.weakClosed hq hqd
    have hrG : r ∈ G := hG.weakClosed hq hqr
    have hdb : d = b := by
      apply Subtype.ext
      by_contra hne
      obtain ⟨t,_,htd,htb⟩ := hG.directed hdG hb
      exact hB d.2 b.2 hne ⟨t,htd,htb⟩
    subst d
    exact (mem_value A G (f b) x).mpr ⟨ρ,r,hρ',hrG,he⟩
  · intro hx
    obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value A G (f b) x).mp hx
    obtain ⟨q,hq,hqb,hqr⟩ := hG.directed hb hr
    have hmix : (ρ,q) ∈ A.children τ := by
      rw [hτ]
      exact ⟨b,r,hρ,hqb,hqr⟩
    exact (mem_value A G τ x).mpr ⟨ρ,q,hmix,hq,he⟩

/-- Externally adjoin one actual new root to the presented names, with
the mixed child graph. Its rank is greater than every original name rank.
This construction does not claim the new root belonged to the old model. -/
noncomputable def adjoinMix (B : Set P) (f : B → N) : Names (N ⊕ Unit) P where
  children
    | .inl τ => (fun a : N × P => (Sum.inl a.1,a.2)) '' A.children τ
    | .inr _ => (fun a : N × P => (Sum.inl a.1,a.2)) '' MixedChildren A B f
  rank
    | .inl τ => A.rank τ
    | .inr _ => succ (⨆ τ : N, A.rank τ)
  lower := by
    intro τ ρ r h
    cases τ with
    | inl τ =>
      obtain ⟨⟨ρ',r'⟩,hρ',he⟩ := h
      cases he
      exact A.lower τ ρ' r' hρ'
    | inr x =>
      obtain ⟨⟨ρ',r'⟩,_,he⟩ := h
      cases he
      exact (Ordinal.le_iSup A.rank ρ').trans_lt (Order.lt_succ _)

private theorem adjoinMix_old_value (B : Set P) (f : B → N) (G : Set P) (τ : N) :
    value (adjoinMix A B f) G (.inl τ) = value A G τ := by
  induction τ using (InvImage.wf A.rank Ordinal.lt_wf).induction with
  | h τ ih =>
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value (adjoinMix A B f) G (.inl τ) x).mp hx
      obtain ⟨⟨ρ',r'⟩,hρ',hh⟩ := hρ
      cases hh
      exact (mem_value A G τ x).mpr ⟨ρ',r',hρ',hr,(ih ρ' (A.lower τ ρ' r' hρ')).symm.trans he⟩
    · intro hx
      obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value A G τ x).mp hx
      have hρ' : (Sum.inl ρ,r) ∈ (adjoinMix A B f).children (Sum.inl τ) := ⟨(ρ,r),hρ,rfl⟩
      exact (mem_value (adjoinMix A B f) G (.inl τ) x).mpr
        ⟨.inl ρ,r,hρ',hr,(ih ρ (A.lower τ ρ r hρ)).trans he⟩

private theorem adjoinMix_children (B : Set P) (f : B → N) :
    (adjoinMix A B f).children (.inr ()) =
      MixedChildren (adjoinMix A B f) B (fun b => .inl (f b)) := by
  ext a
  rcases a with ⟨ρ,q⟩
  constructor
  · rintro ⟨⟨ρ',q'⟩,hρ,he⟩
    cases he
    obtain ⟨b,r,hρ',hqb,hqr⟩ := hρ
    exact ⟨b,r,⟨(ρ',r),hρ',rfl⟩,hqb,hqr⟩
  · rintro ⟨b,r,hρ,hqb,hqr⟩
    obtain ⟨⟨ρ',r'⟩,hρ',he⟩ := hρ
    cases he
    exact ⟨(ρ',q),⟨b,r',hρ',hqb,hqr⟩,rfl⟩

/-- An actual mixed name can always be constructed in a larger external
presentation; all original name values are unchanged. If the old
presentation contains the same child graph, the previous mixed_value
theorem applies without changing the domain. -/
theorem adjoinMix_value (B : Set P) (hB : Antichain B) (f : B → N)
    (G : Set P) (hG : IsFilter G) (b : B) (hb : b.1 ∈ G) :
    value (adjoinMix A B f) G (.inr ()) = value A G (f b) := by
  exact (mixed_value (adjoinMix A B f) B hB (fun b => .inl (f b))
    (.inr ()) (adjoinMix_children A B f) G hG b hb).trans (adjoinMix_old_value A B f G (f b))

theorem predense_antichain_unique_meet {𝒟 : Set (Set P)} {G : Set P}
    (hG : Generic 𝒟 G) (hOld : OldAtomicRequirements A 𝒟) {p : P} (hp : p ∈ G)
    {B : Set P} (hB : Antichain B) (hpre : Predense p B) (hold : Downward B ∈ 𝒟) :
    ∃! b : B, b.1 ∈ G := by
  obtain ⟨q,hq,b,hb,hqb⟩ := local_meet hG hOld.localClosure hp hold (predense_downward_dense hpre)
  have hbG : b ∈ G := hG.1.weakClosed hq hqb
  refine ⟨⟨b,hb⟩,hbG,?_⟩
  intro d hd
  apply Subtype.ext
  by_contra hne
  obtain ⟨r,_,hrd,hrb⟩ := hG.1.directed hd hbG
  exact hB d.2 hb hne ⟨r,hrd,hrb⟩

omit [Preorder P] in
private theorem truth_cons_congr (G : Set P) {n : ℕ} (φ : Formula (n+1))
    (s : Fin n → N) {τ σ : N} (h : value A G τ = value A G σ) :
    Truth A G φ (Fin.cons τ s) ↔ Truth A G φ (Fin.cons σ s) := by
  unfold Truth
  have hs : (fun i : Fin (n+1) => value A G ((Fin.cons τ s : Fin (n+1) → N) i)) =
      (fun i : Fin (n+1) => value A G ((Fin.cons σ s : Fin (n+1) → N) i)) := by
    funext i
    exact Fin.cases (by simpa using h) (fun j => by simp) i
  rw [hs]

/-- External maximum principle for a given old-available witness antichain.
The local name-closure condition is precisely that the old presentation
contains the graph (23.4), not that the mixed name forces the conclusion. -/
theorem maximum_from_old_branches (𝒟 : Set (Set P))
    (hOld : OldFormulaRequirements A 𝒟) (hcount : 𝒟.Countable)
    {n : ℕ} (p : P) (φ : Formula (n+1)) (s : Fin n → N)
    (B : Branches A p φ s) (hold : Downward B.carrier ∈ 𝒟)
    (hmix : ∃ τ, A.children τ = MixedChildren A B.carrier B.witness) :
    ∃ τ, A.children τ = MixedChildren A B.carrier B.witness ∧ Forces A φ (Fin.cons τ s) p := by
  obtain ⟨τ,hτ⟩ := hmix
  refine ⟨τ,hτ,?_⟩
  apply ((full_truth_and_semantics A 𝒟 hOld).2 hcount φ (Fin.cons τ s) p).mpr
  intro G hG hp
  obtain ⟨b,hb,_⟩ := predense_antichain_unique_meet A hG hOld.atomic hp B.anti B.predense hold
  have hbtruth := (formula_truth A 𝒟 G hG hOld φ (Fin.cons (B.witness b) s)).mpr ⟨b.1,hb,B.forces b⟩
  exact (truth_cons_congr A G φ s (mixed_value A _ B.anti _ τ hτ G hG.1 b hb)).mpr hbtruth

/-- Math Workspace anchor: h-cace622c82f0c807

The maximum principle's external mathematical proof. Actual witnesses
on a predense antichain exist by Zorn; for an old-available such choice
whose mixed graph has a name in the presentation, one single name forces
the formula. The old-family membership and exact mixed-name closure are
explicit, not inferred from arbitrary external choice. -/
theorem maximum_principle (𝒟 : Set (Set P))
    (hOld : OldFormulaRequirements A 𝒟) (hcount : 𝒟.Countable)
    {n : ℕ} (p : P) (φ : Formula (n+1)) (s : Fin n → N) :
    (Forces A (.ex φ) s p → Nonempty (Branches A p φ s)) ∧
    (∀ (B : Set P) (f : B → N), Antichain B → ∀ G, IsFilter G → ∀ b : B, b.1 ∈ G →
      value (adjoinMix A B f) G (.inr ()) = value A G (f b)) ∧
      ∀ B : Branches A p φ s, Downward B.carrier ∈ 𝒟 →
        (∃ τ, A.children τ = MixedChildren A B.carrier B.witness) →
          ∃ τ, A.children τ = MixedChildren A B.carrier B.witness ∧ Forces A φ (Fin.cons τ s) p :=
  ⟨branches_exist A p φ s,fun B f hB G hG b hb => adjoinMix_value A B hB f G hG b hb,
    maximum_from_old_branches A 𝒟 hOld hcount p φ s⟩

end MathLibrary.Logic.ForcingMaximum
