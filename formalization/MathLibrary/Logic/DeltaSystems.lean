import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Zorn

namespace MathLibrary.Logic.DeltaSystems

open Set
universe u v
variable {α : Type u} {ι : Type v}

private theorem countable_of_fibres {β : Type*} (A : Set ι) (f : ι → β)
    (hr : (f '' A).Countable) (hf : ∀ y, {i ∈ A | f i = y}.Countable) : A.Countable := by
  have h : (⋃ y ∈ f '' A, {i ∈ A | f i = y}).Countable :=
    hr.biUnion fun y _ => hf y
  apply h.mono
  intro i hi
  exact Set.mem_iUnion.mpr ⟨f i, Set.mem_iUnion.mpr ⟨⟨i, hi, rfl⟩, hi, rfl⟩⟩

private theorem uncountable_fibre {β : Type*} (A : Set ι) (f : ι → β)
    (hA : ¬ A.Countable) (hr : (f '' A).Countable) :
    ∃ y, ¬ {i ∈ A | f i = y}.Countable := by
  by_contra! h
  exact hA (countable_of_fibres A f hr h)

section Finsets
variable [DecidableEq α]

omit [DecidableEq α] in
private theorem disjoint_subfamily (A : Set ι) (f : ι → Finset α)
    (hA : ¬ A.Countable) (hsmall : ∀ x : α, {i ∈ A | x ∈ f i}.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ B.Pairwise (fun i j => Disjoint (f i) (f j)) := by
  let S : Set (Set ι) := {B | B ⊆ A ∧ B.Pairwise (fun i j => Disjoint (f i) (f j))}
  obtain ⟨B, hB⟩ := zorn_subset S (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨D, hD, hi⟩ := Set.mem_sUnion.mp hi
      exact (hc hD).1 hi
    · intro i hi j hj hij
      obtain ⟨D, hD, hi⟩ := Set.mem_sUnion.mp hi
      obtain ⟨E, hE, hj⟩ := Set.mem_sUnion.mp hj
      rcases hchain.total hD hE with h | h
      · exact (hc hE).2 (h hi) hj hij
      · exact (hc hD).2 hi (h hj) hij
    · intro D hD i hi
      exact Set.mem_sUnion.mpr ⟨D, hD, hi⟩)
  have hBA : B ⊆ A := hB.1.1
  have hpair : B.Pairwise (fun i j => Disjoint (f i) (f j)) := hB.1.2
  refine ⟨B, hBA, ?_, hpair⟩
  intro hBc
  let U : Set α := ⋃ i ∈ B, (f i : Set α)
  have hUc : U.Countable := hBc.biUnion fun i _ => (f i).countable_toSet
  let bad : Set ι := B ∪ ⋃ x ∈ U, {i ∈ A | x ∈ f i}
  have hbad : bad.Countable := hBc.union (hUc.biUnion fun x _ => hsmall x)
  have hnot : ¬ A ⊆ bad := fun h => hA (hbad.mono h)
  obtain ⟨i, hiA, hibad⟩ := Set.not_subset.mp hnot
  have hiB : i ∉ B := fun h => hibad (Or.inl h)
  have hdisj : ∀ j ∈ B, Disjoint (f i) (f j) := by
    intro j hj
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    apply hibad
    right
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr
      ⟨Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hxj⟩⟩, hiA, hxi⟩⟩
  have hnew : insert i B ∈ S := by
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · exact hiA
      · exact hBA hj
    · intro j hj k hk hjk
      rcases Set.mem_insert_iff.mp hj with rfl | hjB
      · rcases Set.mem_insert_iff.mp hk with h | hk
        · exact False.elim (hjk h.symm)
        · exact hdisj k hk
      · rcases Set.mem_insert_iff.mp hk with rfl | hk
        · exact (hdisj j hjB).symm
        · exact hpair hjB hk hjk
  exact hiB (hB.2 hnew (fun _ h => Or.inr h) (Or.inl rfl))

private theorem delta_fixed (n : ℕ) (A : Set ι) (f : ι → Finset α)
    (hA : ¬ A.Countable) (hinj : Set.InjOn f A) (hsize : ∀ i ∈ A, (f i).card = n) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∃ R : Finset α,
      B.Pairwise (fun i j => f i ∩ f j = R) := by
  induction n generalizing A f with
  | zero =>
    have hs : A.Subsingleton := by
      intro i hi j hj
      apply hinj hi hj
      rw [Finset.card_eq_zero.mp (hsize i hi), Finset.card_eq_zero.mp (hsize j hj)]
    exact False.elim (hA hs.countable)
  | succ n ih =>
    by_cases hlarge : ∃ x, ¬ {i ∈ A | x ∈ f i}.Countable
    · obtain ⟨x, hx⟩ := hlarge
      let C := {i ∈ A | x ∈ f i}
      let g : ι → Finset α := fun i => (f i).erase x
      have hg : Set.InjOn g C := by
        intro i hi j hj heq
        apply hinj hi.1 hj.1
        change (f i).erase x = (f j).erase x at heq
        rw [← Finset.insert_erase hi.2, ← Finset.insert_erase hj.2, heq]
      have hgsize : ∀ i ∈ C, (g i).card = n := by
        intro i hi
        rw [Finset.card_erase_of_mem hi.2, hsize i hi.1]
        simp
      obtain ⟨B, hBC, hB, R, hR⟩ := ih C g hx hg hgsize
      refine ⟨B, fun i hi => (hBC hi).1, hB, insert x R, ?_⟩
      intro i hi j hj hij
      have hi' := (hBC hi).2
      have hj' := (hBC hj).2
      have he := hR hi hj hij
      ext y
      by_cases hy : y = x
      · subst y
        simp [hi', hj']
      · have hye : y ∈ (f i).erase x ∩ (f j).erase x ↔ y ∈ R := by
          change y ∈ g i ∩ g j ↔ y ∈ R
          rw [he]
        simpa [Finset.mem_erase, hy] using hye
    · have hs : ∀ x : α, {i ∈ A | x ∈ f i}.Countable := by push Not at hlarge; exact hlarge
      obtain ⟨B, hBA, hB, hpair⟩ := disjoint_subfamily A f hA hs
      exact ⟨B, hBA, hB, ∅, fun i hi j hj hij => Finset.disjoint_iff_inter_eq_empty.mp (hpair hi hj hij)⟩

/-- Uncountable indexed families of distinct finite sets contain a Δ-system. -/
private theorem delta_indexed (A : Set ι) (f : ι → Finset α)
    (hA : ¬ A.Countable) (hinj : Set.InjOn f A) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∃ R : Finset α, B.Pairwise (fun i j => f i ∩ f j = R) := by
  obtain ⟨n, hn⟩ := uncountable_fibre A (fun i => (f i).card) hA
    (Set.to_countable _)
  obtain ⟨B, hBC, hB, R, hR⟩ := delta_fixed n {i ∈ A | (f i).card = n} f hn
    (fun _ hi _ hj h => hinj hi.1 hj.1 h) (fun _ hi => hi.2)
  exact ⟨B, fun _ hi => (hBC hi).1, hB, R, hR⟩

/-- Math Workspace anchor: h-19d29cf994ea8842
The uncountable Δ-system lemma for an actual family of distinct finite sets. -/
theorem delta_system (A : Set (Finset α)) (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∃ R : Finset α, B.Pairwise (fun S T => S ∩ T = R) := by
  exact delta_indexed A id hA (fun _ _ _ _ h => h)

end Finsets

/-- A finite Boolean partial function, represented by its finite single-valued graph. -/
def Condition (α : Type*) := {g : Finset (α × Bool) //
  ∀ x b c, (x, b) ∈ g → (x, c) ∈ g → b = c}

/-- Stronger conditions extend the graph of weaker conditions. -/
def Stronger (p q : Condition α) : Prop := q.1 ⊆ p.1

/-- Two conditions are compatible precisely when they have a common extension. -/
def Compatible (p q : Condition α) : Prop := ∃ r : Condition α, Stronger r p ∧ Stronger r q

/-- Countable chain condition in its antichain formulation. -/
def CCC (α : Type*) : Prop :=
  ∀ A : Set (Condition α), A.Pairwise (fun p q => ¬ Compatible p q) → A.Countable

section Conditions
variable [DecidableEq α]

private def support (p : Condition α) : Finset α := p.1.image Prod.fst

private theorem support_mem (p : Condition α) {x : α} {b : Bool}
    (h : (x, b) ∈ p.1) : x ∈ support p := Finset.mem_image.mpr ⟨(x,b), h, rfl⟩

private theorem fibre_countable (A : Set (Condition α)) (S : Finset α) :
    {p ∈ A | support p = S}.Countable := by
  apply Set.countable_of_injective_of_countable_image (f := fun p : Condition α => p.1)
    (fun _ _ _ _ h => Subtype.ext h)
  apply ((S ×ˢ (Finset.univ : Finset Bool)).powerset.countable_toSet).mono
  rintro g ⟨p, hp, rfl⟩
  apply Finset.mem_powerset.mpr
  intro xy hxy
  apply Finset.mem_product.mpr
  exact ⟨hp.2 ▸ support_mem p hxy, Finset.mem_univ _⟩

private theorem uncountable_supports (A : Set (Condition α)) (hA : ¬ A.Countable) :
    ¬ (support '' A).Countable := by
  intro h
  exact hA (countable_of_fibres A support h (fibre_countable A))

private def rootGraph (R : Finset α) (p : Condition α) : Finset (α × Bool) :=
  p.1.filter (fun xy => xy.1 ∈ R)

private theorem rootGraph_countable (A : Set (Condition α)) (R : Finset α) :
    (rootGraph R '' A).Countable := by
  apply ((R ×ˢ (Finset.univ : Finset Bool)).powerset.countable_toSet).mono
  rintro g ⟨p, _, rfl⟩
  apply Finset.mem_powerset.mpr
  intro xy hxy
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hxy).2, Finset.mem_univ _⟩

private theorem compatible_of_agree (p q : Condition α)
    (h : ∀ x b c, (x,b) ∈ p.1 → (x,c) ∈ q.1 → b = c) : Compatible p q := by
  let r : Condition α := ⟨p.1 ∪ q.1, by
    intro x b c hb hc
    rcases Finset.mem_union.mp hb with hb | hb <;> rcases Finset.mem_union.mp hc with hc | hc
    · exact p.2 x b c hb hc
    · exact h x b c hb hc
    · exact (h x c b hc hb).symm
    · exact q.2 x b c hb hc⟩
  exact ⟨r, Finset.subset_union_left, Finset.subset_union_right⟩

/-- An uncountable family of finite Boolean partial functions contains compatible
conditions with distinct supports. The merge is an actual finite partial function. -/
private theorem compatible_pair (A : Set (Condition α)) (hA : ¬ A.Countable) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ Compatible p q := by
  obtain ⟨B, hBA, hB, R, hR⟩ := delta_system (support '' A) (uncountable_supports A hA)
  let C : Set (Condition α) := {p ∈ A | support p ∈ B}
  have hC : ¬ C.Countable := by
    intro hc
    apply hB
    apply (hc.image support).mono
    intro s hs
    obtain ⟨p, hp, he⟩ := hBA hs
    exact ⟨p, (show p ∈ C from ⟨hp, by rw [he]; exact hs⟩), he⟩
  obtain ⟨t, ht⟩ := uncountable_fibre C (rootGraph R) hC (rootGraph_countable C R)
  let D : Set (Condition α) := {p ∈ C | rootGraph R p = t}
  have hDS := uncountable_supports D ht
  have hne : D.Nonempty := by
    by_contra hn
    apply ht
    change D.Countable
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.countable_empty
  obtain ⟨p, hp⟩ := hne
  have hq : ∃ q ∈ D, support p ≠ support q := by
    by_contra! hn
    apply hDS
    apply (Set.countable_singleton (support p)).mono
    rintro s ⟨q, hq, rfl⟩
    exact (hn q hq).symm
  obtain ⟨q, hq, hpq⟩ := hq
  refine ⟨p, hp.1.1, q, hq.1.1, fun h => hpq (congrArg support h), ?_⟩
  apply compatible_of_agree p q
  intro x b c hb hc
  have hroot : x ∈ R := by
    rw [← hR hp.1.2 hq.1.2 hpq]
    exact Finset.mem_inter.mpr ⟨support_mem p hb, support_mem q hc⟩
  have hmem : (x,b) ∈ rootGraph R p := Finset.mem_filter.mpr ⟨hb,hroot⟩
  rw [hp.2, ← hq.2] at hmem
  exact q.2 x b c (Finset.mem_filter.mp hmem).1 hc

/-- Math Workspace anchor: h-f8d0e2c8fa38278b
The countable chain condition for finite binary partial functions on I × ℕ. -/
theorem cohen_ccc (I : Type*) : CCC (I × ℕ) := by
  classical
  intro A hanti
  by_contra hA
  obtain ⟨p, hp, q, hq, hne, hcompat⟩ := compatible_pair A hA
  exact (hanti hp hq hne) hcompat

end Conditions
end MathLibrary.Logic.DeltaSystems
