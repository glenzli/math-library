import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Combinatorics.Colex

namespace MathLibrary.Logic.RankExamples

open ZFSet Ordinal Order Cardinal
open scoped BigOperators Classical
universe u

/-- Math Workspace anchor: h-9e85c038986335c2

 The exact union-rank supremum identity, then its sharp successor
and nonzero limit cases. The standard rank inequalities are Mathlib's. -/
theorem union_rank_example (x : ZFSet.{u}) :
    (⋃₀ x).rank = ⨆ y : x, (y.1).rank ∧
    (∀ β : Ordinal.{u}, x.rank = succ β → (⋃₀ x).rank = β) ∧
    (IsSuccLimit x.rank → (⋃₀ x).rank = x.rank) := by
  have he : (⋃₀ x).rank = ⨆ y : x, y.1.rank := by
    apply le_antisymm
    · apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨y,hy,hz⟩ := ZFSet.mem_sUnion.mp hz
      exact (ZFSet.rank_lt_of_mem hz).trans_le (Ordinal.le_iSup (fun y : x => y.1.rank) ⟨y,hy⟩)
    · apply Ordinal.iSup_le
      intro y
      apply ZFSet.rank_mono
      intro z hz
      exact ZFSet.mem_sUnion.mpr ⟨y.1,y.2,hz⟩
  refine ⟨he,?_,?_⟩
  · intro β hβ
    rw [he]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro y
      have hy := ZFSet.rank_lt_of_mem y.2
      rw [hβ] at hy
      exact Order.lt_succ_iff.mp hy
    · have hl : β < x.rank := hβ.symm ▸ Order.lt_succ β
      obtain ⟨y,hy,hyr⟩ := ZFSet.lt_rank_iff.mp hl
      exact hyr.trans (Ordinal.le_iSup (fun y : x => y.1.rank) ⟨y,hy⟩)
  · intro h
    apply le_antisymm (ZFSet.rank_sUnion_le x)
    by_contra hn
    exact (not_lt_of_ge (ZFSet.le_succ_rank_sUnion x)) (h.succ_lt (lt_of_not_ge hn))

/-- Actual hereditary finite sets, not a separate inductive multiset surrogate. -/
abbrev HF := ↥(vonNeumann (ω : Ordinal.{u}))

theorem finite_level (n : ℕ) : Finite (vonNeumann (n : Ordinal.{u})) := by
  rw [← Cardinal.lt_aleph0_iff_finite,ZFSet.cardinalMk_coe_sort,ZFSet.card_vonNeumann,
    Cardinal.preBeth_nat,Cardinal.lift_natCast]
  exact Cardinal.natCast_lt_aleph0

theorem hf_member_finite (x : HF.{u}) : Finite x.1 := by
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (mem_vonNeumann.mp x.2)
  letI : Finite (vonNeumann (n : Ordinal.{u})) := finite_level n
  have hs : x.1 ⊆ vonNeumann (n : Ordinal.{u}) :=
    ZFSet.subset_vonNeumann.mpr (le_of_eq hn)
  exact Finite.of_injective (fun y : x.1 => (⟨y.1,hs y.2⟩ : vonNeumann (n : Ordinal.{u})))
    (fun _ _ h => Subtype.ext (congrArg (fun z : vonNeumann (n : Ordinal.{u}) => z.1) h))

def hfChild (x : HF.{u}) (y : x.1) : HF.{u} :=
  ⟨y.1,(ZFSet.isTransitive_vonNeumann ω).mem_trans y.2 x.2⟩

@[implicit_reducible] noncomputable def memberFintype (x : HF.{u}) : Fintype x.1 :=
  @Fintype.ofFinite _ (hf_member_finite x)

/-- The actual Ackermann binary code, defined by well-founded rank recursion
on true finite member sets. No arbitrary countable union lemma is used. -/
noncomputable def ackermannCode (x : HF.{u}) : ℕ :=
  letI := memberFintype x
  ∑ y : x.1, 2^(ackermannCode (hfChild x y))
termination_by x.1.rank
decreasing_by exact ZFSet.rank_lt_of_mem y.2

theorem ackermann_equation (x : HF.{u}) :
    letI := memberFintype x
    ackermannCode x = ∑ y : x.1, 2^(ackermannCode (hfChild x y)) := by
  rw [ackermannCode]

theorem hfChild_injective (x : HF.{u}) : Function.Injective (hfChild x) := by
  intro y z h
  exact Subtype.ext (congrArg (fun z : HF.{u} => z.1) h)

theorem ackermann_injective : Function.Injective (ackermannCode : HF.{u} → ℕ) := by
  have main (r : Ordinal.{u}) :
      ∀ x y : HF.{u}, x.1.rank ≤ r → y.1.rank ≤ r →
      ackermannCode x = ackermannCode y → x = y := by
    induction r using Ordinal.lt_wf.induction with
    | h r ih =>
      intro x y hx hy he
      letI := memberFintype x
      letI := memberFintype y
      have hsmall (a : x.1) (b : y.1) :
          (hfChild x a).1.rank < r ∧ (hfChild y b).1.rank < r :=
        ⟨(ZFSet.rank_lt_of_mem a.2).trans_le hx,(ZFSet.rank_lt_of_mem b.2).trans_le hy⟩
      have hinj (z : HF.{u}) (hz : z.1.rank ≤ r) :
          Function.Injective (fun a : z.1 => ackermannCode (hfChild z a)) := by
        intro a b hab
        have ha : (hfChild z a).1.rank < r := (ZFSet.rank_lt_of_mem a.2).trans_le hz
        have hb : (hfChild z b).1.rank < r := (ZFSet.rank_lt_of_mem b.2).trans_le hz
        have hm := max_lt ha hb
        exact hfChild_injective z (ih _ hm _ _ (le_max_left _ _) (le_max_right _ _) hab)
      let sx : Finset ℕ := Finset.univ.image (fun a : x.1 => ackermannCode (hfChild x a))
      let sy : Finset ℕ := Finset.univ.image (fun b : y.1 => ackermannCode (hfChild y b))
      have hsx : (∑ n ∈ sx, 2^n) = ackermannCode x := by
        rw [ackermann_equation x]
        exact Finset.sum_image (fun a _ b _ h => hinj x hx h)
      have hsy : (∑ n ∈ sy, 2^n) = ackermannCode y := by
        rw [ackermann_equation y]
        exact Finset.sum_image (fun a _ b _ h => hinj y hy h)
      have hs : sx = sy :=
        Finset.equivBitIndices.symm.injective (hsx.trans (he.trans hsy.symm))
      apply Subtype.ext
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        let a : x.1 := ⟨z,hz⟩
        have hmem : ackermannCode (hfChild x a) ∈ sx :=
          Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
        rw [hs] at hmem
        obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hmem
        obtain ⟨ha',hb'⟩ := hsmall a b
        have hab := ih _ (max_lt ha' hb') _ _ (le_max_left _ _) (le_max_right _ _) hb.symm
        have hz' : z = b.1 := congrArg Subtype.val hab
        exact hz'.symm ▸ b.2
      · intro hz
        let b : y.1 := ⟨z,hz⟩
        have hmem : ackermannCode (hfChild y b) ∈ sy :=
          Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
        rw [← hs] at hmem
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hmem
        obtain ⟨ha',hb'⟩ := hsmall a b
        have hab := ih _ (max_lt ha' hb') _ _ (le_max_left _ _) (le_max_right _ _) ha
        have hz' : a.1 = z := congrArg Subtype.val hab
        exact hz' ▸ a.2
  intro x y he
  exact main (max x.1.rank y.1.rank) x y (le_max_left _ _) (le_max_right _ _) he

/-- Actual finite ordinal inclusion into the hereditary finite sets. -/
noncomputable def ordinalIntoHF (n : ℕ) : HF.{u} :=
  ⟨(n : Ordinal.{u}).toZFSet,mem_vonNeumann.mpr (by rw [Ordinal.rank_toZFSet]; exact Ordinal.natCast_lt_omega0 n)⟩

theorem ordinalIntoHF_injective : Function.Injective (ordinalIntoHF : ℕ → HF.{u}) := by
  intro n m h
  exact Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h))

/-- Math Workspace anchor: h-7b4397086e555c1e

 Explicit binary code gives an injection into naturals; the actual finite
ordinals are the reverse injection. Cantor–Bernstein gives countably infinite
Vω without the countable-union-of-finite-sets theorem. -/
theorem ackermann_countability_example :
    (∀ x : HF.{u}, Finite x.1) ∧
    (∀ x : HF.{u}, letI := memberFintype x
      ackermannCode x = ∑ y : x.1, 2^(ackermannCode (hfChild x y))) ∧
    Function.Injective (ackermannCode : HF.{u} → ℕ) ∧
    Function.Injective (ordinalIntoHF : ℕ → HF.{u}) ∧
    Nonempty (HF.{u} ≃ ℕ) := by
  exact ⟨hf_member_finite,ackermann_equation,ackermann_injective,ordinalIntoHF_injective,
    Function.Embedding.antisymm ⟨ackermannCode,ackermann_injective⟩
      ⟨ordinalIntoHF,ordinalIntoHF_injective⟩⟩

/-- Actual ordinal supremum of a set of ordinals, represented by their ranks. -/
noncomputable def ordinalSup (A : ZFSet.{u}) : Ordinal.{u} := ⨆ a : A, a.1.rank

theorem rank_eq_sup_succ (A : ZFSet.{u}) : A.rank = ⨆ a : A, succ a.1.rank := by
  apply le_antisymm
  · apply ZFSet.rank_le_iff.mpr
    intro a ha
    exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun a : A => succ a.1.rank) ⟨a,ha⟩)
  · apply Ordinal.iSup_le
    intro a
    exact Order.succ_le_of_lt (ZFSet.rank_lt_of_mem a.2)

/-- Math Workspace anchor: h-07fdc65fdc53a26d

 Both possible supremum cases and the empty case. No set of all ordinals:
its supposed ordinal upper bound is exceeded by its own successor. -/
theorem ordinal_sup_rank_example :
    (∀ A : ZFSet.{u}, (∀ a ∈ A, a.IsOrdinal) →
      (∀ a ∈ A, a.rank.toZFSet = a) ∧ (A.rank = ⨆ a : A, succ a.1.rank) ∧
      (∀ o : Ordinal.{u}, o.toZFSet ∈ A → (∀ a ∈ A, a.rank ≤ o) →
        ordinalSup A = o ∧ A.rank = succ o) ∧
      ((∀ a ∈ A, ∃ b ∈ A, a.rank < b.rank) → A.rank = ordinalSup A)) ∧
    ordinalSup (∅ : ZFSet.{u}) = 0 ∧ (∅ : ZFSet.{u}).rank = 0 ∧
    ¬ ∃ A : ZFSet.{u}, ∀ o : Ordinal.{u}, o.toZFSet ∈ A := by
  refine ⟨?_,?_,ZFSet.rank_empty,?_⟩
  · intro A hA
    refine ⟨fun a ha => (hA a ha).toZFSet_rank_eq,rank_eq_sup_succ A,?_,?_⟩
    · intro o ho hmax
      constructor
      · apply le_antisymm
        · exact Ordinal.iSup_le (fun a => hmax a.1 a.2)
        · have h := Ordinal.le_iSup (fun a : A => a.1.rank) ⟨o.toZFSet,ho⟩
          simpa [ordinalSup,Ordinal.rank_toZFSet] using h
      · rw [rank_eq_sup_succ]
        apply le_antisymm
        · exact Ordinal.iSup_le (fun a => Order.succ_le_succ (hmax a.1 a.2))
        · have h := Ordinal.le_iSup (fun a : A => succ a.1.rank) ⟨o.toZFSet,ho⟩
          simpa [Ordinal.rank_toZFSet] using h
    · intro hnomax
      rw [rank_eq_sup_succ]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro a
        obtain ⟨b,hb,hab⟩ := hnomax a.1 a.2
        exact (Order.succ_le_of_lt hab).trans (Ordinal.le_iSup (fun a : A => a.1.rank) ⟨b,hb⟩)
      · apply Ordinal.iSup_le
        intro a
        exact (Order.le_succ _).trans (Ordinal.le_iSup (fun a : A => succ a.1.rank) a)
  · apply le_antisymm
    · apply Ordinal.iSup_le
      intro a
      exact (ZFSet.notMem_empty _ a.2).elim
    · exact zero_le _
  · rintro ⟨A,hA⟩
    have h := Ordinal.le_iSup (fun a : A => a.1.rank) ⟨(succ (ordinalSup A)).toZFSet,hA _⟩
    rw [Ordinal.rank_toZFSet] at h
    exact (not_le_of_gt (Order.lt_succ _)) h

end MathLibrary.Logic.RankExamples

#print axioms MathLibrary.Logic.RankExamples.union_rank_example
#print axioms MathLibrary.Logic.RankExamples.ackermann_countability_example
#print axioms MathLibrary.Logic.RankExamples.ordinal_sup_rank_example
