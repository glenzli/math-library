import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Regular
import MathLibrary.Logic.ClubStationary

noncomputable section

namespace MathLibrary.Logic.CountableHullClub

open Set Ordinal Cardinal Order FirstOrder
open MathLibrary.Logic.ClubStationary (Club)
universe u
variable {X : Type (u+1)} [Nonempty X]
variable {L : Language.{u+1,u+1}} [L.Structure X]

abbrev OmegaOne : Ordinal.{u} := (ℵ₁ : Cardinal.{u}).ord
abbrev Index := Iio (OmegaOne.{u})

private theorem omegaOne_limit : IsSuccLimit (OmegaOne.{u}) :=
  Cardinal.isSuccLimit_ord aleph0_lt_aleph_one.le

def zeroIndex : Index.{u} := ⟨0,omegaOne_limit.bot_lt⟩
def nextIndex (a : Index.{u}) : Index.{u} := ⟨Order.succ a.1,omegaOne_limit.succ_lt a.2⟩

/-- The local mathematical content of the source's H-theta surjection
and successor operations. The actual terms in the fixed Skolem extension
must realize the indicated operations. This does not assume the initial
segment or club conclusion, nor identify old omega_1 with ambient omega_1. -/
structure HullContext (L : Language.{u+1,u+1}) (X : Type (u+1)) [Nonempty X] [L.Structure X] where
  params : Set X
  paramsCount : params.Countable
  languageCount : L.card ≤ ℵ₀
  embed : Index.{u} ↪ X
  down : ℕ → (L.sum L.skolem₁).Term Unit
  downCover : ∀ i j : Index.{u}, j.1 < i.1 → ∃ n,
    (down n).realize (fun _ => embed i) = embed j
  next : (L.sum L.skolem₁).Term Unit
  nextRealizes : ∀ i : Index.{u}, next.realize (fun _ => embed i) = embed (nextIndex i)

variable (C : HullContext L X)

abbrev Smaller (a : Index.{u}) := {i : Index.{u} // i.1 < a.1}

/-- Seed contains the entire initial segment, not merely the object a. -/
def seed (a : Index.{u}) : Set X :=
  C.params ∪ C.embed '' {i : Index.{u} | i.1 < a.1}

/-- Actual finitary closure in the standard Skolem expansion; its reduct
is elementary by the imported Mathlib theorem. -/
noncomputable def hull (a : Index.{u}) : (L.sum L.skolem₁).Substructure X :=
  Language.Substructure.closure _ (seed C a)

theorem smaller_countable (a : Index.{u}) :
    ({i : Index.{u} | i.1 < a.1} : Set Index.{u}).Countable := by
  have h : (Iio a.1).Countable := (Cardinal.countable_iff_lt_aleph_one _).mpr (by
    rw [Ordinal.mk_Iio_ordinal,Cardinal.lift_lt_aleph_one]
    exact Cardinal.lt_ord.mp a.2)
  letI : Countable (Iio a.1) := h
  exact Function.Injective.countable (f := fun x : Smaller a => (⟨x.1.1,x.2⟩ : Iio a.1)) (by
    intro i j he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun k : Iio a.1 => k.1) he)

theorem seed_countable (a : Index.{u}) : (seed C a).Countable :=
  C.paramsCount.union ((smaller_countable a).image C.embed)

theorem hull_countable (a : Index.{u}) : Countable (hull C a) := by
  letI : Countable (Σ n, (L.sum L.skolem₁).Functions n) := Cardinal.mk_le_aleph0_iff.mp
    ((Language.card_functions_sum_skolem₁_le (L := L)).trans (max_le le_rfl C.languageCount))
  exact Set.Countable.substructure_closure (L.sum L.skolem₁) (seed_countable C a)

theorem seed_mono {a b : Index.{u}} (hab : a.1 ≤ b.1) : seed C a ⊆ seed C b := by
  intro x hx
  rcases hx with hx|hx
  · exact Or.inl hx
  · obtain ⟨i,hi,rfl⟩ := hx
    exact Or.inr ⟨i,hi.trans_le hab,rfl⟩

theorem hull_mono {a b : Index.{u}} (hab : a.1 ≤ b.1) : hull C a ≤ hull C b :=
  Language.Substructure.closure_mono (seed_mono C hab)

def Seen (a : Index.{u}) : Set Index.{u} :=
  {i | C.embed i ∈ hull C a}

def SeenOrd (a : Index.{u}) : Set Ordinal.{u} := Subtype.val '' Seen C a

theorem seen_down (a i j : Index.{u}) (hi : i ∈ Seen C a) (hji : j.1 < i.1) :
    j ∈ Seen C a := by
  obtain ⟨n,hn⟩ := C.downCover i j hji
  have h := (C.down n).realize_mem (S := hull C a) (fun _ : Unit => C.embed i) (fun _ => hi)
  rw [hn] at h
  exact h

theorem seen_next (a i : Index.{u}) (hi : i ∈ Seen C a) : nextIndex i ∈ Seen C a := by
  have h := C.next.realize_mem (S := hull C a) (fun _ : Unit => C.embed i) (fun _ => hi)
  rw [C.nextRealizes i] at h
  exact h

theorem seen_mono {a b : Index.{u}} (hab : a.1 ≤ b.1) : Seen C a ⊆ Seen C b :=
  fun _ hi => hull_mono C hab hi

theorem seen_countable (a : Index.{u}) : (Seen C a).Countable := by
  have hc : (↑(hull C a) : Set X).Countable := hull_countable C a
  exact hc.preimage C.embed.injective

theorem seenOrd_countable (a : Index.{u}) : (SeenOrd C a).Countable :=
  (seen_countable C a).image Subtype.val

theorem seenOrd_bdd (a : Index.{u}) : BddAbove (SeenOrd C a) :=
  ⟨OmegaOne,fun _ ⟨i,_,he⟩ => he ▸ i.2.le⟩

noncomputable def cut (a : Index.{u}) : Ordinal.{u} := sSup (SeenOrd C a)

theorem cut_lt (a : Index.{u}) : cut C a < OmegaOne := by
  rcases (SeenOrd C a).eq_empty_or_nonempty with he|hne
  · rw [cut,he,csSup_empty]
    exact omegaOne_limit.bot_lt
  · obtain ⟨f,hf⟩ := (seenOrd_countable C a).exists_eq_range hne
    rw [cut,hf]
    change (⨆ n : ℕ, f n) < OmegaOne
    apply Ordinal.iSup_sequence_lt_omega_one
    intro n
    have hn : f n ∈ SeenOrd C a := hf.symm ▸ Set.mem_range_self n
    obtain ⟨i,_,hni⟩ := hn
    exact hni ▸ i.2

noncomputable def cutIndex (a : Index.{u}) : Index.{u} := ⟨cut C a,cut_lt C a⟩

theorem seen_iff (a i : Index.{u}) : i ∈ Seen C a ↔ i.1 < cut C a := by
  constructor
  · intro hi
    have hs : (nextIndex i).1 ∈ SeenOrd C a := ⟨nextIndex i,seen_next C a i hi,rfl⟩
    exact (lt_succ i.1).trans_le (le_csSup (seenOrd_bdd C a) hs)
  · intro hlt
    have hne : (SeenOrd C a).Nonempty := by
      by_contra hn
      rw [cut,Set.not_nonempty_iff_eq_empty.mp hn,csSup_empty] at hlt
      exact (not_lt_of_ge bot_le hlt)
    obtain ⟨x,hx,hix⟩ := (lt_csSup_iff (seenOrd_bdd C a) hne).mp hlt
    obtain ⟨j,hj,rfl⟩ := hx
    exact seen_down C a j i hj hix

theorem inflationary (a : Index.{u}) : a.1 ≤ cut C a := by
  apply le_of_not_gt
  intro h
  let i : Index.{u} := cutIndex C a
  have he : C.embed i ∈ seed C a := Or.inr ⟨i,h,rfl⟩
  have hi : i ∈ Seen C a := Language.Substructure.subset_closure he
  exact (lt_irrefl _ ((seen_iff C a i).mp hi))

/-- At a nonzero limit all smaller ordinals are included in the increasing
seeds; hence the seed is literally the union of those seeds. -/
theorem seed_continuous (a : Index.{u}) (ha : IsSuccLimit a.1) :
    seed C a = ⋃ b : Smaller a, seed C b.1 := by
  ext x
  constructor
  · rintro (hx|hx)
    · exact Set.mem_iUnion.mpr ⟨⟨zeroIndex,ha.bot_lt⟩,Or.inl hx⟩
    · obtain ⟨i,hi,rfl⟩ := hx
      exact Set.mem_iUnion.mpr ⟨⟨nextIndex i,ha.succ_lt hi⟩,Or.inr ⟨i,by change i.1 < Order.succ i.1; exact lt_succ _,rfl⟩⟩
  · intro hx
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
    exact seed_mono C b.2.le hb

/-- Actual continuity of elementary-hull carriers via finitary directed
supremum closure, rather than assuming the ordinal cut is continuous. -/
theorem seen_continuous (a i : Index.{u}) (ha : IsSuccLimit a.1) :
    i ∈ Seen C a ↔ ∃ b : Smaller a, i ∈ Seen C b.1 := by
  letI : Nonempty (Smaller a) := ⟨⟨zeroIndex,ha.bot_lt⟩⟩
  have hd : Directed (· ≤ ·) (fun b : Smaller a => hull C b.1) := by
    intro b c
    rcases le_total b.1.1 c.1.1 with h|h
    · exact ⟨c,hull_mono C h,le_rfl⟩
    · exact ⟨b,le_rfl,hull_mono C h⟩
  change C.embed i ∈ hull C a ↔ _
  rw [hull,seed_continuous C a ha,Language.Substructure.closure_iUnion]
  exact Language.Substructure.mem_iSup_of_directed hd

/-- Actual fixed points of the hull cut, on the true ordinal domain. -/
def Fixed : Set Ordinal.{u} :=
  {a | ∃ i : Index.{u}, i.1 = a ∧ cut C i = a}

private theorem fixed_from_seen_bound (a : Index.{u})
    (h : ∀ i ∈ Seen C a, i.1 < a.1) : cut C a = a.1 := by
  apply le_antisymm _ (inflationary C a)
  rw [cut]
  rcases (SeenOrd C a).eq_empty_or_nonempty with he|hne
  · rw [he,csSup_empty]
    exact bot_le
  · apply csSup_le hne
    rintro _ ⟨i,hi,rfl⟩
    exact (h i hi).le

noncomputable def iterateCut (a : Index.{u}) : ℕ → Index.{u}
  | 0 => a
  | n+1 => cutIndex C (iterateCut a n)

private theorem iterate_mono (a : Index.{u}) : Monotone (fun n => (iterateCut C a n).1) :=
  monotone_nat_of_le_succ (fun n => inflationary C (iterateCut C a n))

/-- If iteration never stops, the actual omega supremum is below omega1,
is a nonzero limit, and is fixed by real hull continuity. -/
theorem fixed_unbounded (β : Ordinal.{u}) (hβ : β < OmegaOne) :
    ∃ a ∈ Fixed C, β < a := by
  let a₀ : Index.{u} := nextIndex ⟨β,hβ⟩
  have hstart : β < a₀.1 := lt_succ β
  by_cases hfix : ∃ n, cut C (iterateCut C a₀ n) = (iterateCut C a₀ n).1
  · obtain ⟨n,hn⟩ := hfix
    exact ⟨(iterateCut C a₀ n).1,⟨iterateCut C a₀ n,rfl,hn⟩,
      hstart.trans_le (iterate_mono C a₀ (Nat.zero_le n))⟩
  · have hinc (n : ℕ) : (iterateCut C a₀ n).1 < (iterateCut C a₀ (n+1)).1 := by
      apply lt_of_le_of_ne (inflationary C (iterateCut C a₀ n))
      intro he
      exact hfix ⟨n,he.symm⟩
    let δ : Ordinal.{u} := ⨆ n : ℕ, (iterateCut C a₀ n).1
    have hδ : δ < OmegaOne :=
      Ordinal.iSup_sequence_lt_omega_one _ (fun n => (iterateCut C a₀ n).2)
    have hb (n : ℕ) : (iterateCut C a₀ n).1 < δ :=
      (hinc n).trans_le (Ordinal.le_iSup (fun n : ℕ => (iterateCut C a₀ n).1) (n+1))
    have hcof (γ : Ordinal.{u}) (hg : γ < δ) : ∃ n, γ < (iterateCut C a₀ n).1 :=
      Ordinal.lt_iSup_iff.mp hg
    have hlim : IsSuccLimit δ := by
      refine Order.isSuccLimit_iff.mpr ⟨?_,Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
      · exact ne_of_gt (bot_le.trans_lt (hb 0))
      · intro γ hg
        obtain ⟨n,hn⟩ := hcof γ hg
        exact (Order.succ_le_of_lt hn).trans_lt (hb n)
    let a : Index.{u} := ⟨δ,hδ⟩
    have hfixed : cut C a = a.1 := by
      apply fixed_from_seen_bound C a
      intro i hi
      obtain ⟨b,hbSeen⟩ := (seen_continuous C a i hlim).mp hi
      obtain ⟨n,hn⟩ := hcof b.1.1 b.2
      have hi' := seen_mono C hn.le hbSeen
      exact ((seen_iff C (iterateCut C a₀ n) i).mp hi').trans (hb (n+1))
    exact ⟨δ,⟨a,rfl,hfixed⟩,hstart.trans (hb 0)⟩

/-- At a real limit of earlier fixed points, closure of the finitary hull
is the union of smaller hulls. Every seen point is therefore below the
limit, so the limit is itself fixed. -/
theorem fixed_closed (δ : Ordinal.{u}) (hδ : δ < OmegaOne) (hlim : IsSuccLimit δ)
    (hcof : sSup (Fixed C ∩ Iio δ) = δ) : δ ∈ Fixed C := by
  let a : Index.{u} := ⟨δ,hδ⟩
  have hbd : BddAbove (Fixed C ∩ Iio δ) := ⟨δ,fun x hx => hx.2.le⟩
  have hne : (Fixed C ∩ Iio δ).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,csSup_empty] at hcof
    exact hlim.bot_lt.ne hcof
  have hfixed : cut C a = a.1 := by
    apply fixed_from_seen_bound C a
    intro i hi
    obtain ⟨b,hbSeen⟩ := (seen_continuous C a i hlim).mp hi
    have hβ : b.1.1 < sSup (Fixed C ∩ Iio δ) := hcof.symm ▸ b.2
    obtain ⟨c,hc,hbc⟩ := (lt_csSup_iff hbd hne).mp hβ
    obtain ⟨j,hj,hfix⟩ := hc.1
    have hbj : b.1.1 ≤ j.1 := by rw [hj]; exact hbc.le
    have hi' := seen_mono C hbj hbSeen
    have hiCut := (seen_iff C j i).mp hi'
    rw [hfix] at hiCut
    exact hiCut.trans hc.2
  exact ⟨a,rfl,hfixed⟩

theorem fixed_club : Club (ℵ₁ : Cardinal.{u}) (Fixed C) :=
  ⟨fun _ ⟨a,he,_⟩ => he ▸ a.2,fixed_closed C,fixed_unbounded C⟩

/-- For every fixed point, the actual standard Skolem reduct is an
elementary substructure, contains the parameters, is countable, and has
exactly the required initial segment of embedded ordinals. -/
theorem fixed_elementary_hull (δ : Ordinal.{u}) (hδ : δ ∈ Fixed C) :
    ∃ N : L.ElementarySubstructure X, Countable N ∧ C.params ⊆ N ∧
      ∀ i : Index.{u}, C.embed i ∈ N ↔ i.1 < δ := by
  obtain ⟨a,he,hfix⟩ := hδ
  let N := (hull C a).elementarySkolem₁Reduct
  have hn : Countable N := by
    rw [show (N : Type (u+1)) = (hull C a : Type (u+1)) from
      Language.Substructure.coeSort_elementarySkolem₁Reduct _]
    exact hull_countable C a
  refine ⟨N,hn,?_,?_⟩
  · intro x hx
    change x ∈ hull C a
    exact Language.Substructure.subset_closure (Or.inl hx)
  · intro i
    change i ∈ Seen C a ↔ _
    rw [seen_iff C a i,hfix]

/-- Math Workspace anchor: h-6e9c7cdd76daef5e

Source 27.1 external hull-cut club component, not the internal
H-theta cardinal/boundedness construction supplying the local terms. -/
theorem countable_hull_club :
    (∀ a : Index.{u}, Countable (hull C a)) ∧
    (∀ a : Index.{u}, ∀ i : Index.{u}, i ∈ Seen C a ↔ i.1 < cut C a) ∧
    (∀ a : Index.{u}, a.1 ≤ cut C a) ∧
    (∀ a i : Index.{u}, IsSuccLimit a.1 → (i ∈ Seen C a ↔ ∃ b : Smaller a, i ∈ Seen C b.1)) ∧
    Club (ℵ₁ : Cardinal.{u}) (Fixed C) ∧
    (∀ δ ∈ Fixed C, ∃ N : L.ElementarySubstructure X, Countable N ∧ C.params ⊆ N ∧
      ∀ i : Index.{u}, C.embed i ∈ N ↔ i.1 < δ) :=
  ⟨hull_countable C,seen_iff C,inflationary C,seen_continuous C,fixed_club C,fixed_elementary_hull C⟩

end MathLibrary.Logic.CountableHullClub
