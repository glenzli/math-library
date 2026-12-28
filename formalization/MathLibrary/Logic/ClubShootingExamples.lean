import MathLibrary.Logic.ClubShootingCap
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.NormNum

namespace MathLibrary.Logic.ClubShootingExamples

open Set Ordinal Order Cardinal
open MathLibrary.Logic.ClubShootingUnion
open MathLibrary.Logic.ClubShootingCap
universe u

private theorem finite_closed (F : Set Ordinal.{u}) (hF : F.Finite) (θ : Ordinal.{u}) :
    ClosedBelow θ F := by
  intro δ _ hlim hcof
  obtain ⟨a,ha,_,haδ⟩ := hcof 0 hlim.bot_lt
  let T := F ∩ Iio δ
  have hne : T.Nonempty := ⟨a,ha,haδ⟩
  have hfin : T.Finite := hF.subset Set.inter_subset_left
  have hm : sSup T ∈ T := hne.csSup_mem hfin
  obtain ⟨b,hb,hmb,hbδ⟩ := hcof (sSup T) hm.2
  have hbound : BddAbove T := ⟨δ,fun _ hx => hx.2.le⟩
  exact False.elim (not_lt_of_ge (le_csSup hbound ⟨hb,hbδ⟩) hmb)

/-- Construct actual finite conditions, including the empty one. -/
def finiteCondition {θ : Ordinal.{u}} {S : Set Ordinal.{u}} (F : Set Ordinal.{u})
    (hf : F.Finite) (hs : F ⊆ S) (hb : F ⊆ Iio θ) : Condition θ S where
  carrier := F
  countable := hf.countable
  subsetS := hs
  below := hb
  closed := finite_closed F hf θ
  maxOrEmpty := by
    by_cases h : F.Nonempty
    · right
      exact ⟨sSup F,h.csSup_mem hf,fun a ha => le_csSup hf.bddAbove ha⟩
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

def emptyCondition (θ : Ordinal.{u}) (S : Set Ordinal.{u}) : Condition θ S :=
  finiteCondition ∅ Set.finite_empty (Set.empty_subset _) (Set.empty_subset _)

private theorem small_bound {θ : Ordinal.{u}} (hθ : 7 < θ)
    (a : Ordinal.{u}) (ha : a ≤ 7) : a < θ := ha.trans_lt hθ

private abbrev Full := Condition (ω₁ : Ordinal.{u}) (Iio (ω₁ : Ordinal.{u}))

/-- The actual finite source conditions; all straight-line proofs refer
to these sets rather than a surrogate prefixCarrier relation. -/
noncomputable def pExample (θ : Ordinal.{u}) (hθ : 7 < θ) : Condition θ (Iio θ) :=
  finiteCondition {1,3} (Set.Finite.insert _ (Set.finite_singleton _)) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast)

noncomputable def qExample (θ : Ordinal.{u}) (hθ : 7 < θ) : Condition θ (Iio θ) :=
  finiteCondition {1,2,3,5} ((Set.finite_singleton _).insert _ |>.insert _ |>.insert _) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast)

noncomputable def extendExample (θ : Ordinal.{u}) (hθ : 7 < θ) : Condition θ (Iio θ) :=
  finiteCondition {1,3,5} ((Set.finite_singleton _).insert _ |>.insert _) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast)

noncomputable def commonExample (θ : Ordinal.{u}) (hθ : 7 < θ) : Condition θ (Iio θ) :=
  finiteCondition {1,3,5,7} ((Set.finite_singleton _).insert _ |>.insert _ |>.insert _) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast) (by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rw [Set.mem_Iio] <;> apply small_bound hθ <;> norm_cast)

/-- Math Workspace anchor: h-efcc64984f69b59c
Exact end-extension incompatibility and the stated real common
strengthening of two other finite conditions. -/
theorem finite_end_extension_example (θ : Ordinal.{u}) (hθ : 7 < θ) :
    (pExample θ hθ).carrier ⊆ (qExample θ hθ).carrier ∧
    ¬ EndExt (qExample θ hθ) (pExample θ hθ) ∧ ¬ EndExt (pExample θ hθ) (qExample θ hθ) ∧
    (¬ ∃ r : Condition θ (Iio θ), EndExt r (pExample θ hθ) ∧ EndExt r (qExample θ hθ)) ∧
    EndExt (commonExample θ hθ) (pExample θ hθ) ∧ EndExt (commonExample θ hθ) (extendExample θ hθ) := by
  have hp3 : (3 : Ordinal.{u}) ∈ (pExample θ hθ).carrier := by simp [pExample,finiteCondition]
  have hq2 : (2 : Ordinal.{u}) ∈ (qExample θ hθ).carrier := by simp [qExample,finiteCondition]
  have hn2 : (2 : Ordinal.{u}) ∉ (pExample θ hθ).carrier := by
    simp only [pExample,finiteCondition,Set.mem_insert_iff,Set.mem_singleton_iff]
    norm_cast
  refine ⟨?_,fun h => hn2 (h.2 3 hp3 2 hq2 (by exact_mod_cast (show (2:ℕ) ≤ 3 by decide))),
    fun h => hn2 (h.1 hq2),?_,?_,?_⟩
  · intro a ha
    simp only [pExample,finiteCondition,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> simp [qExample,finiteCondition]
  · rintro ⟨r,hrp,hrq⟩
    exact hn2 (hrp.2 3 hp3 2 (hrq.1 hq2) (by exact_mod_cast (show (2:ℕ) ≤ 3 by decide)))
  · constructor
    · intro a ha
      simp only [pExample,finiteCondition,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl <;> simp [commonExample,finiteCondition]
    · intro a ha b hb hba
      simp only [pExample,commonExample,finiteCondition,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
        norm_cast at hba ⊢
  · constructor
    · intro a ha
      simp only [extendExample,finiteCondition,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl|rfl <;> simp [commonExample,finiteCondition]
    · intro a ha b hb hba
      simp only [extendExample,commonExample,finiteCondition,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
        norm_cast at hba ⊢


private theorem omegaOne_limit : IsSuccLimit (ω₁ : Ordinal.{u}) := by
  rw [← Cardinal.ord_aleph]
  exact Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le

private theorem add_omega_lt {a : Ordinal.{u}} (ha : a < ω₁) : a + ω < ω₁ := by
  rw [← Cardinal.ord_aleph,Cardinal.lt_ord,Ordinal.card_add,Ordinal.card_omega0]
  exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_aleph_one.le
    (Cardinal.lt_ord.mp (by simpa only [Cardinal.ord_aleph] using ha))
    Cardinal.aleph0_lt_aleph_one

/-- The actual full condition type at any ordinal cutoff. -/
abbrev FullAt (θ : Ordinal.{u}) := Condition θ (Iio θ)

/-- The dense requirement that the actual last point is a nonzero limit. -/
def endsLimit {θ : Ordinal.{u}} : Set (FullAt θ) :=
  {p | ∃ m, IsGreatest p.carrier m ∧ IsSuccLimit m}

/-- The dense requirement that the actual last point is a successor. -/
def endsSucc {θ : Ordinal.{u}} : Set (FullAt θ) :=
  {p | ∃ m, IsGreatest p.carrier m ∧ ∃ a : Ordinal.{u}, m = succ a}

private theorem bound_condition {θ : Ordinal.{u}} (hθ : 0 < θ) (p : FullAt θ) :
    ∃ b < θ, ∀ a ∈ p.carrier, a ≤ b := by
  rcases p.maxOrEmpty with he | ⟨m,hm⟩
  · exact ⟨0,hθ,by simp [he]⟩
  · exact ⟨m,p.below hm.1,hm.2⟩

private theorem append_max {θ : Ordinal.{u}} {S : Set Ordinal.{u}} (p : Condition θ S)
    (a : Ordinal.{u}) (haS : a ∈ S) (haθ : a < θ)
    (hn : ∀ b ∈ p.carrier,b < a) :
    IsGreatest (append p a haS haθ hn).carrier a := by
  constructor
  · exact Set.mem_insert _ _
  · intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl|h
    · exact le_rfl
    · exact (hn b h).le

theorem dense_limit_end {θ : Ordinal.{u}} (hθ : 0 < θ)
    (hadd : ∀ b < θ,b+ω < θ)
    (P : Set (FullAt θ)) (hP : AppendClosed P) : DenseOn P endsLimit := by
  intro p hp
  obtain ⟨b,hb,hbounds⟩ := bound_condition hθ p
  let a : Ordinal.{u} := b + ω
  have ha : a < θ := hadd b hb
  have hba : b < a := by
    simpa only [a,add_zero] using (Ordinal.isNormal_add_right b).strictMono Ordinal.omega0_pos
  have hnew : ∀ c ∈ p.carrier,c < a := fun c hc => (hbounds c hc).trans_lt hba
  let q := append p a ha ha hnew
  exact ⟨q,hP p hp a ha ha hnew,
    ⟨a,append_max p a ha ha hnew,Ordinal.isSuccLimit_add b Ordinal.isSuccLimit_omega0⟩,
    append_stronger p a ha ha hnew⟩

theorem dense_succ_end {θ : Ordinal.{u}} (hθ : 0 < θ)
    (hsucc : ∀ b < θ,succ b < θ)
    (P : Set (FullAt θ)) (hP : AppendClosed P) : DenseOn P endsSucc := by
  intro p hp
  obtain ⟨b,hb,hbounds⟩ := bound_condition hθ p
  let a : Ordinal.{u} := succ b
  have ha : a < θ := hsucc b hb
  have hnew : ∀ c ∈ p.carrier,c < a := fun c hc => (hbounds c hc).trans_lt (Order.lt_succ _)
  let q := append p a ha ha hnew
  exact ⟨q,hP p hp a ha ha hnew,⟨a,append_max p a ha ha hnew,b,rfl⟩,
    append_stronger p a ha ha hnew⟩

theorem disjoint_end_kinds (θ : Ordinal.{u}) :
    Disjoint (endsLimit (θ := θ)) (endsSucc (θ := θ)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨a,ha,hl⟩ ⟨m,hm,b,hb⟩
  have he : a = m := le_antisymm (hm.2 ha.1) (ha.2 hm.1)
  rw [he,hb] at hl
  exact lt_irrefl _ (hl.succ_lt (Order.lt_succ b))

/-- Source exercise, valid also for any nonempty actual allowed old
subfamily closed under the required one-point extensions. The ordinal
cutoff need not be uncountable in the external universe. -/
theorem disjoint_dense_not_open_example {θ : Ordinal.{u}} (hθ : 0 < θ)
    (hadd : ∀ b < θ,b+ω < θ) (hsucc : ∀ b < θ,succ b < θ)
    (P : Set (FullAt θ)) (hP : AppendClosed P) (hne : P.Nonempty) :
    DenseOn P endsLimit ∧ DenseOn P endsSucc ∧ Disjoint (endsLimit (θ := θ)) endsSucc ∧
    ¬ OpenOn P endsLimit ∧ ¬ OpenOn P endsSucc := by
  have hL := dense_limit_end hθ hadd P hP
  have hS := dense_succ_end hθ hsucc P hP
  refine ⟨hL,hS,disjoint_end_kinds θ,?_,?_⟩
  · intro hopen
    obtain ⟨p,hp⟩ := hne
    obtain ⟨q,hq,hqL,_⟩ := hL p hp
    obtain ⟨r,hr,hrS,hrq⟩ := hS q hq
    exact Set.disjoint_left.mp (disjoint_end_kinds θ) (hopen q hq r hr hrq hqL) hrS
  · intro hopen
    obtain ⟨p,hp⟩ := hne
    obtain ⟨q,hq,hqS,_⟩ := hS p hp
    obtain ⟨r,hr,hrL,hrq⟩ := hL q hq
    exact Set.disjoint_left.mp (disjoint_end_kinds θ) hrL (hopen q hq r hr hrq hqS)

/-- Math Workspace anchor: h-fee2230217a26376
The actual full ambient poset example together with its old-subfamily
conditional generalization. -/
theorem disjoint_dense_full_example :
    DenseOn (univ : Set Full.{u}) endsLimit ∧ DenseOn (univ : Set Full.{u}) endsSucc ∧
    Disjoint (endsLimit (θ := (ω₁ : Ordinal.{u}))) endsSucc ∧
    ¬ OpenOn (univ : Set Full.{u}) endsLimit ∧ ¬ OpenOn (univ : Set Full.{u}) endsSucc ∧
    (∀ (θ : Ordinal.{u}), 0 < θ → (∀ b < θ,b+ω < θ) → (∀ b < θ,succ b < θ) →
      ∀ (P : Set (FullAt θ)), AppendClosed P → P.Nonempty →
      DenseOn P endsLimit ∧ DenseOn P endsSucc ∧ Disjoint (endsLimit (θ := θ)) endsSucc ∧
      ¬ OpenOn P endsLimit ∧ ¬ OpenOn P endsSucc) := by
  have hP : AppendClosed (univ : Set Full.{u}) := by intro _ _ _ _ _ _; exact Set.mem_univ _
  have hne : (univ : Set Full.{u}).Nonempty := ⟨emptyCondition _ _,Set.mem_univ _⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := disjoint_dense_not_open_example
    omegaOne_limit.bot_lt (fun _ h => add_omega_lt h) (fun _ h => omegaOne_limit.succ_lt h) univ hP hne
  exact ⟨h1,h2,h3,h4,h5,fun _ => disjoint_dense_not_open_example⟩

/-- Countable closure of the full actual end-extension condition type. -/
def CountablyClosedActual (θ : Ordinal.{u}) (S : Set Ordinal.{u}) : Prop :=
  ∀ seq : ℕ → Condition θ S, (∀ n, EndExt (seq (n+1)) (seq n)) →
    ∃ q : Condition θ S, ∀ n, EndExt q (seq n)

private theorem sup_countable_lt_omega1 (U : Set Ordinal.{u}) (hne : U.Nonempty)
    (hc : U.Countable) (hbelow : U ⊆ Iio (ω₁ : Ordinal.{u})) :
    sSup U < ω₁ := by
  obtain ⟨e,he⟩ := (Set.countable_iff_exists_surjective hne).mp hc
  have hb : BddAbove U := ⟨ω₁,fun a ha => (hbelow ha).le⟩
  have hs : sSup U = ⨆ n : ℕ, (e n).val := by
    apply le_antisymm
    · apply csSup_le hne
      intro a ha
      obtain ⟨n,hn⟩ := he ⟨a,ha⟩
      have ha' : a = (e n).val := (congrArg Subtype.val hn).symm
      rw [ha']
      exact Ordinal.le_iSup (fun n : ℕ => (e n).val) n
    · exact Ordinal.iSup_le (fun n => le_csSup hb (e n).2)
  rw [hs,← Cardinal.ord_aleph]
  apply Cardinal.iSup_lt_ord_lift_of_isRegular Cardinal.isRegular_aleph_one
    (by simpa only [Cardinal.mk_nat,Cardinal.lift_aleph0] using Cardinal.aleph0_lt_aleph_one)
  intro n
  rw [Cardinal.ord_aleph]
  exact hbelow (e n).2

theorem closed_implies_countably_closed (S : Set Ordinal.{u})
    (hclosed : ClosedBelow ω₁ S) : CountablyClosedActual ω₁ S := by
  intro seq hdesc
  let U := ChainUnion seq
  have hb : U ⊆ Iio (ω₁ : Ordinal.{u}) := by
    rintro a ha
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha
    exact (seq n).below hn
  have hcount : U.Countable := Set.countable_iUnion fun n => (seq n).countable
  by_cases hne : U.Nonempty
  · by_cases hmax : ∃ a, IsGreatest U a
    · obtain ⟨a,ha⟩ := hmax
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ha.1
      have hall : U ⊆ (seq n).carrier :=
        fun b hb => chain_initial seq hdesc n a hn b hb (ha.2 hb)
      refine ⟨seq n,fun m => ⟨fun b hb => hall (Set.mem_iUnion.mpr ⟨m,hb⟩),?_⟩⟩
      intro c hc b hb' hbc
      exact chain_initial seq hdesc m c hc b (Set.mem_iUnion.mpr ⟨n,hb'⟩) hbc
    · let δ := sSup U
      have hδ : δ < ω₁ := sup_countable_lt_omega1 U hne hcount hb
      have hbd : BddAbove U := ⟨ω₁,fun a ha => (hb ha).le⟩
      have hlt (a : Ordinal.{u}) (ha : a ∈ U) : a < δ := by
        apply lt_of_le_of_ne (le_csSup hbd ha)
        intro he
        exact hmax ⟨a,ha,fun b hb' => (le_csSup hbd hb').trans he.ge⟩
      have hcof : ∀ b < δ, ∃ a ∈ U, b < a :=
        fun b h => (lt_csSup_iff hbd hne).mp h
      have hlim : IsSuccLimit δ := by
        refine Order.isSuccLimit_iff.mpr ⟨?_,Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
        · obtain ⟨a,ha⟩ := hne
          exact ne_of_gt (bot_le.trans_lt (hlt a ha))
        · intro b hb'
          obtain ⟨a,ha,hba⟩ := hcof b hb'
          exact (Order.succ_le_of_lt hba).trans_lt (hlt a ha)
      have hδS := hclosed δ hδ hlim (fun b hb' => by
        obtain ⟨a,ha,hba⟩ := hcof b hb'
        obtain ⟨n,han⟩ := Set.mem_iUnion.mp ha
        exact ⟨a,(seq n).subsetS han,hba,hlt a ha⟩)
      have hbelow : ∀ n, ∀ a ∈ (seq n).carrier, a < δ :=
        fun n a ha => hlt a (Set.mem_iUnion.mpr ⟨n,ha⟩)
      exact ⟨capCondition δ hδS hδ seq hdesc hbelow hcof,
        cap_stronger δ hδS hδ seq hdesc hbelow hcof⟩
  · have he : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨emptyCondition _ _,fun n => ⟨?_,?_⟩⟩
    · intro a ha
      have hu : a ∈ U := Set.mem_iUnion.mpr ⟨n,ha⟩
      rw [he] at hu
      exact False.elim hu
    · intro a ha b hb _
      exact False.elim hb

/-- Obtain an actual countable-cofinal increasing sequence of points of S
below a nonzero limit δ<ω₁ using an enumeration of every smaller ordinal
and recursive choice of a strictly larger point from S∩δ. -/
theorem actual_cofinal_sequence (S : Set Ordinal.{u}) {δ : Ordinal.{u}}
    (hδ : δ < ω₁) (hlim : IsSuccLimit δ)
    (hcof : ∀ a < δ, ∃ b ∈ S, a < b ∧ b < δ) :
    ∃ a : ℕ → Ordinal.{u}, StrictMono a ∧ (∀ n,a n ∈ S ∧ a n < δ) ∧
      ∀ b < δ, ∃ n,b < a n := by
  have hcount : (Iio δ).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one,Ordinal.mk_Iio_ordinal,Cardinal.lift_lt_aleph_one]
    exact Cardinal.lt_ord.mp (by simpa only [Cardinal.ord_aleph] using hδ)
  obtain ⟨e,he⟩ := (Set.countable_iff_exists_surjective
    (show (Iio δ).Nonempty from ⟨0,hlim.bot_lt⟩)).mp hcount
  let pick (x : Iio δ) : Iio δ :=
    ⟨Classical.choose (hcof x.1 x.2),(Classical.choose_spec (hcof x.1 x.2)).2.2⟩
  have hpick (x : Iio δ) : (pick x).val ∈ S ∧ x.val < (pick x).val :=
    ⟨(Classical.choose_spec (hcof x.val x.2)).1,
    (Classical.choose_spec (hcof x.val x.2)).2.1⟩
  let s : ℕ → Iio δ := Nat.rec (pick (e 0)) (fun n prev => pick (max prev (e (n+1))))
  have hinc (n : ℕ) : (s n).val < (s (n+1)).val := by
    change (s n).val < (pick (max (s n) (e (n+1)))).val
    exact (show (s n).val ≤ (max (s n) (e (n+1))).val from le_max_left _ _).trans_lt
      (hpick _).2
  have hsS (n : ℕ) : (s n).val ∈ S := by
    cases n with
    | zero => exact (hpick _).1
    | succ n => exact (hpick (max (s n) (e (n+1)))).1
  have heb (n : ℕ) : (e n).val < (s n).val := by
    cases n with
    | zero => exact (hpick _).2
    | succ n =>
      change (e (n+1)).val < (pick (max (s n) (e (n+1)))).val
      exact (show (e (n+1)).val ≤ (max (s n) (e (n+1))).val from le_max_right _ _).trans_lt
        (hpick _).2
  refine ⟨fun n => (s n).val,strictMono_nat_of_lt_succ hinc,fun n => ⟨hsS n,(s n).2⟩,?_⟩
  intro b hb
  obtain ⟨n,hn⟩ := he ⟨b,hb⟩
  refine ⟨n,?_⟩
  change b < (s n).val
  have hnum : (e n).val = b := congrArg Subtype.val hn
  rw [←hnum]
  exact heb n

/-- Real finite initial segments of an increasing sequence. -/
def prefixCarrier (a : ℕ → Ordinal.{u}) (n : ℕ) : Set Ordinal.{u} := a '' Iic n

private theorem prefix_finite (a : ℕ → Ordinal.{u}) (n : ℕ) : (prefixCarrier a n).Finite :=
  (Set.finite_Iic n).image _

theorem missing_limit_chain (S : Set Ordinal.{u}) {δ : Ordinal.{u}}
    (hδ : δ < ω₁) (hlim : IsSuccLimit δ) (hnot : δ ∉ S)
    (hcof : ∀ b < δ, ∃ a ∈ S,b < a ∧ a < δ) :
    ∃ seq : ℕ → Condition (ω₁ : Ordinal.{u}) S,
      (∀ n,EndExt (seq (n+1)) (seq n)) ∧ ¬ ∃ q : Condition (ω₁ : Ordinal.{u}) S,
        ∀ n, EndExt q (seq n) := by
  obtain ⟨a,hmono,ha,hcof'⟩ := actual_cofinal_sequence S hδ hlim hcof
  let seq (n : ℕ) : Condition (ω₁ : Ordinal.{u}) S :=
    finiteCondition (prefixCarrier a n) (prefix_finite a n)
      (by rintro _ ⟨i,_,rfl⟩; exact (ha i).1)
      (by rintro _ ⟨i,_,rfl⟩; exact (ha i).2.trans hδ)
  refine ⟨seq,?_,?_⟩
  · intro n
    constructor
    · rintro b ⟨i,hi,rfl⟩
      exact ⟨i,hi.trans (Nat.le_succ n),rfl⟩
    · rintro x ⟨i,hi,rfl⟩ y ⟨j,hj,rfl⟩ hy
      have hji : j ≤ i := hmono.le_iff_le.mp hy
      exact ⟨j,hji.trans hi,rfl⟩
  · rintro ⟨q,hq⟩
    apply hnot
    apply q.subsetS
    apply q.closed δ hδ hlim
    intro b hb
    obtain ⟨n,hn⟩ := hcof' b hb
    exact ⟨a n,(hq n).1 ⟨n,Set.mem_Iic.mpr le_rfl,rfl⟩,hn,(ha n).2⟩

/-- Math Workspace anchor: h-95eda1cee5821555
Exercise 27.3 in the full actual ambient ordinal poset. The internal
model analogue is not inferred for an external countable old model; an
old subfamily must provide its own internal closure. -/
theorem shooting_countable_closure_example (S : Set Ordinal.{u}) :
    (CountablyClosedActual (ω₁ : Ordinal.{u}) S ↔ ClosedBelow ω₁ S) ∧
    (∀ δ < (ω₁ : Ordinal.{u}), IsSuccLimit δ → δ ∉ S →
      (∀ b < δ, ∃ a ∈ S,b < a ∧ a < δ) →
      ∃ seq : ℕ → Condition (ω₁ : Ordinal.{u}) S,
        (∀ n,EndExt (seq (n+1)) (seq n)) ∧ ¬ ∃ q : Condition (ω₁ : Ordinal.{u}) S,
          ∀ n, EndExt q (seq n)) := by
  refine ⟨⟨?_,closed_implies_countably_closed S⟩,fun δ hδ hlim hnot hcof => missing_limit_chain S hδ hlim hnot hcof⟩
  intro h δ hδ hlim hcof
  by_contra hnot
  obtain ⟨seq,hdesc,hno⟩ := missing_limit_chain S hδ hlim hnot hcof
  exact hno (h seq hdesc)

end MathLibrary.Logic.ClubShootingExamples
