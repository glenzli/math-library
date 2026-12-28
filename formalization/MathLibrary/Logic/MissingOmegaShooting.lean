import MathLibrary.Logic.ClubShootingExamples
import MathLibrary.Logic.PreorderMasterExamples
import MathLibrary.Logic.ClubShootingMaster
import MathLibrary.Logic.ClubStationary
import Mathlib.Order.Interval.Finset.Nat

namespace MathLibrary.Logic.MissingOmegaShooting

open Set Ordinal Order Cardinal
open MathLibrary.Logic.ClubShootingUnion
open MathLibrary.Logic.ClubShootingCap
open MathLibrary.Logic.ClubShootingExamples (finiteCondition prefixCarrier CountablyClosedActual
  closed_implies_countably_closed)
open MathLibrary.Logic.ClubShootingMaster
open MathLibrary.Logic.ClubStationary (Club)
open MathLibrary.Logic.PreorderMasterExamples (makeEnumeration chain hullChain chain_hits
  master_from_old_chain ClosedOver StrengthensWitnesses)
universe u

private theorem omega0_lt_omega1 : (ω : Ordinal.{u}) < ω₁ := by
  rw [← Cardinal.ord_aleph0,← Cardinal.ord_aleph,Cardinal.ord_lt_ord]
  exact Cardinal.aleph0_lt_aleph_one

private theorem omegaOne_limit : IsSuccLimit (ω₁ : Ordinal.{u}) := by
  rw [← Cardinal.ord_aleph]
  exact Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le

/-- The actual S = ω₁ \ {ω}. -/
def omitOmega : Set Ordinal.{u} := Iio ω₁ \ {ω}

abbrev MissingCondition := Condition (ω₁ : Ordinal.{u}) omitOmega

/-- Source dense subposet: a condition with a maximum strictly above ω,
equivalently containing any point strictly above ω. -/
def High : Set MissingCondition.{u} := {p | ∃ a ∈ p.carrier, (ω : Ordinal.{u}) < a}

theorem high_max_iff (p : MissingCondition.{u}) :
    p ∈ High ↔ ∃ a, IsGreatest p.carrier a ∧ (ω : Ordinal.{u}) < a := by
  constructor
  · rintro ⟨b,hb,hlt⟩
    rcases p.maxOrEmpty with he | ⟨a,ha⟩
    · rw [he] at hb
      exact False.elim hb
    · exact ⟨a,ha,hlt.trans_le (ha.2 hb)⟩
  · rintro ⟨a,ha,hlt⟩
    exact ⟨a,ha.1,hlt⟩

theorem high_preserved {p q : MissingCondition.{u}} (hp : p ∈ High) (hq : EndExt q p) :
    q ∈ High := by
  obtain ⟨a,ha,hwa⟩ := hp
  exact ⟨a,hq.1 ha,hwa⟩

private theorem omit_subset : omitOmega.{u} ⊆ Iio (ω₁ : Ordinal.{u}) :=
  fun _ h => h.1

private theorem omit_unbounded : UnboundedBelow (ω₁ : Ordinal.{u}) omitOmega := by
  intro β hβ
  let a := succ (max β (ω : Ordinal.{u}))
  have ha : a < ω₁ := omegaOne_limit.succ_lt (max_lt_iff.mpr ⟨hβ,omega0_lt_omega1⟩)
  have hωa : (ω : Ordinal.{u}) < a := (le_max_right β _).trans_lt (Order.lt_succ _)
  exact ⟨a,⟨ha,fun h => hωa.ne (Set.mem_singleton_iff.mp h).symm⟩,
    (le_max_left β _).trans_lt (Order.lt_succ _)⟩

theorem high_dense (P : Set MissingCondition.{u}) (hP : AppendClosed P) :
    DenseOn P High :=
  tail_dense omit_subset omit_unbounded P hP omega0_lt_omega1

/-- The actual tail [ω+1,ω₁) is a club contained in S. -/
def aboveOmegaTail : Set Ordinal.{u} := {a | a < ω₁ ∧ (ω : Ordinal.{u}) + 1 ≤ a}

theorem aboveOmegaTail_club :
    Club (ℵ₁ : Cardinal.{u}) aboveOmegaTail ∧ aboveOmegaTail.{u} ⊆ omitOmega := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro a ha
      simpa only [Cardinal.ord_aleph] using ha.1
    · intro δ hδ hlim hsup
      have hne : (aboveOmegaTail ∩ Iio δ).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty.mp h,csSup_empty] at hsup
        exact hlim.bot_lt.ne hsup
      obtain ⟨a,ha⟩ := hne
      exact ⟨by simpa only [Cardinal.ord_aleph] using hδ,ha.1.2.trans ha.2.le⟩
    · intro β hβ
      have hβ' : β < ω₁ := by simpa only [Cardinal.ord_aleph] using hβ
      have hlt : max β (ω : Ordinal.{u}) < ω₁ :=
        max_lt_iff.mpr ⟨hβ',omega0_lt_omega1⟩
      let a := succ (max β (ω : Ordinal.{u}))
      refine ⟨a,⟨omegaOne_limit.succ_lt hlt,?_⟩,(le_max_left β _).trans_lt (Order.lt_succ _)⟩
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_succ (le_max_right β _)
  · intro a ha
    have hωa : (ω : Ordinal.{u}) < a := by
      apply lt_of_lt_of_le _ ha.2
      rw [← Order.succ_eq_add_one]
      exact Order.lt_succ _
    exact ⟨ha.1,fun h => hωa.ne (Set.mem_singleton_iff.mp h).symm⟩

/-- Precisely the finite initial segments {0,...,n} of the natural ordinal
sequence in S, not an abstract missing-limit chain. -/
noncomputable def naturalPrefix (n : ℕ) : MissingCondition.{u} :=
  finiteCondition (prefixCarrier (fun k : ℕ => (k : Ordinal.{u})) n)
    ((Set.finite_Iic n).image _) (by
      rintro a ⟨i,_,rfl⟩
      exact ⟨(Ordinal.natCast_lt_omega0 i).trans omega0_lt_omega1,
        fun h => (Ordinal.natCast_lt_omega0 i).ne (Set.mem_singleton_iff.mp h)⟩)
    (by rintro a ⟨i,_,rfl⟩; exact (Ordinal.natCast_lt_omega0 i).trans omega0_lt_omega1)

theorem naturalPrefix_desc : ∀ n, EndExt (naturalPrefix.{u} (n+1)) (naturalPrefix n) := by
  intro n
  constructor
  · rintro a ⟨i,hi,rfl⟩
    exact ⟨i,hi.trans (Nat.le_succ n),rfl⟩
  · rintro a ⟨i,hi,rfl⟩ b ⟨j,hj,rfl⟩ hba
    exact ⟨j,(Nat.cast_le.mp hba).trans hi,rfl⟩

theorem naturalPrefix_no_lower :
    ¬ ∃ q : MissingCondition.{u}, ∀ n, EndExt q (naturalPrefix n) := by
  rintro ⟨q,hq⟩
  have hw : (ω : Ordinal.{u}) ∈ q.carrier := by
    apply q.closed ω omega0_lt_omega1 Ordinal.isSuccLimit_omega0
    intro β hβ
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hβ
    refine ⟨((n+1 : ℕ) : Ordinal.{u}), (hq (n+1)).1 ⟨n+1,Set.mem_Iic.mpr le_rfl,rfl⟩,?_,
      Ordinal.natCast_lt_omega0 _⟩
    exact_mod_cast Nat.lt_succ_self n
  exact (q.subsetS hw).2 (Set.mem_singleton _)

theorem whole_not_countably_closed : ¬ CountablyClosedActual (ω₁ : Ordinal.{u}) omitOmega :=
  fun h => naturalPrefix_no_lower (h naturalPrefix naturalPrefix_desc)

/-- Forget the omitted point restriction, preserving the actual carrier. -/
def forget (p : MissingCondition.{u}) : Condition (ω₁ : Ordinal.{u}) (Iio ω₁) where
  carrier := p.carrier
  countable := p.countable
  subsetS := p.below
  below := p.below
  closed := p.closed
  maxOrEmpty := p.maxOrEmpty

/-- Recover the omitted point restriction from a true condition which
has already been shown not to contain it. -/
def restrict (q : Condition (ω₁ : Ordinal.{u}) (Iio ω₁)) (hn : (ω : Ordinal.{u}) ∉ q.carrier) :
    MissingCondition.{u} where
  carrier := q.carrier
  countable := q.countable
  subsetS := by
    intro a ha
    refine ⟨q.below ha,?_⟩
    intro h
    exact hn ((Set.mem_singleton_iff.mp h) ▸ ha)
  below := q.below
  closed := q.closed
  maxOrEmpty := q.maxOrEmpty

/-- The genuine high-maximum subposet is countably closed in the
actual ambient universe. We use closure of the full θ-domain condition
type; a lower bound there cannot insert ω below the first old high point. -/
theorem high_countably_closed (seq : ℕ → MissingCondition.{u})
    (hh : ∀ n,seq n ∈ High) (hdesc : ∀ n,EndExt (seq (n+1)) (seq n)) :
    ∃ q ∈ High, ∀ n,EndExt q (seq n) := by
  have hfull : CountablyClosedActual (ω₁ : Ordinal.{u}) (Iio ω₁) :=
    closed_implies_countably_closed _ (fun δ hδ _ _ => hδ)
  let fullSeq : ℕ → Condition (ω₁ : Ordinal.{u}) (Iio ω₁) := fun n => forget (seq n)
  obtain ⟨r,hr⟩ := hfull fullSeq (fun n => hdesc n)
  obtain ⟨a,ha,hωa⟩ := hh 0
  have hnot : (ω : Ordinal.{u}) ∉ r.carrier := by
    intro hω
    have hw : (ω : Ordinal.{u}) ∈ (seq 0).carrier := (hr 0).2 a ha ω hω hωa.le
    exact ((seq 0).subsetS hw).2 (Set.mem_singleton _)
  let q := restrict r hnot
  exact ⟨q,⟨a,(hr 0).1 ha,hωa⟩,fun n => hr n⟩

/-- Math Workspace anchor: h-55bbe0a0b6870ee5
Local proper-like existence under explicitly supplied hull step
closures at the actual ω₁. No internal elementarity claim is made. -/
theorem local_master_above_omega (H : Set MissingCondition.{u})
    (R : Set (Set MissingCondition.{u})) (hcount : R.Countable)
    (hlocal : ∀ D ∈ R, DenseOn univ D → ∀ x ∈ H, ∃ y ∈ D ∩ H,EndExt y x)
    (hHigh : ∀ x ∈ H, ∃ y ∈ High ∩ H,EndExt y x)
    (p : MissingCondition.{u}) (hp : p ∈ H) :
    ∃ q ∈ High, EndExt q p ∧ MasterOn univ H R q := by
  letI : Preorder MissingCondition.{u} := {
    le := EndExt
    le_refl := end_refl
    le_trans := fun _ _ _ hab hbc => end_trans hab hbc }
  let small := H ∩ High
  obtain ⟨p',hp',hpp⟩ := hHigh p hp
  let p0 : small := ⟨p',hp'.2,hp'.1⟩
  have hl (D : Set MissingCondition.{u}) (hD : D ∈ R)
      (hDense : MathLibrary.Logic.AtomicForcingTruth.Dense D) :
      ∀ x ∈ small,∃ y ∈ D ∩ small,y ≤ x := by
    intro x hx
    have hd : DenseOn (univ : Set MissingCondition.{u}) D := by
      intro r _
      obtain ⟨y,hy,hyr⟩ := hDense r
      exact ⟨y,Set.mem_univ _,hy,hyr⟩
    obtain ⟨y,hy,hyx⟩ := hlocal D hD hd x hx.1
    exact ⟨y,⟨hy.1,hy.2,high_preserved hx.2 hyx⟩,hyx⟩
  let L := makeEnumeration small R hcount hl
  let highChains : Set (ℕ → MissingCondition.{u}) := {s | ∀ n,s n ∈ High}
  have hC : ClosedOver highChains := by
    intro seq hseq hdesc
    obtain ⟨q,_,hq⟩ := high_countably_closed seq hseq hdesc
    exact ⟨q,hq⟩
  have hchain : chain L p0 ∈ highChains := fun n => (hullChain L p0 n).2.2
  -- A common lower bound from high closure must itself be in High,
  -- since it strengthens the high initial condition.
  obtain ⟨q,hqp,_,hWitness,_⟩ := master_from_old_chain L p0 highChains hC hchain
  have hqP : q ∈ High := high_preserved hp'.1 hqp
  refine ⟨q,hqP,end_trans hqp hpp,master_of_witnesses q ?_⟩
  intro D hD hd
  have hdense : MathLibrary.Logic.AtomicForcingTruth.Dense D := by
    intro r
    obtain ⟨y,_,hy,hyr⟩ := hd r (Set.mem_univ _)
    exact ⟨y,hy,hyr⟩
  obtain ⟨d,hd',hqd⟩ := hWitness D hD hdense
  exact ⟨d,hd'.1,hd'.2.1,Set.mem_univ _,hqd⟩

/-- Math Workspace anchor: h-55bbe0a0b6870ee5
Source exercise's genuine external combination. Internal properness
of a forcing computed in an old model is not claimed. -/
theorem missing_omega_shooting_example :
    Club (ℵ₁ : Cardinal.{u}) aboveOmegaTail ∧ aboveOmegaTail.{u} ⊆ omitOmega ∧
    (∀ n, EndExt (naturalPrefix.{u} (n+1)) (naturalPrefix n)) ∧
    (¬ ∃ q : MissingCondition.{u}, ∀ n, EndExt q (naturalPrefix n)) ∧
    ¬ CountablyClosedActual (ω₁ : Ordinal.{u}) omitOmega ∧
    (∀ p : MissingCondition.{u}, p ∈ High ↔ ∃ a, IsGreatest p.carrier a ∧ ω < a) ∧
    DenseOn (univ : Set MissingCondition.{u}) High ∧
    (∀ seq : ℕ → MissingCondition.{u},(∀ n,seq n ∈ High) →
      (∀ n,EndExt (seq (n+1)) (seq n)) →
      ∃ q ∈ High,∀ n,EndExt q (seq n)) := by
  refine ⟨aboveOmegaTail_club.1,aboveOmegaTail_club.2,naturalPrefix_desc,naturalPrefix_no_lower,
    whole_not_countably_closed,high_max_iff,?_,high_countably_closed⟩
  exact high_dense univ (fun _ _ _ _ _ _ => Set.mem_univ _)

end MathLibrary.Logic.MissingOmegaShooting
