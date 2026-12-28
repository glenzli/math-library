import MathLibrary.Logic.ForcingMaximum
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.NormNum

namespace MathLibrary.Logic.PreorderMasterExamples

open Set
open MathLibrary.Logic.AtomicForcingTruth (Dense)
open MathLibrary.Logic.ForcingMaximum (Compatible Predense)
universe u
variable {P : Type u} [Preorder P]

/-- Real master condition relative to an explicitly given hull condition
set and its dense requirements. This is not a claim of elementarity of H. -/
def Master (H : Set P) (requirements : Set (Set P)) (q : P) : Prop :=
  ∀ D ∈ requirements, Dense D → Predense q (D ∩ H)

/-- A sufficient condition for mastery: a genuine selected stronger-side
witness in every required dense set, lying in the indicated hull. -/
def StrengthensWitnesses (H : Set P) (requirements : Set (Set P)) (q : P) : Prop :=
  ∀ D ∈ requirements, Dense D → ∃ d ∈ D ∩ H, q ≤ d

theorem master_strengthening {H : Set P} {requirements : Set (Set P)} {q r : P}
    (h : Master H requirements q) (hrq : r ≤ q) : Master H requirements r := by
  intro D hD hd s hsr
  exact h D hD hd s (hsr.trans hrq)

theorem master_from_witnesses {H : Set P} {requirements : Set (Set P)} {q : P}
    (h : StrengthensWitnesses H requirements q) : Master H requirements q := by
  intro D hD hd r hrq
  obtain ⟨d,hd',hqd⟩ := h D hD hd
  exact ⟨d,hd',r,le_rfl,hrq.trans hqd⟩

/-- The sufficient witness rule is not necessary in general. The top
element of the genuine two-point chain is master for the dense singleton
at zero, but does not itself strengthen zero. -/
theorem master_not_witness_converse :
    let D : Set (Fin 2) := {0}
    let requirements : Set (Set (Fin 2)) := {D}
    Master univ requirements 1 ∧ Dense D ∧
      ¬ StrengthensWitnesses univ requirements 1 := by
  dsimp only
  have hdense : Dense ({0} : Set (Fin 2)) := by
    intro q
    exact ⟨0,Set.mem_singleton _, Fin.zero_le q⟩
  refine ⟨?_,hdense,?_⟩
  · intro D hD _ r _
    have he := Set.mem_singleton_iff.mp hD
    subst D
    exact ⟨0,⟨Set.mem_singleton _,Set.mem_univ _⟩,0,Fin.zero_le _,le_rfl⟩
  · intro h
    obtain ⟨d,hd,h1⟩ := h {0} (Set.mem_singleton _) hdense
    have he : d = 0 := Set.mem_singleton_iff.mp hd.1
    subst d
    exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h1

/-- Math Workspace anchor: h-cb9ac61686bc19c9
Source exercise for arbitrary genuine preorders: strengthening
preserves mastery, strengthening selected dense witnesses suffices, and
the stronger rule is not a necessary condition in general. -/
theorem master_predensity_example :
    (∀ (H : Set P) (R : Set (Set P)) (q r : P),
      Master H R q → r ≤ q → Master H R r) ∧
    (∀ (H : Set P) (R : Set (Set P)) (q : P),
      StrengthensWitnesses H R q → Master H R q) ∧
    (Master (univ : Set (Fin 2)) {{0}} 1 ∧ Dense ({0} : Set (Fin 2)) ∧
      ¬ StrengthensWitnesses (univ : Set (Fin 2)) {{0}} 1) :=
  ⟨fun _ _ _ _ => master_strengthening,fun _ _ _ => master_from_witnesses,master_not_witness_converse⟩

/-- Local enumeration, including the actual one-step closure supplied by
a hull. This records the needed elementary-substructure consequence
without asserting that H is literally a model-theoretic substructure. -/
structure LocalEnumeration (H : Set P) (requirements : Set (Set P)) where
  D : ℕ → Set P
  dense : ∀ n,Dense (D n)
  covers : ∀ E ∈ requirements, Dense E → ∃ n,D n = E
  step : ∀ n, ∀ x ∈ H, ∃ y ∈ D n ∩ H, y ≤ x

/-- Build a genuine enumeration of all dense requirements if there are
countably many. The empty family is padded by the dense set P itself. -/
noncomputable def makeEnumeration (H : Set P) (requirements : Set (Set P))
    (hcount : requirements.Countable)
    (localStep : ∀ E ∈ requirements, Dense E → ∀ x ∈ H, ∃ y ∈ E ∩ H,y ≤ x) :
    LocalEnumeration H requirements := by
  classical
  let R : Set (Set P) := {D | D ∈ requirements ∧ Dense D}
  have hc : R.Countable := hcount.mono (fun _ h => h.1)
  by_cases hne : R.Nonempty
  · let e := Classical.choose ((Set.countable_iff_exists_surjective hne).mp hc)
    have he := Classical.choose_spec ((Set.countable_iff_exists_surjective hne).mp hc)
    refine ⟨fun n => (e n).val,fun n => (e n).2.2,?_,?_⟩
    · intro E hE hD
      obtain ⟨n,hn⟩ := he ⟨E,hE,hD⟩
      exact ⟨n,congrArg Subtype.val hn⟩
    · intro n
      exact localStep _ (e n).2.1 (e n).2.2
  · refine ⟨fun _ => univ,fun q => ?_,?_,?_⟩
    · intro x
      exact ⟨x,Set.mem_univ _,le_rfl⟩
    · intro E hE hD
      exact False.elim (hne ⟨E,hE,hD⟩)
    · intro n x hx
      exact ⟨x,⟨Set.mem_univ _,hx⟩,le_rfl⟩

variable {H : Set P} {R : Set (Set P)} (L : LocalEnumeration H R)

noncomputable def chooseStep (n : ℕ) (x : H) : H :=
  ⟨Classical.choose (L.step n x.val x.2),(Classical.choose_spec (L.step n x.val x.2)).1.2⟩

theorem chooseStep_spec (n : ℕ) (x : H) :
    (chooseStep L n x).val ∈ L.D n ∧ (chooseStep L n x).val ≤ x.val :=
  ⟨(Classical.choose_spec (L.step n x.val x.2)).1.1,
    (Classical.choose_spec (L.step n x.val x.2)).2⟩

/-- Recursion takes values in H, but the sequence is an external actual
function, and no membership of the sequence itself in H is claimed. -/
noncomputable def hullChain (p : H) : ℕ → H := Nat.rec p (fun n x => chooseStep L n x)

noncomputable def chain (p : H) : ℕ → P := fun n => (hullChain L p n).val

theorem chain_start (p : H) : chain L p 0 = p.val := rfl

theorem chain_step (p : H) (n : ℕ) : chain L p (n+1) ≤ chain L p n :=
  (chooseStep_spec L n (hullChain L p n)).2

theorem chain_hits (p : H) (n : ℕ) : chain L p (n+1) ∈ L.D n ∩ H :=
  ⟨(chooseStep_spec L n (hullChain L p n)).1,(hullChain L p (n+1)).2⟩

theorem lower_bound_master (p : H) (q : P) (hq : ∀ n,q ≤ chain L p n) :
    q ≤ p.val ∧ Master H R q ∧ StrengthensWitnesses H R q := by
  have hW : StrengthensWitnesses H R q := by
    intro D hD hd
    obtain ⟨n,hn⟩ := L.covers D hD hd
    exact ⟨chain L p (n+1),hn ▸ chain_hits L p n,hq (n+1)⟩
  exact ⟨hq 0,master_from_witnesses hW,hW⟩

/-- Countable closure restricted to an actual designated set of old usable
chains: the membership of the specific recursion must be supplied. -/
def ClosedOver (oldChains : Set (ℕ → P)) : Prop :=
  ∀ seq ∈ oldChains, (∀ n,seq (n+1) ≤ seq n) → ∃ q : P,∀ n,q ≤ seq n

/-- Math Workspace anchor: h-d52e1ce4d3794b09
Actual lower bound from the selected old usable chain. -/
theorem master_from_old_chain (p : H) (oldChains : Set (ℕ → P))
    (hc : ClosedOver oldChains) (hOld : chain L p ∈ oldChains) :
    ∃ q : P,q ≤ p.val ∧ Master H R q ∧ StrengthensWitnesses H R q ∧
      (∀ n,q ≤ chain L p n) := by
  obtain ⟨q,hq⟩ := hc (chain L p) hOld (chain_step L p)
  exact ⟨q,(lower_bound_master L p q hq).1,(lower_bound_master L p q hq).2.1,
    (lower_bound_master L p q hq).2.2,hq⟩

/-- Math Workspace anchor: h-d52e1ce4d3794b09
The exact external countably-closed-master construction: actual
enumeration and sequence chosen inside H pointwise, closure of the
ambient poset gives one common lower bound, which need not lie in H.
For an old subfamily, the prior conditional lemma explicitly also
requires old usability of this very recursion and closure over it. -/
theorem countably_closed_master_example (H : Set P) (requirements : Set (Set P))
    (hcount : requirements.Countable)
    (hlocal : ∀ D ∈ requirements, Dense D → ∀ x ∈ H, ∃ y ∈ D ∩ H,y ≤ x)
    (p : H) (hclosed : ClosedOver (univ : Set (ℕ → P))) :
    ∃ seq : ℕ → P,
      seq 0 = p.val ∧ (∀ n,seq n ∈ H) ∧ (∀ n,seq (n+1) ≤ seq n) ∧
      (∀ D ∈ requirements, Dense D → ∃ n,seq (n+1) ∈ D ∩ H) ∧
      ∃ q : P,q ≤ p.val ∧ Master H requirements q ∧
        StrengthensWitnesses H requirements q ∧ ∀ n,q ≤ seq n := by
  let E := makeEnumeration H requirements hcount hlocal
  refine ⟨chain E p,chain_start E p,fun n => (hullChain E p n).2,chain_step E p,?_,?_⟩
  · intro D hD hd
    obtain ⟨n,hn⟩ := E.covers D hD hd
    exact ⟨n,hn ▸ chain_hits E p n⟩
  · exact master_from_old_chain E p univ hclosed (Set.mem_univ _)

end MathLibrary.Logic.PreorderMasterExamples
