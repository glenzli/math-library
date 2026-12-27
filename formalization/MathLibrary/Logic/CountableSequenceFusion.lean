import MathLibrary.Logic.FiniteFunctionCollapse
import Mathlib.Order.WellFounded

namespace MathLibrary.Logic.CountableSequenceFusion

open Set ZFSet
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth
open MathLibrary.Logic.ForcingOrdinalPreservation (CheckCodes check_value no_new_ordinals)
open MathLibrary.Logic.FiniteFunctionCollapse (NatSet natSet_injective)
open MathLibrary.Logic.FiniteLevyReflection (Formula)
universe u
variable {N P : Type u} [Preorder P]
variable (A : Names N P)
variable {M : ZFSet.{u}}

abbrev OldOrdinal (M : ZFSet.{u}) := {β : M // β.1.IsOrdinal}

/-- Actual graph of an omega-long ordinal-valued function, with no
preassigned ordinal bound. -/
def OrdinalSequenceGraph (f : ZFSet.{u}) : Prop :=
  (∀ z ∈ f, ∃ n : ℕ, ∃ y : ZFSet.{u}, z = ZFSet.pair (NatSet n) y ∧ y.IsOrdinal) ∧
  ∀ n : ℕ, ∃! y : ZFSet.{u}, ZFSet.pair (NatSet n) y ∈ f

/-- Explicit local old facts used for genuine check names and the
previously verified actual no-new-ordinal statement. -/
structure OldContext (M : ZFSet.{u}) where
  transitive : M.IsTransitive
  oldOmega : ZFSet.omega ∈ M
  top : P
  topWeak : ∀ r : P, r ≤ top
  oldRanks : ∀ τ : N, (A.rank τ).toZFSet ∈ M
  oldPairs : ∀ n : ℕ, ∀ β : OldOrdinal M, ZFSet.pair (NatSet n) β.1.1 ∈ M
  check : M → N
  codes : CheckCodes A M top check

noncomputable def pairName (C : OldContext A M) (n : ℕ) (β : OldOrdinal M) : N :=
  C.check ⟨ZFSet.pair (NatSet n) β.1.1,C.oldPairs n β⟩

def Decides (C : OldContext A M) (f : N) (n : ℕ) (β : OldOrdinal M) (q : P) : Prop :=
  ForcesMem A q (pairName A C n β) f

def GraphBelow (f : N) (p : P) (𝒟 : Set (Set P)) : Prop :=
  ∀ G, Generic 𝒟 G → p ∈ G → OrdinalSequenceGraph (value A G f)

/-- The fixed well-order is used for deterministic recursion. Its availability
in the old model and closure of the sequence formed by this recursion are
kept distinct from the external well-order data. -/
structure Context (M : ZFSet.{u}) (f : N) (p : P) (𝒟 : Set (Set P)) where
  old : OldContext A M
  truth : OldFormulaRequirements A 𝒟
  countable : 𝒟.Countable
  graph : GraphBelow A f p 𝒟
  order : P → P → Prop
  wo : IsWellOrder P order

variable {f : N} {p : P} {𝒟 : Set (Set P)}
variable (E : Context A M f p 𝒟)

private theorem top_mem (G : Set P) (hG : IsFilter G) : E.old.top ∈ G := by
  obtain ⟨q,hq⟩ := hG.nonempty
  exact hG.weakClosed hq (E.old.topWeak q)

private theorem pair_value (G : Set P) (hG : IsFilter G) (n : ℕ) (β : OldOrdinal M) :
    value A G (pairName A E.old n β) = ZFSet.pair (NatSet n) β.1.1 :=
  check_value A M E.old.transitive E.old.top G (top_mem A E G hG) E.old.check E.old.codes _

theorem decides_truth (G : Set P) (hG : Generic 𝒟 G) (n : ℕ) (β : OldOrdinal M) :
    ZFSet.pair (NatSet n) β.1.1 ∈ value A G f ↔ ∃ q ∈ G, Decides A E.old f n β q := by
  rw [← pair_value A E G hG.1 n β]
  exact (atomic_truth A 𝒟 G hG E.truth.atomic (pairName A E.old n β) f).1

private theorem value_unique {g : ZFSet.{u}} (hg : OrdinalSequenceGraph g)
    (n : ℕ) {x y : ZFSet.{u}} (hx : ZFSet.pair (NatSet n) x ∈ g)
    (hy : ZFSet.pair (NatSet n) y ∈ g) : x = y := by
  obtain ⟨z,_,hu⟩ := hg.2 n
  exact (hu x hx).trans (hu y hy).symm

private theorem ordinal_of_pair {g : ZFSet.{u}} (hg : OrdinalSequenceGraph g)
    (n : ℕ) {y : ZFSet.{u}} (hy : ZFSet.pair (NatSet n) y ∈ g) : y.IsOrdinal := by
  obtain ⟨m,z,he,hz⟩ := hg.1 _ hy
  exact (ZFSet.pair_inj.mp he).2.symm ▸ hz

omit [Preorder P] in
private theorem extension_value_of_pair (G : Set P) (n : ℕ) (y : ZFSet.{u})
    (hy : ZFSet.pair (NatSet n) y ∈ value A G f) : y ∈ Extension A G := by
  have h := extension_transitive A G
  have hf : value A G f ∈ Extension A G := ZFSet.mem_range_self (f := value A G) f
  have hp := h.mem_trans hy hf
  have htwo : ({NatSet n,y} : ZFSet.{u}) ∈ ZFSet.pair (NatSet n) y := ZFSet.mem_pair.mpr (Or.inr rfl)
  have htwo' := h.mem_trans htwo hp
  exact h.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) htwo'

/-- Each actual coordinate has a stronger condition deciding a genuine old
ordinal; the oldness of the value is proved by rank/no-new-ordinal lemma. -/
theorem deciding_exists (r : P) (hr : r ≤ p) (n : ℕ) :
    ∃ q ≤ r, ∃ β : OldOrdinal M, Decides A E.old f n β q := by
  obtain ⟨G,hrG,hG⟩ := generic_through 𝒟 E.countable r
  have hpG := hG.1.weakClosed hrG hr
  have hF := E.graph G hG hpG
  obtain ⟨y,hy,_⟩ := hF.2 n
  have hyOrd := ordinal_of_pair hF n hy
  have hyOld := no_new_ordinals A M E.old.transitive E.old.oldRanks G y hyOrd (extension_value_of_pair A G n y hy)
  let β : OldOrdinal M := ⟨⟨y,hyOld⟩,hyOrd⟩
  obtain ⟨q,hq,hdec⟩ := (decides_truth A E G hG n β).mp hy
  obtain ⟨s,_,hsq,hsr⟩ := hG.1.directed hq hrG
  exact ⟨s,hsr,β,mem_stronger A hsq hdec⟩

theorem deciding_unique (q : P) (hq : q ≤ p) (n : ℕ) (β γ : OldOrdinal M)
    (hβ : Decides A E.old f n β q) (hγ : Decides A E.old f n γ q) : β = γ := by
  obtain ⟨G,hqG,hG⟩ := generic_through 𝒟 E.countable q
  have hpG := hG.1.weakClosed hqG hq
  have hF := E.graph G hG hpG
  apply Subtype.ext
  apply Subtype.ext
  exact value_unique hF n ((decides_truth A E G hG n β).mpr ⟨q,hqG,hβ⟩)
    ((decides_truth A E G hG n γ).mpr ⟨q,hqG,hγ⟩)

def StepSet (r : P) (n : ℕ) : Set P :=
  {q | q ≤ r ∧ ∃ β : OldOrdinal M, Decides A E.old f n β q}

private theorem step_nonempty (r : P) (hr : r ≤ p) (n : ℕ) :
    (StepSet A E r n).Nonempty := by
  obtain ⟨q,hq,β,hβ⟩ := deciding_exists A E r hr n
  exact ⟨q,hq,β,hβ⟩

/-- Select the actual least condition in the fixed well-order among all
extensions deciding the coordinate. -/
noncomputable def leastStep (r : P) (hr : r ≤ p) (n : ℕ) : P :=
  E.wo.wf.min (StepSet A E r n) (step_nonempty A E r hr n)

theorem leastStep_mem (r : P) (hr : r ≤ p) (n : ℕ) :
    leastStep A E r hr n ∈ StepSet A E r n := E.wo.wf.min_mem _ _

theorem leastStep_minimal (r : P) (hr : r ≤ p) (n : ℕ) (q : P)
    (hq : q ∈ StepSet A E r n) : ¬ E.order q (leastStep A E r hr n) :=
  E.wo.wf.not_lt_min _ hq

/-- Starting from r, entry n+1 of prior is the least condition deciding n
below entry n. Proof fields guarantee the whole recursion stays below p. -/
noncomputable def prior (r : {q : P // q ≤ p}) : ℕ → {q : P // q ≤ p}
  | 0 => r
  | n+1 =>
    let s := prior r n
    ⟨leastStep A E s.1 s.2 n,(leastStep_mem A E s.1 s.2 n).1.trans s.2⟩

noncomputable def conditions (r : {q : P // q ≤ p}) (n : ℕ) : P := (prior A E r (n+1)).1

theorem condition_step (r : {q : P // q ≤ p}) (n : ℕ) :
    conditions A E r n ∈ StepSet A E (prior A E r n).1 n :=
  leastStep_mem A E (prior A E r n).1 (prior A E r n).2 n

theorem condition_first (r : {q : P // q ≤ p}) : conditions A E r 0 ≤ r.1 :=
  (condition_step A E r 0).1

theorem condition_descending (r : {q : P // q ≤ p}) (n : ℕ) :
    conditions A E r (n+1) ≤ conditions A E r n := (condition_step A E r (n+1)).1

theorem condition_least (r : {q : P // q ≤ p}) (n : ℕ) (q : P)
    (hq : q ∈ StepSet A E (prior A E r n).1 n) :
    ¬ E.order q (conditions A E r n) :=
  leastStep_minimal A E (prior A E r n).1 (prior A E r n).2 n q hq

/-- The unique ordinal decided at each actual canonical recursion step. -/
noncomputable def ordinalValues (r : {q : P // q ≤ p}) (n : ℕ) : OldOrdinal M :=
  Classical.choose (condition_step A E r n).2

theorem values_decided (r : {q : P // q ≤ p}) (n : ℕ) :
    Decides A E.old f n (ordinalValues A E r n) (conditions A E r n) :=
  Classical.choose_spec (condition_step A E r n).2

theorem values_unique (r : {q : P // q ≤ p}) (n : ℕ) (β : OldOrdinal M)
    (hβ : Decides A E.old f n β (conditions A E r n)) :
    β = ordinalValues A E r n :=
  deciding_unique A E _ (prior A E r (n+1)).2 n β _ hβ (values_decided A E r n)

/-- Real ZF graph of the resulting ordinal sequence, formed externally.
Its membership in M will be a separate old replacement/recursion fact. -/
noncomputable def SequenceGraph (r : {q : P // q ≤ p}) : ZFSet.{u} :=
  ZFSet.range (fun n : ℕ => ZFSet.pair (NatSet n) (ordinalValues A E r n).1.1)

theorem sequenceGraph_is_sequence (r : {q : P // q ≤ p}) :
    OrdinalSequenceGraph (SequenceGraph A E r) := by
  constructor
  · intro z hz
    obtain ⟨n,he⟩ := ZFSet.mem_range.mp hz
    exact ⟨n,_,he.symm,(ordinalValues A E r n).2⟩
  · intro n
    refine ⟨(ordinalValues A E r n).1.1,ZFSet.mem_range.mpr ⟨n,rfl⟩,?_⟩
    intro y hy
    obtain ⟨m,he⟩ := ZFSet.mem_range.mp hy
    obtain ⟨hm,hy⟩ := ZFSet.pair_inj.mp he
    rw [natSet_injective hm] at hy
    exact hy.symm

/-- Any actual generic through a common lower bound reads the exact same
real ordinal sequence graph; this is equality of actual ZF sets. -/
theorem below_reads_sequence (r : {q : P // q ≤ p}) (q : P)
    (hq : ∀ n, q ≤ conditions A E r n) (G : Set P) (hG : Generic 𝒟 G) (hqG : q ∈ G) :
    value A G f = SequenceGraph A E r := by
  have hpG := hG.1.weakClosed hqG ((hq 0).trans ((condition_first A E r).trans r.2))
  have hF := E.graph G hG hpG
  have hpair (n : ℕ) :
      ZFSet.pair (NatSet n) (ordinalValues A E r n).1.1 ∈ value A G f :=
    (decides_truth A E G hG n (ordinalValues A E r n)).mpr
      ⟨conditions A E r n,hG.1.weakClosed hqG (hq n),values_decided A E r n⟩
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨n,y,he,_⟩ := hF.1 z hz
    have hy : ZFSet.pair (NatSet n) y ∈ value A G f := he ▸ hz
    have hyEq := value_unique hF n hy (hpair n)
    exact ZFSet.mem_range.mpr ⟨n,by rw [← hyEq,he]⟩
  · intro hz
    obtain ⟨n,he⟩ := ZFSet.mem_range.mp hz
    exact he ▸ hpair n

/-- Lower bound forces equality to the exact old check graph once that
actual graph's old membership is supplied. -/
theorem below_forces_sequence (r : {q : P // q ≤ p}) (q : P)
    (hq : ∀ n, q ≤ conditions A E r n) (hSeq : SequenceGraph A E r ∈ M) :
    ForcesEq A q f (E.old.check ⟨_,hSeq⟩) := by
  let s : Fin 2 → N := ![f,E.old.check ⟨_,hSeq⟩]
  have hf : Forces A (Formula.equal 0 1 : Formula 2) s q := by
    apply ((full_truth_and_semantics A 𝒟 E.truth).2 E.countable (.equal 0 1) s q).mpr
    intro G hG hqG
    change value A G f = value A G (E.old.check ⟨SequenceGraph A E r,hSeq⟩)
    rw [check_value A M E.old.transitive E.old.top G (top_mem A E G hG.1) E.old.check E.old.codes]
    exact below_reads_sequence A E r q hq G hG hqG
  exact hf

/-- Real equality-decision set, with the old graph required to be a true
omega-long ordinal sequence. -/
def OldEqualityDecisions : Set P :=
  {q | q ≤ p ∧ ∃ g : M, OrdinalSequenceGraph g.1 ∧ ForcesEq A q f (E.old.check g)}

/-- The precise local old closure facts: the *particular* least-step
recursive chain and its value graph are old, and only actual old descending
chains receive a lower bound. This does not assume arbitrary externally
chosen chains are old. -/
structure LocalOldClosure (oldChains : Set (ℕ → P)) : Prop where
  recursion : ∀ r : {q : P // q ≤ p}, conditions A E r ∈ oldChains
  replacement : ∀ r : {q : P // q ≤ p}, SequenceGraph A E r ∈ M
  closed : ∀ seq ∈ oldChains, (∀ n, seq (n+1) ≤ seq n) → ∃ q, ∀ n, q ≤ seq n
  denseOld : OldEqualityDecisions A E ∈ 𝒟

theorem equality_decisions_dense (oldChains : Set (ℕ → P)) (hOld : LocalOldClosure A E oldChains) :
    DenseBelow p (OldEqualityDecisions A E) := by
  intro r hr
  let r' : {q : P // q ≤ p} := ⟨r,hr⟩
  obtain ⟨q,hq⟩ := hOld.closed (conditions A E r') (hOld.recursion r') (condition_descending A E r')
  have hqr : q ≤ r := (hq 0).trans (condition_first A E r')
  exact ⟨q,⟨hqr.trans hr,⟨SequenceGraph A E r',hOld.replacement r'⟩,
    sequenceGraph_is_sequence A E r',below_forces_sequence A E r' q hq (hOld.replacement r')⟩,hqr⟩

/-- Math Workspace anchor: h-5de6d975aa27aa96

Source 26.1 actual external deciding-fusion proof component. Old
recursion, replacement, countable closure on old chains, and old equality
decision set availability are the explicit local hypotheses. -/
theorem countable_sequence_fusion (oldChains : Set (ℕ → P)) (hOld : LocalOldClosure A E oldChains) :
    (∀ r ≤ p, ∀ n, ∃ q ≤ r, ∃ β : OldOrdinal M, Decides A E.old f n β q) ∧
    (∀ q ≤ p, ∀ n (β γ : OldOrdinal M), Decides A E.old f n β q → Decides A E.old f n γ q → β = γ) ∧
    (∀ r : {q : P // q ≤ p}, conditions A E r 0 ≤ r.1 ∧
      (∀ n, conditions A E r (n+1) ≤ conditions A E r n) ∧
      (∀ n, Decides A E.old f n (ordinalValues A E r n) (conditions A E r n)) ∧
      (∀ n q, q ∈ StepSet A E (prior A E r n).1 n → ¬ E.order q (conditions A E r n)) ∧
      OrdinalSequenceGraph (SequenceGraph A E r) ∧
      ∃ q ≤ r.1, (∀ n, q ≤ conditions A E r n) ∧
        ForcesEq A q f (E.old.check ⟨_,hOld.replacement r⟩)) ∧
    DenseBelow p (OldEqualityDecisions A E) ∧
    (∀ G, Generic 𝒟 G → p ∈ G → value A G f ∈ M) := by
  refine ⟨deciding_exists A E,deciding_unique A E,?_,equality_decisions_dense A E oldChains hOld,?_⟩
  · intro r
    obtain ⟨q,hq⟩ := hOld.closed (conditions A E r) (hOld.recursion r) (condition_descending A E r)
    exact ⟨condition_first A E r,condition_descending A E r,values_decided A E r,condition_least A E r,
      sequenceGraph_is_sequence A E r,q,(hq 0).trans (condition_first A E r),hq,
      below_forces_sequence A E r q hq (hOld.replacement r)⟩
  · intro G hG hpG
    obtain ⟨q,hq,_,g,_,hf⟩ := local_meet hG E.truth.atomic.localClosure hpG hOld.denseOld
      (equality_decisions_dense A E oldChains hOld)
    have he := (atomic_truth A 𝒟 G hG E.truth.atomic f (E.old.check g)).2.2.mpr ⟨q,hq,hf⟩
    rw [check_value A M E.old.transitive E.old.top G (top_mem A E G hG.1) E.old.check E.old.codes] at he
    exact he.symm ▸ g.2

end MathLibrary.Logic.CountableSequenceFusion
