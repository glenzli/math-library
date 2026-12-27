import MathLibrary.Logic.ForcingMaximum
import MathLibrary.Logic.ForcingOrdinalPreservation
import Mathlib.Data.Set.Countable

namespace MathLibrary.Logic.CCCDecidingAntichains

open Set ZFSet
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth (generic_through)
open MathLibrary.Logic.ForcingOrdinalPreservation (CheckCodes check_value)
open MathLibrary.Logic.ForcingMaximum (Compatible Antichain Predense Downward
  predense_antichain_of_dense predense_antichain_unique_meet)
universe u
variable {N P : Type u} [Preorder P]
variable (A : Names N P)
variable {M mu lam : ZFSet.{u}}

/-- The actual old ordinal parameters and local check-name codes needed
to decide a real function graph entry. No function, decision relation,
antichain countability, or value-bound conclusion is part of this data. -/
structure OldCoordinates (M mu lam : ZFSet.{u}) where
  transitive : M.IsTransitive
  oldDomain : mu ∈ M
  oldRange : lam ∈ M
  domainOrd : mu.IsOrdinal
  rangeOrd : lam.IsOrdinal
  top : P
  topWeak : ∀ p : P, p ≤ top
  pairOld : ∀ i : mu, ∀ j : lam, ZFSet.pair i.1 j.1 ∈ M
  check : M → N
  codes : CheckCodes A M top check

def pairName (C : OldCoordinates A M mu lam) (i : mu) (j : lam) : N :=
  C.check ⟨ZFSet.pair i.1 j.1,C.pairOld i j⟩

/-- The actual recursively defined atomic forcing of an old Kuratowski
pair's membership in the function graph. -/
def Decides (C : OldCoordinates A M mu lam) (f : N) (i : mu) (j : lam) (q : P) : Prop :=
  ForcesMem A q (pairName A C i j) f

def DecidingSet (C : OldCoordinates A M mu lam) (f : N) (p : P) (i : mu) : Set P :=
  {q | q ≤ p ∧ ∃ j : lam, Decides A C f i j q}

private theorem pairName_value (C : OldCoordinates A M mu lam)
    (G : Set P) (hG : IsFilter G) (i : mu) (j : lam) :
    value A G (pairName A C i j) = ZFSet.pair i.1 j.1 := by
  obtain ⟨r,hr⟩ := hG.nonempty
  have ht := hG.weakClosed hr (C.topWeak r)
  exact check_value A M C.transitive C.top G ht C.check C.codes _

/-- Actual atomic truth for the decision formula and the real function graph. -/
theorem decides_truth (C : OldCoordinates A M mu lam) (f : N) (i : mu) (j : lam)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (G : Set P) (hG : Generic 𝒟 G) :
    ZFSet.pair i.1 j.1 ∈ value A G f ↔ ∃ q ∈ G, Decides A C f i j q := by
  rw [← pairName_value A C G hG.1 i j]
  exact (atomic_truth A 𝒟 G hG hOld (pairName A C i j) f).1

/-- The external consequence of p forcing the statement that f is a
function from the old ordinal mu to the old ordinal lam. -/
def GraphFunctionBelow (f : N) (p : P) (𝒟 : Set (Set P)) : Prop :=
  ∀ G, Generic 𝒟 G → p ∈ G → ZFSet.IsFunc mu lam (value A G f)

private theorem graph_codomain {f : ZFSet.{u}} (h : ZFSet.IsFunc mu lam f)
    {i j : ZFSet.{u}} (hp : ZFSet.pair i j ∈ f) : j ∈ lam :=
  (ZFSet.pair_mem_prod.mp (h.1 hp)).2

private theorem graph_unique {f : ZFSet.{u}} (h : ZFSet.IsFunc mu lam f)
    (i : mu) {y z : ZFSet.{u}} (hy : ZFSet.pair i.1 y ∈ f) (hz : ZFSet.pair i.1 z ∈ f) :
    y = z := by
  obtain ⟨w,_,hu⟩ := h.2 i.1 i.2
  exact (hu y hy).trans (hu z hz).symm

/-- Source D_i is genuinely dense below p, via actual existence of a
generic through each r, the atomic truth lemma, and a common strengthening. -/
theorem deciding_dense (C : OldCoordinates A M mu lam) (f : N) (p : P)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (hcount : 𝒟.Countable)
    (hFn : GraphFunctionBelow (mu := mu) (lam := lam) A f p 𝒟) (i : mu) :
    DenseBelow p (DecidingSet A C f p i) := by
  intro r hr
  obtain ⟨H,hrH,hH⟩ := generic_through 𝒟 hcount r
  have hpH := hH.1.weakClosed hrH hr
  have hF := hFn H hH hpH
  obtain ⟨y,hy,_⟩ := hF.2 i.1 i.2
  let j : lam := ⟨y,graph_codomain hF hy⟩
  obtain ⟨q,hq,hdec⟩ := (decides_truth A C f i j 𝒟 hOld H hH).mp hy
  obtain ⟨s,_,hsq,hsr⟩ := hH.1.directed hq hrH
  exact ⟨s,⟨hsr.trans hr,j,mem_stronger A hsq hdec⟩,hsr⟩

/-- One actual condition below p cannot force two distinct old values. -/
theorem decision_unique (C : OldCoordinates A M mu lam) (f : N) (p : P)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (hcount : 𝒟.Countable)
    (hFn : GraphFunctionBelow (mu := mu) (lam := lam) A f p 𝒟)
    (i : mu) (j k : lam) (q : P) (hq : q ≤ p)
    (hj : Decides A C f i j q) (hk : Decides A C f i k q) : j = k := by
  obtain ⟨H,hqH,hH⟩ := generic_through 𝒟 hcount q
  have hpH := hH.1.weakClosed hqH hq
  have hF := hFn H hH hpH
  have hy := (decides_truth A C f i j 𝒟 hOld H hH).mpr ⟨q,hqH,hj⟩
  have hz := (decides_truth A C f i k 𝒟 hOld H hH).mpr ⟨q,hqH,hk⟩
  exact Subtype.ext (graph_unique hF i hy hz)

/-- Relative maximality in the real deciding set expressed by compatibility
of every member of that set with a member of the antichain. This is not
predensity in the entire cone: the latter is derived using density. -/
def MaximalIn (B W : Set P) : Prop :=
  B ⊆ W ∧ Antichain B ∧ ∀ q ∈ W, ∃ b ∈ B, Compatible q b

theorem maximalIn_iff (B W : Set P) :
    MaximalIn B W ↔ B ⊆ W ∧ Antichain B ∧
      ∀ q ∈ W, Antichain (insert q B) → q ∈ B := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro q hq hins
    obtain ⟨b,hb,hcomp⟩ := h.2.2 q hq
    by_cases he : q = b
    · exact he.symm ▸ hb
    · exact (hins (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hb) he hcomp).elim
  · rintro ⟨hsub,ha,hm⟩
    refine ⟨hsub,ha,?_⟩
    intro q hq
    by_contra hnone
    push Not at hnone
    have hne : q ∉ B := fun hqB => hnone q hqB ⟨q,le_rfl,le_rfl⟩
    have hins : Antichain (insert q B) := by
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with hxq|hxB
      · rcases Set.mem_insert_iff.mp hy with hyq|hyB
        · exact (hxy (hxq.trans hyq.symm)).elim
        · intro hc
          exact hnone y hyB (hxq ▸ hc)
      · rcases Set.mem_insert_iff.mp hy with hyq|hyB
        · rintro ⟨r,hrx,hry⟩
          exact hnone x hxB ⟨r,hyq ▸ hry,hrx⟩
        · exact ha hxB hyB hxy
    exact hne (hm q hq hins)

theorem predense_of_maximal {p : P} {B W : Set P} (hW : DenseBelow p W)
    (hB : MaximalIn B W) : Predense p B := by
  intro r hr
  obtain ⟨s,hs,hsr⟩ := hW r hr
  obtain ⟨b,hb,t,hts,htb⟩ := hB.2.2 s hs
  exact ⟨b,hb,t,hts.trans hsr,htb⟩

/-- External existence by the already checked actual Zorn construction.
This theorem cannot supply old-model availability of the chosen set. -/
theorem deciding_maximal_exists (C : OldCoordinates A M mu lam) (f : N) (p : P)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (hcount : 𝒟.Countable)
    (hFn : GraphFunctionBelow (mu := mu) (lam := lam) A f p 𝒟) (i : mu) :
    ∃ B, MaximalIn B (DecidingSet A C f p i) := by
  obtain ⟨B,hsub,ha,hpre⟩ := predense_antichain_of_dense (deciding_dense A C f p 𝒟 hOld hcount hFn i)
  exact ⟨B,hsub,ha,fun q hq => hpre q hq.1⟩

/-- The actual ZFSet subset of lam consisting of all values decided by
the selected antichain, not an assumed bound. -/
noncomputable def Candidate (C : OldCoordinates A M mu lam) (f : N) (i : mu)
    (B : Set P) : ZFSet.{u} :=
  lam.sep (fun y => ∃ j : lam, j.1 = y ∧ ∃ q ∈ B, Decides A C f i j q)

theorem candidate_mem (C : OldCoordinates A M mu lam) (f : N) (i : mu) (B : Set P)
    (j : lam) : j.1 ∈ Candidate A C f i B ↔ ∃ q ∈ B, Decides A C f i j q := by
  rw [Candidate,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,j',he,q,hq,hd⟩
    have hj : j' = j := Subtype.ext he
    exact ⟨q,hq,hj ▸ hd⟩
  · rintro ⟨q,hq,hd⟩
    exact ⟨j.2,j,rfl,q,hq,hd⟩

/-- The countability transferred from the actual selected antichain to
its decided values. Countability here is external; it is not a purported
internal old ccc certificate. -/
theorem candidate_countable (C : OldCoordinates A M mu lam) (f : N) (p : P)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (hcount : 𝒟.Countable)
    (hFn : GraphFunctionBelow (mu := mu) (lam := lam) A f p 𝒟)
    (i : mu) (B : Set P) (hB : MaximalIn B (DecidingSet A C f p i))
    (hcB : B.Countable) : (↑(Candidate A C f i B) : Set ZFSet.{u}).Countable := by
  letI : Countable B := hcB
  have hex (q : B) : ∃ j : lam, Decides A C f i j q.1 := (hB.1 q.2).2
  let w (q : B) : lam := Classical.choose (hex q)
  have hw (q : B) : Decides A C f i (w q) q.1 := Classical.choose_spec (hex q)
  apply (Set.countable_range (fun q : B => (w q).1)).mono
  intro y hy
  obtain ⟨_,j,he,q,hq,hd⟩ := ZFSet.mem_sep.mp hy
  have hj := decision_unique A C f p 𝒟 hOld hcount hFn i (w ⟨q,hq⟩) j q
    (hB.1 hq).1 (hw ⟨q,hq⟩) hd
  exact ⟨⟨q,hq⟩,(congrArg Subtype.val hj).trans he⟩

/-- For every generic containing p, the actual value lies in the antichain
candidate set; existence of a selected old antichain and its downward dense
requirement are explicit local facts. -/
theorem candidate_covers (C : OldCoordinates A M mu lam) (f : N) (p : P)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (hcount : 𝒟.Countable)
    (hFn : GraphFunctionBelow (mu := mu) (lam := lam) A f p 𝒟)
    (i : mu) (B : Set P) (hB : MaximalIn B (DecidingSet A C f p i))
    (hold : Downward B ∈ 𝒟) (G : Set P) (hG : Generic 𝒟 G) (hp : p ∈ G) :
    ∃! q : B, q.1 ∈ G := predense_antichain_unique_meet A hG hOld hp hB.2.1
      (predense_of_maximal (deciding_dense A C f p 𝒟 hOld hcount hFn i) hB) hold

theorem candidate_value_bound (C : OldCoordinates A M mu lam) (f : N) (p : P)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (hcount : 𝒟.Countable)
    (hFn : GraphFunctionBelow (mu := mu) (lam := lam) A f p 𝒟)
    (i : mu) (B : Set P) (hB : MaximalIn B (DecidingSet A C f p i))
    (hold : Downward B ∈ 𝒟) (G : Set P) (hG : Generic 𝒟 G) (hp : p ∈ G)
    (y : ZFSet.{u}) (hy : ZFSet.pair i.1 y ∈ value A G f) :
    y ∈ Candidate A C f i B := by
  obtain ⟨q,hq⟩ := (candidate_covers A C f p 𝒟 hOld hcount hFn i B hB hold G hG hp).exists
  obtain ⟨j,hj⟩ := (hB.1 q.2).2
  have hpair := (decides_truth A C f i j 𝒟 hOld G hG).mpr ⟨q.1,hq,hj⟩
  have he := graph_unique (hFn G hG hp) i hy hpair
  rw [he]
  exact (candidate_mem A C f i B j).mpr ⟨q.1,q.2,hj⟩

/-- Math Workspace anchor: h-8839d70ef4abac43

The actual external proof component of source 25.1, with local old
choices and their countability/downward dense-set availability explicit.
It never infers internal old ccc or old collection membership from external
countability or the external Zorn construction. -/
theorem coordinate_countable_bounds (C : OldCoordinates A M mu lam) (f : N) (p : P)
    (𝒟 : Set (Set P)) (hOld : OldAtomicRequirements A 𝒟) (hcount : 𝒟.Countable)
    (hFn : GraphFunctionBelow (mu := mu) (lam := lam) A f p 𝒟) :
    (∀ i : mu, DenseBelow p (DecidingSet A C f p i)) ∧
    (∀ i : mu, ∀ j k : lam, ∀ q ≤ p, Decides A C f i j q → Decides A C f i k q → j = k) ∧
    (∀ i : mu, ∃ B, MaximalIn B (DecidingSet A C f p i)) ∧
    (∀ B : mu → Set P, (∀ i, MaximalIn (B i) (DecidingSet A C f p i)) →
      (∀ i, (B i).Countable) → (∀ i, Downward (B i) ∈ 𝒟) →
      (∀ i, Candidate A C f i (B i) ⊆ lam ∧
        (↑(Candidate A C f i (B i)) : Set ZFSet.{u}).Countable) ∧
      (∀ G, Generic 𝒟 G → p ∈ G → ∀ i : mu,
        (∃! q : B i, q.1 ∈ G) ∧ ∀ y, ZFSet.pair i.1 y ∈ value A G f →
          y ∈ Candidate A C f i (B i))) := by
  refine ⟨deciding_dense A C f p 𝒟 hOld hcount hFn,decision_unique A C f p 𝒟 hOld hcount hFn,
    deciding_maximal_exists A C f p 𝒟 hOld hcount hFn,?_⟩
  intro B hB hcB hold
  refine ⟨?_,?_⟩
  · intro i
    exact ⟨fun y hy => (ZFSet.mem_sep.mp hy).1,candidate_countable A C f p 𝒟 hOld hcount hFn i _ (hB i) (hcB i)⟩
  · intro G hG hp i
    exact ⟨candidate_covers A C f p 𝒟 hOld hcount hFn i _ (hB i) (hold i) G hG hp,
      candidate_value_bound A C f p 𝒟 hOld hcount hFn i _ (hB i) (hold i) G hG hp⟩

end MathLibrary.Logic.CCCDecidingAntichains
