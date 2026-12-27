import MathLibrary.Logic.FormulaForcingExamples
import MathLibrary.Logic.ForcingSeparationPower
import MathLibrary.Logic.FiniteFunctionCollapse
import MathLibrary.Logic.ForcingWellorder

namespace MathLibrary.Logic.ForcingExtensionExamples

open Set Ordinal Order ZFSet
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth
open MathLibrary.Logic.ForcingOrdinalPreservation (CheckCodes check_value)
open MathLibrary.Logic.FiniteFunctionCollapse (NatSet mem_omega_iff natSet_injective)
open MathLibrary.Logic.AtomicForcingExamples (cohenOrder emptyCondition weakest singleBit)
open MathLibrary.Logic.CohenReal (Condition Holds Coordinate coordinate_dense)
open MathLibrary.Logic.FormulaForcingExamples (leastBitCondition laterOne later_one_dense)
attribute [local instance] cohenOrder
universe u

/-- The actual child set of the union name, with common strengthenings. -/
def UnionChildren {N P : Type u} [Preorder P] (A : Names N P) (a : N) : Set (N × P) :=
  {pr | ∃ σ r s, (σ,r) ∈ A.children a ∧ (pr.1,s) ∈ A.children σ ∧
    pr.2 ≤ r ∧ pr.2 ≤ s}

/-- Math Workspace anchor: h-1d24afa44db7a5a6 -/
theorem union_name_value {N P : Type u} [Preorder P] (A : Names N P)
    (G : Set P) (hG : IsFilter G) (a b : N)
    (hb : A.children b = UnionChildren A a) :
    value A G b = (value A G a).sUnion := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,q,hρ,hq,he⟩ := (mem_value A G b x).mp hx
    rw [hb] at hρ
    obtain ⟨σ,r,s,ha,hσ,hqr,hqs⟩ := hρ
    exact ZFSet.mem_sUnion.mpr ⟨value A G σ,
      (mem_value A G a _).mpr ⟨σ,r,ha,hG.weakClosed hq hqr,rfl⟩,
      (mem_value A G σ x).mpr ⟨ρ,s,hσ,hG.weakClosed hq hqs,he⟩⟩
  · intro hx
    obtain ⟨y,hy,hxy⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨σ,r,hσ,hr,he⟩ := (mem_value A G a y).mp hy
    rw [← he] at hxy
    obtain ⟨ρ,s,hρ,hs,he'⟩ := (mem_value A G σ x).mp hxy
    obtain ⟨q,hq,hqr,hqs⟩ := hG.directed hr hs
    exact (mem_value A G b x).mpr
      ⟨ρ,q,by rw [hb]; exact ⟨σ,r,s,hσ,hρ,hqr,hqs⟩,hq,he'⟩

private theorem cohen_top_mem {G : Set Condition} (hG : IsFilter G) :
    emptyCondition ∈ G := by
  obtain ⟨p,hp⟩ := hG.nonempty
  exact hG.weakClosed hp (weakest p)

/-- The actual least-later-one relation of a complete binary sequence. -/
def NextRel (c : ℕ → Bool) (n k : ℕ) : Prop :=
  n < k ∧ c k = true ∧ ∀ i, n < i → i < k → c i = false

noncomputable def NextGraph (c : ℕ → Bool) : ZFSet :=
  ZFSet.range fun pr : {p : ℕ × ℕ // NextRel c p.1 p.2} =>
    ZFSet.pair (NatSet pr.1.1) (NatSet pr.1.2)

private theorem next_graph_mem (c : ℕ → Bool) (n k : ℕ) :
    ZFSet.pair (NatSet n) (NatSet k) ∈ NextGraph c ↔ NextRel c n k := by
  constructor
  · intro h
    obtain ⟨pr,hpr⟩ := ZFSet.mem_range.mp h
    obtain ⟨hn,hk⟩ := ZFSet.pair_inj.mp hpr
    have hn' := natSet_injective hn
    have hk' := natSet_injective hk
    rw [← hn',← hk']
    exact pr.2
  · intro h
    exact ZFSet.mem_range.mpr ⟨⟨(n,k),h⟩,rfl⟩

private theorem next_unique (c : ℕ → Bool) (hex : ∀ n, ∃ k > n, c k = true) (n : ℕ) :
    ∃! k, NextRel c n k := by
  classical
  let k := Nat.find (hex n)
  have hk := Nat.find_spec (hex n)
  have hm : ∀ i, n < i → i < k → c i = false := by
    intro i hi hik
    cases h : c i
    · rfl
    · exact False.elim (not_le_of_gt hik (Nat.find_min' (hex n) ⟨hi,h⟩))
  refine ⟨k,⟨hk.1,hk.2,hm⟩,?_⟩
  intro j hj
  apply le_antisymm
  · by_contra! h
    exact Bool.false_ne_true ((hj.2.2 k hk.1 h).symm.trans hk.2)
  · exact Nat.find_min' (hex n) ⟨hj.1,hj.2.1⟩

theorem next_graph_function (c : ℕ → Bool) (hex : ∀ n, ∃ k > n, c k = true) :
    ZFSet.IsFunc ZFSet.omega ZFSet.omega (NextGraph c) := by
  constructor
  · intro x hx
    obtain ⟨pr,rfl⟩ := ZFSet.mem_range.mp hx
    exact ZFSet.pair_mem_prod.mpr
      ⟨(mem_omega_iff _).mpr ⟨pr.1.1,rfl⟩,(mem_omega_iff _).mpr ⟨pr.1.2,rfl⟩⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
    obtain ⟨k,hk,huniq⟩ := next_unique c hex n
    refine ⟨NatSet k,(next_graph_mem c n k).mpr hk,?_⟩
    intro y hy
    obtain ⟨pr,hpr⟩ := ZFSet.mem_range.mp hy
    obtain ⟨hn,hy'⟩ := ZFSet.pair_inj.mp hpr
    have hn' := natSet_injective hn
    have hr : NextRel c n pr.1.2 := hn' ▸ pr.2
    exact hy'.symm.trans (congrArg NatSet (huniq _ hr))

/-- Original exercise's exact name graph for the next occurrence function. -/
def NextGraphChildren {N : Type} (M : ZFSet) (check : M → N)
    (hpairs : ∀ n k : ℕ, ZFSet.pair (NatSet n) (NatSet k) ∈ M) : Set (N × Condition) :=
  {pr | ∃ n k : ℕ, n < k ∧ leastBitCondition n k pr.2 ∧
    pr.1 = check ⟨ZFSet.pair (NatSet n) (NatSet k),hpairs n k⟩}

theorem next_graph_name_value {N : Type} (A : Names N Condition)
    (M : ZFSet) (hM : M.IsTransitive) (G : Set Condition) (hG : IsFilter G)
    (check : M → N) (hc : CheckCodes A M emptyCondition check)
    (hpairs : ∀ n k : ℕ, ZFSet.pair (NatSet n) (NatSet k) ∈ M)
    (t : N) (ht : A.children t = NextGraphChildren M check hpairs)
    (c : ℕ → Bool) (hU : MathLibrary.Logic.CohenReal.IsUnion G c)
    (hF : G = MathLibrary.Logic.CohenReal.Fragments c) :
    value A G t = NextGraph c := by
  have hcheck (n k : ℕ) :
      value A G (check ⟨ZFSet.pair (NatSet n) (NatSet k),hpairs n k⟩) =
        ZFSet.pair (NatSet n) (NatSet k) :=
    check_value A M hM _ G (cohen_top_mem hG) check hc _
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,p,hρ,hp,he⟩ := (mem_value A G t x).mp hx
    rw [ht] at hρ
    obtain ⟨n,k,hnk,hbit,hρ⟩ := hρ
    change ρ = _ at hρ
    rw [hρ,hcheck] at he
    exact ZFSet.mem_range.mpr ⟨⟨(n,k),⟨hnk,(hU k true).mpr ⟨p,hp,hbit.1⟩,
      fun i hni hik => (hU i false).mpr ⟨p,hp,hbit.2 i hni hik⟩⟩⟩,he⟩
  · intro hx
    obtain ⟨pr,hpr⟩ := ZFSet.mem_range.mp hx
    obtain ⟨⟨n,k⟩,hn,hk,hm⟩ := pr
    let p : Condition := ⟨Finset.range (k+1),fun i => c i.1⟩
    have hFrag : MathLibrary.Logic.CohenReal.Fragment p c := fun _ _ h => h.choose_spec
    have hp : p ∈ G := by rw [hF]; exact hFrag
    have hbit : leastBitCondition n k p := by
      exact ⟨⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hk⟩,
        fun i hi hik => ⟨Finset.mem_range.mpr (hik.trans (Nat.lt_succ_self k)),hm i hi hik⟩⟩
    exact (mem_value A G t x).mpr ⟨check ⟨_,hpairs n k⟩,p,by rw [ht];exact ⟨n,k,hn,hbit,rfl⟩,
      hp,(hcheck n k).trans hpr⟩

/-- Exercise 24.3: actual graph name equals the entire functional
least-later-one relation, so the true graph belongs to the extension.
Math Workspace anchor: h-45d1f631a985589a -/
theorem cohen_next_graph_example {N : Type} (A : Names N Condition)
    (M : ZFSet) (hM : M.IsTransitive) (G : Set Condition) (𝒟 : Set (Set Condition))
    (hG : Generic 𝒟 G) (hcoord : ∀ n, Coordinate n ∈ 𝒟) (hLater : ∀ n, laterOne n ∈ 𝒟)
    (check : M → N) (hc : CheckCodes A M emptyCondition check)
    (hpairs : ∀ n k : ℕ, ZFSet.pair (NatSet n) (NatSet k) ∈ M)
    (t : N) (ht : A.children t = NextGraphChildren M check hpairs) :
    ∃ c : ℕ → Bool, MathLibrary.Logic.CohenReal.IsUnion G c ∧
      (∀ n, ∃! k, NextRel c n k) ∧ value A G t = NextGraph c ∧
      ZFSet.IsFunc ZFSet.omega ZFSet.omega (NextGraph c) ∧
      NextGraph c ∈ Extension A G := by
  have hG' : MathLibrary.Logic.CohenReal.Generic 𝒟 G :=
    ⟨⟨hG.1.nonempty,hG.1.weakClosed,hG.1.directed⟩,hG.2⟩
  obtain ⟨c,hc',_⟩ :=
    (MathLibrary.Logic.CohenReal.cohen_real_correspondence 𝒟 ∅ hcoord (by simp)).1 G hG'
  have hex (n : ℕ) : ∃ k > n, c k = true := by
    obtain ⟨p,hp,⟨k,hk,hbit⟩⟩ := hG.2 (laterOne n) (hLater n) (later_one_dense n)
    exact ⟨k,hk,(hc'.1 k true).mpr ⟨p,hp,hbit⟩⟩
  have he := next_graph_name_value A M hM G hG.1 check hc hpairs t ht c hc'.1 hc'.2.2
  exact ⟨c,hc'.1,next_unique c hex,he,next_graph_function c hex,he ▸ ZFSet.mem_range.mpr ⟨t,rfl⟩⟩

section Collapse

open MathLibrary.Logic.FiniteFunctionCollapse (CollapseChildren)

abbrev FC (α : Type u) := MathLibrary.Logic.FiniteFunctionCollapse.Condition α

def FirstRel {α : Type u} (c : ℕ → α) (a : α) (n : ℕ) : Prop :=
  c n = a ∧ ∀ m < n, c m ≠ a

def FirstCondition {α : Type u} (p : FC α) (a : α) (n : ℕ) : Prop :=
  MathLibrary.Logic.FiniteFunctionCollapse.Holds p n a ∧
    ∀ m < n, ∃ b ≠ a, MathLibrary.Logic.FiniteFunctionCollapse.Holds p m b

private theorem finite_collect {α : Type u} (G : Set (FC α)) (hG : IsFilter G)
    (c : ℕ → α) (hU : MathLibrary.Logic.FiniteFunctionCollapse.IsUnion G c)
    (s : Finset ℕ) :
    ∃ p ∈ G, ∀ i ∈ s, MathLibrary.Logic.FiniteFunctionCollapse.Holds p i (c i) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := hG.nonempty
    exact ⟨p,hp,by simp⟩
  | insert n s hn ih =>
    obtain ⟨p,hp,hps⟩ := ih
    obtain ⟨q,hq,hqn⟩ := (hU n (c n)).mp rfl
    obtain ⟨r,hr,hrp,hrq⟩ := hG.directed hp hq
    refine ⟨r,hr,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with he | hs
    · subst i
      exact hrq n (c n) hqn
    · exact hrp i (c i) (hps i hs)

private theorem firstRel_unique {α : Type u} (c : ℕ → α) (hs : Function.Surjective c) (a : α) :
    ∃! n, FirstRel c a n := by
  classical
  let n := Nat.find (hs a)
  exact ⟨n,⟨Nat.find_spec (hs a),fun m hm h => not_le_of_gt hm (Nat.find_min' (hs a) h)⟩,
    fun m hm => le_antisymm (le_of_not_gt (fun h => hm.2 n h (Nat.find_spec (hs a))))
      (Nat.find_min' (hs a) hm.1)⟩

/-- Actual earliest-index reverse-pair name for the finite-function collapse:
the pair is encoded with a true old check code, and a witnessing finite
condition decides the first occurrence, including all previous indices. -/
def FirstGraphChildren {α N : Type u} {M lam : ZFSet.{u}}
    (e : α ≃ lam) (check : M → N)
    (hpairs : ∀ a : α, ∀ n : ℕ, ZFSet.pair (e a).1 (NatSet n) ∈ M) :
    Set (N × FC α) :=
  {pr | ∃ a : α, ∃ n : ℕ, FirstCondition pr.2 a n ∧
    pr.1 = check ⟨ZFSet.pair (e a).1 (NatSet n),hpairs a n⟩}

theorem first_graph_name_members {α N : Type u} {M lam : ZFSet.{u}}
    (A : Names N (FC α)) (hM : M.IsTransitive) (e : α ≃ lam)
    (G : Set (FC α)) (hG : IsFilter G) (check : M → N)
    (hc : CheckCodes A M MathLibrary.Logic.FiniteFunctionCollapse.empty check)
    (hpairs : ∀ a : α, ∀ n : ℕ, ZFSet.pair (e a).1 (NatSet n) ∈ M)
    (g : N) (hg : A.children g = FirstGraphChildren e check hpairs)
    (c : ℕ → α) (hU : MathLibrary.Logic.FiniteFunctionCollapse.IsUnion G c) :
    ∀ z, z ∈ value A G g ↔
      ∃ a : α, ∃ n : ℕ, z = ZFSet.pair (e a).1 (NatSet n) ∧ FirstRel c a n := by
  obtain ⟨p,hp⟩ := hG.nonempty
  have ht := hG.weakClosed hp (MathLibrary.Logic.FiniteFunctionCollapse.le_empty p)
  have hv (a : α) (n : ℕ) : value A G (check ⟨ZFSet.pair (e a).1 (NatSet n),hpairs a n⟩) =
      ZFSet.pair (e a).1 (NatSet n) := check_value A M hM _ G ht check hc _
  intro z
  constructor
  · intro hz
    obtain ⟨ρ,r,hρ,hr,he⟩ := (mem_value A G g z).mp hz
    rw [hg] at hρ
    obtain ⟨a,n,hfirst,hρ⟩ := hρ
    change ρ = _ at hρ
    rw [hρ,hv] at he
    refine ⟨a,n,he.symm,(hU n a).mpr ⟨r,hr,hfirst.1⟩,?_⟩
    intro m hm
    obtain ⟨b,hba,hrb⟩ := hfirst.2 m hm
    exact fun h => hba (((hU m b).mpr ⟨r,hr,hrb⟩).symm.trans h)
  · rintro ⟨a,n,rfl,hrel⟩
    obtain ⟨q,hq,hqC⟩ := finite_collect G hG c hU (Finset.range (n+1))
    have hfirst : FirstCondition q a n := by
      refine ⟨hrel.1 ▸ hqC n (Finset.mem_range.mpr (Nat.lt_succ_self _)),?_⟩
      intro m hm
      exact ⟨c m,hrel.2 m hm,hqC m (Finset.mem_range.mpr (hm.trans (Nat.lt_succ_self _)))⟩
    exact (mem_value A G g _).mpr ⟨check ⟨_,hpairs a n⟩,q,by rw [hg];exact ⟨a,n,hfirst,rfl⟩,
      hq,hv a n⟩

/-- Exercise 24.5, true original collapse surjection and a second exact
name whose actual value is the earliest-index injection in the extension.
The actual old ordinal is retained unchanged; local old check/name
availability and generic dense requirements are explicit.
Math Workspace anchor: h-11ded43383ad3f2a -/
theorem collapse_injection_example {α N : Type u} [Nonempty α] {M lam : ZFSet.{u}}
    (A : Names N (FC α)) (hM : M.IsTransitive) (hLam : lam.IsOrdinal) (hLamM : lam ∈ M)
    (e : α ≃ lam) (G : Set (FC α)) (𝒟 : Set (Set (FC α))) (hG : Generic 𝒟 G)
    (hcoord : ∀ i, MathLibrary.Logic.FiniteFunctionCollapse.Coordinate i ∈ 𝒟)
    (hrange : ∀ a, MathLibrary.Logic.FiniteFunctionCollapse.RangeRequirement a ∈ 𝒟)
    (check : M → N) (hc : CheckCodes A M MathLibrary.Logic.FiniteFunctionCollapse.empty check)
    (hforward : ∀ n : ℕ, ∀ a : α, ZFSet.pair (NatSet n) (e a).1 ∈ M)
    (hreverse : ∀ a : α, ∀ n : ℕ, ZFSet.pair (e a).1 (NatSet n) ∈ M)
    (f g : N) (hf : A.children f = CollapseChildren e hforward check)
    (hg : A.children g = FirstGraphChildren e check hreverse) :
    ∃ c : ℕ → α, MathLibrary.Logic.FiniteFunctionCollapse.IsUnion G c ∧ Function.Surjective c ∧
      ZFSet.IsFunc ZFSet.omega lam (value A G f) ∧
      (∀ y ∈ lam, ∃ x ∈ ZFSet.omega, ZFSet.pair x y ∈ value A G f) ∧
      (∀ z, z ∈ value A G g ↔ ∃ a : α, ∃ n, z = ZFSet.pair (e a).1 (NatSet n) ∧ FirstRel c a n) ∧
      ZFSet.IsFunc lam ZFSet.omega (value A G g) ∧
      (∀ a b i, ZFSet.pair a i ∈ value A G g → ZFSet.pair b i ∈ value A G g → a = b) ∧
      value A G g ∈ Extension A G ∧ value A G (check ⟨lam,hLamM⟩) = lam ∧ lam.IsOrdinal := by
  obtain ⟨c,hc',_⟩ := MathLibrary.Logic.FiniteFunctionCollapse.generic_union 𝒟 G hcoord hrange hG
  obtain ⟨_,hfC,hfS⟩ := MathLibrary.Logic.FiniteFunctionCollapse.set_function A hM e hforward G hG.1
    check hc f hf c hc'.1 hc'.2
  have he := first_graph_name_members A hM e G hG.1 check hc hreverse g hg c hc'.1
  obtain ⟨p,hp⟩ := hG.1.nonempty
  have htop := hG.1.weakClosed hp (MathLibrary.Logic.FiniteFunctionCollapse.le_empty p)
  refine ⟨c,hc'.1,hc'.2,hfC,hfS,he,?_,?_,ZFSet.mem_range.mpr ⟨g,rfl⟩,
    check_value A M hM _ G htop check hc _,hLam⟩
  · constructor
    · intro z hz
      obtain ⟨a,n,rfl,_⟩ := (he z).mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨(e a).2,(mem_omega_iff _).mpr ⟨n,rfl⟩⟩
    · intro x hx
      let a := e.symm ⟨x,hx⟩
      have ha : (e a).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
      obtain ⟨n,hn,huniq⟩ := firstRel_unique c hc'.2 a
      refine ⟨NatSet n,(he _).mpr ⟨a,n,by rw [ha],hn⟩,?_⟩
      intro y hy
      obtain ⟨b,m,hpair,hm⟩ := (he _).mp hy
      obtain ⟨hb,hy'⟩ := ZFSet.pair_inj.mp hpair
      have hab : a = b := e.injective (Subtype.ext (ha.trans hb))
      subst b
      exact hy'.trans (congrArg NatSet (huniq m hm))
  · intro a b i ha hb
    obtain ⟨x,n,ha',hx⟩ := (he _).mp ha
    obtain ⟨y,m,hb',hy⟩ := (he _).mp hb
    obtain ⟨hae,hn⟩ := ZFSet.pair_inj.mp ha'
    obtain ⟨hbe,hm⟩ := ZFSet.pair_inj.mp hb'
    have hnm := natSet_injective (hn.symm.trans hm)
    subst m
    exact hae.trans ((congrArg (fun z : α => (e z).1) (hx.1.symm.trans hy.1)).trans hbe.symm)

end Collapse

section OldCohen

open MathLibrary.Logic.ForcingSeparationPower

private theorem oldNatMem (M : ZFSet) (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M)
    (n : ℕ) : NatSet n ∈ M :=
  hM.mem_trans ((mem_omega_iff _).mpr ⟨n,rfl⟩) hω

/-- Genuine old natural check codes via actual membership in ω. -/
noncomputable def natCheck {N : Type} (M : ZFSet) (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M)
    (check : M → N) (n : ℕ) : N := check ⟨NatSet n,oldNatMem M hM hω n⟩

private theorem natCheck_value {N : Type} (A : Names N Condition) (M : ZFSet)
    (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M)
    (check : M → N) (hc : CheckCodes A M emptyCondition check)
    (G : Set Condition) (hG : IsFilter G) (n : ℕ) :
    value A G (natCheck M hM hω check n) = NatSet n :=
  check_value A M hM _ G (cohen_top_mem hG) check hc _

/-- The actual bounded candidate root for the old ω check name. -/
def omegaCandidates {N : Type} (M : ZFSet) (hM : M.IsTransitive)
    (hω : ZFSet.omega ∈ M) (check : M → N) : Set (N × Condition) :=
  {pr | ∃ n : ℕ, pr.1 = natCheck M hM hω check n}

/-- The exact source Cohen subset name, as native ordinal-set elements
rather than binary graphs. -/
def cohenSubsetChildren {N : Type} (M : ZFSet) (hM : M.IsTransitive)
    (hω : ZFSet.omega ∈ M) (check : M → N) : Set (N × Condition) :=
  {pr | ∃ n : ℕ, Holds pr.2 n true ∧ pr.1 = natCheck M hM hω check n}

theorem omega_candidates_exact {N : Type} (A : Names N Condition) (M : ZFSet)
    (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M) (check : M → N)
    (hc : CheckCodes A M emptyCondition check) :
    Candidates A (check ⟨ZFSet.omega,hω⟩) = omegaCandidates M hM hω check := by
  ext pr
  constructor
  · rintro ⟨p,hp,_⟩
    rw [hc] at hp
    obtain ⟨b,hb,he⟩ := hp
    obtain ⟨n,hn⟩ := (mem_omega_iff b.1).mp hb
    have hb' : b = ⟨NatSet n,oldNatMem M hM hω n⟩ := Subtype.ext hn.symm
    exact ⟨n,(congrArg Prod.fst he).trans (congrArg check hb')⟩
  · rintro ⟨n,hn⟩
    refine ⟨emptyCondition,?_,weakest _⟩
    rw [hc]
    exact ⟨⟨NatSet n,oldNatMem M hM hω n⟩,(mem_omega_iff _).mpr ⟨n,rfl⟩,
      Prod.ext hn rfl⟩

/-- A binary sequence as its actual subset of the von Neumann naturals. -/
noncomputable def binarySubset (c : ℕ → Bool) : ZFSet :=
  ZFSet.range fun n : {i : ℕ // c i = true} => NatSet n.1

def oldSubsetSequences (M : ZFSet) : Set (ℕ → Bool) :=
  {c | binarySubset c ∈ M}

theorem cohen_subset_name_value {N : Type} (A : Names N Condition) (M : ZFSet)
    (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M) (check : M → N)
    (hc : CheckCodes A M emptyCondition check) (G : Set Condition) (hG : IsFilter G)
    (a : N) (ha : A.children a = cohenSubsetChildren M hM hω check)
    (c : ℕ → Bool) (hU : MathLibrary.Logic.CohenReal.IsUnion G c) :
    value A G a = binarySubset c := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    obtain ⟨ρ,p,hρ,hp,he⟩ := (mem_value A G a x).mp hx
    rw [ha] at hρ
    obtain ⟨n,hbit,hρ⟩ := hρ
    change ρ = _ at hρ
    rw [hρ,natCheck_value A M hM hω check hc G hG] at he
    exact ZFSet.mem_range.mpr ⟨⟨n,(hU n true).mpr ⟨p,hp,hbit⟩⟩,he⟩
  · intro hx
    obtain ⟨n,hn⟩ := ZFSet.mem_range.mp hx
    obtain ⟨p,hp,hbit⟩ := (hU n.1 true).mp n.2
    have hchild : (natCheck M hM hω check n.1,p) ∈ A.children a := by
      rw [ha]
      exact ⟨n.1,hbit,rfl⟩
    exact (mem_value A G a x).mpr ⟨natCheck M hM hω check n.1,p,hchild,hp,
      (natCheck_value A M hM hω check hc G hG n.1).trans hn⟩

noncomputable def OldOmegaPower (M : ZFSet) : ZFSet :=
  (ZFSet.omega.powerset).sep (fun x => x ∈ M)

/-- Exercise 24.2: actual bounded candidate set and the strict old/new
relative powerset comparison. Explicit old code and normalization
availability are local premises, not a powerset axiom conclusion.
Math Workspace anchor: h-760512a689364ae4 -/
theorem cohen_power_example {N : Type} (A : Names N Condition) (M : ZFSet)
    (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M) (check : M → N)
    (hc : CheckCodes A M emptyCondition check) (G : Set Condition)
    (𝒟 : Set (Set Condition)) (hG : Generic 𝒟 G)
    (hOld : OldFormulaRequirements A 𝒟) (hcoord : ∀ n, Coordinate n ∈ 𝒟)
    (hdiag : ∀ c ∈ oldSubsetSequences M, MathLibrary.Logic.CohenReal.Diagonal c ∈ 𝒟)
    (cohen power : N)
    (ha : A.children cohen = cohenSubsetChildren M hM hω check)
    (hNormalize : ∀ τ, ∃ b : N, A.children b =
      SeparationChildren A (check ⟨ZFSet.omega,hω⟩) memberFormula (fun _ => τ))
    (hpow : A.children power = PowerChildren A (check ⟨ZFSet.omega,hω⟩) emptyCondition) :
    Candidates A (check ⟨ZFSet.omega,hω⟩) = omegaCandidates M hM hω check ∧
    A.children cohen ⊆ Candidates A (check ⟨ZFSet.omega,hω⟩) ∧
    (cohen,emptyCondition) ∈ A.children power ∧
    value A G power = InternalPower A G (check ⟨ZFSet.omega,hω⟩) ∧
    OldOmegaPower M ⊆ value A G power ∧
    value A G cohen ∈ value A G power ∧ value A G cohen ∉ OldOmegaPower M ∧
    OldOmegaPower M ≠ value A G power := by
  have htop := cohen_top_mem hG.1
  have hCand := omega_candidates_exact A M hM hω check hc
  have hsub : A.children cohen ⊆ Candidates A (check ⟨ZFSet.omega,hω⟩) := by
    rw [ha,hCand]
    rintro pr ⟨n,_,hn⟩
    exact ⟨n,hn⟩
  have hcp : (cohen,emptyCondition) ∈ A.children power := by
    rw [hpow]
    exact ⟨hsub,rfl⟩
  have hp := internal_power_value A 𝒟 G hOld hG _ power emptyCondition htop hNormalize hpow
  have hωV := check_value A M hM _ G htop check hc ⟨ZFSet.omega,hω⟩
  have hG' : MathLibrary.Logic.CohenReal.Generic 𝒟 G :=
    ⟨⟨hG.1.nonempty,hG.1.weakClosed,hG.1.directed⟩,hG.2⟩
  obtain ⟨c,hc',_⟩ :=
    (MathLibrary.Logic.CohenReal.cohen_real_correspondence 𝒟 (oldSubsetSequences M) hcoord hdiag).1 G hG'
  have hcohen := cohen_subset_name_value A M hM hω check hc G hG.1 cohen ha c hc'.1
  have hn : value A G cohen ∉ M := by
    rw [hcohen]
    exact hc'.2.1
  have hmem : value A G cohen ∈ value A G power :=
    (mem_value A G power _).mpr ⟨cohen,emptyCondition,hcp,htop,rfl⟩
  have hnot : value A G cohen ∉ OldOmegaPower M := fun h => hn (ZFSet.mem_sep.mp h).2
  refine ⟨hCand,hsub,hcp,hp,?_,hmem,hnot,?_⟩
  · intro x hx
    obtain ⟨hx1,hxM⟩ := ZFSet.mem_sep.mp hx
    rw [hp]
    apply ZFSet.mem_sep.mpr
    refine ⟨?_,ZFSet.mem_range.mpr ⟨check ⟨x,hxM⟩,check_value A M hM _ G htop check hc _⟩⟩
    rwa [hωV]
  · intro he
    exact hnot (he.symm ▸ hmem)

/-- An indexed list of true labelled children; no information about
evaluation or uniqueness of selected values is assumed. -/
def ListedChildren {N P : Type u} {m : ℕ} (ρ : Fin m → N) (p : Fin m → P) :
    Set (N × P) := {pr | ∃ i, pr = (ρ i,p i)}

theorem listed_value {N P : Type u} (A : Names N P) (G : Set P) {m : ℕ}
    (a : N) (ρ : Fin m → N) (p : Fin m → P)
    (ha : A.children a = ListedChildren ρ p) (x : ZFSet.{u}) :
    x ∈ value A G a ↔ ∃ i, p i ∈ G ∧ value A G (ρ i) = x := by
  rw [mem_value]
  constructor
  · rintro ⟨σ,q,hσ,hq,he⟩
    rw [ha] at hσ
    obtain ⟨i,hi⟩ := hσ
    cases hi
    exact ⟨i,hq,he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨ρ i,p i,by rw [ha];exact ⟨i,rfl⟩,hi,he⟩

private theorem listed_two_value {N P : Type u} (A : Names N P) (G : Set P)
    (a b c : N) (p q : P)
    (ha : A.children a = ListedChildren (![b,c]) (![p,q])) (x : ZFSet.{u}) :
    x ∈ value A G a ↔ (p ∈ G ∧ value A G b = x) ∨ (q ∈ G ∧ value A G c = x) := by
  rw [listed_value A G a _ _ ha]
  constructor
  · rintro ⟨i,hi,he⟩
    fin_cases i
    · exact Or.inl ⟨hi,he⟩
    · exact Or.inr ⟨hi,he⟩
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

private theorem listed_three_value {N P : Type u} (A : Names N P) (G : Set P)
    (a b c d : N) (p q r : P)
    (ha : A.children a = ListedChildren (![b,c,d]) (![p,q,r])) (x : ZFSet.{u}) :
    x ∈ value A G a ↔ (p ∈ G ∧ value A G b = x) ∨ (q ∈ G ∧ value A G c = x) ∨
      (r ∈ G ∧ value A G d = x) := by
  rw [listed_value A G a _ _ ha]
  constructor
  · rintro ⟨i,hi,he⟩
    fin_cases i
    · exact Or.inl ⟨hi,he⟩
    · exact Or.inr (Or.inl ⟨hi,he⟩)
    · exact Or.inr (Or.inr ⟨hi,he⟩)
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

private theorem single_le_of_holds (p : Condition) (b : Bool) (h : Holds p 0 b) :
    p ≤ singleBit b := by
  rintro i a ⟨hi,he⟩
  have h0 : i = 0 := Finset.mem_singleton.mp hi
  change b = a at he
  subst i
  subst a
  exact h

private theorem split_zero {G : Set Condition} {𝒟 : Set (Set Condition)}
    (hG : Generic 𝒟 G) (hcoord : Coordinate 0 ∈ 𝒟) :
    singleBit false ∈ G ∨ singleBit true ∈ G := by
  obtain ⟨p,hp,hn⟩ := hG.2 (Coordinate 0) hcoord (coordinate_dense 0)
  change 0 ∈ p.dom at hn
  cases h : p.value ⟨0,hn⟩
  · exact Or.inl (hG.1.weakClosed hp (single_le_of_holds p false ⟨hn,h⟩))
  · exact Or.inr (hG.1.weakClosed hp (single_le_of_holds p true ⟨hn,h⟩))

private theorem split_disjoint {G : Set Condition} (hG : IsFilter G)
    (h0 : singleBit false ∈ G) (h1 : singleBit true ∈ G) : False := by
  obtain ⟨r,_,hr0,hr1⟩ := hG.directed h0 h1
  have h0' := hr0 0 false ⟨Finset.mem_singleton_self _,rfl⟩
  have h1' := hr1 0 true ⟨Finset.mem_singleton_self _,rfl⟩
  obtain ⟨h0a,h0b⟩ := h0'
  obtain ⟨h1a,h1b⟩ := h1'
  exact Bool.false_ne_true (h0b.symm.trans h1b)

/-- Exercise 24.1: the exact two-branch set-of-sets name, its shorter
union name, exact branch values, and true singleton separation.
Math Workspace anchor: h-1d24afa44db7a5a6 -/
theorem union_separation_example {N : Type} (A : Names N Condition) (M : ZFSet)
    (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M)
    (check : M → N) (hc : CheckCodes A M emptyCondition check)
    (G : Set Condition) (𝒟 : Set (Set Condition)) (hG : Generic 𝒟 G)
    (hOld : OldFormulaRequirements A 𝒟) (hcoord : Coordinate 0 ∈ 𝒟)
    (h01 : ({NatSet 0,NatSet 1} : ZFSet) ∈ M)
    (h12 : ({NatSet 1,NatSet 2} : ZFSet) ∈ M)
    (h1 : ({NatSet 1} : ZFSet) ∈ M)
    (a u raw : N)
    (ha : A.children a = ListedChildren (![check ⟨_,h01⟩,check ⟨_,h12⟩])
      (![singleBit false,singleBit true]))
    (hu : A.children u =
      ListedChildren (![natCheck M hM hω check 0,natCheck M hM hω check 1,natCheck M hM hω check 2])
        (![singleBit false,emptyCondition,singleBit true]))
    (hRaw : A.children raw = UnionChildren A a) :
    value A G u = (value A G a).sUnion ∧ value A G u = value A G raw ∧
    (singleBit false ∈ G → value A G u = {NatSet 0,NatSet 1}) ∧
    (singleBit true ∈ G → value A G u = {NatSet 1,NatSet 2}) ∧
    SeparatedValue A G u (.equal (0 : Fin 2) 1) (fun _ : Fin 1 => natCheck M hM hω check 1) =
      {NatSet 1} ∧
    (∀ b : N, A.children b = SeparationChildren A u (.equal (0 : Fin 2) 1)
      (fun _ : Fin 1 => natCheck M hM hω check 1) → value A G b = {NatSet 1}) ∧
    value A G (check ⟨_,h1⟩) = {NatSet 1} := by
  have htop := cohen_top_mem hG.1
  have hc01 := check_value A M hM _ G htop check hc ⟨_,h01⟩
  have hc12 := check_value A M hM _ G htop check hc ⟨_,h12⟩
  have hn (n : ℕ) := natCheck_value A M hM hω check hc G hG.1 n
  have hA0 : singleBit false ∈ G → value A G a = {{NatSet 0,NatSet 1}} := by
    intro h0
    have hnt : singleBit true ∉ G := split_disjoint hG.1 h0
    ext x
    rw [listed_two_value A G _ _ _ _ _ ha,hc01,hc12,ZFSet.mem_singleton]
    simp [h0,hnt,eq_comm]
  have hA1 : singleBit true ∈ G → value A G a = {{NatSet 1,NatSet 2}} := by
    intro h1'
    have hnf : singleBit false ∉ G := fun h => split_disjoint hG.1 h h1'
    ext x
    rw [listed_two_value A G _ _ _ _ _ ha,hc01,hc12,ZFSet.mem_singleton]
    simp [h1',hnf,eq_comm]
  have hU0 : singleBit false ∈ G → value A G u = {NatSet 0,NatSet 1} := by
    intro h0
    have hnt : singleBit true ∉ G := split_disjoint hG.1 h0
    ext x
    rw [listed_three_value A G _ _ _ _ _ _ _ hu,hn 0,hn 1,hn 2,ZFSet.mem_pair]
    simp [h0,hnt,htop,eq_comm]
  have hU1 : singleBit true ∈ G → value A G u = {NatSet 1,NatSet 2} := by
    intro h1'
    have hnf : singleBit false ∉ G := fun h => split_disjoint hG.1 h h1'
    ext x
    rw [listed_three_value A G _ _ _ _ _ _ _ hu,hn 0,hn 1,hn 2,ZFSet.mem_pair]
    simp [h1',hnf,htop,eq_comm]
  have he : value A G u = (value A G a).sUnion := by
    rcases split_zero hG hcoord with h0 | h1'
    · rw [hU0 h0,hA0 h0]
      ext x
      simp
    · rw [hU1 h1',hA1 h1']
      ext x
      simp
  have h1mem : NatSet 1 ∈ value A G u :=
    (listed_three_value A G _ _ _ _ _ _ _ hu _).mpr (Or.inr (Or.inl ⟨htop,hn 1⟩))
  have hsep : SeparatedValue A G u (.equal (0 : Fin 2) 1)
      (fun _ : Fin 1 => natCheck M hM hω check 1) = {NatSet 1} := by
    ext x
    rw [SeparatedValue,ZFSet.mem_sep,ZFSet.mem_singleton]
    change (x ∈ value A G u ∧ x = value A G (natCheck M hM hω check 1)) ↔ _
    rw [hn 1]
    exact ⟨And.right,fun h => ⟨h.symm ▸ h1mem,h⟩⟩
  exact ⟨he,he.trans (union_name_value A G hG.1 a raw hRaw).symm,hU0,hU1,hsep,
    fun b hb => (separation_value A 𝒟 G hOld hG u b _ _ hb).trans hsep,
    check_value A M hM _ G htop check hc _⟩

/-- Source exercise 24.4, indices 0,1,2, including repeated value 7. -/
def indexedValues : Fin 3 → ℕ := ![7,7,9]
def indexedConditions : Fin 3 → Condition := ![singleBit false,emptyCondition,singleBit true]

open MathLibrary.Logic.ForcingWellorder (PartialSurjection Minimum minimum_unique)

/-- The source's three conditional entries and the actual selected indexed
pairs. All branch memberships and first-index relations refer to true
ZFSet graphs with no assumption that every index is selected.
Math Workspace anchor: h-98e72409c114213c -/
theorem indexed_name_example {N : Type} (A : Names N Condition) (M : ZFSet)
    (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M)
    (check : M → N) (hc : CheckCodes A M emptyCondition check)
    (G : Set Condition) (hG : IsFilter G)
    (hpairs : ∀ i : Fin 3, ZFSet.pair (NatSet i.1) (NatSet (indexedValues i)) ∈ M)
    (a f : N)
    (ha : A.children a =
      ListedChildren (fun i => natCheck M hM hω check (indexedValues i)) indexedConditions)
    (hf : A.children f =
      ListedChildren (fun i => check ⟨ZFSet.pair (NatSet i.1) (NatSet (indexedValues i)),hpairs i⟩)
        indexedConditions) :
    PartialSurjection (NatSet 3) (value A G a) (value A G f) ∧
    (∀ y ∈ value A G a, ∃! i, i ∈ NatSet 3 ∧ Minimum (value A G f) i y) ∧
    (singleBit false ∈ G → value A G a = {NatSet 7} ∧
      value A G f = {ZFSet.pair (NatSet 0) (NatSet 7),ZFSet.pair (NatSet 1) (NatSet 7)} ∧
      Minimum (value A G f) (NatSet 0) (NatSet 7)) ∧
    (singleBit true ∈ G → value A G a = {NatSet 7,NatSet 9} ∧
      value A G f = {ZFSet.pair (NatSet 1) (NatSet 7),ZFSet.pair (NatSet 2) (NatSet 9)} ∧
      Minimum (value A G f) (NatSet 1) (NatSet 7) ∧
      Minimum (value A G f) (NatSet 2) (NatSet 9)) := by
  have htop := cohen_top_mem hG
  have hnames (i : Fin 3) :
      value A G (natCheck M hM hω check (indexedValues i)) = NatSet (indexedValues i) :=
    natCheck_value A M hM hω check hc G hG _
  have hpnames (i : Fin 3) :
      value A G (check ⟨ZFSet.pair (NatSet i.1) (NatSet (indexedValues i)),hpairs i⟩) =
        ZFSet.pair (NatSet i.1) (NatSet (indexedValues i)) :=
    check_value A M hM _ G htop check hc _
  have haV (x : ZFSet) : x ∈ value A G a ↔
      ∃ i : Fin 3, indexedConditions i ∈ G ∧ x = NatSet (indexedValues i) := by
    rw [listed_value A G a _ _ ha]
    simp only [hnames,eq_comm]
  have hfV (x : ZFSet) : x ∈ value A G f ↔
      ∃ i : Fin 3, indexedConditions i ∈ G ∧ x = ZFSet.pair (NatSet i.1) (NatSet (indexedValues i)) := by
    rw [listed_value A G f _ _ hf]
    simp only [hpnames,eq_comm]
  have hi (i : Fin 3) : NatSet i.1 ∈ NatSet 3 :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr i.2)
  have hPartial : PartialSurjection (NatSet 3) (value A G a) (value A G f) := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨i,hip,rfl⟩ := (hfV z).mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨hi i,(haV _).mpr ⟨i,hip,rfl⟩⟩
    · intro x y z hy hz
      obtain ⟨i,_,hyi⟩ := (hfV _).mp hy
      obtain ⟨j,_,hzj⟩ := (hfV _).mp hz
      obtain ⟨hx,hy'⟩ := ZFSet.pair_inj.mp hyi
      obtain ⟨hx',hz'⟩ := ZFSet.pair_inj.mp hzj
      have hij : i = j := Fin.ext (natSet_injective (hx.symm.trans hx'))
      subst j
      exact hy'.trans hz'.symm
    · intro y hy
      obtain ⟨i,hip,rfl⟩ := (haV y).mp hy
      exact ⟨NatSet i.1,hi i,(hfV _).mpr ⟨i,hip,rfl⟩⟩
  refine ⟨hPartial,?_,?_,?_⟩
  · exact minimum_unique (NatSet 3) (value A G a) (value A G f)
      (isOrdinal_toZFSet _) hPartial
  · intro h0
    have h1 : singleBit true ∉ G := fun h => split_disjoint hG h0 h
    have ha0 : value A G a = {NatSet 7} := by
      ext x
      rw [haV,ZFSet.mem_singleton]
      constructor
      · rintro ⟨i,hi',he⟩
        fin_cases i
        · exact he
        · exact he
        · exact False.elim (h1 hi')
      · exact fun h => ⟨0,h0,h⟩
    have hf0 : value A G f = {ZFSet.pair (NatSet 0) (NatSet 7),ZFSet.pair (NatSet 1) (NatSet 7)} := by
      ext z
      rw [hfV,ZFSet.mem_pair]
      constructor
      · rintro ⟨i,hi',he⟩
        fin_cases i
        · exact Or.inl he
        · exact Or.inr he
        · exact False.elim (h1 hi')
      · rintro (h|h)
        · exact ⟨0,h0,h⟩
        · exact ⟨1,htop,h⟩
    refine ⟨ha0,hf0,?_⟩
    refine ⟨(hfV _).mpr ⟨0,h0,rfl⟩,?_⟩
    intro j hj
    simp [NatSet] at hj
  · intro h1
    have h0 : singleBit false ∉ G := fun h => split_disjoint hG h h1
    have ha1 : value A G a = {NatSet 7,NatSet 9} := by
      ext x
      rw [haV,ZFSet.mem_pair]
      constructor
      · rintro ⟨i,hi',he⟩
        fin_cases i
        · exact False.elim (h0 hi')
        · exact Or.inl he
        · exact Or.inr he
      · rintro (h|h)
        · exact ⟨1,htop,h⟩
        · exact ⟨2,h1,h⟩
    have hf1 : value A G f = {ZFSet.pair (NatSet 1) (NatSet 7),ZFSet.pair (NatSet 2) (NatSet 9)} := by
      ext z
      rw [hfV,ZFSet.mem_pair]
      constructor
      · rintro ⟨i,hi',he⟩
        fin_cases i
        · exact False.elim (h0 hi')
        · exact Or.inl he
        · exact Or.inr he
      · rintro (h|h)
        · exact ⟨1,htop,h⟩
        · exact ⟨2,h1,h⟩
    refine ⟨ha1,hf1,⟨(hfV _).mpr ⟨1,htop,rfl⟩,?_⟩,
      ⟨(hfV _).mpr ⟨2,h1,rfl⟩,?_⟩⟩
    · intro j hj hp
      obtain ⟨i,hip,hpair⟩ := (hfV _).mp hp
      obtain ⟨hj',hv⟩ := ZFSet.pair_inj.mp hpair
      rw [hj'] at hj
      have hilt : i.1 < 1 := Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hj)
      have h0i : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hilt))
      subst i
      exact h0 hip
    · intro j hj hp
      obtain ⟨i,hip,hpair⟩ := (hfV _).mp hp
      obtain ⟨hj',hv⟩ := ZFSet.pair_inj.mp hpair
      rw [hj'] at hj
      have hi' : i.1 < 2 := Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hj)
      fin_cases i
      · exact h0 hip
      · have hV : 9 = 7 := natSet_injective hv
        omega
      · exact lt_irrefl 2 hi'

end OldCohen

end MathLibrary.Logic.ForcingExtensionExamples
