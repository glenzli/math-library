import MathLibrary.Logic.ForcingOrdinalPreservation
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Finset.Card

namespace MathLibrary.Logic.FiniteFunctionCollapse

open Set ZFSet Ordinal
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth (Extension)
open MathLibrary.Logic.ForcingOrdinalPreservation (CheckCodes check_value)
universe u
variable {α : Type u}

/-- Actual finite partial functions on the naturals, with no values outside
the domain as part of the condition. -/
structure Condition (α : Type u) where
  dom : Finset ℕ
  value : dom → α

def Holds (p : Condition α) (n : ℕ) (a : α) : Prop :=
  ∃ hn : n ∈ p.dom, p.value ⟨n,hn⟩ = a

def Stronger (q p : Condition α) : Prop := ∀ n a, Holds p n a → Holds q n a

private theorem holds_unique {p : Condition α} {n : ℕ} {a b : α}
    (ha : Holds p n a) (hb : Holds p n b) : a = b := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  exact ha.symm.trans hb

private theorem condition_ext {p q : Condition α} (h : ∀ n a, Holds p n a ↔ Holds q n a) : p = q := by
  have hd : p.dom = q.dom := by
    apply Finset.ext
    intro n
    constructor
    · intro hn
      exact ((h n (p.value ⟨n,hn⟩)).mp ⟨hn,rfl⟩).choose
    · intro hn
      exact ((h n (q.value ⟨n,hn⟩)).mpr ⟨hn,rfl⟩).choose
  cases p with
  | mk pd pv =>
    cases q with
    | mk qd qv =>
      change pd = qd at hd
      subst qd
      congr
      funext i
      obtain ⟨_,he⟩ := (h i.1 (pv i)).mp ⟨i.2,rfl⟩
      exact he.symm

/-- The actual forcing order is reverse extension of the graphs. -/
instance : PartialOrder (Condition α) where
  le := Stronger
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ n a h := h₁ n a (h₂ n a h)
  le_antisymm p q hpq hqp := condition_ext (fun n a => ⟨hqp n a,hpq n a⟩)

def empty : Condition α := ⟨∅,fun i => (Finset.notMem_empty i.1 i.2).elim⟩

theorem le_empty (p : Condition α) : p ≤ empty := by
  intro n a h
  exact (Finset.notMem_empty n h.choose).elim

private def extendAt (p : Condition α) (n : ℕ) (a : α) : Condition α :=
  ⟨insert n p.dom,fun i => if hi : i.1 ∈ p.dom then p.value ⟨i.1,hi⟩ else a⟩

private theorem extendAt_le (p : Condition α) (n : ℕ) (a : α) : extendAt p n a ≤ p := by
  intro m b h
  obtain ⟨hm,hb⟩ := h
  refine ⟨Finset.mem_insert_of_mem hm,?_⟩
  simpa [extendAt,hm] using hb

/-- Source totality and range dense sets, not just arbitrary subsets. -/
def Coordinate (n : ℕ) : Set (Condition α) := {p | n ∈ p.dom}
def RangeRequirement (a : α) : Set (Condition α) := {p | ∃ n, Holds p n a}

theorem coordinate_dense [Nonempty α] (n : ℕ) : Dense (Coordinate (α := α) n) := by
  intro p
  exact ⟨extendAt p n (Classical.choice ‹Nonempty α›),Finset.mem_insert_self n p.dom,extendAt_le _ _ _⟩

theorem range_dense (a : α) : Dense (RangeRequirement a) := by
  intro p
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset p.dom
  exact ⟨extendAt p n a,⟨n,Finset.mem_insert_self n p.dom,by simp [extendAt,hn]⟩,extendAt_le _ _ _⟩

def IsUnion (G : Set (Condition α)) (c : ℕ → α) : Prop :=
  ∀ n a, c n = a ↔ ∃ p ∈ G, Holds p n a

private theorem coordinate_witness [Nonempty α] (𝒟 : Set (Set (Condition α))) (G : Set (Condition α))
    (hcoord : ∀ n, Coordinate n ∈ 𝒟) (hG : Generic 𝒟 G) (n : ℕ) :
    ∃ a, ∃ p ∈ G, Holds p n a := by
  obtain ⟨p,hp,hn⟩ := hG.2 (Coordinate n) (hcoord n) (coordinate_dense n)
  exact ⟨p.value ⟨n,hn⟩,p,hp,hn,rfl⟩

/-- The genuine union of the directed finite graphs: existence and uniqueness
as a total surjection. No surjection is assumed as a parameter. -/
theorem generic_union [Nonempty α] (𝒟 : Set (Set (Condition α))) (G : Set (Condition α))
    (hcoord : ∀ n, Coordinate n ∈ 𝒟) (hrange : ∀ a, RangeRequirement a ∈ 𝒟)
    (hG : Generic 𝒟 G) : ∃! c : ℕ → α, IsUnion G c ∧ Function.Surjective c := by
  classical
  let c (n : ℕ) := Classical.choose (coordinate_witness 𝒟 G hcoord hG n)
  have hc (n : ℕ) : ∃ p ∈ G, Holds p n (c n) :=
    Classical.choose_spec (coordinate_witness 𝒟 G hcoord hG n)
  have hU : IsUnion G c := by
    intro n a
    constructor
    · intro he
      rw [← he]
      exact hc n
    · rintro ⟨p,hp,ha⟩
      obtain ⟨q,hq,hb⟩ := hc n
      obtain ⟨r,_,hrp,hrq⟩ := hG.1.directed hp hq
      exact holds_unique (hrq n _ hb) (hrp n _ ha)
  refine ⟨c,⟨hU,?_⟩,?_⟩
  · intro a
    obtain ⟨p,hp,n,hn⟩ := hG.2 (RangeRequirement a) (hrange a) (range_dense a)
    exact ⟨n,(hU n a).mpr ⟨p,hp,hn⟩⟩
  · intro d hd
    funext n
    exact (hd.1 n (c n)).mpr ((hU n (c n)).mp rfl)

/-- Actual von Neumann natural number and ω. Mathlib's ordinal-to-ZFSet
embedding gives real sets, with precisely the finite ordinals in ω. -/
noncomputable def NatSet (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private theorem natSet_eq_ofNat (n : ℕ) : NatSet.{u} n = ZFSet.mk (PSet.ofNat.{u} n) := by
  induction n with
  | zero => simp [NatSet,PSet.ofNat]; rfl
  | succ n ih =>
    rw [show NatSet.{u} (n+1) = insert (NatSet.{u} n) (NatSet.{u} n) by
      simp [NatSet,Ordinal.toZFSet_add_one],ih]
    rfl

theorem mem_omega_iff (x : ZFSet.{u}) : x ∈ ZFSet.omega ↔ ∃ n : ℕ, NatSet.{u} n = x := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := show ∃ n : ℕ, ZFSet.mk (PSet.ofNat.{u} n) = x from by
      induction x using Quotient.inductionOn with
      | _ a =>
        obtain ⟨⟨n⟩,hn⟩ := ZFSet.mk_mem_iff.mp (show ZFSet.mk a ∈ ZFSet.mk PSet.omega from h)
        exact ⟨n,ZFSet.sound hn.symm⟩
    exact ⟨n,(natSet_eq_ofNat n).trans hn⟩
  · rintro ⟨n,rfl⟩
    rw [natSet_eq_ofNat]
    exact ZFSet.mk_mem_iff.mpr ⟨⟨n⟩,PSet.Equiv.rfl⟩

theorem natSet_injective : Function.Injective (NatSet.{u}) := by
  intro n m h
  exact_mod_cast Ordinal.toZFSet_injective h

variable {N : Type u}
variable {lam M : ZFSet.{u}}

/-- Source graph name: every actual condition graph entry is encoded by the
check-name of the true old Kuratowski pair of its two coordinates. -/
def CollapseChildren (e : α ≃ ↥lam)
    (hpairs : ∀ n : ℕ, ∀ a : α, ZFSet.pair (NatSet n) (e a).1 ∈ M)
    (check : M → N) : Set (N × Condition α) :=
  {pr | ∃ (n : ℕ) (a : α), Holds pr.2 n a ∧
    pr.1 = check ⟨ZFSet.pair (NatSet n) (e a).1,hpairs n a⟩}

/-- Exact semantics of the source name, with the local old graph availability
as an explicit hypothesis. -/
theorem collapse_value (A : Names N (Condition α)) (hM : M.IsTransitive)
    (e : α ≃ ↥lam) (hpairs : ∀ n : ℕ, ∀ a : α, ZFSet.pair (NatSet n) (e a).1 ∈ M)
    (G : Set (Condition α)) (hG : IsFilter G) (check : M → N)
    (hc : CheckCodes A M empty check) (f : N)
    (hf : A.children f = CollapseChildren e hpairs check) :
    ∀ z, z ∈ value A G f ↔ ∃ (n : ℕ) (a : α), z = ZFSet.pair (NatSet n) (e a).1 ∧
      ∃ p ∈ G, Holds p n a := by
  obtain ⟨p,hp⟩ := hG.nonempty
  have ht : empty ∈ G := hG.weakClosed hp (le_empty p)
  have hcheck (n : ℕ) (a : α) : value A G (check ⟨_,hpairs n a⟩) =
      ZFSet.pair (NatSet n) (e a).1 := check_value A M hM empty G ht check hc _
  intro z
  rw [mem_value]
  constructor
  · rintro ⟨ρ,p,hρ,hp,hz⟩
    rw [hf] at hρ
    obtain ⟨n,a,ha,he⟩ := hρ
    change ρ = _ at he
    rw [he,hcheck] at hz
    exact ⟨n,a,hz.symm,p,hp,ha⟩
  · rintro ⟨n,a,hz,p,hp,ha⟩
    exact ⟨check ⟨_,hpairs n a⟩,p,by rw [hf]; exact ⟨n,a,ha,rfl⟩,hp,
      (hcheck n a).trans hz.symm⟩

/-- The actual graph is a genuine set-theoretic function ω → λ and covers
every member of λ, with the graph precisely equal to the total union. -/
theorem set_function (A : Names N (Condition α)) (hM : M.IsTransitive)
    (e : α ≃ ↥lam) (hpairs : ∀ n : ℕ, ∀ a : α, ZFSet.pair (NatSet n) (e a).1 ∈ M)
    (G : Set (Condition α)) (hG : IsFilter G) (check : M → N)
    (hc : CheckCodes A M empty check) (f : N)
    (hf : A.children f = CollapseChildren e hpairs check) (c : ℕ → α)
    (hU : IsUnion G c) (hsur : Function.Surjective c) :
    (∀ z, z ∈ value A G f ↔ ∃ n : ℕ, z = ZFSet.pair (NatSet n) (e (c n)).1) ∧
    ZFSet.IsFunc ZFSet.omega lam (value A G f) ∧
    ∀ y ∈ lam, ∃ x ∈ ZFSet.omega, ZFSet.pair x y ∈ value A G f := by
  have hgraph := collapse_value A hM e hpairs G hG check hc f hf
  have h (z) : z ∈ value A G f ↔ ∃ n : ℕ, z = ZFSet.pair (NatSet n) (e (c n)).1 := by
    constructor
    · intro hz
      obtain ⟨n,a,he,p,hp,ha⟩ := (hgraph z).mp hz
      rw [← (hU n a).mpr ⟨p,hp,ha⟩] at he
      exact ⟨n,he⟩
    · rintro ⟨n,rfl⟩
      obtain ⟨p,hp,ha⟩ := (hU n (c n)).mp rfl
      exact (hgraph _).mpr ⟨n,c n,rfl,p,hp,ha⟩
  refine ⟨h,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨n,rfl⟩ := (h z).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨(mem_omega_iff _).mpr ⟨n,rfl⟩,(e (c n)).2⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (mem_omega_iff x).mp hx
    refine ⟨(e (c n)).1,(h _).mpr ⟨n,rfl⟩,?_⟩
    intro y hy
    obtain ⟨m,he⟩ := (h _).mp hy
    obtain ⟨him,hym⟩ := ZFSet.pair_inj.mp he
    rw [← natSet_injective him] at hym
    exact hym
  · intro y hy
    obtain ⟨a,ha⟩ := e.surjective ⟨y,hy⟩
    obtain ⟨n,hn⟩ := hsur a
    exact ⟨NatSet n,(mem_omega_iff _).mpr ⟨n,rfl⟩,(h _).mpr ⟨n,by rw [hn,ha]⟩⟩

/-- Math Workspace anchor: h-326f1449935b61bf

Under the actual old dense-set requirements and local old name-code
availability, the collapse graph belongs to the genuine extension. The
old model's internal uncountability and old code construction are not
inferred from an external cardinal or external choice. -/
theorem finite_function_collapse [Nonempty α] (A : Names N (Condition α))
    (hM : M.IsTransitive) (hOmegaM : ZFSet.omega ∈ M) (hLamM : lam ∈ M) (hLam : lam.IsOrdinal)
    (e : α ≃ ↥lam) (hpairs : ∀ n : ℕ, ∀ a : α, ZFSet.pair (NatSet n) (e a).1 ∈ M)
    (𝒟 : Set (Set (Condition α))) (G : Set (Condition α))
    (hcoord : ∀ n, Coordinate n ∈ 𝒟) (hrange : ∀ a, RangeRequirement a ∈ 𝒟)
    (hG : Generic 𝒟 G) (check : M → N) (hc : CheckCodes A M empty check) (f : N)
    (hf : A.children f = CollapseChildren e hpairs check) :
    (∀ n, Dense (Coordinate (α := α) n)) ∧ (∀ a : α, Dense (RangeRequirement a)) ∧
    (∃! c : ℕ → α, IsUnion G c ∧ Function.Surjective c) ∧
    (∀ c : ℕ → α, IsUnion G c → Function.Surjective c →
      (∀ z, z ∈ value A G f ↔ ∃ n : ℕ, z = ZFSet.pair (NatSet n) (e (c n)).1)) ∧
    value A G f ∈ Extension A G ∧ ZFSet.omega ∈ Extension A G ∧ lam ∈ Extension A G ∧ lam.IsOrdinal ∧
    ZFSet.IsFunc ZFSet.omega lam (value A G f) ∧
    (∀ y ∈ lam, ∃ x ∈ ZFSet.omega, ZFSet.pair x y ∈ value A G f) := by
  have hU := generic_union 𝒟 G hcoord hrange hG
  obtain ⟨c,hcU⟩ := hU.exists
  obtain ⟨_,hFun,hSur⟩ := set_function A hM e hpairs G hG.1 check hc f hf c hcU.1 hcU.2
  obtain ⟨p,hp⟩ := hG.1.nonempty
  have ht : empty ∈ G := hG.1.weakClosed hp (le_empty p)
  have hωMem : ZFSet.omega ∈ Extension A G :=
    ZFSet.mem_range.mpr ⟨check ⟨_,hOmegaM⟩,check_value A M hM empty G ht check hc _⟩
  have hlMem : lam ∈ Extension A G :=
    ZFSet.mem_range.mpr ⟨check ⟨lam,hLamM⟩,check_value A M hM empty G ht check hc _⟩
  exact ⟨coordinate_dense,range_dense,hU,fun d hd hs =>
    (set_function A hM e hpairs G hG.1 check hc f hf d hd hs).1,
    ZFSet.mem_range_self (f := value A G) f,hωMem,hlMem,hLam,hFun,hSur⟩

end MathLibrary.Logic.FiniteFunctionCollapse
