import MathLibrary.Logic.CountablePartialFunctions
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Data.Set.Finite.Range

namespace MathLibrary.Logic.ExternalOmegaChain
open Set ZFSet Ordinal
open MathLibrary.Logic.CountablePartialFunctions
universe u v

private theorem cond_ext {I : Type u} {X : Type v} {p q : Condition I X}
    (h : p.graph = q.graph) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- The genuine finite finitePrefix of an external nonrepeating enumeration,
filled with a fixed value. -/
def finitePrefix {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X) (n : ℕ) : Condition I X where
  graph := {z | ∃ k < n, z = (e k,x₀)}
  single := by
    rintro i x y ⟨k,hk,he⟩ ⟨l,hl,he'⟩
    exact (congrArg Prod.snd he).trans (congrArg Prod.snd he').symm
  countable := by
    apply (Set.countable_range e).mono
    rintro i ⟨z,⟨k,hk,hz⟩,he⟩
    exact ⟨k,(congrArg Prod.fst hz).symm.trans he⟩

theorem prefix_graph_finite {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X) (n : ℕ) :
    (finitePrefix e x₀ n).graph.Finite := by
  have he : (finitePrefix e x₀ n).graph = Set.range (fun k : Fin n => (e k.1,x₀)) := by
    ext z
    change (∃ k < n,z = (e k,x₀)) ↔ ∃ k : Fin n, (e k.1,x₀) = z
    exact ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,hk⟩,h.symm⟩,fun ⟨k,h⟩ => ⟨k.1,k.2,h.symm⟩⟩
  rw [he]
  exact Set.finite_range _

theorem domain_iff {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X) (n : ℕ) (i : I) :
    i ∈ Domain (finitePrefix e x₀ n) ↔ ∃ k < n, i = e k := by
  constructor
  · rintro ⟨z,⟨k,hk,hz⟩,he⟩
    exact ⟨k,hk,he.symm.trans (congrArg Prod.fst hz)⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(e k,x₀),⟨k,hk,rfl⟩,rfl⟩

theorem fresh_prefix {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X) (n : ℕ) :
    e n ∉ Domain (finitePrefix e x₀ n) := by
  intro h
  obtain ⟨k,hk,he⟩ := (domain_iff e x₀ n _).mp h
  exact (Nat.ne_of_lt hk) (e.injective he).symm

theorem prefix_step {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X) (n : ℕ) :
    finitePrefix e x₀ (n+1) = insertAt (finitePrefix e x₀ n) (e n) x₀ (fresh_prefix e x₀ n) := by
  apply cond_ext
  ext z
  change (∃ k < n+1,z = (e k,x₀)) ↔ z ∈ insert (e n,x₀) {z' | ∃ k < n,z' = (e k,x₀)}
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨k,hk,hz⟩
    rcases (Nat.lt_succ_iff_lt_or_eq).mp hk with hl | rfl
    · exact Or.inr ⟨k,hl,hz⟩
    · exact Or.inl hz
  · rintro (rfl | ⟨k,hk,hz⟩)
    · exact ⟨n,Nat.lt_succ_self _,rfl⟩
    · exact ⟨k,Nat.lt_succ_of_lt hk,hz⟩

theorem descending_prefix {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X) :
    ∀ n, Stronger (finitePrefix e x₀ (n+1)) (finitePrefix e x₀ n) := by
  intro n
  rw [prefix_step e x₀ n]
  exact insertAt_stronger _ _ _ _

theorem prefix_allowed {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X)
    (P : Set (Condition I X)) (hempty : ∃ p ∈ P, p.graph = ∅) (hinsert : InsertClosed P) :
    ∀ n, finitePrefix e x₀ n ∈ P := by
  intro n
  induction n with
  | zero =>
    obtain ⟨p,hp,hg⟩ := hempty
    have he : finitePrefix e x₀ 0 = p := by
      apply cond_ext
      rw [hg]
      ext z
      simp [finitePrefix]
    exact he ▸ hp
  | succ n ih =>
    rw [prefix_step e x₀ n]
    exact hinsert _ ih _ _ _

theorem covers_all {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X)
    (q : Condition I X) (hq : ∀ n, Stronger q (finitePrefix e x₀ n)) : ∀ i, i ∈ Domain q := by
  intro i
  obtain ⟨n,rfl⟩ := e.surjective i
  exact ⟨(e n,x₀),hq (n+1) ⟨n,Nat.lt_succ_self _,rfl⟩,rfl⟩

theorem no_old_lower {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X)
    (P : Set (Condition I X)) (hfresh : Fresh P) :
    ¬ ∃ q ∈ P, ∀ n, Stronger q (finitePrefix e x₀ n) := by
  rintro ⟨q,hq,hlower⟩
  obtain ⟨i,hi⟩ := hfresh _ hq
  exact hi (covers_all e x₀ q hlower i)

theorem ambient_union_exact {I : Type u} {X : Type v} (e : ℕ ≃ I) (x₀ : X) (i : I) (x : X) :
    (i,x) ∈ (chainUnion (finitePrefix e x₀) (descending_prefix e x₀)).graph ↔ x = x₀ := by
  change (i,x) ∈ (⋃ n, (finitePrefix e x₀ n).graph) ↔ x = x₀
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨n,k,hk,h⟩
    exact congrArg Prod.snd h
  · rintro rfl
    obtain ⟨k,rfl⟩ := e.surjective i
    exact ⟨k+1,k,Nat.lt_succ_self _,rfl⟩

/-- The actual finite ZFSet graph formed from the external enumeration. -/
def prefixCode {δ X : ZFSet.{u}} (e : ℕ ≃ δ) (x₀ : X) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (ZFSet.pair (e n).1 x₀.1) (prefixCode e x₀ n)

theorem prefixCode_iff {δ X : ZFSet.{u}} (e : ℕ ≃ δ) (x₀ : X) (n : ℕ) (z : ZFSet.{u}) :
    z ∈ prefixCode e x₀ n ↔ ∃ k < n,z = ZFSet.pair (e k).1 x₀.1 := by
  induction n with
  | zero => simp [prefixCode]
  | succ n ih =>
    rw [prefixCode,ZFSet.mem_insert_iff,ih]
    constructor
    · rintro (rfl | ⟨k,hk,hz⟩)
      · exact ⟨n,Nat.lt_succ_self _,rfl⟩
      · exact ⟨k,Nat.lt_succ_of_lt hk,hz⟩
    · rintro ⟨k,hk,hz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
      · exact Or.inr ⟨k,hl,hz⟩
      · exact Or.inl hz

/-- Exact actual graph-code relation, not just a symbolic sequence. -/
def Encodes {δ X : ZFSet.{u}} (p : Condition δ X) (g : ZFSet.{u}) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ g ↔ ∃ i : δ, ∃ x : X, (i,x) ∈ p.graph ∧ z = ZFSet.pair i.1 x.1

theorem prefix_encoding {δ X : ZFSet.{u}} (e : ℕ ≃ δ) (x₀ : X) (n : ℕ) :
    Encodes (finitePrefix e x₀ n) (prefixCode e x₀ n) := by
  intro z
  rw [prefixCode_iff]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨e k,x₀,⟨k,hk,rfl⟩,rfl⟩
  · rintro ⟨i,x,⟨k,hk,h⟩,hz⟩
    cases h
    exact ⟨k,hk,hz⟩

/-- Only the finite graph operations used by the original proof. These
are explicit old membership closure, not ambient countability. -/
structure OldFiniteClosure (M : ZFSet.{u}) : Prop where
  empty : (∅ : ZFSet.{u}) ∈ M
  pair : ∀ a ∈ M, ∀ b ∈ M, ZFSet.pair a b ∈ M
  insert : ∀ a ∈ M, ∀ b ∈ M, insert a b ∈ M

theorem all_prefix_codes_old {M δ X : ZFSet.{u}} (hm : M.IsTransitive)
    (hδ : δ ∈ M) (hX : X ∈ M) (hc : OldFiniteClosure M) (e : ℕ ≃ δ) (x₀ : X) :
    ∀ n, prefixCode e x₀ n ∈ M := by
  intro n
  induction n with
  | zero => exact hc.empty
  | succ n ih =>
    exact hc.insert _ (hc.pair _ (hm.mem_trans (e n).2 hδ) _ (hm.mem_trans x₀.2 hX)) _ ih

/-- The actual set of all pairs of natural ordinal indices and finite
graph codes. Its membership in M is deliberately not inferred from
the individual members being old. -/
noncomputable def sequenceCode (g : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun n : ℕ => ZFSet.pair (n : Ordinal.{u}).toZFSet (g n))

theorem sequenceCode_iff (g : ℕ → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ sequenceCode g ↔ ∃ n : ℕ,z = ZFSet.pair (n : Ordinal.{u}).toZFSet (g n) := by
  rw [sequenceCode,ZFSet.mem_range]
  exact ⟨fun ⟨n,h⟩ => ⟨n,h.symm⟩,fun ⟨n,h⟩ => ⟨n,h.symm⟩⟩

theorem sequenceCode_value_iff (g : ℕ → ZFSet.{u}) (n : ℕ) (y : ZFSet.{u}) :
    ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ sequenceCode g ↔ y = g n := by
  rw [sequenceCode_iff]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.mp h
    have hk := Nat.cast_inj.mp (Ordinal.toZFSet_injective h₁)
    simpa [hk] using h₂
  · rintro rfl
    exact ⟨n,rfl⟩

/-- Old countable closure, restricted to actual, correctly coded old
descending chains. It does not quantify over arbitrary external sequences.
This is an explicit boundary for the old model's ZFC argument. -/
def OldChainLower (M : ZFSet.{u}) {δ X : ZFSet.{u}} (P : Set (Condition δ X)) : Prop :=
  ∀ (p : ℕ → Condition δ X) (g : ℕ → ZFSet.{u}), (∀ n, Encodes (p n) (g n)) →
    sequenceCode g ∈ M → (∀ n, p n ∈ P) → (∀ n, Stronger (p (n+1)) (p n)) →
    ∃ q ∈ P, ∀ n, Stronger q (p n)

/-- Math Workspace anchor: h-9e9c1b3ee01913e7
The actual externally enumerated finite graph chain and its precise old-code
obstruction, under explicit local old closure conditions. -/
theorem external_omega_chain {M δ X : ZFSet.{u}} (hm : M.IsTransitive)
    (hδ : δ ∈ M) (hδOrd : δ.IsOrdinal) (hX : X ∈ M) (hc : OldFiniteClosure M)
    (e : ℕ ≃ δ) (x₀ : X) (P : Set (Condition δ X))
    (hempty : ∃ p ∈ P, p.graph = ∅) (hinsert : InsertClosed P) (hfresh : Fresh P)
    (hold : OldChainLower M P) :
    (∀ n, (e n).1.IsOrdinal ∧ (finitePrefix e x₀ n).graph.Finite ∧ finitePrefix e x₀ n ∈ P ∧
      prefixCode e x₀ n ∈ M ∧ Encodes (finitePrefix e x₀ n) (prefixCode e x₀ n)) ∧
    (∀ n, Stronger (finitePrefix e x₀ (n+1)) (finitePrefix e x₀ n)) ∧
    (¬ ∃ q ∈ P, ∀ n, Stronger q (finitePrefix e x₀ n)) ∧
    (∀ i x, (i,x) ∈ (chainUnion (finitePrefix e x₀) (descending_prefix e x₀)).graph ↔ x = x₀) ∧
    chainUnion (finitePrefix e x₀) (descending_prefix e x₀) ∉ P ∧
    (∀ (n : ℕ) y,ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ sequenceCode (prefixCode e x₀) ↔
      y = prefixCode e x₀ n) ∧
    sequenceCode (prefixCode e x₀) ∉ M := by
  have hp := prefix_allowed e x₀ P hempty hinsert
  have hn := no_old_lower e x₀ P hfresh
  refine ⟨fun n => ⟨hδOrd.mem (e n).2,prefix_graph_finite e x₀ n,hp n,all_prefix_codes_old hm hδ hX hc e x₀ n,
    prefix_encoding e x₀ n⟩,descending_prefix e x₀,hn,ambient_union_exact e x₀,?_,
    sequenceCode_value_iff (prefixCode e x₀),?_⟩
  · intro h
    obtain ⟨i,hi⟩ := hfresh _ h
    exact hi ⟨(i,x₀),(ambient_union_exact e x₀ i x₀).mpr rfl,rfl⟩
  · intro h
    exact hn (hold (finitePrefix e x₀) (prefixCode e x₀) (prefix_encoding e x₀) h hp (descending_prefix e x₀))

end MathLibrary.Logic.ExternalOmegaChain
