import MathLibrary.Logic.CountablePartialFunctions
import MathLibrary.Logic.ManyCohenProfiles

namespace MathLibrary.Logic.CCCExamples

open Set ZFSet
open MathLibrary.Logic.FiniteFunctionCollapse (NatSet natSet_injective)
open MathLibrary.Logic.AtomicForcingTruth (Dense Generic)
open scoped Classical
universe u
variable {I : Type u}


/-- The actual fixed-slice partial graph, defined at every n on the
one chosen index and at no other point. -/
def sliceCondition (i : I) (b : ℕ → Bool) :
    CountablePartialFunctions.Condition (I × ℕ) Bool where
  graph := Set.range (fun n : ℕ => ((i,n),b n))
  single := by
    intro p x y hx hy
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    have hnm : n = m :=
      (congrArg (fun z : (I × ℕ) × Bool => z.1.2) hn).trans
        (congrArg (fun z : (I × ℕ) × Bool => z.1.2) hm).symm
    rw [← hnm] at hm
    exact (congrArg Prod.snd hn).symm.trans (congrArg Prod.snd hm)
  countable := by
    apply (Set.countable_range (fun n : ℕ => (i,n))).mono
    rintro z ⟨v,⟨n,rfl⟩,rfl⟩
    exact Set.mem_range_self n

theorem slice_domain (i : I) (b : ℕ → Bool) :
    CountablePartialFunctions.Domain (sliceCondition i b) = Set.range (fun n : ℕ => (i,n)) := by
  ext z
  constructor
  · rintro ⟨v,⟨n,rfl⟩,rfl⟩
    exact Set.mem_range_self n
  · rintro ⟨n,rfl⟩
    exact ⟨((i,n),b n),Set.mem_range_self n,rfl⟩

theorem slice_incompatible (i : I) {b c : ℕ → Bool} (h : b ≠ c) :
    ¬ ∃ r : CountablePartialFunctions.Condition (I × ℕ) Bool,
      CountablePartialFunctions.Stronger r (sliceCondition i b) ∧
      CountablePartialFunctions.Stronger r (sliceCondition i c) := by
  rintro ⟨r,hb,hc⟩
  apply h
  funext n
  exact r.single (i,n) (b n) (c n)
    (hb (Set.mem_range_self n)) (hc (Set.mem_range_self n))

theorem slice_injective (i : I) : Function.Injective (sliceCondition i) := by
  intro b c h
  by_contra hn
  exact slice_incompatible i hn ⟨sliceCondition i b, Set.Subset.rfl, h ▸ Set.Subset.rfl⟩

/-- Actual old real code, without identifying external countability of M
with the countable sequences available inside M. -/
noncomputable def realCode (b : ℕ → Bool) : ZFSet.{u} :=
  ManyCohenProfiles.ProfileSet (fun _ : PUnit.{u+1} => b) PUnit.unit

abbrev OldReal (M : ZFSet.{u}) := {b : ℕ → Bool // realCode.{u} b ∈ M}

noncomputable def sliceGraphCode (a : ZFSet.{u}) (b : ℕ → Bool) : ZFSet.{u} :=
  ZFSet.range (fun n : ULift.{u} ℕ => ZFSet.pair (ZFSet.pair a (NatSet n.down)) (ManyCohenProfiles.BitSet (b n.down)))

theorem sliceGraphCode_injective (a : ZFSet.{u}) : Function.Injective (sliceGraphCode a) := by
  intro b c he
  funext n
  have hmem : ZFSet.pair (ZFSet.pair a (NatSet n)) (ManyCohenProfiles.BitSet (b n))
      ∈ sliceGraphCode a c := he ▸ ZFSet.mem_range_self (f := fun n : ULift.{u} ℕ => ZFSet.pair (ZFSet.pair a (NatSet n.down)) (ManyCohenProfiles.BitSet (b n.down))) (ULift.up n)
  obtain ⟨m,hm⟩ := ZFSet.mem_range.mp hmem
  change ZFSet.pair (ZFSet.pair a (NatSet m.down)) (ManyCohenProfiles.BitSet (c m.down)) = _ at hm
  obtain ⟨hpair,hbit⟩ := ZFSet.pair_inj.mp hm
  have hmn := natSet_injective (ZFSet.pair_inj.mp hpair).2
  rw [hmn] at hbit
  exact (ManyCohenProfiles.bitSet_injective hbit).symm

def diagonal {M : ZFSet.{u}} (e : ℕ → OldReal M) : ℕ → Bool :=
  fun n => !(e n).1 n

/-- The diagonal is an actual missing branch in every permitted old
enumeration, provided the local old-model diagonal operation is available.
This does not infer outer uncountability of the old reals. -/
theorem diagonal_missing {M : ZFSet.{u}} (e : ℕ → OldReal M)
    (h : realCode (diagonal e) ∈ M) :
    ∃ b : OldReal M, ∀ n, e n ≠ b := by
  refine ⟨⟨diagonal e,h⟩,?_⟩
  intro n hn
  have he := congrArg (fun b : OldReal M => b.1 n) hn
  change (e n).1 n = !(e n).1 n at he
  cases h' : (e n).1 n <;> simp_all

/-- Math Workspace anchor: h-51164f4b214925d4

 Real old-family antichain: fixed countable domain, mutually
incompatible graphs, and the diagonal misses all old candidate lists.
The explicit local image/diagonal availability is exactly the old-set
boundary; no outer countability claim about a countable transitive M. -/
theorem countable_support_antichain_example (M a : ZFSet.{u}) (i : I)
    (P : Set (CountablePartialFunctions.Condition (I × ℕ) Bool))
    (hP : ∀ b : OldReal M, sliceCondition i b.1 ∈ P)
    (hFamily : ZFSet.range (fun b : ULift.{u} (OldReal M) => sliceGraphCode a b.down.1) ∈ M)
    (OldList : (ℕ → OldReal M) → Prop)
    (hDiag : ∀ e, OldList e → realCode (diagonal e) ∈ M) :
    let A := Set.range (fun b : OldReal M => sliceCondition i b.1)
    A ⊆ P ∧
    (∀ p ∈ A, CountablePartialFunctions.Domain p = Set.range (fun n : ℕ => (i,n))) ∧
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      ¬ ∃ r : CountablePartialFunctions.Condition (I × ℕ) Bool,
        CountablePartialFunctions.Stronger r p ∧ CountablePartialFunctions.Stronger r q) ∧
    ZFSet.range (fun b : ULift.{u} (OldReal M) => sliceGraphCode a b.down.1) ∈ M ∧
    (∀ e, OldList e → ∃ p ∈ A, ∀ n, sliceCondition i (e n).1 ≠ p) ∧
    (∀ e, OldList e → ∃ z ∈ ZFSet.range (fun b : ULift.{u} (OldReal M) => sliceGraphCode a b.down.1),
      ∀ n, sliceGraphCode a (e n).1 ≠ z) := by
  dsimp
  refine ⟨?_,?_,?_,hFamily,?_,?_⟩
  · rintro p ⟨b,rfl⟩
    exact hP b
  · rintro p ⟨b,rfl⟩
    exact slice_domain _ _
  · rintro p ⟨b,rfl⟩ q ⟨c,rfl⟩ hn
    apply slice_incompatible i
    intro hbc
    exact hn (congrArg (sliceCondition i) hbc)
  · intro e he
    obtain ⟨b,hb⟩ := diagonal_missing e (hDiag e he)
    exact ⟨sliceCondition i b.1,Set.mem_range_self b,fun n hh =>
      hb n (Subtype.ext (slice_injective i hh))⟩
  · intro e he
    obtain ⟨b,hb⟩ := diagonal_missing e (hDiag e he)
    exact ⟨sliceGraphCode a b.1,ZFSet.mem_range_self (f := fun b : ULift.{u} (OldReal M) => sliceGraphCode a b.down.1) (ULift.up b),fun n hh =>
      hb n (Subtype.ext (sliceGraphCode_injective a hh))⟩

/-- Math Workspace anchor: h-51164f4b214925d4

 A permitted old list of actual graph codes can be decoded to its
unique real branches. Under the explicit local inverse-image and
diagonal closure, no such list enumerates the old antichain. -/
theorem no_old_graph_enumeration (M a : ZFSet.{u})
    (OldList : (ℕ → OldReal M) → Prop)
    (OldGraphList : (ℕ → ZFSet.{u}) → Prop)
    (hDiag : ∀ e, OldList e → realCode (diagonal e) ∈ M)
    (hDecode : ∀ L e, OldGraphList L →
      (∀ n, L n = sliceGraphCode a (e n).1) → OldList e)
    (L : ℕ → ZFSet.{u}) (hL : OldGraphList L)
    (hRange : ∀ n, L n ∈ ZFSet.range (fun b : ULift.{u} (OldReal M) =>
      sliceGraphCode a b.down.1)) :
    ∃ z ∈ ZFSet.range (fun b : ULift.{u} (OldReal M) =>
      sliceGraphCode a b.down.1), ∀ n, L n ≠ z := by
  classical
  have hExists (n : ℕ) : ∃ b : OldReal M, L n = sliceGraphCode a b.1 := by
    obtain ⟨b,hb⟩ := ZFSet.mem_range.mp (hRange n)
    exact ⟨b.down,hb.symm⟩
  let e (n : ℕ) := Classical.choose (hExists n)
  have he (n : ℕ) : L n = sliceGraphCode a (e n).1 := Classical.choose_spec (hExists n)
  obtain ⟨b,hb⟩ := diagonal_missing e (hDiag e (hDecode L e hL he))
  refine ⟨sliceGraphCode a b.1,
    ZFSet.mem_range_self (f := fun b : ULift.{u} (OldReal M) =>
      sliceGraphCode a b.down.1) (ULift.up b),?_⟩
  intro n hh
  exact hb n (Subtype.ext (sliceGraphCode_injective a ((he n).symm.trans hh)))

-- Same reversed-inclusion order as the previously verified finite Boolean graph forcing.
open MathLibrary.Logic.DeltaSystems (Condition Stronger)
local instance conditionOrder : PartialOrder (Condition (I × ℕ)) where
  le := Stronger
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := Subtype.ext (Finset.Subset.antisymm h₂ h₁)

open MathLibrary.Logic.ManyCohenProfiles (Holds IsUnion ProfileSet profile_mem insertFresh)

noncomputable def oldBit (a : ZFSet.{u}) (n : ℕ) : Bool := decide (NatSet n ∈ a)

noncomputable def oldDiagonal (i : I) (a : ZFSet.{u}) : Set (Condition (I × ℕ)) :=
  {p | ∃ n, Holds p i n (!(oldBit a n))}

theorem old_diagonal_dense (i : I) (a : ZFSet.{u}) : Dense (oldDiagonal i a) := by
  classical
  intro p
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (p.1.image (fun z => z.1.2))
  have hf (b : Bool) : ¬ Holds p i n b :=
    fun hb => hn (Finset.mem_image.mpr ⟨((i,n),b),hb,rfl⟩)
  let q := insertFresh p i n (!(oldBit a n)) hf
  refine ⟨q,⟨n,?_⟩,?_⟩
  · exact Finset.mem_insert_self _ _
  · exact fun z hz => Finset.mem_insert_of_mem hz

/-- Math Workspace anchor: h-a13745da1021ea78

 The actual generic profile differs from each individual old real.
Only the individual old dense requirements, not an old enumeration of
all reals, are used. -/
theorem every_old_real_avoided (M : ZFSet.{u})
    (𝒟 : Set (Set (Condition (I × ℕ)))) (G : Set (Condition (I × ℕ)))
    (F : I → ℕ → Bool) (hG : Generic 𝒟 G) (hU : IsUnion G F) (i : I)
    (hOld : ∀ a ∈ M, a ⊆ ZFSet.omega → oldDiagonal i a ∈ 𝒟) :
    ∀ a ∈ M, a ⊆ ZFSet.omega → Dense (oldDiagonal i a) ∧ ProfileSet F i ≠ a := by
  intro a ha hs
  refine ⟨old_diagonal_dense i a,?_⟩
  intro he
  obtain ⟨p,hp,n,hn⟩ := hG.2 (oldDiagonal i a) (hOld a ha hs) (old_diagonal_dense i a)
  have hf := (hU i n (!(oldBit a n))).mpr ⟨p,hp,hn⟩
  have hb : F i n = true ↔ NatSet n ∈ a := by
    rw [← he]
    exact (profile_mem F i n).symm
  have hk : oldBit a n = true ↔ NatSet n ∈ a := by simp [oldBit]
  cases hb' : oldBit a n <;> cases hf' : F i n <;> simp_all

end MathLibrary.Logic.CCCExamples

#print axioms MathLibrary.Logic.CCCExamples.countable_support_antichain_example
#print axioms MathLibrary.Logic.CCCExamples.no_old_graph_enumeration
#print axioms MathLibrary.Logic.CCCExamples.every_old_real_avoided
