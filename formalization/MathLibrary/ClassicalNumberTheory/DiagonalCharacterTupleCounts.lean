import MathLibrary.ClassicalNumberTheory.QuarticFermatJacobiNumerator
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- The genuinely finite set of ordered tuples of nonidentity elements
of the actual group. In the source the group is the index character group.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
noncomputable def diagonalTupleAll (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) : Finset (Fin r → G) := by
  classical
  exact Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset G).erase 1)

/-- The actual subset of the preceding tuples with product equal to one.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
noncomputable def diagonalTupleGood (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) : Finset (Fin r → G) := by
  classical
  exact (diagonalTupleAll G r).filter (fun f => (∏ i,f i)=1)

/-- The actual admissible prefixes, defined as a finite set difference.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
noncomputable def diagonalTuplePrefix (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) : Finset (Fin r → G) := by
  classical
  exact diagonalTupleAll G r \ diagonalTupleGood G r

/-- The original B_r as a genuine finite-set cardinality.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
noncomputable def diagonalTupleB (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) : ℕ := (diagonalTupleGood G r).card

/-- The genuine character conditions defining all nonidentity tuples.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_all_mem {G : Type*} [CommGroup G] [Fintype G]
    {r : ℕ} (f : Fin r → G) : f∈diagonalTupleAll G r ↔ ∀ i,f i≠1 := by
  classical
  simp [diagonalTupleAll]

/-- The actual tuple product restriction, including every coordinate.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_good_mem {G : Type*} [CommGroup G] [Fintype G]
    {r : ℕ} (f : Fin r → G) : f∈diagonalTupleGood G r ↔
      (∀ i,f i≠1) ∧ (∏ i,f i)=1 := by
  classical
  simp [diagonalTupleGood,diagonalTuple_all_mem]

/-- The genuine prefixes for which the inverse product supplies a legal
last nonidentity entry.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_prefix_mem {G : Type*} [CommGroup G] [Fintype G]
    {r : ℕ} (f : Fin r → G) :
    f∈diagonalTuplePrefix G r ↔
      (∀ i,f i≠1) ∧ (∏ i,f i)≠1 := by
  classical
  rw [diagonalTuplePrefix,Finset.mem_sdiff,diagonalTuple_all_mem,diagonalTuple_good_mem]
  tauto

/-- All nonidentity tuples have exactly the product cardinality in the
source: the actual finite coordinate set has size |G|−1.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_all_card (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) : (diagonalTupleAll G r).card=(Fintype.card G-1)^r := by
  classical
  rw [diagonalTupleAll,Fintype.card_piFinset_const,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]

/-- True bijection between valid prefixes and the actual product-one
tuples: append the inverse product, with inverse the actual initial
segment. This proves the counting recurrence rather than assuming it.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_completion_card (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) :
    (diagonalTuplePrefix G r).card=
      (diagonalTupleGood G (r+1)).card := by
  classical
  let i : (Fin r → G) → (Fin (r+1) → G) := fun f => Fin.snoc f (∏ j,f j)⁻¹
  let j : (Fin (r+1) → G) → (Fin r → G) := Fin.init
  apply Finset.card_nbij' i j
  · intro f hf
    obtain ⟨hn,hprod⟩ := (diagonalTuple_prefix_mem f).mp hf
    apply (diagonalTuple_good_mem (i f)).mpr
    refine ⟨?_,?_⟩
    · intro k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simpa only [i,Fin.snoc_last,inv_ne_one] using hprod
      · simpa only [i,Fin.snoc_castSucc] using hn l
    · rw [Fin.prod_univ_castSucc]
      simp only [i,Fin.snoc_castSucc,Fin.snoc_last,mul_inv_cancel]
  · intro f hf
    obtain ⟨hn,hprod⟩ := (diagonalTuple_good_mem f).mp hf
    apply (diagonalTuple_prefix_mem (j f)).mpr
    refine ⟨fun k => hn k.castSucc,?_⟩
    intro h
    rw [Fin.prod_univ_castSucc] at hprod
    have hi : (∏ k : Fin r,f k.castSucc)=1 := h
    rw [hi,one_mul] at hprod
    exact hn (Fin.last r) hprod
  · intro f _
    exact Fin.init_snoc _ _
  · intro f hf
    have hprod := ((diagonalTuple_good_mem f).mp hf).2
    rw [Fin.prod_univ_castSucc] at hprod
    have hlast : (∏ k : Fin r,f k.castSucc)⁻¹=f (Fin.last r) :=
      inv_eq_iff_mul_eq_one.mpr hprod
    dsimp only [i,j]
    rw [show (∏ k,Fin.init f k)⁻¹=f (Fin.last r) from hlast,Fin.snoc_init_self]

/-- The exact cardinal relation before subtraction, avoiding any loss of
information from natural-number truncation.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_card_add (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) : diagonalTupleB G (r+1)+diagonalTupleB G r=(Fintype.card G-1)^r := by
  classical
  have hs : diagonalTupleGood G r ⊆ diagonalTupleAll G r := by
    intro f hf
    exact (diagonalTuple_all_mem f).mpr ((diagonalTuple_good_mem f).mp hf).1
  have h : (diagonalTuplePrefix G r).card+(diagonalTupleGood G r).card=
      (diagonalTupleAll G r).card := Finset.card_sdiff_add_card_eq_card hs
  rw [diagonalTuple_completion_card,diagonalTuple_all_card] at h
  exact h

/-- The exact original recurrence for B.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_recurrence (G : Type*) [CommGroup G] [Fintype G]
    (r : ℕ) : diagonalTupleB G (r+1)=(Fintype.card G-1)^r-diagonalTupleB G r := by
  have h := diagonalTuple_card_add G r
  omega

/-- No nonidentity one-coordinate tuple can have product one.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_one (G : Type*) [CommGroup G] [Fintype G] :
    diagonalTupleB G 1=0 := by
  classical
  rw [diagonalTupleB,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨hn,hprod⟩ := (diagonalTuple_good_mem f).mp hf
  rw [Fin.prod_univ_one] at hprod
  exact hn 0 hprod

/-- The exact three source values. The last polynomial is interpreted
in the integers, as in the original arithmetic expression, rather than
using truncated intermediate natural subtraction.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_small (G : Type*) [CommGroup G] [Fintype G]
    (m : ℕ) (hm : Fintype.card G=m) (hm2 : 2≤m) :
    diagonalTupleB G 2=m-1 ∧
    diagonalTupleB G 3=(m-1)*(m-2) ∧
    (diagonalTupleB G 4:ℤ)=((m:ℤ)-1)*((m:ℤ)^2-3*(m:ℤ)+3) := by
  have hm1 : 1≤m := by omega
  have h2 := diagonalTuple_recurrence G 1
  rw [hm,diagonalTuple_one,pow_one,Nat.sub_zero] at h2
  have h2z : (diagonalTupleB G 2:ℤ)=(m:ℤ)-1 := by
    rw [h2,Int.ofNat_sub hm1]
    norm_num
  have h3nat : diagonalTupleB G 3+diagonalTupleB G 2=(m-1)^2 := by
    simpa only [hm] using diagonalTuple_card_add G 2
  have h3add : (diagonalTupleB G 3:ℤ)+(diagonalTupleB G 2:ℤ)=
      ((m-1:ℕ):ℤ)^2 := by exact_mod_cast h3nat
  rw [Int.ofNat_sub hm1] at h3add
  have h3z : (diagonalTupleB G 3:ℤ)=((m:ℤ)-1)*((m:ℤ)-2) := by
    linear_combination h3add-h2z
  have h3 : diagonalTupleB G 3=(m-1)*(m-2) := by
    have hc : (diagonalTupleB G 3:ℤ)=(((m-1)*(m-2):ℕ):ℤ) := by
      rw [Nat.cast_mul,Int.ofNat_sub hm1,Int.ofNat_sub hm2]
      exact h3z
    exact_mod_cast hc
  have h4nat : diagonalTupleB G 4+diagonalTupleB G 3=(m-1)^3 := by
    simpa only [hm] using diagonalTuple_card_add G 3
  have h4add : (diagonalTupleB G 4:ℤ)+(diagonalTupleB G 3:ℤ)=
      ((m-1:ℕ):ℤ)^3 := by exact_mod_cast h4nat
  rw [Int.ofNat_sub hm1] at h4add
  refine ⟨h2,h3,?_⟩
  linear_combination h4add-h3z

/-- The genuine two-parameter index in a group: both nonidentity and
their product nonidentity. This is the earlier Fermat correction index.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
noncomputable def diagonalPairIndex (G : Type*) [CommGroup G] [Fintype G] :
    Finset (G×G) := by
  classical
  exact Finset.univ.filter (fun c => c.1≠1 ∧ c.2≠1 ∧ c.1*c.2≠1)

/-- Membership in the genuine two-parameter index.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalPair_mem {G : Type*} [CommGroup G] [Fintype G] (c : G×G) :
    c∈diagonalPairIndex G ↔ c.1≠1 ∧ c.2≠1 ∧ c.1*c.2≠1 := by
  classical
  simp [diagonalPairIndex]

/-- The actual three-coordinate product-one tuples are in bijection
with the earlier two-character index; the third coordinate is uniquely
the inverse product, as asserted in the paired source answer.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalPair_card (G : Type*) [CommGroup G] [Fintype G] :
    (diagonalPairIndex G).card=diagonalTupleB G 3 := by
  classical
  have h : (diagonalTuplePrefix G 2).card=
      (diagonalPairIndex G).card := by
    apply Finset.card_equiv (finTwoArrowEquiv G)
    intro f
    rw [diagonalTuple_prefix_mem,diagonalPair_mem,Fin.forall_fin_two,Fin.prod_univ_two]
    exact and_assoc
  exact h.symm.trans (diagonalTuple_completion_card G 2)

/-- The actual subgroup of all native multiplicative characters whose
mth powers are trivial, with the inherited multiplication.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
noncomputable def diagonalCharGroup (K : Type*) [Field K] (m : ℕ) : Subgroup (MulChar K ℂ) :=
  (powMonoidHom m : MulChar K ℂ →* MulChar K ℂ).ker

/-- Its real cardinality is m when m divides the native field unit
group size. The native cyclic-kernel count and the already proved
complex character duality give this directly.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalCharGroup_card (K : Type*) [Field K] [Fintype K]
    (m : ℕ) (hm : m∣Nat.card K-1) : Nat.card (diagonalCharGroup K m)=m := by
  letI : IsCyclic (MulChar K ℂ) :=
    isCyclic_of_injective (quarticFermatCharDual K).toMonoidHom (quarticFermatCharDual K).injective
  have hc : Nat.card (MulChar K ℂ)=Nat.card K-1 :=
    (Nat.card_congr (quarticFermatCharDual K).toEquiv).trans (Nat.card_units (α:=K))
  rw [diagonalCharGroup,IsCyclic.card_powMonoidHom_ker,hc,Nat.gcd_eq_right hm]

/-- The literal earlier Fermat correction pair index over all native
characters, rather than a separately postulated index set.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
noncomputable def diagonalFermatPairs (K : Type*) [Field K] [Fintype K]
    (m : ℕ) : Finset (MulChar K ℂ×MulChar K ℂ) := by
  classical
  letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  exact Finset.univ.filter (fun c => c.1^m=1 ∧ c.2^m=1 ∧ c.1≠1 ∧ c.2≠1 ∧ c.1*c.2≠1)

/-- The literal pair belongs exactly under the precise original five
character constraints.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalFermatPairs_mem {K : Type*} [Field K] [Fintype K]
    (m : ℕ) (c : MulChar K ℂ×MulChar K ℂ) :
    c∈diagonalFermatPairs K m ↔
      c.1^m=1 ∧ c.2^m=1 ∧ c.1≠1 ∧ c.2≠1 ∧ c.1*c.2≠1 := by
  classical
  simp [diagonalFermatPairs]

/-- The native character-pair index is precisely the corresponding
subgroup pair index, by the actual coercion and its unique inverse.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalFermatPairs_subgroup_card (K : Type*) [Field K] [Fintype K]
    (m : ℕ) :
    letI : Fintype (diagonalCharGroup K m) := Fintype.ofFinite _
    (diagonalFermatPairs K m).card=(diagonalPairIndex (diagonalCharGroup K m)).card := by
  classical
  let G := diagonalCharGroup K m
  letI : Fintype G := Fintype.ofFinite _
  have hp : (diagonalPairIndex G).card=(diagonalFermatPairs K m).card := by
    apply Finset.card_nbij (fun c : G×G => ((c.1:MulChar K ℂ),(c.2:MulChar K ℂ)))
    · intro c hc
      obtain ⟨h1,h2,hp⟩ := (diagonalPair_mem c).mp hc
      apply (diagonalFermatPairs_mem m _).mpr
      exact ⟨c.1.property,c.2.property,fun h => h1 (Subtype.ext h),
        fun h => h2 (Subtype.ext h),fun h => hp (Subtype.ext h)⟩
    · intro c _ d _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro c hc
      obtain ⟨ha,hb,h1,h2,hp⟩ := (diagonalFermatPairs_mem m c).mp hc
      let a : G := ⟨c.1,ha⟩
      let b : G := ⟨c.2,hb⟩
      refine ⟨(a,b),?_,rfl⟩
      apply (diagonalPair_mem (a,b)).mpr
      exact ⟨fun h => h1 (congrArg Subtype.val h),fun h => h2 (congrArg Subtype.val h),
        fun h => hp (congrArg Subtype.val h)⟩
  exact hp.symm

/-- Original Exercise43.2: the actual native character group gives B2,
B3 and B4 as requested; the literal previous Fermat correction index
has exactly B3 terms. No geometric count or lifting formula is asserted.
Math Workspace anchor: h-57da9aa1bfc9be11 -/
theorem diagonalTuple_ex43_2 (K : Type*) [Field K] [Fintype K]
    (m : ℕ) (hm : m∣Nat.card K-1) (hm2 : 2≤m) :
    letI : Fintype (diagonalCharGroup K m) := Fintype.ofFinite _
    diagonalTupleB (diagonalCharGroup K m) 2=m-1 ∧
    diagonalTupleB (diagonalCharGroup K m) 3=(m-1)*(m-2) ∧
    (diagonalTupleB (diagonalCharGroup K m) 4:ℤ)=
      ((m:ℤ)-1)*((m:ℤ)^2-3*(m:ℤ)+3) ∧
    (diagonalFermatPairs K m).card=diagonalTupleB (diagonalCharGroup K m) 3 := by
  letI : Fintype (diagonalCharGroup K m) := Fintype.ofFinite _
  have hc : Fintype.card (diagonalCharGroup K m)=m := by
    rw [←Nat.card_eq_fintype_card,diagonalCharGroup_card K m hm]
  obtain ⟨h2,h3,h4⟩ := diagonalTuple_small (diagonalCharGroup K m) m hc hm2
  refine ⟨h2,h3,h4,?_⟩
  exact (diagonalFermatPairs_subgroup_card K m).trans (diagonalPair_card (diagonalCharGroup K m))

#check diagonalTupleAll
#print axioms diagonalTupleAll
#check diagonalTupleGood
#print axioms diagonalTupleGood
#check diagonalTuplePrefix
#print axioms diagonalTuplePrefix
#check diagonalTupleB
#print axioms diagonalTupleB
#check diagonalTuple_all_mem
#print axioms diagonalTuple_all_mem
#check diagonalTuple_good_mem
#print axioms diagonalTuple_good_mem
#check diagonalTuple_prefix_mem
#print axioms diagonalTuple_prefix_mem
#check diagonalTuple_all_card
#print axioms diagonalTuple_all_card
#check diagonalTuple_completion_card
#print axioms diagonalTuple_completion_card
#check diagonalTuple_card_add
#print axioms diagonalTuple_card_add
#check diagonalTuple_recurrence
#print axioms diagonalTuple_recurrence
#check diagonalTuple_one
#print axioms diagonalTuple_one
#check diagonalTuple_small
#print axioms diagonalTuple_small
#check diagonalPairIndex
#print axioms diagonalPairIndex
#check diagonalPair_mem
#print axioms diagonalPair_mem
#check diagonalPair_card
#print axioms diagonalPair_card
#check diagonalCharGroup
#print axioms diagonalCharGroup
#check diagonalCharGroup_card
#print axioms diagonalCharGroup_card
#check diagonalFermatPairs
#print axioms diagonalFermatPairs
#check diagonalFermatPairs_mem
#print axioms diagonalFermatPairs_mem
#check diagonalFermatPairs_subgroup_card
#print axioms diagonalFermatPairs_subgroup_card
#check diagonalTuple_ex43_2
#print axioms diagonalTuple_ex43_2

end MathLibrary.ClassicalNumberTheory
