import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.Logic.CardinalExamples

open Set ZFSet Ordinal Cardinal Order
open scoped Classical
universe u

/-- Actual orbit sets of the text for f(n)=n+1, g(n)=2n. -/
def stage : ℕ → Set ℕ
  | 0 => Set.univ \ Set.range (fun b : ℕ => 2*b)
  | k+1 => (fun a : ℕ => 2*a+2) '' stage k

def W : Set ℕ := ⋃ k, stage k

def PowInput (n : ℕ) : Prop := ∃ k : ℕ, n+2 = 2^k

theorem stage_zero_odd (n : ℕ) : n ∈ stage 0 ↔ Odd n := by
  change (n ∈ Set.univ \ Set.range (fun b : ℕ => 2*b)) ↔ Odd n
  simp only [Set.mem_diff,Set.mem_univ,Set.mem_range,true_and]
  rw [← Nat.not_even_iff_odd,even_iff_exists_two_mul]
  exact not_congr (exists_congr (fun b => eq_comm))

theorem stage_exact (k n : ℕ) :
    n ∈ stage k ↔ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ n+2 = 2^k*m := by
  induction k generalizing n with
  | zero =>
    rw [stage_zero_odd]
    simp only [pow_zero,one_mul]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨n+2,by omega,⟨a+1,by omega⟩,rfl⟩
    · rintro ⟨m,hm,⟨a,ha⟩,hn⟩
      exact ⟨a-1,by omega⟩
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := h
      obtain ⟨m,hm,ho,he⟩ := (ih a).mp ha
      refine ⟨m,hm,ho,?_⟩
      change 2*a+2+2 = _
      rw [pow_succ,mul_assoc,mul_comm 2 m,←mul_assoc,mul_comm (2^k*m) 2,←he]
      omega
    · rintro ⟨m,hm,ho,he⟩
      let a := 2^k*m-2
      have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
      have hpm : 3 ≤ 2^k*m := hm.trans (by simpa using Nat.mul_le_mul_right m hp)
      have ha : a+2 = 2^k*m := by omega
      have hstage := (ih a).mpr ⟨m,hm,ho,ha⟩
      have h : n = 2*a+2 := by
        rw [pow_succ,mul_assoc,mul_comm 2 m,←mul_assoc,mul_comm (2^k*m) 2,←ha] at he
        omega
      exact ⟨a,hstage,h.symm⟩

theorem odd_ge_three_not_dvd_pow_two {m k : ℕ} (hm : 3 ≤ m) (ho : Odd m) :
    ¬ m ∣ 2^k := by
  intro hd
  obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases j with
  | zero => simp at he; omega
  | succ j =>
    have hEven : Even m := ⟨2^j,by rw [he,pow_succ]; omega⟩
    exact (Nat.not_even_iff_odd.mpr ho) hEven

theorem W_exact (n : ℕ) : n ∈ W ↔ ¬ PowInput n := by
  constructor
  · intro hn
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hn
    obtain ⟨m,hm,ho,he⟩ := (stage_exact k n).mp hk
    rintro ⟨l,hl⟩
    exact odd_ge_three_not_dvd_pow_two hm ho ⟨2^k,by rw [←hl,he,mul_comm]⟩
  · intro hn
    obtain ⟨k,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (show n+2 ≠ 0 by omega)
    have hm : 3 ≤ m := by
      by_contra hh
      have h1 : m = 1 := by rcases ho with ⟨a,ha⟩; omega
      exact hn ⟨k,by simpa [h1] using he⟩
    exact Set.mem_iUnion.mpr ⟨k,(stage_exact k n).mpr ⟨m,hm,ho,he⟩⟩

theorem complement_even {n : ℕ} (hn : n ∉ W) : Even n := by
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  exact hn (Set.mem_iUnion.mpr ⟨0,(stage_zero_odd n).mpr ho⟩)

theorem doubled_mem_W (b : ℕ) : 2*b ∈ W ↔ ∃ a ∈ W, a+1=b := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    cases k with
    | zero =>
      have ho := (stage_zero_odd (2*b)).mp hk
      rcases ho with ⟨a,ha⟩
      omega
    | succ k =>
      obtain ⟨a,ha,he⟩ := hk
      change 2*a+2 = 2*b at he
      exact ⟨a,Set.mem_iUnion.mpr ⟨k,ha⟩,by omega⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨k+1,⟨a,hk,by change 2*a+2 = 2*(a+1); omega⟩⟩

noncomputable def cbMap (n : ℕ) : ℕ := if n ∈ W then n+1 else n/2

theorem cbMap_bijective : Function.Bijective cbMap := by
  classical
  constructor
  · intro a b he
    by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
    · simp [cbMap,ha,hb] at he
      omega
    · have h := complement_even hb
      simp [cbMap,ha,hb] at he
      have h2 : b = 2*(a+1) := by rcases h with ⟨t,ht⟩; omega
      exact (hb (h2.symm ▸ (doubled_mem_W (a+1)).mpr ⟨a,ha,rfl⟩)).elim
    · have h := complement_even ha
      simp [cbMap,ha,hb] at he
      have h2 : a = 2*(b+1) := by rcases h with ⟨t,ht⟩; omega
      exact (ha (h2.symm ▸ (doubled_mem_W (b+1)).mpr ⟨b,hb,rfl⟩)).elim
    · obtain ⟨r,hr⟩ := complement_even ha
      obtain ⟨s,hs⟩ := complement_even hb
      simp [cbMap,ha,hb] at he
      omega
  · intro b
    by_cases h : ∃ a ∈ W, a+1=b
    · obtain ⟨a,ha,rfl⟩ := h
      exact ⟨a,by simp [cbMap,ha]⟩
    · have hn : 2*b ∉ W := fun w => h ((doubled_mem_W b).mp w)
      exact ⟨2*b,by simp [cbMap,hn]⟩

theorem cbMap_formula (n : ℕ) :
    cbMap n = if PowInput n then n/2 else n+1 := by
  classical
  by_cases h : n ∈ W
  · simp [cbMap,h,(W_exact n).mp h]
  · have hp : PowInput n := by by_contra hn; exact h ((W_exact n).mpr hn)
    simp [cbMap,h,hp]

theorem notPow3 : ¬ PowInput 1 := by
  rintro ⟨k,h⟩
  have hk : k < 3 := by have ht : k < 2^k := Nat.lt_two_pow_self; omega
  interval_cases k <;> norm_num at h
theorem notPow5 : ¬ PowInput 3 := by
  rintro ⟨k,h⟩
  have hk : k < 5 := by have ht : k < 2^k := Nat.lt_two_pow_self; omega
  interval_cases k <;> norm_num at h
theorem notPow6 : ¬ PowInput 4 := by
  rintro ⟨k,h⟩
  have hk : k < 6 := by have ht : k < 2^k := Nat.lt_two_pow_self; omega
  interval_cases k <;> norm_num at h
theorem notPow7 : ¬ PowInput 5 := by
  rintro ⟨k,h⟩
  have hk : k < 7 := by have ht : k < 2^k := Nat.lt_two_pow_self; omega
  interval_cases k <;> norm_num at h
theorem notPow9 : ¬ PowInput 7 := by
  rintro ⟨k,h⟩
  have hk : k < 9 := by have ht : k < 2^k := Nat.lt_two_pow_self; omega
  interval_cases k <;> norm_num at h

/-- Math Workspace anchor: h-a77de9e18e3aded0

 Actual orbit construction, closed form, bijection and all requested values. -/
theorem cb_orbit_example :
    (∀ k n, n ∈ stage k ↔ ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ n+2 = 2^k*m) ∧
    (∀ n, n ∈ W ↔ ¬ PowInput n) ∧
    (∀ n, cbMap n = if PowInput n then n/2 else n+1) ∧
    Function.Bijective cbMap ∧
    [cbMap 0, cbMap 1, cbMap 2, cbMap 3, cbMap 4, cbMap 5, cbMap 6, cbMap 7] =
    [0,2,1,4,5,6,3,8] := by
  classical
  have h0 : PowInput 0 := ⟨1,by decide⟩
  have h2 : PowInput 2 := ⟨2,by decide⟩
  have h6 : PowInput 6 := ⟨3,by decide⟩
  refine ⟨stage_exact,W_exact,cbMap_formula,cbMap_bijective,?_⟩
  simp only [cbMap_formula,h0,h2,h6,notPow3,notPow5,notPow6,notPow7,notPow9,if_true,if_false]

/-- Actual ambient Hartogs boundary represented via the least ordinal of
the successor cardinal. This is an external Mathlib cardinal model,
not a claimed ZF proof independent of choice. -/
noncomputable def hartogs (A : ZFSet.{u}) : Ordinal.{u} := (succ A.card).ord

theorem hartogs_characterization (A : ZFSet.{u}) (o : Ordinal.{u}) :
    o < hartogs A ↔ Nonempty (↥o.toZFSet ↪ A) := by
  rw [hartogs,Cardinal.lt_ord,Order.lt_succ_iff,← Cardinal.lift_le.{u+1},
    ← ZFSet.cardinalMk_coe_sort,← Ordinal.card_toZFSet,← ZFSet.cardinalMk_coe_sort,
    Cardinal.le_def]

theorem hartogs_mem (A x : ZFSet.{u}) :
    x ∈ (hartogs A).toZFSet ↔ x.IsOrdinal ∧ Nonempty (↥x ↪ A) := by
  constructor
  · intro hx
    obtain ⟨o,ho,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨ZFSet.isOrdinal_toZFSet _,(hartogs_characterization A o).mp ho⟩
  · rintro ⟨hx,h⟩
    have he := hx.toZFSet_rank_eq
    exact Ordinal.mem_toZFSet_iff.mpr ⟨x.rank,(hartogs_characterization A _).mpr (he.symm ▸ h),he⟩

/-- Math Workspace anchor: h-b174b01dae4d7002

 Exact boundary on finite and equinumerous genuine sets, including empty.
The actual ordinal representing the boundary does not embed in the set. -/
theorem hartogs_finite_example :
    (∀ (A : ZFSet.{u}) (o : Ordinal.{u}), o < hartogs A ↔ Nonempty (↥o.toZFSet ↪ A)) ∧
    (∀ A x : ZFSet.{u}, x ∈ (hartogs A).toZFSet ↔ x.IsOrdinal ∧ Nonempty (↥x ↪ A)) ∧
    (∀ A : ZFSet.{u}, ¬ Nonempty (↥(hartogs A).toZFSet ↪ A)) ∧
    (∀ A : ZFSet.{u}, ∀ n : ℕ, A.card = (n : Cardinal.{u}) →
      hartogs A = ((n+1 : ℕ) : Ordinal.{u})) ∧
    hartogs (∅ : ZFSet.{u}) = 1 ∧
    (∀ A B : ZFSet.{u}, Nonempty (A ≃ B) → hartogs A = hartogs B) := by
  refine ⟨hartogs_characterization,hartogs_mem,?_,?_,?_,?_⟩
  · intro A hn
    exact lt_irrefl _ ((hartogs_characterization A _).mpr hn)
  · intro A n hn
    rw [hartogs,hn,Cardinal.succ_natCast,← Nat.cast_succ,Cardinal.ord_nat]
  · simp [hartogs,ZFSet.card_empty,Cardinal.ord_one]
  · intro A B h
    obtain ⟨e⟩ := h
    have he : A.card = B.card := by
      apply Cardinal.lift_injective.{u+1}
      rw [← ZFSet.cardinalMk_coe_sort,← ZFSet.cardinalMk_coe_sort]
      exact Cardinal.mk_congr e
    rw [hartogs,hartogs,he]

noncomputable def omegaHartogs : Ordinal.{u} := hartogs (ω : Ordinal.{u}).toZFSet

theorem omegaHartogs_countable (o : Ordinal.{u}) :
    o < omegaHartogs ↔ Countable (o.toZFSet : Type (u+1)) := by
  rw [omegaHartogs,hartogs,Cardinal.lt_ord,Order.lt_succ_iff,Ordinal.card_toZFSet,Ordinal.card_omega0]
  rw [← Cardinal.mk_le_aleph0_iff,ZFSet.cardinalMk_coe_sort,Ordinal.card_toZFSet,Cardinal.lift_le_aleph0]

theorem member_succ_ordinal (o : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ (succ o).toZFSet ↔ x = o.toZFSet ∨ x ∈ o.toZFSet := by
  rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one,ZFSet.mem_insert_iff]

/-- The source's actual successor injection: previous elements to e(x)+1,
new ordinal element to zero. -/
noncomputable def extendOrdinalEmbedding (o : Ordinal.{u}) (e : ↥o.toZFSet ↪ ℕ) :
    ↥(succ o).toZFSet ↪ ℕ where
  toFun x := if h : x.1 = o.toZFSet then 0
    else e ⟨x.1,((member_succ_ordinal o _).mp x.2).resolve_left h⟩+1
  inj' := by
    intro x y he
    by_cases hx : x.1 = o.toZFSet <;> by_cases hy : y.1 = o.toZFSet
    · exact Subtype.ext (hx.trans hy.symm)
    · simp [hx,hy] at he
    · simp [hx,hy] at he
    · have he' : e ⟨x.1,((member_succ_ordinal o _).mp x.2).resolve_left hx⟩ =
          e ⟨y.1,((member_succ_ordinal o _).mp y.2).resolve_left hy⟩ := by
        simpa only [dif_neg hx,dif_neg hy,Nat.add_right_cancel_iff] using he
      exact Subtype.ext (congrArg (fun z : ↥o.toZFSet => z.1) (e.injective he'))

theorem omegaHartogs_limit : IsSuccLimit (omegaHartogs.{u}) := by
  rw [isSuccLimit_iff,isSuccPrelimit_iff_succ_lt]
  constructor
  · have h0 : (0 : Ordinal.{u}) < omegaHartogs := by
      apply (omegaHartogs_countable 0).mpr
      rw [Ordinal.toZFSet_zero]
      letI : IsEmpty (↥(∅ : ZFSet.{u})) := ⟨fun x => ZFSet.notMem_empty _ x.2⟩
      infer_instance
    exact h0.ne.symm
  · intro o ho
    letI : Countable (↥o.toZFSet) := (omegaHartogs_countable o).mp ho
    obtain ⟨e,he⟩ := exists_injective_nat (↥o.toZFSet)
    letI : Countable (↥(succ o).toZFSet) := (extendOrdinalEmbedding o ⟨e,he⟩).injective.countable
    exact (omegaHartogs_countable _).mpr inferInstance

/-- For beta = sup_n succ(alpha_n), each actual member lies in at least one
successor level. The first such index gives a genuine natural number. -/
noncomputable def firstCoverIndex (a : ℕ → Ordinal.{u})
    (x : ↥(⨆ n, succ (a n)).toZFSet) : ℕ :=
  Nat.find (show ∃ n : ℕ, x.1.rank < succ (a n) from
    Ordinal.lt_iSup_iff.mp (by
      obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp x.2
      rw [←he,Ordinal.rank_toZFSet]
      exact ho))

theorem firstCoverIndex_spec (a : ℕ → Ordinal.{u}) (x : ↥(⨆ n, succ (a n)).toZFSet) :
    x.1 ∈ (succ (a (firstCoverIndex a x))).toZFSet := by
  have h := Nat.find_spec (show ∃ n : ℕ, x.1.rank < succ (a n) from
    Ordinal.lt_iSup_iff.mp (by
      obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp x.2
      rw [←he,Ordinal.rank_toZFSet]
      exact ho))
  exact Ordinal.mem_toZFSet_iff.mpr ⟨x.1.rank,h,by
    obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp x.2
    rw [←he,Ordinal.rank_toZFSet]⟩

theorem firstCoverIndex_min (a : ℕ → Ordinal.{u})
    (x : ↥(⨆ n, succ (a n)).toZFSet) (n : ℕ)
    (hx : x.1 ∈ (succ (a n)).toZFSet) : firstCoverIndex a x ≤ n := by
  unfold firstCoverIndex
  apply Nat.find_min'
  obtain ⟨o,ho,he⟩ := Ordinal.mem_toZFSet_iff.mp hx
  rw [←he,Ordinal.rank_toZFSet]
  exact ho

/-- Actual first-containing-index injection into Nat×Nat from the supplied
family of injections. Obtaining that family simultaneously is the
explicit countable-choice boundary. -/
noncomputable def coverEmbedding (a : ℕ → Ordinal.{u})
    (j : ∀ n : ℕ, ↥(succ (a n)).toZFSet ↪ ℕ) :
    ↥(⨆ n, succ (a n)).toZFSet ↪ ℕ × ℕ where
  toFun x := (firstCoverIndex a x,j (firstCoverIndex a x) ⟨x.1,firstCoverIndex_spec a x⟩)
  inj' := by
    intro x y he
    have hi := congrArg Prod.fst he
    change firstCoverIndex a x = firstCoverIndex a y at hi
    have hj := congrArg Prod.snd he
    change j (firstCoverIndex a x) ⟨x.1,firstCoverIndex_spec a x⟩ =
      j (firstCoverIndex a y) ⟨y.1,firstCoverIndex_spec a y⟩ at hj
    have hcast : j (firstCoverIndex a x) ⟨y.1, hi.symm ▸ firstCoverIndex_spec a y⟩ =
        j (firstCoverIndex a y) ⟨y.1,firstCoverIndex_spec a y⟩ := by
      generalize firstCoverIndex a x = i at hi ⊢
      subst i
      rfl
    exact Subtype.ext (congrArg (fun z : ↥(succ (a (firstCoverIndex a x))).toZFSet => z.1) ((j (firstCoverIndex a x)).injective (hj.trans hcast.symm)))

/-- Math Workspace anchor: h-b78f15370943102a

 Actual least uncountable ordinal is a limit and a sequence of smaller
ordinals has a strict common upper bound below it, with explicit cover
embedding rather than invoking pre-existing regularity. -/
theorem hartogs_omega_example :
    (∀ o : Ordinal.{u}, o < omegaHartogs ↔ Countable (o.toZFSet : Type (u+1))) ∧
    ¬ Countable (↥(omegaHartogs.{u}).toZFSet) ∧
    IsSuccLimit (omegaHartogs.{u}) ∧
    (∀ a : ℕ → Ordinal.{u},
      (∀ n, a n < omegaHartogs) →
      (⨆ n, succ (a n)) < omegaHartogs ∧ ∀ n, a n < (⨆ n, succ (a n))) ∧
    (∀ (a : ℕ → Ordinal.{u}) (x : ↥(⨆ n, succ (a n)).toZFSet) (n : ℕ),
      x.1 ∈ (succ (a n)).toZFSet → firstCoverIndex a x ≤ n) ∧
    (∀ (a : ℕ → Ordinal.{u}) (j : ∀ n : ℕ, ↥(succ (a n)).toZFSet ↪ ℕ),
      Function.Injective (coverEmbedding a j)) := by
  refine ⟨omegaHartogs_countable,fun h => lt_irrefl _ ((omegaHartogs_countable _).mpr h),
    omegaHartogs_limit,?_,firstCoverIndex_min,fun a j => (coverEmbedding a j).injective⟩
  intro a ha
  have h (n : ℕ) : Countable (↥(succ (a n)).toZFSet) :=
    (omegaHartogs_countable _).mp (omegaHartogs_limit.succ_lt (ha n))
  have hj (n : ℕ) : Nonempty (↥(succ (a n)).toZFSet ↪ ℕ) := by
    letI := h n
    obtain ⟨f,hf⟩ := exists_injective_nat (↥(succ (a n)).toZFSet)
    exact ⟨⟨f,hf⟩⟩
  let j (n : ℕ) := Classical.choice (hj n)
  let β := ⨆ n, succ (a n)
  letI : Countable (↥β.toZFSet) := (coverEmbedding a j).injective.countable
  exact ⟨(omegaHartogs_countable β).mpr inferInstance,fun n => (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun n => succ (a n)) n)⟩

end MathLibrary.Logic.CardinalExamples

#print axioms MathLibrary.Logic.CardinalExamples.cb_orbit_example
#print axioms MathLibrary.Logic.CardinalExamples.hartogs_finite_example
#print axioms MathLibrary.Logic.CardinalExamples.hartogs_omega_example
