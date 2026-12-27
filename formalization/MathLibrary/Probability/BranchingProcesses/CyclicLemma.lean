import MathLibrary.Probability.BranchingProcesses.TotalProgeny
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

open Finset
open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathLibrary.Probability.BranchingProcesses

/-- Prefix sum of a periodically extended integer word of positive length.
The indices of cyclic starts are positions, not distinct word values. -/
def cyclic_prefix {n : ℕ} [NeZero n] (x : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, x (Fin.ofNat n i)

def cyclic_rotated_prefix {n : ℕ} [NeZero n] (x : Fin n → ℤ)
    (r : Fin n) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, x (Fin.ofNat n (r.val+i))

/-- A start is valid when every proper prefix of that rotation is nonnegative. -/
def cyclic_good_start {n : ℕ} [NeZero n] (x : Fin n → ℤ) (r : Fin n) : Prop :=
  ∀ k : ℕ, k < n → 0 ≤ cyclic_rotated_prefix x r k

private theorem cyclic_prefix_add {n : ℕ} [NeZero n]
    (x : Fin n → ℤ) (r : Fin n) (k : ℕ) :
    cyclic_prefix x (r.val+k) =
      cyclic_prefix x r.val + cyclic_rotated_prefix x r k := by
  exact Finset.sum_range_add (fun i => x (Fin.ofNat n i)) r.val k

private theorem cyclic_prefix_period {n : ℕ} [NeZero n]
    (x : Fin n → ℤ) (k : ℕ) :
    cyclic_prefix x (n+k) = cyclic_prefix x n + cyclic_prefix x k := by
  rw [cyclic_prefix, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Fin.ext
  change (n+i)%n = i%n
  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

theorem cyclic_prefix_full {n : ℕ} [NeZero n] (x : Fin n → ℤ) :
    cyclic_prefix x n = ∑ i : Fin n, x i := by
  unfold cyclic_prefix
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Fin.ofNat_val_eq_self]

private theorem cyclic_rotated_prefix_no_wrap {n : ℕ} [NeZero n]
    (x : Fin n → ℤ) (r j : Fin n) (h : r ≤ j) :
    cyclic_rotated_prefix x r (j.val-r.val) =
      cyclic_prefix x j.val - cyclic_prefix x r.val := by
  have he := cyclic_prefix_add x r (j.val-r.val)
  have hle : r.val ≤ j.val := h
  rw [Nat.add_sub_of_le hle] at he
  omega

private theorem cyclic_rotated_prefix_wrap {n : ℕ} [NeZero n]
    (x : Fin n → ℤ) (r j : Fin n) (_h : j < r) :
    cyclic_rotated_prefix x r (n+j.val-r.val) =
      cyclic_prefix x n + cyclic_prefix x j.val - cyclic_prefix x r.val := by
  have he := cyclic_prefix_add x r (n+j.val-r.val)
  have hle : r.val ≤ n+j.val := by omega
  rw [Nat.add_sub_of_le hle, cyclic_prefix_period] at he
  omega

/-- Valid starts are exactly the first positions attaining the minimum of
the ordinary prefix values S(0),…,S(n−1) when the complete sum is −1. -/
theorem cyclic_good_start_iff_first_minimum {n : ℕ} [NeZero n]
    (x : Fin n → ℤ) (hs : ∑ i : Fin n, x i = -1) (r : Fin n) :
    cyclic_good_start x r ↔
      (∀ j : Fin n, r ≤ j → cyclic_prefix x r.val ≤ cyclic_prefix x j.val) ∧
      (∀ j : Fin n, j < r → cyclic_prefix x r.val < cyclic_prefix x j.val) := by
  have hfull : cyclic_prefix x n = -1 := (cyclic_prefix_full x).trans hs
  constructor
  · intro hg
    constructor
    · intro j hj
      have hk : j.val-r.val < n := by omega
      have hh := hg _ hk
      rw [cyclic_rotated_prefix_no_wrap x r j hj] at hh
      omega
    · intro j hj
      have hlt : j.val < r.val := hj
      have hk : n+j.val-r.val < n := by omega
      have hh := hg _ hk
      rw [cyclic_rotated_prefix_wrap x r j hj,hfull] at hh
      omega
  · rintro ⟨hafter,hbefore⟩ k hk
    by_cases hlt : r.val+k < n
    · let j : Fin n := ⟨r.val+k,hlt⟩
      have hj : r ≤ j := by change r.val ≤ r.val+k; omega
      have he : j.val-r.val = k := by dsimp [j]; omega
      rw [← he,cyclic_rotated_prefix_no_wrap x r j hj]
      exact sub_nonneg.mpr (hafter j hj)
    · have hlt' : r.val+k-n < n := by omega
      let j : Fin n := ⟨r.val+k-n,hlt'⟩
      have hj : j < r := by change r.val+k-n < r.val; omega
      have he : n+j.val-r.val = k := by dsimp [j]; omega
      rw [← he,cyclic_rotated_prefix_wrap x r j hj,hfull]
      have hh := hbefore j hj
      omega

/-- Cycle lemma, in the exact form for an arbitrary integer word summing to
−1. There is precisely one position whose proper cyclic prefix sums are
all nonnegative; no lower bound on individual entries is needed. -/
theorem cyclic_lemma_unique_good_start {n : ℕ} [NeZero n]
    (x : Fin n → ℤ) (hs : ∑ i : Fin n, x i = -1) :
    ∃! r : Fin n, cyclic_good_start x r := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (univ : Finset (Fin n))
    (fun r => cyclic_prefix x r.val) univ_nonempty
  have hmin : ∀ r : Fin n, cyclic_prefix x j.val ≤ cyclic_prefix x r.val :=
    fun r => hj r (mem_univ r)
  let P := fun k : ℕ => ∃ r : Fin n, r.val = k ∧
    cyclic_prefix x r.val = cyclic_prefix x j.val
  have hP : ∃ k, P k := ⟨j.val,j,rfl,rfl⟩
  obtain ⟨r,hr,heq⟩ := Nat.find_spec hP
  have hgood : cyclic_good_start x r := by
    rw [cyclic_good_start_iff_first_minimum x hs]
    refine ⟨fun i _ => heq.trans_le (hmin i),?_⟩
    intro i hi
    apply lt_of_le_of_ne (heq.trans_le (hmin i))
    intro h
    have hpi : P i.val := ⟨i,rfl,h.symm.trans heq⟩
    have hlt : i.val < Nat.find hP := by rw [← hr]; exact hi
    exact (Nat.find_min hP hlt) hpi
  refine ⟨r,hgood,?_⟩
  intro s hgood'
  have hR := (cyclic_good_start_iff_first_minimum x hs r).mp hgood
  have hS := (cyclic_good_start_iff_first_minimum x hs s).mp hgood'
  rcases lt_trichotomy s r with hslt|rfl|hrlt
  · exact (not_lt_of_ge (hS.1 r hslt.le) (hR.2 s hslt)).elim
  · rfl
  · exact (not_lt_of_ge (hR.1 s hrlt.le) (hS.2 r hrlt)).elim

/-- All possible first-clearance words of n actual offspring counts,
with one ancestor and strictly positive queue length before step n. -/
def queue_clearance_word {n : ℕ} [NeZero n] (a : Fin n → ℕ) : Prop :=
  (∑ i, a i) = n-1 ∧ cyclic_good_start (fun i => (a i:ℤ)-1) 0

private theorem queue_word_sum_int {n : ℕ} [NeZero n] (a : Fin n → ℕ)
    (h : (∑ i, a i) = n-1) :
    (∑ i : Fin n,((a i:ℤ)-1)) = -1 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h, Nat.cast_sub hn]
  simp

private theorem rotation_mod_add {n : ℕ} [NeZero n] (r : Fin n) (k : ℕ) :
    r + Fin.ofNat n k = Fin.ofNat n (r.val+k) := by
  apply Fin.ext
  change (r.val+k%n)%n = (r.val+k)%n
  rw [Nat.add_mod (r.val) k n, Nat.mod_eq_of_lt r.isLt]

private theorem cyclic_good_rotation {n : ℕ} [NeZero n] (x : Fin n → ℤ) (r : Fin n) :
    cyclic_good_start (fun i => x (r+i)) 0 ↔ cyclic_good_start x r := by
  unfold cyclic_good_start cyclic_rotated_prefix
  simp only [Fin.val_zero,zero_add,rotation_mod_add]

private theorem queue_clearance_rotation {n : ℕ} [NeZero n] (a : Fin n → ℕ) (r : Fin n) :
    queue_clearance_word (fun i => a (r+i)) ↔
      (∑ i, a i) = n-1 ∧ cyclic_good_start (fun i => (a i:ℤ)-1) r := by
  unfold queue_clearance_word
  have he : (∑ i : Fin n, a (r+i)) = ∑ i, a i :=
    Equiv.sum_comp (Equiv.addLeft r) a
  rw [he]
  exact and_congr_right fun _ => cyclic_good_rotation (fun i => (a i:ℤ)-1) r

/-- A word of offspring counts has total n−1 iff exactly one cyclic start
clears the queue for the first time after n entries. -/
theorem queue_clearance_unique_rotation_iff {n : ℕ} [NeZero n] (a : Fin n → ℕ) :
    (∃! r : Fin n, queue_clearance_word (fun i => a (r+i))) ↔ (∑ i, a i) = n-1 := by
  simp_rw [queue_clearance_rotation]
  constructor
  · rintro ⟨r,hr,_⟩
    exact hr.1
  · intro hs
    obtain ⟨r,hr,hu⟩ := cyclic_lemma_unique_good_start (fun i => (a i:ℤ)-1)
      (queue_word_sum_int a hs)
    exact ⟨r,⟨hs,hr⟩,fun s hx => hu s hx.2⟩

section QueueProbability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The finite-word part of the Dwass formula. For true IID counts in a
word of length n, the probability of a queue clearing for the first time
at n equals the probability of total n−1 divided by n. Cyclic invariance
is proved from independence and the common coordinate law. -/
theorem iid_queue_clearance_probability {n : ℕ} [NeZero n]
    (ν : Measure ℕ) (X : Fin n → Ω → ℕ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = ν) :
    μ {ω | queue_clearance_word (fun i => X i ω)} =
      (μ {ω | (∑ i, X i ω) = n-1}) / (n:ℝ≥0∞) := by
  classical
  let C : Set (Fin n → ℕ) := {a | queue_clearance_word a}
  let E : Fin n → Set Ω := fun r => {ω | queue_clearance_word (fun i => X (r+i) ω)}
  let S : Set Ω := {ω | (∑ i,X i ω) = n-1}
  have hmC : MeasurableSet C := C.to_countable.measurableSet
  have hmE : ∀ r, MeasurableSet (E r) := fun r =>
    hmC.preimage (measurable_pi_lambda _ fun i => hm (r+i))
  have hu : (⋃ r, E r) = S := by
    ext ω
    simp only [mem_iUnion,E,S,mem_setOf_eq]
    constructor
    · rintro ⟨r,hr⟩
      exact ((queue_clearance_rotation (fun i => X i ω) r).mp hr).1
    · intro hs
      obtain ⟨r,hr,_⟩ := (queue_clearance_unique_rotation_iff (fun i => X i ω)).mpr hs
      exact ⟨r,hr⟩
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro r s hrs
    refine Set.disjoint_left.mpr ?_
    intro ω hr hs
    change queue_clearance_word (fun i => X (r+i) ω) at hr
    change queue_clearance_word (fun i => X (s+i) ω) at hs
    have hsum := ((queue_clearance_rotation (fun i => X i ω) r).mp hr).1
    obtain ⟨t,_,hu⟩ := (queue_clearance_unique_rotation_iff (fun i => X i ω)).mpr hsum
    exact hrs ((hu r hr).trans (hu s hs).symm)
  have hconst : ∀ r, μ (E r) = μ {ω | queue_clearance_word (fun i => X i ω)} := by
    intro r
    let Y : Fin n → Ω → ℕ := fun i => X (r+i)
    have hY : iIndepFun Y μ := hi.precomp (Equiv.addLeft r).injective
    have hlX := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi
    have hlY := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm (r+i)).aemeasurable)).mp hY
    have hEq : μ.map (fun ω i => Y i ω) = μ.map (fun ω i => X i ω) := by
      rw [hlY,hlX]
      simp only [hlaw]
    have h1 := congrArg (fun M : Measure (Fin n → ℕ) => M C) hEq
    change μ.map (fun ω i => X (r+i) ω) C = μ.map (fun ω i => X i ω) C at h1
    rw [Measure.map_apply (measurable_pi_lambda _ fun i => hm (r+i)) hmC,
      Measure.map_apply (measurable_pi_lambda _ hm) hmC] at h1
    exact h1
  have he : μ S = μ {ω | queue_clearance_word (fun i => X i ω)}*(n:ℝ≥0∞) := by
    rw [← hu,measure_iUnion hd hmE,tsum_fintype]
    simp only [hconst,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  change μ {ω | queue_clearance_word (fun i => X i ω)} = μ S / (n:ℝ≥0∞)
  rw [he, ENNReal.mul_div_cancel_right (by exact_mod_cast (NeZero.ne n)) (ENNReal.natCast_ne_top n)]

end QueueProbability

private theorem iSup_finset_sum_mono {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (hm : ∀ i, Monotone (f i)) :
    (⨆ n : ℕ, ∑ i ∈ s, f i n) = ∑ i ∈ s, ⨆ n : ℕ, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih,ENNReal.iSup_add_iSup_of_monotone (hm a)]
    exact fun m n h => Finset.sum_le_sum fun i _ => hm i h

/-- The exact extended total-population recursion, including infinite
families; it follows from finite generation counts and monotone suprema. -/
theorem total_progeny_root_split (x : Label → ℕ) :
    total_progeny x = 1+∑ i ∈ range (x []), total_progeny (child_family x i) := by
  unfold total_progeny
  have hM : Monotone (fun n => (cumulative_size n x : ℝ≥0∞)) :=
    fun m n h => by
      change (cumulative_size m x:ℝ≥0∞) ≤ (cumulative_size n x:ℝ≥0∞)
      exact_mod_cast cumulative_size_mono x h
  have hshift : (⨆ n : ℕ,(cumulative_size n x:ℝ≥0∞)) =
      ⨆ n : ℕ,(cumulative_size (n+1) x:ℝ≥0∞) := by
    apply le_antisymm
    · refine iSup_le fun n => ?_
      exact (hM (Nat.le_succ n)).trans (le_iSup (fun n : ℕ => (cumulative_size (n+1) x:ℝ≥0∞)) n)
    · exact iSup_le fun n => le_iSup (fun n : ℕ => (cumulative_size n x:ℝ≥0∞)) (n+1)
  rw [hshift]
  simp only [cumulative_size_succ,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  rw [← ENNReal.add_iSup, iSup_finset_sum_mono]
  exact fun i m n h => by
    exact_mod_cast cumulative_size_mono (child_family x i) h

/-- Counts on the entire subtree rooted at a given label. -/
def subtree_counts (x : Label → ℕ) (v : Label) : Label → ℕ := fun u => x (v++u)

def queue_children (v : Label) (k : ℕ) : List Label := (List.range k).map (fun i => v++[i])

/-- One deterministic queue step, driven by the supplied offspring count. -/
def queue_advance (q : List Label) (k : ℕ) : List Label :=
  match q with
  | [] => []
  | v::tail => tail ++ queue_children v k

/-- Extended remaining population as the sum over the queue's subtrees. -/
noncomputable def queue_population (x : Label → ℕ) (q : List Label) : ℝ≥0∞ :=
  (q.map (fun v => total_progeny (subtree_counts x v))).sum

private theorem queue_children_population (x : Label → ℕ) (v : Label) (k : ℕ) :
    queue_population x (queue_children v k) =
      ∑ i ∈ range k, total_progeny (child_family (subtree_counts x v) i) := by
  simp only [queue_population,queue_children,List.map_map]
  have h : ∀ i : ℕ, subtree_counts x (v++[i]) = child_family (subtree_counts x v) i := by
    intro i
    funext u
    simp [subtree_counts,child_family,List.append_assoc]
  change ((List.range k).map (fun i => total_progeny (subtree_counts x (v++[i])))).sum = _
  simp_rw [h]
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
                 simp

theorem queue_population_step (x : Label → ℕ) (v : Label) (q : List Label) :
    queue_population x (v::q) = 1+queue_population x (queue_advance (v::q) (x v)) := by
  simp only [queue_population, List.map_cons, List.sum_cons, queue_advance,
    List.map_append,List.sum_append]
  change total_progeny (subtree_counts x v) + queue_population x q =
    1 + (queue_population x q + queue_population x (queue_children v (x v)))
  rw [queue_children_population, total_progeny_root_split (subtree_counts x v)]
  simp only [subtree_counts,List.append_nil]
  rw [add_comm (queue_population x q),add_assoc]

theorem queue_population_eq_zero_iff (x : Label → ℕ) (q : List Label) :
    queue_population x q = 0 ↔ q = [] := by
  cases q with
  | nil => simp [queue_population]
  | cons v q =>
    have h := total_progeny_ge_one (subtree_counts x v)
    have h' : 1 ≤ queue_population x (v::q) := by
      simp only [queue_population,List.map_cons,List.sum_cons]
      exact h.trans le_self_add
    simp only [List.cons_ne_nil,iff_false]
    intro hz
    rw [hz] at h'
    exact (not_le_of_gt zero_lt_one) h'

/-- The queue obtained from the prescribed infinite count stream,
without discovering any labels' random counts. -/
def prescribed_frontier (a : ℕ → ℕ) : ℕ → List Label
  | 0 => [[]]
  | k+1 => queue_advance (prescribed_frontier a k) (a k)

/-- The next vertex chosen by the prescribed count stream. The default
root on an empty frontier is never used for valid word prefixes. -/
def prescribed_label (a : ℕ → ℕ) (k : ℕ) : Label := (prescribed_frontier a k).headD []

private theorem queue_length_step (q : List Label) (k : ℕ) (hne : q ≠ []) :
    ((queue_advance q k).length:ℤ) = (q.length:ℤ)+((k:ℤ)-1) := by
  cases q with
  | nil => contradiction
  | cons v q => simp [queue_advance,queue_children,List.length_append]

private theorem frontier_length_prefix (a : ℕ → ℕ) (k : ℕ)
    (h : ∀ j<k, prescribed_frontier a j ≠ []) :
    ((prescribed_frontier a k).length:ℤ) =
      1+∑ i ∈ range k, ((a i:ℤ)-1) := by
  induction k with
  | zero => simp [prescribed_frontier]
  | succ k ih =>
    rw [prescribed_frontier,queue_length_step _ _ (h k (Nat.lt_succ_self _)),
      ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _))),Finset.sum_range_succ]
    ring

private theorem queue_good_start_zero_iff {n : ℕ} [NeZero n] (a : Fin n → ℕ) :
    cyclic_good_start (fun i => (a i:ℤ)-1) 0 ↔
      (∀ k<n, 0 ≤ ∑ i ∈ range k, ((a (Fin.ofNat n i):ℤ)-1)) := by
  simp only [cyclic_good_start,cyclic_rotated_prefix,Fin.val_zero,zero_add]

private theorem queue_word_sum_nat_of_int {n : ℕ} [NeZero n] (a : Fin n → ℕ)
    (h : (∑ i : Fin n, ((a i:ℤ)-1)) = -1) : (∑ i,a i) = n-1 := by
  rw [Finset.sum_sub_distrib,← Nat.cast_sum] at h
  have hone : (∑ _ : Fin n, (1:ℤ)) = n := by simp
  rw [hone] at h
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have he : ((∑ i, a i):ℤ) = ((n-1:ℕ):ℤ) := by
    rw [Nat.cast_sub hn, ← Nat.cast_sum]
    calc
      _ = -1+(n:ℤ) := sub_eq_iff_eq_add.mp h
      _ = _ := by ring
  exact_mod_cast he

/-- The prefix characterization is exactly the deterministic queue
first-clearing condition, not just a sufficient condition for it. -/
theorem queue_clearance_word_iff_first_empty {n : ℕ} [NeZero n] (a : Fin n → ℕ) :
    queue_clearance_word a ↔
      (∀ k<n, prescribed_frontier (fun i => a (Fin.ofNat n i)) k ≠ []) ∧
      prescribed_frontier (fun i => a (Fin.ofNat n i)) n = [] := by
  let b := fun i => a (Fin.ofNat n i)
  constructor
  · rintro ⟨hs,hgood⟩
    have hnonneg := (queue_good_start_zero_iff a).mp hgood
    have hproper : ∀ k<n, prescribed_frontier b k ≠ [] := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have he := frontier_length_prefix b k fun j hj => ih j hj (hj.trans hk)
        have hnn := hnonneg k hk
        change 0 ≤ ∑ i ∈ range k, ((b i:ℤ)-1) at hnn
        intro hnil
        rw [hnil] at he
        simp only [List.length_nil,Nat.cast_zero] at he
        omega
    refine ⟨hproper,?_⟩
    have hlen := frontier_length_prefix b n hproper
    have hsum : (∑ i ∈ range n, ((b i:ℤ)-1)) = -1 :=
      (cyclic_prefix_full (fun i => (a i:ℤ)-1)).trans (queue_word_sum_int a hs)
    rw [hsum] at hlen
    change prescribed_frontier b n = []
    apply List.length_eq_zero_iff.mp
    omega
  · rintro ⟨hproper,hend⟩
    have hlen := frontier_length_prefix b n hproper
    change prescribed_frontier b n = [] at hend
    rw [hend] at hlen
    have hsum : (∑ i : Fin n, ((a i:ℤ)-1)) = ∑ i ∈ range n, ((b i:ℤ)-1) :=
      (cyclic_prefix_full (fun i => (a i:ℤ)-1)).symm
    refine ⟨queue_word_sum_nat_of_int a (by rw [hsum]; simp only [List.length_nil,Nat.cast_zero] at hlen; omega),
      (queue_good_start_zero_iff a).mpr ?_⟩
    intro k hk
    have he := frontier_length_prefix b k fun j hj => hproper j (hj.trans hk)
    have hp : 0 < (prescribed_frontier b k).length := List.length_pos_iff.mpr (hproper k hk)
    change 0 ≤ ∑ i ∈ range k, ((b i:ℤ)-1)
    omega

/-- True queue on the original labeled family. At every step only the
count of the current head is revealed. The queue stays empty once empty. -/
def actual_frontier (x : Label → ℕ) : ℕ → List Label
  | 0 => [[]]
  | k+1 =>
    let q := actual_frontier x k
    queue_advance q (x (q.headD []))

def actual_count (x : Label → ℕ) (k : ℕ) : ℕ := x ((actual_frontier x k).headD [])

theorem actual_frontier_prescribed (x : Label → ℕ) (k : ℕ) :
    actual_frontier x k = prescribed_frontier (actual_count x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [actual_frontier,prescribed_frontier]
    change queue_advance (actual_frontier x k) (actual_count x k) = _
    rw [ih]

private theorem prescribed_frontier_congr (a b : ℕ → ℕ) (k : ℕ)
    (h : ∀ i<k, a i = b i) :
    prescribed_frontier a k = prescribed_frontier b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prescribed_frontier,prescribed_frontier,ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _))),
      h k (Nat.lt_succ_self _)]

private theorem queue_population_nonempty (x : Label → ℕ) (q : List Label) (h : q ≠ []) :
    1 ≤ queue_population x q := by
  cases q with
  | nil => contradiction
  | cons v q =>
    simp only [queue_population,List.map_cons,List.sum_cons]
    exact (total_progeny_ge_one _).trans le_self_add

private theorem actual_frontier_population (x : Label → ℕ) (k : ℕ)
    (h : ∀ j<k, actual_frontier x j ≠ []) :
    total_progeny x = (k:ℝ≥0∞)+queue_population x (actual_frontier x k) := by
  induction k with
  | zero => simp [actual_frontier,queue_population]; rfl
  | succ k ih =>
    rw [ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))]
    have hne := h k (Nat.lt_succ_self _)
    generalize hq : actual_frontier x k = q at hne ⊢
    cases q with
    | nil => contradiction
    | cons v q =>
      rw [queue_population_step]
      have he : actual_frontier x (k+1) = queue_advance (v::q) (x v) := by
        rw [actual_frontier,hq,List.headD_cons]
      rw [he,Nat.cast_succ,add_assoc]

/-- The true sum of generation sizes equals n precisely when the actual
breadth-first queue first clears at n, including root count one. -/
theorem total_progeny_eq_count_iff_first_empty (x : Label → ℕ) (n : ℕ) :
    total_progeny x = (n:ℝ≥0∞) ↔
      (∀ k<n, actual_frontier x k ≠ []) ∧ actual_frontier x n = [] := by
  constructor
  · intro h
    have hproper : ∀ k<n, actual_frontier x k ≠ [] := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk hn
        have he := actual_frontier_population x k (fun j hj => ih j hj (hj.trans hk))
        rw [h,hn] at he
        simp [queue_population] at he
        have hnk : n = k := by exact_mod_cast he
        omega
    refine ⟨hproper,?_⟩
    have he := actual_frontier_population x n hproper
    rw [h] at he
    by_contra hn
    have hpos := queue_population_nonempty x (actual_frontier x n) hn
    have hle : (n:ℝ≥0∞)+1 ≤ (n:ℝ≥0∞) := by
      calc
        _ ≤ (n:ℝ≥0∞)+queue_population x (actual_frontier x n) := add_le_add_right hpos _
        _ = _ := he.symm
    have hlt : (n:ℝ≥0∞) < (n:ℝ≥0∞)+1 := by
      exact_mod_cast Nat.lt_succ_self n
    exact (not_le_of_gt hlt) hle
  · rintro ⟨hproper,hend⟩
    rw [actual_frontier_population x n hproper,hend]
    simp [queue_population]

private def prescribed_seen (a : ℕ → ℕ) : ℕ → List Label
  | 0 => []
  | k+1 =>
    match prescribed_frontier a k with
    | [] => prescribed_seen a k
    | v::_ => v::prescribed_seen a k

private theorem queue_parent_invariant_step
    (seen : List Label) (v : Label) (tail : List Label) (k : ℕ)
    (hn : (seen++v::tail).Nodup)
    (hp : ∀ u ∈ seen++v::tail, u ≠ [] → u.dropLast ∈ seen) :
    ((v::seen)++(tail++queue_children v k)).Nodup ∧
      ∀ u ∈ (v::seen)++(tail++queue_children v k), u ≠ [] → u.dropLast ∈ v::seen := by
  have hperm : (seen++v::tail).Perm ((v::seen)++tail) := List.perm_middle
  have hnd : ((v::seen)++tail).Nodup := hperm.nodup_iff.mp hn
  have hv : v ∉ seen := by
    have hd := List.nodup_append.mp hn
    intro h
    exact hd.2.2 v h v (by simp) rfl
  have hchildren : (queue_children v k).Nodup := by
    apply List.Nodup.map _ List.nodup_range
    intro i j hij
    have hj := List.append_cancel_left hij
    simpa using hj
  constructor
  · rw [← List.append_assoc]
    apply List.Nodup.append hnd hchildren
    refine List.disjoint_left.mpr ?_
    intro u hu hc
    have hold := hperm.mem_iff.mpr hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    have hh := hp (v++[i]) hold (List.append_ne_nil_of_right_ne_nil _ (by simp))
    rw [List.dropLast_concat] at hh
    exact hv hh
  · intro u hu hun
    rw [← List.append_assoc,List.mem_append] at hu
    rcases hu with hu | hc
    · exact List.mem_cons.mpr (Or.inr (hp u (hperm.mem_iff.mpr hu) hun))
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      rw [List.dropLast_concat]
      exact List.mem_cons.mpr (Or.inl rfl)

private theorem prescribed_parent_invariant (a : ℕ → ℕ) (k : ℕ) :
    (prescribed_seen a k ++ prescribed_frontier a k).Nodup ∧
    ∀ u ∈ prescribed_seen a k ++ prescribed_frontier a k,
      u ≠ [] → u.dropLast ∈ prescribed_seen a k := by
  induction k with
  | zero => simp [prescribed_seen,prescribed_frontier]
  | succ k ih =>
    rw [prescribed_seen,prescribed_frontier]
    generalize hq : prescribed_frontier a k = q at ih ⊢
    cases q with
    | nil => simpa [queue_advance] using ih
    | cons v q =>
      exact queue_parent_invariant_step _ v q (a k) ih.1 ih.2

private theorem prescribed_seen_subset_succ (a : ℕ → ℕ) (k : ℕ) :
    prescribed_seen a k ⊆ prescribed_seen a (k+1) := by
  intro v hv
  rw [prescribed_seen]
  split
  · exact hv
  · exact List.mem_cons.mpr (Or.inr hv)

private theorem prescribed_seen_monotone (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    prescribed_seen a i ⊆ prescribed_seen a j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ j _ ih => exact ih.trans (prescribed_seen_subset_succ a j)

private theorem prescribed_label_mem_seen (a : ℕ → ℕ) (k : ℕ)
    (h : prescribed_frontier a k ≠ []) :
    prescribed_label a k ∈ prescribed_seen a (k+1) := by
  rw [prescribed_label,prescribed_seen]
  split
  · contradiction
  · simp_all

private theorem prescribed_label_not_seen (a : ℕ → ℕ) (k : ℕ)
    (h : prescribed_frontier a k ≠ []) :
    prescribed_label a k ∉ prescribed_seen a k := by
  have hh := (prescribed_parent_invariant a k).1
  have hd := List.nodup_append.mp hh
  have hm : prescribed_label a k ∈ prescribed_frontier a k := by
    unfold prescribed_label
    generalize hq : prescribed_frontier a k = q at h ⊢
    cases q with
    | nil => contradiction
    | cons v q => simp
  intro hs
  exact hd.2.2 _ hs _ hm rfl

/-- Before the queue empties, prescribed visits select distinct original
labels. The proof uses the parent-of-new-child invariant, including when
two labels have the same depth. This avoids assuming adaptive independence. -/
theorem prescribed_labels_injective {n : ℕ} [NeZero n] (a : Fin n → ℕ)
    (hgood : queue_clearance_word a) :
    Function.Injective (fun i : Fin n => prescribed_label (fun j => a (Fin.ofNat n j)) i.val) := by
  let b := fun j => a (Fin.ofNat n j)
  have hp := (queue_clearance_word_iff_first_empty a).mp hgood
  have hne : ∀ k<n, prescribed_frontier b k ≠ [] := hp.1
  have hdiff : ∀ i j : Fin n, i < j → prescribed_label b i.val ≠ prescribed_label b j.val := by
    intro i j hij he
    have hmem := prescribed_label_mem_seen b i.val (hne i.val i.isLt)
    have hle : i.val+1 ≤ j.val := hij
    have hmem' := prescribed_seen_monotone b hle hmem
    rw [he] at hmem'
    exact prescribed_label_not_seen b j.val (hne j.val j.isLt) hmem'
  intro i j he
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact (hdiff i j hij he).elim
  · rfl
  · exact (hdiff j i hji he.symm).elim

private theorem prescribed_actual_frontier_match {n : ℕ} [NeZero n]
    (x : Label → ℕ) (a : Fin n → ℕ)
    (hc : ∀ i : Fin n, x (prescribed_label (fun j => a (Fin.ofNat n j)) i.val) = a i) :
    ∀ k≤n, actual_frontier x k = prescribed_frontier (fun j => a (Fin.ofNat n j)) k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    let i : Fin n := ⟨k,by omega⟩
    have hi : Fin.ofNat n k = i := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    rw [actual_frontier,prescribed_frontier,ih (by omega)]
    change queue_advance _ (x (prescribed_label (fun j => a (Fin.ofNat n j)) i.val)) =
      queue_advance _ (a (Fin.ofNat n k))
    rw [hc i,hi]

private theorem prescribed_actual_frontier_of_observed {n : ℕ} [NeZero n]
    (x : Label → ℕ) (a : Fin n → ℕ) (ha : (fun i : Fin n => actual_count x i.val) = a) :
    ∀ k≤n, actual_frontier x k = prescribed_frontier (fun j => a (Fin.ofNat n j)) k := by
  intro k hk
  rw [actual_frontier_prescribed]
  apply prescribed_frontier_congr
  intro j hj
  have hlt : j < n := hj.trans_le hk
  have hj' : (Fin.ofNat n j).val = j := Nat.mod_eq_of_lt hlt
  have he := congrFun ha (Fin.ofNat n j)
  rwa [hj'] at he

/-- Specifying the counts at the labels determined by a prescribed word
is exactly the event that the actual exploration observed that word.
All cylinder labels are deterministic functions of the prescribed word. -/
theorem prescribed_cylinder_iff_actual_word {n : ℕ} [NeZero n]
    (x : Label → ℕ) (a : Fin n → ℕ) :
    (∀ i : Fin n, x (prescribed_label (fun j => a (Fin.ofNat n j)) i.val) = a i) ↔
      (fun i : Fin n => actual_count x i.val) = a := by
  constructor
  · intro hc
    funext i
    unfold actual_count
    rw [prescribed_actual_frontier_match x a hc i.val i.isLt.le]
    exact hc i
  · intro ha i
    have h := congrFun ha i
    unfold actual_count at h
    rw [prescribed_actual_frontier_of_observed x a ha i.val i.isLt.le] at h
    exact h

/-- A finite total count n corresponds exactly to one valid first-clearance
word together with its original independent-label cylinder. -/
theorem total_progeny_word_partition {n : ℕ} [NeZero n] (x : Label → ℕ) :
    total_progeny x = (n:ℝ≥0∞) ↔
      (∃! a : Fin n → ℕ, queue_clearance_word a ∧
        ∀ i : Fin n, x (prescribed_label (fun j => a (Fin.ofNat n j)) i.val) = a i) := by
  constructor
  · intro h
    let a := fun i : Fin n => actual_count x i.val
    obtain ⟨hproper,hend⟩ := (total_progeny_eq_count_iff_first_empty x n).mp h
    have hc := (prescribed_cylinder_iff_actual_word x a).mpr rfl
    have hmatch := prescribed_actual_frontier_of_observed x a rfl
    have hgood : queue_clearance_word a := (queue_clearance_word_iff_first_empty a).mpr
      ⟨fun k hk => by rw [← hmatch k hk.le]; exact hproper k hk,
        by rw [← hmatch n le_rfl]; exact hend⟩
    refine ⟨a,⟨hgood,hc⟩,?_⟩
    intro b hb
    exact ((prescribed_cylinder_iff_actual_word x b).mp hb.2).symm
  · rintro ⟨a,⟨hgood,hc⟩,_⟩
    have hmatch := prescribed_actual_frontier_match x a hc
    obtain ⟨hproper,hend⟩ := (queue_clearance_word_iff_first_empty a).mp hgood
    apply (total_progeny_eq_count_iff_first_empty x n).mpr
    exact ⟨fun k hk => by rw [hmatch k hk.le]; exact hproper k hk,
      by rw [hmatch n le_rfl]; exact hend⟩

private theorem iid_word_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {n : ℕ} (X : Fin n → Ω → ℕ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = ν) (a : Fin n → ℕ) :
    μ {ω | ∀ i, X i ω = a i} = ∏ i, ν {a i} := by
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi
  simp_rw [hlaw] at h
  have hEval := congrArg (fun M : Measure (Fin n → ℕ) => M {a}) h
  change μ.map (fun ω i => X i ω) {a} = (Measure.pi (fun _ : Fin n => ν)) {a} at hEval
  rw [Measure.map_apply (measurable_pi_lambda _ hm) (MeasurableSet.singleton a),
    Measure.pi_singleton] at hEval
  have heq : (fun ω i => X i ω) ⁻¹' {a} = {ω | ∀ i, X i ω = a i} := by
    ext ω
    simp [funext_iff]
  rw [heq] at hEval
  exact hEval

/-- The adaptive true-label breadth-first queue has the same first-clearance
law as any independent count word with the same offspring law. This
uses a countable disjoint partition into count words; for each fixed
valid word, its distinct original labels are deterministic, so ordinary
finite IID cylinder law applies without any adaptive-independence axiom. -/
theorem total_progeny_queue_probability {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ} [NeZero n]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (Y : Fin n → Ω' → ℕ) (hm' : ∀ i, Measurable (Y i))
    (hi' : iIndepFun Y μ') (hlaw' : ∀ i, μ'.map (Y i) = ν) :
    μ {ω | total_progeny_random X ω = (n:ℝ≥0∞)} =
      μ' {ω | queue_clearance_word (fun i => Y i ω)} := by
  classical
  let W := {a : Fin n → ℕ // queue_clearance_word a}
  let C : W → Set Ω := fun a => {ω | ∀ i : Fin n,
    X (prescribed_label (fun j => a.val (Fin.ofNat n j)) i.val) ω = a.val i}
  let D : W → Set Ω' := fun a => {ω | ∀ i : Fin n, Y i ω = a.val i}
  have hC : ∀ a, MeasurableSet (C a) := by
    intro a
    have he : C a = ⋂ i : Fin n, (X (prescribed_label (fun j => a.val (Fin.ofNat n j)) i.val)) ⁻¹' {a.val i} := by
      ext ω; simp [C]
    rw [he]
    exact MeasurableSet.iInter fun i => (MeasurableSet.singleton _).preimage (hm _)
  have hD : ∀ a, MeasurableSet (D a) := by
    intro a
    have he : D a = ⋂ i : Fin n, (Y i) ⁻¹' {a.val i} := by ext ω; simp [D]
    rw [he]
    exact MeasurableSet.iInter fun i => (MeasurableSet.singleton _).preimage (hm' i)
  have hCU : (⋃ a, C a) = {ω | total_progeny_random X ω = (n:ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_setOf_eq,C,total_progeny_random]
    rw [total_progeny_word_partition]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨a.val,⟨a.property,ha⟩,?_⟩
      intro b hb
      have h1 := (prescribed_cylinder_iff_actual_word (fun v => X v ω) a.val).mp ha
      have h2 := (prescribed_cylinder_iff_actual_word (fun v => X v ω) b).mp hb.2
      exact h2.symm.trans h1
    · rintro ⟨a,⟨hg,hc⟩,_⟩
      exact ⟨⟨a,hg⟩,hc⟩
  have hDU : (⋃ a, D a) = {ω | queue_clearance_word (fun i => Y i ω)} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_setOf_eq,D]
    constructor
    · rintro ⟨a,ha⟩
      have he : (fun i => Y i ω) = a.val := funext ha
      rw [he]
      exact a.property
    · intro h
      exact ⟨⟨(fun i => Y i ω),h⟩,fun _ => rfl⟩
  have hCd : Pairwise (fun a b => Disjoint (C a) (C b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    have h1 := (prescribed_cylinder_iff_actual_word (fun v => X v ω) a.val).mp ha
    have h2 := (prescribed_cylinder_iff_actual_word (fun v => X v ω) b.val).mp hb
    exact hab (Subtype.ext (h1.symm.trans h2))
  have hDd : Pairwise (fun a b => Disjoint (D a) (D b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (Subtype.ext (funext fun i => (ha i).symm.trans (hb i)))
  have hmass : ∀ a : W, μ (C a) = μ' (D a) := by
    intro a
    let Z : Fin n → Ω → ℕ := fun i =>
      X (prescribed_label (fun j => a.val (Fin.ofNat n j)) i.val)
    have hZ : iIndepFun Z μ := hi.precomp (prescribed_labels_injective a.val a.property)
    change μ {ω | ∀ i, Z i ω = a.val i} = μ' {ω | ∀ i, Y i ω = a.val i}
    rw [iid_word_mass μ ν Z (fun _ => hm _) hZ (fun _ => hlaw _) a.val,
      iid_word_mass μ' ν Y hm' hi' hlaw' a.val]
  rw [← hCU,← hDU,measure_iUnion hCd hC,measure_iUnion hDd hD]
  simp_rw [hmass]

/-- Dwass's exact total-progeny formula for arbitrary offspring law and
positive n, on the original (possibly infinite) labeled Galton–Watson
family. A separate IID word may live on any probability space. -/
theorem dwass_total_progeny_formula {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ} [NeZero n]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (Y : Fin n → Ω' → ℕ) (hm' : ∀ i, Measurable (Y i))
    (hi' : iIndepFun Y μ') (hlaw' : ∀ i, μ'.map (Y i) = ν) :
    μ {ω | total_progeny_random X ω = (n:ℝ≥0∞)} =
      μ' {ω | (∑ i, Y i ω) = n-1} / (n:ℝ≥0∞) := by
  rw [total_progeny_queue_probability μ μ' ν X hm hi hlaw Y hm' hi' hlaw',
    iid_queue_clearance_probability μ' ν Y hm' hi' hlaw']

end MathLibrary.Probability.BranchingProcesses
