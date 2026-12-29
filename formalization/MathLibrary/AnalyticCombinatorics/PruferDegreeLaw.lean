import MathLibrary.AnalyticCombinatorics.ForestEdgeEvents
import MathLibrary.AnalyticCombinatorics.PrescribedRoots

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def finiteUniformMean {A : Type} [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ a, f a)/(Nat.card A:ℚ)

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def finiteUniformCov {A : Type} [Fintype A] (f g : A → ℚ) : ℚ :=
  finiteUniformMean (fun a => f a*g a)-finiteUniformMean f*finiteUniformMean g

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformMean_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℚ) :
    finiteUniformMean (fun a => f (e a)) = finiteUniformMean f := by
  unfold finiteUniformMean
  rw [e.sum_comp,Nat.card_congr e]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (f g : B → ℚ) :
    finiteUniformCov (fun a => f (e a)) (fun a => g (e a))=finiteUniformCov f g := by
  unfold finiteUniformCov
  rw [finiteUniformMean_equiv e (fun b => f b*g b),finiteUniformMean_equiv e f,finiteUniformMean_equiv e g]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformMean_indicator {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P] :
    finiteUniformMean (fun a => if P a then 1 else 0)=
      (Nat.card {a : A // P a}:ℚ)/(Nat.card A:ℚ) := by
  unfold finiteUniformMean
  rw [sum_boole,Nat.card_eq_fintype_card (α:={a : A // P a}),Fintype.card_subtype]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformMean_add {A : Type} [Fintype A] (f g : A → ℚ) :
    finiteUniformMean (fun a => f a+g a)=finiteUniformMean f+finiteUniformMean g := by
  simp [finiteUniformMean,sum_add_distrib,add_div]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformMean_zero {A : Type} [Fintype A] :
    finiteUniformMean (fun _ : A => (0:ℚ))=0 := by simp [finiteUniformMean]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformMean_const {A : Type} [Fintype A] [Nonempty A] (c : ℚ) :
    finiteUniformMean (fun _ : A => c)=c := by
  unfold finiteUniformMean
  rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  have h : (Nat.card A:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  field_simp

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformMean_const_mul {A : Type} [Fintype A] (c : ℚ) (f : A → ℚ) :
    finiteUniformMean (fun a => c*f a)=c*finiteUniformMean f := by
  unfold finiteUniformMean
  rw [←Finset.mul_sum]
  ring

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformMean_sum {A I : Type} [Fintype A] (S : Finset I) (f : I → A → ℚ) :
    finiteUniformMean (fun a => ∑ i∈S, f i a)=∑ i∈S, finiteUniformMean (f i) := by
  unfold finiteUniformMean
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_add_left {A : Type} [Fintype A] (f g h : A → ℚ) :
    finiteUniformCov (fun a => f a+g a) h=finiteUniformCov f h+finiteUniformCov g h := by
  unfold finiteUniformCov
  simp_rw [add_mul,finiteUniformMean_add]
  ring

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_comm {A : Type} [Fintype A] (f g : A → ℚ) :
    finiteUniformCov f g=finiteUniformCov g f := by
  unfold finiteUniformCov
  rw [show (fun a => f a*g a)=(fun a => g a*f a) by funext a; exact mul_comm _ _,mul_comm (finiteUniformMean f)]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_add_right {A : Type} [Fintype A] (f g h : A → ℚ) :
    finiteUniformCov f (fun a => g a+h a)=finiteUniformCov f g+finiteUniformCov f h := by
  rw [finiteUniformCov_comm f,finiteUniformCov_add_left,finiteUniformCov_comm g f,finiteUniformCov_comm h f]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_zero_left {A : Type} [Fintype A] (f : A → ℚ) :
    finiteUniformCov (fun _ : A => 0) f=0 := by simp [finiteUniformCov,finiteUniformMean_zero]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_const_left {A : Type} [Fintype A] [Nonempty A] (c : ℚ) (f : A → ℚ) :
    finiteUniformCov (fun _ : A => c) f=0 := by
  rw [finiteUniformCov,finiteUniformMean_const_mul,finiteUniformMean_const,sub_self]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_sum_left {A I : Type} [Fintype A] (S : Finset I)
    (f : I → A → ℚ) (g : A → ℚ) :
    finiteUniformCov (fun a => ∑ i∈S, f i a) g=∑ i∈S, finiteUniformCov (f i) g := by
  induction S using Finset.induction_on with
  | empty => simp [finiteUniformCov_zero_left]
  | @insert i S hi ih =>
    simp_rw [sum_insert hi,finiteUniformCov_add_left,ih]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_sum_right {A I : Type} [Fintype A] (S : Finset I)
    (f : A → ℚ) (g : I → A → ℚ) :
    finiteUniformCov f (fun a => ∑ i∈S, g i a)=∑ i∈S, finiteUniformCov f (g i) := by
  rw [finiteUniformCov_comm f,finiteUniformCov_sum_left]
  simp_rw [finiteUniformCov_comm _ f]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def uniformTreeExpect (n : ℕ) (f : LabelledTree (Fin n) → ℚ) : ℚ :=
  finiteUniformMean f

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def uniformTreeCov (n : ℕ) (f g : LabelledTree (Fin n) → ℚ) : ℚ :=
  finiteUniformCov f g

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem uniformTreeExpect_indicator (n : ℕ) (P : LabelledTree (Fin n) → Prop) [DecidablePred P] :
    uniformTreeExpect n (fun T => if P T then 1 else 0)=uniformTreeProb n P :=
  finiteUniformMean_indicator P

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def actualTreeDegree (n : ℕ) (i : Fin n) (T : LabelledTree (Fin n)) : ℚ :=
  (T.val.degree i:ℚ)

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def actualLeafCount (n : ℕ) (T : LabelledTree (Fin n)) : ℕ :=
  (univ.filter (fun i => T.val.degree i=1)).card

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem degreeMinusOne_count (n : ℕ) (hn : 2≤n) (i : Fin n) (k : ℕ) :
    Nat.card {T : LabelledTree (Fin n) // T.val.degree i-1=k} =
      (n-2).choose k*(n-1)^(n-2-k) := by
  cases n with
  | zero => omega
  | succ n =>
    have e : {T : LabelledTree (Fin (n+1)) // T.val.degree i-1=k} ≃
        OccurrenceFunctions (n+1-2) n k i :=
      Equiv.subtypeEquiv (pruferBijection (n+1) hn) (fun T => by
        rw [pruferBijection_rootOccurrences n (by omega)])
    rw [Nat.card_congr e,occurrenceFunctions_count,show n+1-1=n by omega]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem degreeMinusOne_distribution (n : ℕ) (hn : 2≤n) (i : Fin n) (k : ℕ) :
    uniformTreeProb n (fun T => T.val.degree i-1=k) =
      ((n-2).choose k:ℚ)*(1/(n:ℚ))^k*(1-1/(n:ℚ))^(n-2-k) := by
  unfold uniformTreeProb
  rw [degreeMinusOne_count n hn i k,cayley_unrooted n hn,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hminus : 1-1/(n:ℚ) = ((n-1:ℕ):ℚ)/(n:ℚ) := by
    rw [Nat.cast_sub (by omega : 1≤n)]
    push_cast
    field_simp
  rw [hminus]
  by_cases hk : k≤n-2
  · rw [div_pow,div_pow,one_pow]
    rw [show n-2=k+(n-2-k) by omega,pow_add]
    field_simp
    rw [show k+(n-2-k)-k=n-2-k by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-2<k)]
    simp


/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def FixedWordPositions (m n : ℕ) (S : Finset (Fin m)) (a : S → Fin n) :=
  {f : Fin m → Fin n // ∀ i : S, f i.val=a i}

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def fixedWordPositionsEquiv (m n : ℕ) (S : Finset (Fin m)) (a : S → Fin n) :
    FixedWordPositions m n S a ≃ (↥(Sᶜ : Finset (Fin m)) → Fin n) where
  toFun f i := f.val i.val
  invFun g := ⟨fun i => if h : i∈S then a ⟨i,h⟩ else g ⟨i,mem_compl.mpr h⟩,by
    intro i; simp only [dif_pos i.property]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases h : i∈S
    · simp only [dif_pos h]
      exact (f.property ⟨i,h⟩).symm
    · simp only [dif_neg h]
  right_inv g := by
    funext i
    simp only [dif_neg (mem_compl.mp i.property)]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem fixedWordPositions_count (m n : ℕ) (S : Finset (Fin m)) (a : S → Fin n) :
    Nat.card (FixedWordPositions m n S a)=n^(m-S.card) := by
  rw [Nat.card_congr (fixedWordPositionsEquiv m n S a),Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteWord_card (m n : ℕ) : Nat.card (Fin m → Fin n)=n^m := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem uniformWord_fixed_positions_prob (m n : ℕ) (hn : 0<n)
    (S : Finset (Fin m)) (a : S → Fin n) :
    finiteUniformMean (fun f : Fin m → Fin n => if ∀ i : S, f i.val=a i then 1 else 0) =
      (1/(n:ℚ))^S.card := by
  rw [finiteUniformMean_indicator]
  change (Nat.card (FixedWordPositions m n S a):ℚ)/(Nat.card (Fin m → Fin n):ℚ)=_
  rw [fixedWordPositions_count,finiteWord_card,Nat.cast_pow,Nat.cast_pow,div_pow,one_pow]
  have hS : S.card≤m := by simpa using card_le_univ S
  have hp := pow_add (n:ℚ) (m-S.card) S.card
  rw [show m-S.card+S.card=m by omega] at hp
  rw [hp]
  have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
def wordIndicator {m n : ℕ} (r : Fin m) (i : Fin n) (f : Fin m → Fin n) : ℚ :=
  if f r=i then 1 else 0

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem wordIndicator_mean {m n : ℕ} (hn : 0<n) (r : Fin m) (i : Fin n) :
    finiteUniformMean (wordIndicator r i)=1/(n:ℚ) := by
  have h := uniformWord_fixed_positions_prob m n hn {r} (fun _ => i)
  rw [card_singleton,pow_one] at h
  rw [←h]
  congr 1
  funext f
  unfold wordIndicator
  congr 1
  apply propext
  constructor
  · intro hf j
    rw [mem_singleton.mp j.property,hf]
  · intro hf
    exact hf ⟨r,mem_singleton_self r⟩

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem wordIndicator_mixed_mean {m n : ℕ} (hn : 0<n) (r s : Fin m) (hrs : r≠s)
    (i j : Fin n) :
    finiteUniformMean (fun f => wordIndicator r i f*wordIndicator s j f)=1/(n:ℚ)^2 := by
  let S : Finset (Fin m) := {r,s}
  let a : S → Fin n := fun v => if v.val=r then i else j
  have hs : S.card=2 := by simp [S,hrs]
  have h := uniformWord_fixed_positions_prob m n hn S a
  rw [hs,div_pow,one_pow] at h
  rw [←h]
  congr 1
  funext f
  have he : (∀ v : S, f v.val=a v) ↔ f r=i ∧ f s=j := by
    constructor
    · intro h
      exact ⟨by simpa [a] using h ⟨r,by simp [S]⟩,
        by simpa [a,hrs.symm] using h ⟨s,by simp [S]⟩⟩
    · rintro ⟨hr,hs⟩ v
      have hv : v.val∈({r,s} : Finset (Fin m)) := v.property
      rcases mem_insert.mp hv with he|he
      · simp [a,he,hr]
      · simp [a,mem_singleton.mp he,hs,hrs.symm]
  unfold wordIndicator
  by_cases hr : f r=i
  · by_cases hs : f s=j
    · have hyes := he.mpr ⟨hr,hs⟩
      simp only [if_pos hr,if_pos hs,if_pos hyes,one_mul]
    · have hno := fun h => hs (he.mp h).2
      simp only [if_pos hr,if_neg hs,if_neg hno,mul_zero]
  · have hno := fun h => hr (he.mp h).1
    simp only [if_neg hr,if_neg hno,zero_mul]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem wordIndicator_same_position_zero {m n : ℕ} (r : Fin m) (i j : Fin n) (hij : i≠j) :
    finiteUniformMean (fun f => wordIndicator r i f*wordIndicator r j f)=0 := by
  rw [←finiteUniformMean_zero (A:=Fin m → Fin n)]
  congr 1
  funext f
  unfold wordIndicator
  by_cases h : f r=i
  · simp [h,hij]
  · simp [h]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem wordIndicator_cov {m n : ℕ} (hn : 0<n) (r s : Fin m) (i j : Fin n) (hij : i≠j) :
    finiteUniformCov (wordIndicator r i) (wordIndicator s j) =
      if r=s then -(1/(n:ℚ)^2) else 0 := by
  unfold finiteUniformCov
  rw [wordIndicator_mean hn,wordIndicator_mean hn]
  by_cases h : r=s
  · subst s
    rw [wordIndicator_same_position_zero r i j hij,if_pos rfl]
    ring
  · rw [wordIndicator_mixed_mean hn r s h i j,if_neg h]
    ring

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem pruferBijection_occurrences (n : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) (i : Fin n) :
    (univ.filter (fun r => pruferBijection n hn T r=i)).card=T.val.degree i-1 := by
  cases n with
  | zero => omega
  | succ n => exact pruferBijection_rootOccurrences n (by omega) T i

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualDegree_word_sum (n : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) (i : Fin n) :
    actualTreeDegree n i T=1+∑ r : Fin (n-2), wordIndicator r i (pruferBijection n hn T) := by
  unfold actualTreeDegree wordIndicator
  rw [sum_boole,pruferBijection_occurrences n hn T i]
  have hp := prufer_actualDegree_pos n hn T i
  rw [Nat.cast_sub (by omega : 1≤T.val.degree i)]
  push_cast
  ring


/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem finiteUniformCov_shift_one {A : Type} [Fintype A] [Nonempty A] (f g : A → ℚ) :
    finiteUniformCov (fun a => 1+f a) (fun a => 1+g a)=finiteUniformCov f g := by
  rw [finiteUniformCov_add_left,finiteUniformCov_const_left,zero_add,finiteUniformCov_add_right,
    finiteUniformCov_comm f (fun _ => 1),finiteUniformCov_const_left,zero_add]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem wordCount_cov (m n : ℕ) (hn : 0<n) (i j : Fin n) (hij : i≠j) :
    finiteUniformCov (fun f => ∑ r : Fin m, wordIndicator r i f)
      (fun f => ∑ s : Fin m, wordIndicator s j f) = -(m:ℚ)/(n:ℚ)^2 := by
  rw [finiteUniformCov_sum_left]
  simp_rw [finiteUniformCov_sum_right]
  have h (r : Fin m) : ∑ s : Fin m, finiteUniformCov (wordIndicator r i) (wordIndicator s j)=
      -(1/(n:ℚ)^2) := by
    simp_rw [wordIndicator_cov hn r _ i j hij]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [hs.symm]
    · simp
  simp_rw [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualTreeDegree_cov (n : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j) :
    uniformTreeCov n (actualTreeDegree n i) (actualTreeDegree n j) =
      -((n-2:ℕ):ℚ)/(n:ℚ)^2 := by
  let e := pruferBijection n hn
  let f (i : Fin n) (p : Fin (n-2) → Fin n) : ℚ :=
    ∑ r : Fin (n-2), wordIndicator r i p
  have h (i : Fin n) : actualTreeDegree n i = fun T => 1+f i (e T) := by
    funext T
    exact actualDegree_word_sum n hn T i
  unfold uniformTreeCov
  rw [h i,h j,finiteUniformCov_equiv e (fun p => 1+f i p) (fun p => 1+f j p)]
  letI : Nonempty (Fin (n-2) → Fin n) := ⟨fun _ => ⟨0,by omega⟩⟩
  rw [finiteUniformCov_shift_one]
  exact wordCount_cov (n-2) n (by omega) i j hij

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualTreeDegree_mean (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeExpect n (actualTreeDegree n i)=1+((n-2:ℕ):ℚ)/(n:ℚ) := by
  let e := pruferBijection n hn
  let f (p : Fin (n-2) → Fin n) : ℚ := ∑ r : Fin (n-2), wordIndicator r i p
  have h : actualTreeDegree n i = fun T => 1+f (e T) := by
    funext T
    exact actualDegree_word_sum n hn T i
  unfold uniformTreeExpect
  rw [h,finiteUniformMean_equiv e (fun p => 1+f p)]
  letI : Nonempty (Fin (n-2) → Fin n) := ⟨fun _ => ⟨0,by omega⟩⟩
  rw [finiteUniformMean_add,finiteUniformMean_const]
  unfold f
  rw [finiteUniformMean_sum]
  simp_rw [wordIndicator_mean (show 0<n by omega),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualLeaf_probability (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeProb n (fun T => T.val.degree i=1)=(1-1/(n:ℚ))^(n-2) := by
  have he : (fun T : LabelledTree (Fin n) => T.val.degree i=1)=
      (fun T : LabelledTree (Fin n) => T.val.degree i-1=0) := by
    funext T
    apply propext
    have h := prufer_actualDegree_pos n hn T i
    omega
  rw [he,degreeMinusOne_distribution n hn i 0]
  norm_num

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualLeafCount_indicator_sum (n : ℕ) (T : LabelledTree (Fin n)) :
    (actualLeafCount n T:ℚ)=∑ i : Fin n, if T.val.degree i=1 then 1 else 0 := by
  unfold actualLeafCount
  rw [sum_boole]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualLeafExpectation (n : ℕ) (hn : 2≤n) :
    uniformTreeExpect n (fun T => (actualLeafCount n T:ℚ))=
      (n:ℚ)*(1-1/(n:ℚ))^(n-2) := by
  unfold uniformTreeExpect
  simp_rw [actualLeafCount_indicator_sum]
  rw [finiteUniformMean_sum]
  have h (i : Fin n) : finiteUniformMean (fun T : LabelledTree (Fin n) =>
      if T.val.degree i=1 then 1 else 0)=(1-1/(n:ℚ))^(n-2) :=
    (uniformTreeExpect_indicator n _).trans (actualLeaf_probability n hn i)
  simp_rw [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualPrufer_two_empty (T : LabelledTree (Fin 2)) :
    pruferCode 2 (by decide) T=[] :=
  List.length_eq_zero_iff.mp (pruferCode_length 2 (by decide) T)

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualTreeDegree_two (T : LabelledTree (Fin 2)) (i : Fin 2) : T.val.degree i=1 := by
  have h := pruferBijection_occurrences 2 (by decide) T i
  have hn : (univ.filter (fun r : Fin (2-2) => pruferBijection 2 (by decide) T r=i)).card=0 := by
    exact card_eq_zero.mpr (by ext r; exact Fin.elim0 r)
  rw [hn] at h
  have hp := prufer_actualDegree_pos 2 (by decide) T i
  omega

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem degreeMinusOne_two_probability (i : Fin 2) (k : ℕ) :
    uniformTreeProb 2 (fun T => T.val.degree i-1=k) = if k=0 then 1 else 0 := by
  rw [degreeMinusOne_distribution 2 (by decide) i k]
  by_cases h : k=0
  · subst k
    norm_num
  · have hc : (2-2).choose k=0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hc]
    simp [h]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualLeafCount_two (T : LabelledTree (Fin 2)) : actualLeafCount 2 T=2 := by
  unfold actualLeafCount
  simp [actualTreeDegree_two]

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualTreeDegree_two_cov (i j : Fin 2) (hij : i≠j) :
    uniformTreeCov 2 (actualTreeDegree 2 i) (actualTreeDegree 2 j)=0 := by
  rw [actualTreeDegree_cov 2 (by decide) i j hij]
  norm_num

/-- Math Workspace anchor: h-853c38f0d84d3c0b -/
theorem actualLeafExpectation_two :
    uniformTreeExpect 2 (fun T => (actualLeafCount 2 T:ℚ))=2 := by
  rw [actualLeafExpectation 2 (by decide)]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
