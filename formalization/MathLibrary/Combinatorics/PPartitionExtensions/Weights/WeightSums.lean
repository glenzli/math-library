import MathLibrary.Combinatorics.PPartitionExtensions.LinearExtensions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename

namespace MathLibrary.Combinatorics.PPartitionExtensions.Weights

open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {n m : ℕ} {P : Type*}

/-- Positive batch indices up to `m` have the same underlying size as `Fin m`. -/
def batchEquivFin (m : ℕ) : BoundedBatch m ≃ Fin m where
  toFun b := ⟨b.val - 1, by
    have h := b.property
    omega⟩
  invFun i := ⟨i.val + 1, Nat.succ_pos _, i.isLt⟩
  left_inv b := Subtype.ext (by
    change b.val - 1 + 1 = b.val
    have h := b.property
    omega)
  right_inv i := Fin.ext (by simp)

/-- Positions are numbered from zero, and each descent is indexed by its left endpoint. -/
noncomputable def descentSet (label : P ≃ Fin n) (w : Fin n ≃ P) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦
    ∃ j : Fin n, j.val = i.val + 1 ∧ label (w j) < label (w i)

/-- All adjacent batches are nondecreasing, with strictness at each designated position. -/
def RespectsDescents (D : Finset (Fin n)) (a : Fin n → BoundedBatch m) : Prop :=
  ∀ i j, j.val = i.val + 1 → a i ≤ a j ∧ (i ∈ D → a i < a j)

/-- The positional descent condition specializes to the earlier labeled-extension predicate. -/
theorem sequence_conditions_iff_respects_descents (label : P ≃ Fin n)
    (w : Fin n ≃ P) (a : Fin n → BoundedBatch m) :
    SequenceConditions label w a ↔ RespectsDescents (descentSet label w) a := by
  have hmem {i j : Fin n} (hij : j.val = i.val + 1) :
      i ∈ descentSet label w ↔ label (w j) < label (w i) := by
    simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hd⟩
      have hkj : k = j := Fin.ext (hk.trans hij.symm)
      simpa only [hkj] using hd
    · exact fun hd ↦ ⟨j, hij, hd⟩
  constructor
  · intro h i j hij
    exact ⟨(h i j hij).1, fun hd ↦ (h i j hij).2 ((hmem hij).mp hd)⟩
  · intro h i j hij
    exact ⟨(h i j hij).1, fun hd ↦ (h i j hij).2 ((hmem hij).mpr hd)⟩

abbrev Words (D : Finset (Fin n)) (m : ℕ) :=
  {a : Fin n → BoundedBatch m // RespectsDescents D a}

local instance (m : ℕ) : Fintype (BoundedBatch m) :=
  Fintype.ofEquiv (Fin m) (batchEquivFin m).symm

section Weight

variable [PartialOrder P]
variable {R : Type*} [CommSemiring R]

/-- The sum of products of batch weights over all admissible assignments. -/
noncomputable def partitionWeightSum [Fintype P] (label : P ≃ Fin n)
    (x : BoundedBatch m → R) : R :=
  ∑ f : PPartitions label (BoundedBatch m), ∏ p : P, x (f.val p)

/-- The weight polynomial of a weakly increasing list with specified strict steps. -/
noncomputable def fundamentalWeight (D : Finset (Fin n)) (x : BoundedBatch m → R) : R :=
  ∑ a : Words D m, ∏ i : Fin n, x (a.val i)

/-- The equivalence of assignments and admissible lists preserves the product
of weights, since every element occupies exactly one position. -/
theorem partition_weight_sum_eq [Fintype P] (label : P ≃ Fin n) (x : BoundedBatch m → R) :
    partitionWeightSum label x =
      ∑ w : {w : Fin n ≃ P // IsExtension w}, fundamentalWeight (descentSet label w.val) x := by
  calc
    _ = ∑ a : ExtensionSequences label (BoundedBatch m), ∏ i : Fin n, x (a.2.val i) := by
      apply Fintype.sum_equiv (partition_extension_equiv label)
      intro f
      rw [(partition_extension_equiv_apply label f).2]
      exact ((stable_order label f.val).prod_comp (fun p ↦ x (f.val p))).symm
    _ = ∑ w : {w : Fin n ≃ P // IsExtension w},
        ∑ a : {a : Fin n → BoundedBatch m // SequenceConditions label w.val a},
          ∏ i : Fin n, x (a.val i) := Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      apply Fintype.sum_equiv
        (Equiv.subtypeEquivRight (fun a ↦ sequence_conditions_iff_respects_descents label w.val a))
      intro a
      rfl

/-- Specializing the weights to the independent variables gives the counting polynomial. -/
noncomputable def partitionPolynomial [Fintype P] (label : P ≃ Fin n) (m : ℕ) :
    MvPolynomial (BoundedBatch m) ℕ :=
  partitionWeightSum label MvPolynomial.X

/-- The finite-truncation identity in the multivariate polynomial ring. -/
theorem partition_polynomial_eq [Fintype P] (label : P ≃ Fin n) (m : ℕ) :
    partitionPolynomial label m =
      ∑ w : {w : Fin n ≃ P // IsExtension w},
        fundamentalWeight (descentSet label w.val) (MvPolynomial.X (R := ℕ) (σ := BoundedBatch m)) :=
  partition_weight_sum_eq label MvPolynomial.X

end Weight

/-- The number of required strict steps before a position. -/
def priorDescents (D : Finset (Fin n)) (i : Fin n) : ℕ :=
  (D.filter fun j ↦ j < i).card

theorem prior_descents_adjacent (D : Finset (Fin n)) {i j : Fin n} (hij : j.val = i.val + 1) :
    priorDescents D j = priorDescents D i + if i ∈ D then 1 else 0 := by
  unfold priorDescents
  by_cases hi : i ∈ D
  · have hs : D.filter (fun k ↦ k < j) = insert i (D.filter fun k ↦ k < i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def]
      constructor
      · rintro ⟨hk, hkj⟩
        by_cases h : k.val = i.val
        · exact Or.inl (Fin.ext h)
        · exact Or.inr ⟨hk, by omega⟩
      · rintro (rfl | ⟨hk, hki⟩)
        · exact ⟨hi, by omega⟩
        · exact ⟨hk, by omega⟩
    rw [hs, Finset.card_insert_of_notMem (by simp), if_pos hi]
  · have hs : D.filter (fun k ↦ k < j) = D.filter (fun k ↦ k < i) := by
      ext k
      simp only [Finset.mem_filter, Fin.lt_def]
      constructor
      · rintro ⟨hk, hkj⟩
        have hn : k.val ≠ i.val := fun he ↦ hi (Fin.ext he ▸ hk)
        exact ⟨hk, by omega⟩
      · exact fun ⟨hk, hki⟩ ↦ ⟨hk, by omega⟩
    simp only [hs, if_neg hi, Nat.add_zero]

theorem prior_descents_le (D : Finset (Fin n)) (i : Fin n) :
    priorDescents D i ≤ D.card :=
  Finset.card_filter_le _ _

private theorem prior_descents_zero {k : ℕ} (D : Finset (Fin (k + 1))) :
    priorDescents D 0 = 0 := by
  simp [priorDescents]

private theorem prior_descents_last {k : ℕ} (D : Finset (Fin (k + 1)))
    (hD : Fin.last k ∉ D) : priorDescents D (Fin.last k) = D.card := by
  obtain hs : D.filter (fun j ↦ j < Fin.last k) = D := by
    apply Finset.filter_true_of_mem
    intro i hi
    have hne : i.val ≠ k := fun he ↦ by
      have heq : i = Fin.last k := Fin.ext he
      exact hD (heq ▸ hi)
    have hv := i.isLt
    change i.val < k
    omega
  exact congrArg Finset.card hs

theorem last_not_mem_descent_set {k : ℕ} (label : P ≃ Fin (k + 1)) (w : Fin (k + 1) ≃ P) :
    Fin.last k ∉ descentSet label w := by
  simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨j, hj, _⟩
  have hval := j.isLt
  change j.val = k + 1 at hj
  omega

private def shiftedValue (D : Finset (Fin n)) (a : Words D m) (i : Fin n) : ℤ :=
  (a.val i).val - priorDescents D i

private theorem shifted_value_monotone {k : ℕ} {D : Finset (Fin (k + 1))}
    (a : Words D m) : Monotone (shiftedValue D a) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have h := a.property i.castSucc i.succ rfl
  have hw : (a.val i.castSucc).val ≤ (a.val i.succ).val := h.1
  have hs (hi : i.castSucc ∈ D) : (a.val i.castSucc).val < (a.val i.succ).val := h.2 hi
  unfold shiftedValue
  rw [prior_descents_adjacent D (i := i.castSucc) (j := i.succ) rfl]
  by_cases hi : i.castSucc ∈ D
  · simp only [if_pos hi]
    have := hs hi
    omega
  · simp only [if_neg hi, Nat.add_zero]
    omega

private theorem shifted_value_bounds {k : ℕ} {D : Finset (Fin (k + 1))}
    (hD : Fin.last k ∉ D) (a : Words D m) (i : Fin (k + 1)) :
    1 ≤ shiftedValue D a i ∧ shiftedValue D a i ≤ (m : ℤ) - D.card := by
  have hmono := shifted_value_monotone a
  have hl := hmono (show 0 ≤ i from Fin.zero_le _)
  have hu := hmono (Fin.le_last i)
  have hfirst := (a.val 0).property.1
  have hlast := (a.val (Fin.last k)).property.2
  simp only [shiftedValue, prior_descents_zero, prior_descents_last D hD] at hl hu
  unfold shiftedValue
  constructor <;> omega

abbrev WeakLists (n q : ℕ) := {b : Fin n → BoundedBatch q // Monotone b}

/-- Removing the cumulative number of descents yields an ordinary weak list. -/
def stripDescents {k : ℕ} {D : Finset (Fin (k + 1))}
    (hD : Fin.last k ∉ D) (a : Words D m) : WeakLists (k + 1) (m - D.card) where
  val i := ⟨(a.val i).val - priorDescents D i, by
    have h := shifted_value_bounds hD a i
    dsimp [shiftedValue] at h
    constructor <;> omega⟩
  property := by
    intro i j hij
    have h := shifted_value_monotone a hij
    change (a.val i).val - priorDescents D i ≤ (a.val j).val - priorDescents D j
    dsimp [shiftedValue] at h
    omega

/-- Adding the cumulative number of descents restores the strict steps. -/
def restoreDescents {k : ℕ} (D : Finset (Fin (k + 1)))
    (b : WeakLists (k + 1) (m - D.card)) : Words D m where
  val i := ⟨(b.val i).val + priorDescents D i, by
    have h := (b.val i).property
    have hprior := prior_descents_le D i
    constructor <;> omega⟩
  property := by
    intro i j hij
    have hle : i ≤ j := by
      change i.val ≤ j.val
      omega
    have hweak : (b.val i).val ≤ (b.val j).val := b.property hle
    have hstep := prior_descents_adjacent D hij
    change (b.val i).val + priorDescents D i ≤ (b.val j).val + priorDescents D j ∧
      (i ∈ D → (b.val i).val + priorDescents D i < (b.val j).val + priorDescents D j)
    by_cases hi : i ∈ D
    · simp only [if_pos hi] at hstep
      exact ⟨by omega, fun _ ↦ by omega⟩
    · simp only [if_neg hi, Nat.add_zero] at hstep
      exact ⟨by omega, fun h ↦ (hi h).elim⟩

/-- The two cumulative-descent shifts are inverse. -/
def stripDescentEquiv {k : ℕ} {D : Finset (Fin (k + 1))}
    (hD : Fin.last k ∉ D) : Words D m ≃ WeakLists (k + 1) (m - D.card) where
  toFun := stripDescents hD
  invFun := restoreDescents D
  left_inv a := Subtype.ext (funext fun i ↦ Subtype.ext (by
    have hb := (shifted_value_bounds hD a i).1
    dsimp [shiftedValue] at hb
    change (a.val i).val - priorDescents D i + priorDescents D i = (a.val i).val
    omega))
  right_inv b := Subtype.ext (funext fun i ↦ Subtype.ext (by
    change (b.val i).val + priorDescents D i - priorDescents D i = (b.val i).val
    omega))

/-- A word with at least one position requires a batch for the first entry
and one more batch for every designated increase. -/
theorem no_word_of_bound_le_descents {k : ℕ} {D : Finset (Fin (k + 1))}
    (hD : Fin.last k ∉ D) (hm : m ≤ D.card) : IsEmpty (Words D m) :=
  ⟨fun a ↦ by
    have hb := ((stripDescents hD a).val 0).property
    omega⟩

private def weakToStrict {k q : ℕ} (b : WeakLists (k + 1) q) :
    Fin (k + 1) ↪o Fin (q + k) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(b.val i).val - 1 + i.val, by
      have h := (b.val i).property
      have hi := i.isLt
      omega⟩)
    (by
      intro i j hij
      have hw : (b.val i).val ≤ (b.val j).val := b.property hij.le
      change i.val < j.val at hij
      change (b.val i).val - 1 + i.val < (b.val j).val - 1 + j.val
      omega)

private def strictOffset {k q : ℕ} (e : Fin (k + 1) ↪o Fin (q + k)) (i : Fin (k + 1)) : ℤ :=
  (e i).val - i.val

private theorem strict_offset_monotone {k q : ℕ} (e : Fin (k + 1) ↪o Fin (q + k)) :
    Monotone (strictOffset e) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have he := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  change (e i.castSucc).val < (e i.succ).val at he
  change (↑(e i.castSucc).val : ℤ) - i.val ≤ (↑(e i.succ).val : ℤ) - (i.val + 1)
  omega

private theorem strict_offset_bounds {k q : ℕ} (e : Fin (k + 1) ↪o Fin (q + k)) (i : Fin (k + 1)) :
    0 ≤ strictOffset e i ∧ strictOffset e i < q := by
  have hmono := strict_offset_monotone e
  have h0 := hmono (Fin.zero_le i)
  have hk := hmono (Fin.le_last i)
  have hb := (e (Fin.last k)).isLt
  change (↑(e 0).val : ℤ) - 0 ≤ strictOffset e i at h0
  change strictOffset e i ≤ (↑(e (Fin.last k)).val : ℤ) - k at hk
  constructor <;> omega

private def strictToWeak {k q : ℕ} (e : Fin (k + 1) ↪o Fin (q + k)) :
    WeakLists (k + 1) q where
  val i := ⟨(e i).val + 1 - i.val, by
    have h := strict_offset_bounds e i
    dsimp [strictOffset] at h
    constructor <;> omega⟩
  property := by
    intro i j hij
    have h := strict_offset_monotone e hij
    dsimp [strictOffset] at h
    change (e i).val + 1 - i.val ≤ (e j).val + 1 - j.val
    omega

/-- Adding the zero-based position bijects weak lists with strictly increasing
choices of the same length from the enlarged interval. -/
def weakListEquivIncreasing (k q : ℕ) :
    WeakLists (k + 1) q ≃ (Fin (k + 1) ↪o Fin (q + k)) where
  toFun := weakToStrict
  invFun := strictToWeak
  left_inv b := Subtype.ext (funext fun i ↦ Subtype.ext (by
    have hb := (b.val i).property
    change (b.val i).val - 1 + i.val + 1 - i.val = (b.val i).val
    omega))
  right_inv e := by
    ext i
    have he := (strict_offset_bounds e i).1
    dsimp [strictOffset] at he
    change (e i).val + 1 - i.val - 1 + i.val = (e i).val
    omega

/-- An increasing list is determined by its image, enumerated in order. -/
noncomputable def increasingEquivSubsets (n q : ℕ) :
    (Fin n ↪o Fin q) ≃ (Finset.univ.powersetCard n : Finset (Finset (Fin q))) where
  toFun e := ⟨Finset.univ.map e.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  invFun s := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
  left_inv e := by
    apply OrderEmbedding.range_eq_iff.mp
    rw [Finset.range_orderEmbOfFin]
    ext i
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
    rfl
  right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.val _)

/-- The textbook counting bijection for words with specified strict steps. -/
noncomputable def descentWordEquivSubsets {k : ℕ} {D : Finset (Fin (k + 1))}
    (hD : Fin.last k ∉ D) :
    Words D m ≃ (Finset.univ.powersetCard (k + 1) : Finset (Finset (Fin (m - D.card + k)))) :=
  (stripDescentEquiv hD).trans
    ((weakListEquivIncreasing k (m - D.card)).trans (increasingEquivSubsets _ _))

theorem card_words_with_descents {k : ℕ} {D : Finset (Fin (k + 1))}
    (hD : Fin.last k ∉ D) (hm : D.card + 1 ≤ m) :
    Fintype.card (Words D m) = (m + (k + 1) - 1 - D.card).choose (k + 1) := by
  rw [Fintype.card_congr (descentWordEquivSubsets hD), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- A word of length zero contains no choices, even over the zero-batch alphabet. -/
theorem card_empty_words (m : ℕ) (D : Finset (Fin 0)) : Fintype.card (Words D m) = 1 := by
  letI : Unique (Words D m) := {
    default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
    uniq := fun a ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)
  }
  exact Fintype.card_unique

/-- Evaluation along a listing converts its assignment class to the admissible words. -/
def extensionClassEquivWords (label : P ≃ Fin n) (w : Fin n ≃ P) :
    {f : P → BoundedBatch m // SequenceConditions label w (f ∘ w)} ≃
      Words (descentSet label w) m :=
  (assignment_sequence_equiv label w).trans
    (Equiv.subtypeEquivRight (fun a ↦ sequence_conditions_iff_respects_descents label w a))

/-- If the bound does not exceed the number of descents, the class is empty. -/
theorem extension_class_empty_of_bound_le_descents {k : ℕ}
    (label : P ≃ Fin (k + 1)) (w : Fin (k + 1) ≃ P) (hm : m ≤ (descentSet label w).card) :
    IsEmpty {f : P → BoundedBatch m // SequenceConditions label w (f ∘ w)} := by
  let h := no_word_of_bound_le_descents (last_not_mem_descent_set label w) hm
  exact ⟨fun f ↦ h.false (extensionClassEquivWords label w f)⟩

/-- The finite class has the stated binomial count once enough batches are available. -/
theorem extension_class_card_choose [Fintype P] {k : ℕ}
    (label : P ≃ Fin (k + 1)) (w : Fin (k + 1) ≃ P) (hm : (descentSet label w).card + 1 ≤ m) :
    Fintype.card {f : P → BoundedBatch m // SequenceConditions label w (f ∘ w)} =
      (m + (k + 1) - 1 - (descentSet label w).card).choose (k + 1) := by
  rw [Fintype.card_congr (extensionClassEquivWords label w)]
  exact card_words_with_descents (last_not_mem_descent_set label w) hm

/-- The zero-length class contains exactly the empty assignment. -/
theorem extension_class_card_empty [Fintype P] (label : P ≃ Fin 0) (w : Fin 0 ≃ P) (m : ℕ) :
    Fintype.card {f : P → BoundedBatch m // SequenceConditions label w (f ∘ w)} = 1 := by
  rw [Fintype.card_congr (extensionClassEquivWords label w)]
  exact card_empty_words m _

/-- The exponent of a variable is the number of occurrences of its batch in the list. -/
noncomputable def wordExponents (a : Fin n → BoundedBatch m) : BoundedBatch m →₀ ℕ :=
  Multiset.toFinsupp (List.ofFn a : Multiset (BoundedBatch m))

theorem word_exponents_eq_sum (a : Fin n → BoundedBatch m) :
    wordExponents a = ∑ i : Fin n, Finsupp.single (a i) 1 := by
  induction n with
  | zero => simp [wordExponents, Multiset.toFinsupp_zero]
  | succ k ih =>
    rw [Fin.sum_univ_succ, ← ih]
    unfold wordExponents
    rw [List.ofFn_succ]
    change Multiset.toFinsupp (a 0 ::ₘ (List.ofFn (fun i : Fin k ↦ a i.succ) : List _)) = _
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

theorem word_product_eq_monomial (a : Fin n → BoundedBatch m) :
    (∏ i : Fin n, MvPolynomial.X (R := ℕ) (a i)) = MvPolynomial.monomial (wordExponents a) 1 := by
  rw [word_exponents_eq_sum, MvPolynomial.monomial_sum_one]
  rfl

/-- A weakly increasing list is determined by its exponent multiplicities. -/
theorem weak_words_eq_of_exponents {a b : Fin n → BoundedBatch m}
    (ha : Monotone a) (hb : Monotone b) (he : wordExponents a = wordExponents b) : a = b := by
  apply List.ofFn_injective
  apply List.Perm.eq_of_sortedLE
  · exact (List.pairwise_ofFn.mpr (fun _ _ hij ↦ ha hij.le)).sortedLE
  · exact (List.pairwise_ofFn.mpr (fun _ _ hij ↦ hb hij.le)).sortedLE
  · exact Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective he)

theorem word_monotone {D : Finset (Fin n)} (a : Words D m) : Monotone a.val := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ k =>
    exact Fin.monotone_iff_le_succ.mpr (fun i ↦ (a.property i.castSucc i.succ rfl).1)

/-- The fixed weakly increasing list contributes exactly once when its
designated strict steps hold, and contributes zero otherwise. -/
theorem fundamental_coeff_for_word (D : Finset (Fin n)) (a : Fin n → BoundedBatch m)
    (ha : Monotone a) :
    MvPolynomial.coeff (wordExponents a) (fundamentalWeight D (MvPolynomial.X (R := ℕ))) =
      if RespectsDescents D a then 1 else 0 := by
  unfold fundamentalWeight
  rw [MvPolynomial.coeff_sum]
  by_cases had : RespectsDescents D a
  · rw [if_pos had, Finset.sum_eq_single (⟨a, had⟩ : Words D m)]
    · simp [word_product_eq_monomial, MvPolynomial.coeff_monomial]
    · intro b _ hb
      have he : wordExponents b.val ≠ wordExponents a := fun h ↦
        hb (Subtype.ext (weak_words_eq_of_exponents (word_monotone b) ha h))
      simp [word_product_eq_monomial, MvPolynomial.coeff_monomial, he]
    · simp
  · rw [if_neg had]
    apply Finset.sum_eq_zero
    intro b _
    have he : wordExponents b.val ≠ wordExponents a := fun h ↦
      had (weak_words_eq_of_exponents (word_monotone b) ha h ▸ b.property)
    simp [word_product_eq_monomial, MvPolynomial.coeff_monomial, he]

/-- The rise positions record the cumulative block boundaries of a weak word. -/
noncomputable def riseSet (a : Fin n → BoundedBatch m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∃ j : Fin n, j.val = i.val + 1 ∧ a i < a j

theorem respects_descents_iff_subset_rises {D : Finset (Fin n)} {a : Fin n → BoundedBatch m}
    (ha : Monotone a) (hD : ∀ i ∈ D, ∃ j : Fin n, j.val = i.val + 1) :
    RespectsDescents D a ↔ D ⊆ riseSet a := by
  simp only [riseSet, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    obtain ⟨j, hij⟩ := hD i hi
    exact ⟨j, hij, (h i j hij).2 hi⟩
  · intro h i j hij
    have hle : i ≤ j := by
      change i.val ≤ j.val
      omega
    refine ⟨ha hle, fun hi ↦ ?_⟩
    obtain ⟨k, hk, hr⟩ := h hi
    have heq : k = j := Fin.ext (hk.trans hij.symm)
    exact heq ▸ hr

/-- The coefficient is the number of extensions whose descents occur at
strict rises of the weakly increasing word with the designated multiplicities. -/
theorem partition_coeff_for_word [PartialOrder P] [Fintype P] (label : P ≃ Fin n)
    (a : Fin n → BoundedBatch m) (ha : Monotone a) :
    MvPolynomial.coeff (wordExponents a) (partitionPolynomial label m) =
      ((Finset.univ : Finset {w : Fin n ≃ P // IsExtension w}).filter
        (fun w ↦ descentSet label w.val ⊆ riseSet a)).card := by
  rw [partition_polynomial_eq, MvPolynomial.coeff_sum, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  have hD (i : Fin n) (hi : i ∈ descentSet label w.val) :
      ∃ j : Fin n, j.val = i.val + 1 := by
    obtain ⟨j, hj, _⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨j, hj⟩
  rw [fundamental_coeff_for_word _ _ ha, respects_descents_iff_subset_rises ha hD]
  by_cases h : descentSet label w.val ⊆ riseSet a <;> simp [h]

/-- The variables of each term are indexed by a list of the same length as the poset. -/
theorem partition_polynomial_homogeneous [PartialOrder P] [Fintype P] (label : P ≃ Fin n) (m : ℕ) :
    (partitionPolynomial label m).IsHomogeneous n := by
  rw [partition_polynomial_eq]
  apply MvPolynomial.IsHomogeneous.sum
  intro w _
  unfold fundamentalWeight
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n ↦ MvPolynomial.X (R := ℕ) (a.val i))
    (fun _ ↦ 1) (fun i _ ↦ MvPolynomial.isHomogeneous_X ℕ (a.val i))

/-- Choosing each batch with its required multiplicity gives the unique weak word. -/
noncomputable def canonicalWord (e : BoundedBatch m →₀ ℕ)
    (hn : e.toMultiset.card = n) (i : Fin n) : BoundedBatch m :=
  (e.toMultiset.sort (· ≤ ·))[i.val]'(by simp [Multiset.length_sort, hn])

private theorem ofFn_canonical_word (e : BoundedBatch m →₀ ℕ) (hn : e.toMultiset.card = n) :
    List.ofFn (canonicalWord e hn) = e.toMultiset.sort (· ≤ ·) := by
  apply List.ext_getElem
  · simp [Multiset.length_sort, hn]
  · intro i h₁ h₂
    simp [canonicalWord]

theorem canonical_word_monotone (e : BoundedBatch m →₀ ℕ) (hn : e.toMultiset.card = n) :
    Monotone (canonicalWord e hn) := by
  have hs : (List.ofFn (canonicalWord e hn)).Pairwise (· ≤ ·) := by
    rw [ofFn_canonical_word]
    exact Multiset.pairwise_sort _ _
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · exact List.pairwise_ofFn.mp hs h
  · exact le_rfl

theorem canonical_word_exponents (e : BoundedBatch m →₀ ℕ) (hn : e.toMultiset.card = n) :
    wordExponents (canonicalWord e hn) = e := by
  unfold wordExponents
  rw [ofFn_canonical_word, Multiset.sort_eq]
  exact Multiset.toFinsupp.apply_symm_apply e

/-- The number of letters of an exponent pattern in batches up to the given batch. -/
noncomputable def prefixMultiplicity (e : BoundedBatch m →₀ ℕ) (b : BoundedBatch m) : ℕ :=
  ∑ x ∈ Finset.Iic b, e x

private theorem prefix_multiplicity_sum_single {ι : Type*} [Fintype ι]
    (a : ι → BoundedBatch m) (c : ι → ℕ) (b : BoundedBatch m) :
    prefixMultiplicity (∑ i, Finsupp.single (a i) (c i)) b =
      ∑ i, if a i ≤ b then c i else 0 := by
  simp only [prefixMultiplicity, Finsupp.finset_sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finsupp.single_apply, Finset.sum_ite_eq', eq_comm]

theorem prefix_multiplicity_word (a : Fin n → BoundedBatch m) (b : BoundedBatch m) :
    prefixMultiplicity (wordExponents a) b =
      ((Finset.univ : Finset (Fin n)).filter (fun i ↦ a i ≤ b)).card := by
  rw [word_exponents_eq_sum, prefix_multiplicity_sum_single, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- A prefix count equals the number of positions before an adjacent cut
exactly when the two adjacent values straddle its batch threshold. -/
theorem prefix_multiplicity_iff_cut {a : Fin n → BoundedBatch m} (ha : Monotone a)
    {i j : Fin n} (hij : j.val = i.val + 1) (b : BoundedBatch m) :
    prefixMultiplicity (wordExponents a) b = i.val + 1 ↔ a i ≤ b ∧ b < a j := by
  rw [prefix_multiplicity_word]
  let below := (Finset.univ : Finset (Fin n)).filter (fun k ↦ a k ≤ b)
  change below.card = i.val + 1 ↔ _
  constructor
  · intro hcard
    constructor
    · by_contra! h
      have hsub : below ⊆ Finset.Iio i := by
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        apply Finset.mem_Iio.mpr
        exact lt_of_not_ge (fun hki ↦ (not_le_of_gt h) ((ha hki).trans hk'))
      have hc := Finset.card_le_card hsub
      rw [hcard, Fin.card_Iio] at hc
      omega
    · by_contra! h
      have hsub : Finset.Iic j ⊆ below := by
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha (Finset.mem_Iic.mp hk)).trans h⟩
      have hc := Finset.card_le_card hsub
      rw [hcard, Fin.card_Iic] at hc
      omega
  · rintro ⟨hi, hj⟩
    have hs : below = Finset.Iic i := by
      ext k
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      constructor
      · intro hk
        by_contra! hik
        have hjk : j ≤ k := by
          change i.val < k.val at hik
          change j.val ≤ k.val
          omega
        exact (not_le_of_gt hj) ((ha hjk).trans hk)
      · exact fun hki ↦ (ha hki).trans hi
    rw [hs, Fin.card_Iic]

/-- The exponents specified by the distinct block letters and their lengths. -/
noncomputable def blockExponents {r : ℕ} (letters : Fin r → BoundedBatch m)
    (lengths : Fin r → ℕ) : BoundedBatch m →₀ ℕ :=
  ∑ t : Fin r, Finsupp.single (letters t) (lengths t)

/-- The left endpoints of cuts at the internal partial sums of the block lengths. -/
noncomputable def blockBoundarySet (n : ℕ) {r : ℕ} (lengths : Fin r → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦
    ∃ t : Fin r, t.val + 1 < r ∧ (∑ s ∈ Finset.Iic t, lengths s) = i.val + 1

private theorem block_multiset_card {r : ℕ} (letters : Fin r → BoundedBatch m)
    (lengths : Fin r → ℕ) :
    (blockExponents letters lengths).toMultiset.card = ∑ t : Fin r, lengths t := by
  rw [blockExponents, Finsupp.toMultiset_sum]
  simp [Multiset.card_nsmul]

private theorem block_prefix_multiplicity {r : ℕ} {letters : Fin r → BoundedBatch m}
    (hletters : StrictMono letters) (lengths : Fin r → ℕ) (t : Fin r) :
    prefixMultiplicity (blockExponents letters lengths) (letters t) =
      ∑ s ∈ Finset.Iic t, lengths s := by
  rw [blockExponents, prefix_multiplicity_sum_single]
  rw [show Finset.Iic t = Finset.univ.filter (fun s ↦ s ≤ t) by ext s; simp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ≤ t
  · simp [hs, hletters.monotone hs]
  · have hn : ¬ letters s ≤ letters t := fun h ↦ hs (hletters.le_iff_le.mp h)
    simp [hs, hn]

private theorem word_value_mem_blocks {r : ℕ} {letters : Fin r → BoundedBatch m} {lengths : Fin r → ℕ}
    {a : Fin n → BoundedBatch m} (he : wordExponents a = blockExponents letters lengths) (i : Fin n) :
    ∃ t : Fin r, letters t = a i := by
  have hcount : 1 ≤ wordExponents a (a i) := by
    rw [word_exponents_eq_sum, Finsupp.finset_sum_apply]
    have h := Finset.single_le_sum
      (f := fun j : Fin n ↦ (Finsupp.single (a j) (1 : ℕ)) (a i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simpa using h
  by_contra! h
  rw [he, blockExponents, Finsupp.finset_sum_apply] at hcount
  simp [h] at hcount

private theorem block_prefix_lt_total {r : ℕ} {lengths : Fin r → ℕ}
    (hpositive : ∀ t, 0 < lengths t) {t : Fin r} (ht : t.val + 1 < r) :
    (∑ s ∈ Finset.Iic t, lengths s) < ∑ s : Fin r, lengths s := by
  let j : Fin r := ⟨t.val + 1, ht⟩
  have hnot : j ∉ Finset.Iic t := by
    rw [Finset.mem_Iic]
    change ¬ t.val + 1 ≤ t.val
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert j (Finset.Iic t))) (f := lengths) (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_insert hnot] at hle
  have hp := hpositive j
  omega

/-- For a monotone word with these block multiplicities the strict rises
are exactly the end positions of its internal blocks. -/
theorem rises_eq_block_boundaries {r : ℕ} {letters : Fin r → BoundedBatch m} {lengths : Fin r → ℕ}
    (hletters : StrictMono letters) (hpositive : ∀ t, 0 < lengths t)
    (hlen : (∑ t : Fin r, lengths t) = n)
    {a : Fin n → BoundedBatch m} (ha : Monotone a)
    (he : wordExponents a = blockExponents letters lengths) :
    riseSet a = blockBoundarySet n lengths := by
  ext i
  simp only [riseSet, blockBoundarySet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hij, hijRise⟩
    obtain ⟨t, ht⟩ := word_value_mem_blocks he i
    have hcut := (prefix_multiplicity_iff_cut ha hij (a i)).mpr ⟨le_rfl, hijRise⟩
    rw [he, ← ht, block_prefix_multiplicity hletters] at hcut
    refine ⟨t, ?_, hcut⟩
    by_contra! hlast
    have hset : Finset.Iic t = Finset.univ := by
      ext s
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      change s.val ≤ t.val
      have hs := s.isLt
      omega
    rw [hset, hlen] at hcut
    have hj := j.isLt
    omega
  · rintro ⟨t, ht, hcut⟩
    have hlt := block_prefix_lt_total hpositive ht
    rw [hlen, hcut] at hlt
    let j : Fin n := ⟨i.val + 1, hlt⟩
    have hc : prefixMultiplicity (wordExponents a) (letters t) = i.val + 1 := by
      rw [he, block_prefix_multiplicity hletters, hcut]
    obtain ⟨hleft, hright⟩ := (prefix_multiplicity_iff_cut ha (j := j) rfl _).mp hc
    exact ⟨j, rfl, hleft.trans_lt hright⟩

/-- The coefficient of a specified product of powers counts precisely the
extensions whose descent sets are contained in the internal partial sums. -/
theorem partition_coeff_for_blocks [PartialOrder P] [Fintype P] (label : P ≃ Fin n) {r : ℕ}
    {letters : Fin r → BoundedBatch m} {lengths : Fin r → ℕ}
    (hletters : StrictMono letters) (hpositive : ∀ t, 0 < lengths t)
    (hlen : (∑ t : Fin r, lengths t) = n) :
    MvPolynomial.coeff (blockExponents letters lengths) (partitionPolynomial label m) =
      ((Finset.univ : Finset {w : Fin n ≃ P // IsExtension w}).filter
        (fun w ↦ descentSet label w.val ⊆ blockBoundarySet n lengths)).card := by
  let e := blockExponents letters lengths
  have hcard : e.toMultiset.card = n := (block_multiset_card letters lengths).trans hlen
  have he := canonical_word_exponents e hcard
  have ha := canonical_word_monotone e hcard
  change MvPolynomial.coeff e (partitionPolynomial label m) = _
  rw [← he, partition_coeff_for_word label _ ha,
    rises_eq_block_boundaries hletters hpositive hlen ha he]

/-- Inclusion of all older batches when one more batch is made available. -/
def includeBatch (m : ℕ) (b : BoundedBatch m) : BoundedBatch (m + 1) :=
  ⟨b.val, b.property.1, b.property.2.trans (Nat.le_succ m)⟩

theorem include_batch_injective (m : ℕ) : Function.Injective (includeBatch m) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun b : BoundedBatch (m + 1) ↦ b.val) h)

private theorem mem_range_include_batch (b : BoundedBatch (m + 1)) :
    b ∈ Set.range (includeBatch m) ↔ b.val ≤ m := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property.2
  · intro h
    exact ⟨⟨b.val, b.property.1, h⟩, Subtype.ext rfl⟩

private theorem kill_compl_old_batch (b : BoundedBatch (m + 1)) (h : b.val ≤ m) :
    (MvPolynomial.X (R := ℕ) b).killCompl (include_batch_injective m) =
      MvPolynomial.X (⟨b.val, b.property.1, h⟩ : BoundedBatch m) := by
  let a : BoundedBatch m := ⟨b.val, b.property.1, h⟩
  have he : includeBatch m a = b := Subtype.ext rfl
  change (MvPolynomial.X (R := ℕ) b).killCompl (include_batch_injective m) = MvPolynomial.X a
  rw [← he, ← MvPolynomial.rename_X, MvPolynomial.killCompl_rename_app]

private theorem kill_compl_new_batch (b : BoundedBatch (m + 1)) (h : ¬ b.val ≤ m) :
    (MvPolynomial.X (R := ℕ) b).killCompl (include_batch_injective m) = 0 := by
  rw [MvPolynomial.killCompl, MvPolynomial.aeval_X,
    dif_neg (fun hb ↦ h ((mem_range_include_batch b).mp hb))]

/-- Old assignments are exactly the assignments that avoid the added batch. -/
def extendBatchEquiv [PartialOrder P] (label : P ≃ Fin n) (m : ℕ) :
    PPartitions label (BoundedBatch m) ≃
      {g : PPartitions label (BoundedBatch (m + 1)) // ∀ p, (g.val p).val ≤ m} where
  toFun f := ⟨⟨fun p ↦ includeBatch m (f.val p), fun _ _ hpq ↦ f.property hpq⟩,
    fun p ↦ (f.val p).property.2⟩
  invFun g := ⟨fun p ↦ ⟨(g.val.val p).val, (g.val.val p).property.1, g.property p⟩,
    fun _ _ hpq ↦ g.val.property hpq⟩
  left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl)
  right_inv := fun _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ Subtype.ext rfl))

/-- Setting the last variable to zero retains exactly the terms that avoid
the last batch, with the earlier variables in their original positions. -/
theorem partition_polynomial_truncate [PartialOrder P] [Fintype P] (label : P ≃ Fin n) (m : ℕ) :
    (partitionPolynomial label (m + 1)).killCompl (include_batch_injective m) =
      partitionPolynomial label m := by
  unfold partitionPolynomial partitionWeightSum
  simp only [map_sum, map_prod]
  let κ := MvPolynomial.killCompl (R := ℕ) (include_batch_injective m)
  let weights (g : PPartitions label (BoundedBatch (m + 1))) :=
    ∏ p : P, κ (MvPolynomial.X (g.val p))
  let okay (g : PPartitions label (BoundedBatch (m + 1))) := ∀ p, (g.val p).val ≤ m
  change (∑ g, weights g) = _
  calc
    _ = ∑ g ∈ Finset.univ.filter okay, weights g := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : okay g
      · rw [if_pos h]
      · rw [if_neg h]
        change ¬ ∀ p, (g.val p).val ≤ m at h
        obtain ⟨p, hp⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ p) (kill_compl_new_batch _ hp)
    _ = ∑ g : Subtype okay, weights g.val :=
      Finset.sum_subtype _ (by simp [okay]) weights
    _ = _ := by
      apply Fintype.sum_equiv (extendBatchEquiv label m).symm
      intro g
      apply Finset.prod_congr rfl
      intro p _
      exact kill_compl_old_batch (g.val.val p) (g.property p)

/-- Increasing the bound preserves every coefficient supported on the old variables. -/
theorem partition_coeff_stable [PartialOrder P] [Fintype P] (label : P ≃ Fin n)
    (e : BoundedBatch m →₀ ℕ) :
    (partitionPolynomial label (m + 1)).coeff (e.mapDomain (includeBatch m)) =
      (partitionPolynomial label m).coeff e := by
  rw [← MvPolynomial.coeff_killCompl (include_batch_injective m), partition_polynomial_truncate]

/-- The zero-length list has one term with an empty product. -/
theorem fundamental_weight_empty {R : Type*} [CommSemiring R] (D : Finset (Fin 0))
    (x : BoundedBatch m → R) : fundamentalWeight D x = 1 := by
  simp [fundamentalWeight, card_empty_words]

end MathLibrary.Combinatorics.PPartitionExtensions.Weights
