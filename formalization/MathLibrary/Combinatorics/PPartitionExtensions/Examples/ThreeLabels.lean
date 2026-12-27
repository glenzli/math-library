import MathLibrary.Combinatorics.PPartitionExtensions.Weights.WeightSums
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace MathLibrary.Combinatorics.PPartitionExtensions.Examples

open scoped BigOperators
open Weights

/-- The actual elements of the three-point V-shaped poset. -/
inductive VPoint
  | a
  | b
  | c
  deriving DecidableEq

open VPoint

instance : PartialOrder VPoint where
  le p q := p = q ∨ q = c
  le_refl p := Or.inl rfl
  le_trans := by
    intro p q r hp hq
    rcases hq with rfl | hr
    · exact hp
    · exact Or.inr hr
  le_antisymm := by
    intro p q hp hq
    rcases hp with h | hq'
    · exact h
    · rcases hq with h | hp'
      · exact h.symm
      · exact hp'.trans hq'.symm

instance : DecidableLE VPoint := fun p q ↦
  inferInstanceAs (Decidable (p = q ∨ q = c))

instance : DecidableLT VPoint := fun p q ↦
  inferInstanceAs (Decidable ((p = q ∨ q = c) ∧ ¬ (q = p ∨ p = c)))

theorem v_lt_iff (p q : VPoint) :
    p < q ↔ (p = a ∧ q = c) ∨ (p = b ∧ q = c) := by
  cases p <;> cases q <;> decide

/-- The labels of `a, b, c` are 1, 2, 3, represented in `Fin 3`. -/
def naturalLabels : VPoint ≃ Fin 3 where
  toFun
    | a => 0
    | b => 1
    | c => 2
  invFun i := if i = 0 then a else if i = 1 then b else c
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype VPoint := Fintype.ofEquiv (Fin 3) naturalLabels.symm

/-- The exercise uses the labels 1, 3, 2 on `a, b, c`. -/
def changedLabels : VPoint ≃ Fin 3 :=
  naturalLabels.trans (Equiv.swap 1 2)

def extensionABC : Fin 3 ≃ VPoint := naturalLabels.symm

def extensionBAC : Fin 3 ≃ VPoint :=
  (Equiv.swap 0 1).trans naturalLabels.symm

theorem is_extension_abc : IsExtension extensionABC := by
  intro p q hpq
  rcases (v_lt_iff p q).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem is_extension_bac : IsExtension extensionBAC := by
  intro p q hpq
  rcases (v_lt_iff p q).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem extensions_iff_abc_or_bac (w : Fin 3 ≃ VPoint) :
    IsExtension w ↔ w = extensionABC ∨ w = extensionBAC := by
  constructor
  · intro hw
    have hh : ∀ i j l : Fin 3, i < l → j < l → i ≠ j →
        (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 1 ∧ j = 0 ∧ l = 2) := by decide
    have hne : w.symm a ≠ w.symm b := fun h ↦ (by decide : a ≠ b) (w.symm.injective h)
    rcases hh _ _ _ (hw (by decide : a < c)) (hw (by decide : b < c)) hne with h | h
    · left
      have he : w.symm = extensionABC.symm := Equiv.ext fun p ↦ by
        cases p
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      exact congrArg Equiv.symm he
    · right
      have he : w.symm = extensionBAC.symm := Equiv.ext fun p ↦ by
        cases p
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      exact congrArg Equiv.symm he
  · rintro (rfl | rfl)
    · exact is_extension_abc
    · exact is_extension_bac

theorem descent_natural_abc : descentSet naturalLabels extensionABC = ∅ := by
  ext i
  simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> decide

theorem descent_natural_bac : descentSet naturalLabels extensionBAC = {0} := by
  ext i
  simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> decide

theorem descent_changed_abc : descentSet changedLabels extensionABC = {1} := by
  ext i
  simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> decide

theorem descent_changed_bac : descentSet changedLabels extensionBAC = {0} := by
  ext i
  simp only [descentSet, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> decide

section Assignments

variable {T : Type*} [LinearOrder T]

theorem natural_partition_iff (f : VPoint → T) :
    IsPPartition naturalLabels f ↔ f a ≤ f c ∧ f b ≤ f c := by
  constructor
  · intro h
    exact ⟨(h (by decide : a < c)).1, (h (by decide : b < c)).1⟩
  · rintro ⟨ha, hb⟩ p q hpq
    rcases (v_lt_iff p q).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, fun h ↦ ((by decide : ¬ naturalLabels c < naturalLabels a) h).elim⟩
    · exact ⟨hb, fun h ↦ ((by decide : ¬ naturalLabels c < naturalLabels b) h).elim⟩

theorem changed_partition_iff (f : VPoint → T) :
    IsPPartition changedLabels f ↔ f a ≤ f c ∧ f b < f c := by
  constructor
  · intro h
    exact ⟨(h (by decide : a < c)).1, (h (by decide : b < c)).2 (by decide)⟩
  · rintro ⟨ha, hb⟩ p q hpq
    rcases (v_lt_iff p q).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, fun h ↦ ((by decide : ¬ changedLabels c < changedLabels a) h).elim⟩
    · exact ⟨hb.le, fun _ ↦ hb⟩

/-- Separate the two independent choices after fixing the batch of `c`. -/
def assignmentFiberEquiv (label : VPoint ≃ Fin 3) (R : T → T → Prop)
    (h : ∀ f, IsPPartition label f ↔ f a ≤ f c ∧ R (f b) (f c)) :
    PPartitions label T ≃ Σ z : T, {x : T // x ≤ z} × {y : T // R y z} where
  toFun f :=
    let hf := (h f.val).mp f.property
    ⟨f.val c, ⟨⟨f.val a, hf.1⟩, ⟨f.val b, hf.2⟩⟩⟩
  invFun g := ⟨fun p ↦ match p with
    | a => g.2.1.val
    | b => g.2.2.val
    | c => g.1, (h _).mpr ⟨g.2.1.property, g.2.2.property⟩⟩
  left_inv f := Subtype.ext (funext fun p ↦ by cases p <;> rfl)
  right_inv g := by
    rcases g with ⟨z, x, y⟩
    rfl

end Assignments

attribute [local instance] Classical.propDecidable

local instance (m : ℕ) : Fintype (BoundedBatch m) :=
  Fintype.ofEquiv (Fin m) (batchEquivFin m).symm

variable {m : ℕ}

/-- Batches strictly earlier than the given batch. -/
def earlier (z : BoundedBatch m) : Finset (BoundedBatch m) :=
  Finset.univ.filter (· < z)

/-- Batches no later than the given batch. -/
def noLater (z : BoundedBatch m) : Finset (BoundedBatch m) :=
  Finset.univ.filter (· ≤ z)

private theorem no_later_eq_insert_earlier (z : BoundedBatch m) :
    noLater z = insert z (earlier z) := by
  ext i
  simp only [noLater, earlier, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt

section Weights

variable {R : Type*} [CommSemiring R]

private theorem weight_sum_by_fiber (label : VPoint ≃ Fin 3) (ord : BoundedBatch m → BoundedBatch m → Prop)
    (h : ∀ f, IsPPartition label f ↔ f a ≤ f c ∧ ord (f b) (f c))
    (x : BoundedBatch m → R) :
    partitionWeightSum label x =
      ∑ z : BoundedBatch m, (∑ i ∈ noLater z, x i) *
        (∑ j ∈ Finset.univ.filter (fun j ↦ ord j z), x j) * x z := by
  calc
    _ = ∑ g : Σ z : BoundedBatch m, {i : BoundedBatch m // i ≤ z} × {j : BoundedBatch m // ord j z},
        x g.2.1.val * x g.2.2.val * x g.1 := by
      unfold partitionWeightSum
      refine Finset.sum_equiv (assignmentFiberEquiv label ord h) (by simp) ?_
      intro f _
      rw [← naturalLabels.symm.prod_comp (fun p ↦ x (f.val p)), Fin.prod_univ_three]
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro z _
      have hL : (∑ i ∈ noLater z, x i) = ∑ i : {i : BoundedBatch m // i ≤ z}, x i.val :=
        Finset.sum_subtype (noLater z) (by simp [noLater]) x
      have hR : (∑ j ∈ Finset.univ.filter (fun j ↦ ord j z), x j) =
          ∑ j : {j : BoundedBatch m // ord j z}, x j.val :=
        Finset.sum_subtype _ (by simp) x
      rw [Fintype.sum_prod_type, hL, hR]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The original labels permit both lower points to use any batch up through that of `c`. -/
theorem natural_weight_by_fiber (x : BoundedBatch m → R) :
    partitionWeightSum naturalLabels x =
      ∑ z : BoundedBatch m, (∑ i ∈ noLater z, x i)^2 * x z := by
  rw [weight_sum_by_fiber naturalLabels (· ≤ ·) natural_partition_iff x]
  apply Finset.sum_congr rfl
  intro z _
  rw [pow_two]
  congr 1
  congr 1
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext i
  simp [noLater]

/-- The changed labels require `b` to use a strictly earlier batch than `c`. -/
theorem changed_weight_by_fiber (x : BoundedBatch m → R) :
    partitionWeightSum changedLabels x =
      ∑ z : BoundedBatch m, (∑ i ∈ noLater z, x i) * (∑ j ∈ earlier z, x j) * x z := by
  rw [weight_sum_by_fiber changedLabels (· < ·) changed_partition_iff x]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  congr 1
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext i
  simp [earlier]

private theorem sum_v_extensions
    (s : Finset {w : Fin 3 ≃ VPoint // IsExtension w}) (hs : ∀ w, w ∈ s)
    (g : {w : Fin 3 ≃ VPoint // IsExtension w} → R) :
    (∑ w ∈ s, g w) = g ⟨extensionABC, is_extension_abc⟩ + g ⟨extensionBAC, is_extension_bac⟩ := by
  let u : {w : Fin 3 ≃ VPoint // IsExtension w} := ⟨extensionABC, is_extension_abc⟩
  let v : {w : Fin 3 ≃ VPoint // IsExtension w} := ⟨extensionBAC, is_extension_bac⟩
  have hset : s = {u, v} := by
    ext w
    simp only [hs w, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (extensions_iff_abc_or_bac w.val).mp w.property with hu | hv
    · exact Or.inl (Subtype.ext hu)
    · exact Or.inr (Subtype.ext hv)
  have hne : u ≠ v := fun h ↦
    (by decide : a ≠ b) (congrArg (fun w : {w : Fin 3 ≃ VPoint // IsExtension w} ↦ w.val 0) h)
  rw [hset, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]

private theorem v_weight_sum_over_extensions (label : VPoint ≃ Fin 3) (x : BoundedBatch m → R) :
    partitionWeightSum label x =
      fundamentalWeight (descentSet label extensionABC) x +
        fundamentalWeight (descentSet label extensionBAC) x := by
  rw [partition_weight_sum_eq]
  let g (w : {w : Fin 3 ≃ VPoint // IsExtension w}) :=
    fundamentalWeight (descentSet label w.val) x
  calc
    _ = ∑ w ∈ (Finset.univ : Finset {w : Fin 3 ≃ VPoint // IsExtension w}), g w := by
      apply Finset.sum_congr
      · ext w
        simp only [Finset.mem_univ]
      · intro w _
        rfl
    _ = _ := sum_v_extensions _ (fun _ ↦ Finset.mem_univ _) g

/-- The two terms in the example arise from the empty descent set and the first descent. -/
theorem natural_weight_over_extensions (x : BoundedBatch m → R) :
    partitionWeightSum naturalLabels x =
      fundamentalWeight (∅ : Finset (Fin 3)) x + fundamentalWeight ({0} : Finset (Fin 3)) x := by
  rw [v_weight_sum_over_extensions, descent_natural_abc, descent_natural_bac]

/-- Under the changed labels the two terms require a rise at the second and first step. -/
theorem changed_weight_over_extensions (x : BoundedBatch m → R) :
    partitionWeightSum changedLabels x =
      fundamentalWeight ({1} : Finset (Fin 3)) x + fundamentalWeight ({0} : Finset (Fin 3)) x := by
  rw [v_weight_sum_over_extensions, descent_changed_abc, descent_changed_bac]

private theorem sum_no_later (x : BoundedBatch m → R) (z : BoundedBatch m) :
    (∑ i ∈ noLater z, x i) = x z + ∑ i ∈ earlier z, x i := by
  rw [no_later_eq_insert_earlier, Finset.sum_insert]
  simp [earlier]

private theorem sum_square_by_order {ι : Type*} [LinearOrder ι] (s : Finset ι) (x : ι → R) :
    (∑ i ∈ s, x i)^2 =
      (∑ i ∈ s, x i^2) + 2 * ∑ j ∈ s, ∑ i ∈ s.filter (· < j), x i * x j := by
  have hsplit (i j : ι) :
      x i * x j =
        (((if i = j then x i^2 else 0) + (if i < j then x i * x j else 0)) +
          (if j < i then x i * x j else 0)) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp [pow_two]
    · simp [h, h.ne.symm, h.not_gt]
  have hdiag : (∑ j ∈ s, ∑ i ∈ s, if i = j then x i^2 else 0) = ∑ i ∈ s, x i^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [hj]
  have hswap : (∑ j ∈ s, ∑ i ∈ s, if j < i then x i * x j else 0) =
      ∑ j ∈ s, ∑ i ∈ s, if i < j then x i * x j else 0 := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  calc
    _ = ∑ j ∈ s, ∑ i ∈ s, x i * x j := by
      rw [pow_two, Finset.mul_sum]
      simp only [Finset.sum_mul]
    _ = ∑ j ∈ s, ∑ i ∈ s,
        (((if i = j then x i^2 else 0) + (if i < j then x i * x j else 0)) +
          (if j < i then x i * x j else 0)) := by
      exact Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun i _ ↦ hsplit i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hdiag, hswap, add_assoc, ← two_mul]
      simp only [Finset.sum_filter]

private theorem earlier_square (x : BoundedBatch m → R) (z : BoundedBatch m) :
    (∑ i ∈ earlier z, x i)^2 =
      (∑ i ∈ earlier z, x i^2) + 2 * ∑ j ∈ earlier z, ∑ i ∈ earlier j, x i * x j := by
  rw [sum_square_by_order]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hjz : j < z := (Finset.mem_filter.mp hj).2
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext i
  simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun hi ↦ ⟨hi.trans hjz, hi⟩⟩

/-- The sum over assignments that use just one batch. -/
def cubeTerms (x : BoundedBatch m → R) : R :=
  ∑ i : BoundedBatch m, x i ^ 3

/-- The sum over two different batches, with a separate multiplier for each multiplicity. -/
def pairTerms (x : BoundedBatch m → R) (u v : R) : R :=
  ∑ j : BoundedBatch m, ∑ i ∈ earlier j, (u * x i^2 * x j + v * x i * x j^2)

/-- The sum over three strictly increasing batch indices. -/
def tripleTerms (x : BoundedBatch m → R) : R :=
  ∑ k : BoundedBatch m, ∑ j ∈ earlier k, ∑ i ∈ earlier j, x i * x j * x k

/-- The example's expansion is valid for every finite batch bound. -/
theorem natural_weight_expansion (x : BoundedBatch m → R) :
    partitionWeightSum naturalLabels x = cubeTerms x + pairTerms x 1 2 + 2 * tripleTerms x := by
  rw [natural_weight_by_fiber]
  unfold cubeTerms pairTerms tripleTerms
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [sum_no_later]
  calc
    _ = x z^3 + (∑ i ∈ earlier z, x i)^2 * x z + 2 * (∑ i ∈ earlier z, x i) * x z^2 := by ring
    _ = _ := by
      rw [earlier_square]
      simp only [one_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring_nf
      rw [← Finset.sum_mul]
      ring

/-- The changed labels leave one term for each two-batch multiplicity and two
terms for each strictly increasing triple of batches. -/
theorem changed_weight_expansion (x : BoundedBatch m → R) :
    partitionWeightSum changedLabels x = pairTerms x 1 1 + 2 * tripleTerms x := by
  rw [changed_weight_by_fiber]
  unfold pairTerms tripleTerms
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [sum_no_later]
  calc
    _ = (∑ i ∈ earlier z, x i)^2 * x z + (∑ i ∈ earlier z, x i) * x z^2 := by ring
    _ = _ := by
      rw [earlier_square]
      simp only [one_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring

theorem natural_polynomial_expansion (m : ℕ) :
    partitionPolynomial naturalLabels m =
      cubeTerms (MvPolynomial.X (R := ℕ)) + pairTerms MvPolynomial.X 1 2 +
        2 * tripleTerms MvPolynomial.X :=
  natural_weight_expansion MvPolynomial.X

theorem changed_polynomial_expansion (m : ℕ) :
    partitionPolynomial changedLabels m = pairTerms MvPolynomial.X 1 1 +
      2 * tripleTerms MvPolynomial.X :=
  changed_weight_expansion MvPolynomial.X

end Weights

/-- After fixing the top batch, the weakly bounded choices have the indicated size. -/
def batchesNoLaterEquiv (z : BoundedBatch m) :
    {i : BoundedBatch m // i ≤ z} ≃ Fin z.val where
  toFun i := ⟨i.val.val - 1, by
    have h : i.val.val ≤ z.val := i.property
    have hl := i.val.property.1
    omega⟩
  invFun j := ⟨⟨j.val + 1, Nat.succ_pos _, j.isLt.trans_le z.property.2⟩, j.isLt⟩
  left_inv i := Subtype.ext (Subtype.ext (by
    change i.val.val - 1 + 1 = i.val.val
    have h := i.val.property.1
    omega))
  right_inv j := Fin.ext (by simp)

/-- The strictly earlier batch choices form an interval of size one less. -/
def batchesEarlierEquiv (z : BoundedBatch m) :
    {i : BoundedBatch m // i < z} ≃ Fin (z.val - 1) where
  toFun i := ⟨i.val.val - 1, by
    have h : i.val.val < z.val := i.property
    have hl := i.val.property.1
    omega⟩
  invFun j := ⟨⟨j.val + 1, Nat.succ_pos _, by
    have h := j.isLt
    have hz := z.property
    omega⟩, by
    change j.val + 1 < z.val
    have h := j.isLt
    omega⟩
  left_inv i := Subtype.ext (Subtype.ext (by
    change i.val.val - 1 + 1 = i.val.val
    have h := i.val.property.1
    omega))
  right_inv j := Fin.ext (by simp)

theorem natural_card_by_top_batch (m : ℕ) :
    Fintype.card (PPartitions naturalLabels (BoundedBatch m)) = ∑ z : BoundedBatch m, z.val^2 := by
  rw [Fintype.card_congr (assignmentFiberEquiv naturalLabels (· ≤ ·) natural_partition_iff),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Fintype.card_prod, Fintype.card_congr (batchesNoLaterEquiv z), Fintype.card_fin, pow_two]

theorem changed_card_by_top_batch (m : ℕ) :
    Fintype.card (PPartitions changedLabels (BoundedBatch m)) = ∑ z : BoundedBatch m, z.val * (z.val - 1) := by
  rw [Fintype.card_congr (assignmentFiberEquiv changedLabels (· < ·) changed_partition_iff),
    Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.card_prod, Fintype.card_congr (batchesNoLaterEquiv z),
    Fintype.card_congr (batchesEarlierEquiv z), Fintype.card_fin, Fintype.card_fin]

theorem natural_card_three : Fintype.card (PPartitions naturalLabels (BoundedBatch 3)) = 14 := by
  rw [natural_card_by_top_batch]
  decide

theorem changed_card_three : Fintype.card (PPartitions changedLabels (BoundedBatch 3)) = 8 := by
  rw [changed_card_by_top_batch]
  decide

/-- Evaluating at one counts assignments in the same finite model. -/
theorem v_poly_eval_one (label : VPoint ≃ Fin 3) (m : ℕ) :
    MvPolynomial.eval (fun _ : BoundedBatch m ↦ 1) (partitionPolynomial label m) =
      Fintype.card (PPartitions label (BoundedBatch m)) := by
  simp [partitionPolynomial, partitionWeightSum, map_sum, map_prod]
  exact congrArg Finset.card (Finset.ext (fun _ ↦ by simp))

theorem natural_three_polynomial_total :
    MvPolynomial.eval (fun _ : BoundedBatch 3 ↦ 1) (partitionPolynomial naturalLabels 3) = 14 :=
  (v_poly_eval_one naturalLabels 3).trans natural_card_three

theorem changed_three_polynomial_total :
    MvPolynomial.eval (fun _ : BoundedBatch 3 ↦ 1) (partitionPolynomial changedLabels 3) = 8 :=
  (v_poly_eval_one changedLabels 3).trans changed_card_three

theorem natural_three_contributions :
    cubeTerms (fun _ : BoundedBatch 3 ↦ (1 : ℕ)) = 3 ∧
      pairTerms (fun _ : BoundedBatch 3 ↦ (1 : ℕ)) 1 2 = 9 ∧
      2 * tripleTerms (fun _ : BoundedBatch 3 ↦ (1 : ℕ)) = 2 := by decide

theorem changed_three_contributions :
    pairTerms (fun _ : BoundedBatch 3 ↦ (1 : ℕ)) 1 1 = 6 ∧
      2 * tripleTerms (fun _ : BoundedBatch 3 ↦ (1 : ℕ)) = 2 := by decide

/-- An explicit list of three batch values. -/
def tripleWord {T : Type*} (i j k : T) (s : Fin 3) : T :=
  if s = 0 then i else if s = 1 then j else k

private theorem triple_word_monotone {T : Type*} [LinearOrder T] {i j k : T}
    (hij : i ≤ j) (hjk : j ≤ k) : Monotone (tripleWord i j k) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro s
  fin_cases s
  · exact hij
  · exact hjk

private theorem empty_descents_of_monotone (a : Fin 3 → BoundedBatch m) (h : Monotone a) :
    RespectsDescents ∅ a := by
  intro p q hpq
  have hle : p ≤ q := by
    change p.val ≤ q.val
    omega
  exact ⟨h hle, fun hmem ↦ (Finset.notMem_empty p hmem).elim⟩

/-- The first of two ordered batches appears twice with coefficient one. -/
theorem natural_coeff_iij (i j : BoundedBatch m) (hij : i < j) :
    (partitionPolynomial naturalLabels m).coeff (wordExponents (tripleWord i i j)) = 1 := by
  let a := tripleWord i i j
  have ha := triple_word_monotone (show i ≤ i from le_rfl) hij.le
  have hn : ¬ RespectsDescents ({0} : Finset (Fin 3)) a := fun h ↦
    (lt_irrefl i) ((h 0 1 rfl).2 (by simp))
  change (partitionWeightSum naturalLabels MvPolynomial.X).coeff (wordExponents a) = 1
  have h₀ : (fundamentalWeight ∅ (MvPolynomial.X (R := ℕ))).coeff (wordExponents a) = 1 :=
    (fundamental_coeff_for_word _ _ ha).trans (if_pos (empty_descents_of_monotone a ha))
  have h₁ : (fundamentalWeight {0} (MvPolynomial.X (R := ℕ))).coeff (wordExponents a) = 0 :=
    (fundamental_coeff_for_word _ _ ha).trans (if_neg hn)
  rw [natural_weight_over_extensions, MvPolynomial.coeff_add, h₀, h₁, add_zero]

/-- The later of two ordered batches appears twice with coefficient two. -/
theorem natural_coeff_ijj (i j : BoundedBatch m) (hij : i < j) :
    (partitionPolynomial naturalLabels m).coeff (wordExponents (tripleWord i j j)) = 2 := by
  let a := tripleWord i j j
  have ha := triple_word_monotone hij.le (show j ≤ j from le_rfl)
  have hs : RespectsDescents ({0} : Finset (Fin 3)) a := by
    intro p q hpq
    have hle : p ≤ q := by
      change p.val ≤ q.val
      omega
    refine ⟨ha hle, fun hp ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp hp
    have he : q = 1 := Fin.ext hpq
    subst q
    exact hij
  change (partitionWeightSum naturalLabels MvPolynomial.X).coeff (wordExponents a) = 2
  have h₀ : (fundamentalWeight ∅ (MvPolynomial.X (R := ℕ))).coeff (wordExponents a) = 1 :=
    (fundamental_coeff_for_word _ _ ha).trans (if_pos (empty_descents_of_monotone a ha))
  have h₁ : (fundamentalWeight {0} (MvPolynomial.X (R := ℕ))).coeff (wordExponents a) = 1 :=
    (fundamental_coeff_for_word _ _ ha).trans (if_pos hs)
  rw [natural_weight_over_extensions, MvPolynomial.coeff_add, h₀, h₁]

/-- Swapping two concrete batch variables changes the original polynomial. -/
theorem natural_polynomial_changes_under_swap (i j : BoundedBatch m) (hij : i < j) :
    MvPolynomial.rename (Equiv.swap i j) (partitionPolynomial naturalLabels m) ≠
      partitionPolynomial naturalLabels m := by
  intro hfixed
  let d := wordExponents (tripleWord i j j)
  have he : d.mapDomain (Equiv.swap i j) = wordExponents (tripleWord i i j) := by
    simp only [d, word_exponents_eq_sum, Fin.sum_univ_three, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]
    change Finsupp.single (Equiv.swap i j i) 1 + Finsupp.single (Equiv.swap i j j) 1 +
      Finsupp.single (Equiv.swap i j j) 1 =
        Finsupp.single i 1 + Finsupp.single i 1 + Finsupp.single j 1
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    ac_rfl
  have h := MvPolynomial.coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective
    (partitionPolynomial naturalLabels m) d
  rw [hfixed, he, natural_coeff_iij i j hij] at h
  change 1 = (partitionPolynomial naturalLabels m).coeff (wordExponents (tripleWord i j j)) at h
  rw [natural_coeff_ijj i j hij] at h
  omega

/-- The specific swap of variables 1 and 2 in the example. -/
theorem natural_polynomial_changes_under_first_swap (hm : 2 ≤ m) :
    let i : BoundedBatch m := ⟨1, by omega⟩
    let j : BoundedBatch m := ⟨2, by omega⟩
    MvPolynomial.rename (Equiv.swap i j) (partitionPolynomial naturalLabels m) ≠
      partitionPolynomial naturalLabels m :=
  natural_polynomial_changes_under_swap _ _ (by
    change (1 : ℕ) < 2
    decide)

end MathLibrary.Combinatorics.PPartitionExtensions.Examples
