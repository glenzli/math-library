import MathLibrary.Combinatorics.OrderIdealEnumerators.Forests.Roots
import Mathlib.Algebra.Order.Antidiag.Pi

namespace MathLibrary.Combinatorics.OrderIdealEnumerators.Coefficients

open Finset Polynomial
open scoped BigOperators Classical

noncomputable section

variable {P : Type*} [PartialOrder P]

/-- The restrictions to the two induced orders are the actual intersections. -/
def restrict_pair (X Y : Set P) (I : OrderIdeal P) : OrderIdeal X × OrderIdeal Y :=
  (restrict (fun p ↦ p ∈ X) I, restrict (fun p ↦ p ∈ Y) I)

/-- On a covering partition, the two intersections determine the ideal. -/
theorem restrict_pair_injective (X Y : Set P) (hcover : X ∪ Y = Set.univ) :
    Function.Injective (restrict_pair X Y) := by
  intro I J h
  apply Subtype.ext
  ext p
  have hp : p ∈ X ∪ Y := hcover.symm ▸ Set.mem_univ p
  rcases hp with hp | hp
  · let x : X := ⟨p, hp⟩
    have hx : x ∈ (restrict_pair X Y I).1.val ↔ x ∈ (restrict_pair X Y J).1.val :=
      Iff.of_eq (congrArg (fun K : OrderIdeal X × OrderIdeal Y ↦ x ∈ K.1.val) h)
    exact (Finset.mem_subtype.symm.trans hx).trans Finset.mem_subtype
  · let y : Y := ⟨p, hp⟩
    have hy : y ∈ (restrict_pair X Y I).2.val ↔ y ∈ (restrict_pair X Y J).2.val :=
      Iff.of_eq (congrArg (fun K : OrderIdeal X × OrderIdeal Y ↦ y ∈ K.2.val) h)
    exact (Finset.mem_subtype.symm.trans hy).trans Finset.mem_subtype

omit [PartialOrder P] in
private theorem mem_right_iff_not_mem_left (X Y : Set P) (hdisj : Disjoint X Y)
    (hcover : X ∪ Y = Set.univ) (p : P) : p ∈ Y ↔ p ∉ X :=
  ⟨fun hy hx ↦ Set.disjoint_left.mp hdisj hx hy,
    fun hx ↦ (show p ∈ X ∪ Y from hcover.symm ▸ Set.mem_univ p).resolve_left hx⟩

/-- Disjointness and covering preserve the total size of the two restrictions. -/
theorem restrict_pair_card (X Y : Set P) (hdisj : Disjoint X Y)
    (hcover : X ∪ Y = Set.univ) (I : OrderIdeal P) :
    (restrict_pair X Y I).1.val.card + (restrict_pair X Y I).2.val.card = I.val.card := by
  change (I.val.subtype (fun p ↦ p ∈ X)).card + (I.val.subtype (fun p ↦ p ∈ Y)).card = _
  rw [card_subtype, card_subtype, filter_congr (fun p _ ↦ mem_right_iff_not_mem_left X Y hdisj hcover p)]
  exact card_filter_add_card_filter_not (s := I.val) (fun p ↦ p ∈ X)

variable [Fintype P]

/-- Pairs of ideals in the two induced suborders, graded by their total size. -/
def ideal_pairs_of_size (X Y : Set P) (k : ℕ) : Finset (OrderIdeal X × OrderIdeal Y) :=
  univ.filter (fun pair ↦ pair.1.val.card + pair.2.val.card = k)

theorem size_product_coeff (X Y : Set P) (k : ℕ) :
    (size_polynomial X * size_polynomial Y).coeff k = (ideal_pairs_of_size X Y k).card := by
  have hp :
      size_polynomial X * size_polynomial Y =
        ∑ pair : OrderIdeal X × OrderIdeal Y, (Polynomial.X : Polynomial ℕ) ^ (pair.1.val.card + pair.2.val.card) := by
    unfold size_polynomial
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum, pow_add]
  rw [hp, ideal_pairs_of_size, Finset.card_eq_sum_ones, Finset.sum_filter, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro pair _
  simp only [Polynomial.coeff_X_pow, eq_comm]

private def restrict_pair_embedding (X Y : Set P) (hcover : X ∪ Y = Set.univ) :
    OrderIdeal P ↪ OrderIdeal X × OrderIdeal Y :=
  ⟨restrict_pair X Y, restrict_pair_injective X Y hcover⟩

private def restriction_image (X Y : Set P) (hcover : X ∪ Y = Set.univ) (k : ℕ) :
    Finset (OrderIdeal X × OrderIdeal Y) :=
  (univ.filter (fun I : OrderIdeal P ↦ I.val.card = k)).map (restrict_pair_embedding X Y hcover)

private theorem restriction_image_subset (X Y : Set P) (hdisj : Disjoint X Y)
    (hcover : X ∪ Y = Set.univ) (k : ℕ) :
    restriction_image X Y hcover k ⊆ ideal_pairs_of_size X Y k := by
  intro pair hp
  obtain ⟨I, hI, rfl⟩ := mem_map.mp hp
  exact mem_filter.mpr ⟨mem_univ _, (restrict_pair_card X Y hdisj hcover I).trans (mem_filter.mp hI).2⟩

private theorem card_restriction_image (X Y : Set P) (hcover : X ∪ Y = Set.univ) (k : ℕ) :
    (restriction_image X Y hcover k).card = (size_polynomial P).coeff k := by
  rw [restriction_image, card_map, size_polynomial_coeff]

/-- The coefficient inequality is cardinal monotonicity for the injective image. -/
theorem coeff_le_partition_product (X Y : Set P) (hdisj : Disjoint X Y)
    (hcover : X ∪ Y = Set.univ) (k : ℕ) :
    (size_polynomial P).coeff k ≤ (size_polynomial X * size_polynomial Y).coeff k := by
  rw [← card_restriction_image X Y hcover, size_product_coeff]
  exact card_le_card (restriction_image_subset X Y hdisj hcover k)

/-- If a point of the left block precedes a point of the right block, the
local pair selecting the whole right block and no left point is missing.
The strict inequality occurs at the size of the entire right block. -/
theorem coeff_lt_partition_product_of_cross (X Y : Set P) (hdisj : Disjoint X Y)
    (hcover : X ∪ Y = Set.univ) {x y : P} (hx : x ∈ X) (hy : y ∈ Y) (hxy : x ≤ y) :
    (size_polynomial P).coeff (Fintype.card Y) <
      (size_polynomial X * size_polynomial Y).coeff (Fintype.card Y) := by
  let empty : OrderIdeal X := ⟨∅, fun _ _ _ h ↦ (notMem_empty _ h).elim⟩
  let whole : OrderIdeal Y := ⟨univ, fun _ _ _ _ ↦ mem_univ _⟩
  let pair := (empty, whole)
  have htarget : pair ∈ ideal_pairs_of_size X Y (Fintype.card Y) := by
    simp [ideal_pairs_of_size, pair, empty, whole]
  have hmissing : pair ∉ restriction_image X Y hcover (Fintype.card Y) := by
    intro hp
    obtain ⟨I, _, hI⟩ := mem_map.mp hp
    change restrict_pair X Y I = pair at hI
    have hyI : y ∈ I.val := by
      have hsel : (⟨y, hy⟩ : Y) ∈ (restrict_pair X Y I).2.val := by
        rw [hI]
        exact mem_univ _
      exact mem_subtype.mp hsel
    have hxI : (⟨x, hx⟩ : X) ∈ (restrict_pair X Y I).1.val :=
      mem_subtype.mpr (I.property hxy hyI)
    rw [hI] at hxI
    exact notMem_empty _ hxI
  rw [← card_restriction_image X Y hcover, size_product_coeff]
  apply card_lt_card
  exact (ssubset_iff_of_subset (restriction_image_subset X Y hdisj hcover _)).mpr
    ⟨pair, htarget, hmissing⟩

/-- The blocks share neither direction of comparison. -/
def NoCrossComparisons (X Y : Set P) : Prop :=
  ∀ ⦃x y⦄, x ∈ X → y ∈ Y → ¬ x ≤ y ∧ ¬ y ≤ x

/-- With no crossing comparisons, the previously established block
factorization applies to these actual two blocks. -/
theorem size_polynomial_partition_of_no_cross (X Y : Set P) (hdisj : Disjoint X Y)
    (hcover : X ∪ Y = Set.univ) (hsep : NoCrossComparisons X Y) :
    size_polynomial P = size_polynomial X * size_polynomial Y := by
  let blocks : Bool → Set P := fun b ↦ if b then X else Y
  have hpart (p : P) : ∃! i, p ∈ blocks i := by
    have hp : p ∈ X ∪ Y := hcover.symm ▸ Set.mem_univ p
    rcases hp with hx | hy
    · refine ⟨true, hx, fun i hi ↦ ?_⟩
      cases i
      · exact ((Set.disjoint_left.mp hdisj) hx (show p ∈ Y from hi)).elim
      · rfl
    · refine ⟨false, hy, fun i hi ↦ ?_⟩
      cases i
      · rfl
      · exact ((Set.disjoint_left.mp hdisj) (show p ∈ X from hi) hy).elim
  have only_within ⦃p q i j⦄ (hp : p ∈ blocks i) (hq : q ∈ blocks j) (h : p ≤ q) : i = j := by
    cases i <;> cases j
    · rfl
    · exact ((hsep (show q ∈ X from hq) (show p ∈ Y from hp)).2 h).elim
    · exact ((hsep (show p ∈ X from hp) (show q ∈ Y from hq)).1 h).elim
    · rfl
  simpa [blocks, Fintype.prod_bool] using size_polynomial_blocks blocks hpart only_within

theorem partition_coefficients_eq_iff_no_cross (X Y : Set P) (hdisj : Disjoint X Y)
    (hcover : X ∪ Y = Set.univ) :
    (∀ k, (size_polynomial P).coeff k = (size_polynomial X * size_polynomial Y).coeff k) ↔
      NoCrossComparisons X Y := by
  constructor
  · intro h x y hx hy
    constructor
    · intro hxy
      exact (coeff_lt_partition_product_of_cross X Y hdisj hcover hx hy hxy).ne (h _)
    · intro hyx
      have hc : Y ∪ X = Set.univ := (Set.union_comm Y X).trans hcover
      exact (coeff_lt_partition_product_of_cross Y X hdisj.symm hc hy hx hyx).ne (by simpa only [mul_comm] using h (Fintype.card X))
  · intro h k
    rw [size_polynomial_partition_of_no_cross X Y hdisj hcover h]

/-- The ideal of size zero is the empty ideal. -/
theorem size_coeff_zero (P : Type*) [PartialOrder P] [Fintype P] :
    (size_polynomial P).coeff 0 = 1 := by
  rw [size_polynomial_coeff]
  let empty : OrderIdeal P := ⟨∅, fun _ _ _ h ↦ (notMem_empty _ h).elim⟩
  have hs : (univ : Finset (OrderIdeal P)).filter (fun I ↦ I.val.card = 0) = {empty} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ Subtype.ext (show I.val = empty.val from h), fun h ↦ congrArg Subtype.val h⟩
  rw [hs, Finset.card_singleton]

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*} [∀ i, PartialOrder (Q i)]

/-- An ideal of specified cardinality in the induced order in its block. -/
abbrev SizedIdeal (Q : Type*) [PartialOrder Q] (d : ℕ) :=
  {I : OrderIdeal Q // I.val.card = d}

/-- The possible distributions of `d` among the children or other finite blocks. -/
abbrev DegreeProfile (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  ↥(Finset.piAntidiag (univ : Finset ι) d)

/-- A choice of local ideals with specified total size. -/
abbrev IdealTuple (Q : ι → Type*) [∀ i, PartialOrder (Q i)] (d : ℕ) :=
  {I : ∀ i, OrderIdeal (Q i) // (∑ i, (I i).val.card) = d}

/-- Extract the sizes of the local ideals. -/
def degree_profile {d : ℕ} (I : IdealTuple Q d) : DegreeProfile ι d :=
  ⟨fun i ↦ (I.val i).val.card,
    Finset.mem_piAntidiag.mpr ⟨I.property, fun i _ ↦ mem_univ i⟩⟩

/-- Fixing a size distribution leaves independent ideals of those sizes. -/
def degree_fiber_equiv {d : ℕ} (profile : DegreeProfile ι d) :
    {I : IdealTuple Q d // degree_profile I = profile} ≃
      (∀ i, SizedIdeal (Q i) (profile.val i)) where
  toFun I i := ⟨I.val.val i, congrFun (congrArg Subtype.val I.property) i⟩
  invFun f :=
    let I : IdealTuple Q d :=
      ⟨fun i ↦ (f i).val, by
        calc
          _ = ∑ i, profile.val i := Finset.sum_congr rfl (fun i _ ↦ (f i).property)
          _ = d := (Finset.mem_piAntidiag.mp profile.property).1⟩
    ⟨I, Subtype.ext (funext fun i ↦ (f i).property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

variable [∀ i, Fintype (Q i)]

theorem card_sized_ideal (Q : Type*) [PartialOrder Q] [Fintype Q] (n : ℕ) :
    Fintype.card (SizedIdeal Q n) = (size_polynomial Q).coeff n := by
  rw [size_polynomial_coeff]
  exact Fintype.card_subtype _

/-- Multiplying size polynomials enumerates actual tuples of local ideals. -/
theorem prod_size_coeff_eq_tuples (d : ℕ) :
    (∏ i, size_polynomial (Q i)).coeff d = Fintype.card (IdealTuple Q d) := by
  have hp : (∏ i, size_polynomial (Q i)) =
      ∑ I : ∀ i, OrderIdeal (Q i), X ^ (∑ i, (I i).val.card) := by
    simpa only [size_polynomial, prod_pow_eq_pow_sum] using
      Fintype.prod_sum (fun i (I : OrderIdeal (Q i)) ↦ (X : Polynomial ℕ) ^ I.val.card)
  rw [hp, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro I _
  simp only [Polynomial.coeff_X_pow, eq_comm]

/-- The coefficient of a product is the convolution over all nonnegative size profiles. -/
theorem prod_size_coeff_convolution (d : ℕ) :
    (∏ i, size_polynomial (Q i)).coeff d =
      ∑ profile ∈ Finset.piAntidiag (univ : Finset ι) d,
        ∏ i, (size_polynomial (Q i)).coeff (profile i) := by
  rw [prod_size_coeff_eq_tuples]
  calc
    _ = Fintype.card (Σ profile : DegreeProfile ι d, {I : IdealTuple Q d // degree_profile I = profile}) :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv (degree_profile (Q := Q) (d := d))).symm
    _ = ∑ profile : DegreeProfile ι d, ∏ i, (size_polynomial (Q i)).coeff (profile.val i) := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro profile _
      rw [Fintype.card_congr (degree_fiber_equiv (Q := Q) profile), Fintype.card_pi]
      simp only [card_sized_ideal]
    _ = _ :=
      Finset.sum_coe_sort (Finset.piAntidiag (univ : Finset ι) d)
        (fun profile : ι → ℕ ↦ ∏ i, (size_polynomial (Q i)).coeff (profile i))

end Products

section Roots

variable {V : Type*} [Fintype V] (T : Forests.GraphRootedTree V)

/-- After allocating one place to the root, distribute the remaining places
among the actual path branches. -/
theorem root_coeff_convolution_succ (d : ℕ) :
    (size_polynomial T.Ancestry).coeff (d + 1) =
      ∑ profile ∈ Finset.piAntidiag (univ : Finset T.Children) d,
        ∏ c, (size_polynomial (T.subtree c).Ancestry).coeff (profile c) := by
  rw [T.size_polynomial_root, Polynomial.coeff_add, Polynomial.coeff_X_mul]
  simp only [Polynomial.coeff_one, Nat.succ_ne_zero, if_false, zero_add]
  exact prod_size_coeff_convolution (Q := fun c ↦ (T.subtree c).Ancestry) d

theorem root_coeff_convolution (k : ℕ) (hk : 0 < k) :
    (size_polynomial T.Ancestry).coeff k =
      ∑ profile ∈ Finset.piAntidiag (univ : Finset T.Children) (k - 1),
        ∏ c, (size_polynomial (T.subtree c).Ancestry).coeff (profile c) := by
  cases k with
  | zero => omega
  | succ d => simpa only [Nat.succ_sub_one] using root_coeff_convolution_succ T d

/-- The only ideal of size one in a rooted tree consists of its root. -/
theorem root_coeff_one : (size_polynomial T.Ancestry).coeff 1 = 1 := by
  rw [T.size_polynomial_root, Polynomial.coeff_add, Polynomial.coeff_X_mul]
  simp only [Polynomial.coeff_one, Nat.one_ne_zero, if_false, zero_add]
  change Polynomial.constantCoeff (∏ c : T.Children, size_polynomial (T.subtree c).Ancestry) = 1
  rw [map_prod]
  change (∏ c : T.Children, (size_polynomial (T.subtree c).Ancestry).coeff 0) = 1
  simp only [size_coeff_zero, Finset.prod_const_one]

/-- An empty child set has the unique empty profile at degree zero only. -/
theorem root_coeff_no_children [IsEmpty T.Children] (d : ℕ) :
    (size_polynomial T.Ancestry).coeff (d + 1) = if d = 0 then 1 else 0 := by
  rw [root_coeff_convolution_succ, Finset.univ_eq_empty, Finset.piAntidiag_empty]
  split_ifs <;> simp

end Roots

end

end MathLibrary.Combinatorics.OrderIdealEnumerators.Coefficients
