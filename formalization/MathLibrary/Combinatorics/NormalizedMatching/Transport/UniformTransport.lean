import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Normalized matching and uniform transport

For a finite bipartite relation, the integer form of normalized expansion
gives Hall's inequality on the copied vertices. A perfect matching of the
copies gives the transport by counting and normalizing its edges.
-/

namespace MathLibrary.Combinatorics.NormalizedMatching

open scoped BigOperators Classical

noncomputable section

variable {L R : Type*} [Fintype L] [Fintype R]
variable (E : L → R → Prop)

/-- All right vertices with an edge from some vertex of the left subset. -/
def neighbors (S : Finset L) : Finset R :=
  Finset.univ.filter fun y => ∃ x ∈ S, E x y

omit [Fintype L] in
theorem mem_neighbors {S : Finset L} {y : R} : y ∈ neighbors E S ↔ ∃ x ∈ S, E x y := by
  simp [neighbors]

/-- Normalized expansion in the fractional form used in the textbook. -/
def HasNormalizedMatching : Prop :=
  ∀ S : Finset L, (S.card : ℝ) / Fintype.card L ≤ ((neighbors E S).card : ℝ) / Fintype.card R

/-- Clearing positive denominators gives the corresponding integer cardinal inequality. -/
theorem normalized_iff_card [Nonempty L] [Nonempty R] :
    HasNormalizedMatching E ↔
      ∀ S : Finset L, S.card * Fintype.card R ≤ (neighbors E S).card * Fintype.card L := by
  have hL : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h S
    exact_mod_cast (div_le_div_iff₀ hL hR).mp (h S)
  · intro h S
    apply (div_le_div_iff₀ hL hR).mpr
    exact_mod_cast h S

/-- The left vertices with one copy per right vertex. -/
abbrev LeftCopy (L R : Type*) [Fintype R] := L × Fin (Fintype.card R)

/-- The right vertices with one copy per left vertex. -/
abbrev RightCopy (L R : Type*) [Fintype L] := R × Fin (Fintype.card L)

/-- Every copy of an original neighbor is joined to the given copy. -/
def copyNeighbors (u : LeftCopy L R) : Finset (RightCopy L R) :=
  Finset.univ.filter fun v => E u.1 v.1

/-- A neighborhood of copied vertices consists of all copies of the original neighbors. -/
theorem copy_neighborhood (U : Finset (LeftCopy L R)) :
    U.biUnion (copyNeighbors E) =
      neighbors E (U.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin (Fintype.card L))) := by
  ext v
  simp only [Finset.mem_biUnion, copyNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product, and_true, mem_neighbors]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u.1, Finset.mem_image_of_mem Prod.fst hu, h⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨u, hu, h⟩

/-- The copied neighborhoods satisfy the finite Hall cardinal inequality. -/
theorem copy_hall [Nonempty L] [Nonempty R] (h : HasNormalizedMatching E)
    (U : Finset (LeftCopy L R)) :
    U.card ≤ (U.biUnion (copyNeighbors E)).card := by
  have hU : U ⊆ U.image Prod.fst ×ˢ (Finset.univ : Finset (Fin (Fintype.card R))) :=
    fun u hu => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hu, Finset.mem_univ _⟩
  have hb := Finset.card_le_card hU
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hb
  rw [copy_neighborhood, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact hb.trans ((normalized_iff_card E).mp h (U.image Prod.fst))

/-- Hall supplies an edge-preserving injection, which is bijective on the equally sized sides. -/
theorem exists_copy_matching [Nonempty L] [Nonempty R] (h : HasNormalizedMatching E) :
    ∃ e : LeftCopy L R ≃ RightCopy L R, ∀ u, E u.1 (e u).1 := by
  obtain ⟨f, hf, hedge⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' (copyNeighbors E)).mp
    (copy_hall E h)
  have hsize : Fintype.card (LeftCopy L R) = Fintype.card (RightCopy L R) := by
    simp [Fintype.card_prod, Nat.mul_comm]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hsize⟩)
  exact ⟨e, fun u => (Finset.mem_filter.mp (hedge u)).2⟩

/-- Number of matching edges whose original endpoints are x and y. -/
def matchedCount (e : LeftCopy L R ≃ RightCopy L R) (x : L) (y : R) : ℕ :=
  ∑ i : Fin (Fintype.card R), if (e (x, i)).1 = y then 1 else 0

theorem matchedCount_eq_card (e : LeftCopy L R ≃ RightCopy L R) (x : L) (y : R) :
    matchedCount e x y = (Finset.univ.filter fun i : Fin (Fintype.card R) => (e (x, i)).1 = y).card :=
  (Finset.card_filter _ _).symm

theorem matchedCount_row (e : LeftCopy L R ≃ RightCopy L R) (x : L) :
    ∑ y, matchedCount e x y = Fintype.card R := by
  unfold matchedCount
  rw [Finset.sum_comm]
  simp

theorem matchedCount_col (e : LeftCopy L R ≃ RightCopy L R) (y : R) :
    ∑ x, matchedCount e x y = Fintype.card L := by
  calc
    _ = ∑ u : LeftCopy L R, if (e u).1 = y then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type fun u : LeftCopy L R => if (e u).1 = y then (1 : ℕ) else 0).symm
    _ = ∑ v : RightCopy L R, if v.1 = y then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp

theorem matchedCount_off_edge (e : LeftCopy L R ≃ RightCopy L R)
    (he : ∀ u, E u.1 (e u).1) {x : L} {y : R} (hxy : ¬ E x y) :
    matchedCount e x y = 0 := by
  unfold matchedCount
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  intro h
  apply hxy
  simpa only [h] using he (x, i)

/-- A nonnegative transport supported on the edges with both marginals uniform. -/
structure UniformTransport (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  weight : L → R → K
  nonneg : ∀ x y, 0 ≤ weight x y
  off_edge : ∀ x y, ¬ E x y → weight x y = 0
  row : ∀ x, ∑ y, weight x y = 1 / Fintype.card L
  col : ∀ y, ∑ x, weight x y = 1 / Fintype.card R

variable [Nonempty L] [Nonempty R]
variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Normalize the actual matched-copy counts by the number of copies on either side. -/
def transportOfCopyMatching (e : LeftCopy L R ≃ RightCopy L R)
    (he : ∀ u, E u.1 (e u).1) : UniformTransport E K := by
  have hL : (Fintype.card L : K) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hR : (Fintype.card R : K) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  refine ⟨fun x y => (matchedCount e x y : K) / ((Fintype.card L : K) * Fintype.card R),
    ?_, ?_, ?_, ?_⟩
  · intro x y
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro x y hxy
    simp [matchedCount_off_edge E e he hxy]
  · intro x
    rw [← Finset.sum_div, ← Nat.cast_sum, matchedCount_row]
    apply (div_eq_iff (mul_ne_zero hL hR)).mpr
    rw [← mul_assoc, div_mul_cancel₀ 1 hL, one_mul]
  · intro y
    rw [← Finset.sum_div, ← Nat.cast_sum, matchedCount_col]
    apply (div_eq_iff (mul_ne_zero hL hR)).mpr
    conv_rhs => rw [mul_comm (Fintype.card L : K) (Fintype.card R : K), ← mul_assoc]
    rw [div_mul_cancel₀ 1 hR, one_mul]

/-- All the mass from a left subset reaches its neighbor columns. Nonnegativity
bounds this mass by the full sums of those columns. -/
theorem transport_implies_normalized (T : UniformTransport E K) : HasNormalizedMatching E := by
  apply (normalized_iff_card E).mpr
  intro S
  let N := neighbors E S
  have hrows (x : L) (hx : x ∈ S) : ∑ y ∈ N, T.weight x y = 1 / (Fintype.card L : K) := by
    rw [← T.row x]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    exact T.off_edge x y fun hxy => hy ((mem_neighbors E).mpr ⟨x, hx, hxy⟩)
  have hflow : (∑ _x ∈ S, (1 : K) / Fintype.card L) ≤ ∑ _y ∈ N, (1 : K) / Fintype.card R := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ N, T.weight x y :=
        Finset.sum_congr rfl (fun x hx => (hrows x hx).symm)
      _ = ∑ y ∈ N, ∑ x ∈ S, T.weight x y := Finset.sum_comm
      _ ≤ ∑ y ∈ N, ∑ x : L, T.weight x y :=
        Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => T.nonneg x y)
      _ = _ := Finset.sum_congr rfl (fun y _ => T.col y)
  have hfrac : (S.card : K) / Fintype.card L ≤ (N.card : K) / Fintype.card R := by
    simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hflow
  have hL : (0 : K) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hR : (0 : K) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  exact_mod_cast (div_le_div_iff₀ hL hR).mp hfrac

/-- The equivalence holds for rational or real transport weights, and more generally
over any linearly ordered field. -/
theorem normalized_iff_uniform_transport :
    HasNormalizedMatching E ↔ Nonempty (UniformTransport E K) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_copy_matching E h
    exact ⟨transportOfCopyMatching E K e he⟩
  · rintro ⟨T⟩
    exact transport_implies_normalized E K T

end

end MathLibrary.Combinatorics.NormalizedMatching
