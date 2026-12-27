import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pivot rows of a reduced boundary matrix

We use the largest nonzero coordinate in the chosen order. The algebraic
criterion applies after left-to-right column reduction has supplied the
unitriangular change of basis and the distinct pivots.
-/

open Matrix
open scoped BigOperators

namespace MathLibrary.Topology.Persistence

variable {K : Type*} [Field K] {n : ℕ}

/-- The largest nonzero row of a column is its leading row. -/
def LeadingAt (x : Fin n → K) (i : Fin n) : Prop :=
  x i ≠ 0 ∧ ∀ j, i < j → x j = 0

theorem leadingAt_unique {x : Fin n → K} {i j : Fin n}
    (hi : LeadingAt x i) (hj : LeadingAt x j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.1 (hi.2 j h)).elim
  · exact h
  · exact (hi.1 (hj.2 i h)).elim

theorem exists_leadingAt {x : Fin n → K} (h : x ≠ 0) : ∃ i, LeadingAt x i := by
  classical
  let support := Finset.univ.filter fun i => x i ≠ 0
  have hsupport : support.Nonempty := by
    by_contra hempty
    apply h
    funext i
    by_contra hi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := support.max' hsupport
  have hi : i ∈ support := Finset.max'_mem _ _
  refine ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
  intro j hj
  by_contra hj0
  have hjmem : j ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
  exact (not_le_of_gt hj) (Finset.le_max' support j hjmem)

/-- Math Workspace anchor: h-f47697f209076f31
A unitriangular change of basis keeps the leading row and its value. -/
theorem unitriangular_preserves_leading (P : Matrix (Fin n) (Fin n) K)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0)
    {x : Fin n → K} {i : Fin n} (hi : LeadingAt x i) :
    LeadingAt (P *ᵥ x) i ∧ (P *ᵥ x) i = x i := by
  classical
  have hleading : (P *ᵥ x) i = x i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp [diag]
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hji | hij
      · rw [upper i j hji, zero_mul]
      · rw [hi.2 j hij, mul_zero]
    · simp
  refine ⟨⟨hleading ▸ hi.1, ?_⟩, hleading⟩
  intro j hj
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i < k
  · rw [hi.2 k hk, mul_zero]
  · rw [upper j k (lt_of_le_of_lt (le_of_not_gt hk) hj), zero_mul]

/-- A unitriangular matrix is injective because it preserves the leading
coordinate of every nonzero vector. -/
theorem unitriangular_mulVec_injective (P : Matrix (Fin n) (Fin n) K)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0) :
    Function.Injective P.mulVecLin := by
  have trivial_kernel : ∀ x, P.mulVecLin x = 0 → x = 0 := by
    intro x h
    by_contra hx
    obtain ⟨i, hi⟩ := exists_leadingAt hx
    have hlead := (unitriangular_preserves_leading P diag upper hi).1
    exact hlead.1 (congrFun h i)
  intro x y h
  exact sub_eq_zero.mp (trivial_kernel (x - y) (by rw [map_sub, h, sub_self]))

/-- Math Workspace anchor: h-f47697f209076f31
In a linear relation between reduced columns, every nonzero column has
zero coefficient. The largest contributing pivot isolates one coefficient. -/
theorem reduced_kernel_zero_coefficient (R : Matrix (Fin n) (Fin n) K)
    (distinct : ∀ {j k p}, LeadingAt (fun i => R i j) p →
      LeadingAt (fun i => R i k) p → j = k)
    {x : Fin n → K} (hx : R *ᵥ x = 0) {i : Fin n}
    (hcol : (fun j => R j i) ≠ 0) : x i = 0 := by
  classical
  by_contra hxi
  let live := Finset.univ.filter fun j => (fun k => R k j) ≠ 0 ∧ x j ≠ 0
  have hlive : live.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcol, hxi⟩⟩
  let low (j : Fin n) : Fin n :=
    if h : (fun k => R k j) ≠ 0 then Classical.choose (exists_leadingAt h) else j
  have low_spec (j : Fin n) (hj : j ∈ live) : LeadingAt (fun k => R k j) (low j) := by
    have nz := (Finset.mem_filter.mp hj).2.1
    simpa only [low, dif_pos nz] using Classical.choose_spec (exists_leadingAt nz)
  let pivots := live.image low
  have hpivots : pivots.Nonempty := hlive.image low
  let p := pivots.max' hpivots
  obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp (Finset.max'_mem pivots hpivots)
  have hjp' : low j = p := hjp
  have hjlead : LeadingAt (fun k => R k j) p := by
    rw [← hjp']
    exact low_spec j hj
  have hs : (R *ᵥ x) p = R p j * x j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · intro k _ hkj
      by_cases hk : k ∈ live
      · have hk_le : low k ≤ p := Finset.le_max' pivots _ (Finset.mem_image_of_mem low hk)
        have hk_ne : low k ≠ p := by
          intro hkp
          exact hkj (distinct (hkp ▸ low_spec k hk) hjlead)
        have hentry : R p k = 0 := (low_spec k hk).2 p (lt_of_le_of_ne hk_le hk_ne)
        rw [hentry, zero_mul]
      · by_cases hkx : x k = 0
        · rw [hkx, mul_zero]
        · have hzero : (fun m => R m k) = 0 := by
            by_contra hnonzero
            exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnonzero, hkx⟩)
          have hz : R p k = 0 := congrFun hzero p
          rw [hz, zero_mul]
    · simp
  exact (mul_ne_zero hjlead.1 (Finset.mem_filter.mp hj).2.2) (hs.symm.trans (congrFun hx p))

/-- Math Workspace anchor: h-f47697f209076f31
For a boundary differential, the leading row of a nonzero reduced
column is the index of a zero reduced column. -/
theorem leading_row_is_zero_reduced_column (D P R : Matrix (Fin n) (Fin n) K)
    (square_zero : D * D = 0) (basis_change : R = D * P)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0)
    (distinct : ∀ {j k p}, LeadingAt (fun i => R i j) p →
      LeadingAt (fun i => R i k) p → j = k)
    {i j : Fin n} (hi : LeadingAt (fun k => R k j) i) :
    (fun k => R k i) = 0 := by
  have he : Function.Surjective P.mulVecLin :=
    (LinearEquiv.ofInjectiveEndo P.mulVecLin (unitriangular_mulVec_injective P diag upper)).surjective
  obtain ⟨x, hx⟩ := he (fun k => R k j)
  change P *ᵥ x = (fun k => R k j) at hx
  have hx_ne : x ≠ 0 := by
    intro h
    have hzero : (fun k => R k j) = 0 := by simpa [h] using hx.symm
    exact hi.1 (congrFun hzero i)
  obtain ⟨p, hp⟩ := exists_leadingAt hx_ne
  have hp' := (unitriangular_preserves_leading P diag upper hp).1
  rw [hx] at hp'
  have hpi := leadingAt_unique hp' hi
  have hker : R *ᵥ x = 0 := by
    calc
      R *ᵥ x = D *ᵥ (P *ᵥ x) := by rw [basis_change, mulVec_mulVec]
      _ = D *ᵥ (fun k => R k j) := by rw [hx]
      _ = (fun k => (D * R) k j) := by rfl
      _ = 0 := by rw [basis_change, ← mul_assoc, square_zero, zero_mul]; rfl
  by_contra h
  have hxi := reduced_kernel_zero_coefficient R distinct hker h
  exact hp.1 (hpi.symm ▸ hxi)

/-- Math Workspace anchor: h-580bff7896727754
The boundary of one oriented edge following its two vertices. -/
def same_grade_edge_boundary (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, -1; 0, 0, 1; 0, 0, 0]

/-- Math Workspace anchor: h-580bff7896727754
Both vertex columns vanish, and the edge column has its pivot at the second vertex. -/
theorem same_grade_edge_pivots :
    (fun i => same_grade_edge_boundary K i 0) = 0 ∧
      (fun i => same_grade_edge_boundary K i 1) = 0 ∧
      LeadingAt (fun i => same_grade_edge_boundary K i 2) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · constructor
    · change (1 : K) ≠ 0
      exact one_ne_zero
    · intro i hi
      have h : i = 2 := by omega
      rw [h]
      rfl

/-- Math Workspace anchor: h-580bff7896727754
The first vertex does not occur as a pivot row of this boundary matrix. -/
theorem same_grade_first_vertex_unpaired (j : Fin 3) :
    ¬ LeadingAt (fun i => same_grade_edge_boundary K i j) 0 := by
  rcases same_grade_edge_pivots (K := K) with ⟨h0, h1, h2⟩
  fin_cases j
  · intro h
    exact h.1 (congrFun h0 0)
  · intro h
    exact h.1 (congrFun h1 0)
  · intro h
    have hi : (0 : Fin 3) = 1 := leadingAt_unique h h2
    exact (by decide : (0 : Fin 3) ≠ 1) hi

/-- Math Workspace anchor: h-580bff7896727754
No threshold lies in the paired interval with equal endpoints. -/
theorem same_grade_pair_interval_empty {T : Type*} [Preorder T] [Zero T] (t : T) :
    ¬ (0 ≤ t ∧ t < 0) :=
  fun h => (not_lt_of_ge h.1) h.2

private def two_vertices_sum : (Fin 2 → K) →ₗ[K] K where
  toFun v := v 0 + v 1
  map_add' v w := by
    change (v 0 + w 0) + (v 1 + w 1) = _
    ring
  map_smul' c v := by
    change c * v 0 + c * v 1 = c * (v 0 + v 1)
    ring

/-- The one-edge boundary sends its coefficient to the signed endpoints. -/
def edge_to_vertices : K →ₗ[K] (Fin 2 → K) where
  toFun t := ![-t, t]
  map_add' _ _ := by
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by
    funext i
    fin_cases i <;> simp

/-- Math Workspace anchor: h-580bff7896727754
Once the edge and both vertices enter, their degree-zero homology is
one copy of the field, detected by the sum of the vertex coordinates. -/
noncomputable def same_grade_edge_degree_zero :
    ((Fin 2 → K) ⧸ (edge_to_vertices (K := K)).range) ≃ₗ[K] K := by
  have hker : (edge_to_vertices (K := K)).range = (two_vertices_sum (K := K)).ker := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      simp [two_vertices_sum, edge_to_vertices]
    · intro h
      refine ⟨v 1, ?_⟩
      have hv : v 0 + v 1 = 0 := h
      funext i
      fin_cases i
      · change -(v 1) = v 0
        exact (eq_neg_of_add_eq_zero_left hv).symm
      · rfl
  have hsurj : Function.Surjective (two_vertices_sum (K := K)) := by
    intro c
    refine ⟨![c, 0], ?_⟩
    simp [two_vertices_sum]
  rw [hker]
  exact (two_vertices_sum (K := K)).quotKerEquivOfSurjective hsurj

end MathLibrary.Topology.Persistence
