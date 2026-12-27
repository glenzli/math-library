import MathLibrary.Topology.PersistenceReduction.BoundaryPivots

/-!
# An adapted basis for a reduced filtered boundary

After column reduction, normalized pivot columns replace their pivot-row
basis vectors. The resulting triangular basis exhibits the singleton and
paired pieces of the boundary.
-/

open Matrix
open scoped BigOperators

namespace MathLibrary.Topology.Persistence

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

/-- Math Workspace anchor: h-4910d2677320b1e8
Use the normalized reduced column at a pivot row and keep the given
change-of-basis column at any other row. -/
def adapted_basis_matrix (P R : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := by
  classical
  exact Matrix.of fun k i =>
    if h : ∃ j, LeadingAt (fun l => R l j) i then
      let j := Classical.choose h
      (R i j)⁻¹ * R k j
    else P k i

theorem adapted_basis_pivot_entry (P R : Matrix (Fin n) (Fin n) K)
    (distinct : ∀ {j k i}, LeadingAt (fun l => R l j) i →
      LeadingAt (fun l => R l k) i → j = k)
    {i j : Fin n} (lead : LeadingAt (fun l => R l j) i) (k : Fin n) :
    adapted_basis_matrix P R k i = (R i j)⁻¹ * R k j := by
  classical
  have h : ∃ j, LeadingAt (fun l => R l j) i := ⟨j, lead⟩
  have pick : Classical.choose h = j := distinct (Classical.choose_spec h) lead
  simp only [adapted_basis_matrix, Matrix.of_apply, dif_pos h, pick]

theorem adapted_basis_unpaired_entry (P R : Matrix (Fin n) (Fin n) K)
    {i : Fin n} (h : ¬∃ j, LeadingAt (fun l => R l j) i) (k : Fin n) :
    adapted_basis_matrix P R k i = P k i := by
  classical
  simp only [adapted_basis_matrix, Matrix.of_apply, dif_neg h]

/-- Math Workspace anchor: h-4910d2677320b1e8
Each adapted column has its own index as leading row, with leading coefficient one. -/
theorem adapted_basis_unitriangular (P R : Matrix (Fin n) (Fin n) K)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0)
    (distinct : ∀ {j k i}, LeadingAt (fun l => R l j) i →
      LeadingAt (fun l => R l k) i → j = k) :
    (∀ i, adapted_basis_matrix P R i i = 1) ∧
      (∀ i j, j < i → adapted_basis_matrix P R i j = 0) := by
  classical
  constructor
  · intro i
    by_cases h : ∃ j, LeadingAt (fun l => R l j) i
    · obtain ⟨j, lead⟩ := h
      rw [adapted_basis_pivot_entry P R distinct lead]
      exact inv_mul_cancel₀ lead.1
    · rw [adapted_basis_unpaired_entry P R h]
      exact diag i
  · intro k i hik
    by_cases h : ∃ j, LeadingAt (fun l => R l j) i
    · obtain ⟨j, lead⟩ := h
      rw [adapted_basis_pivot_entry P R distinct lead]
      have hz : R k j = 0 := lead.2 k hik
      rw [hz, mul_zero]
    · rw [adapted_basis_unpaired_entry P R h]
      exact upper k i hik

/-- Math Workspace anchor: h-4910d2677320b1e8
The adapted coordinates form a basis, since the finite triangular
change of coordinates is an invertible linear endomorphism. -/
def adapted_basis_equiv (P R : Matrix (Fin n) (Fin n) K)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0)
    (distinct : ∀ {j k i}, LeadingAt (fun l => R l j) i →
      LeadingAt (fun l => R l k) i → j = k) : (Fin n → K) ≃ₗ[K] (Fin n → K) := by
  obtain ⟨diag', upper'⟩ := adapted_basis_unitriangular P R diag upper distinct
  exact LinearEquiv.ofInjectiveEndo _ (unitriangular_mulVec_injective _ diag' upper')

/-- Math Workspace anchor: h-4910d2677320b1e8
A unitriangular coordinate transformation preserves every threshold
subspace in both directions when the labels are in nondecreasing order. -/
theorem unitriangular_iff_filtered (P : Matrix (Fin n) (Fin n) K)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0)
    (grade : Fin n → ℕ) (monotone_grade : Monotone grade) (t : ℕ) (x : Fin n → K) :
    (∀ i, t < grade i → (P *ᵥ x) i = 0) ↔ ∀ i, t < grade i → x i = 0 := by
  constructor
  · intro h i hi
    by_contra hxi
    have hx : x ≠ 0 := fun h0 => hxi (congrFun h0 i)
    obtain ⟨j, hj⟩ := exists_leadingAt hx
    have hij : i ≤ j := by
      by_contra hlt
      exact hxi (hj.2 i (lt_of_not_ge hlt))
    exact (unitriangular_preserves_leading P diag upper hj).1.1
      (h j (lt_of_lt_of_le hi (monotone_grade hij)))
  · intro h i hi
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : t < grade j
    · rw [h j hj, mul_zero]
    · have hji : j < i := by
        by_contra hle
        exact hj (lt_of_lt_of_le hi (monotone_grade (le_of_not_gt hle)))
      rw [upper i j hji, zero_mul]

private theorem reduced_entry_degree (D P R : Matrix (Fin n) (Fin n) K)
    (basis_change : R = D * P) (degree : Fin n → ℕ)
    (boundary_degree : ∀ i j, D i j ≠ 0 → degree j = degree i + 1)
    (basis_degree : ∀ i j, P i j ≠ 0 → degree i = degree j)
    {i j : Fin n} (hr : R i j ≠ 0) : degree j = degree i + 1 := by
  classical
  by_contra hwrong
  apply hr
  rw [basis_change, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hD : D i k = 0
  · rw [hD, zero_mul]
  · by_cases hP : P k j = 0
    · rw [hP, mul_zero]
    · exact (hwrong ((basis_degree k j hP).symm.trans (boundary_degree i k hD))).elim

/-- Math Workspace anchor: h-4910d2677320b1e8
Normalizing a reduced column preserves the degree of the pivot-row
vector it replaces. -/
theorem adapted_basis_preserves_degrees (D P R : Matrix (Fin n) (Fin n) K)
    (basis_change : R = D * P) (degree : Fin n → ℕ)
    (boundary_degree : ∀ i j, D i j ≠ 0 → degree j = degree i + 1)
    (basis_degree : ∀ i j, P i j ≠ 0 → degree i = degree j)
    (distinct : ∀ {j k i}, LeadingAt (fun l => R l j) i →
      LeadingAt (fun l => R l k) i → j = k)
    {k i : Fin n} (hB : adapted_basis_matrix P R k i ≠ 0) : degree k = degree i := by
  classical
  by_cases h : ∃ j, LeadingAt (fun l => R l j) i
  · obtain ⟨j, lead⟩ := h
    have nonzero : R k j ≠ 0 := by
      intro hz
      apply hB
      rw [adapted_basis_pivot_entry P R distinct lead, hz, mul_zero]
    have hd1 := reduced_entry_degree D P R basis_change degree boundary_degree basis_degree nonzero
    have hp : R i j ≠ 0 := lead.1
    have hd2 := reduced_entry_degree D P R basis_change degree boundary_degree basis_degree hp
    omega
  · rw [adapted_basis_unpaired_entry P R h] at hB
    exact basis_degree k i hB

private theorem boundary_mulVec_reduced_column (D P R : Matrix (Fin n) (Fin n) K)
    (square_zero : D * D = 0) (basis_change : R = D * P) (j : Fin n) :
    D *ᵥ (fun i => R i j) = 0 := by
  change (fun i => (D * R) i j) = 0
  rw [basis_change, ← mul_assoc, square_zero, zero_mul]
  rfl

/-- Math Workspace anchor: h-0e03c35104bc3b98
An index with a zero reduced column still has zero boundary in the adapted basis. -/
theorem adapted_boundary_zero_column (D P R : Matrix (Fin n) (Fin n) K)
    (square_zero : D * D = 0) (basis_change : R = D * P)
    (distinct : ∀ {i j k}, LeadingAt (fun l => R l i) k →
      LeadingAt (fun l => R l j) k → i = j)
    {i : Fin n} (zero_column : (fun k => R k i) = 0) :
    D *ᵥ (fun k => adapted_basis_matrix P R k i) = 0 := by
  classical
  by_cases h : ∃ j, LeadingAt (fun l => R l j) i
  · obtain ⟨j, lead⟩ := h
    have he : (fun k => adapted_basis_matrix P R k i) =
        (R i j)⁻¹ • (fun k => R k j) := by
      funext k
      exact adapted_basis_pivot_entry P R distinct lead k
    rw [he]
    change D.mulVecLin ((R i j)⁻¹ • (fun k => R k j)) = 0
    rw [map_smul]
    change (R i j)⁻¹ • (D *ᵥ (fun k => R k j)) = 0
    rw [boundary_mulVec_reduced_column D P R square_zero basis_change, smul_zero]
  · have he : (fun k => adapted_basis_matrix P R k i) = (fun k => P k i) := by
      funext k
      exact adapted_basis_unpaired_entry P R h k
    rw [he]
    change (fun k => (D * P) k i) = 0
    rwa [← basis_change]

/-- Math Workspace anchor: h-0e03c35104bc3b98
The boundary of a paired source is the pivot coefficient times its adapted target. -/
theorem adapted_boundary_paired_column (D P R : Matrix (Fin n) (Fin n) K)
    (square_zero : D * D = 0) (basis_change : R = D * P)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0)
    (distinct : ∀ {j k i}, LeadingAt (fun l => R l j) i →
      LeadingAt (fun l => R l k) i → j = k)
    {i j : Fin n} (lead : LeadingAt (fun l => R l j) i) :
    D *ᵥ (fun k => adapted_basis_matrix P R k j) =
      R i j • (fun k => adapted_basis_matrix P R k i) := by
  classical
  have source_unpaired : ¬∃ k, LeadingAt (fun l => R l k) j := by
    rintro ⟨k, lead'⟩
    have hz := leading_row_is_zero_reduced_column D P R square_zero basis_change
      diag upper distinct lead'
    exact lead.1 (congrFun hz i)
  have he : (fun k => adapted_basis_matrix P R k j) = (fun k => P k j) := by
    funext k
    exact adapted_basis_unpaired_entry P R source_unpaired k
  rw [he]
  change (fun k => (D * P) k j) = _
  rw [← basis_change]
  funext k
  change R k j = R i j * adapted_basis_matrix P R k i
  rw [adapted_basis_pivot_entry P R distinct lead, ← mul_assoc, mul_inv_cancel₀ lead.1, one_mul]

/-- Math Workspace anchor: h-0e03c35104bc3b98
The paired basis vector lies earlier in the filtration order. -/
theorem reduced_pivot_precedes_column (D P R : Matrix (Fin n) (Fin n) K)
    (basis_change : R = D * P) (boundary_upper : ∀ i j, j ≤ i → D i j = 0)
    (basis_upper : ∀ i j, j < i → P i j = 0)
    {i j : Fin n} (lead : LeadingAt (fun l => R l j) i) : i < j := by
  classical
  by_contra h
  apply lead.1
  change R i j = 0
  rw [basis_change, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hkj : j < k
  · rw [basis_upper k j hkj, mul_zero]
  · rw [boundary_upper i k ((le_of_not_gt hkj).trans (le_of_not_gt h)), zero_mul]

/-- Math Workspace anchor: h-0e03c35104bc3b98
In the adapted basis each column either vanishes or maps to a nonzero
multiple of an earlier basis vector whose boundary vanishes. -/
theorem adapted_boundary_normal_form (D P R : Matrix (Fin n) (Fin n) K)
    (square_zero : D * D = 0) (basis_change : R = D * P)
    (boundary_upper : ∀ i j, j ≤ i → D i j = 0)
    (diag : ∀ i, P i i = 1) (upper : ∀ i j, j < i → P i j = 0)
    (distinct : ∀ {j k i}, LeadingAt (fun l => R l j) i →
      LeadingAt (fun l => R l k) i → j = k)
    (j : Fin n) :
    ((fun k => R k j) = 0 ∧ D *ᵥ (fun k => adapted_basis_matrix P R k j) = 0) ∨
      ∃ i, LeadingAt (fun k => R k j) i ∧ i < j ∧ (fun k => R k i) = 0 ∧
        D *ᵥ (fun k => adapted_basis_matrix P R k j) =
          R i j • (fun k => adapted_basis_matrix P R k i) := by
  by_cases h : (fun k => R k j) = 0
  · exact Or.inl ⟨h, adapted_boundary_zero_column D P R square_zero basis_change distinct h⟩
  · obtain ⟨i, lead⟩ := exists_leadingAt h
    exact Or.inr ⟨i, lead,
      reduced_pivot_precedes_column D P R basis_change boundary_upper upper lead,
      leading_row_is_zero_reduced_column D P R square_zero basis_change diag upper distinct lead,
      adapted_boundary_paired_column D P R square_zero basis_change diag upper distinct lead⟩

end

end MathLibrary.Topology.Persistence
