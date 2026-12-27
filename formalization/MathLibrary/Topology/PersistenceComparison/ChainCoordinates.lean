import MathLibrary.Topology.PersistenceAlgorithm.ColumnReduction
import MathLibrary.Topology.PersistenceNormalForm.PairedNormalForm
import MathLibrary.Topology.PersistenceNormalForm.IntervalQuotients

/-!
# Birth and death coordinates of a graded filtered boundary matrix
-/

open Matrix

namespace MathLibrary.Topology.Persistence.BoundaryIntervals

variable {K : Type*} [Field K] {n : ℕ}

private theorem distinct_of_prefix {R : Matrix (Fin n) (Fin n) K}
    (reduced : ReducedPrefix R n) {j k i : Fin n}
    (hj : LeadingAt (fun r => R r j) i) (hk : LeadingAt (fun r => R r k) i) : j = k :=
  reduced j.isLt k.isLt hj hk

/-- Zero columns of the given chain degree label the interval births. -/
abbrev BirthIndex (R : Matrix (Fin n) (Fin n) K) (degree : Fin n → ℕ) (k : ℕ) :=
  {i : Fin n // (fun r => R r i) = 0 ∧ degree i = k}

/-- The birth point is the grade of the zero column. -/
def birthGrade {R : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ} {k : ℕ}
    (grade : Fin n → ℕ) (i : BirthIndex R degree k) : ℕ :=
  grade i.val

noncomputable section

/-- A pivot row dies when its unique matching column enters the filtration. -/
def deathGrade (R : Matrix (Fin n) (Fin n) K) (grade : Fin n → ℕ) (i : Fin n) : WithTop ℕ := by
  classical
  exact if h : ∃ j : Fin n, LeadingAt (fun r => R r j) i then
    (grade (Classical.choose h) : WithTop ℕ)
  else ⊤

theorem deathGrade_of_leading {R : Matrix (Fin n) (Fin n) K}
    (reduced : ReducedPrefix R n) (grade : Fin n → ℕ) {i j : Fin n}
    (lead : LeadingAt (fun r => R r j) i) :
    deathGrade R grade i = (grade j : WithTop ℕ) := by
  classical
  have h : ∃ j : Fin n, LeadingAt (fun r => R r j) i := ⟨j, lead⟩
  have he := distinct_of_prefix reduced (Classical.choose_spec h) lead
  simp only [deathGrade, dif_pos h, he]

theorem deathGrade_eq_top_iff (R : Matrix (Fin n) (Fin n) K) (grade : Fin n → ℕ) (i : Fin n) :
    deathGrade R grade i = ⊤ ↔ ¬∃ j : Fin n, LeadingAt (fun r => R r j) i := by
  classical
  by_cases h : ∃ j : Fin n, LeadingAt (fun r => R r j) i <;> simp [deathGrade, h]

theorem deathGrade_le_iff {R : Matrix (Fin n) (Fin n) K} (reduced : ReducedPrefix R n)
    (grade : Fin n → ℕ) (i : Fin n) (t : ℕ) :
    deathGrade R grade i ≤ (t : WithTop ℕ) ↔
      ∃ j : Fin n, LeadingAt (fun r => R r j) i ∧ grade j ≤ t := by
  classical
  constructor
  · intro h
    by_cases hm : ∃ j : Fin n, LeadingAt (fun r => R r j) i
    · obtain ⟨j, lead⟩ := hm
      rw [deathGrade_of_leading reduced grade lead] at h
      exact ⟨j, lead, by exact_mod_cast h⟩
    · simp [deathGrade, hm] at h
  · rintro ⟨j, lead, h⟩
    rw [deathGrade_of_leading reduced grade lead]
    exact_mod_cast h

/-- Nonzero columns in the incoming degree, at this threshold. -/
abbrev EnteredSource (R : Matrix (Fin n) (Fin n) K) (degree grade : Fin n → ℕ)
    (k t : ℕ) :=
  {j : Fin n // (fun r => R r j) ≠ 0 ∧ degree j = k + 1 ∧ grade j ≤ t}

private def sourceBirth {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (reduced : ReducedPrefix s.reduced n)
    (square_zero : D * D = 0) (grade : Fin n → ℕ) (k t : ℕ)
    (j : EnteredSource s.reduced degree grade k t) :
    Dead (fun i : BirthIndex s.reduced degree k => deathGrade s.reduced grade i.val) t := by
  let i := Classical.choose (exists_leadingAt j.2.1)
  have lead : LeadingAt (fun r => s.reduced r j.val) i :=
    Classical.choose_spec (exists_leadingAt j.2.1)
  have zero := leading_row_is_zero_reduced_column D s.basis s.reduced square_zero
    s.formula s.diag s.upper (distinct_of_prefix reduced) lead
  have hd : degree i = k := Nat.add_right_cancel ((s.reduced_degree i j.val lead.1).symm.trans j.2.2.1)
  exact ⟨⟨i, zero, hd⟩, (deathGrade_le_iff reduced grade i t).2 ⟨j.val, lead, j.2.2.2⟩⟩

private theorem sourceBirth_leading {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (reduced : ReducedPrefix s.reduced n)
    (square_zero : D * D = 0) (grade : Fin n → ℕ) (k t : ℕ)
    (j : EnteredSource s.reduced degree grade k t) :
    LeadingAt (fun r => s.reduced r j.val) (sourceBirth s reduced square_zero grade k t j).val.val :=
  Classical.choose_spec (exists_leadingAt j.2.1)

/-- Matching a column to its pivot gives the finite death-index bijection.

Math Workspace anchor: h-262117ea2e13ccdd -/
def deathReindex {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (reduced : ReducedPrefix s.reduced n)
    (square_zero : D * D = 0) (grade : Fin n → ℕ) (k t : ℕ) :
    EnteredSource s.reduced degree grade k t ≃
      Dead (fun i : BirthIndex s.reduced degree k => deathGrade s.reduced grade i.val) t := by
  let toDeath := sourceBirth s reduced square_zero grade k t
  refine Equiv.ofBijective toDeath ⟨?_, ?_⟩
  · intro j l h
    have hl : LeadingAt (fun r => s.reduced r l.val) (toDeath j).val.val := by
      rw [h]
      exact sourceBirth_leading s reduced square_zero grade k t l
    exact Subtype.ext (distinct_of_prefix reduced
      (sourceBirth_leading s reduced square_zero grade k t j) hl)
  · intro i
    obtain ⟨j, lead, hj⟩ := (deathGrade_le_iff reduced grade i.val.val t).1 i.2
    have nz : (fun r => s.reduced r j) ≠ 0 := fun h => lead.1 (congrFun h i.val.val)
    have hd : degree j = k + 1 := (s.reduced_degree i.val.val j lead.1).trans
      (congrArg (· + 1) i.val.2.2)
    let entry : EnteredSource s.reduced degree grade k t := ⟨j, nz, hd, hj⟩
    exact ⟨entry, Subtype.ext (Subtype.ext (leadingAt_unique
      (sourceBirth_leading s reduced square_zero grade k t entry) lead))⟩

/-- The death bijection chooses the actual nonzero coefficient in the pivot row. -/
theorem deathReindex_leading {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (reduced : ReducedPrefix s.reduced n)
    (square_zero : D * D = 0) (grade : Fin n → ℕ) (k t : ℕ)
    (j : EnteredSource s.reduced degree grade k t) :
    LeadingAt (fun r => s.reduced r j.val)
      ((deathReindex s reduced square_zero grade k t) j).val.val :=
  sourceBirth_leading s reduced square_zero grade k t j

/-- Boundary applied to the adapted basis has exactly the reduced columns. -/
theorem boundary_adapted_matrix {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (reduced : ReducedPrefix s.reduced n)
    (square_zero : D * D = 0) :
    D * adapted_basis_matrix s.basis s.reduced = s.reduced := by
  ext i j
  change (D *ᵥ (fun r => adapted_basis_matrix s.basis s.reduced r j)) i = s.reduced i j
  by_cases hz : (fun r => s.reduced r j) = 0
  · exact (congrFun (adapted_boundary_zero_column D s.basis s.reduced square_zero s.formula
      (distinct_of_prefix reduced) hz) i).trans (congrFun hz i).symm
  · obtain ⟨p, lead⟩ := exists_leadingAt hz
    have boundary := adapted_boundary_paired_column D s.basis s.reduced square_zero s.formula
      s.diag s.upper (distinct_of_prefix reduced) lead
    rw [congrFun boundary i]
    change s.reduced p j * adapted_basis_matrix s.basis s.reduced i p = s.reduced i j
    rw [adapted_basis_pivot_entry s.basis s.reduced (distinct_of_prefix reduced) lead,
      ← mul_assoc, mul_inv_cancel₀ lead.1, one_mul]

/-- A cycle in the adapted coordinates may use precisely the zero columns. -/
theorem adapted_cycle_iff {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (reduced : ReducedPrefix s.reduced n)
    (square_zero : D * D = 0) (x : Fin n → K) :
    D *ᵥ (adapted_basis_matrix s.basis s.reduced *ᵥ x) = 0 ↔
      ∀ j, (fun r => s.reduced r j) ≠ 0 → x j = 0 := by
  rw [Matrix.mulVec_mulVec, boundary_adapted_matrix s reduced square_zero]
  constructor
  · intro h j nz
    exact reduced_kernel_zero_coefficient s.reduced (distinct_of_prefix reduced) h nz
  · intro h
    funext i
    change (∑ j, s.reduced i j * x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : (fun r => s.reduced r j) = 0
    · rw [congrFun hz i, Pi.zero_apply, zero_mul]
    · rw [h j hz, mul_zero]

/-- A homogeneous unitriangular correspondence preserves support in each degree. -/
theorem degree_support_iff (B : Matrix (Fin n) (Fin n) K)
    (diag : ∀ i, B i i = 1) (upper : ∀ i j, j < i → B i j = 0)
    (degree : Fin n → ℕ) (homogeneous : ∀ i j, B i j ≠ 0 → degree i = degree j)
    (k : ℕ) (x : Fin n → K) :
    (∀ i, degree i ≠ k → (B *ᵥ x) i = 0) ↔ ∀ i, degree i ≠ k → x i = 0 := by
  constructor
  · intro h
    let bad (i : Fin n) : K := if degree i = k then 0 else x i
    have dead : B *ᵥ bad = 0 := by
      funext i
      change (∑ j, B i j * bad j) = 0
      by_cases hi : degree i = k
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : degree j = k
        · simp [bad, hj]
        · have hz : B i j = 0 := by
            by_contra hn
            exact hj ((homogeneous i j hn).symm.trans hi)
          simp [hz]
      · rw [← h i hi]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : degree j = k
        · have hz : B i j = 0 := by
            by_contra hn
            exact hi ((homogeneous i j hn).trans hj)
          simp [hz]
        · simp [bad, hj]
    have zero_bad := unitriangular_mulVec_injective B diag upper
      (dead.trans (Matrix.mulVec_zero B).symm)
    intro i hi
    simpa [bad, hi] using congrFun zero_bad i
  · intro h i hi
    change (∑ j, B i j * x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : degree j = k
    · have hz : B i j = 0 := by
        by_contra hn
        exact hi ((homogeneous i j hn).trans hj)
      simp [hz]
    · simp [h j hj]

/-- The actual filtered cycle subspace is given by the entered birth coordinates. -/
theorem filtered_cycle_coordinates {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (reduced : ReducedPrefix s.reduced n)
    (square_zero : D * D = 0)
    (boundary_degree : ∀ i j, D i j ≠ 0 → degree j = degree i + 1)
    (grade : Fin n → ℕ) (monotone_grade : Monotone grade) (k t : ℕ) (x : Fin n → K) :
    ((∀ i, degree i ≠ k → (adapted_basis_matrix s.basis s.reduced *ᵥ x) i = 0) ∧
      (∀ i, t < grade i → (adapted_basis_matrix s.basis s.reduced *ᵥ x) i = 0) ∧
      D *ᵥ (adapted_basis_matrix s.basis s.reduced *ᵥ x) = 0) ↔
      ∀ i, ¬((fun r => s.reduced r i) = 0 ∧ degree i = k ∧ grade i ≤ t) → x i = 0 := by
  have distinct := @distinct_of_prefix K _ n s.reduced reduced
  obtain ⟨diag, upper⟩ := adapted_basis_unitriangular s.basis s.reduced s.diag s.upper distinct
  have graded : ∀ i j, adapted_basis_matrix s.basis s.reduced i j ≠ 0 → degree i = degree j :=
    fun _ _ => adapted_basis_preserves_degrees D s.basis s.reduced s.formula degree
      boundary_degree s.basis_degree distinct
  rw [degree_support_iff _ diag upper degree graded k x,
    unitriangular_iff_filtered _ diag upper grade monotone_grade t x,
    adapted_cycle_iff s reduced square_zero x]
  constructor
  · rintro ⟨hd, ht, hc⟩ i hi
    by_cases hdegree : degree i = k
    · by_cases hgrade : grade i ≤ t
      · exact hc i (fun hz => hi ⟨hz, hdegree, hgrade⟩)
      · exact ht i (lt_of_not_ge hgrade)
    · exact hd i hdegree
  · intro h
    exact ⟨fun i hi => h i (fun a => hi a.2.1),
      fun i hi => h i (fun a => (not_le_of_gt hi) a.2.2),
      fun i hi => h i (fun a => hi a.1)⟩

end

end MathLibrary.Topology.Persistence.BoundaryIntervals
