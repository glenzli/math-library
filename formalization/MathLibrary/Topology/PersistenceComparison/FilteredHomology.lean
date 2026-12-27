import MathLibrary.Topology.PersistenceComparison.ChainCoordinates

/-!
# Homology of a finite filtered boundary matrix
-/

open Matrix

namespace MathLibrary.Topology.Persistence.BoundaryIntervals

variable {K : Type*} [Field K] {n : ℕ}

/-- A finite chain complex in an ordered homogeneous basis, with a filtration grade
for each basis vector. The strict triangularity is the given order on the basis. -/
structure FilteredBoundary (K : Type*) [Field K] (n : ℕ) where
  boundary : Matrix (Fin n) (Fin n) K
  degree : Fin n → ℕ
  grade : Fin n → ℕ
  square_zero : boundary * boundary = 0
  boundary_degree : ∀ i j, boundary i j ≠ 0 → degree j = degree i + 1
  boundary_upper : ∀ i j, j ≤ i → boundary i j = 0
  monotone_grade : Monotone grade

namespace FilteredBoundary

variable (C : FilteredBoundary K n)

noncomputable section

/-- The original chain space in degree k through threshold t. -/
def chains (k t : ℕ) : Submodule K (Fin n → K) where
  carrier := {x | (∀ i, C.degree i ≠ k → x i = 0) ∧ (∀ i, t < C.grade i → x i = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hxk, hxt⟩ ⟨hyk, hyt⟩
    exact ⟨fun i h => by simp [hxk i h, hyk i h], fun i h => by simp [hxt i h, hyt i h]⟩
  smul_mem' := by
    rintro a x ⟨hxk, hxt⟩
    exact ⟨fun i h => by simp [hxk i h], fun i h => by simp [hxt i h]⟩

/-- Cycles are the kernel of the original boundary on filtered chains.

Math Workspace anchor: h-9ff9aa5f5e8c673c -/
def cycles (k t : ℕ) : Submodule K (Fin n → K) :=
  C.chains k t ⊓ C.boundary.mulVecLin.ker

private theorem boundary_maps_chains (k t : ℕ) (x : Fin n → K) (hx : x ∈ C.chains (k + 1) t) :
    C.boundary *ᵥ x ∈ C.cycles k t := by
  obtain ⟨hx_degree, hx_grade⟩ := hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    change (∑ j, C.boundary i j * x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hn : C.boundary i j = 0
    · simp [hn]
    · have hdeg : C.degree j ≠ k + 1 := fun h =>
        hi (Nat.add_right_cancel ((C.boundary_degree i j hn).symm.trans h))
      simp [hx_degree j hdeg]
  · intro i hi
    change (∑ j, C.boundary i j * x j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : j ≤ i
    · simp [C.boundary_upper i j hij]
    · simp [hx_grade j (hi.trans_le (C.monotone_grade (le_of_not_ge hij)))]
  · change C.boundary *ᵥ (C.boundary *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, C.square_zero, Matrix.zero_mulVec]

/-- The actual incoming boundary at this degree and threshold.

Math Workspace anchor: h-9ff9aa5f5e8c673c -/
def incoming (k t : ℕ) : C.chains (k + 1) t →ₗ[K] C.cycles k t :=
  C.boundary.mulVecLin.restrict (C.boundary_maps_chains k t)

/-- Filtered homology is the actual kernel modulo the filtered boundary image. -/
abbrev Homology (k t : ℕ) := (C.cycles k t) ⧸ (C.incoming k t).range

private theorem chain_mono (k : ℕ) {r s : ℕ} (ordered : r ≤ s) :
    C.chains k r ≤ C.chains k s := by
  rintro x ⟨deg, grade⟩
  exact ⟨deg, fun i hi => grade i (ordered.trans_lt hi)⟩

private theorem cycle_mono (k : ℕ) {r s : ℕ} (ordered : r ≤ s) :
    C.cycles k r ≤ C.cycles k s := by
  rintro x ⟨chain, cycle⟩
  exact ⟨C.chain_mono k ordered chain, cycle⟩

/-- The representative-level inclusion uses the same original chain coordinates. -/
def cycleTransition (k : ℕ) (r s : ℕ) (ordered : r ≤ s) : C.cycles k r →ₗ[K] C.cycles k s :=
  Submodule.inclusion (C.cycle_mono k ordered)

private theorem boundaries_transition (k : ℕ) (r s : ℕ) (ordered : r ≤ s) :
    (C.incoming k r).range ≤ Submodule.comap (C.cycleTransition k r s ordered)
      (C.incoming k s).range := by
  rintro _ ⟨w, rfl⟩
  exact ⟨⟨w.val, C.chain_mono (k + 1) ordered w.property⟩, rfl⟩

/-- The threshold inclusion induces the actual map on homology quotients.

Math Workspace anchor: h-3064d15447cfb348 -/
def homologyTransition (k : ℕ) (r s : ℕ) (ordered : r ≤ s) :
    C.Homology k r →ₗ[K] C.Homology k s :=
  Submodule.mapQ _ _ (C.cycleTransition k r s ordered) (C.boundaries_transition k r s ordered)

@[simp] theorem homologyTransition_mk (k : ℕ) (r s : ℕ) (ordered : r ≤ s) (z : C.cycles k r) :
    C.homologyTransition k r s ordered (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (C.cycleTransition k r s ordered z) :=
  rfl

/-- A legal complete output of the ordered column algorithm on the given matrix. -/
structure Reduction where
  reduction : ColumnReductionState C.boundary C.degree
  reduced : ReducedPrefix reduction.reduced n

/-- The original boundary has a legal complete column reduction. -/
def chooseReduction : C.Reduction :=
  let exists_output := exists_graded_column_reduction C.boundary C.degree C.boundary_degree
  ⟨Classical.choose exists_output, Classical.choose_spec exists_output⟩

namespace Reduction

variable {C : FilteredBoundary K n} (output : C.Reduction)

abbrev Births (k : ℕ) := BirthIndex output.reduction.reduced C.degree k

def birth (k : ℕ) (i : output.Births k) : ℕ :=
  birthGrade C.grade i

def death (k : ℕ) (i : output.Births k) : WithTop ℕ :=
  deathGrade output.reduction.reduced C.grade i.val

/-- Math Workspace anchor: h-262117ea2e13ccdd -/
theorem birth_le_death (k : ℕ) (i : output.Births k) :
    (output.birth k i : WithTop ℕ) ≤ output.death k i := by
  classical
  by_cases h : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · obtain ⟨j, lead⟩ := h
    change (C.grade i.val : WithTop ℕ) ≤ deathGrade output.reduction.reduced C.grade i.val
    rw [deathGrade_of_leading output.reduced C.grade lead]
    exact_mod_cast C.monotone_grade (reduced_pivot_precedes_column C.boundary output.reduction.basis
      output.reduction.reduced output.reduction.formula C.boundary_upper output.reduction.upper lead).le
  · simp [death, deathGrade, h]

theorem distinct {i j p : Fin n}
    (hi : LeadingAt (fun r => output.reduction.reduced r i) p)
    (hj : LeadingAt (fun r => output.reduction.reduced r j) p) : i = j :=
  output.reduced i.isLt j.isLt hi hj

/-- The adapted coordinate map on the ordinary chain vector space. -/
def adapted : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  let triangular := adapted_basis_unitriangular output.reduction.basis output.reduction.reduced
    output.reduction.diag output.reduction.upper output.distinct
  LinearEquiv.ofInjectiveEndo (adapted_basis_matrix output.reduction.basis output.reduction.reduced).mulVecLin
    (unitriangular_mulVec_injective _ triangular.1 triangular.2)

theorem adapted_apply (x : Fin n → K) :
    output.adapted x = adapted_basis_matrix output.reduction.basis output.reduction.reduced *ᵥ x := by
  simp only [adapted, LinearEquiv.coe_ofInjectiveEndo, Matrix.mulVecLin_apply]

theorem adapted_mem_chains_iff (k t : ℕ) (x : Fin n → K) :
    output.adapted x ∈ C.chains k t ↔ x ∈ C.chains k t := by
  obtain ⟨diag, upper⟩ := adapted_basis_unitriangular output.reduction.basis output.reduction.reduced
    output.reduction.diag output.reduction.upper output.distinct
  have homogeneous : ∀ i j, adapted_basis_matrix output.reduction.basis output.reduction.reduced i j ≠ 0 →
      C.degree i = C.degree j :=
    fun _ _ => adapted_basis_preserves_degrees C.boundary output.reduction.basis output.reduction.reduced
      output.reduction.formula C.degree C.boundary_degree output.reduction.basis_degree output.distinct
  change ((∀ i, C.degree i ≠ k → (output.adapted x) i = 0) ∧
      (∀ i, t < C.grade i → (output.adapted x) i = 0)) ↔
      ((∀ i, C.degree i ≠ k → x i = 0) ∧ (∀ i, t < C.grade i → x i = 0))
  rw [output.adapted_apply, degree_support_iff _ diag upper C.degree homogeneous k x,
    unitriangular_iff_filtered _ diag upper C.grade C.monotone_grade t x]

theorem adapted_mem_cycles_iff (k t : ℕ) (x : Fin n → K) :
    output.adapted x ∈ C.cycles k t ↔
      ∀ i, ¬((fun r => output.reduction.reduced r i) = 0 ∧ C.degree i = k ∧ C.grade i ≤ t) → x i = 0 := by
  rw [output.adapted_apply]
  exact and_assoc.trans
    (filtered_cycle_coordinates output.reduction output.reduced C.square_zero C.boundary_degree
    C.grade C.monotone_grade k t x)

private def extendBorn (k t : ℕ) (v : Born (output.birth k) t → K) (i : Fin n) : K := by
  classical
  exact if h : (fun r => output.reduction.reduced r i) = 0 ∧ C.degree i = k ∧ C.grade i ≤ t then
    v ⟨⟨i, h.1, h.2.1⟩, h.2.2⟩
  else 0

/-- The filtered cycle space is linearly equivalent to its entered birth coordinates.

Math Workspace anchor: h-9ff9aa5f5e8c673c -/
def cycleCoordinates (k t : ℕ) : C.cycles k t ≃ₗ[K] (Born (output.birth k) t → K) where
  toFun z i := (output.adapted.symm z.val) i.val.val
  invFun v := ⟨output.adapted (output.extendBorn k t v), (output.adapted_mem_cycles_iff k t _).2
    (fun i hi => by classical simp [extendBorn, hi])⟩
  left_inv z := by
    classical
    apply Subtype.ext
    change output.adapted (output.extendBorn k t (fun i => output.adapted.symm z.val i.val.val)) = z.val
    refine (congrArg output.adapted ?_).trans (output.adapted.apply_symm_apply z.val)
    funext i
    by_cases hi : (fun r => output.reduction.reduced r i) = 0 ∧ C.degree i = k ∧ C.grade i ≤ t
    · simp [extendBorn, hi]
    · have hz : output.adapted (output.adapted.symm z.val) ∈ C.cycles k t := by
        rw [output.adapted.apply_symm_apply]
        exact z.property
      exact (dif_neg hi).trans (((output.adapted_mem_cycles_iff k t _).1 hz i hi).symm)
  right_inv v := by
    classical
    funext i
    change output.adapted.symm (output.adapted (output.extendBorn k t v)) i.val.val = v i
    rw [output.adapted.symm_apply_apply]
    have valid : (fun r => output.reduction.reduced r i.val.val) = 0 ∧
        C.degree i.val.val = k ∧ C.grade i.val.val ≤ t :=
      ⟨i.val.2.1, i.val.2.2, i.2⟩
    simp [extendBorn, valid]
  map_add' z w := by
    funext i
    change output.adapted.symm (z.val + w.val) i.val.val =
      output.adapted.symm z.val i.val.val + output.adapted.symm w.val i.val.val
    rw [map_add]
    rfl
  map_smul' a z := by
    funext i
    change output.adapted.symm (a • z.val) i.val.val = a • output.adapted.symm z.val i.val.val
    rw [map_smul]
    rfl

theorem cycleCoordinates_apply (k t : ℕ) (z : C.cycles k t) (i : Born (output.birth k) t) :
    output.cycleCoordinates k t z i = output.adapted.symm z.val i.val.val :=
  rfl


end Reduction

end

end FilteredBoundary

end MathLibrary.Topology.Persistence.BoundaryIntervals
