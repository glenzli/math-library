import MathLibrary.Topology.PersistenceComparison.FilteredHomology

/-!
# The interval decomposition of the original filtered homology
-/

open Matrix

namespace MathLibrary.Topology.Persistence.BoundaryIntervals.FilteredBoundary.Reduction

variable {K : Type*} [Field K] {n : ℕ}
variable {C : FilteredBoundary K n} (output : C.Reduction)

noncomputable section

/-- The boundary in adapted coordinates has only the pivot coefficient of each
nonzero reduced column. -/
def pairedMatrix : Matrix (Fin n) (Fin n) K := by
  classical
  exact Matrix.of fun i j => if LeadingAt (fun r => output.reduction.reduced r j) i then
    output.reduction.reduced i j else 0

private theorem adapted_mul_paired :
    adapted_basis_matrix output.reduction.basis output.reduction.reduced * output.pairedMatrix =
      output.reduction.reduced := by
  classical
  ext i j
  change (adapted_basis_matrix output.reduction.basis output.reduction.reduced *ᵥ
    (fun r => output.pairedMatrix r j)) i = output.reduction.reduced i j
  by_cases hz : (fun r => output.reduction.reduced r j) = 0
  · have hcol : (fun r => output.pairedMatrix r j) = 0 := by
      funext r
      have hn : ¬LeadingAt (fun l => output.reduction.reduced l j) r := fun h => h.1 (congrFun hz r)
      simp [pairedMatrix, hn]
    rw [hcol, Matrix.mulVec_zero]
    exact (congrFun hz i).symm
  · obtain ⟨p, lead⟩ := exists_leadingAt hz
    have hcol : (fun r => output.pairedMatrix r j) = Pi.single p (output.reduction.reduced p j) := by
      funext r
      by_cases hr : r = p
      · subst r
        simp [pairedMatrix, lead]
      · have hn : ¬LeadingAt (fun l => output.reduction.reduced l j) r :=
          fun h => hr (leadingAt_unique h lead)
        simp [pairedMatrix, hn, hr]
    rw [hcol, Matrix.mulVec_single]
    change adapted_basis_matrix output.reduction.basis output.reduction.reduced i p *
      output.reduction.reduced p j = output.reduction.reduced i j
    rw [mul_comm, adapted_basis_pivot_entry output.reduction.basis output.reduction.reduced output.distinct lead,
      ← mul_assoc, mul_inv_cancel₀ lead.1, one_mul]

/-- Conjugating the actual boundary by the adapted basis gives the paired matrix.

Math Workspace anchor: h-262117ea2e13ccdd -/
theorem adapted_boundary_apply (x : Fin n → K) :
    output.adapted.symm (C.boundary *ᵥ output.adapted x) = output.pairedMatrix *ᵥ x := by
  have h : output.adapted (output.pairedMatrix *ᵥ x) = C.boundary *ᵥ output.adapted x := by
    rw [output.adapted_apply, output.adapted_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      output.adapted_mul_paired, boundary_adapted_matrix output.reduction output.reduced C.square_zero]
  rw [← h, output.adapted.symm_apply_apply]

private theorem pairedMatrix_at_pivot (x : Fin n → K) {i j : Fin n}
    (lead : LeadingAt (fun r => output.reduction.reduced r j) i) :
    (output.pairedMatrix *ᵥ x) i = output.reduction.reduced i j * x j := by
  classical
  change (∑ l, output.pairedMatrix i l * x l) = _
  rw [Finset.sum_eq_single j]
  · simp [pairedMatrix, lead]
  · intro l _ hl
    have excl : ¬LeadingAt (fun r => output.reduction.reduced r l) i :=
      fun hp => hl (output.distinct hp lead)
    simp [pairedMatrix, excl]
  · simp

/-- Read the coordinates still alive in the current filtration level. -/
def projectActive (k t : ℕ) : C.cycles k t →ₗ[K] Slice K (output.birth k) (output.death k) t :=
  (restrict_alive (output.birth k) (output.death k) t).comp (output.cycleCoordinates k t).toLinearMap

theorem projectActive_apply (k t : ℕ) (z : C.cycles k t)
    (i : {i // alive (output.birth k) (output.death k) t i}) :
    output.projectActive k t z i = (output.adapted.symm z.val) i.val.val :=
  rfl

theorem projectActive_surjective (k t : ℕ) : Function.Surjective (output.projectActive k t) :=
  (restrict_alive_surjective (output.birth k) (output.death k) t).comp (output.cycleCoordinates k t).surjective

private theorem boundary_projectActive_zero (k t : ℕ) (w : C.chains (k + 1) t) :
    output.projectActive k t (C.incoming k t w) = 0 := by
  classical
  let x := output.adapted.symm w.val
  have input : output.adapted x ∈ C.chains (k + 1) t := by
    rw [output.adapted.apply_symm_apply]
    exact w.property
  obtain ⟨_, grade⟩ := (output.adapted_mem_chains_iff (k + 1) t x).1 input
  have coord : output.adapted.symm (C.boundary *ᵥ w.val) = output.pairedMatrix *ᵥ x := by
    rw [← output.adapted.apply_symm_apply w.val]
    simpa only [output.adapted.symm_apply_apply] using output.adapted_boundary_apply x
  funext i
  rw [output.projectActive_apply]
  change output.adapted.symm (C.boundary *ᵥ w.val) i.val.val = 0
  rw [coord]
  change (∑ j, output.pairedMatrix i.val.val j * x j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : LeadingAt (fun r => output.reduction.reduced r j) i.val.val
  · have late : t < C.grade j := by
      have ha : (t : WithTop ℕ) < deathGrade output.reduction.reduced C.grade i.val.val := i.2.2
      rw [deathGrade_of_leading output.reduced C.grade hj] at ha
      exact_mod_cast ha
    rw [grade j late, mul_zero]
  · simp [pairedMatrix, hj]

/-- A filtered cycle with zero active coordinates is an actual filtered boundary. -/
private theorem exists_incoming_of_projectActive_zero (k t : ℕ) (z : C.cycles k t)
    (zero : output.projectActive k t z = 0) : z ∈ (C.incoming k t).range := by
  classical
  let x := output.adapted.symm z.val
  have input : output.adapted x ∈ C.cycles k t := by
    rw [output.adapted.apply_symm_apply]
    exact z.property
  have support := (output.adapted_mem_cycles_iff k t x).1 input
  let w (j : Fin n) : K :=
    if h : ∃ i, LeadingAt (fun r => output.reduction.reduced r j) i then
      if C.degree j = k + 1 ∧ C.grade j ≤ t then
        let i := Classical.choose h
        x i / output.reduction.reduced i j
      else 0
    else 0
  have w_support (j : Fin n) (h : ¬(C.degree j = k + 1 ∧ C.grade j ≤ t)) : w j = 0 := by
    simp [w, h]
  have valid : w ∈ C.chains (k + 1) t :=
    ⟨fun j hj => w_support j (fun h => hj h.1),
      fun j hj => w_support j (fun h => (not_le_of_gt hj) h.2)⟩
  have coord : output.pairedMatrix *ᵥ w = x := by
    funext i
    by_cases matched : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i ∧
        (C.degree j = k + 1 ∧ C.grade j ≤ t)
    · obtain ⟨j, lead, enter⟩ := matched
      have existsPivot : ∃ p, LeadingAt (fun r => output.reduction.reduced r j) p := ⟨i, lead⟩
      have pick : Classical.choose existsPivot = i :=
        leadingAt_unique (Classical.choose_spec existsPivot) lead
      have hj : w j = x i / output.reduction.reduced i j := by
        simp [w, existsPivot, enter, pick]
      rw [output.pairedMatrix_at_pivot w lead, hj, mul_div_cancel₀ _ lead.1]
    · have zero_x : x i = 0 := by
        by_contra nz
        have birthData : (fun r => output.reduction.reduced r i) = 0 ∧
            C.degree i = k ∧ C.grade i ≤ t := by
          by_contra h
          exact nz (support i h)
        let birthIndex : output.Births k := ⟨i, birthData.1, birthData.2.1⟩
        have late : (t : WithTop ℕ) < output.death k birthIndex := by
          apply lt_of_not_ge
          intro die
          obtain ⟨j, lead, enter⟩ := (deathGrade_le_iff output.reduced C.grade i t).1 die
          have hd : C.degree j = k + 1 := (output.reduction.reduced_degree i j lead.1).trans
            (congrArg (· + 1) birthData.2.1)
          exact matched ⟨j, lead, hd, enter⟩
        exact nz (congrFun zero ⟨birthIndex, birthData.2.2, late⟩)
      rw [zero_x]
      change (∑ j, output.pairedMatrix i j * w j) = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases lead : LeadingAt (fun r => output.reduction.reduced r j) i
      · rw [w_support j (fun h => matched ⟨j, lead, h⟩), mul_zero]
      · simp [pairedMatrix, lead]
  refine ⟨⟨output.adapted w, (output.adapted_mem_chains_iff (k + 1) t w).2 valid⟩, ?_⟩
  apply Subtype.ext
  change C.boundary *ᵥ output.adapted w = z.val
  apply output.adapted.symm.injective
  rw [output.adapted_boundary_apply]
  exact coord

/-- The kernel of active-coordinate restriction is the true boundary image.

Math Workspace anchor: h-9ff9aa5f5e8c673c -/
theorem range_incoming (k t : ℕ) : (C.incoming k t).range = (output.projectActive k t).ker := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact output.boundary_projectActive_zero k t w
  · intro hz
    exact output.exists_incoming_of_projectActive_zero k t z hz

/-- Actual filtered homology is isomorphic to the active interval slice.

Math Workspace anchor: h-9ff9aa5f5e8c673c -/
def homologyIntervalEquiv (k t : ℕ) : C.Homology k t ≃ₗ[K] Slice K (output.birth k) (output.death k) t :=
  (Submodule.quotEquivOfEq _ _ (output.range_incoming k t)).trans
    ((output.projectActive k t).quotKerEquivOfSurjective (output.projectActive_surjective k t))

@[simp] theorem homologyIntervalEquiv_mk (k t : ℕ) (z : C.cycles k t) :
    output.homologyIntervalEquiv k t (Submodule.Quotient.mk z) = output.projectActive k t z := by
  simp [homologyIntervalEquiv]

private theorem active_coordinates_natural (k : ℕ) (r s : ℕ) (ordered : r ≤ s) (z : C.cycles k r) :
    output.projectActive k s (C.cycleTransition k r s ordered z) =
      transition (output.birth k) (output.death k) r s (output.projectActive k r z) := by
  classical
  funext i
  rw [output.projectActive_apply]
  change output.adapted.symm z.val i.val.val =
    transition (output.birth k) (output.death k) r s (output.projectActive k r z) i
  by_cases hb : output.birth k i.val ≤ r
  · have order_cast : (r : WithTop ℕ) ≤ (s : WithTop ℕ) := by exact_mod_cast ordered
    have alive_r : alive (output.birth k) (output.death k) r i.val := ⟨hb, order_cast.trans_lt i.2.2⟩
    simp [transition, alive_r, output.projectActive_apply]
  · have hz : output.adapted (output.adapted.symm z.val) ∈ C.cycles k r := by
      rw [output.adapted.apply_symm_apply]
      exact z.property
    have coordinate := (output.adapted_mem_cycles_iff k r _).1 hz i.val.val (fun h => hb h.2.2)
    have not_alive : ¬alive (output.birth k) (output.death k) r i.val := fun h => hb h.1
    simp [transition, not_alive, coordinate]

/-- A birth row with no pivot partner persists through all later thresholds.

Math Workspace anchor: h-262117ea2e13ccdd -/
theorem unpaired_birth_persists (k t : ℕ) (i : output.Births k)
    (unpaired : ¬∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val) :
    alive (output.birth k) (output.death k) t i ↔ output.birth k i ≤ t := by
  unfold alive death
  rw [(deathGrade_eq_top_iff output.reduction.reduced C.grade i.val).2 unpaired]
  simp

/-- Actual pairs entering in the same grade never contribute to homology.

Math Workspace anchor: h-262117ea2e13ccdd -/
theorem same_grade_pair_absent (k t : ℕ) {i : output.Births k} {j : Fin n}
    (lead : LeadingAt (fun r => output.reduction.reduced r j) i.val) (same : C.grade i.val = C.grade j) :
    ¬alive (output.birth k) (output.death k) t i := by
  apply equal_endpoints_never_alive
  change deathGrade output.reduction.reduced C.grade i.val = (C.grade i.val : WithTop ℕ)
  rw [deathGrade_of_leading output.reduced C.grade lead, same]

/-- The isomorphisms intertwine the maps of the homology persistence module
with the identity-or-zero maps of the interval slices.

Math Workspace anchor: h-3064d15447cfb348 -/
theorem homologyInterval_natural (k : ℕ) (r s : ℕ) (ordered : r ≤ s)
    (h : C.Homology k r) :
    output.homologyIntervalEquiv k s (C.homologyTransition k r s ordered h) =
      transition (output.birth k) (output.death k) r s (output.homologyIntervalEquiv k r h) := by
  refine Submodule.Quotient.induction_on _ h fun z => ?_
  rw [C.homologyTransition_mk, output.homologyIntervalEquiv_mk, output.homologyIntervalEquiv_mk]
  exact output.active_coordinates_natural k r s ordered z

end

end MathLibrary.Topology.Persistence.BoundaryIntervals.FilteredBoundary.Reduction
