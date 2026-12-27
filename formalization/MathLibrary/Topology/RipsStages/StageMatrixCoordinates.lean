import MathLibrary.Topology.RipsStages.FilteredFaceMatrix
import MathLibrary.Topology.RipsStages.StageToTotal

/-!
# Face labels and chain coordinates at a finite Rips stage
-/

open CategoryTheory

namespace MathLibrary.Topology.RipsStages

open SimplicialPrism Persistence.BoundaryIntervals

universe u

variable {V : Type u} [LinearOrder V] [Fintype V]
variable (d : V → V → ℝ)

noncomputable section

/-- A coordinate belongs to the required degree and has already entered the stage. -/
def allowedFace (k : ℕ) (t : Fin (critical_levels d).card) (i : FaceIndex V) : Prop :=
  (enumerateFaces d i).degree = k ∧ (enumerateFaces d i).grade d ≤ t

/-- The actual stage basis words are exactly the entered indices of the given degree. -/
def stageWordsEquiv (k : ℕ) (t : Fin (critical_levels d).card) :
    OrderedFaceWord (finite_stages d t) (k + 1) ≃ {i : FaceIndex V // allowedFace d k t i} where
  toFun w := by
    let label := stageFaceLabel (finite_stages d t) k w
    have deg : label.degree = k :=
      Nat.add_right_cancel (label.length_eq_degree_add_one.symm.trans w.property.1)
    have grade := (FaceLabel.mem_finite_stage_iff_grade_le d label t).1
      (w.property.2.2.resolve_left label.property.1)
    exact ⟨(enumerateFaces d).symm label, by simpa [allowedFace] using And.intro deg grade⟩
  invFun i := by
    let label := enumerateFaces d i.val
    exact ⟨label.val, label.length_eq_degree_add_one.trans (congrArg (· + 1) i.property.1),
      label.property.2, Or.inr ((FaceLabel.mem_finite_stage_iff_grade_le d label t).2 i.property.2)⟩
  left_inv w := by
    apply Subtype.ext
    change ((enumerateFaces d) ((enumerateFaces d).symm (stageFaceLabel (finite_stages d t) k w))).val = w.val
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv i := by
    apply Subtype.ext
    change (enumerateFaces d).symm ((enumerateFaces d) i.val) = i.val
    exact (enumerateFaces d).symm_apply_apply i.val

theorem stageWordsEquiv_apply (k : ℕ) (t : Fin (critical_levels d).card)
    (w : OrderedFaceWord (finite_stages d t) (k + 1)) :
    (stageWordsEquiv d k t w).val = (enumerateFaces d).symm (stageFaceLabel (finite_stages d t) k w) :=
  rfl

private theorem mem_matrix_chains_iff (F : Type u) [Field F] (k : ℕ)
    (t : Fin (critical_levels d).card) (x : FaceIndex V → F) :
    x ∈ (ripsFilteredBoundary d F).chains k t.val ↔
      ∀ i, ¬allowedFace d k t i → x i = 0 := by
  change ((∀ i, (enumerateFaces d i).degree ≠ k → x i = 0) ∧
      (∀ i, t.val < ((enumerateFaces d i).grade d).val → x i = 0)) ↔
      ∀ i, ¬allowedFace d k t i → x i = 0
  constructor
  · rintro ⟨deg, grade⟩ i absent
    by_cases same : (enumerateFaces d i).degree = k
    · exact grade i (lt_of_not_ge (fun entered => absent ⟨same, entered⟩))
    · exact deg i same
  · intro support
    exact ⟨fun i hi => support i (fun h => hi h.1),
      fun i hi => support i (fun h => (not_le_of_gt hi) h.2)⟩

private def fillCoordinates (F : Type u) [Field F] (k : ℕ)
    (t : Fin (critical_levels d).card) (v : {i : FaceIndex V // allowedFace d k t i} → F)
    (i : FaceIndex V) : F := by
  classical
  exact if h : allowedFace d k t i then v ⟨i, h⟩ else 0

/-- Filling zero in the absent coordinates gives the filtered matrix chain subspace. -/
def enteredCoordinatesEquiv (F : Type u) [Field F] (k : ℕ)
    (t : Fin (critical_levels d).card) :
    ({i : FaceIndex V // allowedFace d k t i} → F) ≃ₗ[F] (ripsFilteredBoundary d F).chains k t.val where
  toFun v := ⟨fillCoordinates d F k t v, (mem_matrix_chains_iff d F k t _).2 (by
    classical
    intro i h
    simp [fillCoordinates, h])⟩
  invFun x i := x.val i.val
  left_inv v := by
    classical
    funext i
    change fillCoordinates d F k t v i.val = v i
    simp [fillCoordinates, i.property]
  right_inv x := by
    classical
    apply Subtype.ext
    funext i
    change fillCoordinates d F k t (fun j => x.val j.val) i = x.val i
    by_cases h : allowedFace d k t i
    · simp [fillCoordinates, h]
    · simp [fillCoordinates, h, (mem_matrix_chains_iff d F k t x.val).1 x.property i h]
  map_add' v w := by
    classical
    apply Subtype.ext
    funext i
    change fillCoordinates d F k t (v + w) i =
      fillCoordinates d F k t v i + fillCoordinates d F k t w i
    by_cases h : allowedFace d k t i <;> simp [fillCoordinates, h]
  map_smul' a v := by
    classical
    apply Subtype.ext
    funext i
    change fillCoordinates d F k t (a • v) i = a • fillCoordinates d F k t v i
    by_cases h : allowedFace d k t i <;> simp [fillCoordinates, h]

/-- Express the actual field-valued stage chains on the corresponding coordinates of the single
total filtered boundary matrix.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
def stageMatrixEquiv (F : Type u) [Field F] (k : ℕ) (t : Fin (critical_levels d).card) :
    (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orderedComplex (finite_stages d t))).X k ≃ₗ[F] (ripsFilteredBoundary d F).chains k t.val :=
  (ordinaryOrderedFaceFieldBasis (finite_stages d t) k F).equivFun.trans
    ((LinearEquiv.funCongrLeft F F (stageWordsEquiv d k t).symm).trans
      (enteredCoordinatesEquiv d F k t))

/-- On a face basis vector, the actual stage coordinate map places one in exactly
the global index of that face.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
theorem stageMatrixEquiv_basis (F : Type u) [Field F] (k : ℕ) (t : Fin (critical_levels d).card)
    (w : OrderedFaceWord (finite_stages d t) (k + 1)) (i : FaceIndex V) :
    (stageMatrixEquiv d F k t (ordinaryOrderedFaceFieldBasis (finite_stages d t) k F w)).val i =
      if enumerateFaces d i = stageFaceLabel (finite_stages d t) k w then 1 else 0 := by
  classical
  let e := stageWordsEquiv d k t
  have label : (e w).val = (enumerateFaces d).symm (stageFaceLabel (finite_stages d t) k w) :=
    stageWordsEquiv_apply d k t w
  have eq_label : (e w).val = i ↔ enumerateFaces d i = stageFaceLabel (finite_stages d t) k w := by
    rw [label]
    constructor
    · intro h
      rw [← h, Equiv.apply_symm_apply]
    · intro h
      exact (enumerateFaces d).injective (((enumerateFaces d).apply_symm_apply _).trans h.symm)
  change fillCoordinates d F k t
    (fun j => (ordinaryOrderedFaceFieldBasis (finite_stages d t) k F).equivFun
      (ordinaryOrderedFaceFieldBasis (finite_stages d t) k F w) (e.symm j)) i = _
  by_cases enabled : allowedFace d k t i
  · have same_word : w = e.symm ⟨i, enabled⟩ ↔
        enumerateFaces d i = stageFaceLabel (finite_stages d t) k w := by
      constructor
      · intro he
        apply eq_label.mp
        simpa only [e.apply_symm_apply] using congrArg (fun x => (e x).val) he
      · intro he
        apply e.injective
        rw [e.apply_symm_apply]
        exact Subtype.ext (eq_label.mpr he)
    simp only [fillCoordinates, dif_pos enabled, Module.Basis.equivFun_self, same_word]
  · have not_label : enumerateFaces d i ≠ stageFaceLabel (finite_stages d t) k w :=
      fun he => enabled ((eq_label.mpr he) ▸ (e w).property)
    simp [fillCoordinates, enabled, not_label]

end

end MathLibrary.Topology.RipsStages
