import MathLibrary.Topology.PersistenceStability.RipsFixedBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The ordinary zero-dimensional Rips barcode of two points

The two vertex columns vanish. In the order vertex 0, vertex 1, edge, the
oriented edge column is (-1, 1, 0), so the original boundary is already reduced.
-/

namespace MathLibrary.Topology.Persistence.Stability

open Matrix BoundaryIntervals PersistenceStability RipsStages SimplicialPrism

universe u

noncomputable section

/-- The distance function on two points with the given off-diagonal distance.

Math Workspace anchor: h-444c2634b7197ad4 -/
def twoPointDist (a : ℝ) (i j : Fin 2) : ℝ := if i = j then 0 else a

/-- The two explicit intervals, indexed with the infinite interval first.

Math Workspace anchor: h-444c2634b7197ad4 -/
def twoPointBarcode (a : ℝ) (ha : 0 < a) : Fin 2 → Interval :=
  ![⟨0, ⊤, WithTop.coe_lt_top 0⟩, ⟨0, (a : WithTop ℝ), WithTop.coe_lt_coe.mpr ha⟩]

private def vertex_face {V : Type u} [LinearOrder V] (v : V) : FaceLabel V :=
  ⟨[v], by simp⟩

private def edge_face {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) : FaceLabel V :=
  ⟨[e 0, e 1], by
    have order : e 0 < e 1 := e.strictMono (by decide)
    simp [order]⟩

private def face_at {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) : Fin 3 → FaceLabel V :=
  ![vertex_face (e 0), vertex_face (e 1), edge_face e]

private theorem image_zero_ne_one {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) :
    e 0 ≠ e 1 :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)

private theorem face_at_injective {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) :
    Function.Injective (face_at e) := by
  intro i j h
  have words := congrArg Subtype.val h
  have different := image_zero_ne_one e
  fin_cases i <;> fin_cases j <;>
    first | rfl | simp_all [face_at, vertex_face, edge_face, Ne.symm different]

private theorem face_at_surjective {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) :
    Function.Surjective (face_at e) := by
  intro face
  have different := image_zero_ne_one e
  by_cases h0 : e 0 ∈ face.vertices
  · by_cases h1 : e 1 ∈ face.vertices
    · use 2
      apply FaceLabel.vertices_injective
      ext v
      obtain ⟨i, rfl⟩ := e.surjective v
      fin_cases i <;> simp_all [face_at, edge_face, FaceLabel.vertices]
    · use 0
      apply FaceLabel.vertices_injective
      ext v
      obtain ⟨i, rfl⟩ := e.surjective v
      fin_cases i <;> simp_all [face_at, vertex_face, FaceLabel.vertices, Ne.symm different]
  · by_cases h1 : e 1 ∈ face.vertices
    · use 1
      apply FaceLabel.vertices_injective
      ext v
      obtain ⟨i, rfl⟩ := e.surjective v
      fin_cases i <;> simp_all [face_at, vertex_face, FaceLabel.vertices]
    · obtain ⟨v, hv⟩ := face.vertices_nonempty
      obtain ⟨i, rfl⟩ := e.surjective v
      fin_cases i <;> contradiction

private def face_equiv {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) : Fin 3 ≃ FaceLabel V :=
  Equiv.ofBijective (face_at e) ⟨face_at_injective e, face_at_surjective e⟩

private def model_degree (i : Fin 3) : ℕ := if i = 2 then 1 else 0

private def model_grade (a : ℝ) (i : Fin 3) : ℝ := if i = 2 then a else 0

private theorem model_degree_eq {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) (i : Fin 3) :
    model_degree i = (face_equiv e i).degree := by
  fin_cases i <;> rfl

private theorem model_grade_monotone (a : ℝ) (ha : 0 < a) : Monotone (model_grade a) := by
  intro i j h
  by_cases hj : j = 2
  · by_cases hi : i = 2 <;> simp [model_grade, hi, hj, ha.le]
  · have hi : i ≠ 2 := by
      intro eq
      subst i
      exact hj (Fin.ext (by omega))
    simp [model_grade, hi, hj]

private theorem vertex_threshold {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V)
    (a : ℝ) (v : V) :
    FaceLabel.threshold (Rips.pullback (twoPointDist a) e.symm) (vertex_face v) = 0 := by
  let d := Rips.pullback (twoPointDist a) e.symm
  apply le_antisymm
  · apply (FaceLabel.threshold_le_iff d (vertex_face v) 0).mpr
    intro x hx y hy
    have hx' : x = v := by simpa [FaceLabel.vertices, vertex_face] using hx
    have hy' : y = v := by simpa [FaceLabel.vertices, vertex_face] using hy
    simp [d, Rips.pullback, twoPointDist, hx', hy']
  · have hv : v ∈ (vertex_face v).vertices := by simp [FaceLabel.vertices, vertex_face]
    have point := (FaceLabel.threshold_le_iff d (vertex_face v) _).mp le_rfl v hv v hv
    simpa [d, Rips.pullback, twoPointDist] using point

private theorem edge_threshold {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V)
    (a : ℝ) (ha : 0 < a) :
    FaceLabel.threshold (Rips.pullback (twoPointDist a) e.symm) (edge_face e) = a := by
  let d := Rips.pullback (twoPointDist a) e.symm
  apply le_antisymm
  · apply (FaceLabel.threshold_le_iff d (edge_face e) a).mpr
    intro x _ y _
    by_cases equal : e.symm x = e.symm y
    · simp [d, Rips.pullback, twoPointDist, equal, ha.le]
    · simp [d, Rips.pullback, twoPointDist, equal]
  · have h0 : e 0 ∈ (edge_face e).vertices := by simp [FaceLabel.vertices, edge_face]
    have h1 : e 1 ∈ (edge_face e).vertices := by simp [FaceLabel.vertices, edge_face]
    have pair := (FaceLabel.threshold_le_iff d (edge_face e) _).mp le_rfl (e 0) h0 (e 1) h1
    simpa [d, Rips.pullback, twoPointDist] using pair

private theorem model_grade_eq {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V)
    (a : ℝ) (ha : 0 < a) (i : Fin 3) :
    model_grade a i = FaceLabel.threshold (Rips.pullback (twoPointDist a) e.symm) (face_equiv e i) := by
  fin_cases i
  · exact (vertex_threshold e a (e 0)).symm
  · exact (vertex_threshold e a (e 1)).symm
  · exact (edge_threshold e a ha).symm

private theorem boundary_vertex {V : Type u} [LinearOrder V] (v : V) :
    totalBoundary (FreeAbelianGroup.of (vertex_face v)) = 0 := by
  rw [totalBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, totalInclude_of]
  change totalRead (boundary (word [v])) = 0
  simp [boundaryOn, totalRead, word]

private theorem boundary_edge {V : Type u} [LinearOrder V] (e : Fin 2 ≃o V) :
    totalBoundary (FreeAbelianGroup.of (edge_face e)) =
      FreeAbelianGroup.of (vertex_face (e 1)) - FreeAbelianGroup.of (vertex_face (e 0)) := by
  rw [totalBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, totalInclude_of]
  change totalRead (boundary (word [e 0, e 1])) = _
  have terms : boundaryOn [e 0, e 1] = word [e 1] - word [e 0] := by simp [boundaryOn]
  rw [boundary_word, terms, map_sub]
  exact congrArg₂ (· - ·) (totalRead_of (vertex_face (e 1))) (totalRead_of (vertex_face (e 0)))

/-- The actual signed edge matrix in the order of the two vertices followed by the edge. -/
private theorem field_matrix_in_face_order {V : Type u} [LinearOrder V] [Fintype V]
    (e : Fin 2 ≃o V) (F : Type u) [Field F] (i j : Fin 3) :
    totalFieldMatrix F (face_equiv e i) (face_equiv e j) = same_grade_edge_boundary F i j := by
  change ((totalIntegralMatrix (face_equiv e i) (face_equiv e j) : ℤ) : F) = _
  rw [totalIntegralMatrix_entry]
  fin_cases j
  · change (((totalCoefficient (face_equiv e i))
        (totalBoundary (FreeAbelianGroup.of (vertex_face (e 0)))) : ℤ) : F) = _
    rw [boundary_vertex, map_zero, Int.cast_zero]
    exact (congrFun (same_grade_edge_pivots (K := F)).1 i).symm
  · change (((totalCoefficient (face_equiv e i))
        (totalBoundary (FreeAbelianGroup.of (vertex_face (e 1)))) : ℤ) : F) = _
    rw [boundary_vertex, map_zero, Int.cast_zero]
    exact (congrFun (same_grade_edge_pivots (K := F)).2.1 i).symm
  · change (((totalCoefficient (face_equiv e i))
        (totalBoundary (FreeAbelianGroup.of (edge_face e))) : ℤ) : F) = _
    rw [boundary_edge, map_sub]
    change ((totalCoefficient (face_equiv e i) (FreeAbelianGroup.of (face_equiv e 1)) -
      totalCoefficient (face_equiv e i) (FreeAbelianGroup.of (face_equiv e 0)) : ℤ) : F) =
      same_grade_edge_boundary F i 2
    fin_cases i <;> simp [totalCoefficient, (face_equiv e).injective.eq_iff, same_grade_edge_boundary]

private def model_boundary (F : Type u) [Field F] : FilteredBoundary F 3 where
  boundary := same_grade_edge_boundary F
  degree := model_degree
  grade := fun _ => 0
  square_zero := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, same_grade_edge_boundary]
  boundary_degree := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [same_grade_edge_boundary, model_degree]
  boundary_upper := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [same_grade_edge_boundary]
  monotone_grade := fun _ _ _ => le_rfl

private theorem lead_in_edge_column {F : Type u} [Field F] {j p : Fin 3}
    (leading : LeadingAt (fun r => same_grade_edge_boundary F r j) p) : j = 2 := by
  fin_cases j
  · exact (leading.1 (congrFun (same_grade_edge_pivots (K := F)).1 p)).elim
  · exact (leading.1 (congrFun (same_grade_edge_pivots (K := F)).2.1 p)).elim
  · rfl

private def model_reduction (F : Type u) [Field F] : (model_boundary F).Reduction where
  reduction :=
    { basis := 1
      reduced := same_grade_edge_boundary F
      formula := (mul_one _).symm
      diag := fun i => Matrix.one_apply_eq i
      upper := fun _ _ h => Matrix.one_apply_ne (ne_of_gt h)
      basis_degree := fun i j h => by
        by_contra unequal
        exact h (Matrix.one_apply_ne (fun eq => unequal (congrArg model_degree eq)))
      reduced_degree := (model_boundary F).boundary_degree
      lastColumn := 0
      history := ColumnReductionTrace.start }
  reduced := by
    intro _ _ _ _ _ first second
    exact (lead_in_edge_column first).trans (lead_in_edge_column second).symm

private def model_birth (F : Type u) [Field F] (i : Fin 2) : (model_reduction F).Births 0 :=
  ⟨i.castSucc, by
    fin_cases i
    · exact ⟨(same_grade_edge_pivots (K := F)).1, rfl⟩
    · exact ⟨(same_grade_edge_pivots (K := F)).2.1, rfl⟩⟩

private theorem model_birth_value (F : Type u) [Field F] (a : ℝ) (i : Fin 2) :
    realBirth (model_reduction F) (model_grade a) 0 (model_birth F i) = 0 := by
  fin_cases i <;> rfl

private theorem model_death_zero (F : Type u) [Field F] (a : ℝ) :
    realDeath (model_reduction F) (model_grade a) 0 (model_birth F 0) = ⊤ := by
  classical
  have no_pivot : ¬ ∃ j : Fin 3, LeadingAt (fun r => same_grade_edge_boundary F r j) 0 :=
    fun ⟨j, leading⟩ => same_grade_first_vertex_unpaired j leading
  exact dif_neg no_pivot

private theorem model_death_one (F : Type u) [Field F] (a : ℝ) :
    realDeath (model_reduction F) (model_grade a) 0 (model_birth F 1) = (a : WithTop ℝ) := by
  classical
  have pivot : ∃ j : Fin 3, LeadingAt (fun r => same_grade_edge_boundary F r j) 1 :=
    ⟨2, (same_grade_edge_pivots (K := F)).2.2⟩
  have edge := lead_in_edge_column (Classical.choose_spec pivot)
  change (if h : ∃ j : Fin 3, LeadingAt (fun r => same_grade_edge_boundary F r j) 1 then
    (model_grade a (Classical.choose h) : WithTop ℝ) else ⊤) = (a : WithTop ℝ)
  simp only [dif_pos pivot, edge, model_grade, if_true]

private abbrev ModelLabels (F : Type u) [Field F] (a : ℝ) :=
  NonemptyLabels (realBirth (model_reduction F) (model_grade a) 0)
    (realDeath (model_reduction F) (model_grade a) 0)

private def model_label (F : Type u) [Field F] (a : ℝ) (ha : 0 < a) (i : Fin 2) :
    ModelLabels F a :=
  ⟨model_birth F i, by
    rw [model_birth_value]
    fin_cases i
    · change ((0 : ℝ) : WithTop ℝ) < realDeath (model_reduction F) (model_grade a) 0 (model_birth F 0)
      rw [model_death_zero]
      exact WithTop.coe_lt_top 0
    · change ((0 : ℝ) : WithTop ℝ) < realDeath (model_reduction F) (model_grade a) 0 (model_birth F 1)
      rw [model_death_one]
      exact WithTop.coe_lt_coe.mpr ha⟩

private def model_label_equiv (F : Type u) [Field F] (a : ℝ) (ha : 0 < a) :
    Fin 2 ≃ ModelLabels F a :=
  Equiv.ofBijective (model_label F a ha) ⟨by
    intro i j h
    exact Fin.castSucc_injective _ (congrArg (fun x => x.val.val) h),
  by
    intro i
    have degree_zero : model_degree i.val.val = 0 := i.val.property.2
    have index_ne_edge : i.val.val ≠ 2 := by
      intro h
      simp [model_degree, h] at degree_zero
    have index_lt : i.val.val.val < 2 := by
      have different : i.val.val.val ≠ 2 := fun h => index_ne_edge (Fin.ext h)
      omega
    refine ⟨⟨i.val.val.val, index_lt⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Fin.ext rfl))⟩

private theorem interval_eq_of_endpoints {left right : Interval}
    (birth : left.birth = right.birth) (death : left.death = right.death) : left = right := by
  cases left
  cases right
  cases birth
  cases death
  rfl

private theorem model_interval_eq (F : Type u) [Field F] (a : ℝ) (ha : 0 < a) (i : Fin 2) :
    realBarcode (model_reduction F) (model_grade a) 0 (model_label_equiv F a ha i) =
      twoPointBarcode a ha i := by
  fin_cases i
  · exact interval_eq_of_endpoints (model_birth_value F a 0) (model_death_zero F a)
  · exact interval_eq_of_endpoints (model_birth_value F a 1) (model_death_one F a)

private theorem model_matching_zero (F : Type u) [Field F] (a : ℝ) (ha : 0 < a) :
    HasMatching (realBarcode (model_reduction F) (model_grade a) 0) (twoPointBarcode a ha) 0 := by
  let labels := model_label_equiv F a ha
  let matching : PartialMatching (ModelLabels F a) (Fin 2) :=
    { pairs := fun i j => i = labels j
      left_unique := by
        intro _ _ _ h1 h2
        exact h1.trans h2.symm
      right_unique := by
        intro _ _ _ h1 h2
        exact labels.injective (h1.symm.trans h2) }
  refine ⟨matching, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j paired
    change i = labels j at paired
    subst i
    rw [model_interval_eq]
    cases death : (twoPointBarcode a ha j).death using WithTop.recTopCoe <;>
      simp [Interval.pairCost, death]
  · intro i absent
    exact (absent ⟨labels.symm i, (labels.apply_symm_apply i).symm⟩).elim
  · intro j absent
    exact (absent ⟨labels j, rfl⟩).elim

private theorem reindexed_reductions_match {F : Type u} [Field F] {n m : ℕ}
    {C : FilteredBoundary F n} {D : FilteredBoundary F m} {f : Fin n → ℝ} {g : Fin m → ℝ}
    (source : Fin m ≃ Fin n) (degree : ∀ i, D.degree i = C.degree (source i))
    (boundary : ∀ i j, D.boundary i j = C.boundary (source i) (source j))
    (grade : ∀ i, g i = f (source i)) (hf : Monotone f) (hg : Monotone g)
    (left : C.Reduction) (right : D.Reduction) (k : ℕ) :
    HasMatching (realBarcode left f k) (realBarcode right g k) 0 := by
  have size : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr source
  subst m
  exact (CoordinateChange.mk source degree boundary grade).reduction_hasMatching_zero hf hg left right k

/-- A relabeling into the coefficient field's universe gives the same explicit two-point barcode.

Math Workspace anchor: h-444c2634b7197ad4 -/
theorem relabeled_twoPoint_rips_barcode_matching_zero {V F : Type u} [LinearOrder V] [Fintype V]
    [Field F] (e : Fin 2 ≃o V) (a : ℝ) (ha : 0 < a)
    (output : (ripsFilteredBoundary (Rips.pullback (twoPointDist a) e.symm) F).Reduction) :
    HasMatching (rips_barcode output 0) (twoPointBarcode a ha) 0 := by
  let d := Rips.pullback (twoPointDist a) e.symm
  let P := rips_fixed_boundary V F
  let grade := FaceLabel.threshold d
  let valid := rips_threshold_admissible d F
  let basis := P.basisAt grade valid
  let source := (face_equiv e).trans basis.enumerate.symm
  have first := rips_barcode_hasMatching_zero d F output 0
  have second : HasMatching (P.barcode grade valid 0)
      (realBarcode (model_reduction F) (model_grade a) 0) 0 := by
    apply reindexed_reductions_match source _ _ _ (P.basisAt_monotone grade valid)
      (model_grade_monotone a ha)
    · intro i
      change model_degree i = (basis.enumerate (basis.enumerate.symm (face_equiv e i))).degree
      rw [Equiv.apply_symm_apply]
      exact model_degree_eq e i
    · intro i j
      change same_grade_edge_boundary F i j =
        totalFieldMatrix F (basis.enumerate (basis.enumerate.symm (face_equiv e i)))
          (basis.enumerate (basis.enumerate.symm (face_equiv e j)))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (field_matrix_in_face_order e F i j).symm
    · intro i
      change model_grade a i = grade (basis.enumerate (basis.enumerate.symm (face_equiv e i)))
      rw [Equiv.apply_symm_apply]
      exact model_grade_eq e a ha i
  simpa only [zero_add] using (first.trans second).trans (model_matching_zero F a ha)

/-- Every actual legal Rips reduction of two points at positive distance has one
ordinary H0 interval [0, infinity) and one interval [0, a).

Math Workspace anchor: h-444c2634b7197ad4 -/
theorem twoPoint_rips_barcode_matching_zero {F : Type} [Field F] (a : ℝ) (ha : 0 < a)
    (output : (ripsFilteredBoundary (twoPointDist a) F).Reduction) :
    HasMatching (rips_barcode output 0) (twoPointBarcode a ha) 0 :=
  relabeled_twoPoint_rips_barcode_matching_zero (OrderIso.refl (Fin 2)) a ha output

end

end MathLibrary.Topology.Persistence.Stability
