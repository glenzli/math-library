import MathLibrary.Topology.RipsStages.TotalBoundary
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Integral persistence of a square filled by two triangles
-/

open Matrix

namespace MathLibrary.Topology.Persistence.IntegralSquare

open RipsStages SimplicialPrism

noncomputable section

/-- The vertices, positively oriented from their increasing vertex order. -/
def square_vertices : Fin 4 → FaceLabel (Fin 4) :=
  ![⟨[0], by decide⟩, ⟨[1], by decide⟩, ⟨[2], by decide⟩, ⟨[3], by decide⟩]

/-- The edges 01, 12, 23, 03, 02 in that order. -/
def square_edges : Fin 5 → FaceLabel (Fin 4) :=
  ![⟨[0, 1], by decide⟩, ⟨[1, 2], by decide⟩, ⟨[2, 3], by decide⟩,
    ⟨[0, 3], by decide⟩, ⟨[0, 2], by decide⟩]

/-- The oriented left and right faces 012 and 023. -/
def square_faces : Fin 2 → FaceLabel (Fin 4) :=
  ![⟨[0, 1, 2], by decide⟩, ⟨[0, 2, 3], by decide⟩]

def square_edge_boundary : Matrix (Fin 4) (Fin 5) ℤ :=
  !![-1,  0,  0, -1, -1;
      1, -1,  0,  0,  0;
      0,  1, -1,  0,  1;
      0,  0,  1,  1,  0]

def square_face_boundary : Matrix (Fin 5) (Fin 2) ℤ :=
  !![ 1,  0;
      1,  0;
      0,  1;
      0, -1;
     -1,  1]

private theorem word_coefficient (i : FaceLabel (Fin 4)) (xs : List (Fin 4)) :
    totalCoefficient i (totalRead (word xs)) = if xs = i.val then 1 else 0 := by
  classical
  unfold totalRead word
  rw [FreeAbelianGroup.lift_apply_of]
  by_cases valid : xs ≠ [] ∧ xs.Pairwise (· < ·)
  · rw [dif_pos valid, totalCoefficient, FreeAbelianGroup.lift_apply_of]
    have same : (⟨xs, valid⟩ : FaceLabel (Fin 4)) = i ↔ xs = i.val := Subtype.ext_iff
    simp only [same]
  · have other : xs ≠ i.val := fun equal => valid (equal.symm ▸ i.property)
    rw [dif_neg valid, map_zero, if_neg other]

private theorem face_coefficient (i j : FaceLabel (Fin 4)) :
    totalIntegralMatrix i j =
      alternating ((faceWords j.val).map (fun xs => if xs = i.val then (1 : ℤ) else 0)) := by
  rw [totalIntegralMatrix_entry, totalBoundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    totalInclude_of, boundary_word, boundaryOn_alternating, ← alternating_map totalRead,
    ← alternating_map (totalCoefficient i)]
  simp only [List.map_map, Function.comp_def, word_coefficient]

/-- Math Workspace anchor: h-0393ba28274d8254 -/
theorem square_edge_boundary_entry (i : Fin 4) (j : Fin 5) :
    square_edge_boundary i j = totalIntegralMatrix (square_vertices i) (square_edges j) := by
  rw [face_coefficient]
  fin_cases i <;> fin_cases j <;>
    norm_num [square_edge_boundary, square_vertices, square_edges, faceWords, alternating, Fin.ext_iff]

/-- Math Workspace anchor: h-0393ba28274d8254 -/
theorem square_face_boundary_entry (i : Fin 5) (j : Fin 2) :
    square_face_boundary i j = totalIntegralMatrix (square_edges i) (square_faces j) := by
  rw [face_coefficient]
  fin_cases i <;> fin_cases j <;>
    norm_num [square_face_boundary, square_edges, square_faces, faceWords, alternating, Fin.ext_iff]

private theorem square_boundary_squared : square_edge_boundary * square_face_boundary = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, square_edge_boundary, square_face_boundary]

def square_edge_grade (i : Fin 5) : ℝ := if i = 4 then 1 else 0
def square_face_grade (j : Fin 2) : ℝ := if j = 0 then 1 else 3

def square_loop : Fin 5 → ℤ := ![1, 1, 1, -1, 0]
def square_left_boundary : Fin 5 → ℤ := ![1, 1, 0, 0, -1]
def square_right_boundary : Fin 5 → ℤ := ![0, 0, 1, -1, 1]

theorem square_triangle_boundaries_add :
    square_left_boundary + square_right_boundary = square_loop := by
  funext i
  fin_cases i <;> norm_num [square_loop, square_left_boundary, square_right_boundary]

private theorem mul_face_boundary (a b : ℤ) :
    square_face_boundary *ᵥ ![a, b] = a • square_left_boundary + b • square_right_boundary := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, square_face_boundary,
      square_left_boundary, square_right_boundary, mul_comm]

/-- Filtered chains are exactly the coordinates supported at the given threshold. -/
def supported {n : ℕ} (grade : Fin n → ℝ) (t : ℝ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {x | ∀ i, t < grade i → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun a x hx i hi => by simp [hx i hi]

private theorem supported_mono {n : ℕ} (grade : Fin n → ℝ) {r s : ℝ} (h : r ≤ s) :
    supported grade r ≤ supported grade s :=
  fun _ hx i hi => hx i (h.trans_lt hi)

theorem square_edge_boundary_filtered (t : ℝ) (x : supported square_edge_grade t) :
    square_edge_boundary *ᵥ (x : Fin 5 → ℤ) ∈ supported (fun _ : Fin 4 => 0) t := by
  intro j before
  have zero : (x : Fin 5 → ℤ) = 0 := by
    funext i
    apply x.property i
    by_cases diagonal : i = 4
    · simpa [square_edge_grade, diagonal] using (before.trans (show (0 : ℝ) < 1 by norm_num))
    · simpa [square_edge_grade, diagonal] using before
  rw [zero, Matrix.mulVec_zero]
  rfl

def square_cycles (t : ℝ) : Submodule ℤ (Fin 5 → ℤ) :=
  supported square_edge_grade t ⊓ square_edge_boundary.mulVecLin.ker

private theorem face_boundary_filtered (t : ℝ) (v : supported square_face_grade t) :
    square_face_boundary *ᵥ (v : Fin 2 → ℤ) ∈ square_cycles t := by
  constructor
  · intro i outside
    by_cases early : t < 1
    · have all_zero : (v : Fin 2 → ℤ) = 0 := by
        funext j
        apply v.property j
        fin_cases j <;> simp [square_face_grade]
        · exact early
        · exact early.trans (show (1 : ℝ) < 3 by norm_num)
      rw [all_zero, Matrix.mulVec_zero]
      rfl
    · have upper : square_edge_grade i ≤ 1 := by
        unfold square_edge_grade
        split <;> norm_num
      exact (early (outside.trans_le upper)).elim
  · change square_edge_boundary *ᵥ (square_face_boundary *ᵥ (v : Fin 2 → ℤ)) = 0
    rw [Matrix.mulVec_mulVec, square_boundary_squared, Matrix.zero_mulVec]

/-- The actual integral boundary from the filtered two-chains into the filtered cycles.

Math Workspace anchor: h-0393ba28274d8254 -/
def square_incoming (t : ℝ) : supported square_face_grade t →ₗ[ℤ] square_cycles t :=
  square_face_boundary.mulVecLin.restrict (fun v hv => face_boundary_filtered t ⟨v, hv⟩)

/-- Math Workspace anchor: h-0393ba28274d8254 -/
abbrev square_h1 (t : ℝ) := square_cycles t ⧸ (square_incoming t).range

private def cycle_inclusion {r s : ℝ} (h : r ≤ s) : square_cycles r →ₗ[ℤ] square_cycles s :=
  Submodule.inclusion (fun _ hx => ⟨supported_mono square_edge_grade h hx.1, hx.2⟩)

/-- Math Workspace anchor: h-0393ba28274d8254 -/
def square_h1_map {r s : ℝ} (h : r ≤ s) : square_h1 r →ₗ[ℤ] square_h1 s :=
  Submodule.mapQ _ _ (cycle_inclusion h) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨v.val, supported_mono square_face_grade h v.property⟩, rfl⟩)

@[simp] theorem square_h1_map_mk {r s : ℝ} (h : r ≤ s) (x : square_cycles r) :
    square_h1_map h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (cycle_inclusion h x) := rfl

/-- Math Workspace anchor: h-0393ba28274d8254 -/
theorem square_cycle_coordinates (t : ℝ) (x : square_cycles t) :
    (x : Fin 5 → ℤ) = x.val 2 • square_loop + (-x.val 4) • square_left_boundary := by
  have h : square_edge_boundary *ᵥ x.val = 0 := x.property.2
  have eq1 : x.val 0 - x.val 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, square_edge_boundary, sub_eq_add_neg] using congrFun h 1
  have eq2 : x.val 1 - x.val 2 + x.val 4 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, square_edge_boundary, sub_eq_add_neg,
      add_assoc] using congrFun h 2
  have eq3 : x.val 2 + x.val 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, square_edge_boundary] using congrFun h 3
  funext i
  fin_cases i <;> simp [square_loop, square_left_boundary] <;> omega

/-- The original perimeter at every threshold at which it is present. -/
def square_loop_at (t : ℝ) (start : 0 ≤ t) : square_cycles t := ⟨square_loop, by
  constructor
  · intro i outside
    by_cases diagonal : i = 4
    · subst i; rfl
    · exact (not_lt_of_ge start (by simpa [square_edge_grade, diagonal] using outside)).elim
  · change square_edge_boundary *ᵥ square_loop = 0
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, square_edge_boundary, square_loop]⟩

private def triangle_chain (t : ℝ) (a b : ℤ) (ha : t < 1 → a = 0) (hb : t < 3 → b = 0) :
    supported square_face_grade t := ⟨![a, b], by
  intro i hi
  fin_cases i
  · exact ha hi
  · exact hb hi⟩

private theorem triangle_chain_boundary (t : ℝ) (a b : ℤ) (ha : t < 1 → a = 0) (hb : t < 3 → b = 0) :
    (square_incoming t (triangle_chain t a b ha hb)).val =
      a • square_left_boundary + b • square_right_boundary :=
  mul_face_boundary a b

private def loop_coordinate (t : ℝ) : square_cycles t →ₗ[ℤ] ℤ :=
  (LinearMap.proj (2 : Fin 5)).comp (square_cycles t).subtype

private theorem face_chain_coordinates (t : ℝ) (v : supported square_face_grade t) :
    (square_incoming t v).val = v.val 0 • square_left_boundary + v.val 1 • square_right_boundary := by
  have coordinates : (v : Fin 2 → ℤ) = ![v.val 0, v.val 1] := by
    funext i
    fin_cases i <;> rfl
  change square_face_boundary *ᵥ (v : Fin 2 → ℤ) = _
  conv_lhs => rw [coordinates]
  exact mul_face_boundary _ _

private def homology_coordinate (t : ℝ) (before_death : t < 3) : square_h1 t →ₗ[ℤ] ℤ :=
  Submodule.liftQ _ (loop_coordinate t) (by
    rintro _ ⟨v, rfl⟩
    change (square_incoming t v).val 2 = 0
    rw [face_chain_coordinates]
    have right_zero : v.val 1 = 0 := v.property 1 before_death
    simp [square_left_boundary, square_right_boundary, right_zero])

private theorem early_cycles_zero (t : ℝ) (before : t < 0) (x : square_cycles t) : x = 0 := by
  apply Subtype.ext
  funext i
  apply x.property.1 i
  by_cases diagonal : i = 4
  · simpa [square_edge_grade, diagonal] using before.trans (show (0 : ℝ) < 1 by norm_num)
  · simpa [square_edge_grade, diagonal] using before

private theorem zero_coordinate_is_boundary (t : ℝ) (x : square_cycles t) (zero : x.val 2 = 0) :
    x ∈ (square_incoming t).range := by
  have left_allowed : t < 1 → -x.val 4 = 0 := fun h => neg_eq_zero.mpr (x.property.1 4 h)
  refine ⟨triangle_chain t (-x.val 4) 0 left_allowed (fun _ => rfl), Subtype.ext ?_⟩
  rw [triangle_chain_boundary, zero_smul, add_zero]
  conv_rhs => rw [square_cycle_coordinates t x, zero, zero_smul, zero_add]

private theorem late_cycles_boundary (t : ℝ) (filled : 3 ≤ t) (x : square_cycles t) :
    x ∈ (square_incoming t).range := by
  have left_allowed : t < 1 → x.val 2 - x.val 4 = 0 := fun h =>
    (not_lt_of_ge ((by norm_num : (1 : ℝ) ≤ 3).trans filled) h).elim
  have right_allowed : t < 3 → x.val 2 = 0 := fun h => (not_lt_of_ge filled h).elim
  refine ⟨triangle_chain t (x.val 2 - x.val 4) (x.val 2) left_allowed right_allowed, Subtype.ext ?_⟩
  rw [triangle_chain_boundary]
  calc
    _ = x.val 2 • (square_left_boundary + square_right_boundary) + (-x.val 4) • square_left_boundary := by
      rw [sub_eq_add_neg, add_smul, smul_add, add_right_comm]
    _ = x.val := by rw [square_triangle_boundaries_add, ← square_cycle_coordinates t x]

/-- Math Workspace anchor: h-0393ba28274d8254 -/
theorem square_h1_outside_zero (t : ℝ) (outside : ¬ (0 ≤ t ∧ t < 3)) (x : square_h1 t) :
    x = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  by_cases early : t < 0
  · rw [early_cycles_zero t early c]
    rfl
  · apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact late_cycles_boundary t (le_of_not_gt (fun ht => outside ⟨le_of_not_gt early, ht⟩)) c

private theorem coordinate_injective (t : ℝ) (before_death : t < 3) :
    Function.Injective (homology_coordinate t before_death) := by
  intro x y equal
  have diff : homology_coordinate t before_death (x - y) = 0 := by
    rw [map_sub, equal, sub_self]
  obtain ⟨c, represented⟩ := Submodule.Quotient.mk_surjective _ (x - y)
  rw [← represented] at diff
  change c.val 2 = 0 at diff
  exact sub_eq_zero.mp (represented.symm.trans
    ((Submodule.Quotient.mk_eq_zero _).mpr (zero_coordinate_is_boundary t c diff)))

private theorem coordinate_of_loop (t : ℝ) (alive : 0 ≤ t ∧ t < 3) (n : ℤ) :
    homology_coordinate t alive.2 (Submodule.Quotient.mk (n • square_loop_at t alive.1)) = n := by
  change n * square_loop 2 = n
  exact mul_one n

private theorem coordinate_natural {r s : ℝ} (h : r ≤ s) (before : s < 3) (x : square_h1 r) :
    homology_coordinate s before (square_h1_map h x) = homology_coordinate r (h.trans_lt before) x := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

abbrev SquareInterval (t : ℝ) := Subtype (fun _ : Unit => 0 ≤ t ∧ t < 3) → ℤ

/-- The interval maps keep the coefficient of the same live label. -/
def square_interval_map (r s : ℝ) : SquareInterval r →ₗ[ℤ] SquareInterval s := by
  classical
  exact
    { toFun := fun v _ => if h : 0 ≤ r ∧ r < 3 then v ⟨(), h⟩ else 0
      map_add' := fun v w => by funext i; split <;> simp
      map_smul' := fun a v => by funext i; split <;> simp }

private def to_square_interval (t : ℝ) : square_h1 t →ₗ[ℤ] SquareInterval t where
  toFun x i := homology_coordinate t i.property.2 x
  map_add' x y := by funext i; exact map_add _ _ _
  map_smul' a x := by funext i; exact map_smul _ _ _

/-- At every real threshold the actual integral H1 is the interval fiber.

Math Workspace anchor: h-0393ba28274d8254 -/
def square_h1_interval (t : ℝ) : square_h1 t ≃ₗ[ℤ] SquareInterval t :=
  LinearEquiv.ofBijective (to_square_interval t) ⟨by
    intro x y equal
    by_cases active : 0 ≤ t ∧ t < 3
    · exact coordinate_injective t active.2 (congrFun equal ⟨(), active⟩)
    · exact (square_h1_outside_zero t active x).trans (square_h1_outside_zero t active y).symm,
    by
      intro v
      by_cases active : 0 ≤ t ∧ t < 3
      · refine ⟨Submodule.Quotient.mk (v ⟨(), active⟩ • square_loop_at t active.1), ?_⟩
        funext i
        have same : i = ⟨(), active⟩ := Subtype.ext (Subsingleton.elim _ _)
        rw [same]
        exact coordinate_of_loop t active _
      · exact ⟨0, funext fun i => (active i.property).elim⟩⟩

/-- The unchanged perimeter represents the unit generator throughout the live interval.

Math Workspace anchor: h-0393ba28274d8254 -/
theorem square_h1_interval_loop (t : ℝ) (active : 0 ≤ t ∧ t < 3) :
    square_h1_interval t (Submodule.Quotient.mk (square_loop_at t active.1)) ⟨(), active⟩ = 1 := by
  change homology_coordinate t active.2 (Submodule.Quotient.mk (square_loop_at t active.1)) = 1
  simpa only [one_smul] using coordinate_of_loop t active 1

/-- Math Workspace anchor: h-0393ba28274d8254 -/
theorem square_h1_loop_class_maps {r s : ℝ} (h : r ≤ s) (start : 0 ≤ r) :
    square_h1_map h (Submodule.Quotient.mk (square_loop_at r start)) =
      Submodule.Quotient.mk (square_loop_at s (start.trans h)) := rfl

/-- Threshold inclusion induces the interval map under the integral isomorphism,
including across the simultaneous grade of the diagonal and its face.

Math Workspace anchor: h-0393ba28274d8254 -/
theorem square_h1_interval_natural {r s : ℝ} (h : r ≤ s) (x : square_h1 r) :
    square_h1_interval s (square_h1_map h x) =
      square_interval_map r s (square_h1_interval r x) := by
  classical
  funext i
  change homology_coordinate s i.property.2 (square_h1_map h x) =
    if active : 0 ≤ r ∧ r < 3 then homology_coordinate r active.2 x else 0
  split
  next active => exact coordinate_natural h i.property.2 x
  next inactive => rw [square_h1_outside_zero r inactive x, map_zero, map_zero]

end

end MathLibrary.Topology.Persistence.IntegralSquare
