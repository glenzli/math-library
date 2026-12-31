import MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTableExamples
import MathLibrary.AffineProjectiveGeometry.ProjectiveTripleIncidence
import Mathlib.Data.Fintype.Fin

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveRankExamples

open Module ProjectivePlaneDuality ProjectiveIncidenceTables ProjectiveIncidenceTableExamples
open ProjectiveTripleIncidence
open scoped Matrix

noncomputable section

attribute [local simp] Matrix.cons_val_two

/-- The standard coordinate space has dimension three. -/
theorem coordinate_dimension : finrank ℝ Coordinates = 3 := by
  norm_num [Coordinates, Module.finrank_pi]

private theorem row_ne_zero {a : Coordinates} (h : a 0 = 1) : a ≠ 0 := by
  intro he
  rw [he] at h
  norm_num at h

/-- The basis used for the displayed columns and its dual for the displayed coefficients. -/
abbrev coordinateBasis : Basis (Fin 3) ℝ Coordinates := Pi.basisFun ℝ (Fin 3)

/-- A row with leading coefficient one always represents a projective line. -/
def representedLine (a : Coordinates) (h : a 0 = 1) : Line Coordinates :=
  coordinateLine a (row_ne_zero h)

private def familyLine (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i, A i 0 = 1) (i : Fin 3) :
    Line Coordinates := representedLine (A i) (h i)

private theorem family_common_mk (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i, A i 0 = 1)
    {v : Coordinates} (hv : v ≠ 0) :
    (∀ i, Incident (Projectivization.mk ℝ v hv) (familyLine A h i)) ↔ v ∈ A.mulVecLin.ker := by
  change (∀ i, Incident (Projectivization.mk ℝ v hv) (coordinateLine (A i) (row_ne_zero (h i)))) ↔
    A *ᵥ v = 0
  simp only [mk_incident_coordinateLine_iff, funext_iff, Matrix.mulVec, Pi.zero_apply]

private theorem family_dual_point (A : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i, A i 0 = 1) (i : Fin 3) :
    dualPoint coordinate_dimension (familyLine A h i) =
      Projectivization.mk ℝ (functionalFromRow (A i)) (functionalFromRow_ne_zero (row_ne_zero (h i))) :=
  (dualPoint_eq_mk_iff _ _ _ _).mpr rfl

private theorem functional_coordinates (a : Coordinates) (i : Fin 3) :
    coordinateBasis.dualBasis.repr (functionalFromRow a) i = a i := by
  rw [Basis.dualBasis_repr, functionalFromRow_apply, Pi.basisFun_apply]
  exact dotProduct_single_one _ _

private theorem dual_family_iff (L : Fin 3 → Line Coordinates) (P : Projectivization ℝ Coordinates) :
    (∀ i, Incident (dualPoint coordinate_dimension (L i)) (dualLine coordinate_dimension P)) ↔
      ∀ i, Incident P (L i) :=
  ⟨fun h i => (incident_dual_iff _ _ _).mpr (h i), fun h i => (incident_dual_iff _ _ _).mp (h i)⟩

private theorem dual_singleton (L : Fin 3 → Line Coordinates) (P : Projectivization ℝ Coordinates)
    (h : ∀ Q, (∀ i, Incident Q (L i)) ↔ Q = P) (K : Line (Dual ℝ Coordinates)) :
    (∀ i, Incident (dualPoint coordinate_dimension (L i)) K) ↔ K = dualLine coordinate_dimension P := by
  obtain ⟨Q, rfl⟩ := (dualLine_bijective coordinate_dimension).surjective K
  rw [dual_family_iff, h, (dualLine_bijective coordinate_dimension).injective.eq_iff]

private theorem point_ne_zero {a : Coordinates} (i : Fin 3) (h : a i ≠ 0) : a ≠ 0 :=
  fun he => h (congrFun he i)

/-- The point `[0:1:0]` on the second coordinate axis. -/
def yAxisPoint : Projectivization ℝ Coordinates :=
  Projectivization.mk ℝ ![0, 1, 0] (point_ne_zero 1 (by norm_num))

private theorem mk_eq_yAxis {v : Coordinates} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv = yAxisPoint ↔ v 0 = 0 ∧ v 2 = 0 := by
  unfold yAxisPoint
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · rintro ⟨hx, hz⟩
    refine ⟨v 1, funext fun i => ?_⟩
    fin_cases i <;> simp [hx, hz, smul_eq_mul]

private theorem mk_eq_zAxis {v : Coordinates} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv = commonAxisPoint ↔ v 0 = 0 ∧ v 1 = 0 := by
  unfold commonAxisPoint
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · rintro ⟨hx, hy⟩
    refine ⟨v 2, funext fun i => ?_⟩
    fin_cases i <;> simp [hx, hy, smul_eq_mul]

/-- The dual line of `[0:1:0]` has equation `β = 0` in the actual dual basis. -/
theorem dual_yAxis_equation (f : Dual ℝ Coordinates) :
    f ∈ (dualLine coordinate_dimension yAxisPoint).val ↔ coordinateBasis.dualBasis.repr f 1 = 0 := by
  rw [yAxisPoint, dualLine_mk_ker_eval, LinearMap.mem_ker, Dual.eval_apply, Basis.dualBasis_repr]
  have h : coordinateBasis 1 = ![0, 1, 0] := by
    rw [Pi.basisFun_apply]
    funext i
    fin_cases i <;> norm_num [Pi.single_apply]
  rw [h]

/-- The dual line of `[0:0:1]` has equation `γ = 0` in the actual dual basis. -/
theorem dual_zAxis_equation (f : Dual ℝ Coordinates) :
    f ∈ (dualLine coordinate_dimension commonAxisPoint).val ↔ coordinateBasis.dualBasis.repr f 2 = 0 := by
  rw [commonAxisPoint, dualLine_mk_ker_eval, LinearMap.mem_ker, Dual.eval_apply, Basis.dualBasis_repr]
  have h : coordinateBasis 2 = ![0, 0, 1] := by
    rw [Pi.basisFun_apply]
    funext i
    fin_cases i <;> norm_num [Pi.single_apply] <;> decide
  rw [h]

section ParameterExercise

/-- The equation matrix for `x=0`, `x+s*y=0`, and `x+t*z=0`. -/
def parameterRows (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, s, 0; 1, 0, t]

private theorem parameter_first (s t : ℝ) (i : Fin 3) : parameterRows s t i 0 = 1 := by
  fin_cases i <;> norm_num [parameterRows]

/-- The three actual projective lines of the parametric exercise. -/
def parameterLine (s t : ℝ) : Fin 3 → Line Coordinates := familyLine (parameterRows s t) (parameter_first s t)

/-- The invertible operation subtracting the top row from the other two rows. -/
def subtractFirstRow : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; -1, 1, 0; -1, 0, 1], !![1, 0, 0; 1, 1, 0; 1, 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]⟩

/-- Subtracting the first row from each other row diagonalizes the equation matrix. -/
theorem parameter_eliminate (s t : ℝ) : subtractFirstRow.val * parameterRows s t = Matrix.diagonal ![1, s, t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [subtractFirstRow, parameterRows, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]

/-- Math Workspace anchor: h-e5a5bacbbe622680. The rank in the four parameter cases is the
number of nonzero diagonal entries. -/
theorem parameter_rank (s t : ℝ) : (parameterRows s t).rank =
    1 + (if s = 0 then 0 else 1) + (if t = 0 then 0 else 1) := by
  have hu := (subtractFirstRow.val.isUnit_iff_isUnit_det).mp subtractFirstRow.isUnit
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det subtractFirstRow.val (parameterRows s t) hu,
    parameter_eliminate, Matrix.rank_diagonal, Fintype.card_subtype]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;>
    simp [Fin.card_filter_univ_succ', hs, ht]

/-- The nonzero solutions of the parametric equations give their common points. -/
theorem parameter_common_mk (s t : ℝ) {v : Coordinates} (hv : v ≠ 0) :
    (∀ i, Incident (Projectivization.mk ℝ v hv) (parameterLine s t i)) ↔
      v 0 = 0 ∧ s * v 1 = 0 ∧ t * v 2 = 0 := by
  have he := kernel_left_multiply subtractFirstRow (parameterRows s t)
  rw [parameter_eliminate] at he
  rw [parameterLine, family_common_mk _ _ hv, ← he]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, funext_iff, Pi.zero_apply]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨hx, hy, hz⟩ i
    fin_cases i
    · simp [hx]
    · simp [hy]
    · simp [hz]

/-- When both parameters are nonzero, there are no common points. -/
theorem parameter_common_empty {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (P : Projectivization ℝ Coordinates) :
    ¬ ∀ i, Incident P (parameterLine s t i) := by
  induction P using Projectivization.ind with
  | h v hv =>
    rw [parameter_common_mk s t hv]
    rintro ⟨hx, hy, hz⟩
    have hy' := (mul_eq_zero.mp hy).resolve_left hs
    have hz' := (mul_eq_zero.mp hz).resolve_left ht
    exact hv (funext fun i => by fin_cases i <;> assumption)

/-- When only `s` is nonzero, the unique point is `[0:0:1]`. -/
theorem parameter_common_z {s : ℝ} (hs : s ≠ 0) (P : Projectivization ℝ Coordinates) :
    (∀ i, Incident P (parameterLine s 0 i)) ↔ P = commonAxisPoint := by
  induction P using Projectivization.ind with
  | h v hv => simp [parameter_common_mk s 0 hv, mk_eq_zAxis hv, mul_eq_zero, hs]

/-- When only `t` is nonzero, the unique point is `[0:1:0]`. -/
theorem parameter_common_y {t : ℝ} (ht : t ≠ 0) (P : Projectivization ℝ Coordinates) :
    (∀ i, Incident P (parameterLine 0 t i)) ↔ P = yAxisPoint := by
  induction P using Projectivization.ind with
  | h v hv => simp [parameter_common_mk 0 t hv, mk_eq_yAxis hv, mul_eq_zero, ht]

private theorem parameter_zero_lines (i : Fin 3) : parameterLine 0 0 i = representedLine ![1, 0, 0] rfl := by
  fin_cases i <;> rfl

/-- When both parameters vanish, the common point set is the whole line `x=0`. -/
theorem parameter_common_line (P : Projectivization ℝ Coordinates) :
    (∀ i, Incident P (parameterLine 0 0 i)) ↔ Incident P (representedLine ![1, 0, 0] rfl) := by
  simp only [parameter_zero_lines]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- When both parameters are nonzero, the three dual points are not collinear. -/
theorem parameter_dual_empty {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (K : Line (Dual ℝ Coordinates)) :
    ¬ ∀ i, Incident (dualPoint coordinate_dimension (parameterLine s t i)) K := by
  obtain ⟨P, rfl⟩ := (dualLine_bijective coordinate_dimension).surjective K
  rw [dual_family_iff]
  exact parameter_common_empty hs ht P

/-- When only `s` is nonzero, the unique dual line is the line `γ=0`. -/
theorem parameter_dual_z {s : ℝ} (hs : s ≠ 0) (K : Line (Dual ℝ Coordinates)) :
    (∀ i, Incident (dualPoint coordinate_dimension (parameterLine s 0 i)) K) ↔
      K = dualLine coordinate_dimension commonAxisPoint :=
  dual_singleton _ _ (parameter_common_z hs) K

/-- When only `t` is nonzero, the unique dual line is the line `β=0`. -/
theorem parameter_dual_y {t : ℝ} (ht : t ≠ 0) (K : Line (Dual ℝ Coordinates)) :
    (∀ i, Incident (dualPoint coordinate_dimension (parameterLine 0 t i)) K) ↔
      K = dualLine coordinate_dimension yAxisPoint :=
  dual_singleton _ _ (parameter_common_y ht) K

/-- In the coincident case each dual point is represented by the row `(1,0,0)`. -/
theorem parameter_dual_coincident (i : Fin 3) :
    dualPoint coordinate_dimension (parameterLine 0 0 i) =
      Projectivization.mk ℝ (functionalFromRow (![1, 0, 0] : Coordinates))
        (functionalFromRow_ne_zero (row_ne_zero rfl)) := by
  rw [parameter_zero_lines]
  exact (dualPoint_eq_mk_iff _ _ _ _).mpr rfl

/-- In the coincident case there is more than one dual line containing the three points. -/
theorem parameter_dual_multiple : ∃ K M : Line (Dual ℝ Coordinates), K ≠ M ∧
    (∀ i, Incident (dualPoint coordinate_dimension (parameterLine 0 0 i)) K) ∧
    (∀ i, Incident (dualPoint coordinate_dimension (parameterLine 0 0 i)) M) := by
  have hn : yAxisPoint ≠ commonAxisPoint := by
    intro he
    have hv : (![0, 1, 0] : Coordinates) ≠ 0 := point_ne_zero 1 (by norm_num)
    change Projectivization.mk ℝ ![0, 1, 0] hv = commonAxisPoint at he
    have h := (mk_eq_zAxis hv).mp he
    norm_num at h
  refine ⟨dualLine coordinate_dimension yAxisPoint, dualLine coordinate_dimension commonAxisPoint,
    fun he => hn ((dualLine_bijective coordinate_dimension).injective he), ?_, ?_⟩
  all_goals
    rw [dual_family_iff, parameter_common_line]
    simp [yAxisPoint, commonAxisPoint, representedLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

end ParameterExercise

section ParallelExample

/-- The original and modified parallel cases use respectively `c=-2` and `c=0`. -/
def parallelRows (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 0, -1; 1, 0, c]

private theorem parallel_first (c : ℝ) (i : Fin 3) : parallelRows c i 0 = 1 := by
  fin_cases i <;> norm_num [parallelRows]

/-- The actual family of the three parallel or repeated lines. -/
def parallelLine (c : ℝ) : Fin 3 → Line Coordinates := familyLine (parallelRows c) (parallel_first c)

private def parallelOperations (c : ℝ) : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, 0, 1; c, 1, -c], !![1, 0, 0; -c, c, 1; 0, 1, 0], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]⟩

private theorem parallel_eliminate (c : ℝ) : (parallelOperations c).val * parameterRows 0 (-1) = parallelRows c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [parallelOperations, parameterRows, parallelRows, Matrix.mul_apply, Fin.sum_univ_three, add_comm c]

/-- Math Workspace anchor: h-9214f9d461df80f6. The original and modified parallel systems
have rank two and determinant zero. -/
theorem parallel_rank (c : ℝ) : (parallelRows c).rank = 2 ∧ (parallelRows c).det = 0 := by
  have hu := ((parallelOperations c).val.isUnit_iff_isUnit_det).mp (parallelOperations c).isUnit
  have hr : (parallelRows c).rank = 2 := by
    rw [← parallel_eliminate c, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu, parameter_rank]
    norm_num
  exact ⟨hr, (det_zero_iff_rank_lt_three _).mpr (by omega)⟩

/-- The third equation does not change the unique common point `[0:1:0]`. -/
theorem parallel_common (c : ℝ) (P : Projectivization ℝ Coordinates) :
    (∀ i, Incident P (parallelLine c i)) ↔ P = yAxisPoint := by
  rw [← parameter_common_y (show (-1 : ℝ) ≠ 0 by norm_num) P]
  induction P using Projectivization.ind with
  | h v hv =>
    have hk := kernel_left_multiply (parallelOperations c) (parameterRows 0 (-1))
    rw [parallel_eliminate] at hk
    simp only [parallelLine, parameterLine, family_common_mk _ _ hv, hk]

/-- The stated parallel family has the unique dual line `β=0`. -/
theorem parallel_dual (c : ℝ) (K : Line (Dual ℝ Coordinates)) :
    (∀ i, Incident (dualPoint coordinate_dimension (parallelLine c i)) K) ↔
      K = dualLine coordinate_dimension yAxisPoint :=
  dual_singleton _ _ (parallel_common c) K

/-- The dual points are represented by precisely the stated rows in the dual basis. -/
theorem parallel_dual_coordinates (c : ℝ) (i j : Fin 3) :
    dualPoint coordinate_dimension (parallelLine c i) =
      Projectivization.mk ℝ (functionalFromRow (parallelRows c i))
        (functionalFromRow_ne_zero (row_ne_zero (parallel_first c i))) ∧
    coordinateBasis.dualBasis.repr (functionalFromRow (parallelRows c i)) j = parallelRows c i j :=
  ⟨family_dual_point _ _ _, functional_coordinates _ _⟩

/-- The original common point is at infinity for the affine chart `z=1`. -/
theorem parallel_infinity (v : Coordinates) (hv : v ≠ 0)
    (h : ∀ i, Incident (Projectivization.mk ℝ v hv) (parallelLine (-2) i)) : v 2 = 0 :=
  ((mk_eq_yAxis hv).mp ((parallel_common (-2) _).mp h)).2

/-- Replacing all three equations by the first gives rank one and determinant zero. -/
theorem parallel_all_repeated : (parameterRows 0 0).rank = 1 ∧ (parameterRows 0 0).det = 0 := by
  have hr : (parameterRows 0 0).rank = 1 := by rw [parameter_rank]; simp
  exact ⟨hr, (det_zero_iff_rank_lt_three _).mpr (by omega)⟩

/-- The two points exhibited in the solution both belong to the full common line. -/
theorem parallel_repeated_witnesses :
    (∀ i, Incident yAxisPoint (parameterLine 0 0 i)) ∧ (∀ i, Incident commonAxisPoint (parameterLine 0 0 i)) := by
  rw [parameter_common_line, parameter_common_line]
  simp [yAxisPoint, commonAxisPoint, representedLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

end ParallelExample

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveRankExamples
