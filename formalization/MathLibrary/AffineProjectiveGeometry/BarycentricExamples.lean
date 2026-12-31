import MathLibrary.AffineProjectiveGeometry.TriangleCoordinates

namespace MathLibrary.AffineProjectiveGeometry.BarycentricExamples

open AffineCombinationFibers (coefficients unique_coefficients mem_affineSpan_iff_nonempty_coefficients Plane)
open TriangleCoordinates (triangleBasis levelLine levelLine_zero mem_levelLine_iff mem_base_segment_iff)
open AffineSubspace
open scoped BigOperators

noncomputable section

section CoordinatesOnSpan

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] {p : ι → E}

/-- Math Workspace anchor: h-031a9a4637a2afd8. The ordered coordinates of a point in the
affine span of the given independent family. -/
def spanCoordinates (hp : AffineIndependent ℝ p) (x : affineSpan ℝ (Set.range p)) : ι → ℝ :=
  Classical.choose (unique_coefficients hp x.property).exists

/-- The barycentric coordinates sum to one and give back the point. -/
theorem spanCoordinates_spec (hp : AffineIndependent ℝ p) (x : affineSpan ℝ (Set.range p)) :
    spanCoordinates hp x ∈ coefficients p (x : E) :=
  Classical.choose_spec (unique_coefficients hp x.property).exists

/-- Any representing coefficient family equals the ordered coordinates. -/
theorem spanCoordinates_unique (hp : AffineIndependent ℝ p) (x : affineSpan ℝ (Set.range p))
    {w : ι → ℝ} (hw : w ∈ coefficients p (x : E)) : w = spanCoordinates hp x :=
  (unique_coefficients hp x.property).unique hw (spanCoordinates_spec hp x)

end CoordinatesOnSpan

section CollinearExample

/-- The three distinct collinear points of the counterexample. -/
def collinearVertices : Fin 3 → Plane := ![(1, 2), (3, 3), (5, 4)]

/-- The last displacement is twice the first. -/
theorem collinear_displacement : collinearVertices 2 - collinearVertices 0 =
    (2 : ℝ) • (collinearVertices 1 - collinearVertices 0) := by
  change ((5, 4) : Plane) - (1, 2) = (2 : ℝ) • (((3, 3) : Plane) - (1, 2))
  ext <;> norm_num [smul_eq_mul]

/-- Math Workspace anchor: h-08f7a94ee420d415. The middle point has two different
representing coefficient families. -/
theorem two_middle_representations :
    ![(0 : ℝ), 1, 0] ∈ coefficients collinearVertices (3, 3) ∧
      ![(1 / 2 : ℝ), 0, 1 / 2] ∈ coefficients collinearVertices (3, 3) ∧
      ![(0 : ℝ), 1, 0] ≠ ![(1 / 2 : ℝ), 0, 1 / 2] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coefficients, Set.mem_setOf_eq, Fin.sum_univ_three]
    change (0 : ℝ) + 1 + 0 = 1 ∧
      (0 : ℝ) • ((1, 2) : Plane) + (1 : ℝ) • ((3, 3) : Plane) + (0 : ℝ) • ((5, 4) : Plane) = (3, 3)
    norm_num
  · simp only [coefficients, Set.mem_setOf_eq, Fin.sum_univ_three]
    change (1 / 2 : ℝ) + 0 + 1 / 2 = 1 ∧
      (1 / 2 : ℝ) • ((1, 2) : Plane) + (0 : ℝ) • ((3, 3) : Plane) + (1 / 2 : ℝ) • ((5, 4) : Plane) = (3, 3)
    norm_num [smul_eq_mul]
  · intro h
    have he := congrFun h (1 : Fin 3)
    change (1 : ℝ) = 0 at he
    norm_num at he

/-- All affine combinations of the three reference points stay on the first two points' line. -/
theorem collinear_affineSpan_eq_line : affineSpan ℝ (Set.range collinearVertices) =
    line[ℝ, collinearVertices 0, collinearVertices 1] := by
  apply le_antisymm
  · refine affineSpan_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
    · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨2, ?_⟩
      change AffineMap.lineMap (collinearVertices 0) (collinearVertices 1) (2 : ℝ) = collinearVertices 2
      rw [AffineMap.lineMap_apply_module', ← collinear_displacement, sub_add_cancel]
  · exact affineSpan_pair_le_of_mem_of_mem (mem_affineSpan _ (Set.mem_range_self _))
      (mem_affineSpan _ (Set.mem_range_self _))

/-- The example's off-line point has no representing affine coefficient family. -/
theorem off_line_no_representation : coefficients collinearVertices (2, 5) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := (mem_affineSpan_iff_nonempty_coefficients collinearVertices (2, 5)).mpr ⟨w, hw⟩
  rw [collinear_affineSpan_eq_line, mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨t, ht⟩ := h
  rw [AffineMap.lineMap_apply_module'] at ht
  have hx := congrArg (fun p : Plane => p.1) ht
  have hy := congrArg (fun p : Plane => p.2) ht
  change t * (3 - 1) + 1 = 2 at hx
  change t * (3 - 2) + 2 = 5 at hy
  linarith

end CollinearExample

section NumericalTriangle

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- The three reference points in the worked position example. -/
def numericalVertices : Fin 3 → Plane := ![(1, 2), (3, 3), (2, 5)]

/-- The two coordinate equations and the zero-sum condition rule out any nontrivial relation. -/
theorem numerical_independent : AffineIndependent ℝ numericalVertices := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw he i
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at he
  have hx := congrArg (fun p : Plane => p.1) he
  have hy := congrArg (fun p : Plane => p.2) he
  change w 0 * 1 + w 1 * 3 + w 2 * 2 = 0 at hx
  change w 0 * 2 + w 1 * 3 + w 2 * 5 = 0 at hy
  rw [Fin.sum_univ_three] at hw
  fin_cases i
  · change w 0 = 0
    linarith
  · change w 1 = 0
    linarith
  · change w 2 = 0
    linarith

/-- The affine basis is the actual triple of coordinates, in the specified order. -/
def numericalBasis : AffineBasis (Fin 3) ℝ Plane := triangleBasis numericalVertices
  ((affineIndependent_iff_not_collinear (k := ℝ)).mp numerical_independent)

/-- The explicit solution of the two coordinate equations and the normalization of the weights. -/
def numericalWeights (x y : ℝ) : Fin 3 → ℝ :=
  ![(9 - 2 * x - y) / 5, (3 * x - y - 1) / 5, (2 * y - x - 3) / 5]

/-- Math Workspace anchor: h-191d93c8de3b53d5. The formula gives the barycentric coordinates
of every point of the plane. -/
theorem numerical_coord (x y : ℝ) (i : Fin 3) :
    numericalBasis.coord i (x, y) = numericalWeights x y i := by
  let w := numericalWeights x y
  have hw : (∑ j, w j) = 1 := by
    rw [Fin.sum_univ_three]
    change (9 - 2 * x - y) / 5 + (3 * x - y - 1) / 5 + (2 * y - x - 3) / 5 = 1
    ring
  have hp : Finset.univ.affineCombination ℝ numericalBasis w = (x, y) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
    apply Prod.ext
    · change w 0 * 1 + w 1 * 3 + w 2 * 2 = x
      change (9 - 2 * x - y) / 5 * 1 + (3 * x - y - 1) / 5 * 3 + (2 * y - x - 3) / 5 * 2 = x
      ring
    · change w 0 * 2 + w 1 * 3 + w 2 * 5 = y
      change (9 - 2 * x - y) / 5 * 2 + (3 * x - y - 1) / 5 * 3 + (2 * y - x - 3) / 5 * 5 = y
      ring
  rw [← hp]
  exact numericalBasis.coord_apply_combination_of_mem (Finset.mem_univ i) hw

/-- The given point `M` has coefficients `(1/2,1/2,0)`. -/
theorem m_coords (i : Fin 3) : numericalBasis.coord i (2, 5 / 2) = ![(1 / 2 : ℝ), 1 / 2, 0] i := by
  rw [numerical_coord]
  fin_cases i
  · change (9 - 2 * 2 - 5 / 2) / 5 = (1 / 2 : ℝ)
    norm_num
  · change (3 * 2 - 5 / 2 - 1) / 5 = (1 / 2 : ℝ)
    norm_num
  · change (2 * (5 / 2) - 2 - 3) / 5 = (0 : ℝ)
    norm_num

/-- The point `M` is on the base segment. -/
theorem m_mem_base_segment : ((2, 5 / 2) : Plane) ∈ segment ℝ (numericalBasis 0) (numericalBasis 1) := by
  rw [mem_base_segment_iff, m_coords 2, m_coords 1]
  change (0 : ℝ) = 0 ∧ (1 / 2 : ℝ) ∈ Set.Icc 0 1
  norm_num

/-- More precisely, `M` is the midpoint of the base. -/
theorem m_eq_midpoint : ((2, 5 / 2) : Plane) = midpoint ℝ (numericalBasis 0) (numericalBasis 1) := by
  change ((2, 5 / 2) : Plane) = midpoint ℝ ((1, 2) : Plane) (3, 3)
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  ext <;> norm_num [smul_eq_mul]

/-- The given point `N` has coefficients `(-1,2,0)`. -/
theorem n_coords (i : Fin 3) : numericalBasis.coord i (5, 4) = ![(-1 : ℝ), 2, 0] i := by
  rw [numerical_coord]
  fin_cases i
  · change (9 - 2 * 5 - 4) / 5 = (-1 : ℝ)
    norm_num
  · change (3 * 5 - 4 - 1) / 5 = (2 : ℝ)
    norm_num
  · change (2 * 4 - 5 - 3) / 5 = (0 : ℝ)
    norm_num

/-- The point `N` lies beyond the second endpoint of the base segment. -/
theorem n_notMem_base_segment : ((5, 4) : Plane) ∉ segment ℝ (numericalBasis 0) (numericalBasis 1) := by
  rw [mem_base_segment_iff, n_coords 2, n_coords 1]
  change ¬((0 : ℝ) = 0 ∧ (2 : ℝ) ∈ Set.Icc 0 1)
  norm_num

/-- The parameter of `N` along the extended base line is two. -/
theorem n_base_parameter : AffineMap.lineMap (numericalBasis 0) (numericalBasis 1) (2 : ℝ) = (5, 4) := by
  change AffineMap.lineMap ((1, 2) : Plane) (3, 3) (2 : ℝ) = (5, 4)
  rw [AffineMap.lineMap_apply_module']
  ext <;> norm_num [smul_eq_mul]

/-- The midpoint of the first and third vertices. -/
def midpoint02 : Plane := midpoint ℝ (numericalBasis 0) (numericalBasis 2)

/-- The midpoint of the second and third vertices. -/
def midpoint12 : Plane := midpoint ℝ (numericalBasis 1) (numericalBasis 2)

private theorem midpoint02_value : midpoint02 = (3 / 2, 7 / 2) := by
  change midpoint ℝ ((1, 2) : Plane) (2, 5) = (3 / 2, 7 / 2)
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  ext <;> norm_num [smul_eq_mul]

private theorem midpoint12_value : midpoint12 = (5 / 2, 4) := by
  change midpoint ℝ ((3, 3) : Plane) (2, 5) = (5 / 2, 4)
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  ext <;> norm_num [smul_eq_mul]

/-- The first midpoint has coefficients `(1/2,0,1/2)`. -/
theorem midpoint02_coords (i : Fin 3) : numericalBasis.coord i midpoint02 = ![(1 / 2 : ℝ), 0, 1 / 2] i := by
  rw [midpoint02_value, numerical_coord]
  fin_cases i
  · change (9 - 2 * (3 / 2) - 7 / 2) / 5 = (1 / 2 : ℝ)
    norm_num
  · change (3 * (3 / 2) - 7 / 2 - 1) / 5 = (0 : ℝ)
    norm_num
  · change (2 * (7 / 2) - 3 / 2 - 3) / 5 = (1 / 2 : ℝ)
    norm_num

/-- The second midpoint has coefficients `(0,1/2,1/2)`. -/
theorem midpoint12_coords (i : Fin 3) : numericalBasis.coord i midpoint12 = ![(0 : ℝ), 1 / 2, 1 / 2] i := by
  rw [midpoint12_value, numerical_coord]
  fin_cases i
  · change (9 - 2 * (5 / 2) - 4) / 5 = (0 : ℝ)
    norm_num
  · change (3 * (5 / 2) - 4 - 1) / 5 = (1 / 2 : ℝ)
    norm_num
  · change (2 * 4 - 5 / 2 - 3) / 5 = (1 / 2 : ℝ)
    norm_num

/-- The line joining the two side midpoints. -/
def midpointLine : AffineSubspace ℝ Plane := line[ℝ, midpoint02, midpoint12]

/-- The midpoint line is exactly the line at third barycentric coordinate `1/2`. -/
theorem midpointLine_level : midpointLine = levelLine numericalBasis (1 / 2) := by
  have hu : midpoint02 ∈ midpointLine := left_mem_affineSpan_pair _ _ _
  have hu' : midpoint02 ∈ levelLine numericalBasis (1 / 2) :=
    (mem_levelLine_iff numericalBasis _ _).mpr (midpoint02_coords 2)
  refine (eq_iff_direction_eq_of_mem hu hu').mpr ?_
  rw [midpointLine, direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, levelLine, direction_mk']
  have he : midpoint12 - midpoint02 = (1 / 2 : ℝ) • (numericalBasis 1 - numericalBasis 0) := by
    rw [midpoint12_value, midpoint02_value]
    change ((5 / 2, 4) : Plane) - (3 / 2, 7 / 2) = (1 / 2 : ℝ) • (((3, 3) : Plane) - (1, 2))
    ext <;> norm_num [smul_eq_mul]
  rw [he]
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨1 / 2, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    refine ⟨2, ?_⟩
    rw [smul_smul]
    norm_num

/-- The equation of the midpoint line in the original coordinates. -/
theorem midpointLine_equation (x y : ℝ) : (x, y) ∈ midpointLine ↔ 2 * y - x = 11 / 2 := by
  rw [midpointLine_level, mem_levelLine_iff, numerical_coord]
  change (2 * y - x - 3) / 5 = 1 / 2 ↔ _
  constructor <;> intro h <;> linarith

/-- The equation of the line through the first two vertices. -/
theorem baseLine_equation (x y : ℝ) : (x, y) ∈ line[ℝ, numericalBasis 0, numericalBasis 1] ↔ 2 * y - x = 3 := by
  rw [← levelLine_zero numericalBasis, mem_levelLine_iff, numerical_coord]
  change (2 * y - x - 3) / 5 = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- The midpoint line and the base line are parallel and distinct. -/
theorem midpointLine_parallel_distinct :
    midpointLine.direction = (line[ℝ, numericalBasis 0, numericalBasis 1]).direction ∧
      midpointLine ≠ line[ℝ, numericalBasis 0, numericalBasis 1] := by
  rw [midpointLine_level, ← levelLine_zero numericalBasis]
  constructor
  · rw [levelLine, levelLine, direction_mk', direction_mk']
  · intro he
    have h₀ : midpoint02 ∈ levelLine numericalBasis (1 / 2) :=
      (mem_levelLine_iff numericalBasis _ _).mpr (midpoint02_coords 2)
    have h₁ : midpoint02 ∈ levelLine numericalBasis 0 := he ▸ h₀
    have hh := (mem_levelLine_iff numericalBasis _ _).mp h₁
    rw [midpoint02_coords] at hh
    change (1 / 2 : ℝ) = 0 at hh
    norm_num at hh

end NumericalTriangle

end

end MathLibrary.AffineProjectiveGeometry.BarycentricExamples
