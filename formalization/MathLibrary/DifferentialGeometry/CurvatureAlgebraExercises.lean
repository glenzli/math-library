import MathLibrary.DifferentialGeometry.RicciCurvature

namespace MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.RicciCurvature

noncomputable section
section DimensionOne
variable {U : Opens (Euclidean 1)} [Nonempty ↥U]

/-- Math Workspace anchor: h-dcfc351f8f388655
The curvature of a true connection in dimension one vanishes on the
actual tangent space, by actual basis expansion and alternation. -/
theorem one_dim_curvature (c : Connection U) (p : U) (u v w : Tangent (Euclidean 1) p) :
    curvatureAt c p u v w=0 := by
  let b := tangentBasis p
  have hu := b.sum_repr u
  have hv := b.sum_repr v
  rw [Fin.sum_univ_one] at hu hv
  rw [← hu,← hv,curvatureAt_smul_first,curvatureAt_smul_second,curvatureAt_same,smul_zero,smul_zero]

theorem one_dim_field_curvature (c : Connection U) (X Y Z : VField U) : curvature c X Y Z=0 := by
  funext i
  apply ContMDiffMap.ext
  intro p
  have H := one_dim_curvature c p (realize X p) (realize Y p) (realize Z p)
  rw [curvatureAt_fields] at H
  have H' := congrArg (fun v : Tangent (Euclidean 1) p => (tangentBasis p).repr v i) H
  simpa only [realize_coordinate,map_zero,Finsupp.zero_apply,ContMDiffMap.coe_zero,Pi.zero_apply] using H'

theorem one_dim_no_sections (p : U) : IsEmpty (SectionPlane p) := no_section_below_two p (by decide)

end DimensionOne

section Scaling
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] (g : Metric U)
variable (c : ℝ) (hc : 0<c)

def constantScaledField (p : U) : TangentBilin (ι:=Fin n) p :=
  (c^2) • g.bilinear p

omit [Nonempty ↥U] in
theorem constantScaled_reading (p : U) (v w : Tangent (Euclidean n) p) :
    constantScaledField g c p v w=c^2*g.bilinear p v w := by
  simp [constantScaledField,LinearMap.smul_apply,smul_eq_mul]

omit [Nonempty ↥U] in
theorem constantScaled_smooth : SmoothBilinField (constantScaledField g c) := by
  rw [smooth_field_iff]
  intro e he i j
  have H := (smooth_field_iff g.bilinear).mp g.smooth e he i j
  have H' : ContDiffOn ℝ ∞ (fun x => c^2 * chartCoeff g.bilinear he i j x) e.target :=
    contDiffOn_const.mul H
  apply H'.congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,constantScaled_reading,chartCoeff,dif_pos hx,matrix_apply]

/-- Math Workspace anchor: h-920107122c3e450b
The actual rescaled Riemannian metric on each true tangent space. -/
def constantScaled : Metric U where
  bilinear := constantScaledField g c
  symmetric p u v := by rw [constantScaled_reading,constantScaled_reading,g.symmetric]
  positive p v hv := by rw [constantScaled_reading]; exact mul_pos (sq_pos_of_pos hc) (g.positive p v hv)
  smooth := constantScaled_smooth g c

theorem constantScaled_matrix :
    metricMatrix (constantScaled g c hc)=(c^2) • metricMatrix g := by
  ext i j p
  change constantScaledField g c p (tangentBasis p i) (tangentBasis p j) = _
  rw [constantScaled_reading]
  rfl

theorem constantScaled_inverse :
    inverseMetric (constantScaled g c hc)=(c^2)⁻¹ • inverseMetric g := by
  apply Matrix.left_inv_eq_left_inv (inverseMetric_mul (constantScaled g c hc))
  rw [constantScaled_matrix,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ (sq_pos_of_pos hc).ne',
    one_smul,inverseMetric_mul]

theorem constantScaled_christoffel (k i j : Fin n) :
    christoffel (constantScaled g c hc) k i j=christoffel g k i j := by
  rw [christoffel_formula,christoffel_formula,constantScaled_matrix,constantScaled_inverse]
  simp only [Matrix.smul_apply,partial_smul,← smul_add,← smul_sub]
  apply congrArg (halfScalar U * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ (sq_pos_of_pos hc).ne',one_smul]

theorem constantScaled_connection :
    leviCivita (constantScaled g c hc)=leviCivita g := by
  apply coefficients_injective
  rw [leviCivita_coefficients,leviCivita_coefficients]
  exact funext (fun k => funext (fun i => funext (constantScaled_christoffel g c hc k i)))

theorem constantScaled_curvature_fields (X Y Z : VField U) :
    curvature (leviCivita (constantScaled g c hc)) X Y Z=curvature (leviCivita g) X Y Z := by
  rw [constantScaled_connection]

theorem constantScaled_curvature (p : U) (u v w : Tangent (Euclidean n) p) :
    curvatureAt (leviCivita (constantScaled g c hc)) p u v w=curvatureAt (leviCivita g) p u v w := by
  rw [constantScaled_connection]

theorem constantScaled_curvature4 (p : U) (u v w z : Tangent (Euclidean n) p) :
    curvature4 (constantScaled g c hc) p u v w z=c^2*curvature4 g p u v w z := by
  rw [curvature4,constantScaled_connection]
  exact constantScaled_reading g c p _ _

omit [Nonempty ↥U] in
theorem constantScaled_gram (p : U) (u v : Tangent (Euclidean n) p) :
    gramDet (constantScaled g c hc) p u v=c^4*gramDet g p u v := by
  unfold gramDet
  change constantScaledField g c p u u*constantScaledField g c p v v -
    (constantScaledField g c p u v)^2 = _
  rw [constantScaled_reading,constantScaled_reading,constantScaled_reading]
  ring

theorem constantScaled_sectional (p : U) (σ : SectionPlane p) :
    sectionalCurvature (constantScaled g c hc) p σ=(c^2)⁻¹*sectionalCurvature g p σ := by
  unfold sectionalCurvature sectionalRatio
  rw [constantScaled_curvature4,constantScaled_gram]
  have H := basis_gram_pos g p σ.carrier (planeBasis p σ)
  field_simp [hc.ne',H.ne']

theorem constantScaled_ricci (p : U) (v w : Tangent (Euclidean n) p) :
    ricci (constantScaled g c hc) p v w=ricci g p v w := by
  have H : curvatureEndo (constantScaled g c hc) p v w=curvatureEndo g p v w := by
    ext u
    exact constantScaled_curvature g c hc p u v w
  rw [ricci,H]
  rfl

theorem constantScaled_ricciEndo (p : U) :
    ricciEndo (constantScaled g c hc) p=(c^2)⁻¹ • ricciEndo g p := by
  symm
  apply ricciEndo_unique
  intro u v
  change constantScaledField g c p ((c^2)⁻¹ • ricciEndo g p u) v = _
  rw [constantScaled_reading,map_smul,LinearMap.smul_apply,smul_eq_mul,ricciEndo_reading,
    constantScaled_ricci,← mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos hc).ne',one_mul]

theorem constantScaled_scalar (p : U) :
    scalarCurvature (constantScaled g c hc) p=(c^2)⁻¹*scalarCurvature g p := by
  rw [scalarCurvature,constantScaled_ricciEndo,map_smul,smul_eq_mul]
  rfl

/-- The actual original orthonormal basis after scaling by 1/c is a genuine
orthonormal basis for the scaled metric, as in the paired answer. -/
def constantScaled_basis (p : U) (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) :
    Basis (Fin n) ℝ (Tangent (Euclidean n) p) :=
  b.map (LinearEquiv.smulOfNeZero ℝ (Tangent (Euclidean n) p) c⁻¹ (inv_ne_zero hc.ne'))

omit [Nonempty ↥U] in
theorem constantScaled_basis_apply (p : U) (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p))
    (i : Fin n) : constantScaled_basis c hc p b i = c⁻¹ • b i := by
  rfl

omit [Nonempty ↥U] in
theorem constantScaled_basis_ON (p : U) (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p))
    (hb : MetricON g p b) : MetricON (constantScaled g c hc) p (constantScaled_basis c hc p b) := by
  intro i j
  rw [constantScaled_basis_apply,constantScaled_basis_apply]
  change constantScaledField g c p (c⁻¹ • b i) (c⁻¹ • b j)=_
  rw [constantScaled_reading]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [hb i j]
  split_ifs <;> field_simp [hc.ne']

end Scaling

section DimensionTwo
variable {U : Opens (Euclidean 2)} [Nonempty ↥U] (g : Metric U) (p : U)
local notation "T" => Tangent (Euclidean 2) p

theorem K_ON (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    sectionalCurvature g p (wholeSection p rfl)=curvature4 g p (b 0) (b 1) (b 1) (b 0) := by
  have h : (0:Fin 2)≠1 := by decide
  rw [← unique_section_in_two p rfl (spanPlane p b 0 1 h),spanPlane_K g p b hb]

/-- Math Workspace anchor: h-095f62145fd29745
In an actual orthonormal tangent basis the true curvature vector is
the stated multiple of the second basis vector. -/
theorem curvature_ON_first (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    curvatureAt (leviCivita g) p (b 0) (b 1) (b 0) =
      (-sectionalCurvature g p (wholeSection p rfl)) • b 1 := by
  apply b.repr.injective
  ext i
  rw [metric_basis_repr g p b hb]
  change curvature4 g p (b 0) (b 1) (b 0) (b i) = _
  fin_cases i
  · change curvature4 g p (b 0) (b 1) (b 0) (b 0)=_
    rw [curvature4_last_same]
    simp [map_smul,Basis.repr_self]
  · change curvature4 g p (b 0) (b 1) (b 0) (b 1)=_
    rw [curvature4_last_skew g p (b 0) (b 1) (b 1) (b 0),← K_ON g p b hb]
    simp [map_smul,Basis.repr_self]

theorem curvature_ON_second (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) :
    curvatureAt (leviCivita g) p (b 0) (b 1) (b 1) =
      sectionalCurvature g p (wholeSection p rfl) • b 0 := by
  apply b.repr.injective
  ext i
  rw [metric_basis_repr g p b hb]
  change curvature4 g p (b 0) (b 1) (b 1) (b i) = _
  fin_cases i
  · change curvature4 g p (b 0) (b 1) (b 1) (b 0)=_
    rw [← K_ON g p b hb]
    simp [map_smul,Basis.repr_self]
  · change curvature4 g p (b 0) (b 1) (b 1) (b 1)=_
    rw [curvature4_last_same]
    simp [map_smul,Basis.repr_self]

theorem Ric_ON_entries (b : Basis (Fin 2) ℝ T) (hb : MetricON g p b) (i j : Fin 2) :
    ricci g p (b i) (b j)=sectionalCurvature g p (wholeSection p rfl)*g.bilinear p (b i) (b j) := by
  rw [ricci_orthobasis g p b hb,Fin.sum_univ_two,hb i j]
  fin_cases i <;> fin_cases j
  · change curvature4 g p (b 0) (b 0) (b 0) (b 0) +
      curvature4 g p (b 1) (b 0) (b 0) (b 1)=_
    rw [curvature4_first_same,curvature4_first_skew g p (b 0) (b 1) (b 0) (b 1),
      curvature4_last_skew g p (b 0) (b 1) (b 1) (b 0),← K_ON g p b hb]
    simp
  · change curvature4 g p (b 0) (b 0) (b 1) (b 0) +
      curvature4 g p (b 1) (b 0) (b 1) (b 1)=_
    rw [curvature4_first_same,curvature4_last_same]
    simp
  · change curvature4 g p (b 0) (b 1) (b 0) (b 0) +
      curvature4 g p (b 1) (b 1) (b 0) (b 1)=_
    rw [curvature4_last_same,curvature4_first_same]
    simp
  · change curvature4 g p (b 0) (b 1) (b 1) (b 0) +
      curvature4 g p (b 1) (b 1) (b 1) (b 1)=_
    rw [curvature4_first_same,← K_ON g p b hb]
    simp

theorem Ric_eq_Kmetric :
    ricciBilin g p=sectionalCurvature g p (wholeSection p rfl) • g.bilinear p := by
  let b := metricBasis g p
  have hb := metricBasis_orthonormal g p
  apply b.ext
  intro i
  apply b.ext
  intro j
  exact Ric_ON_entries g p b hb i j

theorem Ric_eq_Kmetric_reading (u v : T) :
    ricci g p u v=sectionalCurvature g p (wholeSection p rfl)*g.bilinear p u v := by
  have H := congrArg (fun b : LinearMap.BilinForm ℝ T => b u v) (Ric_eq_Kmetric g p)
  exact H

end DimensionTwo
end
end MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises
