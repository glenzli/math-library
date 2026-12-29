import MathLibrary.DifferentialGeometry.ConnectionConstraints
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.Algebra.LieGroup

namespace MathLibrary.DifferentialGeometry.LeviCivita
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.RiemannianMetrics

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
abbrev Metric (U : Opens (Euclidean n)) := RiemannianMetric (ι := Fin n) (M := U)

def metricMatrix (g : Metric U) : Matrix (Fin n) (Fin n) (Scalar U) :=
  Matrix.of (metricCoeff (metricTensor g))

@[simp] theorem metricMatrix_apply (g : Metric U) (i j : Fin n) :
    metricMatrix g i j = metricCoeff (metricTensor g) i j := rfl

theorem metricMatrix_symm (g : Metric U) (i j : Fin n) :
    metricMatrix g i j = metricMatrix g j i := metricCoeff_symm _ _ _

/-- The evaluation of the smooth matrix is the positive definite actual
coordinate matrix at every genuine base point. -/
theorem metricMatrix_eval_posDef (g : Metric U) (p : U) :
    ((metricMatrix g).map (ContMDiffMap.evalRingHom p)).PosDef := by
  exact metricTensor_posDef g p

theorem metricMatrix_det_ne_zero (g : Metric U) (p : U) :
    (metricMatrix g).det p ≠ 0 := by
  let ev : Scalar U →+* ℝ := ContMDiffMap.evalRingHom p
  change ev (metricMatrix g).det ≠ 0
  rw [ev.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (metricMatrix_eval_posDef g p).isUnit).ne_zero

/-- The reciprocal determinant is a genuine smooth scalar (no global boundedness
or uniform lower bound is assumed). -/
def inverseDet (g : Metric U) : Scalar U :=
  ⟨fun p => ((metricMatrix g).det p)⁻¹,
    ((metricMatrix g).det).contMDiff.inv₀ (metricMatrix_det_ne_zero g)⟩

@[simp] theorem inverseDet_mul (g : Metric U) :
    inverseDet g * (metricMatrix g).det = 1 := by
  apply ContMDiffMap.ext
  intro p
  change ((metricMatrix g).det p)⁻¹ * (metricMatrix g).det p = 1
  exact inv_mul_cancel₀ (metricMatrix_det_ne_zero g p)

/-- Math Workspace anchor: h-147e3bbcd07be10e
The actual inverse of the metric's smooth matrix, constructed by the
adjugate divided by the nonvanishing determinant; every entry is smooth. -/
def inverseMetric (g : Metric U) : Matrix (Fin n) (Fin n) (Scalar U) :=
  inverseDet g • (metricMatrix g).adjugate

@[simp] theorem inverseMetric_mul (g : Metric U) :
    inverseMetric g * metricMatrix g = 1 := by
  rw [inverseMetric,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inverseDet_mul,one_smul]

@[simp] theorem metricMatrix_inverse_mul (g : Metric U) :
    metricMatrix g * inverseMetric g = 1 := by
  rw [inverseMetric,Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inverseDet_mul,one_smul]

/-- The inverse smooth matrix really evaluates to the ordinary pointwise
inverse, not an assumed "smooth inverse" datum. -/
theorem inverseMetric_eval (g : Metric U) (p : U) :
    (inverseMetric g).map (ContMDiffMap.evalRingHom p) =
      ((metricMatrix g).map (ContMDiffMap.evalRingHom p))⁻¹ := by
  let ev : Scalar U →+* ℝ := ContMDiffMap.evalRingHom p
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) (Scalar U) => ev.mapMatrix M)
    (inverseMetric_mul g)
  change ev.mapMatrix (inverseMetric g * metricMatrix g) = ev.mapMatrix 1 at h
  rw [map_mul,map_one] at h
  exact Matrix.inv_eq_left_inv h |>.symm

def halfScalar (U : Opens (Euclidean n)) : Scalar U :=
  ContMDiffMap.const (1/2 : ℝ)

omit [Nonempty ↥U] in
theorem halfScalar_twice : halfScalar U + halfScalar U = 1 := by
  apply ContMDiffMap.ext
  intro p
  change (1/2 : ℝ)+(1/2)=1
  norm_num

/-- The uniquely determined lowered Christoffel expression. -/
def koszul (g : Metric U) (i j k : Fin n) : Scalar U :=
  halfScalar U * (partialD i (metricMatrix g j k)
    + partialD j (metricMatrix g i k) - partialD k (metricMatrix g i j))

theorem koszul_symm (g : Metric U) (i j k : Fin n) :
    koszul g i j k = koszul g j i k := by
  unfold koszul
  rw [metricMatrix_symm g j i]
  ring

theorem koszul_compatibility (g : Metric U) (i j k : Fin n) :
    koszul g i j k + koszul g i k j = partialD i (metricMatrix g j k) := by
  unfold koszul
  rw [metricMatrix_symm g k j]
  calc
    _ = (halfScalar U + halfScalar U) * partialD i (metricMatrix g j k) := by ring
    _ = _ := by rw [halfScalar_twice,one_mul]

/-- The coordinate formula for the Christoffel symbols with the source's
inverse metric contraction and exact factor of 1/2. -/
def christoffel (g : Metric U) : Coefficients U :=
  fun k i j => (inverseMetric g *ᵥ (koszul g i j)) k

/-- Math Workspace anchor: h-147e3bbcd07be10e
The actual coefficient expression (8.3) with the smooth inverse entries. -/
theorem christoffel_formula (g : Metric U) (k i j : Fin n) :
    christoffel g k i j = halfScalar U * ∑ l, inverseMetric g k l *
      (partialD i (metricMatrix g j l) + partialD j (metricMatrix g i l) - partialD l (metricMatrix g i j)) := by
  simp only [christoffel, Matrix.mulVec, dotProduct,koszul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem christoffel_symm (g : Metric U) (k i j : Fin n) :
    christoffel g k i j = christoffel g k j i := by
  have h : koszul g i j = koszul g j i := funext (koszul_symm g i j)
  simp only [christoffel,h]

private theorem raised_lowered (c : Connection U) (g : Metric U) (i j : Fin n) :
    metricMatrix g *ᵥ (fun k => coefficients c k i j) =
      lowered c (metricTensor g) i j := by
  funext k
  rw [lowered_formula]
  simp only [Matrix.mulVec,dotProduct,metricMatrix_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [metricCoeff_symm (metricTensor g) k l]
  ring

/-- Multiplying the explicit Christoffel coefficients by the smooth metric
recovers the required lowered coefficients. -/
theorem christoffel_lowered (g : Metric U) (i j k : Fin n) :
    lowered (ofCoefficients (christoffel g)) (metricTensor g) i j k = koszul g i j k := by
  have h := raised_lowered (ofCoefficients (christoffel g)) g i j
  rw [ofCoefficients_coefficients] at h
  have hh : metricMatrix g *ᵥ (fun k => christoffel g k i j) = koszul g i j := by
    change metricMatrix g *ᵥ (inverseMetric g *ᵥ koszul g i j) = _
    rw [Matrix.mulVec_mulVec,metricMatrix_inverse_mul,Matrix.one_mulVec]
  rw [hh] at h
  exact (congrFun h k).symm

/-- The actual Levi-Civita connection on the complete smooth-field space. -/
def leviCivita (g : Metric U) : Connection U := ofCoefficients (christoffel g)

theorem leviCivita_coefficients (g : Metric U) :
    coefficients (leviCivita g) = christoffel g := ofCoefficients_coefficients _

/-- Math Workspace anchor: h-147e3bbcd07be10e
The constructed connection satisfies the real torsion-free and compatibility
laws on all smooth fields. -/
theorem leviCivita_properties (g : Metric U) :
    TorsionFree (leviCivita g) ∧ MetricCompatible (leviCivita g) (metricTensor g) := by
  constructor
  · apply (torsion_iff _).mpr
    rw [leviCivita_coefficients]
    exact fun i j k => christoffel_symm g k i j
  · apply (compatibility_iff _ _).mpr
    intro i j k
    change _ = lowered (ofCoefficients (christoffel g)) _ i j k +
      lowered (ofCoefficients (christoffel g)) _ i k j
    rw [christoffel_lowered,christoffel_lowered]
    exact (koszul_compatibility g i j k).symm

private theorem lowered_symm (c : Connection U) (g : Metric U) (h : TorsionFree c)
    (i j k : Fin n) :
    lowered c (metricTensor g) i j k = lowered c (metricTensor g) j i k := by
  rw [lowered_formula,lowered_formula]
  simp only [(torsion_iff c).mp h i j]

/-- The three metric compatibility equations and torsion symmetry force the
source Koszul expression, before solving the matrix system. -/
theorem lowered_forced (c : Connection U) (g : Metric U) (ht : TorsionFree c)
    (hc : MetricCompatible c (metricTensor g)) (i j k : Fin n) :
    lowered c (metricTensor g) i j k = koszul g i j k := by
  have h := (compatibility_iff c (metricTensor g)).mp hc
  have h1 := h i j k
  have h2 := h j i k
  have h3 := h k i j
  rw [← lowered_symm c g ht i j k] at h2
  rw [← lowered_symm c g ht i k j] at h3
  rw [← lowered_symm c g ht j k i] at h3
  change partialD i (metricMatrix g j k) =
    lowered c (metricTensor g) i j k + lowered c (metricTensor g) i k j at h1
  change partialD j (metricMatrix g i k) =
    lowered c (metricTensor g) i j k + lowered c (metricTensor g) j k i at h2
  change partialD k (metricMatrix g i j) =
    lowered c (metricTensor g) i k j + lowered c (metricTensor g) j k i at h3
  unfold koszul
  rw [h1,h2,h3]
  calc
    _ = (halfScalar U + halfScalar U) * lowered c (metricTensor g) i j k := by rw [halfScalar_twice,one_mul]
    _ = _ := by ring

/-- Math Workspace anchor: h-147e3bbcd07be10e
Every compatible torsion-free connection has exactly the same coefficients:
solve the true smooth matrix system by its proven inverse. -/
theorem christoffel_forced (c : Connection U) (g : Metric U)
    (ht : TorsionFree c) (hc : MetricCompatible c (metricTensor g)) :
    coefficients c = christoffel g := by
  funext k i j
  have h := raised_lowered c g i j
  have hA : lowered c (metricTensor g) i j = koszul g i j :=
    funext (lowered_forced c g ht hc i j)
  rw [hA] at h
  have H := congrArg (fun v => inverseMetric g *ᵥ v) h
  change inverseMetric g *ᵥ (metricMatrix g *ᵥ (fun k => coefficients c k i j)) =
    inverseMetric g *ᵥ koszul g i j at H
  rw [Matrix.mulVec_mulVec,inverseMetric_mul,Matrix.one_mulVec] at H
  exact congrFun H k

/-- Math Workspace anchor: h-147e3bbcd07be10e
Theorem 8.5: among all genuine connections on the open coordinate domain,
there exists exactly one which is torsion-free and metric compatible. -/
theorem existsUnique_leviCivita (g : Metric U) :
    ∃! c : Connection U, TorsionFree c ∧ MetricCompatible c (metricTensor g) := by
  refine ⟨leviCivita g,leviCivita_properties g,?_⟩
  intro c hc
  apply coefficients_injective
  rw [leviCivita_coefficients,christoffel_forced c g hc.1 hc.2]

end
end MathLibrary.DifferentialGeometry.LeviCivita
