import MathLibrary.DifferentialGeometry.CotangentOneForms
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace MathLibrary.DifferentialGeometry.RiemannianMetrics
open Set Manifold ChartedSpace IsManifold Module Matrix
open scoped Matrix BigOperators ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ ι) M]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ M]

abbrev Model := EuclideanSpace ℝ ι

/-- Math Workspace anchor: h-6e5a4827463e9d58
A genuine real bilinear form on the actual curve-quotient tangent space. -/
abbrev TangentBilin (p : M) := LinearMap.BilinForm ℝ (Tangent (EuclideanSpace ℝ ι) p)

abbrev BilinField := ∀ p : M, TangentBilin (ι := ι) p

/-- The source only needs a field on a chart, so arbitrary values off a given domain
can be extended by zero without imposing assumptions there. -/
noncomputable def extendField (U : Set M)
    (b : ∀ p : U, TangentBilin (ι := ι) (p : M)) : BilinField (ι := ι) (M := M) := by
  classical
  exact fun p => if hp : p ∈ U then b ⟨p,hp⟩ else 0

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem extendField_on {U : Set M}
    (b : ∀ p : U, TangentBilin (ι := ι) (p : M)) (p : U) :
    extendField U b p = b p := by
  simp [extendField,p.property]

variable {e f : OpenPartialHomeomorph M (Model (ι := ι))}

noncomputable def matrixOf {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrix (coordBasis he hp) b

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem matrix_apply {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) (i j : ι) :
    matrixOf b he hp i j = b (coordBasis he hp i) (coordBasis he hp j) := by
  simp [matrixOf]

noncomputable def column {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (v : Tangent (Model (ι := ι)) p) : ι → ℝ :=
  fun i => coordinateLinearEquiv he hp v i

private theorem repr_column {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (v : Tangent (Model (ι := ι)) p) (i : ι) :
    (coordBasis he hp).repr v i = column he hp v i := by
  rw [← Basis.dualBasis_apply]
  exact dx_component he hp i v

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem column_bijective {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    Function.Bijective (column he hp) := by
  have H : column he hp = (coordBasis he hp).equivFun := by
    funext v i
    exact (repr_column he hp v i).symm
  rw [H]
  exact (coordBasis he hp).equivFun.bijective

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem column_zero {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    column he hp (0 : Tangent (Model (ι := ι)) p) = 0 := by
  funext i
  simp [column]

/-- Math Workspace anchor: h-6e5a4827463e9d58
The matrix multiplication reads the original two actual quotient tangents. -/
theorem bilin_reading {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (v w : Tangent (Model (ι := ι)) p) :
    b v w = column he hp v ⬝ᵥ (matrixOf b he hp) *ᵥ column he hp w := by
  rw [matrixOf,b.apply_eq_dotProduct_toMatrix_mulVec (coordBasis he hp)]
  simp only [dotProduct,Matrix.mulVec,repr_column]

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem bilin_reading_sum {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (v w : Tangent (Model (ι := ι)) p) :
    b v w = ∑ i, ∑ j, column he hp v i * matrixOf b he hp i j * column he hp w j := by
  rw [bilin_reading b he hp v w]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem symmetry_iff {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    (∀ v w, b v w = b w v) ↔ (matrixOf b he hp).IsSymm := by
  constructor
  · intro h
    exact Matrix.IsSymm.ext (fun i j => by rw [matrix_apply,matrix_apply,h])
  · intro h v w
    rw [bilin_reading_sum b he hp v w,bilin_reading_sum b he hp w v]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [h.apply i j]
    ring

/-- Math Workspace anchor: h-6e5a4827463e9d58
Strict positivity of the quadratic expression alone, before imposing symmetry. -/
theorem quadratic_positivity_iff {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    (∀ v, v ≠ 0 → 0 < b v v) ↔
    (∀ V : ι → ℝ, V ≠ 0 → 0 < V ⬝ᵥ (matrixOf b he hp) *ᵥ V) := by
  have H := column_bijective he hp
  constructor
  · intro h V hV
    obtain ⟨v,rfl⟩ := H.2 V
    have hv : v ≠ 0 := fun heq => hV (heq ▸ column_zero he hp)
    rw [← bilin_reading b he hp v v]
    exact h v hv
  · intro h v hv
    rw [bilin_reading b he hp v v]
    exact h _ (fun h0 => hv (H.1 (h0.trans (column_zero he hp).symm)))

/-- Math Workspace anchor: h-6e5a4827463e9d58
Mathlib's positive definite matrix notion also includes symmetry. -/
theorem posDef_iff {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    ((∀ v w, b v w = b w v) ∧ (∀ v, v ≠ 0 → 0 < b v v)) ↔
      (matrixOf b he hp).PosDef := by
  rw [symmetry_iff b he hp,quadratic_positivity_iff b he hp,Matrix.posDef_iff_dotProduct_mulVec]
  have hs : (matrixOf b he hp).IsSymm ↔ (matrixOf b he hp).IsHermitian := by
    constructor
    · intro h
      ext i j
      simpa only [Matrix.conjTranspose_apply,star_trivial] using h.apply i j
    · intro h
      apply Matrix.IsSymm.ext
      intro i j
      simpa only [Matrix.conjTranspose_apply,star_trivial] using congrArg (fun M : Matrix ι ι ℝ => M i j) h
  simp only [hs,star_trivial]

/-- The actual chart coordinate coefficient at an image point. Off the chart target
no regularity is imposed. -/
noncomputable def chartCoeff (b : BilinField (ι := ι) (M := M))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (i j : ι)
    (x : Model (ι := ι)) : ℝ := by
  classical
  exact if hx : x ∈ e.target then matrixOf (b (e.symm x)) he (e.map_target hx) i j else 0

/-- Math Workspace anchor: h-6e5a4827463e9d58
The coefficient function is exactly bᵢⱼ ∘ x⁻¹, including at every chart image. -/
theorem chartCoeff_at (b : BilinField (ι := ι) (M := M))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M)
    {p : M} (hp : p ∈ e.source) (i j : ι) :
    chartCoeff b he i j (e p) = matrixOf (b p) he hp i j := by
  classical
  rw [chartCoeff,dif_pos (e.map_source hp)]
  have H : ∀ (q : M) (hq : q ∈ e.source), q = p →
      matrixOf (b q) he hq i j = matrixOf (b p) he hp i j := by
    intro q hq h
    subst q
    rfl
  exact H _ _ (e.left_inv hp)

/-- Actual pair of tangent vectors over the same base point, expressed in the
chart by (x,V,W). -/
noncomputable def chartValue (b : BilinField (ι := ι) (M := M))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M)
    (z : Model (ι := ι) × Model (ι := ι) × Model (ι := ι)) : ℝ := by
  classical
  exact if hx : z.1 ∈ e.target then
    b (e.symm z.1) ((coordinateLinearEquiv he (e.map_target hx)).symm z.2.1)
      ((coordinateLinearEquiv he (e.map_target hx)).symm z.2.2)
    else 0

def pairDomain (e : OpenPartialHomeomorph M (Model (ι := ι))) :
    Set (Model (ι := ι) × Model (ι := ι) × Model (ι := ι)) := Prod.fst ⁻¹' e.target

def SmoothChart (b : BilinField (ι := ι) (M := M))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) : Prop :=
  ContDiffOn ℝ ∞ (chartValue b he) (pairDomain e)

def SmoothBilinField (b : BilinField (ι := ι) (M := M)) : Prop :=
  ∀ (e : OpenPartialHomeomorph M (Model (ι := ι)))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M), SmoothChart b he

/-- Math Workspace anchor: h-6e5a4827463e9d58
A genuine Riemannian metric, with smooth readings on the genuine same-base
pair of tangent vectors, and pointwise symmetric positive bilinear forms. -/
structure RiemannianMetric where
  bilinear : BilinField (ι := ι) (M := M)
  symmetric : ∀ p v w, bilinear p v w = bilinear p w v
  positive : ∀ p v, v ≠ 0 → 0 < bilinear p v v
  smooth : SmoothBilinField bilinear

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem chartValue_formula (b : BilinField (ι := ι) (M := M))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M)
    {z : Model (ι := ι) × Model (ι := ι) × Model (ι := ι)} (hz : z ∈ pairDomain e) :
    chartValue b he z = ∑ i, ∑ j, z.2.1 i * chartCoeff b he i j z.1 * z.2.2 j := by
  classical
  change z.1 ∈ e.target at hz
  rw [chartValue,dif_pos hz,bilin_reading_sum _ he (e.map_target hz)]
  simp [column,chartCoeff,hz]

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem chartValue_on_basis (b : BilinField (ι := ι) (M := M))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M)
    {x : Model (ι := ι)} (hx : x ∈ e.target) (i j : ι) :
    chartValue b he (x,EuclideanSpace.basisFun ι ℝ i,EuclideanSpace.basisFun ι ℝ j) =
      chartCoeff b he i j x := by
  classical
  rw [chartValue,dif_pos hx,chartCoeff,dif_pos hx,matrix_apply]
  rw [← coordBasis_component he (e.map_target hx) i,← coordBasis_component he (e.map_target hx) j]
  simp

/-- Math Workspace anchor: h-6e5a4827463e9d58
Source's exact local smoothness criterion, in both directions. -/
theorem smooth_chart_iff (b : BilinField (ι := ι) (M := M))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) :
    SmoothChart b he ↔ ∀ i j, ContDiffOn ℝ ∞ (chartCoeff b he i j) e.target := by
  constructor
  · intro H i j
    let A : Model (ι := ι) → Model (ι := ι) × Model (ι := ι) × Model (ι := ι) :=
      fun x => (x,EuclideanSpace.basisFun ι ℝ i,EuclideanSpace.basisFun ι ℝ j)
    have HA : ContDiff ℝ ∞ A := contDiff_id.prodMk contDiff_const
    have Hc := H.comp HA.contDiffOn (fun _ hx => hx)
    exact Hc.congr (fun x hx => (chartValue_on_basis b he hx i j).symm)
  · intro H
    have Hi (i : ι) :
        ContDiff ℝ ∞ (fun z : Model (ι := ι) × Model (ι := ι) × Model (ι := ι) => z.2.1 i) :=
      (EuclideanSpace.proj i : Model (ι := ι) →L[ℝ] ℝ).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have Hj (j : ι) :
        ContDiff ℝ ∞ (fun z : Model (ι := ι) × Model (ι := ι) × Model (ι := ι) => z.2.2 j) :=
      (EuclideanSpace.proj j : Model (ι := ι) →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)
    have Hij (i j : ι) : ContDiffOn ℝ ∞ (fun z => chartCoeff b he i j z.1) (pairDomain e) :=
      (H i j).comp contDiff_fst.contDiffOn (fun _ hz => hz)
    have Hs : ContDiffOn ℝ ∞
        (fun z : Model (ι := ι) × Model (ι := ι) × Model (ι := ι) =>
          ∑ i, ∑ j, z.2.1 i * chartCoeff b he i j z.1 * z.2.2 j) (pairDomain e) :=
      ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => ((Hi i).contDiffOn.mul (Hij i j)).mul (Hj j).contDiffOn))
    exact Hs.congr (fun z hz => chartValue_formula b he hz)

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem smooth_field_iff (b : BilinField (ι := ι) (M := M)) :
    SmoothBilinField b ↔ ∀ (e : OpenPartialHomeomorph M (Model (ι := ι)))
      (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (i j : ι),
        ContDiffOn ℝ ∞ (chartCoeff b he i j) e.target :=
  ⟨fun H e he => (smooth_chart_iff b he).mp (H e he),
   fun H e he => (smooth_chart_iff b he).mpr (H e he)⟩

/-- Math Workspace anchor: h-6e5a4827463e9d58 -/
theorem metric_matrix_posDef (g : RiemannianMetric (ι := ι) (M := M))
    {p : M} (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    (matrixOf (g.bilinear p) he hp).PosDef :=
  (posDef_iff _ he hp).mp ⟨g.symmetric p,g.positive p⟩

/-- Math Workspace anchor: h-6e5a4827463e9d58
The tensor products of actual coordinate covectors, evaluated bilinearly. -/
theorem tensor_expansion {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (v w : Tangent (Model (ι := ι)) p) :
    b v w = ∑ i, ∑ j, matrixOf b he hp i j * (dx he hp i v * dx he hp j w) := by
  rw [bilin_reading_sum b he hp v w]
  simp only [column,dx_component]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- Math Workspace anchor: h-226f545ff3e47485
The true Jacobian is the transition matrix between the actual two tangent bases. -/
theorem jacobian_basis {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (Matrix.of (jacobian e f p) : Matrix ι ι ℝ) = (coordBasis he hp).toMatrix (coordBasis hf hq) := by
  ext i j
  rw [Basis.toMatrix_apply,repr_column,column,← dx_component,dx_on_other_basis he hp hf hq]
  rfl

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem jacobian_inverse {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (Matrix.of (jacobian e f p) : Matrix ι ι ℝ) * Matrix.of (jacobian f e p) = 1 ∧
      (Matrix.of (jacobian f e p) : Matrix ι ι ℝ) * Matrix.of (jacobian e f p) = 1 := by
  rw [jacobian_basis he hp hf hq,jacobian_basis hf hq he hp]
  exact ⟨Basis.toMatrix_mul_toMatrix_flip _ _,Basis.toMatrix_mul_toMatrix_flip _ _⟩

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem jacobian_det_ne_zero {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (Matrix.of (jacobian e f p) : Matrix ι ι ℝ).det ≠ 0 := by
  have H := congrArg Matrix.det (jacobian_inverse he hp hf hq).1
  rw [Matrix.det_mul,Matrix.det_one] at H
  intro hz
  rw [hz,zero_mul] at H
  exact zero_ne_one H

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem column_change {p : M}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source)
    (v : Tangent (Model (ι := ι)) p) :
    column he hp v = (Matrix.of (jacobian e f p) : Matrix ι ι ℝ) *ᵥ column hf hq v := by
  funext i
  simpa [column,Matrix.mulVec,dotProduct] using vector_component_change he hp hf hq v i

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem matrix_change {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    matrixOf b hf hq =
      (Matrix.of (jacobian e f p) : Matrix ι ι ℝ)ᵀ * matrixOf b he hp * Matrix.of (jacobian e f p) := by
  rw [jacobian_basis he hp hf hq,matrixOf,matrixOf]
  exact (b.toMatrix_mul_basis_toMatrix (coordBasis he hp) (coordBasis hf hq)).symm

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem determinant_change {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (matrixOf b hf hq).det =
      (Matrix.of (jacobian e f p) : Matrix ι ι ℝ).det^2 * (matrixOf b he hp).det := by
  rw [matrix_change b he hp hf hq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem singularity_invariant {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (matrixOf b hf hq).det = 0 ↔ (matrixOf b he hp).det = 0 := by
  rw [determinant_change b he hp hf hq,mul_eq_zero]
  simp [jacobian_det_ne_zero he hp hf hq]

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem invertibility_invariant {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    IsUnit (matrixOf b hf hq) ↔ IsUnit (matrixOf b he hp) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,isUnit_iff_ne_zero]
  exact not_congr (singularity_invariant b he hp hf hq)

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem symmetry_invariant {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (matrixOf b hf hq).IsSymm ↔ (matrixOf b he hp).IsSymm :=
  (symmetry_iff b hf hq).symm.trans (symmetry_iff b he hp)

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem quadratic_positivity_invariant {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (∀ V : ι → ℝ, V ≠ 0 → 0 < V ⬝ᵥ (matrixOf b hf hq) *ᵥ V) ↔
    (∀ V : ι → ℝ, V ≠ 0 → 0 < V ⬝ᵥ (matrixOf b he hp) *ᵥ V) :=
  (quadratic_positivity_iff b hf hq).symm.trans (quadratic_positivity_iff b he hp)

/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem positivity_invariant {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hq : p ∈ f.source) :
    (matrixOf b hf hq).PosDef ↔ (matrixOf b he hp).PosDef :=
  (posDef_iff b hf hq).symm.trans (posDef_iff b he hp)

/-- Math Workspace anchor: h-226f545ff3e47485
The source's left-radical definition of genuine degeneracy. -/
theorem degeneracy_iff {p : M} (b : TangentBilin (ι := ι) p)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : p ∈ e.source) :
    (∃ v, v ≠ 0 ∧ ∀ w, b v w = 0) ↔ (matrixOf b he hp).det = 0 := by
  have H : b.SeparatingLeft ↔ (matrixOf b he hp).det ≠ 0 :=
    LinearMap.separatingLeft_iff_det_ne_zero (coordBasis he hp)
  constructor
  · rintro ⟨v,hv,hw⟩
    by_contra hn
    exact hv ((H.mpr hn) v hw)
  · intro hd
    have hnot : ¬ b.SeparatingLeft := fun h => (H.mp h) hd
    unfold LinearMap.SeparatingLeft at hnot
    push Not at hnot
    obtain ⟨v,hw,hv⟩ := hnot
    exact ⟨v,hv,hw⟩

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-226f545ff3e47485 -/
theorem metric_nondegenerate (g : RiemannianMetric (ι := ι) (M := M)) (p : M) :
    ¬ ∃ v, v ≠ 0 ∧ ∀ w, g.bilinear p v w = 0 := by
  rintro ⟨v,hv,H⟩
  exact (ne_of_gt (g.positive p v hv)) (H v)

end MathLibrary.DifferentialGeometry.RiemannianMetrics
