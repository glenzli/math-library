import MathLibrary.DifferentialGeometry.RicciCurvature
import MathLibrary.DifferentialGeometry.WeightedDimensionSquare

namespace MathLibrary.DifferentialGeometry.IntegralWarpTrace
open Set Manifold ChartedSpace IsManifold TopologicalSpace Matrix Module
open scoped ContDiff Manifold Topology Matrix BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CurvatureSymmetries (extendTangent extendTangent_value)
open MathLibrary.DifferentialGeometry.RicciCurvature (MetricON metric_basis_repr)
noncomputable section
section Chart
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

/-- Actual smooth gradient field in a genuine metric chart, with the
inverse of the metric and ordinary derivatives of the actual function. -/
def gradientField (g : Metric U) (u : Scalar U) : CoordinateConnection.Field U :=
  inverseMetric g *ᵥ (fun i=>partialD i u)

theorem grad_equation (g : Metric U) (u : Scalar U) :
    metricMatrix g *ᵥ gradientField g u=fun i=>partialD i u := by
  rw [gradientField,Matrix.mulVec_mulVec,metricMatrix_inverse_mul,Matrix.one_mulVec]

/-- The field really is the metric-dual of the actual differential. -/
theorem gradient_pair (g : Metric U) (u : Scalar U) (p : U)
    (v : Tangent (Euclidean n) p) :
    g.bilinear p (realize (gradientField g u) p) v=dFunction u u.contMDiff p v := by
  let X := extendTangent p v
  have H : pairing (metricTensor g) (gradientField g u) X=direction X u := by
    unfold pairing direction
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    calc
      (∑ j,metricCoeff (metricTensor g) j k * gradientField g u j * X k) =
          (metricMatrix g *ᵥ gradientField g u) k * X k := by
        simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,metricMatrix_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [metricCoeff_symm (metricTensor g) j k]
      _ = X k * partialD k u := by rw [grad_equation]; ring
  have HE := congrArg (fun h : Scalar U=>h p) H
  change pairing (metricTensor g) (gradientField g u) X p=direction X u p at HE
  rw [pairing_actual,direction_actual,extendTangent_value] at HE
  exact HE

/-- Actual covariant derivative of the true gradient, in the genuine
Levi–Civita connection. The linear endomorphism is the metric-raised
Hessian at the point, computed on the actual coordinate tangent basis. -/
def hessianEndo (g : Metric U) (u : Scalar U) (p : U) :
    Tangent (Euclidean n) p→ₗ[ℝ]Tangent (Euclidean n) p :=
  (tangentBasis p).constr ℝ (fun i=>
    realize ((leviCivita g).nabla (unit i) (gradientField g u)) p)

theorem hessian_on_coordinate (g : Metric U) (u : Scalar U) (p : U) (i : Fin n) :
    hessianEndo g u p (tangentBasis p i)=
      realize ((leviCivita g).nabla (unit i) (gradientField g u)) p := by
  rw [hessianEndo,Basis.constr_basis]

def hessianPair (g : Metric U) (u : Scalar U) (p : U)
    (v w : Tangent (Euclidean n) p) : ℝ :=
  g.bilinear p (hessianEndo g u p v) w

def laplacian (g : Metric U) (u : Scalar U) (p : U) : ℝ :=
  LinearMap.trace ℝ (Tangent (Euclidean n) p) (hessianEndo g u p)

def drift (g : Metric U) (f u : Scalar U) (p : U) : ℝ :=
  g.bilinear p (realize (gradientField g f) p) (realize (gradientField g u) p)

theorem drift_actual (g : Metric U) (f u : Scalar U) (p : U) :
    drift g f u p=dFunction f f.contMDiff p (realize (gradientField g u) p) :=
  gradient_pair g f p _

/-- The actual raised Hessian matrix in any orthonormal basis of the
actual tangent space. Its trace computes the true Laplacian. -/
def hessianMatrix (g : Metric U) (u : Scalar U) (p : U)
    (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix b b (hessianEndo g u p)

theorem matrix_read (g : Metric U) (u : Scalar U) (p : U)
    (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) (hb : MetricON g p b)
    (i j : Fin n) :
    hessianMatrix g u p b i j=hessianPair g u p (b j) (b i) := by
  rw [hessianMatrix,LinearMap.toMatrix_apply,metric_basis_repr g p b hb]
  rfl

theorem laplacian_trace (g : Metric U) (u : Scalar U) (p : U)
    (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) :
    laplacian g u p=Matrix.trace (hessianMatrix g u p b) := by
  rw [laplacian,LinearMap.trace_eq_matrix_trace ℝ b]
  rfl

def hessianNormSq (g : Metric U) (u : Scalar U) (p : U)
    (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) : ℝ :=
  ∑ i,∑ j,(hessianPair g u p (b j) (b i))^2

theorem norm_matrix (g : Metric U) (u : Scalar U) (p : U)
    (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) (hb : MetricON g p b) :
    hessianNormSq g u p b=∑ i,∑ j,(hessianMatrix g u p b i j)^2 := by
  unfold hessianNormSq
  simp_rw [matrix_read g u p b hb]

end Chart

/-- The block formula of §52.4 in a metric-orthonormal adapted frame:
horizontal Hessian, zero mixed terms and repeated vertical eigenvalue
`−⟨grad f,grad u⟩/k`. Only the precise earlier geometric formula is an
antecedent; none of the requested numerical values are premises. -/
def splitHessian (B : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>
    if hi : i.val<2 then
      if hj : j.val<2 then B ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
    else if j.val<2 then 0 else if i=j then -d/3 else 0

theorem split_trace (B : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) :
    Matrix.trace (splitHessian B d)=Matrix.trace B-d := by
  simp [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_succ,splitHessian]
  ring

def vertical (i : Fin 3) : Fin 5 := ⟨i.val+2,by omega⟩
theorem vertical_not_horizontal (i : Fin 3) : ¬(vertical i).val<2 := by
  simp [vertical]

theorem vertical_column (B : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (i : Fin 3) (j : Fin 5) :
    splitHessian B d j (vertical i)=if j=vertical i then -d/3 else 0 := by
  by_cases hj : j=vertical i
  · subst j
    simp only [splitHessian,dif_neg (vertical_not_horizontal i),if_neg (vertical_not_horizontal i)]
  · by_cases h : j.val<2
    · simp only [splitHessian,dif_pos h,dif_neg (vertical_not_horizontal i),if_neg hj]
    · simp only [splitHessian,dif_neg h,if_neg (vertical_not_horizontal i),if_neg hj]

theorem pure_split : splitHessian ((2:ℝ) • (1:Matrix (Fin 2) (Fin 2) ℝ)) (-6)=
    (2:ℝ) • (1:Matrix (Fin 5) (Fin 5) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [splitHessian,Matrix.smul_apply,Matrix.one_apply]

section Source
variable {V : Opens (Euclidean 2)} {W : Opens (Euclidean 5)}
  [Nonempty ↥V] [Nonempty ↥W]
variable (g : Metric V) (G : Metric W) (f u : Scalar V) (ū : Scalar W)
  (p : V) (q : W)
variable (b : Basis (Fin 2) ℝ (Tangent (Euclidean 2) p))
  (B : Basis (Fin 5) ℝ (Tangent (Euclidean 5) q))

/-- A direct specialization of the source's pre-exercise warped-product
Hessian block theorem (52.8), for the actual coordinate LC Hessians in
the true adapted orthonormal frames. No general global warped-product
connection construction or proof of (52.8) is asserted here. -/
def SourceBlock : Prop :=
  hessianMatrix G ū q B=splitHessian (hessianMatrix g u p b) (drift g f u p)

theorem vertical_eigen (Hs : SourceBlock g G f u ū p q b B)
    (Hd : drift g f u p= -6) (i : Fin 3) :
    hessianEndo G ū q (B (vertical i))=(2:ℝ) • B (vertical i) := by
  apply B.repr.injective
  ext j
  rw [← LinearMap.toMatrix_apply,← show hessianMatrix G ū q B j (vertical i)=
    LinearMap.toMatrix B B (hessianEndo G ū q) j (vertical i) from rfl,
    Hs,vertical_column,Hd]
  by_cases hj : j=vertical i <;> norm_num [hj,Basis.repr_self,smul_eq_mul,eq_comm]

theorem total_laplacian (Hs : SourceBlock g G f u ū p q b B)
    (Hl : laplacian g u p=4) (Hd : drift g f u p= -6) :
    laplacian G ū q=10 := by
  rw [laplacian_trace G ū q B,Hs,split_trace,←laplacian_trace g u p b,Hl,Hd]
  norm_num

theorem pure_matrix (hb : MetricON g p b)
    (Hs : SourceBlock g G f u ū p q b B) (Hd : drift g f u p= -6)
    (Hp : ∀ v w,hessianPair g u p v w=2*g.bilinear p v w) :
    hessianMatrix G ū q B=(2:ℝ) • (1:Matrix (Fin 5) (Fin 5) ℝ) := by
  have hbase : hessianMatrix g u p b=(2:ℝ) • (1:Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [matrix_read g u p b hb,Hp,hb]
    by_cases hij : i=j <;> simp [hij,eq_comm]
  rw [Hs,hbase,Hd,pure_split]

theorem all_eigen (hb : MetricON g p b)
    (Hs : SourceBlock g G f u ū p q b B) (Hd : drift g f u p= -6)
    (Hp : ∀ v w,hessianPair g u p v w=2*g.bilinear p v w)
    (v : Tangent (Euclidean 5) q) :
    hessianEndo G ū q v=(2:ℝ) • v := by
  have H : hessianEndo G ū q=(2:ℝ) • LinearMap.id := by
    apply (LinearMap.toMatrix B B).injective
    change hessianMatrix G ū q B=_
    rw [pure_matrix g G f u ū p q b B hb Hs Hd Hp]
    simp
  rw [H,LinearMap.smul_apply,LinearMap.id_apply]

theorem pure_norm (hb : MetricON g p b) (hB : MetricON G q B)
    (Hs : SourceBlock g G f u ū p q b B) (Hd : drift g f u p= -6)
    (Hp : ∀ v w,hessianPair g u p v w=2*g.bilinear p v w) :
    hessianNormSq G ū q B=20 := by
  rw [norm_matrix G ū q B hB,pure_matrix g G f u ū p q b B hb Hs Hd Hp]
  norm_num [Fin.sum_univ_succ,Matrix.smul_apply,Matrix.one_apply]

/-- Math Workspace anchor: h-5f7f3b0c98320377
Complete original conditional point exercise: the actual Laplacian,
each of the three vertical raised-Hessian eigenvectors, and, under the
additional pure-trace hypothesis, the whole true raised Hessian and
Hilbert–Schmidt equality. The source block formula is stated explicitly
as the previously derived geometric antecedent. -/
theorem original_exercise (hb : MetricON g p b) (hB : MetricON G q B)
    (Hs : SourceBlock g G f u ū p q b B)
    (Hl : laplacian g u p=4) (Hd : drift g f u p= -6) :
    laplacian G ū q=10 ∧
    (∀ i : Fin 3,hessianEndo G ū q (B (vertical i))=(2:ℝ) • B (vertical i)) ∧
    ((∀ v w,hessianPair g u p v w=2*g.bilinear p v w) →
      (∀ v,hessianEndo G ū q v=(2:ℝ) • v) ∧
      hessianNormSq G ū q B=20 ∧
      hessianNormSq G ū q B=(laplacian G ū q)^2/5) := by
  have H := total_laplacian g G f u ū p q b B Hs Hl Hd
  refine ⟨H,vertical_eigen g G f u ū p q b B Hs Hd,?_⟩
  intro Hp
  have Hn := pure_norm g G f u ū p q b B hb hB Hs Hd Hp
  exact ⟨all_eigen g G f u ū p q b B hb Hs Hd Hp,Hn,by rw [Hn,H]; norm_num⟩

end Source
end
end MathLibrary.DifferentialGeometry.IntegralWarpTrace
