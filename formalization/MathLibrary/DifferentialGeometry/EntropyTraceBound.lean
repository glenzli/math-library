import MathLibrary.DifferentialGeometry.EntropyDensityScale
import MathLibrary.DifferentialGeometry.RicciCurvature
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace MathLibrary.DifferentialGeometry.EntropyTraceBound
open Set Filter MeasureTheory Module Manifold ChartedSpace IsManifold TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms (coordBasis)
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean)
open MathLibrary.DifferentialGeometry.EntropyDensityScale (heatMeasure density density_exp density_pos)

noncomputable section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
    [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]
local notation "TensorField" => BilinField (ι:=Fin n) (M:=M)
variable (g : RiemannianMetric (ι:=Fin n) (M:=M))

def pointBasis (p : M) : Basis (Fin n) ℝ (Tangent (Euclidean n) p) :=
  coordBasis (chart_mem_maximalAtlas p) (mem_chart_source (Euclidean n) p)

local instance pointFinite (p : M) : Module.Finite ℝ (Tangent (Euclidean n) p) :=
  Module.Finite.of_basis (pointBasis p)

theorem point_dim (p : M) : finrank ℝ (Tangent (Euclidean n) p)=n := by
  simpa using Module.finrank_eq_card_basis (pointBasis p)

def Symmetric (B : TensorField) : Prop := ∀ p u v,B p u v=B p v u

theorem metric_nondegenerate (p : M) : (g.bilinear p).Nondegenerate := by
  constructor
  · intro u H
    by_contra hu
    exact (g.positive p u hu).ne' (H u)
  · intro v H
    by_contra hv
    exact (g.positive p v hv).ne' (H v)

/-- Raise an actual covariant tensor's index with the genuine
positive definite metric on the actual curve-quotient tangent. -/
def raised (B : TensorField) (p : M) : Tangent (Euclidean n) p→ₗ[ℝ]Tangent (Euclidean n) p :=
  (B p).symmCompOfNondegenerate (g.bilinear p) (metric_nondegenerate g p)

theorem raised_read (B : TensorField) (p : M) (u v : Tangent (Euclidean n) p) :
    g.bilinear p (raised g B p u) v=B p u v :=
  LinearMap.BilinForm.symmCompOfNondegenerate_left_apply _ _ _ _

theorem raised_unique (B : TensorField) (p : M) (L : Tangent (Euclidean n) p→ₗ[ℝ]Tangent (Euclidean n) p)
    (H : ∀ u v,g.bilinear p (L u) v=B p u v) : L=raised g B p := by
  ext u
  have HH : L u-raised g B p u=0 := by
    apply (metric_nondegenerate g p).1
    intro v
    rw [map_sub,LinearMap.sub_apply,H,raised_read,sub_self]
  exact sub_eq_zero.mp HH

def traceRead (B : TensorField) (p : M) : ℝ :=
  LinearMap.trace ℝ (Tangent (Euclidean n) p) (raised g B p)

def normRead (B : TensorField) (p : M) : ℝ :=
  LinearMap.trace ℝ (Tangent (Euclidean n) p) ((raised g B p).comp (raised g B p))

/-- Genuine inner-product structure from the metric, used only
pointwise to select an orthonormal tangent basis. -/
@[implicit_reducible] def metricCore (p : M) : InnerProductSpace.Core ℝ (Tangent (Euclidean n) p) where
  inner := fun x y=>g.bilinear p x y
  conj_inner_symm x y := by simpa using g.symmetric p y x
  re_inner_nonneg x := by
    change 0≤g.bilinear p x x
    by_cases h:x=0
    · simp [h]
    · exact (g.positive p x h).le
  add_left x y z := by simp [map_add,LinearMap.add_apply]
  smul_left x y r := by simp [map_smul,LinearMap.smul_apply,smul_eq_mul]
  definite x hx := by
    by_contra h
    exact (g.positive p x h).ne' hx

def MetricON (p : M) (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) : Prop :=
  ∀ i j,g.bilinear p (b i) (b j)=if i=j then 1 else 0

theorem exists_metric_basis (p : M) :
    ∃ b : Basis (Fin n) ℝ (Tangent (Euclidean n) p),MetricON g p b := by
  letI : InnerProductSpace.Core ℝ (Tangent (Euclidean n) p) := metricCore g p
  letI : NormedAddCommGroup (Tangent (Euclidean n) p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  letI : InnerProductSpace ℝ (Tangent (Euclidean n) p) :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (Tangent (Euclidean n) p))
  let b := (stdOrthonormalBasis ℝ (Tangent (Euclidean n) p)).reindex (finCongr (point_dim p))
  exact ⟨b.toBasis,orthonormal_iff_ite.mp b.orthonormal⟩

def metricBasis (p : M) : Basis (Fin n) ℝ (Tangent (Euclidean n) p) :=
  Classical.choose (exists_metric_basis g p)

theorem metricBasis_on (p : M) : MetricON g p (metricBasis g p) :=
  Classical.choose_spec (exists_metric_basis g p)

theorem basis_repr (p : M) (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p))
    (hb : MetricON g p b) (u : Tangent (Euclidean n) p) (i : Fin n) :
    b.repr u i=g.bilinear p u (b i) := by
  have H := congrArg (fun v=>g.bilinear p v (b i)) (b.sum_repr u)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at H
  unfold MetricON at hb
  simp_rw [hb] at H
  simpa [mul_ite] using H

theorem raised_matrix_read (B : TensorField) (p : M) (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p))
    (hb : MetricON g p b) (i j : Fin n) :
    LinearMap.toMatrix b b (raised g B p) i j=B p (b j) (b i) := by
  rw [LinearMap.toMatrix_apply,basis_repr g p b hb,raised_read]

theorem trace_basis (B : TensorField) (p : M) (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p))
    (hb : MetricON g p b) : traceRead g B p=∑ i,B p (b i) (b i) := by
  rw [traceRead,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  simp only [Matrix.diag_apply,raised_matrix_read g B p b hb]

/-- The trace of the square of a symmetric raised tensor is exactly
its genuine squared Hilbert–Schmidt norm in a true metric-ON basis. -/
theorem norm_basis (B : TensorField) (hB : Symmetric B) (p : M)
    (b : Basis (Fin n) ℝ (Tangent (Euclidean n) p)) (hb : MetricON g p b) :
    normRead g B p=∑ i,∑ j,(B p (b i) (b j))^2 := by
  rw [normRead,LinearMap.trace_eq_matrix_trace ℝ b,LinearMap.toMatrix_comp b b b,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,raised_matrix_read g B p b hb]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hB p (b j) (b i),pow_two]

theorem norm_nonneg (B : TensorField) (hB : Symmetric B) (p : M) : 0≤normRead g B p := by
  rw [norm_basis g B hB p (metricBasis g p) (metricBasis_on g p)]
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

theorem norm_zero_iff (B : TensorField) (hB : Symmetric B) (p : M) :
    normRead g B p=0 ↔ B p=0 := by
  let b := metricBasis g p
  rw [norm_basis g B hB p b (metricBasis_on g p)]
  constructor
  · intro H
    have H0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))).mp H
    have H1 (i j : Fin n) : B p (b i) (b j)=0 := by
      have HI := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)).mp
        (H0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
      nlinarith
    apply b.ext
    intro i
    apply b.ext
    intro j
    simpa using H1 i j
  · intro H
    simp [H]

def shift (B : TensorField) (c : ℝ) : TensorField := fun p=>B p-c • g.bilinear p

theorem shift_symmetric (B : TensorField) (hB : Symmetric B) (c : ℝ) : Symmetric (shift g B c) := by
  intro p u v
  simp only [shift,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hB p u v,g.symmetric p u v]

theorem shift_raised (B : TensorField) (c : ℝ) (p : M) :
    raised g (shift g B c) p=raised g B p-c • LinearMap.id := by
  symm
  apply raised_unique
  intro u v
  rw [LinearMap.sub_apply,map_sub,LinearMap.sub_apply,raised_read,LinearMap.smul_apply,LinearMap.id_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem trace_shift (B : TensorField) (c : ℝ) (p : M) :
    traceRead g (shift g B c) p=traceRead g B p-(n:ℝ)*c := by
  rw [traceRead,shift_raised,map_sub,map_smul,LinearMap.trace_id,point_dim,smul_eq_mul,traceRead]
  ring

theorem norm_shift (B : TensorField) (c : ℝ) (p : M) :
    normRead g (shift g B c) p=normRead g B p-2*c*traceRead g B p+(n:ℝ)*c^2 := by
  have H :
      (raised g B p-c • LinearMap.id).comp (raised g B p-c • LinearMap.id)=
      (raised g B p).comp (raised g B p)-(2*c) • raised g B p+c^2 • LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,map_sub,map_smul,smul_sub,smul_smul,pow_two]
    module
  rw [normRead,shift_raised,H,map_add,map_sub,map_smul,map_smul,LinearMap.trace_id,point_dim,
    smul_eq_mul,smul_eq_mul,normRead,traceRead]
  ring

theorem pointwise_bound (hn : 0<n) (B : TensorField) (hB : Symmetric B) (p : M) :
    (traceRead g B p)^2/(n:ℝ)≤normRead g B p := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have H := norm_nonneg g (shift g B (traceRead g B p/(n:ℝ)))
    (shift_symmetric g B hB _) p
  rw [norm_shift] at H
  have HI : normRead g B p-2*(traceRead g B p/(n:ℝ))*traceRead g B p+
      (n:ℝ)*(traceRead g B p/(n:ℝ))^2=
      normRead g B p-(traceRead g B p)^2/(n:ℝ) := by
    field_simp [hN.ne']
    ring
  rw [HI] at H
  linarith

theorem pointwise_equality (hn : 0<n) (B : TensorField) (hB : Symmetric B) (p : M) :
    (traceRead g B p)^2/(n:ℝ)=normRead g B p ↔
      B p=(traceRead g B p/(n:ℝ)) • g.bilinear p := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have H : normRead g (shift g B (traceRead g B p/(n:ℝ))) p=
      normRead g B p-(traceRead g B p)^2/(n:ℝ) := by
    rw [norm_shift]
    field_simp [hN.ne']
    ring
  have HH := norm_zero_iff g (shift g B (traceRead g B p/(n:ℝ))) (shift_symmetric g B hB _) p
  rw [H,sub_eq_zero,eq_comm] at HH
  constructor
  · intro h
    have Hzero := HH.mp h
    change B p-(traceRead g B p/(n:ℝ)) • g.bilinear p=0 at Hzero
    exact sub_eq_zero.mp Hzero
  · intro h
    apply HH.mpr
    change B p-(traceRead g B p/(n:ℝ)) • g.bilinear p=0
    exact sub_eq_zero.mpr h

section SmoothReadings

theorem shift_smooth (B : TensorField) (hB : SmoothBilinField B) (c : ℝ) :
    SmoothBilinField (shift g B c) := by
  rw [smooth_field_iff]
  intro e he i j
  have H : ContDiffOn ℝ ∞ (fun x=>chartCoeff B he i j x-c*chartCoeff g.bilinear he i j x) e.target :=
    ((smooth_field_iff B).mp hB e he i j).sub
    (contDiffOn_const.mul ((smooth_field_iff g.bilinear).mp g.smooth e he i j))
  apply H.congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,chartCoeff,dif_pos hx,matrix_apply,
    chartCoeff,dif_pos hx,matrix_apply]
  simp [shift,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]

/-- The shifted tensor's actual raised matrix in any compatible
chart is G^{-1} B, as follows from the actual metric pairing. -/
theorem raised_chart_matrix (B : TensorField) (hB : Symmetric B) {p : M}
    {e : OpenPartialHomeomorph M (Euclidean n)}
    (he : e∈maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M) (hp : p∈e.source) :
    LinearMap.toMatrix (coordBasis he hp) (coordBasis he hp) (raised g B p)=
      (matrixOf (g.bilinear p) he hp)⁻¹ * matrixOf (B p) he hp := by
  let b := coordBasis he hp
  have H : (g.bilinear p).compRight (raised g B p)=B p := by
    ext u v
    change g.bilinear p u (raised g B p v)=B p u v
    rw [g.symmetric p u,raised_read,hB p v u]
  have HM := congrArg (LinearMap.BilinForm.toMatrix b) H
  rw [LinearMap.BilinForm.toMatrix_compRight] at HM
  change matrixOf (g.bilinear p) he hp *
    LinearMap.toMatrix b b (raised g B p)=matrixOf (B p) he hp at HM
  have HU : IsUnit (matrixOf (g.bilinear p) he hp) :=
    (metric_matrix_posDef g he hp).isUnit
  rw [←HM,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp HU),one_mul]

def chartMatrix (B : TensorField) {e : OpenPartialHomeomorph M (Euclidean n)}
    (he : e∈maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M) (x : Euclidean n) :
      Matrix (Fin n) (Fin n) ℝ := fun i j=>chartCoeff B he i j x

theorem chart_matrix_at (B : TensorField) {e : OpenPartialHomeomorph M (Euclidean n)}
    (he : e∈maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M) {p : M} (hp : p∈e.source) :
    chartMatrix B he (e p)=matrixOf (B p) he hp := by
  ext i j
  exact chartCoeff_at B he hp i j

theorem chart_matrix_continuousAt (B : TensorField) (hB : SmoothBilinField B)
    {e : OpenPartialHomeomorph M (Euclidean n)}
    (he : e∈maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M) {p : M} (hp : p∈e.source) :
    ContinuousAt (fun q=>chartMatrix B he (e q)) p := by
  have HC : ContinuousAt e p := e.continuousOn.continuousAt (e.open_source.mem_nhds hp)
  change ContinuousAt (fun q=>fun i j=>chartCoeff B he i j (e q)) p
  exact continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr (fun j=>
    (((smooth_field_iff B).mp hB e he i j).continuousOn.continuousAt
      (e.open_target.mem_nhds (e.map_source hp))).comp HC))

theorem scalar_readings_continuous (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B) :
    Continuous (traceRead g B) ∧ Continuous (normRead g B) := by
  have H (p : M) :
      ContinuousAt (traceRead g B) p ∧ ContinuousAt (normRead g B) p := by
    let e := chartAt (Euclidean n) p
    have he : e∈maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M := chart_mem_maximalAtlas p
    have hp : p∈e.source := mem_chart_source (Euclidean n) p
    let G := fun q=>chartMatrix g.bilinear he (e q)
    let C := fun q=>chartMatrix B he (e q)
    have HG : ContinuousAt G p := chart_matrix_continuousAt g.bilinear g.smooth he hp
    have HC : ContinuousAt C p := chart_matrix_continuousAt B hS he hp
    have Hdet : (G p).det≠0 := by
      change (chartMatrix g.bilinear he (e p)).det≠0
      rw [chart_matrix_at g.bilinear he hp]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (metric_matrix_posDef g he hp).isUnit).ne_zero
    have HI : ContinuousAt (fun q=>(G q)⁻¹) p :=
      (continuousAt_matrix_inv (G p) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ Hdet)).comp HG
    let P := fun q=>(G q)⁻¹ * C q
    have HP : ContinuousAt P p := HI.mul HC
    have HE : ∀ᶠ q in 𝓝 p,
        traceRead g B q=Matrix.trace (P q) ∧ normRead g B q=Matrix.trace (P q*P q) := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      have HM : LinearMap.toMatrix (coordBasis he hq) (coordBasis he hq) (raised g B q)=P q := by
        rw [raised_chart_matrix g B hB he hq]
        change _=(chartMatrix g.bilinear he (e q))⁻¹*chartMatrix B he (e q)
        rw [chart_matrix_at g.bilinear he hq,chart_matrix_at B he hq]
      constructor
      · rw [traceRead,LinearMap.trace_eq_matrix_trace ℝ (coordBasis he hq),HM]
      · rw [normRead,LinearMap.trace_eq_matrix_trace ℝ (coordBasis he hq),LinearMap.toMatrix_comp (coordBasis he hq) (coordBasis he hq) (coordBasis he hq),HM]
    exact ⟨(continuous_id.matrix_trace.continuousAt.comp HP).congr_of_eventuallyEq (HE.mono fun _ h=>h.1),
      (continuous_id.matrix_trace.continuousAt.comp (HP.mul HP)).congr_of_eventuallyEq (HE.mono fun _ h=>h.2)⟩
  exact ⟨continuous_iff_continuousAt.mpr (fun p=>(H p).1),
    continuous_iff_continuousAt.mpr (fun p=>(H p).2)⟩

end SmoothReadings

section ActualMeasure
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
variable (ν : Measure M) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

def traceMean (B : TensorField) : ℝ := ∫ p,traceRead g B p ∂ν
def squaredMean (B : TensorField) : ℝ := ∫ p,normRead g B p ∂ν

theorem continuous_zero (F : M→ℝ) (hF : Continuous F) (hpos : ∀ p,0≤F p) :
    (∫ p,F p ∂ν)=0 ↔ ∀ p,F p=0 := by
  have hI : Integrable F ν := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · intro H p
    by_contra hp
    exact (integral_pos_of_integrable_nonneg_nonzero hF hI hpos hp).ne' H
  · intro H
    simp [H]

omit [ν.IsOpenPosMeasure] in
theorem integrated_shift (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B)
    (hMass : ν.real univ=1) (c : ℝ) :
    squaredMean g ν (shift g B c)=squaredMean g ν B-2*c*traceMean g ν B+(n:ℝ)*c^2 := by
  obtain ⟨ht,hq⟩ := scalar_readings_continuous g B hB hS
  have hI : Integrable (traceRead g B) ν := ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (normRead g B) ν := hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [squaredMean,norm_shift g B c]
  rw [integral_add (f:=fun p=>normRead g B p-2*c*traceRead g B p) (g:=fun _ : M=>(n:ℝ)*c^2)
    (hJ.sub (hI.const_mul _)) (integrable_const _),
    integral_sub (f:=normRead g B) (g:=fun p=>2*c*traceRead g B p) hJ (hI.const_mul _),
    integral_const_mul,integral_const,smul_eq_mul,hMass,one_mul,traceMean]

omit [ν.IsOpenPosMeasure] in
theorem first_integral_bound (hn : 0<n) (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B) :
    (∫ p,(traceRead g B p)^2 ∂ν)/(n:ℝ)≤squaredMean g ν B := by
  obtain ⟨ht,hq⟩ := scalar_readings_continuous g B hB hS
  have hI : Integrable (fun p=>(traceRead g B p)^2/(n:ℝ)) ν :=
    ((ht.pow 2).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (normRead g B) ν := hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←integral_div]
  exact integral_mono hI hJ (pointwise_bound g hn B hB)

theorem first_integral_equality (hn : 0<n) (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B) :
    (∫ p,(traceRead g B p)^2 ∂ν)/(n:ℝ)=squaredMean g ν B ↔
      ∀ p,B p=(traceRead g B p/(n:ℝ)) • g.bilinear p := by
  obtain ⟨ht,hq⟩ := scalar_readings_continuous g B hB hS
  have hC := hq.sub ((ht.pow 2).div_const (n:ℝ))
  have hI : Integrable (fun p=>(traceRead g B p)^2/(n:ℝ)) ν :=
    ((ht.pow 2).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (normRead g B) ν := hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H := continuous_zero ν _ hC
    (fun p=>sub_nonneg.mpr (pointwise_bound g hn B hB p))
  rw [integral_sub hJ hI,integral_div,sub_eq_zero,eq_comm] at H
  refine H.trans ?_
  constructor
  · intro H p
    exact (pointwise_equality g hn B hB p).mp (sub_eq_zero.mp (H p)).symm
  · intro H p
    exact sub_eq_zero.mpr ((pointwise_equality g hn B hB p).mpr (H p)).symm

omit [ν.IsOpenPosMeasure] in
theorem variance_identity (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B)
    (hMass : ν.real univ=1) :
    (∫ p,(traceRead g B p-traceMean g ν B)^2 ∂ν)=
      (∫ p,(traceRead g B p)^2 ∂ν)-(traceMean g ν B)^2 := by
  have ht := (scalar_readings_continuous g B hB hS).1
  have hI : Integrable (traceRead g B) ν := ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ : Integrable (fun p=>(traceRead g B p)^2) ν :=
    (ht.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have HE : (fun p=>(traceRead g B p-traceMean g ν B)^2)=
      (fun p=>(traceRead g B p)^2-2*traceMean g ν B*traceRead g B p+(traceMean g ν B)^2) := by
    funext p
    ring
  rw [HE,integral_add (f:=fun p=>(traceRead g B p)^2-2*traceMean g ν B*traceRead g B p)
    (g:=fun _ : M=>(traceMean g ν B)^2) (hJ.sub (hI.const_mul _)) (integrable_const _),
    integral_sub (f:=fun p=>(traceRead g B p)^2) (g:=fun p=>2*traceMean g ν B*traceRead g B p)
      hJ (hI.const_mul _),integral_const_mul,integral_const,smul_eq_mul,hMass,one_mul]
  unfold traceMean
  ring

omit [ν.IsOpenPosMeasure] in
theorem second_integral_bound (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B)
    (hMass : ν.real univ=1) :
    (traceMean g ν B)^2≤∫ p,(traceRead g B p)^2 ∂ν := by
  have H : 0≤∫ p,(traceRead g B p-traceMean g ν B)^2 ∂ν :=
    integral_nonneg (fun _=>sq_nonneg _)
  rw [variance_identity g ν B hB hS hMass] at H
  linarith

theorem trace_variance_equality (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B)
    (hMass : ν.real univ=1) :
    (traceMean g ν B)^2=(∫ p,(traceRead g B p)^2 ∂ν) ↔
      ∀ p,traceRead g B p=traceMean g ν B := by
  have hC : Continuous (fun p=>(traceRead g B p-traceMean g ν B)^2) :=
    (((scalar_readings_continuous g B hB hS).1).sub continuous_const).pow 2
  have H := continuous_zero ν _ hC (fun _=>sq_nonneg _)
  rw [variance_identity g ν B hB hS hMass,sub_eq_zero,eq_comm] at H
  refine H.trans ?_
  constructor
  · intro H p
    have HH := H p
    nlinarith
  · intro H p
    rw [H p,sub_self,zero_pow (by decide : 2≠0)]

omit [ν.IsOpenPosMeasure] in
theorem integrated_bound (hn : 0<n) (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B)
    (hMass : ν.real univ=1) :
    (traceMean g ν B)^2/(n:ℝ)≤squaredMean g ν B :=
  (div_le_div_of_nonneg_right (second_integral_bound g ν B hB hS hMass) (by positivity)).trans
    (first_integral_bound g ν hn B hB hS)

/-- Both equality requirements combine to a single actual tensor
condition B=cg with one spatially constant c, not necessarily zero. -/
theorem integrated_equality (hn : 0<n) (B : TensorField) (hB : Symmetric B) (hS : SmoothBilinField B)
    (hMass : ν.real univ=1) :
    (traceMean g ν B)^2/(n:ℝ)=squaredMean g ν B ↔
      ∃ c : ℝ,∀ p,B p=c • g.bilinear p := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  let c := traceMean g ν B/(n:ℝ)
  have Hshift := integrated_shift g ν B hB hS hMass c
  have HR : squaredMean g ν (shift g B c)=squaredMean g ν B-(traceMean g ν B)^2/(n:ℝ) := by
    rw [Hshift]
    dsimp [c]
    field_simp [hN.ne']
    ring
  have hSym := shift_symmetric g B hB c
  have hSm := shift_smooth g B hS c
  have hC := (scalar_readings_continuous g (shift g B c) hSym hSm).2
  have HB : squaredMean g ν (shift g B c)=0 ↔ ∀ p,B p=c • g.bilinear p := by
    rw [squaredMean,continuous_zero ν _ hC (norm_nonneg g _ hSym)]
    constructor
    · intro H p
      exact sub_eq_zero.mp ((norm_zero_iff g _ hSym p).mp (H p))
    · intro H p
      exact (norm_zero_iff g _ hSym p).mpr (sub_eq_zero.mpr (H p))
  rw [HR,sub_eq_zero,eq_comm] at HB
  constructor
  · intro H
    exact ⟨c,HB.mp H⟩
  · rintro ⟨d,HD⟩
    have Htrace (p : M) : traceRead g B p=(n:ℝ)*d := by
      have HT : traceRead g (shift g B d) p=0 := by
        have HH : raised g (shift g B d) p=0 := by
          symm
          apply raised_unique
          intro u v
          rw [show shift g B d p=0 from sub_eq_zero.mpr (HD p),LinearMap.zero_apply,
            LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
        rw [traceRead,HH,map_zero]
      rw [trace_shift] at HT
      linarith
    have Hmean : traceMean g ν B=(n:ℝ)*d := by
      simp_rw [traceMean,Htrace]
      rw [integral_const,smul_eq_mul,hMass,one_mul]
    have Hcd : c=d := by
      dsimp [c]
      rw [Hmean]
      field_simp [hN.ne']
    exact HB.mpr (fun p=>by rw [Hcd,HD p])

omit [ν.IsOpenPosMeasure] in
/-- The spatial trace value for the actual tensor A−g/(2τ).
Here E's equality with ∫tr A is exactly the preceding source identity
(47.8) and its closed-manifold integration-by-parts consequence. -/
theorem shifted_trace_mean (A : TensorField) (hA : Symmetric A) (hS : SmoothBilinField A)
    (hMass : ν.real univ=1) (τ : ℝ) :
    traceMean g ν (shift g A (1/(2*τ)))=traceMean g ν A-(n:ℝ)/(2*τ) := by
  have ht := (scalar_readings_continuous g A hA hS).1
  have hI : Integrable (traceRead g A) ν := ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [traceMean,trace_shift]
  rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul,hMass,one_mul]
  ring

/-- Original 47.4: actual symmetric smooth source tensor A on the
genuine metric, normalized positive full-support volume measure.
The earlier Perelman square identity and integrated trace identity
are explicit inputs; the quantitative estimate and equality are
proved, not assumed. -/
theorem original_exercise (hn : 0<n) {τ : ℝ} (hτ : 0<τ)
    (A : TensorField) (hA : Symmetric A) (hS : SmoothBilinField A)
    (hMass : ν.real univ=1) (E : ℝ) (hE : E=traceMean g ν A)
    (W : ℝ→ℝ) (t : ℝ)
    (hW : HasDerivAt W (2*τ*squaredMean g ν (shift g A (1/(2*τ)))) t) :
    (2*τ/(n:ℝ))*(E-(n:ℝ)/(2*τ))^2≤deriv W t ∧
    ((2*τ/(n:ℝ))*(E-(n:ℝ)/(2*τ))^2=deriv W t ↔
        ∃ c : ℝ,∀ p,shift g A (1/(2*τ)) p=c • g.bilinear p) ∧
    (E≠(n:ℝ)/(2*τ)→0<deriv W t) := by
  let B := shift g A (1/(2*τ))
  have hB := shift_symmetric g A hA (1/(2*τ))
  have hSm := shift_smooth g A hS (1/(2*τ))
  have Htr : traceMean g ν B=E-(n:ℝ)/(2*τ) := by
    rw [show B=shift g A (1/(2*τ)) from rfl,shifted_trace_mean g ν A hA hS hMass,←hE]
  have HD : deriv W t=2*τ*squaredMean g ν B := hW.deriv
  have Hbound := integrated_bound g ν hn B hB hSm hMass
  have He := integrated_equality g ν hn B hB hSm hMass
  have hpos : 0<2*τ := by positivity
  have Hexpr : (2*τ/(n:ℝ))*(E-(n:ℝ)/(2*τ))^2=
      2*τ*((traceMean g ν B)^2/(n:ℝ)) := by rw [Htr]; ring
  have Hmain : (2*τ/(n:ℝ))*(E-(n:ℝ)/(2*τ))^2≤deriv W t := by
    rw [Hexpr,HD]
    exact mul_le_mul_of_nonneg_left Hbound hpos.le
  refine ⟨Hmain,?_,?_⟩
  · rw [Hexpr,HD,mul_right_inj' hpos.ne']
    exact He
  · intro H
    exact lt_of_lt_of_le (mul_pos (div_pos hpos (by exact_mod_cast hn)) (sq_pos_of_ne_zero (sub_ne_zero.mpr H))) Hmain

/-- Only zero W derivative, not equality in the stronger bound,
forces the actual deviation tensor itself to vanish. -/
theorem zero_derivative_iff {τ : ℝ} (hτ : 0<τ) (A : TensorField) (hA : Symmetric A)
    (hS : SmoothBilinField A) (W : ℝ→ℝ) (t : ℝ)
    (hW : HasDerivAt W (2*τ*squaredMean g ν (shift g A (1/(2*τ)))) t) :
    deriv W t=0 ↔ ∀ p,shift g A (1/(2*τ)) p=0 := by
  let B := shift g A (1/(2*τ))
  have hB := shift_symmetric g A hA (1/(2*τ))
  have hSm := shift_smooth g A hS (1/(2*τ))
  have H := continuous_zero ν (normRead g B)
    (scalar_readings_continuous g B hB hSm).2 (norm_nonneg g B hB)
  have HD : deriv W t=2*τ*squaredMean g ν B := hW.deriv
  have hpos : 0<2*τ := by positivity
  rw [HD]
  have HH : 2*τ*squaredMean g ν B=0 ↔ squaredMean g ν B=0 := by
    rw [mul_eq_zero]
    simp [hpos.ne']
  refine HH.trans (H.trans ?_)
  exact ⟨fun h p=>(norm_zero_iff g B hB p).mp (h p),
    fun h p=>(norm_zero_iff g B hB p).mpr (h p)⟩

end ActualMeasure

section ActualSourceHeatMeasure
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
variable (μ : Measure M) [μ.IsOpenPosMeasure]

omit [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] [CompactSpace M] in
/-- The actual positive smooth heat density of the source, built
from the real unweighted Riemannian volume, gives full support. -/
theorem heat_full_support {τ : ℝ} (hτ : 0<τ) (f : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f) :
    (heatMeasure μ n τ f).IsOpenPosMeasure := by
  have HM : Measurable (fun p=>ENNReal.ofReal (density n τ (f p))) := by
    simp_rw [density_exp n hτ]
    exact (Real.continuous_exp.comp (continuous_const.sub hf.continuous)).measurable.ennreal_ofReal
  have HP : ∀ᵐ p ∂μ,ENNReal.ofReal (density n τ (f p))≠0 :=
    Filter.Eventually.of_forall (fun p=>ne_of_gt (ENNReal.ofReal_pos.2 (density_pos n hτ (f p))))
  exact (withDensity_absolutelyContinuous' HM.aemeasurable HP).isOpenPosMeasure

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] [BorelSpace M] [CompactSpace M] [μ.IsOpenPosMeasure] in
theorem heat_finite {τ : ℝ} (f : M→ℝ) (hMass : (heatMeasure μ n τ f).real univ=1) :
    IsFiniteMeasure (heatMeasure μ n τ f) := by
  have H : ((heatMeasure μ n τ f) univ).toReal≠0 := by
    change (heatMeasure μ n τ f).real univ≠0
    rw [hMass]
    exact one_ne_zero
  exact ⟨lt_top_iff_ne_top.mpr (ENNReal.toReal_ne_zero.mp H).2⟩

/-- Math Workspace anchor: h-d9261973c75b7d2e

Apply the general actual tensor estimate to the source's
genuine weighted volume measure (47.1). Full support and finiteness
are consequences of its positive smooth density and normalization,
rather than new restrictions on the source. -/
theorem normalized_heat_exercise (hn : 0<n) {τ : ℝ} (hτ : 0<τ)
    (f : M→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (hMass : (heatMeasure μ n τ f).real univ=1)
    (A : TensorField) (hA : Symmetric A) (hS : SmoothBilinField A)
    (E : ℝ) (hE : E=traceMean g (heatMeasure μ n τ f) A)
    (W : ℝ→ℝ) (t : ℝ)
    (hW : HasDerivAt W (2*τ*squaredMean g (heatMeasure μ n τ f) (shift g A (1/(2*τ)))) t) :
    (2*τ/(n:ℝ))*(E-(n:ℝ)/(2*τ))^2≤deriv W t ∧
    ((2*τ/(n:ℝ))*(E-(n:ℝ)/(2*τ))^2=deriv W t ↔
        ∃ c : ℝ,∀ p,shift g A (1/(2*τ)) p=c • g.bilinear p) ∧
    (E≠(n:ℝ)/(2*τ)→0<deriv W t) := by
  letI : IsFiniteMeasure (heatMeasure μ n τ f) := heat_finite μ f hMass
  letI : (heatMeasure μ n τ f).IsOpenPosMeasure := heat_full_support μ hτ f hf
  exact original_exercise g (heatMeasure μ n τ f) hn hτ A hA hS hMass E hE W t hW

end ActualSourceHeatMeasure
end
end MathLibrary.DifferentialGeometry.EntropyTraceBound
