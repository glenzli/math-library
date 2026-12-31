import MathLibrary.DifferentialGeometry.EntropyDensityScale
import MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises
import MathLibrary.DifferentialGeometry.ConjugateConstantDensity
import MathLibrary.DifferentialGeometry.FlatTorusEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.DifferentialGeometry.EinsteinEntropyScaling
open Set Filter MeasureTheory Module Manifold ChartedSpace IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics (RiemannianMetric matrixOf matrix_apply)
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean tangentBasis realize coordinates_mem coordinates_source)
open MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises
  (constantScaled constantScaled_reading constantScaled_ricci constantScaled_ricciEndo)
open MathLibrary.DifferentialGeometry.RicciCurvature
  (ricci ricciEndo ricciEndo_unique scalarCurvature ricciEndo_reading)
open MathLibrary.DifferentialGeometry.ConjugateConstantDensity
  (constantGradient constant_gradient_zero constantHessianEndo constant_hessian_zero
    constantLaplacian constant_laplace_zero constant_differential)
open MathLibrary.DifferentialGeometry.EntropyDensityScale
  (metricScale scaledVolume heatMeasure density base_pos)
noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]

def chartTarget (e : OpenPartialHomeomorph M (Euclidean n)) : Opens (Euclidean n) :=
  ⟨e.target,e.open_target⟩

/-- Explicit genuine coordinate-domain presentation of the original Einstein
hypothesis. The local metric matrices agree with g₀ on the ENTIRE chart, and
Einstein equality uses the actual LC curvature trace of that local metric.
No Ricci scaling, entropy, or time-dependent assertion is an input. -/
structure EinsteinChart (g₀ : RiemannianMetric (ι:=Fin n) (M:=M)) (κ : ℝ) (p : M) where
  chart : OpenPartialHomeomorph M (Euclidean n)
  compatible : chart∈maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M
  point_mem : p∈chart.source
  metric : RiemannianMetric (ι:=Fin n) (M:=chartTarget chart)
  represents :
    letI : Nonempty ↥(chartTarget chart) := ⟨⟨chart p,chart.map_source point_mem⟩⟩
    ∀ (q : M) (hq : q∈chart.source),
      matrixOf (g₀.bilinear q) compatible hq=
      matrixOf (metric.bilinear ⟨chart q,chart.map_source hq⟩)
        coordinates_mem (coordinates_source _)
  einstein :
    letI : Nonempty ↥(chartTarget chart) := ⟨⟨chart p,chart.map_source point_mem⟩⟩
    ∀ (q : chartTarget chart) (v w : Tangent (Euclidean n) q),
      ricci metric q v w=κ*metric.bilinear q v w

namespace EinsteinChart

variable {g₀ : RiemannianMetric (ι:=Fin n) (M:=M)} {κ : ℝ} {p : M} (C : EinsteinChart (n:=n) (M:=M) g₀ κ p)
def point : chartTarget C.chart := ⟨C.chart p,C.chart.map_source C.point_mem⟩
instance : Nonempty ↥(chartTarget C.chart) := ⟨C.point⟩
end EinsteinChart

def EinsteinGeometry (g₀ : RiemannianMetric (ι:=Fin n) (M:=M)) (κ : ℝ) : Prop :=
  ∀ p : M,Nonempty (EinsteinChart (n:=n) (M:=M) g₀ κ p)

variable (g₀ : RiemannianMetric (ι:=Fin n) (M:=M)) (κ : ℝ) (hE : EinsteinGeometry (n:=n) (M:=M) g₀ κ)
def chosen (p : M) : EinsteinChart (n:=n) (M:=M) g₀ κ p := Classical.choice (hE p)
def scale (t : ℝ) : ℝ := 1-2*κ*t

theorem scale_derivative (t : ℝ) : HasDerivAt (scale κ) (-2*κ) t := by
  convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul (2*κ)) using 1
  ring

/-- The globally smooth rescaled metric itself, with an irrelevant
original-metric extension outside the positive-scale interval. -/
def metricAt (t : ℝ) : RiemannianMetric (ι:=Fin n) (M:=M) :=
  if h : 0<scale κ t then metricScale g₀ h else g₀

theorem metric_at_read {t : ℝ} (ht : 0<scale κ t) (p : M) (u v : Tangent (Euclidean n) p) :
    (metricAt g₀ κ t).bilinear p u v=scale κ t*g₀.bilinear p u v := by
  rw [metricAt,dif_pos ht]
  change MathLibrary.DifferentialGeometry.ConstantWarpProduct.scaledField g₀ (Real.sqrt (scale κ t)) p u v=_
  rw [MathLibrary.DifferentialGeometry.ConstantWarpProduct.scaled_reading,Real.sq_sqrt ht.le]

section Local
variable {g₀ κ} {p : M} (C : EinsteinChart (n:=n) (M:=M) g₀ κ p)

def localMetricAt (t : ℝ) : RiemannianMetric (ι:=Fin n) (M:=chartTarget C.chart) :=
  if h : 0<scale κ t then constantScaled C.metric (Real.sqrt (scale κ t)) (Real.sqrt_pos.mpr h)
  else C.metric

theorem local_metric_read {t : ℝ} (ht : 0<scale κ t) (q : chartTarget C.chart)
    (u v : Tangent (Euclidean n) q) :
    (localMetricAt C t).bilinear q u v=scale κ t*C.metric.bilinear q u v := by
  rw [localMetricAt,dif_pos ht]
  change MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises.constantScaledField
    C.metric (Real.sqrt (scale κ t)) q u v=_
  rw [constantScaled_reading,Real.sq_sqrt ht.le]

/-- Actual scaled chart metric continues to represent the global
scaled metric in the same genuine coordinate system. -/
theorem local_represents {t : ℝ} (ht : 0<scale κ t) (q : M) (hq : q∈C.chart.source) :
    matrixOf ((metricAt g₀ κ t).bilinear q) C.compatible hq=
      matrixOf ((localMetricAt C t).bilinear ⟨C.chart q,C.chart.map_source hq⟩)
        coordinates_mem (coordinates_source _) := by
  ext i j
  rw [matrix_apply,matrix_apply,metric_at_read g₀ κ ht,local_metric_read C ht]
  congr 1
  have H := congrArg (fun G : Matrix (Fin n) (Fin n) ℝ=>G i j) (C.represents q hq)
  simpa only [matrix_apply] using H

theorem local_ricci_invariant {t : ℝ} (ht : 0<scale κ t) (q : chartTarget C.chart)
    (u v : Tangent (Euclidean n) q) :
    ricci (localMetricAt C t) q u v=κ*C.metric.bilinear q u v := by
  rw [localMetricAt,dif_pos ht,constantScaled_ricci]
  exact C.einstein q u v

theorem local_raised_ricci {t : ℝ} (ht : 0<scale κ t) (q : chartTarget C.chart) :
    ricciEndo (localMetricAt C t) q=(κ/scale κ t) • LinearMap.id := by
  symm
  apply ricciEndo_unique
  intro u v
  rw [LinearMap.smul_apply,LinearMap.id_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    local_metric_read C ht,local_ricci_invariant C ht]
  field_simp [ht.ne']

theorem local_scalar {t : ℝ} (ht : 0<scale κ t) (q : chartTarget C.chart) :
    scalarCurvature (localMetricAt C t) q=(n:ℝ)*κ/scale κ t := by
  letI : Module.Finite ℝ (Tangent (Euclidean n) q) := Module.Finite.of_basis (tangentBasis q)
  rw [scalarCurvature,local_raised_ricci C ht,map_smul,LinearMap.trace_id,
    MathLibrary.DifferentialGeometry.SectionalCurvature.tangent_finrank,smul_eq_mul]
  ring

theorem local_flow {t : ℝ} (ht : 0<scale κ t) (q : chartTarget C.chart)
    (u v : Tangent (Euclidean n) q) :
    HasDerivAt (fun s=>(localMetricAt C s).bilinear q u v)
      (-2*ricci (localMetricAt C t) q u v) t := by
  have H : ∀ᶠ s in 𝓝 t,0<scale κ s := (scale_derivative κ t).continuousAt.eventually (lt_mem_nhds ht)
  have HE : (fun s=>(localMetricAt C s).bilinear q u v)=ᶠ[𝓝 t]
      (fun s=>scale κ s*C.metric.bilinear q u v) := by
    filter_upwards [H] with s hs
    exact local_metric_read C hs q u v
  rw [local_ricci_invariant C ht]
  convert ((scale_derivative κ t).mul_const (C.metric.bilinear q u v)).congr_of_eventuallyEq HE using 1
  ring

/-- At every represented chart point the original global metric's
Ricci tensor on the coordinate basis is exactly the actual local LC
Ricci tensor, expressed using its derived Einstein value. -/
theorem ricci_chart_pair {t : ℝ} (ht : 0<scale κ t) (q : M) (hq : q∈C.chart.source)
    (i j : Fin n) :
    ricci (localMetricAt C t) (⟨C.chart q,C.chart.map_source hq⟩ : chartTarget C.chart)
      (tangentBasis _ i) (tangentBasis _ j)=κ*matrixOf (g₀.bilinear q) C.compatible hq i j := by
  rw [local_ricci_invariant C ht]
  have H := congrArg (fun G : Matrix (Fin n) (Fin n) ℝ=>G i j) (C.represents q hq)
  congr 1
  simpa only [matrix_apply,tangentBasis] using H.symm

/-- The true global metric variation agrees with the actual local Ricci
flow in every represented coordinate basis. -/
theorem global_flow_chart {t : ℝ} (ht : 0<scale κ t) (q : M) (hq : q∈C.chart.source)
    (i j : Fin n) :
    HasDerivAt (fun s=>matrixOf ((metricAt g₀ κ s).bilinear q) C.compatible hq i j)
      (-2*ricci (localMetricAt C t) (⟨C.chart q,C.chart.map_source hq⟩ : chartTarget C.chart)
        (tangentBasis _ i) (tangentBasis _ j)) t := by
  have H : ∀ᶠ s in 𝓝 t,0<scale κ s := (scale_derivative κ t).continuousAt.eventually (lt_mem_nhds ht)
  have HE : (fun s=>matrixOf ((metricAt g₀ κ s).bilinear q) C.compatible hq i j)=ᶠ[𝓝 t]
      (fun s=>(localMetricAt C s).bilinear (⟨C.chart q,C.chart.map_source hq⟩ : chartTarget C.chart)
        (tangentBasis _ i) (tangentBasis _ j)) := by
    filter_upwards [H] with s hs
    have Hm := congrArg (fun G : Matrix (Fin n) (Fin n) ℝ=>G i j) (local_represents C hs q hq)
    simpa only [matrix_apply,tangentBasis] using Hm
  exact (local_flow C ht _ _ _).congr_of_eventuallyEq HE

end Local

def scalar (t : ℝ) (p : M) :=
  scalarCurvature (localMetricAt (chosen g₀ κ hE p) t) (chosen g₀ κ hE p).point

theorem scalar_read {t : ℝ} (ht : 0<scale κ t) (p : M) :
    scalar g₀ κ hE t p=(n:ℝ)*κ/scale κ t := local_scalar _ ht _

section Volume
variable [MeasurableSpace M] (μ : Measure M)
def V₀ : ℝ := μ.real univ

/-- Actual time-dependent volume measure: original Riemannian μ times
the genuine determinant scaling law previously derived in §47.1. -/
def volumeMeasure (t : ℝ) : Measure M := scaledVolume μ n (scale κ t)

def V (t : ℝ) : ℝ := (volumeMeasure (n:=n) κ μ t).real univ

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem volume_read {t : ℝ} (ht : 0<scale κ t) :
    V (n:=n) κ μ t=(scale κ t)^((n:ℝ)/2)*V₀ μ := by
  rw [V,volumeMeasure,scaledVolume,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
  rfl

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem volume_positive {t : ℝ} (ht : 0<scale κ t) (hV : 0<V₀ μ) :
    0<V (n:=n) κ μ t := by
  rw [volume_read κ μ ht]
  exact mul_pos (Real.rpow_pos_of_pos ht _) hV

def potential (τ : ℝ→ℝ) (t : ℝ) : ℝ :=
  Real.log (V (n:=n) κ μ t)-((n:ℝ)/2)*Real.log (4*Real.pi*τ t)

def normalizedMeasure (τ : ℝ→ℝ) (t : ℝ) : Measure M :=
  heatMeasure (volumeMeasure (n:=n) κ μ t) n (τ t) (fun _=>potential (n:=n) κ μ τ t)

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem normalized_mass {τ : ℝ→ℝ} {t : ℝ}
    (ht : 0<scale κ t) (hτ : 0<τ t) (hV : 0<V₀ μ) :
    (normalizedMeasure (n:=n) κ μ τ t).real univ=1 := by
  exact MathLibrary.DifferentialGeometry.FlatTorusEntropy.normalized_mass
    (volumeMeasure (n:=n) κ μ t) hτ (volume_positive κ μ ht hV)

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem potential_formula {τ : ℝ→ℝ} {t : ℝ}
    (ht : 0<scale κ t) (hτ : 0<τ t) (hV : 0<V₀ μ) :
    potential (n:=n) κ μ τ t=Real.log (V₀ μ)+(n:ℝ)/2*Real.log (scale κ t/(4*Real.pi*τ t)) := by
  rw [potential,volume_read κ μ ht,Real.log_mul (Real.rpow_pos_of_pos ht _).ne' hV.ne',
    Real.log_rpow ht,Real.log_div ht.ne' (base_pos hτ).ne']
  ring

omit [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem potential_derivative {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t)
    (hτ : 0<τ t) (hV : 0<V₀ μ) (Hd : HasDerivAt τ (-1) t) :
    HasDerivAt (potential (n:=n) κ μ τ)
      (-(n:ℝ)*κ/scale κ t+(n:ℝ)/(2*τ t)) t := by
  have Hc := scale_derivative κ t
  have H1 : ∀ᶠ s in 𝓝 t,0<scale κ s := Hc.continuousAt.eventually (lt_mem_nhds ht)
  have H2 : ∀ᶠ s in 𝓝 t,0<τ s := Hd.continuousAt.eventually (lt_mem_nhds hτ)
  have HE : potential (n:=n) κ μ τ=ᶠ[𝓝 t] (fun s=>Real.log (V₀ μ)+
      (n:ℝ)/2*(Real.log (scale κ s)-Real.log (4*Real.pi*τ s))) := by
    filter_upwards [H1,H2] with s hs hts
    rw [potential_formula κ μ hs hts hV,Real.log_div hs.ne' (base_pos hts).ne']
  have HL := Hc.log ht.ne'
  have HT := (Hd.const_mul (4*Real.pi)).log (base_pos hτ).ne'
  have H := (hasDerivAt_const t (Real.log (V₀ μ))).add ((HL.sub HT).const_mul ((n:ℝ)/2))
  convert H.congr_of_eventuallyEq HE using 1
  field_simp [ht.ne',hτ.ne',Real.pi_ne_zero]
  ring

def gradientSq (τ : ℝ→ℝ) (t : ℝ) (p : M) : ℝ :=
  let C := chosen g₀ κ hE p
  let G := localMetricAt C t
  let X := realize (constantGradient G (potential (n:=n) κ μ τ t)) C.point
  G.bilinear C.point X X

theorem gradient_zero (τ : ℝ→ℝ) (t : ℝ) (p : M) :
    gradientSq g₀ κ hE μ τ t p=0 := by
  simp [gradientSq,constant_gradient_zero,realize]

theorem potential_heat {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t)
    (hτ : 0<τ t) (hV : 0<V₀ μ) (Hd : HasDerivAt τ (-1) t) (p : M) :
    HasDerivAt (potential (n:=n) κ μ τ)
      (-constantLaplacian (localMetricAt (chosen g₀ κ hE p) t)
        (potential (n:=n) κ μ τ t) (chosen g₀ κ hE p).point+
        gradientSq g₀ κ hE μ τ t p-scalar g₀ κ hE t p+(n:ℝ)/(2*τ t)) t := by
  rw [constant_laplace_zero,gradient_zero,scalar_read g₀ κ hE ht]
  convert potential_derivative (n:=n) κ μ ht hτ hV Hd using 1
  ring

def entropy (τ : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ p,τ t*(scalar g₀ κ hE t p+gradientSq g₀ κ hE μ τ t p)+
    potential (n:=n) κ μ τ t-(n:ℝ) ∂normalizedMeasure (n:=n) κ μ τ t

theorem entropy_formula {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t)
    (hτ : 0<τ t) (hV : 0<V₀ μ) :
    entropy g₀ κ hE μ τ t=(n:ℝ)*κ*τ t/scale κ t+Real.log (V₀ μ)+
      (n:ℝ)/2*Real.log (scale κ t/(4*Real.pi*τ t))-(n:ℝ) := by
  rw [entropy]
  simp_rw [scalar_read g₀ κ hE ht,gradient_zero,add_zero]
  rw [integral_const,smul_eq_mul,normalized_mass (n:=n) κ μ ht hτ hV,one_mul,
    potential_formula κ μ ht hτ hV]
  ring

def ratio (τ : ℝ→ℝ) (t : ℝ) : ℝ := τ t/scale κ t

theorem ratio_derivative {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t)
    (Hd : HasDerivAt τ (-1) t) :
    HasDerivAt (ratio κ τ) ((2*κ*ratio κ τ t-1)/scale κ t) t := by
  convert Hd.div (scale_derivative κ t) ht.ne' using 1
  unfold ratio
  field_simp [ht.ne']
  ring

theorem entropy_derivative {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t)
    (hτ : 0<τ t) (hV : 0<V₀ μ) (Hd : HasDerivAt τ (-1) t) :
    HasDerivAt (entropy g₀ κ hE μ τ)
      ((n:ℝ)/(2*τ t)*(2*κ*ratio κ τ t-1)^2) t := by
  have Hc := scale_derivative κ t
  have H1 : ∀ᶠ s in 𝓝 t,0<scale κ s := Hc.continuousAt.eventually (lt_mem_nhds ht)
  have H2 : ∀ᶠ s in 𝓝 t,0<τ s := Hd.continuousAt.eventually (lt_mem_nhds hτ)
  have HE : entropy g₀ κ hE μ τ=ᶠ[𝓝 t] (fun s=>(n:ℝ)*κ*ratio κ τ s+
      potential (n:=n) κ μ τ s-(n:ℝ)) := by
    filter_upwards [H1,H2] with s hs hts
    rw [entropy_formula g₀ κ hE μ hs hts hV,potential_formula κ μ hs hts hV,ratio]
    ring
  have H := (((ratio_derivative κ ht Hd).const_mul ((n:ℝ)*κ)).add
    (potential_derivative (n:=n) κ μ ht hτ hV Hd)).sub_const (n:ℝ)
  convert H.congr_of_eventuallyEq HE using 1
  unfold ratio
  field_simp [ht.ne',hτ.ne']
  try ring

def shrinkerEndo (τ : ℝ→ℝ) (t : ℝ) (p : M) :
    Tangent (Euclidean n) (chosen g₀ κ hE p).point→ₗ[ℝ]
      Tangent (Euclidean n) (chosen g₀ κ hE p).point :=
  ricciEndo (localMetricAt (chosen g₀ κ hE p) t) (chosen g₀ κ hE p).point+
    constantHessianEndo (localMetricAt (chosen g₀ κ hE p) t)
      (potential (n:=n) κ μ τ t) (chosen g₀ κ hE p).point-
    (1/(2*τ t)) • LinearMap.id

theorem shrinker_read {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t) (p : M) :
    shrinkerEndo g₀ κ hE μ τ t p=(κ/scale κ t-1/(2*τ t)) • LinearMap.id := by
  rw [shrinkerEndo,local_raised_ricci _ ht,constant_hessian_zero,add_zero,sub_smul]

def shrinkerNormSq (τ : ℝ→ℝ) (t : ℝ) (p : M) : ℝ :=
  LinearMap.trace ℝ _ ((shrinkerEndo g₀ κ hE μ τ t p).comp (shrinkerEndo g₀ κ hE μ τ t p))

theorem square_read {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t) (p : M) :
    shrinkerNormSq g₀ κ hE μ τ t p=(n:ℝ)*(κ/scale κ t-1/(2*τ t))^2 := by
  let q := (chosen g₀ κ hE p).point
  letI : Module.Finite ℝ (Tangent (Euclidean n) q) := Module.Finite.of_basis (tangentBasis q)
  have H : (shrinkerEndo g₀ κ hE μ τ t p).comp (shrinkerEndo g₀ κ hE μ τ t p)=
      (κ/scale κ t-1/(2*τ t))^2 • (LinearMap.id : Tangent (Euclidean n) q→ₗ[ℝ]Tangent (Euclidean n) q) := by
    ext v
    simp [shrinker_read g₀ κ hE μ ht,pow_two,smul_smul]
  rw [shrinkerNormSq,H,map_smul,LinearMap.trace_id,
    MathLibrary.DifferentialGeometry.SectionalCurvature.tangent_finrank,smul_eq_mul]
  ring

theorem entropy_square {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t)
    (hτ : 0<τ t) (hV : 0<V₀ μ) (Hd : HasDerivAt τ (-1) t) :
    deriv (entropy g₀ κ hE μ τ) t=
      2*τ t*(∫ p,shrinkerNormSq g₀ κ hE μ τ t p ∂normalizedMeasure (n:=n) κ μ τ t) := by
  rw [(entropy_derivative g₀ κ hE μ ht hτ hV Hd).deriv]
  simp_rw [square_read g₀ κ hE μ ht]
  rw [integral_const,smul_eq_mul,normalized_mass (n:=n) κ μ ht hτ hV,one_mul,ratio]
  field_simp [ht.ne',hτ.ne']
  try ring

theorem nonpositive_einstein_strict {τ : ℝ→ℝ} {t : ℝ} (hn : 0<n) (hκ : κ≤0)
    (ht : 0<scale κ t) (hτ : 0<τ t) (hV : 0<V₀ μ) (Hd : HasDerivAt τ (-1) t) :
    0<deriv (entropy g₀ κ hE μ τ) t := by
  rw [(entropy_derivative g₀ κ hE μ ht hτ hV Hd).deriv]
  have hr : 0<ratio κ τ t := div_pos hτ ht
  have H : 2*κ*ratio κ τ t≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  exact mul_pos (div_pos (by exact_mod_cast hn) (by positivity)) (sq_pos_of_ne_zero (by linarith))

def shrinkingTime (t : ℝ) := 1/(2*κ)-t

theorem shrinking_ratio {t : ℝ} (hκ : 0<κ) (ht : 0<scale κ t) :
    ratio κ (shrinkingTime κ) t=1/(2*κ) := by
  unfold ratio shrinkingTime scale at *
  field_simp [hκ.ne',ht.ne']

theorem shrinking_time_pos {t : ℝ} (hκ : 0<κ) (ht : 0<scale κ t) :
    0<shrinkingTime κ t := by
  have H : shrinkingTime κ t=scale κ t/(2*κ) := by
    unfold shrinkingTime scale
    field_simp [hκ.ne']
  rw [H]
  positivity

theorem shrinking_entropy_constant {t : ℝ} (hκ : 0<κ) (ht : 0<scale κ t) (hV : 0<V₀ μ) :
    entropy g₀ κ hE μ (shrinkingTime κ) t=
      Real.log (V₀ μ)+(n:ℝ)/2*Real.log (κ/(2*Real.pi))-(n:ℝ)/2 := by
  rw [entropy_formula g₀ κ hE μ ht (shrinking_time_pos κ hκ ht) hV]
  have H := shrinking_ratio κ hκ ht
  have H' : scale κ t/(4*Real.pi*shrinkingTime κ t)=κ/(2*Real.pi) := by
    have T : shrinkingTime κ t=scale κ t/(2*κ) := by
      unfold shrinkingTime scale; field_simp [hκ.ne']
    rw [T]
    field_simp [hκ.ne',ht.ne',Real.pi_ne_zero]
    ring
  rw [H']
  have K : (n:ℝ)*κ*shrinkingTime κ t/scale κ t=(n:ℝ)/2 := by
    calc
      _ = (n:ℝ)*κ*ratio κ (shrinkingTime κ) t := by unfold ratio; ring
      _ = _ := by rw [H]; field_simp [hκ.ne']
  rw [K]
  ring

theorem shrinking_tensor_zero {t : ℝ} (hκ : 0<κ) (ht : 0<scale κ t) (p : M) :
    shrinkerEndo g₀ κ hE μ (shrinkingTime κ) t p=0 := by
  rw [shrinker_read g₀ κ hE μ ht]
  have T : shrinkingTime κ t=scale κ t/(2*κ) := by
    unfold shrinkingTime scale; field_simp [hκ.ne']
  rw [T]
  have H : κ/scale κ t-1/(2*(scale κ t/(2*κ)))=0 := by
    field_simp [hκ.ne',ht.ne']; ring
  rw [H,zero_smul]

/-- Math Workspace anchor: h-b97c6060f5bb9566
Full §47.4 model calculation for every genuine Einstein chart presentation,
actual volume scaling and original W, not just the round sphere or flat torus. -/
theorem original_model {τ : ℝ→ℝ} {t : ℝ} (ht : 0<scale κ t)
    (hτ : 0<τ t) (hV : 0<V₀ μ) (Hd : HasDerivAt τ (-1) t) :
    (normalizedMeasure (n:=n) κ μ τ t).real univ=1 ∧
    entropy g₀ κ hE μ τ t=(n:ℝ)*κ*τ t/scale κ t+Real.log (V₀ μ)+
      (n:ℝ)/2*Real.log (scale κ t/(4*Real.pi*τ t))-(n:ℝ) ∧
    HasDerivAt (entropy g₀ κ hE μ τ)
      ((n:ℝ)/(2*τ t)*(2*κ*ratio κ τ t-1)^2) t ∧
    deriv (entropy g₀ κ hE μ τ) t=
      2*τ t*(∫ p,shrinkerNormSq g₀ κ hE μ τ t p ∂normalizedMeasure (n:=n) κ μ τ t) :=
  ⟨normalized_mass (n:=n) κ μ ht hτ hV,entropy_formula g₀ κ hE μ ht hτ hV,
    entropy_derivative g₀ κ hE μ ht hτ hV Hd,entropy_square g₀ κ hE μ ht hτ hV Hd⟩

end Volume
end
end MathLibrary.DifferentialGeometry.EinsteinEntropyScaling
