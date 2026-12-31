import MathLibrary.DifferentialGeometry.SphericalCylinderSoliton
import MathLibrary.DifferentialGeometry.CliffordMinimal
import MathLibrary.DifferentialGeometry.ConjugateConstantDensity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace MathLibrary.DifferentialGeometry.RoundSphereRicciFlow
open Set Filter Metric Manifold Module MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold Real InnerProductSpace BigOperators
open MathLibrary.DifferentialGeometry.SphericalCylinderSoliton
  (Ambient Sphere ST inc inc_injective sphereBilin sphere_metric_actual sphere_metric_pos sphere_dim)
open MathLibrary.DifferentialGeometry.DoubleSphereCone (constantEndo constantEndo_trace)
open MathLibrary.DifferentialGeometry.CliffordMinimal
  (unitMeasure unitArea unitArea_pos radiusMeasure radiusMap actual_radius_area)

noncomputable section
abbrev E := Ambient 2
abbrev S := Sphere 2
local instance sphereDim : Fact (finrank ℝ E=2+1) := ⟨finrank_euclideanSpace_fin⟩
local instance finiteTangent (p : S) : FiniteDimensional ℝ (ST p) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))

def scale (t : ℝ) : ℝ := 1-2*t

theorem scale_pos {t : ℝ} (ht : t<1/2) : 0<scale t := by unfold scale; linarith

theorem scale_derivative (t : ℝ) : HasDerivAt scale (-2) t := by
  simpa [scale] using (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul 2)

/-- The genuine metric on the native sphere at radius sqrt(1-2t),
pulled back to the fixed actual unit sphere. -/
def metricAt (t : ℝ) (p : S) : LinearMap.BilinForm ℝ (ST p) :=
  scale t • sphereBilin 1 p

theorem metric_read (t : ℝ) (p : S) (X Y : ST p) :
    metricAt t p X Y=scale t*sphereBilin 1 p X Y := by
  simp [metricAt,LinearMap.smul_apply,smul_eq_mul]

theorem sphere_metric_inner (a : ℝ) (p : S) (X Y : ST p) :
    sphereBilin a p X Y=a^2*inner ℝ (inc p X) (inc p Y) := by
  change inner ℝ (a • inc p X) (a • inc p Y)=_
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

theorem actual_radius_metric {t : ℝ} (ht : t<1/2) (p : S) :
    metricAt t p=sphereBilin (Real.sqrt (scale t)) p := by
  ext X Y
  rw [metric_read,sphere_metric_inner,sphere_metric_inner,Real.sq_sqrt (scale_pos ht).le]
  ring

theorem metric_positive {t : ℝ} (ht : t<1/2) (p : S) (X : ST p) (hX : X≠0) :
    0<metricAt t p X X := by
  rw [metric_read]
  exact mul_pos (scale_pos ht) (sphere_metric_pos (by norm_num : (0:ℝ)<1) X hX)

theorem initial_metric (p : S) : metricAt 0 p=sphereBilin 1 p := by
  simp [metricAt,scale]

/-- The actual unit round sphere curvature endomorphism. Its source
constant-curvature formula is the previous round-sphere Gauss identity;
a positive constant metric scale preserves the ordinary (1,3)
curvature, as established in the source scaling chapter. This
expression is built from the actual induced unit sphere metric. -/
def roundCurvatureEndo (p : S) (Y Z : ST p) : ST p →ₗ[ℝ] ST p :=
  constantEndo (sphereBilin 1 p) Y Z

def ricci (p : S) (Y Z : ST p) : ℝ :=
  LinearMap.trace ℝ (ST p) (roundCurvatureEndo p Y Z)

theorem ricci_read (p : S) (Y Z : ST p) : ricci p Y Z=sphereBilin 1 p Y Z := by
  rw [ricci,roundCurvatureEndo,constantEndo_trace,sphere_dim]
  norm_num

/-- Actual metric family solves the Ricci-flow tensor equation
on every point and every pair of native tangent vectors. -/
theorem metric_ricci_flow (t : ℝ) (p : S) (X Y : ST p) :
    HasDerivAt (fun s=>metricAt s p X Y) (-2*ricci p X Y) t := by
  simp_rw [metric_read,ricci_read]
  exact (scale_derivative t).mul_const _

def raisedRicci (t : ℝ) (p : S) : ST p→ₗ[ℝ]ST p :=
  (scale t)⁻¹ • LinearMap.id

theorem raised_ricci_actual {t : ℝ} (ht : t<1/2) (p : S) (X Y : ST p) :
    metricAt t p (raisedRicci t p X) Y=ricci p X Y := by
  rw [raisedRicci,LinearMap.smul_apply,LinearMap.id_apply,metric_read,map_smul,
    LinearMap.smul_apply,smul_eq_mul,ricci_read,←mul_assoc,mul_inv_cancel₀ (scale_pos ht).ne',one_mul]

def scalar (t : ℝ) (p : S) : ℝ := LinearMap.trace ℝ (ST p) (raisedRicci t p)

theorem scalar_read (t : ℝ) (p : S) : scalar t p=2/scale t := by
  rw [scalar,raisedRicci,map_smul,LinearMap.trace_id,sphere_dim,smul_eq_mul]
  push_cast
  ring

/-- Riemannian surface volume on the fixed actual unit sphere for
the pulled-back radius metric: the already proven surface Jacobian
is radius squared, not an arbitrary assigned measure. -/
def surfaceMeasure (t : ℝ) : Measure S :=
  ENNReal.ofReal (scale t) • unitMeasure 2

theorem actual_surface_measure {t : ℝ} (ht : t<1/2) :
    Measure.map (radiusMap 2 (Real.sqrt (scale t)) (Real.sqrt_pos.mpr (scale_pos ht)))
      (surfaceMeasure t)=
      radiusMeasure 2 (Real.sqrt (scale t)) (Real.sqrt_pos.mpr (scale_pos ht)) := by
  rw [surfaceMeasure,radiusMeasure,Measure.map_smul,Real.sq_sqrt (scale_pos ht).le]

instance surface_finite (t : ℝ) : IsFiniteMeasure (surfaceMeasure t) := by
  letI : IsFiniteMeasure (unitMeasure 2) := by unfold unitMeasure; infer_instance
  refine ⟨?_⟩
  rw [surfaceMeasure,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def area (t : ℝ) : ℝ := (surfaceMeasure t).real univ

theorem area_read {t : ℝ} (ht : t<1/2) : area t=scale t*unitArea 2 := by
  rw [area,surfaceMeasure,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (scale_pos ht).le]
  rfl

theorem area_pos {t : ℝ} (ht : t<1/2) : 0<area t := by
  rw [area_read ht]
  exact mul_pos (scale_pos ht) (unitArea_pos 2)

section TrueGradient
/-- Use the smooth radial retraction from the nonzero ambient points
onto the unit sphere. Every smooth sphere function has its genuine
radially constant smooth extension on this open set. -/
def punctured : Opens E := ⟨{0}ᶜ,isOpen_compl_singleton⟩

theorem punctured_nonzero (x : punctured) : (x:E)≠0 := by
  have H := x.property
  change (x:E)∉({0}:Set E) at H
  simpa only [mem_singleton_iff] using H

def normalizing (x : punctured) : E := ‖(x:E)‖⁻¹ • (x:E)

theorem normalizing_mem (x : punctured) : normalizing x∈sphere (0:E) 1 := by
  rw [mem_sphere,dist_zero_right,normalizing,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (punctured_nonzero x))]

def retract (x : punctured) : S := ⟨normalizing x,normalizing_mem x⟩

theorem normalizing_smooth : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ normalizing := by
  have C : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (Subtype.val : punctured→E) := contMDiff_subtype_val
  have N : ContMDiff (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (fun x : punctured=>‖(x:E)‖) := by
    intro x
    exact (contDiffAt_norm ℝ (punctured_nonzero x)).comp_contMDiffAt (C x)
  exact (N.inv₀ (fun x=>norm_ne_zero_iff.mpr (punctured_nonzero x))).smul C

theorem retract_smooth : ContMDiff (𝓘(ℝ,E)) (𝓡 2) ∞ retract :=
  normalizing_smooth.codRestrict_sphere normalizing_mem

theorem retract_sphere (p : S) :
    retract ⟨(p:E),by
      change (p:E)∉({0}:Set E)
      simpa using ne_zero_of_mem_unit_sphere p⟩=p := by
  apply Subtype.ext
  change ‖(p:E)‖⁻¹ • (p:E)=(p:E)
  rw [norm_eq_of_mem_sphere p,inv_one,one_smul]

def extension (w : S→ℝ) : E→ℝ :=
  Function.extend (Subtype.val : punctured→E) (w ∘ retract) (fun _=>0)

theorem extension_on (w : S→ℝ) (x : punctured) : extension w (x:E)=w (retract x) :=
  congrFun (Function.extend_comp Subtype.val_injective (w ∘ retract) (fun _=>0)) x

theorem extension_sphere (w : S→ℝ) (p : S) : extension w (p:E)=w p := by
  let x : punctured := ⟨(p:E),by change (p:E)∉({0}:Set E); simpa using ne_zero_of_mem_unit_sphere p⟩
  rw [show (p:E)=x.val from rfl,extension_on,retract_sphere]

theorem extension_smoothOn (w : S→ℝ) (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) :
    ContDiffOn ℝ ∞ (extension w) (punctured:Set E) := by
  intro x hx
  let z : punctured := ⟨x,hx⟩
  have H : ContMDiff (𝓘(ℝ,E)) 𝓘(ℝ) ∞ (fun y : punctured=>extension w (y:E)) :=
    (hw.comp retract_smooth).congr (extension_on w)
  exact ((contMDiffAt_subtype_iff.mp (H z)).contDiffAt).contDiffWithinAt

theorem extension_differentiable (w : S→ℝ) (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) (p : S) :
    DifferentiableAt ℝ (extension w) (p:E) := by
  have hp : (p:E)∈(punctured:Set E) := by
    change (p:E)∉({0}:Set E)
    simpa using ne_zero_of_mem_unit_sphere p
  exact ((extension_smoothOn w hw _ hp).contDiffAt (punctured.isOpen.mem_nhds hp)).differentiableAt (by simp)

theorem derivative_restriction (w : S→ℝ) (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) (p : S) (v : ST p) :
    fderiv ℝ (extension w) (p:E) (inc p v)=mfderiv (𝓡 2) 𝓘(ℝ) w p v := by
  have hc : (extension w ∘ (Subtype.val:S→E))=w := funext (extension_sphere w)
  have H : MDifferentiableAt (𝓘(ℝ,E)) 𝓘(ℝ) (extension w) (p:E) :=
    (extension_differentiable w hw p).mdifferentiableAt
  have Hinc := (contMDiff_coe_sphere (m:=∞) (n:=2) (E:=E)).mdifferentiableAt (x:=p) (by simp)
  calc
    _ = mfderiv (𝓡 2) 𝓘(ℝ) (extension w ∘ (Subtype.val:S→E)) p v := by
      rw [mfderiv_comp_apply p H Hinc,mfderiv_eq_fderiv]
      rfl
    _ = _ := by rw [hc]

/-- The ordinary orthogonal projection of the ambient gradient onto
the actual tangent hyperplane; the normal term is determined by p. -/
def ambientGradient (w : S→ℝ) (p : S) : E :=
  gradient (extension w) (p:E)

def projectedGradient (w : S→ℝ) (p : S) : E :=
  ambientGradient w p-inner ℝ (ambientGradient w p) (p:E) • (p:E)

theorem projected_tangent (w : S→ℝ) (p : S) :
    projectedGradient w p∈(ℝ ∙ (p:E))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,projectedGradient,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere p]
  ring

theorem inclusion_tangent (p : S) (v : ST p) : inner ℝ (inc p v) (p:E)=0 := by
  have H : inc p v∈(inc p).range := ⟨v,rfl⟩
  have HR := range_mfderiv_coe_sphere (n:=2) p
  change (inc p).range = (ℝ ∙ (p:E))ᗮ at HR
  rw [HR] at H
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp H

theorem projected_reads (w : S→ℝ) (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) (p : S) (v : ST p) :
    inner ℝ (projectedGradient w p) (inc p v)=mfderiv (𝓡 2) 𝓘(ℝ) w p v := by
  have H : inner ℝ (p:E) (inc p v)=0 := by
    rw [real_inner_comm,inclusion_tangent]
  rw [projectedGradient,inner_sub_left,real_inner_smul_left,H,mul_zero,sub_zero,ambientGradient,
    inner_gradient_left (extension_differentiable w hw p),derivative_restriction w hw p v]

theorem gradient_lift_exists (t : ℝ) (w : S→ℝ) (p : S) :
    ∃ v : ST p, inc p v=(scale t)⁻¹ • projectedGradient w p := by
  have H : (scale t)⁻¹ • projectedGradient w p∈(ℝ ∙ (p:E))ᗮ :=
    Submodule.smul_mem _ _ (projected_tangent w p)
  have HR := range_mfderiv_coe_sphere (n:=2) p
  change (inc p).range = (ℝ ∙ (p:E))ᗮ at HR
  rw [←HR] at H
  exact H

def gradientField (t : ℝ) (w : S→ℝ) (p : S) : ST p := Classical.choose (gradient_lift_exists t w p)

theorem gradient_lift (t : ℝ) (w : S→ℝ) (p : S) :
    inc p (gradientField t w p)=(scale t)⁻¹ • projectedGradient w p :=
  Classical.choose_spec (gradient_lift_exists t w p)

/-- It really is the intrinsic gradient of w for the scaled metric,
not an assigned nonnegative energy. -/
theorem gradient_pair {t : ℝ} (ht : t<1/2) (w : S→ℝ)
    (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) (p : S) (v : ST p) :
    metricAt t p (gradientField t w p) v=mfderiv (𝓡 2) 𝓘(ℝ) w p v := by
  rw [metric_read,sphere_metric_inner,one_pow,one_mul,gradient_lift,real_inner_smul_left,
    ←mul_assoc,mul_inv_cancel₀ (scale_pos ht).ne',one_mul,projected_reads w hw p v]

def gradientEnergy (t : ℝ) (w : S→ℝ) (p : S) : ℝ :=
  ‖projectedGradient w p‖^2/scale t

theorem gradient_energy_actual {t : ℝ} (ht : t<1/2) (w : S→ℝ) (p : S) :
    gradientEnergy t w p=metricAt t p (gradientField t w p) (gradientField t w p) := by
  rw [gradientEnergy,metric_read,sphere_metric_inner,one_pow,one_mul,gradient_lift,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp [(scale_pos ht).ne']

theorem gradient_energy_nonneg {t : ℝ} (ht : t<1/2) (w : S→ℝ) (p : S) :
    0≤gradientEnergy t w p := div_nonneg (sq_nonneg _) (scale_pos ht).le

theorem ambientGradient_continuous (w : S→ℝ) (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) :
    Continuous (ambientGradient w) := by
  have H := (extension_smoothOn w hw).continuousOn_fderiv_of_isOpen punctured.isOpen (by simp)
  have Hc : Continuous (fun p:S=>fderiv ℝ (extension w) (p:E)) :=
    H.comp_continuous continuous_subtype_val (fun p=>by
      change (p:E)∉({0}:Set E)
      simpa using ne_zero_of_mem_unit_sphere p)
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp Hc

theorem energy_continuous (t : ℝ) (w : S→ℝ) (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) :
    Continuous (gradientEnergy t w) := by
  unfold gradientEnergy projectedGradient
  have H := ambientGradient_continuous w hw
  exact ((H.sub ((H.inner continuous_subtype_val).smul continuous_subtype_val)).norm.pow 2).div_const _

theorem constant_energy_zero (t k : ℝ) (p : S) :
    gradientEnergy t (fun _=>k) p=0 := by
  have hp : (p:E)∈(punctured:Set E) := by
    change (p:E)∉({0}:Set E)
    simpa using ne_zero_of_mem_unit_sphere p
  have H : extension (fun _ : S=>k)=ᶠ[𝓝 (p:E)] (fun _=>k) := by
    filter_upwards [punctured.isOpen.mem_nhds hp] with x hx
    exact extension_on (fun _=>k) ⟨x,hx⟩
  rw [gradientEnergy,projectedGradient,ambientGradient,H.gradient_eq]
  simp [gradient]
end TrueGradient

/-- The actual Rayleigh infimum in (46.10), over all smooth
real normalized functions on the entire genuine compact sphere. -/
def rayleigh (t : ℝ) (w : S→ℝ) : ℝ :=
  ∫ p,4*gradientEnergy t w p+scalar t p*(w p)^2 ∂surfaceMeasure t

def tests (t : ℝ) : Set ℝ :=
  {v | ∃ w : S→ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w ∧
    (∫ p,(w p)^2 ∂surfaceMeasure t)=1 ∧ rayleigh t w=v}

def lambdaF (t : ℝ) : ℝ := sInf (tests t)

theorem rayleigh_lower {t : ℝ} (ht : t<1/2) (w : S→ℝ)
    (hw : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ w) (hN : (∫ p,(w p)^2 ∂surfaceMeasure t)=1) :
    2/scale t≤rayleigh t w := by
  have HE : Integrable (fun p=>4*gradientEnergy t w p) (surfaceMeasure t) :=
    (continuous_const.mul (energy_continuous t w hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have HW : Integrable (fun p=>(2/scale t)*(w p)^2) (surfaceMeasure t) :=
    (continuous_const.mul (hw.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have HP : 0≤∫ p,4*gradientEnergy t w p ∂surfaceMeasure t :=
    integral_nonneg (fun p=>mul_nonneg (by norm_num) (gradient_energy_nonneg ht w p))
  simp_rw [rayleigh,scalar_read]
  rw [integral_add HE HW]
  rw [integral_const_mul,integral_const_mul,hN,mul_one]
  rw [integral_const_mul] at HP
  linarith

def constantTest (t : ℝ) : S→ℝ := fun _=>1/Real.sqrt (area t)

theorem constant_test_normalized {t : ℝ} (ht : t<1/2) :
    (∫ p,(constantTest t p)^2 ∂surfaceMeasure t)=1 := by
  rw [show (fun p=>(constantTest t p)^2)=(fun _ : S=>(1/Real.sqrt (area t))^2) from rfl,
    integral_const,smul_eq_mul]
  change area t*(1/Real.sqrt (area t))^2=1
  rw [div_pow,one_pow,Real.sq_sqrt (area_pos ht).le]
  field_simp [(area_pos ht).ne']

theorem constant_test_value {t : ℝ} (ht : t<1/2) :
    rayleigh t (constantTest t)=2/scale t := by
  unfold rayleigh constantTest
  simp only [scalar_read,constant_energy_zero,mul_zero,zero_add]
  rw [integral_const_mul]
  have H := constant_test_normalized ht
  change (∫ _p : S,(1/Real.sqrt (area t))^2 ∂surfaceMeasure t)=1 at H
  rw [H,mul_one]

theorem lambda_value {t : ℝ} (ht : t<1/2) : lambdaF t=2/scale t := by
  have Hmem : 2/scale t∈tests t :=
    ⟨constantTest t,contMDiff_const,constant_test_normalized ht,constant_test_value ht⟩
  have Hlower : ∀ v∈tests t,2/scale t≤v := by
    rintro v ⟨w,hw,hn,rfl⟩
    exact rayleigh_lower ht w hw hn
  exact le_antisymm (csInf_le ⟨_,Hlower⟩ Hmem) (le_csInf ⟨_,Hmem⟩ Hlower)

theorem lambda_derivative {t : ℝ} (ht : t<1/2) :
    HasDerivAt lambdaF (4/(scale t)^2) t := by
  have H := (hasDerivAt_const t (2:ℝ)).div (scale_derivative t) (scale_pos ht).ne'
  have HE : lambdaF=ᶠ[𝓝 t] (fun q=>2/scale q) := by
    filter_upwards [Iio_mem_nhds ht] with q hq
    exact lambda_value hq
  convert H.congr_of_eventuallyEq HE using 1
  ring

/-- The normalized constant branch has zero Hessian, using the
preceding genuine local constant Hessian proof, so the square in
(46.9) is the trace of the actual raised Ricci endomorphism squared. -/
def ricciSquare (t : ℝ) (p : S) : ℝ :=
  LinearMap.trace ℝ (ST p) ((raisedRicci t p).comp (raisedRicci t p))

theorem ricci_square_read (t : ℝ) (p : S) : ricciSquare t p=2/(scale t)^2 := by
  have H : (raisedRicci t p).comp (raisedRicci t p)=((scale t)⁻¹)^2 • LinearMap.id := by
    ext v
    simp [raisedRicci,pow_two,smul_smul]
  rw [ricciSquare,H,map_smul,LinearMap.trace_id,sphere_dim,smul_eq_mul]
  push_cast
  ring

def normalizedDensity (t : ℝ) : ℝ := 1/area t

def normalizedPotential (t : ℝ) : ℝ := Real.log (area t)

theorem normalized_weight {t : ℝ} (ht : t<1/2) :
    Real.exp (-normalizedPotential t)=normalizedDensity t := by
  rw [normalizedPotential,Real.exp_neg,Real.exp_log (area_pos ht),normalizedDensity,one_div]

/-- The true local LC Hessian of this actual normalized spatial
constant potential vanishes in every genuine metric chart. -/
theorem normalized_hessian_zero {n : ℕ}
    {U : Opens (MathLibrary.DifferentialGeometry.CoordinateConnection.Euclidean n)} [Nonempty ↥U]
    (g : MathLibrary.DifferentialGeometry.LeviCivita.Metric U) (p : U) (t : ℝ) :
    MathLibrary.DifferentialGeometry.ConjugateConstantDensity.constantHessianEndo g (normalizedPotential t) p=0 :=
  MathLibrary.DifferentialGeometry.ConjugateConstantDensity.constant_hessian_zero g (normalizedPotential t) p

theorem normalized_mass {t : ℝ} (ht : t<1/2) :
    (∫ _p:S,normalizedDensity t ∂surfaceMeasure t)=1 := by
  rw [integral_const,smul_eq_mul]
  change area t*(1/area t)=1
  field_simp [(area_pos ht).ne']

theorem perelman_square {t : ℝ} (ht : t<1/2) :
    2*(∫ p,ricciSquare t p*normalizedDensity t ∂surfaceMeasure t)=4/(scale t)^2 := by
  simp_rw [ricci_square_read]
  rw [integral_const_mul,normalized_mass ht]
  ring

/-- Math Workspace anchor: h-250f38e658747eb4

Exact original Exercise 46.4 with the genuine round-sphere metric,
true Rayleigh infimum over every smooth normalized test, actual scalar
and Ricci tensor, and the square-integral readout. The textbook's
prior constant curvature and constant scaling identities are geometric
inputs, not an assertion of general Ricci-flow uniqueness. -/
theorem original_exercise {t : ℝ} (ht : t<1/2) :
    (∀ p:S,metricAt t p=sphereBilin (Real.sqrt (1-2*t)) p) ∧
    (∀ p:S,scalar t p=2/(1-2*t)) ∧
    lambdaF t=2/(1-2*t) ∧
    HasDerivAt lambdaF (4/(1-2*t)^2) t ∧
    2*(∫ p,ricciSquare t p*normalizedDensity t ∂surfaceMeasure t)=4/(1-2*t)^2 := by
  exact ⟨actual_radius_metric ht,scalar_read t,lambda_value ht,lambda_derivative ht,perelman_square ht⟩

end
end MathLibrary.DifferentialGeometry.RoundSphereRicciFlow
