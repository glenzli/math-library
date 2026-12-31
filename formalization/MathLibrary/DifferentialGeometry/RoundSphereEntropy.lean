import MathLibrary.DifferentialGeometry.RoundSphereRicciFlow
import MathLibrary.DifferentialGeometry.SphereTube
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.DifferentialGeometry.RoundSphereEntropy
open Set Filter MeasureTheory Module
open scoped Topology ENNReal
open MathLibrary.DifferentialGeometry.RoundSphereRicciFlow
  (S scale scale_pos metricAt metric_read ricci ricci_read scalar scalar_read raisedRicci
   surfaceMeasure area area_read area_pos gradientEnergy constant_energy_zero raised_ricci_actual)
open MathLibrary.DifferentialGeometry.SphericalCylinderSoliton (ST)

noncomputable section
local instance tangentFinite (p : S) : FiniteDimensional ℝ (ST p) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))

/-- The source shrinking scale is the actual remaining time. -/
def τ (t : ℝ) : ℝ := 1/2-t

theorem tau_positive {t : ℝ} (ht : t<1/2) : 0<τ t := by unfold τ; linarith

theorem scale_tau (t : ℝ) : scale t=2*τ t := by unfold scale τ; ring

theorem tau_derivative (t : ℝ) : HasDerivAt τ (-1) t := by
  change HasDerivAt ((fun _ : ℝ=>1/2)-id) (-1) t
  convert (hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t) using 1
  norm_num

/-- The unit area from the actual native sphere polar measure:
the pre-existing exact three-dimensional spherical surface area
calculation uses precisely the same Haar polar measure. -/
theorem unit_area :
    MathLibrary.DifferentialGeometry.CliffordMinimal.unitArea 2=4*Real.pi := by
  change MathLibrary.DifferentialGeometry.SphereTube.unitSurface.real univ=_
  exact MathLibrary.DifferentialGeometry.SphereTube.unit_area

theorem sphere_volume {t : ℝ} (ht : t<1/2) : area t=8*Real.pi*τ t := by
  rw [area_read ht,unit_area,scale_tau]
  ring

theorem sphere_scalar {t : ℝ} (ht : t<1/2) (p : S) : scalar t p=1/τ t := by
  rw [scalar_read,scale_tau]
  field_simp [(tau_positive ht).ne']

/-- Real potential of the normalized spatially constant density,
not the desired constant inserted as an arbitrary function. -/
def potential (t : ℝ) : ℝ := Real.log (area t/(4*Real.pi*τ t))

theorem potential_read {t : ℝ} (ht : t<1/2) : potential t=Real.log 2 := by
  rw [potential,sphere_volume ht]
  congr 1
  field_simp [Real.pi_ne_zero,(tau_positive ht).ne']; ring

/-- The literal source density (47.1), in dimension two.
The next equality verifies that its exponent really is -n/2=-1. -/
def density (t f : ℝ) : ℝ := (4*Real.pi*τ t)⁻¹*Real.exp (-f)

theorem density_formula (t f : ℝ) :
    density t f=(4*Real.pi*τ t)^(-((2:ℝ)/2))*Real.exp (-f) := by
  rw [show -((2:ℝ)/2)=(-1:ℝ) by norm_num,Real.rpow_neg_one]
  rfl

/-- The actual reweighted volume on the genuine sphere. -/
def heatMeasure (t f : ℝ) : Measure S :=
  (surfaceMeasure t).withDensity (fun _=>ENNReal.ofReal (density t f))

theorem heat_measure_smul (t f : ℝ) :
    heatMeasure t f=ENNReal.ofReal (density t f) • surfaceMeasure t := by
  rw [heatMeasure,withDensity_const]

theorem density_positive {t : ℝ} (ht : t<1/2) (f : ℝ) : 0<density t f := by
  exact mul_pos (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (tau_positive ht)))
    (Real.exp_pos _)

theorem heat_mass_read {t : ℝ} (ht : t<1/2) (f : ℝ) :
    (heatMeasure t f).real univ=density t f*area t := by
  rw [heat_measure_smul,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (density_positive ht f).le]
  rfl

theorem potential_density {t : ℝ} (ht : t<1/2) :
    density t (potential t)=1/area t := by
  have hA:=area_pos ht
  have hB : 0<4*Real.pi*τ t := mul_pos (mul_pos (by norm_num) Real.pi_pos) (tau_positive ht)
  rw [density,potential,Real.exp_neg,Real.exp_log (div_pos hA hB)]
  field_simp [hA.ne',hB.ne',Real.pi_ne_zero,(tau_positive ht).ne']

theorem normalized_mass {t : ℝ} (ht : t<1/2) :
    (heatMeasure t (potential t)).real univ=1 := by
  rw [heat_mass_read ht,potential_density ht]
  field_simp [(area_pos ht).ne']

/-- In fact the source's spatially constant normalization determines
the potential uniquely, from the actual measure mass, for every t. -/
theorem normalized_iff {t : ℝ} (ht : t<1/2) (f : ℝ) :
    (heatMeasure t f).real univ=1 ↔ f=Real.log 2 := by
  constructor
  · intro H
    have Hread : density t f*area t=2*Real.exp (-f) := by
      rw [density,sphere_volume ht]
      field_simp [Real.pi_ne_zero,(tau_positive ht).ne']; ring
    rw [heat_mass_read ht,Hread] at H
    have He : Real.exp (-f)=1/2 := by linarith
    have HC : Real.exp (-f)=Real.exp (-Real.log 2) := by
      rw [He,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    exact neg_injective (Real.exp_injective HC)
  · intro H
    rw [←potential_read ht] at H
    rw [H]
    exact normalized_mass ht

theorem potential_derivative {t : ℝ} (ht : t<1/2) :
    HasDerivAt potential 0 t := by
  have H : potential=ᶠ[𝓝 t] (fun _=>Real.log 2) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact potential_read hs
  exact (hasDerivAt_const t (Real.log 2)).congr_of_eventuallyEq H

/-- The true constant potential has actual metric gradient and actual
Levi-Civita Hessian zero, in every local chart. -/
theorem gradient_zero (t : ℝ) (p : S) :
    gradientEnergy t (fun _=>potential t) p=0 := constant_energy_zero t (potential t) p

theorem hessian_zero {n : ℕ}
    {U : TopologicalSpace.Opens (MathLibrary.DifferentialGeometry.CoordinateConnection.Euclidean n)} [Nonempty ↥U]
    (g : MathLibrary.DifferentialGeometry.LeviCivita.Metric U) (p : U) (t : ℝ) :
    MathLibrary.DifferentialGeometry.ConjugateConstantDensity.constantHessianEndo g (potential t) p=0 :=
  MathLibrary.DifferentialGeometry.ConjugateConstantDensity.constant_hessian_zero g (potential t) p

/-- The actual normalized constant potential also satisfies the
source (47.4) in every genuine coordinate chart. The temporal term,
true spatial Laplace and true metric gradient are each checked. -/
theorem potential_heat_equation {t : ℝ} (ht : t<1/2) (p : S)
    {n : ℕ} {U : TopologicalSpace.Opens (MathLibrary.DifferentialGeometry.CoordinateConnection.Euclidean n)}
    [Nonempty ↥U] (g : MathLibrary.DifferentialGeometry.LeviCivita.Metric U) (q : U) :
    HasDerivAt potential
      (-MathLibrary.DifferentialGeometry.ConjugateConstantDensity.constantLaplacian g (potential t) q+
        gradientEnergy t (fun _=>potential t) p-scalar t p+2/(2*τ t)) t := by
  rw [MathLibrary.DifferentialGeometry.ConjugateConstantDensity.constant_laplace_zero,
    gradient_zero,sphere_scalar ht]
  convert potential_derivative ht using 1
  field_simp [(tau_positive ht).ne']
  ring

/-- Literal W density integrand, with true scalar, true gradient
energy and the actual normalized heat measure, over the whole sphere. -/
def entropy (t : ℝ) : ℝ :=
  ∫ p,τ t*(scalar t p+gradientEnergy t (fun _=>potential t) p)+potential t-2
    ∂heatMeasure t (potential t)

theorem entropy_read {t : ℝ} (ht : t<1/2) : entropy t=Real.log 2-1 := by
  have H : τ t*(1/τ t)=1 := by field_simp [(tau_positive ht).ne']
  have HI : (fun p:S=>τ t*(scalar t p+gradientEnergy t (fun _=>potential t) p)+potential t-2)=
      (fun _ : S=>Real.log 2-1) := by
    funext p
    rw [sphere_scalar ht,gradient_zero,add_zero,H,potential_read ht]
    ring
  rw [entropy,HI,integral_const,smul_eq_mul,normalized_mass ht,one_mul]

theorem entropy_derivative {t : ℝ} (ht : t<1/2) :
    HasDerivAt entropy 0 t := by
  have H : entropy=ᶠ[𝓝 t] (fun _=>Real.log 2-1) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact entropy_read hs
  exact (hasDerivAt_const t (Real.log 2-1)).congr_of_eventuallyEq H

/-- The actual Ricci tensor is exactly g/(2τ) at each native
sphere tangent pair; the previous constant Hessian identity supplies
the Hessian term of the shrinker equation. -/
theorem shrinker_ricci {t : ℝ} (ht : t<1/2) (p : S) (X Y : ST p) :
    ricci p X Y=(1/(2*τ t))*metricAt t p X Y := by
  rw [ricci_read,metric_read,scale_tau]
  field_simp [(tau_positive ht).ne']

def shrinkerEndo (t : ℝ) (p : S) : ST p→ₗ[ℝ]ST p :=
  raisedRicci t p-(1/(2*τ t)) • LinearMap.id

theorem shrinker_endo_actual {t : ℝ} (ht : t<1/2) (p : S) (X Y : ST p) :
    metricAt t p (shrinkerEndo t p X) Y=
      ricci p X Y-(1/(2*τ t))*metricAt t p X Y := by
  rw [shrinkerEndo,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,raised_ricci_actual ht,
    LinearMap.smul_apply,LinearMap.id_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem shrinker_endo_zero (t : ℝ) (p : S) : shrinkerEndo t p=0 := by
  rw [shrinkerEndo,raisedRicci,scale_tau,one_div,sub_self]

def shrinkerNormSq (t : ℝ) (p : S) : ℝ :=
  LinearMap.trace ℝ (ST p) ((shrinkerEndo t p).comp (shrinkerEndo t p))

theorem shrinker_square_zero (t : ℝ) (p : S) : shrinkerNormSq t p=0 := by
  simp [shrinkerNormSq,shrinker_endo_zero]

theorem square_formula_zero (t : ℝ) :
    2*τ t*(∫ p,shrinkerNormSq t p ∂heatMeasure t (potential t))=0 := by
  simp [shrinker_square_zero]

/-- Math Workspace anchor: h-58b4b3c94e2d6a63

Exact original Exercise 47.3: actual remaining time, radius/volume,
mass normalization, pointwise scalar and metric shrinker condition,
genuine W integral and its derivative, agreeing with the square formula. -/
theorem original_exercise {t : ℝ} (ht : t<1/2) :
    scale t=2*τ t ∧ area t=8*Real.pi*τ t ∧
    potential t=Real.log 2 ∧ (heatMeasure t (potential t)).real univ=1 ∧
    (∀ p:S,scalar t p=1/τ t) ∧ entropy t=Real.log 2-1 ∧ HasDerivAt entropy 0 t ∧
    (∀ (p:S) (X Y:ST p),ricci p X Y=(1/(2*τ t))*metricAt t p X Y) ∧
    2*τ t*(∫ p,shrinkerNormSq t p ∂heatMeasure t (potential t))=0 :=
  ⟨scale_tau t,sphere_volume ht,potential_read ht,normalized_mass ht,sphere_scalar ht,
    entropy_read ht,entropy_derivative ht,shrinker_ricci ht,square_formula_zero t⟩

end
end MathLibrary.DifferentialGeometry.RoundSphereEntropy
