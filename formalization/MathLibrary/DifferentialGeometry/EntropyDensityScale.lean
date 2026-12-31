import MathLibrary.DifferentialGeometry.ConstantWarpProduct
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

namespace MathLibrary.DifferentialGeometry.EntropyDensityScale
open Set Filter MeasureTheory Module Manifold ChartedSpace IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open MathLibrary.DifferentialGeometry.RiemannianMetrics (RiemannianMetric matrixOf matrix_apply)
open MathLibrary.DifferentialGeometry.ConstantWarpProduct (scaledMetric scaled_reading)

noncomputable section

/-- Literal normalized heat density (47.1), in arbitrary finite
dimension, including n=0. -/
def density (n : ℕ) (τ f : ℝ) : ℝ :=
  (4*Real.pi*τ)^(-((n:ℝ)/2))*Real.exp (-f)

theorem base_pos {τ : ℝ} (hτ : 0<τ) : 0<4*Real.pi*τ :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ

theorem density_pos (n : ℕ) {τ : ℝ} (hτ : 0<τ) (f : ℝ) : 0<density n τ f :=
  mul_pos (Real.rpow_pos_of_pos (base_pos hτ) _) (Real.exp_pos _)

theorem density_exp (n : ℕ) {τ : ℝ} (hτ : 0<τ) (f : ℝ) :
    density n τ f=Real.exp (-((n:ℝ)/2)*Real.log (4*Real.pi*τ)-f) := by
  rw [density,Real.rpow_def_of_pos (base_pos hτ),← Real.exp_add]
  congr 1
  ring

/-- Full actual density ratio for arbitrary positive τ,b and potential
value f, with any constant shift C. -/
theorem density_ratio (n : ℕ) {τ b : ℝ} (hτ : 0<τ) (hb : 0<b) (f C : ℝ) :
    density n (b*τ) (f+C)=
      Real.exp (-((n:ℝ)/2)*Real.log b-C)*density n τ f := by
  rw [density_exp n (mul_pos hb hτ),density_exp n hτ,←Real.exp_add]
  rw [show 4*Real.pi*(b*τ)=b*(4*Real.pi*τ) by ring,
    Real.log_mul hb.ne' (base_pos hτ).ne']
  congr 1
  ring

/-- The original necessary and sufficient constant shift, with its
sign established rather than assumed. -/
theorem fixed_density_iff (n : ℕ) {τ b : ℝ} (hτ : 0<τ) (hb : 0<b) (f C : ℝ) :
    density n (b*τ) (f+C)=density n τ f ↔ C=-((n:ℝ)/2)*Real.log b := by
  rw [density_ratio n hτ hb]
  constructor
  · intro H
    have H1 : Real.exp (-((n:ℝ)/2)*Real.log b-C)=1 :=
      mul_right_cancel₀ (density_pos n hτ f).ne' (by simpa only [one_mul] using H)
    have H0 := Real.exp_injective (H1.trans Real.exp_zero.symm)
    linarith
  · intro H
    rw [H,sub_self,Real.exp_zero,one_mul]

section ActualMeasure
variable {M : Type*} [MeasurableSpace M]

/-- Actual weighted volume measure, not a prescribed normalization
number. The unweighted μ is the original Riemannian volume. -/
def heatMeasure (μ : Measure M) (n : ℕ) (τ : ℝ) (f : M→ℝ) : Measure M :=
  μ.withDensity (fun x=>ENNReal.ofReal (density n τ (f x)))

/-- The full change of heat measure under a scale-time change and an
arbitrary constant potential shift, as an actual measure equality. -/
theorem shifted_measure_ratio (μ : Measure M) (n : ℕ) {τ b : ℝ}
    (hτ : 0<τ) (hb : 0<b) (f : M→ℝ) (C : ℝ) :
    heatMeasure μ n (b*τ) (fun x=>f x+C)=
      ENNReal.ofReal (Real.exp (-((n:ℝ)/2)*Real.log b-C)) • heatMeasure μ n τ f := by
  unfold heatMeasure
  have H : (fun x=>ENNReal.ofReal (density n (b*τ) (f x+C)))=
      ENNReal.ofReal (Real.exp (-((n:ℝ)/2)*Real.log b-C)) •
        (fun x=>ENNReal.ofReal (density n τ (f x))) := by
    funext x
    rw [density_ratio n hτ hb,ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  rw [H,withDensity_smul' _ _ ENNReal.ofReal_ne_top]

theorem shifted_measure_invariant (μ : Measure M) (n : ℕ) {τ b : ℝ}
    (hτ : 0<τ) (hb : 0<b) (f : M→ℝ) :
    heatMeasure μ n (b*τ) (fun x=>f x-((n:ℝ)/2)*Real.log b)=
      heatMeasure μ n τ f := by
  have H : (fun x=>f x-((n:ℝ)/2)*Real.log b)=
      (fun x=>f x+(-((n:ℝ)/2)*Real.log b)) := by funext x; ring
  rw [H,shifted_measure_ratio μ n hτ hb,sub_self,Real.exp_zero,ENNReal.ofReal_one,one_smul]

/-- In particular for the actual normalized volume measure, unit mass
is preserved if and only if this very shift is made. -/
theorem normalized_shift_iff (μ : Measure M) (n : ℕ) {τ b : ℝ}
    (hτ : 0<τ) (hb : 0<b) (f : M→ℝ) (C : ℝ)
    (hN : (heatMeasure μ n τ f).real univ=1) :
    (heatMeasure μ n (b*τ) (fun x=>f x+C)).real univ=1 ↔
      C=-((n:ℝ)/2)*Real.log b := by
  rw [shifted_measure_ratio μ n hτ hb,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change Real.exp (-((n:ℝ)/2)*Real.log b-C)*(heatMeasure μ n τ f).real univ=1 ↔ _
  rw [hN,mul_one]
  constructor
  · intro H
    have H0 := Real.exp_injective (H.trans Real.exp_zero.symm)
    linarith
  · intro H
    rw [H,sub_self,Real.exp_zero]

/-- The exact prior unweighted volume scale when g becomes bg.
A global volume construction is not assumed completed here; its
actual local determinant identity is proved below. -/
def scaledVolume (μ : Measure M) (n : ℕ) (b : ℝ) : Measure M :=
  ENNReal.ofReal (b^((n:ℝ)/2)) • μ

theorem scale_cancel (n : ℕ) {b : ℝ} (hb : 0<b) :
    b^((n:ℝ)/2)*Real.exp (-((n:ℝ)/2)*Real.log b)=1 := by
  rw [Real.rpow_def_of_pos hb,←Real.exp_add]
  convert Real.exp_zero using 1
  ring

/-- Simultaneously scaling the actual volume in its source scaling
law and the time parameter leaves the whole heat measure fixed
without any potential shift. -/
theorem simultaneous_measure_invariant (μ : Measure M) (n : ℕ) {τ b : ℝ}
    (hτ : 0<τ) (hb : 0<b) (f : M→ℝ) :
    heatMeasure (scaledVolume μ n b) n (b*τ) f=heatMeasure μ n τ f := by
  have H : heatMeasure (scaledVolume μ n b) n (b*τ) f=
      ENNReal.ofReal (b^((n:ℝ)/2)) • heatMeasure μ n (b*τ) f := by
    rw [heatMeasure,scaledVolume,withDensity_smul_measure]
    rfl
  have HD : heatMeasure μ n (b*τ) f=
      ENNReal.ofReal (Real.exp (-((n:ℝ)/2)*Real.log b)) • heatMeasure μ n τ f := by
    simpa only [add_zero,sub_zero] using shifted_measure_ratio μ n hτ hb f 0
  rw [H,HD,smul_smul,←ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _),scale_cancel n hb,
    ENNReal.ofReal_one,one_smul]
end ActualMeasure

section TrueMetricChart
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M]
variable (g : RiemannianMetric (ι:=Fin n) (M:=M))

/-- Actual global smooth metric after multiplying g by b; reuse the
previous actual metric construction with a=sqrt b. -/
def metricScale {b : ℝ} (hb : 0<b) : RiemannianMetric (ι:=Fin n) (M:=M) :=
  scaledMetric g (Real.sqrt b) (Real.sqrt_pos.mpr hb)

variable {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e∈maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M) (hp : p∈e.source)

theorem scaled_chart_matrix {b : ℝ} (hb : 0<b) :
    matrixOf ((metricScale g hb).bilinear p) he hp=b • matrixOf (g.bilinear p) he hp := by
  ext i j
  rw [Matrix.smul_apply,matrix_apply,matrix_apply]
  change MathLibrary.DifferentialGeometry.ConstantWarpProduct.scaledField g (Real.sqrt b) p _ _=_
  rw [scaled_reading,Real.sq_sqrt hb.le,smul_eq_mul]

def chartVolume : ℝ := Real.sqrt (matrixOf (g.bilinear p) he hp).det

theorem sqrt_pow_eq_rpow (n : ℕ) {b : ℝ} (hb : 0<b) :
    Real.sqrt (b^n)=b^((n:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast b n,←Real.rpow_mul hb.le]
  congr 1
  ring

/-- The actual Riemannian volume Jacobian of the true chart metric
scales by b^(n/2), proved via its determinant, not assumed as a
new metric-volume relationship. -/
theorem chart_volume_scale {b : ℝ} (hb : 0<b) :
    chartVolume (metricScale g hb) he hp=b^((n:ℝ)/2)*chartVolume g he hp := by
  rw [chartVolume,chartVolume,scaled_chart_matrix g he hp hb,Matrix.det_smul,Fintype.card_fin,
    Real.sqrt_mul (pow_nonneg hb.le _),sqrt_pow_eq_rpow n hb]

/-- In every actual compatible coordinate chart the full local
Riemannian heat volume density is unchanged by simultaneous scale,
without any shift in the potential. -/
theorem simultaneous_chart_invariant {b τ : ℝ} (hb : 0<b) (hτ : 0<τ) (f : ℝ) :
    density n (b*τ) f*chartVolume (metricScale g hb) he hp=
      density n τ f*chartVolume g he hp := by
  have HD : density n (b*τ) f=Real.exp (-((n:ℝ)/2)*Real.log b)*density n τ f := by
    simpa only [add_zero,sub_zero] using density_ratio n hτ hb f 0
  rw [HD,chart_volume_scale g he hp hb]
  calc
    _ = (b^((n:ℝ)/2)*Real.exp (-((n:ℝ)/2)*Real.log b)) *
        (density n τ f*chartVolume g he hp) := by ring
    _ = _ := by rw [scale_cancel n hb,one_mul]

omit [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M] in
/-- A constant shift really retains smoothness of every original
smooth potential on the genuine manifold. -/
theorem shifted_smooth (f : M→ℝ) (hf : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) 𝓘(ℝ) ∞ f)
    (C : ℝ) : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) 𝓘(ℝ) ∞ (fun x=>f x+C) := by
  let F : C^∞⟮𝓘(ℝ,EuclideanSpace ℝ (Fin n)), M; 𝓘(ℝ), ℝ⟯ := ⟨f,hf⟩
  let G : C^∞⟮𝓘(ℝ,EuclideanSpace ℝ (Fin n)), M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun _=>C,contMDiff_const⟩
  exact (F+G).contMDiff
end TrueMetricChart

/-- Math Workspace anchor: h-b7ec6d3232cbeb6f

Exact original Exercise 47.1: full pointwise shift criterion and
actual weighted volume equality for fixed g and arbitrary f; plus
the paired answer's simultaneous volume-scale cancellation. -/
theorem original_exercise {M : Type*} [MeasurableSpace M] [Nonempty M]
    (μ : Measure M) (n : ℕ) {τ b : ℝ} (hτ : 0<τ) (hb : 0<b) (f : M→ℝ) (C : ℝ) :
    ((∀ x,density n (b*τ) (f x+C)=density n τ (f x)) ↔
      C=-((n:ℝ)/2)*Real.log b) ∧
    (C=-((n:ℝ)/2)*Real.log b→
      heatMeasure μ n (b*τ) (fun x=>f x+C)=heatMeasure μ n τ f) ∧
    heatMeasure (scaledVolume μ n b) n (b*τ) f=heatMeasure μ n τ f := by
  refine ⟨?_,?_,simultaneous_measure_invariant μ n hτ hb f⟩
  · constructor
    · intro h
      let x : M := Classical.choice ‹Nonempty M›
      exact (fixed_density_iff n hτ hb (f x) C).mp (h x)
    · intro h x
      exact (fixed_density_iff n hτ hb (f x) C).mpr h
  · intro h
    rw [shifted_measure_ratio μ n hτ hb,h,sub_self,Real.exp_zero,ENNReal.ofReal_one,one_smul]

end
end MathLibrary.DifferentialGeometry.EntropyDensityScale
