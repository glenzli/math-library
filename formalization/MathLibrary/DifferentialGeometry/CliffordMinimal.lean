import MathLibrary.DifferentialGeometry.SphericalFoci
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.DifferentialGeometry.CliffordMinimal
open Set Metric MeasureTheory Module
open scoped Topology Real InnerProductSpace RealInnerProductSpace BigOperators ENNReal

noncomputable section
open MathLibrary.DifferentialGeometry.FiberMoment (E omega omega_pos)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (normalBasis)
open MathLibrary.DifferentialGeometry.SphericalFoci
  (Ambient position normal position_mem position_unit normal_unit
  factorTangent actualTangent tangent_iff meanTrace trace_minimal_criterion
  shape first second shape_first shape_second tangent_factor_dimension parallel parallel_formula)
  
/-- The actual distinguished angle in the positive-radius family. -/
def α₀ : ℝ := Real.arctan (Real.sqrt (3/2))

theorem alpha_pos : 0<α₀ := by
  rw [α₀,Real.arctan_pos]
  positivity

theorem alpha_lt : α₀<π/2 := Real.arctan_lt_pi_div_two _

theorem tan_sq : (Real.tan α₀)^2=3/2 := by
  rw [α₀,Real.tan_arctan,Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2)]

theorem radius_squares : (Real.cos α₀)^2=2/5 ∧ (Real.sin α₀)^2=3/5 := by
  rw [α₀,Real.cos_sq_arctan,Real.sin_sq_arctan,Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2)]
  norm_num

theorem minimal_radii : Real.cos α₀=Real.sqrt (2/5) ∧ Real.sin α₀=Real.sqrt (3/5) := by
  have hc := SphericalFoci.cos_pos alpha_pos alpha_lt
  have hs := SphericalFoci.sin_pos alpha_pos alpha_lt
  constructor
  · apply (sq_eq_sq₀ hc.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2/5),radius_squares.1]
  · apply (sq_eq_sq₀ hs.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3/5),radius_squares.2]

theorem stationary : meanTrace 2 3 α₀=0 := by
  apply (trace_minimal_criterion 2 3 (by decide) _ alpha_pos alpha_lt).mpr
  simpa using tan_sq

theorem unique_minimal (α : ℝ) (ha : 0<α) (hb : α<π/2)
    (h : meanTrace 2 3 α=0) : α=α₀ := by
  have H := (trace_minimal_criterion 2 3 (by decide) α ha hb).mp h
  norm_num at H
  have ht : Real.tan α=Real.sqrt (3/2) := by
    apply (sq_eq_sq₀ (Real.tan_pos_of_pos_of_lt_pi_div_two ha hb).le (Real.sqrt_nonneg _)).mp
    rw [H,Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2)]
  exact (Real.arctan_eq_of_tan_eq ht ⟨by linarith [Real.pi_pos],hb⟩).symm

theorem positive_ratio : Real.sin α₀/Real.cos α₀=Real.sqrt (3/2) := by
  rw [←Real.tan_eq_sin_div_cos,α₀,Real.tan_arctan]

theorem inverse_ratio : Real.cos α₀/Real.sin α₀=Real.sqrt (2/3) := by
  have hc := SphericalFoci.cos_pos alpha_pos alpha_lt
  have hs := SphericalFoci.sin_pos alpha_pos alpha_lt
  apply (sq_eq_sq₀ (div_nonneg hc.le hs.le) (Real.sqrt_nonneg _)).mp
  rw [div_pow,radius_squares.1,radius_squares.2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)]
  norm_num

theorem minimal_shape_first (w : Ambient 2 3) (a : E 2) :
    shape α₀ w (first a)=(-Real.sqrt (3/2)) • first a := by
  rw [shape_first,neg_div,positive_ratio]

theorem minimal_shape_second (w : Ambient 2 3) (b : E 3) :
    shape α₀ w (second b)=Real.sqrt (2/3) • second b := by
  rw [shape_second,inverse_ratio]

theorem first_norm_sq (a : E 2) : ‖(first a : Ambient 2 3)‖^2=‖a‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖^2+‖(0:E 3)‖^2=‖a‖^2
  simp

theorem second_norm_sq (b : E 3) : ‖(second b : Ambient 2 3)‖^2=‖b‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:E 2)‖^2+‖b‖^2=‖b‖^2
  simp

/-- This is an actual square-norm sum over the full orthogonal angular
frames in the tangent space, applying the derivative-defined shape
operator to each basis vector. -/
def shapeSquare (u : E 2) (v : E 3) (hu : ‖u‖=1) (hv : ‖v‖=1) : ℝ :=
  (∑ i : Fin 2,‖shape α₀ (position α₀ u v) (first ((normalBasis u hu i).val))‖^2)+
  (∑ j : Fin 3,‖shape α₀ (position α₀ u v) (second ((normalBasis v hv j).val))‖^2)

theorem actual_shape_square (u : E 2) (v : E 3) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    shapeSquare u v hu hv=5 := by
  have A (i : Fin 2) :
      ‖shape α₀ (position α₀ u v) (first ((normalBasis u hu i).val))‖^2=3/2 := by
    have hn : ‖(normalBasis u hu i).val‖=1 := (normalBasis u hu).orthonormal.1 i
    rw [minimal_shape_first,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2),first_norm_sq,hn]
    norm_num
  have B (j : Fin 3) :
      ‖shape α₀ (position α₀ u v) (second ((normalBasis v hv j).val))‖^2=2/3 := by
    have hn : ‖(normalBasis v hv j).val‖=1 := (normalBasis v hv).orthonormal.1 j
    rw [minimal_shape_second,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3),second_norm_sq,hn]
    norm_num
  simp only [shapeSquare,A,B,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

/-- Euclidean Haar polar surface measure on the actual unit sphere. -/
def unitMeasure (m : ℕ) : Measure (Metric.sphere (0:E m) 1) :=
  (volume : Measure (E m)).toSphere

def unitArea (m : ℕ) : ℝ := (unitMeasure m).real univ

theorem unitArea_formula (m : ℕ) : unitArea m=(m+1:ℝ)*omega m := by
  rw [unitArea,unitMeasure,Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin]
  change ((m+1:ℕ):ℝ)*omega m=(m+1:ℝ)*omega m
  push_cast
  rfl

theorem unitArea_pos (m : ℕ) : 0<unitArea m := by
  rw [unitArea_formula]
  exact mul_pos (by positivity) (omega_pos m)

/-- Radius map on the actual sphere, not just a formal radius variable. -/
def radiusMap (m : ℕ) (r : ℝ) (hr : 0<r) (x : Metric.sphere (0:E m) 1) :
    Metric.sphere (0:E m) r :=
  ⟨r • x.val,by
    have h : ‖x.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,h,mul_one]⟩

theorem radiusMap_continuous (m : ℕ) (r : ℝ) (hr : 0<r) :
    Continuous (radiusMap m r hr) :=
  (continuous_const.smul continuous_subtype_val).subtype_mk _

/-- Actual Fréchet derivative of the radial scaling. -/
theorem radial_derivative {m : ℕ} (r : ℝ) (u a : E m) :
    fderiv ℝ (fun x : E m=>r • x) u a=r • a := by
  have H : HasFDerivAt (fun x : E m=>r • x) (r • ContinuousLinearMap.id ℝ (E m)) u := by
    convert ((hasFDerivAt_id u).const_smul r) using 1
  rw [H.fderiv]
  rfl

def radialGram {m : ℕ} (r : ℝ) (u : E m) (hu : ‖u‖=1) :
    Matrix (Fin m) (Fin m) ℝ := fun i j=>
  ⟪fderiv ℝ (fun x : E m=>r • x) u (normalBasis u hu i).val,
    fderiv ℝ (fun x : E m=>r • x) u (normalBasis u hu j).val⟫_ℝ

theorem radialGram_diagonal {m : ℕ} (r : ℝ) (u : E m) (hu : ‖u‖=1) :
    radialGram r u hu=Matrix.diagonal (fun _ : Fin m=>r^2) := by
  ext i j
  change ⟪fderiv ℝ (fun x : E m=>r • x) u (normalBasis u hu i).val,
    fderiv ℝ (fun x : E m=>r • x) u (normalBasis u hu j).val⟫_ℝ=_
  have H : ⟪(normalBasis u hu i).val,(normalBasis u hu j).val⟫_ℝ=if i=j then 1 else 0 :=
    (normalBasis u hu).inner_eq_ite i j
  rw [radial_derivative,radial_derivative,real_inner_smul_left,real_inner_smul_right,H]
  by_cases h : i=j <;> simp [h,pow_two]

theorem radial_area_factor {m : ℕ} (r : ℝ) (hr : 0<r) (u : E m) (hu : ‖u‖=1) :
    Real.sqrt (radialGram r u hu).det=r^m := by
  rw [radialGram_diagonal,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←pow_mul,Nat.mul_comm 2 m,pow_mul,Real.sqrt_sq (pow_nonneg hr.le _)]

/-- Radius-scaled surface measure with the proved Jacobian factor. -/
def radiusMeasure (m : ℕ) (r : ℝ) (hr : 0<r) : Measure (Metric.sphere (0:E m) r) :=
  ENNReal.ofReal (r^m) • Measure.map (radiusMap m r hr) (unitMeasure m)

theorem actual_radius_area (m : ℕ) (r : ℝ) (hr : 0<r) :
    (radiusMeasure m r hr).real univ=r^m*unitArea m := by
  rw [radiusMeasure,measureReal_def,Measure.smul_apply,
    Measure.map_apply (radiusMap_continuous m r hr).measurable MeasurableSet.univ,
    preimage_univ,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

instance radiusMeasure_finite (m : ℕ) (r : ℝ) (hr : 0<r) : IsFiniteMeasure (radiusMeasure m r hr) := by
  letI : IsFiniteMeasure (unitMeasure m) := by unfold unitMeasure; infer_instance
  refine ⟨?_⟩
  rw [radiusMeasure,Measure.smul_apply,
    Measure.map_apply (radiusMap_continuous m r hr).measurable MeasurableSet.univ,preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def productMeasure (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    Measure (Metric.sphere (0:E 2) r × Metric.sphere (0:E 3) s) :=
  (radiusMeasure 2 r hr).prod (radiusMeasure 3 s hs)

theorem actual_product_area (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    (productMeasure r s hr hs).real univ=unitArea 2*unitArea 3*r^2*s^3 := by
  rw [productMeasure,←Set.univ_prod_univ,measureReal_prod_prod,actual_radius_area,actual_radius_area]
  ring

def area (α : ℝ) : ℝ := unitArea 2*unitArea 3*(Real.cos α)^2*(Real.sin α)^3

theorem area_actual (α : ℝ) (hα : 0<α) (hα' : α<π/2) :
    (productMeasure (Real.cos α) (Real.sin α)
      (SphericalFoci.cos_pos hα hα') (SphericalFoci.sin_pos hα hα')).real univ=area α :=
  actual_product_area _ _ (SphericalFoci.cos_pos hα hα') (SphericalFoci.sin_pos hα hα')

theorem area_pos : 0<area α₀ := by
  unfold area
  exact mul_pos (mul_pos (mul_pos (unitArea_pos 2) (unitArea_pos 3))
    (pow_pos (SphericalFoci.cos_pos alpha_pos alpha_lt) _))
    (pow_pos (SphericalFoci.sin_pos alpha_pos alpha_lt) _)

def areaPrime (α : ℝ) : ℝ := unitArea 2*unitArea 3*Real.cos α*(Real.sin α)^2*
    (3*(Real.cos α)^2-2*(Real.sin α)^2)

theorem area_derivative (α : ℝ) : HasDerivAt area (areaPrime α) α := by
  have H := ((((Real.hasDerivAt_cos α).pow 2).const_mul (unitArea 2*unitArea 3)).mul
    ((Real.hasDerivAt_sin α).pow 3))
  convert H using 1
  · unfold areaPrime
    simp only [Pi.pow_apply]
    ring

theorem area_deriv : deriv area=areaPrime := funext (fun α=>(area_derivative α).deriv)

def areaFactor (α : ℝ) : ℝ := 3*(Real.cos α)^2-2*(Real.sin α)^2

theorem factor_derivative (α : ℝ) : HasDerivAt areaFactor (-10*Real.cos α*Real.sin α) α := by
  have H := (((Real.hasDerivAt_cos α).pow 2).const_mul 3).sub
    (((Real.hasDerivAt_sin α).pow 2).const_mul 2)
  convert H using 1
  ring

theorem factor_zero : areaFactor α₀=0 := by
  rw [areaFactor,radius_squares.1,radius_squares.2]
  norm_num

theorem area_derivative_zero : deriv area α₀=0 := by
  rw [area_deriv,areaPrime,←show areaFactor α₀=3*(Real.cos α₀)^2-2*(Real.sin α₀)^2 from rfl,
    factor_zero,mul_zero]

/-- Actual second derivative of the area, calculated from the first
derivative's vanishing factor rather than postulating the Jacobi form. -/
theorem area_second : HasDerivAt areaPrime (-10*area α₀) α₀ := by
  have H := ((((Real.hasDerivAt_cos α₀).const_mul (unitArea 2*unitArea 3)).mul
    ((Real.hasDerivAt_sin α₀).pow 2)).mul (factor_derivative α₀))
  rw [factor_zero] at H
  convert H using 1
  · unfold area
    simp only [Pi.pow_apply,Pi.mul_apply]
    ring

theorem area_second_deriv : deriv (deriv area) α₀= -10*area α₀ := by
  rw [area_deriv]
  exact area_second.deriv

def parallelArea (t : ℝ) : ℝ := area (α₀-t)

theorem parallel_area_actual (t : ℝ) (ht : α₀-π/2<t) (ht' : t<α₀) :
    (productMeasure (Real.cos (α₀-t)) (Real.sin (α₀-t))
      (SphericalFoci.cos_pos (by linarith) (by linarith))
      (SphericalFoci.sin_pos (by linarith) (by linarith))).real univ=parallelArea t :=
  area_actual _ (by linarith) (by linarith)

theorem parallel_derivative (t : ℝ) :
    HasDerivAt parallelArea (-areaPrime (α₀-t)) t := by
  have H := (area_derivative (α₀-t)).comp t ((hasDerivAt_const t α₀).sub (hasDerivAt_id t))
  convert H using 1; ring

theorem parallel_deriv : deriv parallelArea=(fun t=> -areaPrime (α₀-t)) :=
  funext (fun t=>(parallel_derivative t).deriv)

theorem parallel_second : deriv (deriv parallelArea) 0= -10*area α₀ := by
  rw [parallel_deriv]
  have hArea : HasDerivAt areaPrime (-10*area α₀) (α₀-(0:ℝ)) := by simpa using area_second
  have H := ((hArea.comp (0:ℝ) ((hasDerivAt_const (0:ℝ) α₀).sub (hasDerivAt_id 0))).neg)
  have hF : (fun t : ℝ=> -areaPrime (α₀-t))=(fun t : ℝ=> -(areaPrime ((fun t : ℝ=>α₀-t) t))) := rfl
  rw [hF]
  have hh : HasDerivAt (fun t : ℝ=> -areaPrime (α₀-t)) (-10*area α₀) 0 := by
    convert H using 1; ring
  exact hh.deriv

theorem parallel_second_ratio : deriv (deriv parallelArea) 0/area α₀= -10 := by
  rw [parallel_second,mul_div_cancel_right₀ _ area_pos.ne']

/-- Math Workspace anchor: h-9ee8ceceb3035422
The source's actual minimal S² x S³ member, both radii and shape
eigenvalues with their multiplicities, the actual squared norm of
the shape operator, and the constant-normal-speed area Hessian
computed from the genuine surface measure. -/
theorem original_example (u : E 2) (v : E 3) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    meanTrace 2 3 α₀=0 ∧ Real.cos α₀=Real.sqrt (2/5) ∧ Real.sin α₀=Real.sqrt (3/5) ∧
    finrank ℝ ((ℝ ∙ u)ᗮ : Submodule ℝ (E 2))=2 ∧
    finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ (E 3))=3 ∧
    (∀ a : E 2,shape α₀ (position α₀ u v) (first a)=(-Real.sqrt (3/2)) • first a) ∧
    (∀ b : E 3,shape α₀ (position α₀ u v) (second b)=Real.sqrt (2/3) • second b) ∧
    shapeSquare u v hu hv=5 ∧ deriv (deriv parallelArea) 0/area α₀= -10 :=
  ⟨stationary,minimal_radii.1,minimal_radii.2,tangent_factor_dimension u hu,
    tangent_factor_dimension v hv,minimal_shape_first _,minimal_shape_second _,
    actual_shape_square u v hu hv,parallel_second_ratio⟩

end
end MathLibrary.DifferentialGeometry.CliffordMinimal
