import MathLibrary.DifferentialGeometry.ConnectionConstraints
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.DifferentialGeometry.DegenerateConnection
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.RiemannianMetrics

noncomputable section
abbrev Line := Euclidean 1

def intervalDomain : Opens Line :=
  ⟨(fun x : Line => x 0) ⁻¹' Set.Ioo (-1:ℝ) 1,
    isOpen_Ioo.preimage ((EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).continuous)⟩

abbrev Interval := ↥intervalDomain

def point (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) : Interval :=
  ⟨EuclideanSpace.single 0 t, by simpa [intervalDomain] using ht⟩

def origin : Interval := point 0 (by norm_num)

instance : Nonempty Interval := ⟨origin⟩

@[simp] theorem point_coordinate (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
    (point t ht : Line) 0 = t := by simp [point]

@[simp] theorem origin_val : (origin : Line) = 0 := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [origin]

/-- The actual interval in the one-dimensional Euclidean coordinates. -/
def intervalEquiv : Interval ≃ Set.Ioo (-1:ℝ) 1 where
  toFun p := ⟨(p : Line) 0,p.property⟩
  invFun p := point p p.property
  left_inv p := by
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact point_coordinate _ _
  right_inv p := by
    apply Subtype.ext
    exact point_coordinate (p : ℝ) p.property

/-- Actual smooth coordinate x. -/
def coordinate : Scalar intervalDomain :=
  ⟨fun p => (p : Line) 0,
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val⟩

@[simp] theorem coordinate_point (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) :
    coordinate (point t ht) = t := point_coordinate t ht

@[simp] theorem coordinate_origin : coordinate origin = 0 := by simp [origin]

/-- The real partial derivative of the coordinate function is 1 everywhere. -/
theorem partial_coordinate : partialD 0 coordinate = 1 := by
  apply ContMDiffMap.ext
  intro p
  have h : chartFunction coordinate =ᶠ[𝓝 (p : Line)]
      (fun x : Line => x 0) := by
    filter_upwards [intervalDomain.isOpen.mem_nhds p.property] with x hx
    have hx' : x ∈ (coordinates intervalDomain).target := by rwa [coordinates_target]
    change ((coordinates intervalDomain).symm x : Line) 0 = x 0
    rw [← coordinates_apply ((coordinates intervalDomain).symm x),
      (coordinates intervalDomain).right_inv hx']
  change fderiv ℝ (chartFunction coordinate) (p : Line) _ = 1
  rw [h.fderiv_eq]
  change fderiv ℝ (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ) (p : Line)
    (EuclideanSpace.basisFun (Fin 1) ℝ 0) = _
  rw [ContinuousLinearMap.fderiv]
  simp

/-- The true coordinate covector, which is also the true differential of x. -/
def dxLine (p : Interval) : Tangent Line p →ₗ[ℝ] ℝ :=
  dx coordinates_mem (coordinates_source p) 0

theorem dxLine_basis (p : Interval) : dxLine p (tangentBasis p 0) = 1 :=
  by simp [dxLine,tangentBasis,dx_on_basis]

theorem dxLine_actual (p : Interval) :
    dxLine p = dFunction coordinate coordinate.contMDiff p := by
  apply (tangentBasis p).ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [dxLine_basis,← partial_actual,partial_coordinate]
  rfl

/-- Math Workspace anchor: h-62abf62af761fe87
The actual smooth symmetric tensor x² dx ⊗ dx on the actual open interval. -/
def degenerateTensor : SmoothTensor intervalDomain where
  bilinear p := (coordinate p)^2 • (dxLine p).smulRight (dxLine p)
  symmetric := by
    intro p v w
    simp only [LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul]
    ring
  coeff_smooth := by
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simp only [LinearMap.smul_apply,LinearMap.smulRight_apply,dxLine_basis,smul_eq_mul,mul_one]
    exact coordinate.contMDiff.pow 2

theorem degenerate_reading (p : Interval) (v w : Tangent Line p) :
    degenerateTensor.bilinear p v w = coordinate p ^ 2 * (dxLine p v * dxLine p w) := by
  simp [degenerateTensor,LinearMap.smulRight_apply,smul_eq_mul]

/-- The tensor is smooth in every actual compatible chart, not just the
global interval chart used to exhibit the obstruction. -/
theorem degenerate_full_smooth :
    SmoothBilinField degenerateTensor.bilinear := by
  rw [smooth_field_iff]
  intro e he i j
  have h₁ : ContDiffOn ℝ ∞ (coordinate ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp
      (coordinate.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have h₂ := dFunction_smooth coordinate.contMDiff e he i
  have h₃ := dFunction_smooth coordinate.contMDiff e he j
  have H := (h₁.pow 2).mul (h₂.mul h₃)
  apply H.congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,degenerate_reading,dxLine_actual]
  simp only [coordinateCoeff,dif_pos hx,Function.comp_apply]

theorem metricCoeff_degenerate (i j : Fin 1) :
    metricCoeff degenerateTensor i j = coordinate*coordinate := by
  apply ContMDiffMap.ext
  intro p
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  change degenerateTensor.bilinear p (tangentBasis p 0) (tangentBasis p 0) =
    coordinate p * coordinate p
  rw [degenerate_reading,dxLine_basis]
  ring

theorem dxLine_nonzero (p : Interval) (v : Tangent Line p) (hv : v ≠ 0) :
    dxLine p v ≠ 0 := by
  intro h
  apply hv
  apply (tangentBasis p).repr.injective
  apply Finsupp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (coordBasis coordinates_mem (coordinates_source p)).repr v 0 = _
  rw [← Basis.dualBasis_apply]
  change dxLine p v = _
  simpa using h

theorem nonzero_coordinate_pos (p : Interval) (hp : coordinate p ≠ 0)
    (v : Tangent Line p) (hv : v ≠ 0) :
    0 < degenerateTensor.bilinear p v v := by
  rw [degenerate_reading]
  exact mul_pos (sq_pos_of_ne_zero hp) (mul_self_pos.mpr (dxLine_nonzero p v hv))

theorem origin_tensor_zero : degenerateTensor.bilinear origin = 0 := by
  simp [degenerateTensor]

/-- Math Workspace anchor: h-62abf62af761fe87
The tensor is positive definite at every nonzero coordinate and degenerates
exactly at the actual origin. -/
theorem degenerate_only_origin (p : Interval) :
    (∃ v : Tangent Line p, v ≠ 0 ∧
      degenerateTensor.bilinear p v = 0) ↔ p = origin := by
  constructor
  · intro ⟨v,hv,hb⟩
    by_contra hp
    have hx : coordinate p ≠ 0 := by
      intro h
      apply hp
      apply intervalEquiv.injective
      apply Subtype.ext
      change coordinate p = coordinate origin
      simpa only [coordinate_origin] using h
    have H := nonzero_coordinate_pos p hx v hv
    rw [hb] at H
    simp at H
  · intro h
    subst p
    refine ⟨tangentBasis origin 0, (tangentBasis origin).ne_zero 0,?_⟩
    rw [origin_tensor_zero]
    rfl

/-- Compatibility of the genuine connection forces the source scalar equation
at every actual point, even though the coefficient matrix is degenerate. -/
theorem compatibility_equation (c : Connection intervalDomain)
    (h : MetricCompatible c degenerateTensor) (p : Interval) :
    2 * coordinate p = 2 * coordinate p^2 * coefficients c 0 0 0 p := by
  have H := (compatibility_iff c degenerateTensor).mp h 0 0 0
  rw [metricCoeff_degenerate,partial_mul,partial_coordinate,one_mul,mul_one,
    lowered_formula,Fin.sum_univ_one,metricCoeff_degenerate] at H
  have HH := congrArg (fun f : Scalar intervalDomain => f p) H
  change coordinate p + coordinate p = coefficients c 0 0 0 p * (coordinate p * coordinate p) +
    coefficients c 0 0 0 p * (coordinate p * coordinate p) at HH
  linear_combination HH

/-- Math Workspace anchor: h-62abf62af761fe87 -/
theorem forced_coefficient (c : Connection intervalDomain)
    (h : MetricCompatible c degenerateTensor) (p : Interval) (hp : coordinate p ≠ 0) :
    coefficients c 0 0 0 p = 1 / coordinate p := by
  apply (eq_div_iff hp).mpr
  have H := compatibility_equation c h p
  apply mul_left_cancel₀ hp
  linear_combination -H / 2

private theorem seq_mem (m : ℕ) : (1 / ((m : ℝ)+2)) ∈ Set.Ioo (-1:ℝ) 1 := by
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  constructor
  · have h : 0 < 1 / ((m : ℝ)+2) := by positivity
    linarith
  · rw [div_lt_one (by positivity)]
    linarith

def approaching (m : ℕ) : Interval := point (1 / ((m : ℝ)+2)) (seq_mem m)

theorem approaching_coordinate (m : ℕ) :
    coordinate (approaching m) = 1 / ((m : ℝ)+2) := coordinate_point _ _

theorem approaching_ne_zero (m : ℕ) : coordinate (approaching m) ≠ 0 := by
  rw [approaching_coordinate]
  positivity

theorem approaching_origin : Tendsto approaching atTop (𝓝 origin) := by
  rw [tendsto_subtype_rng,origin_val]
  have h₁ : Tendsto (fun m : ℕ => 1 / ((m : ℝ)+2)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hm := h.comp (tendsto_add_atTop_nat 1)
    convert hm using 1
    funext m
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring_nf
  have hc : Continuous (EuclideanSpace.single (0 : Fin 1) : ℝ → Line) := by
    change Continuous ((WithLp.toLp 2 : (Fin 1 → ℝ) → Line) ∘
      (fun t : ℝ => Pi.single (0 : Fin 1) t))
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [Pi.single_eq_same] using continuous_id
  have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.comp h₁
  have hz : EuclideanSpace.single (0 : Fin 1) (0:ℝ) = 0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  rw [hz] at h
  exact h

/-- Math Workspace anchor: h-62abf62af761fe87
Even a continuous candidate coefficient cannot equal 1/x away from the
origin: test the actual positive sequence in the interval. -/
theorem no_continuous_extension (a : Interval → ℝ) (ha : ContinuousAt a origin)
    (hf : ∀ p, coordinate p ≠ 0 → a p = 1 / coordinate p) : False := by
  have hc := (coordinate.contMDiff.continuous.continuousAt (x := origin)).tendsto
  have H := (hc.comp approaching_origin).mul (ha.tendsto.comp approaching_origin)
  have H' : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (coordinate origin * a origin)) := by
    apply H.congr
    intro m
    change coordinate (approaching m) * a (approaching m) = 1
    rw [hf _ (approaching_ne_zero m)]
    field_simp [(approaching_ne_zero m)]
  have h := tendsto_nhds_unique H' tendsto_const_nhds
  simp at h

/-- Math Workspace anchor: h-62abf62af761fe87
No smooth compatible connection exists on this globally smooth but
degenerate metric, regardless of torsion. -/
theorem no_compatible_connection : ¬ ∃ c : Connection intervalDomain,
    MetricCompatible c degenerateTensor := by
  rintro ⟨c,hc⟩
  exact no_continuous_extension (coefficients c 0 0 0)
    (coefficients c 0 0 0).contMDiff.continuous.continuousAt
    (fun p hp => forced_coefficient c hc p hp)

end
end MathLibrary.DifferentialGeometry.DegenerateConnection
