import MathLibrary.DifferentialGeometry.GeodesicPolar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.DifferentialGeometry.GeodesicExponential
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples

noncomputable section

def fullLine : Opens Line := realDomain realTime
instance fullLineNonempty : Nonempty ↥fullLine := ⟨⟨0,by simp [fullLine,realDomain,realTime]⟩⟩
theorem fullLine_mem (p : Line) : p ∈ fullLine := by simp [fullLine,realDomain,realTime]

/-- Actual e^x in the global one-dimensional Euclidean chart. -/
def expScalar : Scalar fullLine :=
  ⟨fun p => Real.exp ((p:Line) 0), Real.contDiff_exp.contMDiff.comp (xCoord fullLine).contMDiff⟩
theorem expScalar_pos (p : ↥fullLine) : 0 < expScalar p := Real.exp_pos _
def expMetric : Metric fullLine := lineMetric expScalar expScalar_pos

theorem expScalar_partial : partialD 0 expScalar = expScalar := by
  apply ContMDiffMap.ext
  intro p
  have H : chartFunction expScalar =ᶠ[𝓝 (p:Line)] fun x : Line => Real.exp (x 0) := by
    filter_upwards [fullLine.isOpen.mem_nhds p.property] with x hx
    have ht : x ∈ (coordinates fullLine).target := by rwa [coordinates_target]
    change Real.exp (((coordinates fullLine).symm x : Line) 0) = _
    rw [← coordinates_apply ((coordinates fullLine).symm x),(coordinates fullLine).right_inv ht]
  change fderiv ℝ (chartFunction expScalar) (p:Line) _ = Real.exp ((p:Line) 0)
  rw [H.fderiv_eq]
  have Hd := (Real.hasDerivAt_exp ((p:Line) 0)).hasFDerivAt.comp (p:Line)
    (EuclideanSpace.proj (0:Fin 1) : Line →L[ℝ] ℝ).hasFDerivAt
  change (fderiv ℝ (Real.exp ∘ (EuclideanSpace.proj (0:Fin 1) : Line →L[ℝ] ℝ)) (p:Line)) _ = _
  rw [Hd.fderiv,ContinuousLinearMap.comp_apply]
  simp

theorem expMetric_reading (p : ↥fullLine) (v w : Tangent Line p) :
    expMetric.bilinear p v w = Real.exp (2*(p:Line) 0) * (lineDx p v * lineDx p w) := by
  change lineTensor expScalar p v w = _
  rw [lineTensor_reading,show 2*(p:Line) 0 = (p:Line) 0+(p:Line) 0 by ring,Real.exp_add]
  change Real.exp ((p:Line) 0)^2 * _ = _
  ring

theorem exp_christoffel (k i j : Fin 1) (p : ↥fullLine) :
    christoffel expMetric k i j p = 1 := by
  have hk : k=0 := Subsingleton.elim _ _
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst k; subst i; subst j
  have H := line_christoffel expScalar expScalar_pos
  change coefficients (leviCivita expMetric) 0 0 0 = _ at H
  rw [leviCivita_coefficients,expScalar_partial,mul_reciprocal] at H
  rw [H]
  rfl

variable {I : Opens ℝ}
def coordinatePath (γ : C2Curve fullLine I) (t : ℝ) : ℝ := γ.x t 0
theorem coordinate_smooth (γ : C2Curve fullLine I) :
    ContDiffOn ℝ 2 (coordinatePath γ) I := (contDiffOn_piLp 2).mp γ.c2 0

/-- Math Workspace anchor: h-fb3a3eccada53797
The actual Levi-Civita geodesic equation for the actual exponential metric. -/
theorem exp_equation (γ : C2Curve fullLine I) :
    IsGeodesic expMetric γ ↔ ∀ t : ↥I,
      deriv (deriv (coordinatePath γ)) t + (deriv (coordinatePath γ) t)^2 = 0 := by
  rw [geodesic_ordinary_equation]
  constructor
  · intro H t
    simpa [Fin.sum_univ_one,exp_christoffel,coordinatePath,pow_two] using H t 0
  · intro H t k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    simpa [Fin.sum_univ_one,exp_christoffel,coordinatePath,pow_two] using H t

def expPath (γ : C2Curve fullLine I) (t : ℝ) : ℝ := Real.exp (coordinatePath γ t)
theorem expPath_pos (γ : C2Curve fullLine I) (t : ℝ) : 0<expPath γ t := Real.exp_pos _
theorem expPath_smooth (γ : C2Curve fullLine I) : ContDiffOn ℝ 2 (expPath γ) I :=
  Real.contDiff_exp.comp_contDiffOn (coordinate_smooth γ)

private theorem coordinate_hasDeriv (γ : C2Curve fullLine I) (t : ↥I) :
    HasDerivAt (coordinatePath γ) (deriv (coordinatePath γ) t) t :=
  (((coordinate_smooth γ).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt
private theorem coordinate_second_hasDeriv (γ : C2Curve fullLine I) (t : ↥I) :
    HasDerivAt (deriv (coordinatePath γ)) (deriv (deriv (coordinatePath γ)) t) t :=
  ((((coordinate_smooth γ).deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
    (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

theorem expPath_first_hasDeriv (γ : C2Curve fullLine I) (t : ↥I) :
    HasDerivAt (expPath γ) (expPath γ t*deriv (coordinatePath γ) t) t :=
  (Real.hasDerivAt_exp (coordinatePath γ t)).comp (t:ℝ) (coordinate_hasDeriv γ t)

theorem expPath_second (γ : C2Curve fullLine I) (t : ↥I) :
    deriv (deriv (expPath γ)) t =
      expPath γ t * (deriv (deriv (coordinatePath γ)) t + (deriv (coordinatePath γ) t)^2) := by
  have he : deriv (expPath γ) =ᶠ[𝓝 (t:ℝ)]
      (fun s => expPath γ s*deriv (coordinatePath γ) s) := by
    filter_upwards [I.isOpen.mem_nhds t.property] with s hs
    exact (expPath_first_hasDeriv γ ⟨s,hs⟩).deriv
  rw [he.deriv_eq]
  have H := ((expPath_first_hasDeriv γ t).mul (coordinate_second_hasDeriv γ t)).deriv
  change deriv (fun s => expPath γ s*deriv (coordinatePath γ) s) t = _ at H
  rw [H]
  ring

theorem exp_equation_iff_affine (γ : C2Curve fullLine I) :
    IsGeodesic expMetric γ ↔ ∀ t : ↥I, deriv (deriv (expPath γ)) t = 0 := by
  rw [exp_equation]
  constructor
  · intro H t
    rw [expPath_second,H t,mul_zero]
  · intro H t
    exact (mul_eq_zero.mp ((expPath_second γ t).symm.trans (H t))).resolve_left (expPath_pos γ t).ne'

/-- Every solution's actual exponential is affine, with the specified
initial data and no artificial additional regularity. -/
theorem expPath_initial_formula (γ : C2Curve fullLine I)
    (hγ : IsGeodesic expMetric γ) (hI : (I:Set ℝ).OrdConnected)
    (h0 : (0:ℝ)∈I) (a b : ℝ) (ha : coordinatePath γ 0 = a)
    (hb : deriv (coordinatePath γ) 0 = b) :
    ∀ t ∈ I, expPath γ t = Real.exp a*(1+b*t) := by
  have hds := (expPath_smooth γ).deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)
  obtain ⟨d,hd⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => ((hds.contDiffAt (I.isOpen.mem_nhds ht)).differentiableAt (by norm_num)).differentiableWithinAt)
    (fun t ht => (exp_equation_iff_affine γ).mp hγ ⟨t,ht⟩)
  have hzero : deriv (expPath γ) 0 = Real.exp a*b := by
    have HH := (expPath_first_hasDeriv γ (⟨0,h0⟩ : ↥I)).deriv
    change deriv (expPath γ) 0 = expPath γ 0*deriv (coordinatePath γ) 0 at HH
    rw [HH,expPath,ha,hb]
  have hd' : d = Real.exp a*b := (hd 0 h0).symm.trans hzero
  let F : ℝ→ℝ := fun t => expPath γ t - d*t
  have HF (t : ↥I) : HasDerivAt F 0 t := by
    have H := (expPath_first_hasDeriv γ t).sub ((hasDerivAt_const (t:ℝ) d).mul (hasDerivAt_id' (t:ℝ)))
    have hdv := (expPath_first_hasDeriv γ t).deriv
    rw [hd t t.property] at hdv
    convert H using 1
    linarith
  obtain ⟨e,he⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (HF ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => (HF ⟨t,ht⟩).deriv)
  have he' : e = Real.exp a := by simpa [F,expPath,ha] using (he 0 h0).symm
  intro t ht
  have H := he t ht
  change expPath γ t - d*t = e at H
  rw [hd',he'] at H
  nlinarith

/-- The maximal actual open time domain specified in the source. -/
def admissible (b : ℝ) : Opens ℝ :=
  ⟨{t | 0 < 1+b*t}, isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))⟩
theorem admissible_mem (b t : ℝ) : t ∈ (admissible b : Set ℝ) ↔ 0<1+b*t := Iff.rfl
theorem admissible_zero (b : ℝ) : (0:ℝ)∈admissible b := by change 0<1+b*0; simp

theorem admissible_pos (b : ℝ) (hb : 0<b) :
    (admissible b : Set ℝ) = Ioi (-1/b) := by
  ext t
  rw [admissible_mem,mem_Ioi,div_lt_iff₀ hb,mul_comm t b]
  constructor <;> intro h <;> linarith

theorem admissible_neg (b : ℝ) (hb : b<0) :
    (admissible b : Set ℝ) = Iio (-1/b) := by
  ext t
  rw [admissible_mem,mem_Iio,lt_div_iff_of_neg hb,mul_comm t b]
  constructor <;> intro h <;> linarith

theorem admissible_const : (admissible 0 : Set ℝ) = univ := by
  ext t
  change (0 < 1 + (0:ℝ)*t) ↔ t ∈ (univ:Set ℝ)
  simp

theorem admissible_connected (b : ℝ) : (admissible b : Set ℝ).OrdConnected := by
  rcases lt_trichotomy b 0 with h|h|h
  · rw [admissible_neg b h]; infer_instance
  · subst b; rw [admissible_const]; infer_instance
  · rw [admissible_pos b h]; infer_instance

theorem all_solutions_domain_and_formula (γ : C2Curve fullLine I)
    (hγ : IsGeodesic expMetric γ) (hI : (I:Set ℝ).OrdConnected)
    (h0 : (0:ℝ)∈I) (a b : ℝ) (ha : coordinatePath γ 0 = a)
    (hb : deriv (coordinatePath γ) 0 = b) :
    (I:Set ℝ) ⊆ admissible b ∧
      ∀ t ∈ I, coordinatePath γ t = a+Real.log (1+b*t) := by
  have H := expPath_initial_formula γ hγ hI h0 a b ha hb
  have HP (t : ℝ) (ht : t∈I) : 0<1+b*t := by
    have h := expPath_pos γ t
    rw [H t ht] at h
    exact pos_of_mul_pos_right h (Real.exp_pos a).le
  refine ⟨fun t ht => HP t ht,?_⟩
  intro t ht
  have HH := congrArg Real.log (H t ht)
  change Real.log (Real.exp (coordinatePath γ t)) = _ at HH
  rwa [Real.log_exp,Real.log_mul (Real.exp_ne_zero a) (HP t ht).ne',Real.log_exp] at HH

def logSolution (a b t : ℝ) : ℝ := a+Real.log (1+b*t)

theorem logSolution_smooth (a b : ℝ) :
    ContDiffOn ℝ 2 (logSolution a b) (admissible b) := by
  apply contDiffOn_const.add
  apply (Real.contDiffOn_log (n:=2)).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn)
  intro t ht
  exact (show 0<1+b*t from ht).ne'

/-- Genuine actual C² curve on all of the maximal valid domain. -/
def maximalCurve (a b : ℝ) : C2Curve fullLine (admissible b) where
  x t := EuclideanSpace.single 0 (logSolution a b t)
  maps := by intro t _; exact fullLine_mem _
  c1 := by
    apply (contDiffOn_piLp 2).mpr
    intro k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    simpa using (logSolution_smooth a b).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  c2 := by
    apply (contDiffOn_piLp 2).mpr
    intro k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    simpa using logSolution_smooth a b

theorem maximal_coordinate (a b : ℝ) : coordinatePath (maximalCurve a b) = logSolution a b := by
  funext t
  simp [coordinatePath,maximalCurve]

theorem maximal_exp (a b : ℝ) (t : ℝ) (ht : t∈admissible b) :
    expPath (maximalCurve a b) t = Real.exp a*(1+b*t) := by
  rw [expPath,maximal_coordinate,logSolution,Real.exp_add,Real.exp_log (show 0<1+b*t from ht)]

theorem maximal_isGeodesic (a b : ℝ) : IsGeodesic expMetric (maximalCurve a b) := by
  rw [exp_equation_iff_affine]
  intro t
  have H (s : ↥(admissible b)) : deriv (expPath (maximalCurve a b)) s = Real.exp a*b := by
    have he : expPath (maximalCurve a b) =ᶠ[𝓝 (s:ℝ)] (fun x => Real.exp a*(1+b*x)) := by
      filter_upwards [(admissible b).isOpen.mem_nhds s.property] with x hx
      exact maximal_exp a b x hx
    have hd := (hasDerivAt_const (s:ℝ) (Real.exp a)).mul
      ((hasDerivAt_const (s:ℝ) (1:ℝ)).add ((hasDerivAt_const (s:ℝ) b).mul (hasDerivAt_id' (s:ℝ))))
    have he' := hd.deriv
    change deriv (fun x : ℝ => Real.exp a*(1+b*x)) s = _ at he'
    rw [he.deriv_eq,he']
    ring
  have he : deriv (expPath (maximalCurve a b)) =ᶠ[𝓝 (t:ℝ)] (fun _ => Real.exp a*b) := by
    filter_upwards [(admissible b).isOpen.mem_nhds t.property] with s hs
    exact H ⟨s,hs⟩
  rw [he.deriv_eq,deriv_const]

theorem maximal_initial (a b : ℝ) :
    coordinatePath (maximalCurve a b) 0 = a ∧
      deriv (coordinatePath (maximalCurve a b)) 0 = b := by
  rw [maximal_coordinate]
  constructor
  · simp [logSolution]
  · have hd := (Real.hasDerivAt_log (show (1:ℝ)+b*0 ≠ 0 by simp)).comp (0:ℝ)
      ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_const (0:ℝ) b).mul (hasDerivAt_id' (0:ℝ))))
    have H := ((hasDerivAt_const (0:ℝ) a).add hd).deriv
    change deriv (logSolution a b) 0 = _ at H
    simpa using H

theorem maximal_endpoint_tendsto (a b : ℝ) (hb : b≠0) :
    Tendsto (logSolution a b) (𝓝[↑(admissible b)] (-1/b)) atBot := by
  have hF : Tendsto (fun t : ℝ => 1+b*t) (𝓝[↑(admissible b)] (-1/b)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have H : Continuous (fun t : ℝ => 1+b*t) := continuous_const.add (continuous_const.mul continuous_id)
      have H₀ : 1+b*(-1/b) = 0 := by field_simp; ring
      rw [← H₀]
      exact H.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ht
  have HL := Real.tendsto_log_nhdsGT_zero.comp hF
  exact tendsto_atBot_add_const_left _ a HL

theorem endpoint_neBot (b : ℝ) (hb : b≠0) : (𝓝[↑(admissible b)] (-1/b)).NeBot := by
  rcases lt_or_gt_of_ne hb with h|h
  · rw [admissible_neg b h]; infer_instance
  · rw [admissible_pos b h]; infer_instance

/-- No real-valued continuous extension to the true finite endpoint,
so a fortiori no differentiable or geodesic extension. -/
theorem maximal_no_continuous_extension (a b : ℝ) (hb : b≠0) (f : ℝ→ℝ)
    (he : EqOn f (logSolution a b) (admissible b)) :
    ¬ ContinuousWithinAt f (admissible b) (-1/b) := by
  intro h
  letI := endpoint_neBot b hb
  have H := maximal_endpoint_tendsto a b hb
  have he' : f =ᶠ[𝓝[↑(admissible b)] (-1/b)] logSolution a b := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact he ht
  have Hf : Tendsto f (𝓝[↑(admissible b)] (-1/b)) atBot := H.congr' he'.symm
  exact not_tendsto_nhds_of_tendsto_atBot Hf (f (-1/b)) h

end
end MathLibrary.DifferentialGeometry.GeodesicExponential
