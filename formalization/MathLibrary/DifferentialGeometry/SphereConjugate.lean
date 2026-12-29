import MathLibrary.DifferentialGeometry.SecondVariation
import MathLibrary.DifferentialGeometry.CurvatureExamples
import MathLibrary.DifferentialGeometry.RiemannianDistance
import MathLibrary.DifferentialGeometry.WarpedCylinderDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace MathLibrary.DifferentialGeometry.SphereConjugate
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory Bundle
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CurvatureExamples
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv nativeTangent_velocity)
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (integral_derivWithin_closed)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space3" => EuclideanSpace ℝ (Fin 3)

/-- Native tangent read of the actual inclusion, from the genuine sphere
atlas, not an independent Euclidean metric on the coordinate plane. -/
def ambientVector (p : UnitSphere) (v : Tangent Plane p) : Space3 :=
  mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) sphereInclusion p (nativeTangentEquiv p v)

theorem ambient_chart_formula (p : UnitSphere) (v : TangentSpace (𝓘(ℝ,Plane)) p) :
    (mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) sphereInclusion p v : Space3) =
    fderiv ℝ (sphereInclusion ∘ (chartAt Plane p).symm) (chartAt Plane p p) v := by
  unfold mfderiv
  rw [if_pos (sphereInclusion_smooth.mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Set.range_id,modelWithCornersSelf_coe,fderivWithin_univ,Function.id_comp]
  rfl

theorem ambient_linear (p : UnitSphere) :
    ∀ v w : Tangent Plane p, ambientVector p (v+w)=ambientVector p v+ambientVector p w := by
  intro v w
  simp only [ambientVector,map_add]
  rfl

theorem ambient_smul (p : UnitSphere) (r : ℝ) (v : Tangent Plane p) :
    ambientVector p (r • v)=r • ambientVector p v := by
  simp only [ambientVector,map_smul]
  rfl

theorem ambient_coordinate (p : UnitSphere) (v : Tangent Plane p) (k : Fin 3) :
    dFunction (embeddingComponent sphereInclusion k)
      (embeddingComponent_smooth sphereInclusion sphereInclusion_smooth k) p v=
      ambientVector p v k := by
  let e := chartAt Plane p
  have he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ UnitSphere := chart_mem_maximalAtlas p
  have hp : p∈e.source := mem_chart_source Plane p
  rw [dFunction,localDf_coordinate (embeddingComponent_smooth sphereInclusion sphereInclusion_smooth k p) he hp,
    ambientVector,ambient_chart_formula]
  let pr : Space3 →L[ℝ] ℝ := EuclideanSpace.proj k
  have HF : ContDiffOn ℝ ∞ (sphereInclusion ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp
      (sphereInclusion_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hd : DifferentiableAt ℝ (sphereInclusion ∘ e.symm) (e p) :=
    (HF.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)
  have H := pr.hasFDerivAt.comp (e p) hd.hasFDerivAt
  change HasFDerivAt (embeddingComponent sphereInclusion k ∘ e.symm) _ (e p) at H
  rw [H.fderiv]
  rfl

/-- The actual source metric equals the true ambient first fundamental form
on every actual tangent quotient vector, including both original poles. -/
theorem sphere_metric_ambient (p : UnitSphere) (v w : Tangent Plane p) :
    sphereMetric.bilinear p v w = inner ℝ (ambientVector p v) (ambientVector p w) := by
  change inducedField sphereInclusion sphereInclusion_smooth p v w = _
  rw [induced_reading]
  simp only [ambient_coordinate,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ambientVector p w i*ambientVector p v i
  ring

theorem ambient_injective (p : UnitSphere) : Function.Injective (ambientVector p) := by
  intro v w heq
  by_contra hn
  have hneg : ambientVector p (v-w)=0 := by
    rw [sub_eq_add_neg,ambient_linear,←neg_one_smul ℝ w,ambient_smul,heq,neg_one_smul,add_neg_cancel]
  have H := sphereMetric.positive p (v-w) (sub_ne_zero.mpr hn)
  rw [sphere_metric_ambient,hneg,inner_zero_left] at H
  exact (lt_irrefl 0) H

/-- Actual Riemannian speed of any finite closed C¹ curve piece, by the
legitimate native within derivative transported to the true curve quotient. -/
def sphereSpeed (γ : ℝ→UnitSphere) (a b t : ℝ) : ℝ :=
  let v := (nativeTangentEquiv (γ t)).symm
    (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,Plane)) γ (Icc a b) t 1)
  Real.sqrt (sphereMetric.bilinear (γ t) v v)

theorem sphereSpeed_ambient {γ : ℝ→UnitSphere} {a b t : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b))
    (ht : t∈Icc a b) :
    sphereSpeed γ a b t=‖derivWithin (sphereInclusion ∘ γ) (Icc a b) t‖ := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have hd := hγ.mdifferentiableOn (by norm_num) t ht
  have hs := sphereInclusion_smooth.mdifferentiableAt (by simp) (x:=γ t)
  have H := mfderiv_comp_mfderivWithin t hs hd hu
  dsimp only [sphereSpeed]
  rw [sphere_metric_ambient,ambientVector,LinearEquiv.apply_symm_apply,
    real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have HH := congrArg (fun A => A 1) H
  change mfderivWithin 𝓘(ℝ) (𝓘(ℝ,Space3)) (sphereInclusion ∘ γ) (Icc a b) t 1 =
    mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) sphereInclusion (γ t)
      (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,Plane)) γ (Icc a b) t 1) at HH
  rw [←HH,mfderivWithin_eq_fderivWithin]
  rfl

theorem sphereSpeed_nonneg (γ : ℝ→UnitSphere) (a b t : ℝ) : 0≤sphereSpeed γ a b t :=
  Real.sqrt_nonneg _

theorem ambientPath_c1 {γ : ℝ→UnitSphere} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (sphereInclusion ∘ γ) (Icc a b) :=
  contMDiffOn_iff_contDiffOn.mp ((sphereInclusion_smooth.of_le (by simp)).comp_contMDiffOn hγ)

theorem sphereSpeed_continuous {γ : ℝ→UnitSphere} {a b : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    ContinuousOn (sphereSpeed γ a b) (Icc a b) :=
  (((ambientPath_c1 hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm).congr
    (fun _ ht => sphereSpeed_ambient hab hγ ht)

def closedSphereLength (γ : ℝ→UnitSphere) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, sphereSpeed γ a b t

/-- All true continuous piecewise C¹ curves on the actual sphere, no
smooth extension assumptions, and no artificial graph approximation. -/
inductive SpherePieces (γ : ℝ→UnitSphere) : ℝ→ℝ→Type
  | nil (a : ℝ) : SpherePieces γ a a
  | cons {a b c : ℝ} (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b))
      (tail : SpherePieces γ b c) : SpherePieces γ a c

def sphereLength {γ : ℝ→UnitSphere} {a b : ℝ} : SpherePieces γ a b → ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail => closedSphereLength γ a b+sphereLength tail

theorem sphereLength_nonneg {γ : ℝ→UnitSphere} {a b : ℝ} (P : SpherePieces γ a b) :
    0≤sphereLength P := by
  induction P with
  | nil => rfl
  | cons hab hγ tail ih => exact add_nonneg (integral_nonneg (fun _ => sphereSpeed_nonneg γ _ _ _)) ih


def verticalBasis : Space3 := vec3 0 0 1

theorem vertical_inner (v : Space3) : inner ℝ verticalBasis v = v 2 := by
  simp [verticalBasis,PiLp.inner_apply,Fin.sum_univ_three,real_inner_comm]
  change v 2 * 1 = v 2
  ring

theorem z_abs_le_one (p : UnitSphere) : |(p:Space3) 2|≤1 := by
  apply abs_le.mpr
  have H := p.property
  constructor <;> nlinarith [sq_nonneg ((p:Space3) 0),sq_nonneg ((p:Space3) 1)]

/-- The actual ambient derivative of any C¹ sphere path lies in the real
tangent plane, including the genuine one-sided derivatives at endpoints. -/
theorem ambient_path_tangent {γ : ℝ→UnitSphere} {a b t : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b))
    (ht : t∈Icc a b) :
    inner ℝ ((γ t):Space3) (derivWithin (sphereInclusion ∘ γ) (Icc a b) t)=0 := by
  let x := sphereInclusion ∘ γ
  let v := derivWithin x (Icc a b) t
  have H : HasDerivWithinAt x v (Icc a b) t :=
    ((ambientPath_c1 hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have HD := H.inner ℝ H
  have HC : HasDerivWithinAt (fun u => inner ℝ (x u) (x u)) 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) (1:ℝ)).congr_of_mem (fun u _ => by
      change inner ℝ ((γ u):Space3) ((γ u):Space3)=1
      rw [real_inner_self_eq_norm_sq,sphere_norm,one_pow]) ht
  have he := (HD.derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
    (HC.derivWithin (uniqueDiffOn_Icc hab t ht))
  change inner ℝ (x t) v + inner ℝ v (x t)=0 at he
  have hcomm := real_inner_comm v (x t)
  change inner ℝ (x t) v=0
  linarith

theorem vertical_projection_norm (p : UnitSphere) :
    ‖verticalBasis-((p:Space3) 2) • (p:Space3)‖^2=1-((p:Space3) 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp only [verticalBasis,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,vec3_0,vec3_1,vec3_2]
  have H := p.property
  linear_combination ((p:Space3) 2)^2 * H

theorem tangent_vertical_bound (p : UnitSphere) (v : Space3) (hv : inner ℝ (p:Space3) v=0) :
    |v 2|≤‖verticalBasis-((p:Space3) 2) • (p:Space3)‖*‖v‖ := by
  have H := abs_real_inner_le_norm (verticalBasis-((p:Space3) 2) • (p:Space3)) v
  rw [inner_sub_left,real_inner_smul_left,vertical_inner,hv,mul_zero,sub_zero] at H
  exact H

theorem scaled_height_range {r : ℝ} (hr : 0<r) (hr' : r<1) (p : UnitSphere) :
    r*(p:Space3) 2 ∈ Ioo (-1:ℝ) 1 := by
  have hz := z_abs_le_one p
  have H : |r*(p:Space3) 2|<1 := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hz hr.le).trans_lt (by simpa using hr')
  exact abs_lt.mp H

/-- Regularized colatitude: smooth even at both original poles for
0<r<1, and tends to the exact colatitude as r→1. -/
def regularAngle (r : ℝ) (p : UnitSphere) : ℝ := Real.arccos (r*(p:Space3) 2)

theorem regularAngle_c1 {r : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitSphere} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (regularAngle r ∘ γ) (Icc a b) := by
  have ha : ContDiffOn ℝ 1 Real.arccos (Ioo (-1:ℝ) 1) := by
    intro x hx
    exact (Real.contDiffAt_arccos hx.1.ne' hx.2.ne).contDiffWithinAt
  have hcoord : ContDiffOn ℝ 1 (fun t => (sphereInclusion (γ t)) 2) (Icc a b) :=
    (EuclideanSpace.proj 2 : Space3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (ambientPath_c1 hγ)
  exact ha.comp (contDiffOn_const.mul hcoord) (fun t _ => scaled_height_range hr hr' (γ t))

theorem regularAngle_deriv_bound {r : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitSphere} {a b t : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b))
    (ht : t∈Icc a b) :
    |derivWithin (regularAngle r ∘ γ) (Icc a b) t|≤sphereSpeed γ a b t := by
  let p := γ t
  let z : ℝ := (p:Space3) 2
  let v := derivWithin (sphereInclusion ∘ γ) (Icc a b) t
  have hD : HasDerivWithinAt (sphereInclusion ∘ γ) v (Icc a b) t :=
    ((ambientPath_c1 hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hDz := (EuclideanSpace.proj (2:Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hD
  have hDr := hDz.const_mul r
  have hz : r*z∈Ioo (-1:ℝ) 1 := scaled_height_range hr hr' p
  have hAngle := (Real.hasDerivAt_arccos hz.1.ne' hz.2.ne).comp_hasDerivWithinAt t hDr
  change HasDerivWithinAt (regularAngle r ∘ γ) (-(1/Real.sqrt (1-(r*z)^2))*(r*v 2)) (Icc a b) t at hAngle
  rw [hAngle.derivWithin (uniqueDiffOn_Icc hab t ht),sphereSpeed_ambient hab hγ ht]
  change |-(1/Real.sqrt (1-(r*z)^2))*(r*v 2)|≤‖v‖
  let d := Real.sqrt (1-(r*z)^2)
  have hd : 0<d := Real.sqrt_pos.mpr (by nlinarith [hz.1,hz.2])
  have hdsq : d^2=1-(r*z)^2 := Real.sq_sqrt (by nlinarith [hz.1,hz.2])
  have hp := tangent_vertical_bound p v (ambient_path_tangent hab hγ ht)
  have hnorm := vertical_projection_norm p
  let q := verticalBasis-z • (p:Space3)
  have hq : ‖q‖^2=1-z^2 := hnorm
  have hrd : r*‖q‖≤d := by
    have H : (r*‖q‖)^2≤d^2 := by
      rw [mul_pow,hq,hdsq]
      nlinarith [sq_nonneg r,hr',hr]
    nlinarith [mul_nonneg hr.le (norm_nonneg q)]
  change |-(1/d)*(r*v 2)|≤‖v‖
  rw [abs_mul,abs_neg,abs_div,abs_one,abs_of_pos hd,abs_mul,abs_of_pos hr]
  rw [one_div_mul_eq_div,div_le_iff₀ hd]
  calc
    r*|v 2| ≤ r*(‖q‖*‖v‖) := mul_le_mul_of_nonneg_left hp hr.le
    _ = (r*‖q‖)*‖v‖ := by ring
    _ ≤ d*‖v‖ := mul_le_mul_of_nonneg_right hrd (norm_nonneg v)
    _ = ‖v‖*d := mul_comm _ _

theorem regularAngle_piece_lower {r : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitSphere} {a b : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    regularAngle r (γ b)-regularAngle r (γ a)≤closedSphereLength γ a b := by
  have H := integral_derivWithin_closed hab (regularAngle_c1 hr hr' hγ)
  change (regularAngle r ∘ γ) b-(regularAngle r ∘ γ) a≤_
  rw [←H,closedSphereLength]
  apply setIntegral_mono_on
    (((regularAngle_c1 hr hr' hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).integrableOn_compact isCompact_Icc)
    ((sphereSpeed_continuous hab hγ).integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t ht
  exact (le_abs_self _).trans (regularAngle_deriv_bound hr hr' hab hγ ht)

theorem regularAngle_finite_lower {r : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitSphere} {a b : ℝ} (P : SpherePieces γ a b) :
    regularAngle r (γ b)-regularAngle r (γ a)≤sphereLength P := by
  induction P with
  | nil => simp [sphereLength]
  | @cons a b c hab hγ tail ih =>
    have H := regularAngle_piece_lower hr hr' hab hγ
    change _ ≤ closedSphereLength γ a b+sphereLength tail
    linarith

theorem north_south_length_lower {γ : ℝ→UnitSphere} {a b : ℝ}
    (P : SpherePieces γ a b) (ha : γ a=northPole) (hb : γ b=southPole) :
    Real.pi≤sphereLength P := by
  by_contra! hlt
  let ε := min ((Real.pi-sphereLength P)/4) (Real.pi/4)
  have he : 0<ε := lt_min (div_pos (sub_pos.mpr hlt) (by norm_num)) (by positivity)
  have he2 : ε<Real.pi/2 := by dsimp [ε]; linarith [min_le_right ((Real.pi-sphereLength P)/4) (Real.pi/4),Real.pi_pos]
  have heL : 2*ε<Real.pi-sphereLength P := by
    dsimp [ε]
    linarith [min_le_left ((Real.pi-sphereLength P)/4) (Real.pi/4)]
  have hc : 0<Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],he2⟩
  have hc1 : Real.cos ε<1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 from le_rfl) (by linarith [Real.pi_pos]) he
  have H := regularAngle_finite_lower hc hc1 P
  have hecos : Real.arccos (Real.cos ε)=ε :=
    Real.arccos_cos he.le (by linarith [Real.pi_pos])
  have hN : regularAngle (Real.cos ε) northPole=ε := by
    simp [regularAngle,northPole,hecos]
  have hS : regularAngle (Real.cos ε) southPole=Real.pi-ε := by
    change Real.arccos (Real.cos ε*(-1))=_
    rw [mul_neg_one,Real.arccos_neg,hecos]
  rw [ha,hb,hN,hS] at H
  linarith

open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.WarpedSectional
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.JacobiFields

def meridian (t : ℝ) : UnitSphere :=
  ⟨vec3 (Real.sin t) 0 (Real.cos t),by simp [Real.sin_sq_add_cos_sq t]⟩

theorem meridian_north : meridian 0=northPole := by
  apply Subtype.ext
  simp [meridian,northPole]

theorem meridian_south : meridian Real.pi=southPole := by
  apply Subtype.ext
  simp [meridian,southPole]

def rotateRaw (α : ℝ) (p : Space3) : Space3 :=
  vec3 (Real.cos α*p 0+Real.sin α*p 2) (p 1)
    (-Real.sin α*p 0+Real.cos α*p 2)

theorem rotate_inverse (α : ℝ) (p : Space3) : rotateRaw (-α) (rotateRaw α p)=p := by
  ext i
  fin_cases i
  · change rotateRaw (-α) (rotateRaw α p) 0=p 0
    simp only [rotateRaw,vec3_0,vec3_2,Real.sin_neg,Real.cos_neg]
    linear_combination p 0 * Real.sin_sq_add_cos_sq α
  · rfl
  · change rotateRaw (-α) (rotateRaw α p) 2=p 2
    simp only [rotateRaw,vec3_0,vec3_2,Real.sin_neg,Real.cos_neg]
    linear_combination p 2 * Real.sin_sq_add_cos_sq α

def rotation (α : ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun := rotateRaw α
  invFun := rotateRaw (-α)
  left_inv := rotate_inverse α
  right_inv p := by simpa only [neg_neg] using rotate_inverse (-α) p
  map_add' x y := by
    ext i
    fin_cases i
    · change rotateRaw α (x+y) 0=rotateRaw α x 0+rotateRaw α y 0
      simp only [rotateRaw,vec3_0,PiLp.add_apply]
      ring
    · rfl
    · change rotateRaw α (x+y) 2=rotateRaw α x 2+rotateRaw α y 2
      simp only [rotateRaw,vec3_2,PiLp.add_apply]
      ring
  map_smul' r x := by
    ext i
    fin_cases i
    · change rotateRaw α (r • x) 0=r*rotateRaw α x 0
      simp only [rotateRaw,vec3_0,PiLp.smul_apply,smul_eq_mul]
      ring
    · rfl
    · change rotateRaw α (r • x) 2=r*rotateRaw α x 2
      simp only [rotateRaw,vec3_2,PiLp.smul_apply,smul_eq_mul]
      ring
  norm_map' x := by
    change ‖rotateRaw α x‖=‖x‖
    have H : ‖rotateRaw α x‖^2=‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
      simp only [rotateRaw,vec3_0,vec3_1,vec3_2]
      linear_combination (x 0^2+x 2^2)*Real.sin_sq_add_cos_sq α
    nlinarith [norm_nonneg (rotateRaw α x),norm_nonneg x]

theorem rotate_meridian (α t : ℝ) : rotation α (meridian t:Space3)=
    vec3 (Real.sin (t+α)) 0 (Real.cos (t+α)) := by
  change rotateRaw α (meridian t:Space3)=_
  ext i
  fin_cases i <;> simp only [rotateRaw,meridian,vec3_0,vec3_1,vec3_2,Real.sin_add,Real.cos_add] <;> ring

def timeDomain (α : ℝ) : Opens ℝ := ⟨Ioo (-α) (Real.pi-α),isOpen_Ioo⟩

theorem angle_positive (α : ℝ) (t : ↥(timeDomain α)) : 0<t+α ∧ t+α<Real.pi := by
  have h : -(α)<(t:ℝ) ∧ (t:ℝ)<Real.pi-α := t.property
  constructor <;> linarith

theorem meridian_span (α : ℝ) (t : ↥(timeDomain α)) : planePoint (t+α) 0∈angularStrip := by
  have h := angle_positive α t
  change planePoint (t+α) 0 0∈colatitudeDomain ∧ planePoint (t+α) 0 1∈longitudeDomain
  have e0 : planePoint (t+α) 0 0=t+α := by simp [planePoint,planeSingle]
  have e1 : planePoint (t+α) 0 1=0 := by simp [planePoint,planeSingle]
  rw [e0,e1]
  exact ⟨h,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩⟩

def chartArc (α : ℝ) : C2Curve angularStrip (timeDomain α) where
  x t := planePoint (t+α) 0
  maps t ht := meridian_span α ⟨t,ht⟩
  c1 := by
    change ContDiffOn ℝ 1 (fun t : ℝ => (t+α) • planeSingle 0 1 + (0:ℝ) • planeSingle 1 1) _
    exact ((contDiff_id.add contDiff_const).smul contDiff_const).add contDiff_const |>.contDiffOn
  c2 := by
    change ContDiffOn ℝ 2 (fun t : ℝ => (t+α) • planeSingle 0 1 + (0:ℝ) • planeSingle 1 1) _
    exact ((contDiff_id.add contDiff_const).smul contDiff_const).add contDiff_const |>.contDiffOn

theorem meridian_chart_param (α : ℝ) (t : ℝ) :
    sphereParam (rotation α) (planePoint (t+α) 0)=meridian t := by
  apply Subtype.ext
  change (rotation α).symm (sphereRaw (planePoint (t+α) 0)) = _
  apply (rotation α).injective
  rw [(rotation α).apply_symm_apply,rotate_meridian]
  ext i
  fin_cases i <;> simp [sphereRaw,planePoint,planeSingle]

theorem meridian_smooth : ContMDiff 𝓘(ℝ) (𝓘(ℝ,Plane)) ∞ meridian := by
  intro t
  let α := Real.pi/2-t
  have ht : t∈timeDomain α := by
    change -α<t ∧ t<Real.pi-α
    dsimp [α]
    constructor <;> linarith [Real.pi_pos]
  have hq := meridian_span α ⟨t,ht⟩
  have H : ContMDiffAt (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ (sphereParam (rotation α))
      (planePoint (t+α) 0) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (sphereChart_mem (rotation α))).contMDiffAt
      ((sphereChart (rotation α)).open_target.mem_nhds hq)
  have Hq : ContDiff ℝ ∞ (fun u : ℝ => planePoint (u+α) 0) := by
    change ContDiff ℝ ∞ (fun u : ℝ => (u+α) • planeSingle 0 1 + (0:ℝ) • planeSingle 1 1)
    exact ((contDiff_id.add contDiff_const).smul contDiff_const).add contDiff_const
  have HH := H.comp t (contMDiffAt_iff_contDiffAt.mpr (Hq.contDiffAt))
  convert HH using 1
  funext u
  exact (meridian_chart_param α u).symm

theorem meridian_deriv (t : ℝ) : HasDerivAt (sphereInclusion ∘ meridian)
    (vec3 (Real.cos t) 0 (-Real.sin t)) t := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have H : HasDerivAt (fun u : ℝ => ![Real.sin u,0,Real.cos u])
      ![Real.cos t,0,-Real.sin t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact Real.hasDerivAt_sin t
    · exact hasDerivAt_const t (0:ℝ)
    · exact Real.hasDerivAt_cos t
  have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t H
  exact h

theorem meridian_speed {a b t : ℝ} (hab : a<b) (ht : t∈Icc a b) :
    sphereSpeed meridian a b t=1 := by
  rw [sphereSpeed_ambient hab (meridian_smooth.of_le (by simp)).contMDiffOn ht,
    (meridian_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have H : ‖vec3 (Real.cos t) 0 (-Real.sin t)‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    simp only [vec3_0,vec3_1,vec3_2,zero_pow (by norm_num : 2≠0),add_zero,neg_sq]
    rw [add_comm,Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (vec3 (Real.cos t) 0 (-Real.sin t))]

def meridianPieces : SpherePieces meridian 0 Real.pi :=
  .cons Real.pi_pos (meridian_smooth.of_le (by simp)).contMDiffOn (.nil Real.pi)

theorem meridian_length : sphereLength meridianPieces=Real.pi := by
  change closedSphereLength meridian 0 Real.pi+0=_
  rw [add_zero,closedSphereLength]
  calc
    _ = ∫ t in Icc 0 Real.pi, (1:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact meridian_speed Real.pi_pos ht
    _ = Real.pi := by simp [Real.pi_pos.le]

theorem meridian_globally_minimal {γ : ℝ→UnitSphere} {a b : ℝ} (P : SpherePieces γ a b)
    (ha : γ a=northPole) (hb : γ b=southPole) : sphereLength meridianPieces≤sphereLength P :=
  by rw [meridian_length]; exact north_south_length_lower P ha hb

abbrev warpSin := restrictedScalar colatitudeDomain Real.sin Real.contDiff_sin
abbrev warpSinPos := fun q : ↥(realDomain colatitudeDomain) =>
  Real.sin_pos_of_pos_of_lt_pi q.property.1 q.property.2

theorem warpSin_B (p : ↥angularStrip) : B (J:=longitudeDomain) warpSin p=Real.sin ((p:Plane) 0) := by
  change Real.sin (lineHomeomorph (firstPoint p : Line))=_
  rw [show lineHomeomorph (firstPoint p : Line)=(p:Plane) 0 from xLinear_real _]

theorem warpSin_B₁ (p : ↥angularStrip) : B₁ (J:=longitudeDomain) warpSin p=Real.cos ((p:Plane) 0) := by
  rw [(warp_ordinary_derivatives warpSin p).1,
    (restricted_chart_eventual colatitudeDomain Real.sin Real.contDiff_sin _ p.property.1).deriv_eq,Real.deriv_sin]

theorem warpSin_B₂ (p : ↥angularStrip) : B₂ (J:=longitudeDomain) warpSin p= -Real.sin ((p:Plane) 0) := by
  rw [(warp_ordinary_derivatives warpSin p).2,
    restricted_second_deriv colatitudeDomain Real.sin Real.contDiff_sin _ p.property.1,Real.deriv_sin,Real.deriv_cos]

theorem sinGamma_PP (k : Fin 2) : christoffel sinWarp k 0 0=0 := by
  unfold sinWarp
  rw [warp_christoffel]
  simp

theorem sinGamma_PQ (p : ↥angularStrip) (k : Fin 2) :
    christoffel sinWarp k 0 1 p=if k=1 then Real.cos ((p:Plane) 0)/Real.sin ((p:Plane) 0) else 0 := by
  unfold sinWarp
  rw [warp_christoffel]
  fin_cases k
  · simp
  · change slope (J:=longitudeDomain) warpSin warpSinPos p=Real.cos ((p:Plane) 0)/Real.sin ((p:Plane) 0)
    change B₁ warpSin p*(B warpSin p)⁻¹=_
    rw [warpSin_B₁,warpSin_B,div_eq_mul_inv]

theorem chartArc_velocity (α t : ℝ) : deriv (chartArc α).x t=planePoint 1 0 :=
  (MathLibrary.DifferentialGeometry.GeodesicPlaneExamples.plane_hasDeriv
    ((hasDerivAt_id t).add_const α) (hasDerivAt_const t (0:ℝ))).deriv

theorem chartArc_velocity_component (α t : ℝ) (k : Fin 2) :
    deriv (chartArc α).x t k=if k=0 then 1 else 0 := by
  rw [chartArc_velocity]
  fin_cases k <;> simp [planePoint,planeSingle]

/-- Every point of the full meridian, including its endpoints, has an
actual isometric angular chart in which the path satisfies the geodesic equation. -/
theorem chartArc_geodesic (α : ℝ) : IsGeodesic sinWarp (chartArc α) := by
  rw [geodesic_equation]
  intro t k
  simp [chartArc_velocity_component,sinGamma_PP]

theorem chartArc_T_actual (α : ℝ) (t : ↥(timeDomain α)) :
    curveVelocity (chartArc α).toC1Curve t=tangentBasis (point (chartArc α).toC1Curve t) 0 := by
  apply (tangentBasis (point (chartArc α).toC1Curve t)).repr.injective
  ext k
  rw [velocity_reading,chartArc_velocity_component,Basis.repr_self,Finsupp.single_apply]
  by_cases h:k=0 <;> simp [h,eq_comm]

theorem chartArc_x (α : ℝ) (t : ↥(timeDomain α)) :
    ((point (chartArc α).toC1Curve t : ↥angularStrip):Plane) 0=t+α := by
  change planePoint (t+α) 0 0=_
  simp [planePoint,planeSingle]

def normalField (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) : SmoothAlongField (chartArc α).toC1Curve :=
  smoothFromComponents (chartArc α).toC1Curve (fun k t => if k=1 then f t / Real.sin (t+α) else 0)
    (fun k => by
      by_cases h:k=1
      · simp only [h,if_true]
        exact hf.contDiffOn.div (Real.contDiff_sin.comp (contDiff_id.add contDiff_const)).contDiffOn
          (fun t ht => (Real.sin_pos_of_pos_of_lt_pi (angle_positive α ⟨t,ht⟩).1
            (angle_positive α ⟨t,ht⟩).2).ne')
      · simp [h,contDiffOn_const])

theorem normalField_read (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ↥(timeDomain α)) (k : Fin 2) :
    alongCoord (chartArc α).toC1Curve (normalField α f hf).toFun k t =
      if k=1 then f t / Real.sin (t+α) else 0 :=
  smoothFromComponents_reading _ _ _ t k

theorem normalField_actual (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ↥(timeDomain α)) :
    (normalField α f hf).toFun t=(f t / Real.sin (t+α)) • tangentBasis (point (chartArc α).toC1Curve t) 1 := by
  apply (tangentBasis (point (chartArc α).toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,normalField_read,map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul]
  by_cases h:k=1 <;> simp [h,eq_comm]

theorem chartArc_cov_read (α : ℝ) (Y : SmoothAlongField (chartArc α).toC1Curve)
    (t : ↥(timeDomain α)) (k : Fin 2) :
    alongCoord (chartArc α).toC1Curve
      (covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
        (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α)) Y).toFun k t =
      deriv (alongCoord (chartArc α).toC1Curve Y.toFun k) t +
        (if k=1 then Real.cos (t+α)/Real.sin (t+α) * alongCoord (chartArc α).toC1Curve Y.toFun 1 t else 0) := by
  rw [covSmooth_reading]
  unfold smoothCovComponent
  simp only [alongScalar_value,leviCivita_coefficients,chartArc_velocity_component,Fin.sum_univ_two]
  by_cases h:k=1 <;> simp [sinGamma_PP,sinGamma_PQ,h,chartArc_x]

theorem normalField_cov_read (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f)
    (t : ↥(timeDomain α)) (k : Fin 2) :
    alongCoord (chartArc α).toC1Curve
      (covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
        (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α)) (normalField α f hf)).toFun k t =
      if k=1 then deriv f t / Real.sin (t+α) else 0 := by
  rw [chartArc_cov_read,normalField_read]
  have he (i : Fin 2) : alongCoord (chartArc α).toC1Curve (normalField α f hf).toFun i =ᶠ[𝓝 (t:ℝ)]
      fun r => if i=1 then f r / Real.sin (r+α) else 0 := by
    filter_upwards [(timeDomain α).isOpen.mem_nhds t.property] with r hr
    exact normalField_read α f hf ⟨r,hr⟩ i
  rw [(he k).deriv_eq]
  fin_cases k
  · simp
  · change deriv (fun r => f r / Real.sin (r+α)) (t:ℝ) + Real.cos (t+α)/Real.sin (t+α)*(f t/Real.sin (t+α)) = deriv f t/Real.sin (t+α)
    have hsin : Real.sin ((t:ℝ)+α)≠0 := (Real.sin_pos_of_pos_of_lt_pi
      (angle_positive α t).1 (angle_positive α t).2).ne'
    have HDsin : HasDerivAt (fun r : ℝ => Real.sin (r+α)) (Real.cos (t+α)) (t:ℝ) := by
      convert (Real.hasDerivAt_sin ((t:ℝ)+α)).comp (t:ℝ) ((hasDerivAt_id (t:ℝ)).add_const α) using 1
      simp
    have HD := ((hf.differentiable (by simp) (t:ℝ)).hasDerivAt.div HDsin hsin).deriv
    change deriv (fun r => f r / Real.sin (r+α)) (t:ℝ) = _ at HD
    rw [HD]
    field_simp [hsin]
    ring

theorem normalField_cov (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) :
    covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
        (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α)) (normalField α f hf) =
      normalField α (deriv f) ((show ContDiff ℝ (∞+1) f from hf).deriv') := by
  have he : (covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
        (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α)) (normalField α f hf)).toFun =
      (normalField α (deriv f) ((show ContDiff ℝ (∞+1) f from hf).deriv')).toFun := by
    funext t
    apply (tangentBasis (point (chartArc α).toC1Curve t)).repr.injective
    ext k
    rw [← alongCoord_read,← alongCoord_read,normalField_cov_read,normalField_read]
  cases h₁ : covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
        (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α)) (normalField α f hf) with
  | mk f₁ hf₁ =>
    cases h₂ : normalField α (deriv f) ((show ContDiff ℝ (∞+1) f from hf).deriv') with
    | mk v hv =>
      simp only [h₁,h₂] at he
      cases he
      rfl

theorem sphereCurv_PQP (p : ↥angularStrip) :
    curvatureAt (leviCivita sinWarp) p (tangentBasis p 0) (tangentBasis p 1) (tangentBasis p 0)=
      -(tangentBasis p 1) := by
  rw [← unit_realization 0 p,← unit_realization 1 p,curvatureAt_fields]
  change realize (curvature (warpNabla (J:=longitudeDomain) warpSin warpSinPos) P Q P) p = _
  rw [warp_curvature_PQP,scale_realization]
  change (B₂ warpSin p*(B warpSin p)⁻¹) • realize Q p = _
  rw [warpSin_B₂,warpSin_B,neg_mul,mul_inv_cancel₀ (Real.sin_pos_of_pos_of_lt_pi p.property.1.1 p.property.1.2).ne',
    neg_one_smul]

theorem chartArc_curv (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ↥(timeDomain α)) :
    curvatureAt (leviCivita sinWarp) (point (chartArc α).toC1Curve t) ((normalField α f hf).toFun t)
      (curveVelocity (chartArc α).toC1Curve t) (curveVelocity (chartArc α).toC1Curve t) =
      (normalField α f hf).toFun t := by
  rw [chartArc_T_actual,normalField_actual,curvatureAt_smul_first,curvatureAt_first_skew,sphereCurv_PQP,neg_neg]

theorem chartArc_jacobi (α : ℝ) :
    IsJacobi sinWarp (chartArc α) (chartArc_geodesic α) (normalField α Real.sin Real.contDiff_sin) := by
  intro t
  rw [normalField_cov,normalField_cov,chartArc_curv,normalField_actual,normalField_actual,
    Real.deriv_sin,Real.deriv_cos]
  rw [neg_div,neg_smul,neg_add_cancel]

theorem chart_ambient_basis (A : Space3 ≃ₗᵢ[ℝ] Space3) (q : ↥angularStrip) (i : Fin 2) :
    ambientVector (sphereChartParam A q)
      (differential (sphereChartParam A) (sphereChartParam_smooth A) (tangentBasis q i)) =
      A.symm (fderiv ℝ sphereRaw (q:Plane) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let p := sphereChartParam A q
  have hp : p∈(sphereChart A).source := (sphereChart A).map_target q.property
  have hq : sphereChart A p=(q:Plane) := (sphereChart A).right_inv q.property
  rw [sphereChartParam_diff_basis]
  ext k
  change ambientVector p (coordBasis (sphereChart_mem A) hp i) k=_
  rw [← ambient_coordinate,induced_component_basis sphereInclusion sphereInclusion_smooth (sphereChart_mem A) hp i k,hq]
  have H : sphereInclusion ∘ (sphereChart A).symm = A.symm ∘ sphereRaw := rfl
  have HA := (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp (q:Plane)
    ((sphereRaw_smooth.differentiable (by simp) (q:Plane)).hasFDerivAt)
  change HasFDerivAt (A.symm ∘ sphereRaw) _ (q:Plane) at HA
  rw [H,HA.fderiv]
  rfl

theorem chartArc_lift_eq (α : ℝ) (t : ↥(timeDomain α)) :
    sphereChartParam (rotation α) (point (chartArc α).toC1Curve t)=meridian t :=
  meridian_chart_param α t

def tangentTransport {p q : UnitSphere} (h : p=q) (v : Tangent Plane p) : Tangent Plane q := h ▸ v

theorem transport_ambient {p q : UnitSphere} (h : p=q) (v : Tangent Plane p) :
    ambientVector q (tangentTransport h v)=ambientVector p v := by
  subst q
  rfl

def chartLift (α : ℝ) (t : ↥(timeDomain α))
    (v : Tangent Plane (point (chartArc α).toC1Curve t)) : Tangent Plane (meridian t) :=
  tangentTransport (chartArc_lift_eq α t) (differential (sphereChartParam (rotation α))
    (sphereChartParam_smooth (rotation α)) v)

theorem chartLift_ambient_basis (α : ℝ) (t : ↥(timeDomain α)) (i : Fin 2) :
    ambientVector (meridian t)
      (chartLift α t (tangentBasis (point (chartArc α).toC1Curve t) i)) =
      (rotation α).symm (fderiv ℝ sphereRaw (planePoint (t+α) 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  rw [chartLift,transport_ambient,chart_ambient_basis]
  rfl

theorem chartLift_smul (α : ℝ) (t : ↥(timeDomain α)) (r : ℝ)
    (v : Tangent Plane (point (chartArc α).toC1Curve t)) :
    chartLift α t (r • v)=r • chartLift α t v := by
  apply ambient_injective
  rw [ambient_smul,chartLift,transport_ambient,chartLift,transport_ambient,map_smul,ambient_smul]

theorem chartLift_zero (α : ℝ) (t : ↥(timeDomain α)) : chartLift α t 0=0 := by
  rw [← zero_smul ℝ (tangentBasis (point (chartArc α).toC1Curve t) 0),chartLift_smul,zero_smul]

def normalBasis : Space3 := vec3 0 1 0

theorem normalBasis_rotation (α : ℝ) : rotation α normalBasis=normalBasis := by
  change rotateRaw α normalBasis=_
  simp [rotateRaw,normalBasis]

theorem sphereDy_meridian (α : ℝ) (t : ↥(timeDomain α)) :
    sphereDy (planePoint (t+α) 0)=Real.sin (t+α) • normalBasis := by
  simp [sphereDy,planePoint,planeSingle,normalBasis]
  ext k
  fin_cases k
  · change (0:ℝ)=Real.sin (t+α)*0
    ring
  · change Real.sin (t+α)=Real.sin (t+α)*1
    ring
  · change (0:ℝ)=Real.sin (t+α)*0
    ring

theorem local_field_ambient (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ↥(timeDomain α)) :
    ambientVector (meridian t) (chartLift α t ((normalField α f hf).toFun t))=f t • normalBasis := by
  rw [normalField_actual,chartLift_smul,ambient_smul,chartLift_ambient_basis,(sphere_raw_derivs _).2,sphereDy_meridian]
  rw [map_smul,← normalBasis_rotation α,(rotation α).symm_apply_apply]
  -- Rewrite only the normal on which the inverse rotation acts.
  rw [normalBasis_rotation,smul_smul]
  rw [div_mul_cancel₀ _ (Real.sin_pos_of_pos_of_lt_pi (angle_positive α t).1 (angle_positive α t).2).ne']

theorem local_velocity_ambient (α : ℝ) (t : ↥(timeDomain α)) :
    ambientVector (meridian t) (chartLift α t (curveVelocity (chartArc α).toC1Curve t))=
      vec3 (Real.cos t) 0 (-Real.sin t) := by
  rw [chartArc_T_actual,chartLift_ambient_basis,(sphere_raw_derivs _).1]
  apply (rotation α).injective
  rw [(rotation α).apply_symm_apply]
  change sphereDx (planePoint (t+α) 0)=rotateRaw α (vec3 (Real.cos t) 0 (-Real.sin t))
  simp [sphereDx,planePoint,planeSingle,rotateRaw,Real.cos_add,Real.sin_add,mul_comm,sub_eq_add_neg]

def globalVelocity (t : ℝ) : Tangent Plane (meridian t) :=
  (nativeTangentEquiv (meridian t)).symm (mfderiv 𝓘(ℝ) (𝓘(ℝ,Plane)) meridian t 1)

theorem globalVelocity_ambient (t : ℝ) :
    ambientVector (meridian t) (globalVelocity t)=vec3 (Real.cos t) 0 (-Real.sin t) := by
  have HE := mfderiv_comp t (sphereInclusion_smooth.mdifferentiableAt (by simp) (x:=meridian t))
    (meridian_smooth.mdifferentiableAt (by simp) (x:=t))
  have H := congrArg (fun A => A 1) HE
  change mfderiv 𝓘(ℝ) (𝓘(ℝ,Space3)) (sphereInclusion ∘ meridian) t 1 =
    mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) sphereInclusion (meridian t)
      (mfderiv 𝓘(ℝ) (𝓘(ℝ,Plane)) meridian t 1) at H
  rw [ambientVector,globalVelocity,LinearEquiv.apply_symm_apply,← H,mfderiv_eq_fderiv]
  exact (congrArg (fun L : ℝ →L[ℝ] Space3 => L 1) (meridian_deriv t).hasFDerivAt.fderiv).trans (by simp)

theorem local_velocity_glues (α : ℝ) (t : ↥(timeDomain α)) :
    chartLift α t (curveVelocity (chartArc α).toC1Curve t)=globalVelocity t :=
  ambient_injective _ ((local_velocity_ambient α t).trans (globalVelocity_ambient t).symm)

theorem centered_member (t : ℝ) : t∈timeDomain (Real.pi/2-t) := by
  change -(Real.pi/2-t)<t ∧ t<Real.pi-(Real.pi/2-t)
  constructor <;> linarith [Real.pi_pos]

/-- A single true tangent field on the entire meridian, not a sequence of
unrelated coordinate fields. Every chart representative has the same
ambient vector, and the actual tangent inclusion is injective. -/
def globalNormal (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) : Tangent Plane (meridian t) :=
  let α := Real.pi/2-t
  let tt : ↥(timeDomain α) := ⟨t,centered_member t⟩
  chartLift α tt ((normalField α f hf).toFun tt)

set_option maxHeartbeats 600000 in
theorem globalNormal_ambient (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ambientVector (meridian t) (globalNormal f hf t)=f t • normalBasis :=
  by unfold globalNormal; exact local_field_ambient (Real.pi/2-t) f hf ⟨t,centered_member t⟩

/-- Actual compatibility on all overlaps of the meridian's rotated chart
cover, which covers both poles and every other point of the curve. -/
theorem local_field_glues (α : ℝ) (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ↥(timeDomain α)) :
    chartLift α t ((normalField α f hf).toFun t)=globalNormal f hf t :=
  ambient_injective _ ((local_field_ambient α f hf t).trans (globalNormal_ambient f hf t).symm)

def parallelNormal (t : ℝ) : Tangent Plane (meridian t) := globalNormal (fun _ => 1) contDiff_const t

def conjugateField (t : ℝ) : Tangent Plane (meridian t) :=
  globalNormal Real.sin Real.contDiff_sin t

theorem conjugateField_actual (t : ℝ) : conjugateField t=Real.sin t • parallelNormal t := by
  apply ambient_injective
  rw [conjugateField,parallelNormal,globalNormal_ambient,ambient_smul,globalNormal_ambient,one_smul]

theorem normalPairing (f g : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    sphereMetric.bilinear (meridian t) (globalNormal f hf t) (globalNormal g hg t)=f t*g t := by
  rw [sphere_metric_ambient,globalNormal_ambient,globalNormal_ambient,real_inner_smul_left,real_inner_smul_right]
  have H : inner ℝ normalBasis normalBasis=1 := by
    change inner ℝ (vec3 0 1 0) (vec3 0 1 0)=1
    rw [vec3_dot]
    norm_num
  rw [H]
  ring

theorem parallelNormal_unit (t : ℝ) :
    sphereMetric.bilinear (meridian t) (parallelNormal t) (parallelNormal t)=1 := by
  exact (normalPairing (fun _ => 1) (fun _ => 1) contDiff_const contDiff_const t).trans (by ring)

theorem parallelNormal_orthogonal (t : ℝ) :
    sphereMetric.bilinear (meridian t) (globalVelocity t) (parallelNormal t)=0 := by
  rw [sphere_metric_ambient,globalVelocity_ambient,parallelNormal,globalNormal_ambient,one_smul,normalBasis,vec3_dot]
  ring

theorem conjugateField_endpoints : conjugateField 0=0 ∧ conjugateField Real.pi=0 := by
  rw [conjugateField_actual,conjugateField_actual,Real.sin_zero,Real.sin_pi,zero_smul,zero_smul]
  exact ⟨rfl,rfl⟩

theorem conjugateField_nonzero : conjugateField (Real.pi/2)≠0 := by
  intro hc
  have H := normalPairing Real.sin Real.sin Real.contDiff_sin Real.contDiff_sin (Real.pi/2)
  change sphereMetric.bilinear (meridian (Real.pi/2)) (conjugateField (Real.pi/2)) (conjugateField (Real.pi/2)) = _ at H
  rw [hc,map_zero,Real.sin_pi_div_two] at H
  norm_num at H

/-- A field is represented by compatible actual smooth Jacobi sections on
the genuine angular chart cover of this meridian. This is the source's
local differential equation, including charts at the original poles. -/
def MeridianJacobi (V : ∀ t : ℝ, Tangent Plane (meridian t)) : Prop :=
  ∀ α : ℝ, ∃ Y : SmoothAlongField (chartArc α).toC1Curve,
    IsJacobi sinWarp (chartArc α) (chartArc_geodesic α) Y ∧
    ∀ t : ↥(timeDomain α), chartLift α t (Y.toFun t)=V t

def MeridianParallel (V : ∀ t : ℝ, Tangent Plane (meridian t)) : Prop :=
  ∀ α : ℝ, ∃ Y : SmoothAlongField (chartArc α).toC1Curve,
    (∀ t : ↥(timeDomain α), (covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
      (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α)) Y).toFun t=0) ∧
    ∀ t : ↥(timeDomain α), chartLift α t (Y.toFun t)=V t

theorem conjugateField_jacobi : MeridianJacobi conjugateField := by
  intro α
  exact ⟨normalField α Real.sin Real.contDiff_sin,chartArc_jacobi α,
    fun t => local_field_glues α Real.sin Real.contDiff_sin t⟩

theorem parallelNormal_parallel : MeridianParallel parallelNormal := by
  intro α
  refine ⟨normalField α (fun _ => 1) contDiff_const,?_,fun t => local_field_glues α _ _ t⟩
  intro t
  rw [normalField_cov,normalField_actual]
  simp

def MeridianEndpointsConjugate : Prop :=
  ∃ V : ∀ t : ℝ, Tangent Plane (meridian t),
    MeridianJacobi V ∧ V 0=0 ∧ V Real.pi=0 ∧ ∃ t∈Ioo (0:ℝ) Real.pi, V t≠0

theorem meridian_endpoints_conjugate : MeridianEndpointsConjugate :=
  ⟨conjugateField,conjugateField_jacobi,conjugateField_endpoints.1,conjugateField_endpoints.2,
    Real.pi/2,⟨by positivity,by linarith [Real.pi_pos]⟩,conjugateField_nonzero⟩

/-- The actual first covariant derivative patches to this genuine tangent
field in every chart. -/
def globalFirstV (t : ℝ) : Tangent Plane (meridian t) := globalNormal Real.cos Real.contDiff_cos t

theorem local_covV_glues (α : ℝ) (t : ↥(timeDomain α)) :
    chartLift α t ((covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
      (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α))
      (normalField α Real.sin Real.contDiff_sin)).toFun t)=globalFirstV t := by
  apply ambient_injective
  rw [normalField_cov,local_field_ambient,globalFirstV,globalNormal_ambient,Real.deriv_sin]

theorem local_secondV_glues (α : ℝ) (t : ↥(timeDomain α)) :
    chartLift α t ((covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
      (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α))
      (covSmooth (leviCivita sinWarp) (chartArc α).toC1Curve
        (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α))
        (normalField α Real.sin Real.contDiff_sin))).toFun t) = -conjugateField t := by
  apply ambient_injective
  rw [normalField_cov,normalField_cov,local_field_ambient,Real.deriv_sin,Real.deriv_cos]
  rw [← neg_one_smul ℝ (conjugateField t),ambient_smul,conjugateField,globalNormal_ambient]
  simp [neg_smul]

theorem local_curvV_glues (α : ℝ) (t : ↥(timeDomain α)) :
    chartLift α t (curvatureAt (leviCivita sinWarp) (point (chartArc α).toC1Curve t)
      ((normalField α Real.sin Real.contDiff_sin).toFun t)
      (curveVelocity (chartArc α).toC1Curve t) (curveVelocity (chartArc α).toC1Curve t))=conjugateField t := by
  rw [chartArc_curv,local_field_glues,conjugateField]

theorem transport_metric {p q : UnitSphere} (h : p=q) (v w : Tangent Plane p) :
    sphereMetric.bilinear q (tangentTransport h v) (tangentTransport h w)=sphereMetric.bilinear p v w := by
  subst q
  rfl

theorem chartLift_metric (α : ℝ) (t : ↥(timeDomain α))
    (v w : Tangent Plane (point (chartArc α).toC1Curve t)) :
    sphereMetric.bilinear (meridian t) (chartLift α t v) (chartLift α t w)=
      sinWarp.bilinear (point (chartArc α).toC1Curve t) v w := by
  unfold chartLift
  rw [transport_metric]
  exact (sphere_actual_pullback _ _ v w).symm

/-- The actual global index density of the actual field V:
the first term uses the glued actual covariant derivative, and the second
uses the glued actual R(V,γ′)γ′, which equals V in every chart. -/
def globalIndexDensity (t : ℝ) : ℝ :=
  sphereMetric.bilinear (meridian t) (globalFirstV t) (globalFirstV t) -
    sphereMetric.bilinear (meridian t) (conjugateField t) (conjugateField t)

open MathLibrary.DifferentialGeometry.IndexForm (density density_actual cov_matches_open)
open MathLibrary.DifferentialGeometry.CurvatureSymmetries (curvature4)

theorem index_density_chart (α : ℝ) (t : ↥(timeDomain α)) :
    globalIndexDensity t=
      density sinWarp (chartArc α).toC1Curve (timeDomain α)
        (normalField α Real.sin Real.contDiff_sin).toFun
        (normalField α Real.sin Real.contDiff_sin).toFun t := by
  let Y := normalField α Real.sin Real.contDiff_sin
  change globalIndexDensity t=density sinWarp (chartArc α).toC1Curve (timeDomain α) Y.toFun Y.toFun t
  rw [density_actual]
  rw [show Y.toFun=Y.toAlongField.toFun from rfl,
    cov_matches_open _ _ (timeDomain α).isOpen.uniqueDiffOn Y.toAlongField t t.property,
    ← covSmooth_actual _ _ (geodesic_smooth sinWarp (chartArc α) (chartArc_geodesic α)) Y t]
  unfold curvature4
  rw [← chartLift_metric α t,← chartLift_metric α t]
  simp only [SmoothAlongField.toAlongField]
  rw [show Y=normalField α Real.sin Real.contDiff_sin from rfl,
    local_covV_glues,local_curvV_glues,local_field_glues]
  rfl

theorem globalIndexDensity_formula (t : ℝ) : globalIndexDensity t=Real.cos t^2-Real.sin t^2 := by
  rw [globalIndexDensity,globalFirstV,conjugateField,normalPairing,normalPairing]
  ring

def meridianIndex : ℝ := ∫ t in 0..Real.pi, globalIndexDensity t

/-- This is the integration-by-parts identity for the explicit solution
of the Jacobi equation: its index integrand is (sin t cos t)′. -/
theorem meridianIndex_boundary : meridianIndex=Real.sin Real.pi * Real.cos Real.pi-Real.sin 0 * Real.cos 0 := by
  have HD (t : ℝ) : HasDerivAt (fun u => Real.sin u*Real.cos u) (Real.cos t^2-Real.sin t^2) t := by
    convert (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t) using 1
    ring
  have HI : IntervalIntegrable (fun t => Real.cos t^2-Real.sin t^2) volume 0 Real.pi :=
    ((Real.continuous_cos.pow 2).sub (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  unfold meridianIndex
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => HD t) HI
  rw [show globalIndexDensity=(fun t => Real.cos t^2-Real.sin t^2) from funext globalIndexDensity_formula]
  exact H

theorem meridianIndex_zero : meridianIndex=0 := by
  rw [meridianIndex_boundary]
  simp

/-- The source's exact, unregularized colatitude estimate away from the
two poles; the preceding regularized argument avoids any restriction on
how often the competing curve enters or leaves those neighborhoods. -/
theorem colatitude_deriv_bound {γ : ℝ→UnitSphere} {a b t : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b))
    (ht : t∈Icc a b) (hz : ((γ t):Space3) 2∈Ioo (-1:ℝ) 1) :
    |derivWithin (fun u => Real.arccos (((γ u):Space3) 2)) (Icc a b) t|≤sphereSpeed γ a b t := by
  let p := γ t
  let z : ℝ := (p:Space3) 2
  let v := derivWithin (sphereInclusion ∘ γ) (Icc a b) t
  have hD : HasDerivWithinAt (sphereInclusion ∘ γ) v (Icc a b) t :=
    ((ambientPath_c1 hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hDz := (EuclideanSpace.proj (2:Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hD
  have hAngle := (Real.hasDerivAt_arccos hz.1.ne' hz.2.ne).comp_hasDerivWithinAt t hDz
  change HasDerivWithinAt (fun u => Real.arccos (((γ u):Space3) 2)) (-(1/Real.sqrt (1-z^2))*(v 2)) (Icc a b) t at hAngle
  rw [hAngle.derivWithin (uniqueDiffOn_Icc hab t ht),sphereSpeed_ambient hab hγ ht]
  let d := Real.sqrt (1-z^2)
  have hd : 0<d := Real.sqrt_pos.mpr (by have H : -1<z ∧ z<1 := hz; nlinarith [H.1,H.2])
  have hdsq : d^2=1-z^2 := Real.sq_sqrt (by have H : -1<z ∧ z<1 := hz; nlinarith [H.1,H.2])
  let q := verticalBasis-z • (p:Space3)
  have hq : ‖q‖^2=1-z^2 := vertical_projection_norm p
  have H : ‖q‖=d := by nlinarith [norm_nonneg q,hd]
  have hp := tangent_vertical_bound p v (ambient_path_tangent hab hγ ht)
  change |v 2|≤‖q‖*‖v‖ at hp
  rw [H] at hp
  change |-(1/d)*(v 2)|≤‖v‖
  rw [abs_mul,abs_neg,abs_div,abs_one,abs_of_pos hd,one_div_mul_eq_div,div_le_iff₀ hd]
  exact hp.trans_eq (mul_comm _ _)

theorem north_south_epsilon_bound {γ : ℝ→UnitSphere} {a b : ℝ} (P : SpherePieces γ a b)
    (ha : γ a=northPole) (hb : γ b=southPole) {ε : ℝ} (he : 0<ε) :
    Real.pi-2*ε≤sphereLength P := by
  linarith [north_south_length_lower P ha hb]

theorem globalVelocity_unit (t : ℝ) :
    sphereMetric.bilinear (meridian t) (globalVelocity t) (globalVelocity t)=1 := by
  rw [sphere_metric_ambient,globalVelocity_ambient,vec3_dot]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Math Workspace anchor: h-6a8fd12e06978ef6
Example 14.4, in its full global scope on the actual unit sphere. The
rotated angular atlas covers the entire semicircle, the actual tangent
sections glue, and arbitrary continuous finitely piecewise-C¹ competitors
cannot improve its actual length, despite the endpoint conjugacy. -/
theorem sphere_endpoint_example :
    meridian 0=northPole ∧ meridian Real.pi=southPole ∧
    MeridianParallel parallelNormal ∧
    (∀ t, sphereMetric.bilinear (meridian t) (globalVelocity t) (globalVelocity t)=1) ∧
    (∀ t, sphereMetric.bilinear (meridian t) (parallelNormal t) (parallelNormal t)=1 ∧
      sphereMetric.bilinear (meridian t) (globalVelocity t) (parallelNormal t)=0 ∧
      conjugateField t=Real.sin t • parallelNormal t) ∧
    MeridianEndpointsConjugate ∧ meridianIndex=0 ∧ sphereLength meridianPieces=Real.pi ∧
    ∀ (γ : ℝ→UnitSphere) (a b : ℝ) (P : SpherePieces γ a b),
      γ a=northPole → γ b=southPole → sphereLength meridianPieces≤sphereLength P :=
  ⟨meridian_north,meridian_south,parallelNormal_parallel,globalVelocity_unit,
    fun t => ⟨parallelNormal_unit t,parallelNormal_orthogonal t,conjugateField_actual t⟩,
    meridian_endpoints_conjugate,meridianIndex_zero,meridian_length,
    fun _ _ _ P ha hb => meridian_globally_minimal P ha hb⟩

end
end MathLibrary.DifferentialGeometry.SphereConjugate
