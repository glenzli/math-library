import MathLibrary.DifferentialGeometry.RiemannianMetrics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.StarOrdered
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace MathLibrary.DifferentialGeometry.PiecewiseLength
open Set Filter Manifold ChartedSpace IsManifold MeasureTheory
open scoped Topology ContDiff Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.RiemannianMetrics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model (ι := ι)) M]
variable [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]

/-- A genuinely smooth parameter interval, with no requirements outside it. -/
structure OpenCurve where
  left : ℝ
  right : ℝ
  toFun : ℝ → M
  smooth : ContMDiffOn (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ toFun (Ioo left right)

def OpenCurve.domain (A : OpenCurve (ι := ι) (M := M)) : Set ℝ := Ioo A.left A.right

/-- Math Workspace anchor: h-ada47ce6d358fe44
The actual translated curve representative at a parameter t. -/
def centeredCurve (A : OpenCurve (ι := ι) (M := M)) {t : ℝ} (ht : t ∈ A.domain) :
    Curve (Model (ι := ι)) (A.toFun t) where
  domain := Ioo (A.left-t) (A.right-t)
  domain_open := isOpen_Ioo
  domain_interval := ordConnected_Ioo
  zero_mem := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  toFun s := A.toFun (t+s)
  at_zero := by simp
  smooth := by
    apply A.smooth.comp
    · exact (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
    · intro s hs
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- Math Workspace anchor: h-ada47ce6d358fe44
Velocity is the class of the actual centered smooth curve. -/
noncomputable def tangentVelocity (A : OpenCurve (ι := ι) (M := M)) {t : ℝ} (ht : t ∈ A.domain) :
    Tangent (Model (ι := ι)) (A.toFun t) :=
  cls (centeredCurve A ht)

omit [DecidableEq ι] in
private theorem chart_hasDeriv (A : OpenCurve (ι := ι) (M := M)) {t : ℝ} (ht : t ∈ A.domain)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : A.toFun t ∈ e.source) :
    HasDerivAt (e ∘ A.toFun) (deriv (e ∘ A.toFun) t) t := by
  have H := (contMDiffAt_of_mem_maximalAtlas he hp).comp t
    (A.smooth.contMDiffAt (isOpen_Ioo.mem_nhds ht))
  exact (H.contDiffAt.differentiableAt (by simp)).hasDerivAt

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem tangentVelocity_coordinate (A : OpenCurve (ι := ι) (M := M)) {t : ℝ} (ht : t ∈ A.domain)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : A.toFun t ∈ e.source) :
    coordinateLinearEquiv he hp (tangentVelocity A ht) = deriv (e ∘ A.toFun) t := by
  change deriv (fun s => e (A.toFun (t+s))) 0 = _
  have Hs : HasDerivAt (fun s : ℝ => t+s) 1 0 := by simpa using (hasDerivAt_const (0:ℝ) t).add (hasDerivAt_id 0)
  have H := (chart_hasDeriv A ht he hp).scomp_of_eq (0:ℝ) Hs (by simp)
  simpa [Function.comp_def] using H.deriv

noncomputable def openSpeed (g : RiemannianMetric (ι := ι) (M := M))
    (A : OpenCurve (ι := ι) (M := M)) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ A.domain then Real.sqrt
    (g.bilinear (A.toFun t) (tangentVelocity A ht) (tangentVelocity A ht)) else 0

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem openSpeed_nonneg (g : RiemannianMetric (ι := ι) (M := M))
    (A : OpenCurve (ι := ι) (M := M)) (t : ℝ) : 0 ≤ openSpeed g A t := by
  classical
  unfold openSpeed
  split <;> positivity

/-- Math Workspace anchor: h-ada47ce6d358fe44
In an arbitrary chart the speed is the square root of the actual metric
reading on the coordinate derivative of the original parameterized curve. -/
theorem openSpeed_chart (g : RiemannianMetric (ι := ι) (M := M))
    (A : OpenCurve (ι := ι) (M := M)) {t : ℝ} (ht : t ∈ A.domain)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : A.toFun t ∈ e.source) :
    openSpeed g A t = Real.sqrt (chartValue g.bilinear he
      (e (A.toFun t),deriv (e ∘ A.toFun) t,deriv (e ∘ A.toFun) t)) := by
  classical
  rw [openSpeed,dif_pos ht]
  congr 1
  rw [bilin_reading_sum _ he hp,chartValue_formula _ he (show e (A.toFun t) ∈ e.target from e.map_source hp)]
  simp only [column,tangentVelocity_coordinate A ht he hp,chartCoeff_at g.bilinear he hp]

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem openSpeed_continuousOn (g : RiemannianMetric (ι := ι) (M := M))
    (A : OpenCurve (ι := ι) (M := M)) : ContinuousOn (openSpeed g A) A.domain := by
  intro t ht
  let e := chartAt (Model (ι := ι)) (A.toFun t)
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M := chart_mem_maximalAtlas (A.toFun t)
  have hp : A.toFun t ∈ e.source := mem_chart_source _ _
  let S := A.domain ∩ A.toFun ⁻¹' e.source
  have hS : IsOpen S := A.smooth.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_source
  have hts : t ∈ S := ⟨ht,hp⟩
  have HF : ContDiffOn ℝ ∞ (e ∘ A.toFun) S :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
      (A.smooth.mono inter_subset_left) inter_subset_right)
  have HD := (HF.deriv_of_isOpen hS (m := ∞) (by simp)).continuousOn
  let V : ℝ → Model (ι := ι) × Model (ι := ι) × Model (ι := ι) :=
    fun u => (e (A.toFun u),deriv (e ∘ A.toFun) u,deriv (e ∘ A.toFun) u)
  have HV : ContinuousOn V S := HF.continuousOn.prodMk (HD.prodMk HD)
  have HM : ContinuousOn (chartValue g.bilinear he) (pairDomain e) := (g.smooth e he).continuousOn
  have HP : ContinuousOn (fun u => Real.sqrt (chartValue g.bilinear he (V u))) S :=
    Real.continuous_sqrt.comp_continuousOn
      (HM.comp HV (fun _ hu => e.map_source hu.2))
  have H : ContinuousOn (openSpeed g A) S :=
    HP.congr (fun u hu => openSpeed_chart g A hu.1 he hu.2)
  exact (H.continuousAt (hS.mem_nhds hts)).continuousWithinAt

/-- Two genuine local extensions that agree on an interval sufficiently near a point
have the same actual one-sided or two-sided velocity reading, including endpoints. -/
theorem openSpeed_eq_within (g : RiemannianMetric (ι := ι) (M := M))
    {A B : OpenCurve (ι := ι) (M := M)} {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hA : t ∈ A.domain) (hB : t ∈ B.domain)
    (hEq : A.toFun =ᶠ[𝓝[Icc a b] t] B.toFun) :
    openSpeed g A t = openSpeed g B t := by
  have hbase := hEq.eq_of_nhdsWithin ht
  let e := chartAt (Model (ι := ι)) (A.toFun t)
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M := chart_mem_maximalAtlas (A.toFun t)
  have hp : A.toFun t ∈ e.source := mem_chart_source _ _
  have hq : B.toFun t ∈ e.source := hbase ▸ hp
  have hdA := (chart_hasDeriv A hA he hp).hasDerivWithinAt (s := Icc a b)
  have hdB := (chart_hasDeriv B hB he hq).hasDerivWithinAt (s := Icc a b)
  have hcoords : (e ∘ A.toFun) =ᶠ[𝓝[Icc a b] t] (e ∘ B.toFun) := hEq.fun_comp e
  have hD := ((hdA.congr_of_eventuallyEq_of_mem hcoords.symm ht).derivWithin
    (uniqueDiffOn_Icc hab t ht)).symm.trans (hdB.derivWithin (uniqueDiffOn_Icc hab t ht))
  rw [openSpeed_chart g A hA he hp,openSpeed_chart g B hB he hq,hD,hbase]

/-- A local smooth extension at any point of a genuine closed interval.
The original curve values only agree on the portion of that interval
inside the local extension domain, not outside it. -/
structure LocalExtension (γ : ℝ → M) (a b t : ℝ) where
  arc : OpenCurve (ι := ι) (M := M)
  mem : t ∈ arc.domain
  agrees : EqOn arc.toFun γ (Icc a b ∩ arc.domain)

/-- A closed positive-length curve piece is locally smoothly extendible at
every point, including its two endpoints. This does not require a single
global extension and imposes no compatibility of adjacent endpoint velocities. -/
structure SmoothPiece (γ : ℝ → M) (a b : ℝ) where
  positive : a < b
  localExtension : ∀ t ∈ Icc a b, LocalExtension (ι := ι) γ a b t

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem local_extension_speed_eq (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b t s : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (A : LocalExtension (ι := ι) γ a b s) (hA : t ∈ A.arc.domain)
    (B : LocalExtension (ι := ι) γ a b t) :
    openSpeed g A.arc t = openSpeed g B.arc t := by
  apply openSpeed_eq_within g hab ht hA B.mem
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hA),
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds B.mem)] with u hu hAu hBu
  exact (A.agrees ⟨hu,hAu⟩).trans (B.agrees ⟨hu,hBu⟩).symm

noncomputable def pieceSpeed (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : SmoothPiece (ι := ι) γ a b) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ Icc a b then openSpeed g (P.localExtension t ht).arc t else 0

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem pieceSpeed_eq (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b s t : ℝ} (P : SmoothPiece (ι := ι) γ a b)
    (ht : t ∈ Icc a b) (A : LocalExtension (ι := ι) γ a b s) (hA : t ∈ A.arc.domain) :
    pieceSpeed g P t = openSpeed g A.arc t := by
  classical
  rw [pieceSpeed,dif_pos ht]
  exact (local_extension_speed_eq g P.positive ht A hA (P.localExtension t ht)).symm

/-- Math Workspace anchor: h-ada47ce6d358fe44
The speed on each closed piece is continuous even at endpoints. -/
theorem pieceSpeed_continuousOn (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : SmoothPiece (ι := ι) γ a b) :
    ContinuousOn (pieceSpeed g P) (Icc a b) := by
  intro t ht
  let A := P.localExtension t ht
  have H := ((openSpeed_continuousOn g A.arc).continuousAt (isOpen_Ioo.mem_nhds A.mem)).continuousWithinAt
    (s := Icc a b)
  apply H.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hAu
  exact pieceSpeed_eq g P hu A hAu

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem pieceSpeed_nonneg (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : SmoothPiece (ι := ι) γ a b) (t : ℝ) :
    0 ≤ pieceSpeed g P t := by
  classical
  unfold pieceSpeed
  split
  · exact openSpeed_nonneg _ _ _
  · exact le_rfl


omit [DecidableEq ι] in
private theorem chart_deriv_eq_within
    {A B : OpenCurve (ι := ι) (M := M)} {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hA : t ∈ A.domain) (hB : t ∈ B.domain)
    (hEq : A.toFun =ᶠ[𝓝[Icc a b] t] B.toFun)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M)
    (hp : A.toFun t ∈ e.source) (hq : B.toFun t ∈ e.source) :
    deriv (e ∘ A.toFun) t = deriv (e ∘ B.toFun) t := by
  have hdA := (chart_hasDeriv A hA he hp).hasDerivWithinAt (s := Icc a b)
  have hdB := (chart_hasDeriv B hB he hq).hasDerivWithinAt (s := Icc a b)
  have hcoords : (e ∘ A.toFun) =ᶠ[𝓝[Icc a b] t] (e ∘ B.toFun) := hEq.fun_comp e
  exact ((hdA.congr_of_eventuallyEq_of_mem hcoords.symm ht).derivWithin
    (uniqueDiffOn_Icc hab t ht)).symm.trans (hdB.derivWithin (uniqueDiffOn_Icc hab t ht))

/-- The true tangent velocity at the original base point on the closed piece,
transported along the extension's exact equality with the original curve. -/
noncomputable def localVelocity {γ : ℝ → M} {a b s t : ℝ}
    (A : LocalExtension (ι := ι) γ a b s) (ht : t ∈ Icc a b) (hA : t ∈ A.arc.domain) :
    Tangent (Model (ι := ι)) (γ t) :=
  cast (congrArg (Tangent (Model (ι := ι))) (A.agrees ⟨ht,hA⟩)) (tangentVelocity A.arc hA)

omit [DecidableEq ι] in
private theorem coordinate_cast {p q : M} (h : p = q)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M)
    (hp : p ∈ e.source) (hq : q ∈ e.source)
    (v : Tangent (Model (ι := ι)) p) :
    coordinateLinearEquiv he hq (cast (congrArg (Tangent (Model (ι := ι))) h) v) =
      coordinateLinearEquiv he hp v := by subst q; rfl

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem localVelocity_coordinate {γ : ℝ → M} {a b s t : ℝ}
    (A : LocalExtension (ι := ι) γ a b s) (ht : t ∈ Icc a b) (hA : t ∈ A.arc.domain)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : γ t ∈ e.source) :
    coordinateLinearEquiv he hp (localVelocity A ht hA) = deriv (e ∘ A.arc.toFun) t := by
  have heq := A.agrees ⟨ht,hA⟩
  have hq : A.arc.toFun t ∈ e.source := heq.symm ▸ hp
  rw [localVelocity,coordinate_cast heq he hq hp,tangentVelocity_coordinate A.arc hA he hq]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44
Actual tangent classes, not just their lengths, are independent of local extensions
on a single positive-length closed piece. -/
theorem localVelocity_unique {γ : ℝ → M} {a b t s u : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (A : LocalExtension (ι := ι) γ a b s) (ha : t ∈ A.arc.domain)
    (B : LocalExtension (ι := ι) γ a b u) (hb : t ∈ B.arc.domain) :
    localVelocity A ht ha = localVelocity B ht hb := by
  let e := chartAt (Model (ι := ι)) (γ t)
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M := chart_mem_maximalAtlas (γ t)
  have hp : γ t ∈ e.source := mem_chart_source _ _
  apply (coordinateLinearEquiv he hp).injective
  rw [localVelocity_coordinate A ht ha he hp,localVelocity_coordinate B ht hb he hp]
  have hEq : A.arc.toFun =ᶠ[𝓝[Icc a b] t] B.arc.toFun := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hb)] with x hx hax hbx
    exact (A.agrees ⟨hx,hax⟩).trans (B.agrees ⟨hx,hbx⟩).symm
  exact chart_deriv_eq_within hab ht ha hb hEq he
    ((A.agrees ⟨ht,ha⟩).symm ▸ hp) ((B.agrees ⟨ht,hb⟩).symm ▸ hp)

noncomputable def pieceVelocity {γ : ℝ → M} {a b t : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) (ht : t ∈ Icc a b) : Tangent (Model (ι := ι)) (γ t) :=
  localVelocity (P.localExtension t ht) ht (P.localExtension t ht).mem

omit [DecidableEq ι] in
private theorem bilinear_cast (g : RiemannianMetric (ι := ι) (M := M)) {p q : M} (h : p = q)
    (v : Tangent (Model (ι := ι)) p) :
    g.bilinear q (cast (congrArg (Tangent (Model (ι := ι))) h) v)
      (cast (congrArg (Tangent (Model (ι := ι))) h) v) = g.bilinear p v v := by
  subst q; rfl

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem pieceSpeed_velocity (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b t : ℝ} (P : SmoothPiece (ι := ι) γ a b) (ht : t ∈ Icc a b) :
    pieceSpeed g P t = Real.sqrt (g.bilinear (γ t) (pieceVelocity P ht) (pieceVelocity P ht)) := by
  classical
  rw [pieceSpeed,dif_pos ht,openSpeed,dif_pos (P.localExtension t ht).mem,pieceVelocity,localVelocity]
  rw [bilinear_cast g ((P.localExtension t ht).agrees ⟨ht,(P.localExtension t ht).mem⟩)]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44
The original curve's closed-piece coordinate derivative agrees with the actual
extension-independent tangent velocity, including the one-sided endpoints. -/
theorem pieceVelocity_coordinate {γ : ℝ → M} {a b t : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) (ht : t ∈ Icc a b)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : γ t ∈ e.source) :
    coordinateLinearEquiv he hp (pieceVelocity P ht) = derivWithin (e ∘ γ) (Icc a b) t := by
  let A := P.localExtension t ht
  have hpa : A.arc.toFun t ∈ e.source := (A.agrees ⟨ht,A.mem⟩).symm ▸ hp
  have H := chart_hasDeriv A.arc A.mem he hpa
  have HE : (e ∘ γ) =ᶠ[𝓝[Icc a b] t] (e ∘ A.arc.toFun) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hau
    exact congrArg e (A.agrees ⟨hu,hau⟩).symm
  have HD := (H.hasDerivWithinAt.congr_of_eventuallyEq_of_mem HE ht).derivWithin
    (uniqueDiffOn_Icc P.positive t ht)
  rw [pieceVelocity,localVelocity_coordinate _ _ _ he hp,HD]

/-- Math Workspace anchor: h-ada47ce6d358fe44
Exact coordinate speed formula sqrt(X'ᵀ G_x X') for the original curve,
with its true closed-piece derivative. -/
theorem pieceSpeed_chart_matrix (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b t : ℝ} (P : SmoothPiece (ι := ι) γ a b) (ht : t ∈ Icc a b)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : γ t ∈ e.source) :
    let V : ι → ℝ := fun i => derivWithin (e ∘ γ) (Icc a b) t i
    pieceSpeed g P t = Real.sqrt (V ⬝ᵥ (matrixOf (g.bilinear (γ t)) he hp) *ᵥ V) := by
  intro V
  rw [pieceSpeed_velocity g P ht,bilin_reading _ he hp]
  have H : RiemannianMetrics.column he hp (pieceVelocity P ht) = V := by
    funext i
    change coordinateLinearEquiv he hp (pieceVelocity P ht) i = _
    rw [pieceVelocity_coordinate P ht he hp]
  rw [H]

omit [DecidableEq ι] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M] in
/-- Actual smoothness on the closed piece implies ordinary continuity,
including where it meets another piece. -/
theorem piece_continuousOn {γ : ℝ → M} {a b : ℝ} (P : SmoothPiece (ι := ι) γ a b) :
    ContinuousOn γ (Icc a b) := by
  intro t ht
  let A := P.localExtension t ht
  have H := (A.arc.smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds A.mem)).continuousWithinAt
    (s := Icc a b)
  apply H.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hAu
  exact (A.agrees ⟨hu,hAu⟩).symm

/-- A witness of ordinary smoothness of the original total curve on an open
parameter interval containing t. The curve is only used on that interval. -/
abbrev InteriorWitness (γ : ℝ → M) (t : ℝ) :=
  { A : OpenCurve (ι := ι) (M := M) // t ∈ A.domain ∧ EqOn A.toFun γ A.domain }

omit [DecidableEq ι] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M] in
/-- Every interior point of a smooth piece has such a genuine open witness. -/
theorem interior_witness {γ : ℝ → M} {a b t : ℝ} (P : SmoothPiece (ι := ι) γ a b)
    (ht : t ∈ Ioo a b) : Nonempty (InteriorWitness (ι := ι) γ t) := by
  let A := P.localExtension t (Ioo_subset_Icc_self ht)
  let B : OpenCurve (ι := ι) (M := M) :=
    { left := max A.arc.left a
      right := min A.arc.right b
      toFun := A.arc.toFun
      smooth := A.arc.smooth.mono (fun _ h => ⟨lt_of_le_of_lt (le_max_left _ _) h.1,
        lt_of_lt_of_le h.2 (min_le_left _ _)⟩) }
  refine ⟨⟨B,⟨⟨max_lt A.mem.1 ht.1,lt_min A.mem.2 ht.2⟩,?_⟩⟩⟩
  intro u hu
  exact A.agrees
    ⟨⟨(lt_of_le_of_lt (le_max_right _ _) hu.1).le,(lt_of_lt_of_le hu.2 (min_le_right _ _)).le⟩,
      ⟨lt_of_le_of_lt (le_max_left _ _) hu.1,lt_of_lt_of_le hu.2 (min_le_left _ _)⟩⟩

/-- A partition-independent speed function, defined directly wherever the actual
curve has an open smooth germ. At exceptional parameters its value is irrelevant
to the interval integrals. -/
noncomputable def canonicalSpeed (g : RiemannianMetric (ι := ι) (M := M))
    (γ : ℝ → M) (t : ℝ) : ℝ := by
  classical
  exact if h : Nonempty (InteriorWitness (ι := ι) γ t) then
    openSpeed g (Classical.choice h).val t else 0

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem canonicalSpeed_eq_piece (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b t : ℝ} (P : SmoothPiece (ι := ι) γ a b) (ht : t ∈ Ioo a b) :
    canonicalSpeed g γ t = pieceSpeed g P t := by
  classical
  let h := interior_witness P ht
  let B := Classical.choice h
  let ht' := Ioo_subset_Icc_self ht
  let A := P.localExtension t ht'
  rw [canonicalSpeed,dif_pos h,pieceSpeed_eq g P ht' A A.mem]
  refine openSpeed_eq_within g P.positive ht' B.property.1 A.mem ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds B.property.1),
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hBu hAu
  exact (B.property.2 hBu).trans (A.agrees ⟨hu,hAu⟩).symm

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem canonicalSpeed_intervalIntegrable (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : SmoothPiece (ι := ι) γ a b) :
    IntervalIntegrable (canonicalSpeed g γ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le P.positive.le]
  have H : IntegrableOn (pieceSpeed g P) (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.positive.le).mp
      ((pieceSpeed_continuousOn g P).intervalIntegrable_of_Icc P.positive.le)
  exact H.congr_fun (fun _ ht => (canonicalSpeed_eq_piece g P ht).symm) measurableSet_Ioo

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem canonicalSpeed_integral_eq_piece (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : SmoothPiece (ι := ι) γ a b) :
    (∫ t in a..b, canonicalSpeed g γ t) = ∫ t in a..b, pieceSpeed g P t := by
  rw [intervalIntegral.integral_of_le P.positive.le,intervalIntegral.integral_of_le P.positive.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => canonicalSpeed_eq_piece g P ht)

/-- Ordered finite partitions by actual smooth pieces. The singleton constructor
is exactly the source's degenerate one-point parameter interval. -/
inductive Pieces (γ : ℝ → M) : ℝ → ℝ → Type _ where
  | singleton (a : ℝ) : Pieces γ a a
  | cons {a b c : ℝ} (head : SmoothPiece (ι := ι) γ a b) (tail : Pieces γ b c) : Pieces γ a c

omit [DecidableEq ι] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem Pieces.ordered {γ : ℝ → M} {a b : ℝ} (P : Pieces (ι := ι) γ a b) : a ≤ b := by
  induction P with
  | singleton => exact le_rfl
  | cons head tail ih => exact head.positive.le.trans ih

omit [DecidableEq ι] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem Pieces.continuousOn {γ : ℝ → M} {a b : ℝ} (P : Pieces (ι := ι) γ a b) :
    ContinuousOn γ (Icc a b) := by
  induction P with
  | singleton => simp [Icc_self]
  | cons head tail ih =>
    rw [← Icc_union_Icc_eq_Icc head.positive.le tail.ordered]
    exact (piece_continuousOn head).union_of_isClosed ih isClosed_Icc isClosed_Icc

/-- Math Workspace anchor: h-ada47ce6d358fe44
The length sum along the actual finite ordered sequence of closed smooth pieces. -/
noncomputable def lengthSum (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : Pieces (ι := ι) γ a b) : ℝ :=
  match P with
  | .singleton _ => 0
  | .cons (b := t) head tail => (∫ x in a..t, pieceSpeed g head x) + lengthSum g tail

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem lengthSum_canonical (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : Pieces (ι := ι) γ a b) :
    IntervalIntegrable (canonicalSpeed g γ) volume a b ∧
    lengthSum g P = ∫ x in a..b, canonicalSpeed g γ x := by
  induction P with
  | singleton a => simp [lengthSum]
  | @cons a t b head tail ih =>
    have H := canonicalSpeed_intervalIntegrable g head
    refine ⟨H.trans ih.1,?_⟩
    rw [lengthSum,ih.2,← canonicalSpeed_integral_eq_piece g head]
    exact intervalIntegral.integral_add_adjacent_intervals H ih.1

/-- Math Workspace anchor: h-ada47ce6d358fe44
All actual finite subdivisions and all choices of local smooth extensions give
exactly the same length. Internal junction velocities need not agree. -/
theorem lengthSum_independent (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P Q : Pieces (ι := ι) γ a b) :
    lengthSum g P = lengthSum g Q :=
  (lengthSum_canonical g P).2.trans (lengthSum_canonical g Q).2.symm

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem lengthSum_nonneg (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (P : Pieces (ι := ι) γ a b) :
    0 ≤ lengthSum g P := by
  induction P with
  | singleton => simp [lengthSum]
  | cons head tail ih =>
    rw [lengthSum]
    exact add_nonneg (intervalIntegral.integral_nonneg head.positive.le (fun t _ => pieceSpeed_nonneg g head t)) ih



omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
@[simp] theorem lengthSum_singleton (g : RiemannianMetric (ι := ι) (M := M))
    (γ : ℝ → M) (a : ℝ) : lengthSum g (Pieces.singleton (ι := ι) (γ := γ) a) = 0 := rfl

/-- The original time-coordinate basis vector is represented by an actual
unit-speed straight parameter curve. -/
def timeCurve (t : ℝ) : Curve ℝ t where
  domain := univ
  domain_open := isOpen_univ
  domain_interval := ordConnected_univ
  zero_mem := mem_univ _
  toFun s := t+s
  at_zero := by simp
  smooth := (contDiff_const.add contDiff_id).contMDiff.contMDiffOn

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44
When the original map extends globally smoothly, the genuine tangent velocity is
exactly its actual quotient-induced differential applied to the time basis. -/
theorem velocity_differential (A : OpenCurve (ι := ι) (M := M)) {t : ℝ} (ht : t ∈ A.domain)
    (hA : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ A.toFun) :
    tangentVelocity A ht = differential A.toFun hA (cls (timeCurve t)) := by
  rw [differential_on_class]
  apply (cls_eq_iff _ _ (chart_mem_maximalAtlas (A.toFun t)) (mem_chart_source _ _)).mpr
  rfl

/-- Math Workspace anchor: h-ada47ce6d358fe44
Every actual finite ordered subdivision is represented, with its own local
smoothness witness on each adjacent closed subinterval. -/
def Pieces.ofPoints {γ : ℝ → M} :
    (n : ℕ) → (ts : Fin (n+1) → ℝ) →
      (∀ i : Fin n, SmoothPiece (ι := ι) γ (ts i.castSucc) (ts i.succ)) →
      Pieces (ι := ι) γ (ts 0) (ts (Fin.last n))
  | 0,ts,_ => .singleton (ts 0)
  | n+1,ts,H => .cons (H 0) (Pieces.ofPoints n (fun i => ts i.succ) (fun i => H i.succ))

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-ada47ce6d358fe44
Under the literal finite-point indexing of the book, the recursive length is
exactly its sum over all successive subintervals. -/
theorem lengthSum_ofPoints (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} (n : ℕ) (ts : Fin (n+1) → ℝ)
    (H : ∀ i : Fin n, SmoothPiece (ι := ι) γ (ts i.castSucc) (ts i.succ)) :
    lengthSum g (Pieces.ofPoints n ts H) =
      ∑ i : Fin n, ∫ t in ts i.castSucc..ts i.succ, pieceSpeed g (H i) t := by
  induction n with
  | zero => simp [Pieces.ofPoints]
  | succ n ih =>
    rw [Pieces.ofPoints,lengthSum,Fin.sum_univ_succ]
    exact congrArg (fun z => (∫ t in ts 0..ts (Fin.succ 0), pieceSpeed g (H 0) t) + z)
      (ih (fun i => ts i.succ) (fun i => H i.succ))

/-- The original curve is piecewise smooth precisely when it has such a finite
sequence of smoothly extendible actual closed pieces. -/
def PiecewiseSmooth (γ : ℝ → M) (a b : ℝ) : Prop := Nonempty (Pieces (ι := ι) γ a b)

/-- The source's length on the actual piecewise smooth curve, without selecting
a preferred subdivision in its mathematical meaning. -/
noncomputable def curveLength (g : RiemannianMetric (ι := ι) (M := M))
    (γ : ℝ → M) {a b : ℝ} (h : PiecewiseSmooth (ι := ι) γ a b) : ℝ :=
  lengthSum g (Classical.choice h)

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem curveLength_eq_sum (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b : ℝ} (h : PiecewiseSmooth (ι := ι) γ a b) (P : Pieces (ι := ι) γ a b) :
    curveLength g γ h = lengthSum g P :=
  lengthSum_independent g (Classical.choice h) P

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem curveLength_singleton (g : RiemannianMetric (ι := ι) (M := M))
    (γ : ℝ → M) (a : ℝ) (h : PiecewiseSmooth (ι := ι) γ a a) : curveLength g γ h = 0 :=
  (curveLength_eq_sum g h (.singleton a)).trans (lengthSum_singleton g γ a)

section Euclidean

noncomputable def flatChart : OpenPartialHomeomorph (Model (ι := ι)) (Model (ι := ι)) :=
  OpenPartialHomeomorph.refl _

omit [DecidableEq ι] in
theorem flatChart_mem : flatChart (ι := ι) ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ (Model (ι := ι)) :=
  chart_mem_maximalAtlas (0 : Model (ι := ι))

omit [Fintype ι] [DecidableEq ι] in
theorem flatChart_source (p : Model (ι := ι)) : p ∈ (flatChart (ι := ι)).source := mem_univ _

noncomputable def flatField : BilinField (ι := ι) (M := Model (ι := ι)) :=
  fun p => Matrix.toBilin (coordBasis flatChart_mem (flatChart_source p)) 1

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem flat_matrix (p : Model (ι := ι)) :
    matrixOf (flatField p) flatChart_mem (flatChart_source p) = 1 := by
  simp [flatField,matrixOf,LinearMap.BilinForm.toMatrix_toBilin]

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem flat_smooth : SmoothBilinField (flatField (ι := ι)) := by
  intro e he
  apply (smooth_chart_iff _ he).mpr
  intro i j
  have HF : ContDiffOn ℝ ∞ e.symm e.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas he)
  have HD := HF.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have HJ (a b : ι) : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ e.symm x (EuclideanSpace.basisFun ι ℝ b) a) e.target := by
    let pr : Model (ι := ι) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) a
    exact pr.contDiff.comp_contDiffOn (HD.clm_apply contDiffOn_const)
  let J : Model (ι := ι) → Matrix ι ι ℝ :=
    fun x => Matrix.of fun a b => fderiv ℝ e.symm x (EuclideanSpace.basisFun ι ℝ b) a
  have HS : ContDiffOn ℝ ∞ (fun x => ((J x)ᵀ * J x) i j) e.target := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,J,Matrix.of_apply]
    exact ContDiffOn.sum (fun a _ => (HJ a i).mul (HJ a j))
  apply HS.congr
  intro x hx
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hx
  have Hx : e p = x := e.right_inv hx
  have H := chartCoeff_at flatField he hp i j
  rw [Hx,matrix_change _ flatChart_mem (flatChart_source p) he hp,flat_matrix,Matrix.mul_one] at H
  have HJ' : (Matrix.of (jacobian flatChart e p) : Matrix ι ι ℝ) = J x := by
    ext a b
    simp only [Matrix.of_apply,J,jacobian,Hx]
    rfl
  rw [HJ'] at H
  exact H

/-- Math Workspace anchor: h-ada47ce6d358fe44
The genuine Euclidean metric on the actual quotient tangent spaces in every
finite dimension, smooth in all legal charts. -/
noncomputable def flatMetric : RiemannianMetric (ι := ι) (M := Model (ι := ι)) where
  bilinear := flatField
  symmetric p := ((posDef_iff _ flatChart_mem (flatChart_source p)).mpr
    (by rw [flat_matrix]; exact Matrix.PosDef.one)).1
  positive p := ((posDef_iff _ flatChart_mem (flatChart_source p)).mpr
    (by rw [flat_matrix]; exact Matrix.PosDef.one)).2
  smooth := flat_smooth

/-- Math Workspace anchor: h-ada47ce6d358fe44 -/
theorem flat_reading_norm_sq (p : Model (ι := ι)) (v : Tangent (Model (ι := ι)) p) :
    flatField p v v = ‖coordinateLinearEquiv flatChart_mem (flatChart_source p) v‖^2 := by
  rw [bilin_reading _ flatChart_mem (flatChart_source p),flat_matrix,Matrix.one_mulVec,
    EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct,column,pow_two]

/-- Math Workspace anchor: h-ada47ce6d358fe44
The actual Euclidean speed is the usual norm of the derivative, without any
nonzero-speed or regular-curve hypothesis. -/
theorem flat_openSpeed (A : OpenCurve (ι := ι) (M := Model (ι := ι))) {t : ℝ} (ht : t ∈ A.domain) :
    openSpeed flatMetric A t = ‖deriv A.toFun t‖ := by
  classical
  rw [openSpeed,dif_pos ht]
  change Real.sqrt (flatField _ (tangentVelocity A ht) (tangentVelocity A ht)) = _
  rw [flat_reading_norm_sq,tangentVelocity_coordinate A ht flatChart_mem (flatChart_source _)]
  change Real.sqrt (‖deriv A.toFun t‖^2) = _
  exact Real.sqrt_sq (norm_nonneg _)

/-- Math Workspace anchor: h-ada47ce6d358fe44
The source definition reduces on every Euclidean smooth closed piece to the
integral of its ordinary (one-sided at endpoints) derivative norm. -/
theorem flat_piece_length {γ : ℝ → Model (ι := ι)} {a b : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) :
    (∫ t in a..b, pieceSpeed flatMetric P t) = ∫ t in a..b, ‖derivWithin γ (Icc a b) t‖ := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le P.positive.le]
  intro t ht
  let A := P.localExtension t ht
  have H := chart_hasDeriv A.arc A.mem flatChart_mem (flatChart_source _)
  change HasDerivAt A.arc.toFun (deriv A.arc.toFun t) t at H
  have HE : γ =ᶠ[𝓝[Icc a b] t] A.arc.toFun := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hau
    exact (A.agrees ⟨hu,hau⟩).symm
  have HD := (H.hasDerivWithinAt.congr_of_eventuallyEq_of_mem HE ht).derivWithin
    (uniqueDiffOn_Icc P.positive t ht)
  rw [pieceSpeed_eq flatMetric P ht A A.mem,flat_openSpeed A.arc A.mem]
  change ‖deriv A.arc.toFun t‖ = ‖derivWithin γ (Icc a b) t‖
  rw [HD]

end Euclidean

end MathLibrary.DifferentialGeometry.PiecewiseLength
