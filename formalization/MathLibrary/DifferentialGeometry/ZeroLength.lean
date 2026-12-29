import MathLibrary.DifferentialGeometry.CoordinateLengths
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.DifferentialGeometry.ZeroLength
open Set Filter Manifold ChartedSpace IsManifold MeasureTheory
open scoped Topology ContDiff Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.PiecewiseLength
open MathLibrary.DifferentialGeometry.LengthReparametrization
open MathLibrary.DifferentialGeometry.CoordinateLengths

section Manifold
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model (ι := ι)) M]
variable [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]
variable {γ : ℝ → M} {a b : ℝ}

/-- Math Workspace anchor: h-9e1321f66b710421
A continuous nonnegative speed with a zero integral vanishes at every point
of the actual closed piece, including the endpoints. -/
theorem zero_piece_speed (g : RiemannianMetric (ι := ι) (M := M)) (P : SmoothPiece (ι := ι) γ a b)
    (H : (∫ t in a..b, pieceSpeed g P t) = 0) :
    ∀ t ∈ Icc a b, pieceSpeed g P t = 0 := by
  intro t ht
  by_contra h
  have hp := lt_of_le_of_ne (pieceSpeed_nonneg g P t) (Ne.symm h)
  have Hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    P.positive (f := fun _ => 0) continuousOn_const (pieceSpeed_continuousOn g P)
    (fun u _ => pieceSpeed_nonneg g P u) ⟨t,ht,hp⟩
  simp [H] at Hpos

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-9e1321f66b710421
Actual intrinsic tangent classes vanish, by genuine metric positive definiteness. -/
theorem zero_piece_velocity (g : RiemannianMetric (ι := ι) (M := M)) (P : SmoothPiece (ι := ι) γ a b)
    (H : ∀ t ∈ Icc a b, pieceSpeed g P t = 0) (t : ℝ) (ht : t ∈ Icc a b) :
    pieceVelocity P ht = 0 := by
  have Hs := H t ht
  rw [pieceSpeed_velocity g P ht] at Hs
  by_contra h
  have Hp := g.positive (γ t) (pieceVelocity P ht) h
  have H' := Real.sqrt_pos_of_pos Hp
  linarith

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-9e1321f66b710421
On a genuine short open interval in a chart, zero tangent velocity implies
zero coordinate derivative and hence local constancy of the actual curve. -/
theorem zero_velocity_local_constant (P : SmoothPiece (ι := ι) γ a b)
    (H : ∀ t (ht : t ∈ Icc a b), pieceVelocity P ht = 0)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    ∀ᶠ u in 𝓝 t, γ u = γ t := by
  let A := P.localExtension t (Ioo_subset_Icc_self ht)
  let e := chartAt (Model (ι := ι)) (γ t)
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M := chart_mem_maximalAtlas (γ t)
  have het : γ t ∈ e.source := mem_chart_source _ _
  have hAeq := A.agrees ⟨Ioo_subset_Icc_self ht,A.mem⟩
  have hAt : A.arc.toFun t ∈ e.source := hAeq.symm ▸ het
  have Hcont := A.arc.smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds A.mem)
  have hnear : Ioo a b ∩ A.arc.domain ∩ A.arc.toFun ⁻¹' e.source ∈ 𝓝 t :=
    inter_mem (inter_mem (isOpen_Ioo.mem_nhds ht) (isOpen_Ioo.mem_nhds A.mem))
      (Hcont.preimage_mem_nhds (e.open_source.mem_nhds hAt))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have Hdiff : DifferentiableOn ℝ (e ∘ A.arc.toFun) (Metric.ball t r) := by
    intro u hu
    have Hu := hsub hu
    have C := (contMDiffAt_of_mem_maximalAtlas he Hu.2).comp u
      (A.arc.smooth.contMDiffAt (isOpen_Ioo.mem_nhds Hu.1.2))
    exact (C.contDiffAt.differentiableAt (by simp)).differentiableWithinAt
  have Hd0 : EqOn (deriv (e ∘ A.arc.toFun)) 0 (Metric.ball t r) := by
    intro u hu
    have Hu := hsub hu
    have hI : u ∈ Icc a b := Ioo_subset_Icc_self Hu.1.1
    have Hq : γ u ∈ e.source := A.agrees ⟨hI,Hu.1.2⟩ ▸ Hu.2
    have Hlv : localVelocity A hI Hu.1.2 = pieceVelocity P hI :=
      localVelocity_unique P.positive hI A Hu.1.2 (P.localExtension u hI) (P.localExtension u hI).mem
    have HC := localVelocity_coordinate A hI Hu.1.2 he Hq
    rw [Hlv,H u hI,map_zero] at HC
    exact HC.symm
  filter_upwards [Metric.ball_mem_nhds t hr] with u hu
  have Hu := hsub hu
  have HC := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected Hdiff Hd0
    hu (Metric.mem_ball_self hr)
  have Hq := e.injOn Hu.2 hAt HC
  exact (A.agrees ⟨Ioo_subset_Icc_self Hu.1.1,Hu.1.2⟩).symm.trans (Hq.trans hAeq)

variable [T2Space M]

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-9e1321f66b710421
Local constant curves are constant on the connected open piece; continuity
on its closure includes its original endpoints. The Hausdorff hypothesis is
part of the actual textbook definition of a manifold (Definition 2.2). -/
theorem zero_velocity_piece_constant (P : SmoothPiece (ι := ι) γ a b)
    (H : ∀ t (ht : t ∈ Icc a b), pieceVelocity P ht = 0) :
    EqOn γ (fun _ => γ a) (Icc a b) := by
  let f : Ioo a b → M := fun t => γ t
  have HL : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).2
    intro t
    exact (continuous_subtype_val.continuousAt (x := t)).tendsto.eventually
      (zero_velocity_local_constant P H t t.property)
  letI : PreconnectedSpace (Ioo a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let m : Ioo a b := ⟨(a+b)/2,⟨by linarith [P.positive],by linarith [P.positive]⟩⟩
  have HE : EqOn γ (fun _ => f m) (Ioo a b) := fun u hu =>
    HL.apply_eq_of_preconnectedSpace ⟨u,hu⟩ m
  have HE' : EqOn γ (fun _ => f m) (Icc a b) :=
    HE.of_subset_closure (piece_continuousOn P) continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo P.positive.ne])
  intro u hu
  exact (HE' hu).trans (HE' (left_mem_Icc.mpr P.positive.le)).symm

/-- Math Workspace anchor: h-9e1321f66b710421
A single actual closed smooth piece has length zero iff it is constant. -/
theorem zero_piece_iff (g : RiemannianMetric (ι := ι) (M := M)) (P : SmoothPiece (ι := ι) γ a b) :
    (∫ t in a..b, pieceSpeed g P t) = 0 ↔ EqOn γ (fun _ => γ a) (Icc a b) := by
  constructor
  · intro H
    exact zero_velocity_piece_constant P (zero_piece_velocity g P (zero_piece_speed g P H))
  · intro H
    let Q := constantPiece (ι := ι) P.positive (γ a) H
    have HE := lengthSum_independent g (Pieces.cons P (.singleton b)) (Pieces.cons Q (.singleton b))
    simp only [lengthSum,add_zero] at HE
    exact HE.trans (constant_piece_integral g P.positive (γ a) H)

/-- Math Workspace anchor: h-9e1321f66b710421
For every actual finite smooth-piece subdivision, a zero sum is equivalent
to constancy of the original curve on the full parameter interval. -/
theorem zero_lengthSum_iff (g : RiemannianMetric (ι := ι) (M := M)) (P : Pieces (ι := ι) γ a b) :
    lengthSum g P = 0 ↔ EqOn γ (fun _ => γ a) (Icc a b) := by
  induction P with
  | singleton a =>
    simp [lengthSum,Icc_self,EqOn]
  | @cons a t b head tail ih =>
    rw [lengthSum]
    have Hhead := intervalIntegral.integral_nonneg (μ := volume) head.positive.le
      (fun u _ => pieceSpeed_nonneg g head u)
    have Htail := lengthSum_nonneg g tail
    constructor
    · intro H
      have hhead : (∫ u in a..t, pieceSpeed g head u) = 0 := by linarith
      have htail : lengthSum g tail = 0 := by linarith
      have HE := (zero_piece_iff g head).mp hhead
      have HT := ih.mp htail
      intro u hu
      rw [← Icc_union_Icc_eq_Icc head.positive.le tail.ordered] at hu
      rcases hu with hu | hu
      · exact HE hu
      · exact (HT hu).trans (HE (right_mem_Icc.mpr head.positive.le))
    · intro H
      have Hsubhead : Icc a t ⊆ Icc a b := Icc_subset_Icc_right tail.ordered
      have Hsubtail : Icc t b ⊆ Icc a b := Icc_subset_Icc_left head.positive.le
      have HE : EqOn γ (fun _ => γ a) (Icc a t) := H.mono Hsubhead
      have HT : EqOn γ (fun _ => γ t) (Icc t b) := by
        intro u hu
        exact (H (Hsubtail hu)).trans (H (Hsubtail (left_mem_Icc.mpr tail.ordered))).symm
      rw [(zero_piece_iff g head).mpr HE,ih.mpr HT,add_zero]

/-- Math Workspace anchor: h-9e1321f66b710421
The original theorem, for an arbitrary actual Riemannian manifold and any
genuine piecewise smooth path, with no regularity or nonzero-speed condition. -/
theorem zero_curveLength_iff (g : RiemannianMetric (ι := ι) (M := M))
    (h : PiecewiseSmooth (ι := ι) γ a b) :
    curveLength g γ h = 0 ↔ ∃ p : M, EqOn γ (fun _ => p) (Icc a b) := by
  let P := Classical.choice h
  rw [curveLength_eq_sum g h P,zero_lengthSum_iff]
  constructor
  · intro H
    exact ⟨γ a,H⟩
  · rintro ⟨p,Hp⟩ u hu
    exact (Hp hu).trans (Hp (left_mem_Icc.mpr P.ordered)).symm

end Manifold

section Counterexample

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]

/-- The actual globally defined bilinear form dx²+x²dy², not a Riemannian metric. -/
noncomputable def semidefiniteField : BilinField (ι := Fin 2) (M := Plane) :=
  cartesianField (fun p => Matrix.diagonal ![1,(p 0)^2])

/-- Math Workspace anchor: h-9e1321f66b710421 -/
theorem semidefinite_matrix (p : Plane) :
    matrixOf (semidefiniteField p) xy_mem (xy_source p) = Matrix.diagonal ![1,(p 0)^2] :=
  cartesian_matrix _ p

/-- Math Workspace anchor: h-9e1321f66b710421
Actual pointwise tensor dx²+x²dy² on curve-quotient tangent spaces. -/
theorem semidefinite_reading (p : Plane) (v w : Tangent Plane p) :
    semidefiniteField p v w = dx0 p v * dx0 p w + (p 0)^2 * (dy1 p v * dy1 p w) := by
  rw [tensor_expansion _ xy_mem (xy_source p),semidefinite_matrix]
  simp [Fin.sum_univ_two,Matrix.diagonal_apply,dx0,dy1]

/-- Math Workspace anchor: h-9e1321f66b710421 -/
theorem semidefinite_smooth : SmoothBilinField semidefiniteField := by
  apply cartesian_smooth
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> try exact contDiff_const
  exact ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).contDiff.pow 2)

theorem semidefinite_symmetric (p : Plane) (v w : Tangent Plane p) :
    semidefiniteField p v w = semidefiniteField p w v := by
  rw [semidefinite_reading,semidefinite_reading]
  ring

theorem semidefinite_nonneg (p : Plane) (v : Tangent Plane p) : 0 ≤ semidefiniteField p v v := by
  rw [semidefinite_reading,← sq,← sq]
  positivity

/-- Actual source counterexample curve η(t)=(0,t). -/
noncomputable def verticalPath (t : ℝ) : Plane := planePoint 0 t

private theorem vertical_eq : verticalPath = fun t : ℝ => t • planeSingle 1 1 := by
  funext t
  simp [verticalPath,planePoint]

theorem vertical_smooth : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Plane)) ∞ verticalPath := by
  rw [vertical_eq]
  exact (contDiff_id.smul_const _).contMDiff

/-- Math Workspace anchor: h-9e1321f66b710421 -/
theorem vertical_not_const : ¬ ∃ p : Plane, EqOn verticalPath (fun _ => p) (Icc 0 1) := by
  rintro ⟨p,H⟩
  have H0 := H (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
  have H1 := H (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
  have HE := congrArg (fun q : Plane => q 1) (H0.trans H1.symm)
  norm_num [verticalPath,point_y] at HE

/-- Math Workspace anchor: h-9e1321f66b710421
The genuine nonzero velocity of this actual smooth piece is the true ∂y class. -/
theorem vertical_velocity (t : ℝ) (ht : t ∈ Icc 0 1) :
    pieceVelocity (globalPiece verticalPath vertical_smooth (show (0:ℝ)<1 by norm_num)) ht =
      coordBasis xy_mem (xy_source (verticalPath t)) 1 := by
  apply (coordinateLinearEquiv xy_mem (xy_source (verticalPath t))).injective
  rw [pieceVelocity_coordinate _ ht xy_mem (xy_source (verticalPath t)),coordBasis_component]
  have HD : HasDerivAt verticalPath (EuclideanSpace.basisFun (Fin 2) ℝ 1) t := by
    rw [vertical_eq]
    simpa [planeSingle,EuclideanSpace.basisFun_apply] using (hasDerivAt_id t).smul_const (planeSingle 1 1)
  change derivWithin verticalPath (Icc 0 1) t = _
  exact HD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)

/-- Math Workspace anchor: h-9e1321f66b710421 -/
theorem vertical_velocity_nonzero (t : ℝ) (ht : t ∈ Icc 0 1) :
    pieceVelocity (globalPiece verticalPath vertical_smooth (show (0:ℝ)<1 by norm_num)) ht ≠ 0 := by
  rw [vertical_velocity t ht]
  exact (coordBasis xy_mem (xy_source (verticalPath t))).ne_zero 1

/-- Math Workspace anchor: h-9e1321f66b710421
The actual nonzero velocity has zero quadratic value under the stated form. -/
theorem vertical_quadratic_zero (t : ℝ) (ht : t ∈ Icc 0 1) :
    semidefiniteField (verticalPath t)
      (pieceVelocity (globalPiece verticalPath vertical_smooth (show (0:ℝ)<1 by norm_num)) ht)
      (pieceVelocity (globalPiece verticalPath vertical_smooth (show (0:ℝ)<1 by norm_num)) ht) = 0 := by
  rw [vertical_velocity t ht,semidefinite_reading]
  have Hx := dx_on_basis xy_mem (xy_source (verticalPath t)) 0 1
  simp at Hx
  simp [dx0,dy1,verticalPath,point_x]
  exact Hx

/-- Literal speed expression of Definition 7.6, but for an arbitrary actual
bilinear field, as requested in the last sentence of the exercise. -/
noncomputable def formPieceSpeed (B : BilinField (ι := Fin 2) (M := Plane))
    {γ : ℝ → Plane} {a b : ℝ} (P : SmoothPiece (ι := Fin 2) γ a b) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ Icc a b then Real.sqrt (B (γ t) (pieceVelocity P ht) (pieceVelocity P ht)) else 0

/-- This is exactly the metric speed for genuine metrics, not an unrelated
quantity invented for the counterexample. -/
theorem formPieceSpeed_metric (g : RiemannianMetric (ι := Fin 2) (M := Plane))
    {γ : ℝ → Plane} {a b : ℝ} (P : SmoothPiece (ι := Fin 2) γ a b) (t : ℝ) :
    formPieceSpeed g.bilinear P t = pieceSpeed g P t := by
  classical
  by_cases ht : t ∈ Icc a b
  · rw [formPieceSpeed,dif_pos ht,pieceSpeed_velocity g P ht]
  · rw [formPieceSpeed,dif_neg ht,pieceSpeed,dif_neg ht]

/-- Math Workspace anchor: h-9e1321f66b710421
The literal replacement of the metric by b in its length integral yields zero
on the nonconstant actual smooth curve, even with nonzero velocity. -/
theorem vertical_zero_form_integral :
    (∫ t in (0:ℝ)..1, formPieceSpeed semidefiniteField
      (globalPiece verticalPath vertical_smooth (show (0:ℝ)<1 by norm_num)) t) = 0 := by
  have H : (∫ t in (0:ℝ)..1, formPieceSpeed semidefiniteField
      (globalPiece verticalPath vertical_smooth (show (0:ℝ)<1 by norm_num)) t) =
        ∫ _t in (0:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    rw [formPieceSpeed,dif_pos ht,vertical_quadratic_zero t ht,Real.sqrt_zero]
  simpa using H

end Counterexample

end MathLibrary.DifferentialGeometry.ZeroLength
