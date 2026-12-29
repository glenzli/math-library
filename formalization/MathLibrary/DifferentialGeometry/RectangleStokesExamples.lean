import MathLibrary.DifferentialGeometry.RectangleGreenStokes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact source computations, boundary counterexample and additivity
for actual curve-quotient planar line and area integrals. -/
namespace MathLibrary.DifferentialGeometry.RectangleStokesExamples
open Set Filter Manifold ChartedSpace IsManifold MeasureTheory
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.AlternatingForms
open MathLibrary.DifferentialGeometry.ExteriorDerivative
open MathLibrary.DifferentialGeometry.RectangleGreenStokes

private theorem affine_integral (m k u v : ℝ) :
    (∫ x in u..v, m*x+k) = m*((v^2-u^2)/2)+k*(v-u) := by
  have Hf : IntervalIntegrable (fun x : ℝ => m*x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have Hg : IntervalIntegrable (fun _ : ℝ => k) volume u v :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add Hf Hg,intervalIntegral.integral_const_mul,
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem quadratic_integral (a b c u v : ℝ) :
    (∫ x in u..v, a*x^2+b*x+c) =
      a*((v^3-u^3)/3) + b*((v^2-u^2)/2) + c*(v-u) := by
  have HA : IntervalIntegrable (fun x : ℝ => a*x^2) volume u v :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have HB : IntervalIntegrable (fun x : ℝ => b*x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have HC : IntervalIntegrable (fun _ : ℝ => c) volume u v :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (HA.add HB) HC,intervalIntegral.integral_add HA HB,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
  ring

private theorem sliceX {F : Plane → ℝ} {a b c d y : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hy : y ∈ Icc c d) :
    ContinuousOn (fun x => F (planePoint x y)) (Icc a b) :=
  hF.comp (planePoint_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ hx => rect_point hx hy)

private theorem sliceY {F : Plane → ℝ} {a b c d x : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hx : x ∈ Icc a b) :
    ContinuousOn (fun y => F (planePoint x y)) (Icc c d) :=
  hF.comp (planePoint_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ hy => rect_point hx hy)

private theorem adjacent_on_Icc {f : ℝ → ℝ} {a s b : ℝ}
    (H : ContinuousOn f (Icc a b)) (ha : a ≤ s) (hb : s ≤ b) :
    (∫ x in a..s, f x) + (∫ x in s..b, f x) = ∫ x in a..b, f x :=
  intervalIntegral.integral_add_adjacent_intervals
    ((H.mono (Icc_subset_Icc_right hb)).intervalIntegrable_of_Icc ha)
    ((H.mono (Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc hb)

/-- Math Workspace anchor: h-932fea209a6e6dde
Actual vertical cut: shared vertical edge cancels, exterior horizontal
edges concatenate; only continuous coefficients on the closed rectangle. -/
theorem boundary_vertical_cut {P Q : Plane → ℝ} {a s b c d : ℝ}
    (has : a < s) (hsb : s < b) (hcd : c < d)
    (hP : ContinuousOn P (rect a b c d)) :
    boundaryIntegral P Q a s c d + boundaryIntegral P Q s b c d =
      boundaryIntegral P Q a b c d := by
  have Hc := adjacent_on_Icc (sliceX hP (left_mem_Icc.mpr hcd.le)) has.le hsb.le
  have Hd := adjacent_on_Icc (sliceX hP (right_mem_Icc.mpr hcd.le)) has.le hsb.le
  simp only [boundary_four_edges]
  simp_rw [intervalIntegral.integral_symm a s,intervalIntegral.integral_symm s b,
    intervalIntegral.integral_symm a b,intervalIntegral.integral_symm c d]
  linarith [Hc,Hd]

/-- Math Workspace anchor: h-932fea209a6e6dde
Actual horizontal cut, with all shared boundary signs accounted for. -/
theorem boundary_horizontal_cut {P Q : Plane → ℝ} {a b c t d : ℝ}
    (hab : a < b) (hct : c < t) (htd : t < d)
    (hQ : ContinuousOn Q (rect a b c d)) :
    boundaryIntegral P Q a b c t + boundaryIntegral P Q a b t d =
      boundaryIntegral P Q a b c d := by
  have Ha := adjacent_on_Icc (sliceY hQ (left_mem_Icc.mpr hab.le)) hct.le htd.le
  have Hb := adjacent_on_Icc (sliceY hQ (right_mem_Icc.mpr hab.le)) hct.le htd.le
  simp only [boundary_four_edges]
  simp_rw [intervalIntegral.integral_symm a b,intervalIntegral.integral_symm c t,
    intervalIntegral.integral_symm t d,intervalIntegral.integral_symm c d]
  linarith [Ha,Hb]

private theorem area_integrable {F : Plane → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (rect a b c d)) :
    IntegrableOn (fun z : ℝ×ℝ => F (planePoint z.1 z.2))
      (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
  have HC : ContinuousOn (fun z : ℝ×ℝ => F (planePoint z.1 z.2)) (Icc a b ×ˢ Icc c d) :=
    hF.comp planePoint_continuous.continuousOn (fun z hz => rect_point hz.1 hz.2)
  exact HC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem outerX_integrable {F : Plane → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun x => ∫ y in c..d, F (planePoint x y)) volume a b := by
  have HI := area_integrable hF
  rw [IntegrableOn,← Measure.prod_restrict] at HI
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  simpa only [IntegrableOn,intervalIntegral.integral_of_le hcd,← integral_Icc_eq_integral_Ioc]
    using HI.integral_prod_left

private theorem outerY_integrable {F : Plane → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun y => ∫ x in a..b, F (planePoint x y)) volume c d := by
  have HI := area_integrable hF
  rw [IntegrableOn,← Measure.prod_restrict] at HI
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
  simpa only [IntegrableOn,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    using HI.integral_prod_right

/-- Math Workspace anchor: h-932fea209a6e6dde -/
theorem area_vertical_cut {F : Plane → ℝ} {a s b c d : ℝ}
    (has : a < s) (hsb : s < b) (hcd : c < d)
    (HF : ContinuousOn F (rect a b c d)) :
    areaIntegral F a s c d + areaIntegral F s b c d = areaIntegral F a b c d := by
  have HL : ContinuousOn F (rect a s c d) :=
    HF.mono (fun _ h => ⟨Icc_subset_Icc_right hsb.le h.1,h.2⟩)
  have HR : ContinuousOn F (rect s b c d) :=
    HF.mono (fun _ h => ⟨Icc_subset_Icc_left has.le h.1,h.2⟩)
  rw [area_xy HL has hcd,area_xy HR hsb hcd,area_xy HF (has.trans hsb) hcd]
  exact intervalIntegral.integral_add_adjacent_intervals
    (outerX_integrable HL has.le hcd.le) (outerX_integrable HR hsb.le hcd.le)

/-- Math Workspace anchor: h-932fea209a6e6dde -/
theorem area_horizontal_cut {F : Plane → ℝ} {a b c t d : ℝ}
    (hab : a < b) (hct : c < t) (htd : t < d)
    (HF : ContinuousOn F (rect a b c d)) :
    areaIntegral F a b c t + areaIntegral F a b t d = areaIntegral F a b c d := by
  have HB : ContinuousOn F (rect a b c t) :=
    HF.mono (fun _ h => ⟨h.1,Icc_subset_Icc_right htd.le h.2⟩)
  have HT : ContinuousOn F (rect a b t d) :=
    HF.mono (fun _ h => ⟨h.1,Icc_subset_Icc_left hct.le h.2⟩)
  rw [area_yx HB hab hct,area_yx HT hab htd,area_yx HF hab (hct.trans htd)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (outerY_integrable HB hab.le hct.le) (outerY_integrable HT hab.le htd.le)

-- The genuine discontinuous boundary modification of the source.

noncomputable def badQ (p : Plane) : ℝ := if p 0 = 1 then 6*p 1*(1-p 1) else 0

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_interior_zero {p : Plane} (hp : p ∈ rectInterior 0 1 0 1) :
    badQ p = 0 := by
  unfold badQ
  rw [if_neg (ne_of_lt hp.1.2)]

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_interior_smooth : ContDiffOn ℝ ∞ badQ (rectInterior 0 1 0 1) :=
  contDiffOn_const.congr (fun _ hp => badQ_interior_zero hp)

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_interior_derivative {p : Plane} (hp : p ∈ rectInterior 0 1 0 1) :
    fderiv ℝ badQ p = 0 := by
  have HE : badQ =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [(rectInterior_open 0 1 0 1).mem_nhds hp] with q hq
    exact badQ_interior_zero hq
  rw [HE.fderiv_eq]
  simp

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem rect_closed (a b c d : ℝ) : IsClosed (rect a b c d) :=
  (isClosed_Icc.preimage (modelCoord (n:=2) 0).continuous).inter
    (isClosed_Icc.preimage (modelCoord (n:=2) 1).continuous)

private theorem badQ_frontier_eq {p : Plane} (hp : p ∈ frontier (rect 0 1 0 1)) :
    badQ p = 6*p 0*p 1*(1-p 1) := by
  have H : p ∈ rect 0 1 0 1 ∧ p ∉ rectInterior 0 1 0 1 := by
    simpa only [frontier,(rect_closed 0 1 0 1).closure_eq,← rectInterior_eq_interior,mem_diff] using hp
  have hp0 := H.1.1
  have hp1 := H.1.2
  have Hnot : ¬(p 0 ∈ Ioo (0:ℝ) 1 ∧ p 1 ∈ Ioo (0:ℝ) 1) := H.2
  -- On the right edge x=1 it agrees with the polynomial; on each other
  -- edge either x=0 or y is an endpoint, so both functions vanish.
  by_cases hx : p 0 = 1
  · simp [badQ,hx]
  · rw [badQ,if_neg hx]
    have h : p 0 = 0 ∨ p 1 = 0 ∨ p 1 = 1 := by
      by_contra! hn
      exact Hnot ⟨⟨lt_of_le_of_ne hp0.1 hn.1.symm,lt_of_le_of_ne hp0.2 hx⟩,
        ⟨lt_of_le_of_ne hp1.1 hn.2.1.symm,lt_of_le_of_ne hp1.2 hn.2.2⟩⟩
    rcases h with h | h | h <;> simp [h]

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_boundary_continuous : ContinuousOn badQ (frontier (rect 0 1 0 1)) := by
  have HH : Continuous (fun p : Plane => 6*p 0*p 1*(1-p 1)) :=
    ((continuous_const.mul (modelCoord 0).continuous).mul (modelCoord 1).continuous).mul
      (continuous_const.sub (modelCoord 1).continuous)
  exact HH.continuousOn.congr (fun _ hp => badQ_frontier_eq hp)

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_boundary_reading : badQ (planePoint 1 (1/2)) = 3/2 := by
  norm_num [badQ,planePoint_x,planePoint_y]

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_not_continuous : ¬ ContinuousOn badQ (rect 0 1 0 1) := by
  intro H
  have HC := sliceX H (y:=1/2) (by norm_num)
  have HE : EqOn (fun x => badQ (planePoint x (1/2))) (fun _ => 0) (Ioo (0:ℝ) 1) := by
    intro x hx
    exact badQ_interior_zero (interior_point hx (by norm_num))
  have Hfull := HE.of_subset_closure HC continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)])
  have HH := Hfull (show (1:ℝ) ∈ Icc 0 1 from by norm_num)
  simp only [badQ_boundary_reading] at HH
  norm_num at HH

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_right_edge :
    edgeIntegral (fun _ => 0) badQ (planePoint 1 0) (planePoint 1 1) = 1 := by
  rw [edgeIntegral_vertical]
  have HE : (fun y => badQ (planePoint 1 y)) = fun y : ℝ => (-6)*y^2+6*y+0 := by
    funext y
    simp [badQ,planePoint_x,planePoint_y]
    ring
  rw [HE,quadratic_integral]
  norm_num

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_boundary_integral : boundaryIntegral (fun _ => 0) badQ 0 1 0 1 = 1 := by
  rw [boundaryIntegral,edgeIntegral_horizontal,badQ_right_edge,edgeIntegral_horizontal,edgeIntegral_vertical]
  simp [badQ,planePoint_x]

/-- Math Workspace anchor: h-c2533cc139b58e8e -/
theorem badQ_area_integral : areaIntegral (fun _ => 0) 0 1 0 1 = 0 := by
  simp [areaIntegral]


/-- Math Workspace anchor: h-c2533cc139b58e8e
All the source's interior first derivative extensions are identically zero,
although the true closed-rectangle continuity hypothesis fails. -/
theorem badQ_counterexample :
    ContDiffOn ℝ ∞ (fun _ : Plane => (0:ℝ)) (rectInterior 0 1 0 1) ∧
    ContDiffOn ℝ ∞ badQ (rectInterior 0 1 0 1) ∧
    (∀ p ∈ rectInterior 0 1 0 1, fderiv ℝ badQ p = 0 ∧ fderiv ℝ (fun _ : Plane => (0:ℝ)) p = 0) ∧
    ContinuousOn badQ (frontier (rect 0 1 0 1)) ∧
    ¬ ContinuousOn badQ (rect 0 1 0 1) ∧
    boundaryIntegral (fun _ => 0) badQ 0 1 0 1 = 1 ∧ areaIntegral (fun _ => 0) 0 1 0 1 = 0 :=
  ⟨contDiffOn_const,badQ_interior_smooth,fun p hp => ⟨badQ_interior_derivative hp,by simp⟩,
    badQ_boundary_continuous,badQ_not_continuous,badQ_boundary_integral,badQ_area_integral⟩

-- Exact polynomial examples in the source, using the actual integrals.

private theorem global_stokes {P Q F : Plane → ℝ} (HP : ContDiff ℝ 1 P) (HQ : ContDiff ℝ 1 Q)
    (H : ∀ p, fderiv ℝ Q p (unitVec 0) - fderiv ℝ P p (unitVec 1) = F p)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    boundaryIntegral P Q a b c d = areaIntegral F a b c d := by
  let D : RectData a b c d P Q := RectData.ofNeighborhood isOpen_univ (subset_univ _) HP.contDiffOn HQ.contDiffOn
  have HS := green_stokes_scalar D hab hcd
  have HE : D.Qpartial 0 - D.Ppartial 1 = F := funext H
  rwa [HE] at HS

noncomputable def squareQ (p : Plane) : ℝ := p 0

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem unit_square_edges :
    edgeIntegral (fun _ => 0) squareQ (planePoint 0 0) (planePoint 1 0) = 0 ∧
    edgeIntegral (fun _ => 0) squareQ (planePoint 1 0) (planePoint 1 1) = 1 ∧
    edgeIntegral (fun _ => 0) squareQ (planePoint 1 1) (planePoint 0 1) = 0 ∧
    edgeIntegral (fun _ => 0) squareQ (planePoint 0 1) (planePoint 0 0) = 0 := by
  simp [edgeIntegral_horizontal,edgeIntegral_vertical,squareQ,planePoint_x,intervalIntegral.integral_const]

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem unit_square_boundary : boundaryIntegral (fun _ => 0) squareQ 0 1 0 1 = 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := unit_square_edges
  rw [boundaryIntegral,h1,h2,h3,h4]
  norm_num

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem unit_square_area : areaIntegral (fun _ => 1) 0 1 0 1 = 1 := by
  rw [area_xy continuousOn_const (by norm_num) (by norm_num)]
  simp [intervalIntegral.integral_const]

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem unit_square_exterior (p : Plane) :
    exterior (planeForm (fun _ => 0) squareQ) p = wedgeTwo (dx0 p) (dy1 p) := by
  have HQ : ContDiff ℝ 1 squareQ := (modelCoord 0).contDiff
  rw [planar_C1_exterior _ _ isOpen_univ contDiffOn_const HQ.contDiffOn (mem_univ p)]
  change ((fderiv ℝ (modelCoord (n:=2) 0) p (unitVec 0)) -
    fderiv ℝ (fun _ : Plane => (0:ℝ)) p (unitVec 1)) • _ = _
  rw [(modelCoord (n:=2) 0).fderiv]
  simp [modelCoord,unitVec,EuclideanSpace.basisFun_apply]

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem unit_square_stokes :
    boundaryIntegral (fun _ => 0) squareQ 0 1 0 1 = areaIntegral (fun _ => 1) 0 1 0 1 := by
  have HQ : ContDiff ℝ 1 squareQ := (modelCoord 0).contDiff
  apply global_stokes contDiff_const HQ _ (by norm_num) (by norm_num)
  intro p
  change fderiv ℝ (modelCoord (n:=2) 0) p (unitVec 0) -
    fderiv ℝ (fun _ : Plane => (0:ℝ)) p (unitVec 1) = 1
  rw [(modelCoord (n:=2) 0).fderiv]
  simp [modelCoord,unitVec,EuclideanSpace.basisFun_apply]

def exampleP (p : Plane) : ℝ := p 0 + p 1
noncomputable def exampleQ (p : Plane) : ℝ := p 0*p 1 + (p 0)^2/2

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem exampleP_C1 : ContDiff ℝ 1 exampleP :=
  (modelCoord (n:=2) 0).contDiff.add (modelCoord (n:=2) 1).contDiff

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem exampleQ_C1 : ContDiff ℝ 1 exampleQ :=
  ((modelCoord (n:=2) 0).contDiff.mul (modelCoord (n:=2) 1).contDiff).add
    ((modelCoord (n:=2) 0).contDiff.pow 2 |>.div_const 2)

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem example_partials (p : Plane) :
    fderiv ℝ exampleQ p (unitVec 0) = p 0 + p 1 ∧
    fderiv ℝ exampleP p (unitVec 1) = 1 := by
  let r0 := modelCoord (n:=2) 0
  let r1 := modelCoord (n:=2) 1
  have H0 : HasFDerivAt (fun p : Plane => p 0) r0 p := r0.hasFDerivAt
  have H1 : HasFDerivAt (fun p : Plane => p 1) r1 p := r1.hasFDerivAt
  constructor
  · have H := (H0.mul H1).add ((H0.pow 2).mul_const (1/2:ℝ))
    have HF : (((fun p : Plane => p 0) * (fun p : Plane => p 1)) + fun p => (p 0)^2 * (1/2:ℝ)) = exampleQ := by
      funext x
      simp [exampleQ,div_eq_mul_inv]
    rw [← HF,H.fderiv]
    simp [r0,r1,modelCoord,unitVec,EuclideanSpace.basisFun_apply]
    ring
  · change fderiv ℝ ((fun p : Plane => p 0)+(fun p : Plane => p 1)) p (unitVec 1) = _
    rw [(H0.add H1).fderiv]
    simp [r0,r1,modelCoord,unitVec,EuclideanSpace.basisFun_apply]

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem example_edges :
    edgeIntegral exampleP exampleQ (planePoint 1 (-1)) (planePoint 3 (-1)) = 2 ∧
    edgeIntegral exampleP exampleQ (planePoint 3 (-1)) (planePoint 3 1) = 9 ∧
    edgeIntegral exampleP exampleQ (planePoint 3 1) (planePoint 1 1) = -6 ∧
    edgeIntegral exampleP exampleQ (planePoint 1 1) (planePoint 1 (-1)) = -1 := by
  rw [edgeIntegral_horizontal,edgeIntegral_vertical,edgeIntegral_horizontal,edgeIntegral_vertical]
  simp only [exampleP,exampleQ,planePoint_x,planePoint_y]
  constructor
  · norm_num [integral_id]
  constructor
  · have H := affine_integral 3 (9/2) (-1) 1
    norm_num at H ⊢
    exact H
  constructor
  · norm_num [integral_id]
  · have H := affine_integral 1 (1/2) 1 (-1)
    norm_num at H ⊢

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem example_boundary : boundaryIntegral exampleP exampleQ 1 3 (-1) 1 = 4 := by
  obtain ⟨h1,h2,h3,h4⟩ := example_edges
  rw [boundaryIntegral,h1,h2,h3,h4]
  norm_num

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem example_area : areaIntegral (fun p => p 0+p 1-1) 1 3 (-1) 1 = 4 := by
  have HC : Continuous (fun p : Plane => p 0+p 1-1) :=
    ((modelCoord (n:=2) 0).continuous.add (modelCoord 1).continuous).sub continuous_const
  rw [area_xy HC.continuousOn (by norm_num) (by norm_num)]
  have H (x : ℝ) : (∫ y in (-1:ℝ)..1, (planePoint x y) 0+(planePoint x y) 1-1) = 2*(x-1) := by
    simp only [planePoint_x,planePoint_y]
    have HE : (fun y : ℝ => x+y-1) = fun y => 1*y+(x-1) := by funext y; ring
    rw [HE,affine_integral]
    ring
  simp_rw [H]
  have HE : (fun x : ℝ => 2*(x-1)) = fun x => 2*x+(-2) := by funext x; ring
  rw [HE,affine_integral]
  norm_num

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem example_stokes :
    boundaryIntegral exampleP exampleQ 1 3 (-1) 1 = areaIntegral (fun p => p 0+p 1-1) 1 3 (-1) 1 := by
  apply global_stokes exampleP_C1 exampleQ_C1 _ (by norm_num) (by norm_num)
  intro p
  rw [(example_partials p).1,(example_partials p).2]

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem example_reverse : reverseBoundaryIntegral exampleP exampleQ 1 3 (-1) 1 = -4 := by
  rw [reverse_boundary,example_boundary]

-- The paired exercise 6.1: an independent polynomial one-form, both
-- oriented edge and area computations.

def exerciseP (p : Plane) : ℝ := p 0*p 1
def exerciseQ (p : Plane) : ℝ := (p 0)^2*p 1

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem exerciseP_C1 : ContDiff ℝ 1 exerciseP :=
  (modelCoord (n:=2) 0).contDiff.mul (modelCoord (n:=2) 1).contDiff

/-- Math Workspace anchor: h-3e468297c308e842 -/
theorem exerciseQ_C1 : ContDiff ℝ 1 exerciseQ :=
  ((modelCoord (n:=2) 0).contDiff.pow 2).mul (modelCoord (n:=2) 1).contDiff

/-- Math Workspace anchor: h-6a7d6e3ee23c4144 -/
theorem exercise_partials (p : Plane) :
    fderiv ℝ exerciseQ p (unitVec 0) = 2*p 0*p 1 ∧
    fderiv ℝ exerciseP p (unitVec 1) = p 0 := by
  let r0 := modelCoord (n:=2) 0
  let r1 := modelCoord (n:=2) 1
  have H0 : HasFDerivAt (fun p : Plane => p 0) r0 p := r0.hasFDerivAt
  have H1 : HasFDerivAt (fun p : Plane => p 1) r1 p := r1.hasFDerivAt
  constructor
  · change fderiv ℝ ((fun p : Plane => (p 0)^2) * (fun p : Plane => p 1)) p (unitVec 0) = _
    rw [((H0.pow 2).mul H1).fderiv]
    simp [r0,r1,modelCoord,unitVec,EuclideanSpace.basisFun_apply]
    ring
  · change fderiv ℝ ((fun p : Plane => p 0) * (fun p : Plane => p 1)) p (unitVec 1) = _
    rw [(H0.mul H1).fderiv]
    simp [r0,r1,modelCoord,unitVec,EuclideanSpace.basisFun_apply]

/-- Math Workspace anchor: h-c0d8e9f5ea823da7 -/
theorem exercise_edges :
    edgeIntegral exerciseP exerciseQ (planePoint 0 (-1)) (planePoint 2 (-1)) = -2 ∧
    edgeIntegral exerciseP exerciseQ (planePoint 2 (-1)) (planePoint 2 1) = 0 ∧
    edgeIntegral exerciseP exerciseQ (planePoint 2 1) (planePoint 0 1) = -2 ∧
    edgeIntegral exerciseP exerciseQ (planePoint 0 1) (planePoint 0 (-1)) = 0 := by
  rw [edgeIntegral_horizontal,edgeIntegral_vertical,edgeIntegral_horizontal,edgeIntegral_vertical]
  simp only [exerciseP,exerciseQ,planePoint_x,planePoint_y]
  constructor
  · have HE : (fun x : ℝ => x*(-1)) = fun x => (-1)*x+0 := by funext x; ring
    rw [HE,affine_integral]
    norm_num
  constructor
  · have H := affine_integral 4 0 (-1) 1
    norm_num at H ⊢
    exact H
  constructor
  · have H := affine_integral 1 0 2 0
    norm_num at H ⊢
  · simp

/-- Math Workspace anchor: h-c0d8e9f5ea823da7 -/
theorem exercise_boundary : boundaryIntegral exerciseP exerciseQ 0 2 (-1) 1 = -4 := by
  obtain ⟨h1,h2,h3,h4⟩ := exercise_edges
  rw [boundaryIntegral,h1,h2,h3,h4]
  norm_num

/-- Math Workspace anchor: h-c0d8e9f5ea823da7 -/
theorem exercise_area : areaIntegral (fun p => 2*p 0*p 1-p 0) 0 2 (-1) 1 = -4 := by
  have HC : Continuous (fun p : Plane => 2*p 0*p 1-p 0) :=
    ((continuous_const.mul (modelCoord (n:=2) 0).continuous).mul (modelCoord 1).continuous).sub
      (modelCoord 0).continuous
  rw [area_xy HC.continuousOn (by norm_num) (by norm_num)]
  have H (x : ℝ) : (∫ y in (-1:ℝ)..1, 2*(planePoint x y) 0*(planePoint x y) 1-(planePoint x y) 0) = -2*x := by
    simp only [planePoint_x,planePoint_y]
    have HE : (fun y : ℝ => 2*x*y-x) = fun y => (2*x)*y+(-x) := by funext y; ring
    rw [HE,affine_integral]
    ring
  simp_rw [H]
  have HE : (fun x : ℝ => -2*x) = fun x => (-2)*x+0 := by funext x; ring
  rw [HE,affine_integral]
  norm_num

/-- Math Workspace anchor: h-c0d8e9f5ea823da7 -/
theorem exercise_stokes :
    boundaryIntegral exerciseP exerciseQ 0 2 (-1) 1 = areaIntegral (fun p => 2*p 0*p 1-p 0) 0 2 (-1) 1 := by
  apply global_stokes exerciseP_C1 exerciseQ_C1 _ (by norm_num) (by norm_num)
  intro p
  rw [(exercise_partials p).1,(exercise_partials p).2]

/-- Math Workspace anchor: h-c0d8e9f5ea823da7 -/
theorem exercise_reverse : reverseBoundaryIntegral exerciseP exerciseQ 0 2 (-1) 1 = 4 := by
  rw [reverse_boundary,exercise_boundary]
  norm_num

end MathLibrary.DifferentialGeometry.RectangleStokesExamples
