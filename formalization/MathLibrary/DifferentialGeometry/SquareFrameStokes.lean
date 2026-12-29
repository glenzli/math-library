import MathLibrary.DifferentialGeometry.RectangleStokesExamples
import MathLibrary.DifferentialGeometry.PuncturedPlaneForm

namespace MathLibrary.DifferentialGeometry.SquareFrameStokes
open Set Filter MeasureTheory
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.ExteriorDerivative
open MathLibrary.DifferentialGeometry.RectangleGreenStokes
open MathLibrary.DifferentialGeometry.PuncturedPlaneForm

/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
def squareFrame : Set Plane := rect (-2) 2 (-2) 2 \ rectInterior (-1) 1 (-1) 1

/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
def topStrip := rect (-2) 2 1 2
/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
def bottomStrip := rect (-2) 2 (-2) (-1)
/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
def leftStrip := rect (-2) (-1) (-1) 1
/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
def rightStrip := rect 1 2 (-1) 1

/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
theorem frame_union : squareFrame = topStrip ∪ bottomStrip ∪ leftStrip ∪ rightStrip := by
  ext p
  simp only [squareFrame,topStrip,bottomStrip,leftStrip,rightStrip,rect,rectInterior,
    mem_diff,mem_union,mem_setOf_eq,mem_Icc,mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩,hn⟩
    by_cases ht : 1 ≤ p 1
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hx0,hx1⟩,⟨ht,hy1⟩⟩))
    by_cases hb : p 1 ≤ -1
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hx0,hx1⟩,⟨hy0,hb⟩⟩))
    have hy : -1 < p 1 ∧ p 1 < 1 := ⟨lt_of_not_ge hb,lt_of_not_ge ht⟩
    by_cases hl : p 0 ≤ -1
    · exact Or.inl (Or.inr ⟨⟨hx0,hl⟩,hy.1.le,hy.2.le⟩)
    have hr : 1 ≤ p 0 := by
      by_contra! h
      exact hn ⟨⟨lt_of_not_ge hl,h⟩,hy⟩
    exact Or.inr ⟨⟨hr,hx1⟩,hy.1.le,hy.2.le⟩
  · rintro (((⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ | ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩) |
        ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩) | ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩)
    all_goals refine ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,?_⟩
    all_goals rintro ⟨⟨hxl,hxr⟩,⟨hyl,hyr⟩⟩; linarith

private theorem top_subset : topStrip ⊆ squareFrame := by
  rw [frame_union]; exact fun _ hp => Or.inl (Or.inl (Or.inl hp))
private theorem bottom_subset : bottomStrip ⊆ squareFrame := by
  rw [frame_union]; exact fun _ hp => Or.inl (Or.inl (Or.inr hp))
private theorem left_subset : leftStrip ⊆ squareFrame := by
  rw [frame_union]; exact fun _ hp => Or.inl (Or.inr hp)
private theorem right_subset : rightStrip ⊆ squareFrame := by
  rw [frame_union]; exact fun _ hp => Or.inr hp

private theorem adjacent_on_Icc {f : ℝ → ℝ} {a s b : ℝ}
    (H : ContinuousOn f (Icc a b)) (ha : a ≤ s) (hb : s ≤ b) :
    (∫ x in a..s, f x) + (∫ x in s..b, f x) = ∫ x in a..b, f x :=
  intervalIntegral.integral_add_adjacent_intervals
    ((H.mono (Icc_subset_Icc_right hb)).intervalIntegrable_of_Icc ha)
    ((H.mono (Icc_subset_Icc_left ha)).intervalIntegrable_of_Icc hb)

private theorem split_three {f : ℝ → ℝ} (H : ContinuousOn f (Icc (-2) 2)) :
    (∫ x in (-2:ℝ)..(-1), f x) + (∫ x in (-1:ℝ)..1, f x) +
      (∫ x in (1:ℝ)..2, f x) = ∫ x in (-2:ℝ)..2, f x := by
  have H1 := adjacent_on_Icc (H.mono (Icc_subset_Icc_right (show (1:ℝ) ≤ 2 by norm_num)))
    (show (-2:ℝ) ≤ -1 by norm_num) (show (-1:ℝ) ≤ 1 by norm_num)
  have H2 := adjacent_on_Icc H (show (-2:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ 2 by norm_num)
  linarith

private theorem frame_sliceX {P : Plane → ℝ} (H : ContinuousOn P squareFrame)
    {y : ℝ} (hy : y ∈ Icc (-2) (-1) ∨ y ∈ Icc 1 2) :
    ContinuousOn (fun x => P (planePoint x y)) (Icc (-2) 2) :=
  H.comp (planePoint_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ hx => hy.elim (fun hb => bottom_subset (rect_point hx hb))
                        (fun ht => top_subset (rect_point hx ht)))

private theorem frame_sliceY {Q : Plane → ℝ} (H : ContinuousOn Q squareFrame)
    {x : ℝ} (hx : x = -2 ∨ x = 2) :
    ContinuousOn (fun y => Q (planePoint x y)) (Icc (-2) 2) :=
  H.comp (planePoint_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (by
      intro y hy
      refine ⟨rect_point ?_ hy,?_⟩
      · rcases hx with rfl | rfl <;> norm_num
      · intro hh
        have hhx := hh.1
        rw [planePoint_x] at hhx
        rcases hx with rfl | rfl <;> norm_num at hhx)

/-- Math Workspace anchor: h-f6bca1d1a93b9ce4 -/
theorem frame_boundary_sum {P Q : Plane → ℝ}
    (hP : ContinuousOn P squareFrame) (hQ : ContinuousOn Q squareFrame) :
    boundaryIntegral P Q (-2) 2 1 2 +
      boundaryIntegral P Q (-2) 2 (-2) (-1) +
      boundaryIntegral P Q (-2) (-1) (-1) 1 +
      boundaryIntegral P Q 1 2 (-1) 1 =
    boundaryIntegral P Q (-2) 2 (-2) 2 - boundaryIntegral P Q (-1) 1 (-1) 1 := by
  have H1 := split_three (frame_sliceX hP (y := 1) (Or.inr (by norm_num)))
  have H2 := split_three (frame_sliceX hP (y := -1) (Or.inl (by norm_num)))
  have H3 := split_three (frame_sliceY hQ (x := -2) (Or.inl rfl))
  have H4 := split_three (frame_sliceY hQ (x := 2) (Or.inr rfl))
  simp only [boundary_four_edges]
  simp_rw [intervalIntegral.integral_symm (-2:ℝ) 2,
    intervalIntegral.integral_symm (-2:ℝ) (-1),
    intervalIntegral.integral_symm (-1:ℝ) 1,
    intervalIntegral.integral_symm (1:ℝ) 2]
  linarith [H1,H2,H3,H4]

/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
noncomputable def frameAreaIntegral (F : Plane → ℝ) : ℝ :=
  areaIntegral F (-2) 2 1 2 + areaIntegral F (-2) 2 (-2) (-1) +
  areaIntegral F (-2) (-1) (-1) 1 + areaIntegral F 1 2 (-1) 1

/-- Math Workspace anchor: h-66ee9a206aee18a4 -/
noncomputable def planarCurl (P Q : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ Q p (unitVec 0) - fderiv ℝ P p (unitVec 1)

/-- Math Workspace anchor: h-66ee9a206aee18a4
Actual four-strip Stokes formula, with no continuity or differentiability assumption inside the hole. -/
theorem frame_stokes {P Q : Plane → ℝ} {U : Set Plane}
    (hu : IsOpen U) (hS : squareFrame ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    boundaryIntegral P Q (-2) 2 (-2) 2 - boundaryIntegral P Q (-1) 1 (-1) 1 =
    frameAreaIntegral (planarCurl P Q) := by
  have HT := green_stokes_scalar (RectData.ofNeighborhood hu (top_subset.trans hS) hP hQ)
    (by norm_num) (by norm_num)
  have HB := green_stokes_scalar (RectData.ofNeighborhood hu (bottom_subset.trans hS) hP hQ)
    (by norm_num) (by norm_num)
  have HL := green_stokes_scalar (RectData.ofNeighborhood hu (left_subset.trans hS) hP hQ)
    (by norm_num) (by norm_num)
  have HR := green_stokes_scalar (RectData.ofNeighborhood hu (right_subset.trans hS) hP hQ)
    (by norm_num) (by norm_num)
  have H := frame_boundary_sum (hP.continuousOn.mono hS) (hQ.continuousOn.mono hS)
  rw [← H,frameAreaIntegral]
  change boundaryIntegral P Q (-2) 2 1 2 = areaIntegral (planarCurl P Q) (-2) 2 1 2 at HT
  change boundaryIntegral P Q (-2) 2 (-2) (-1) = areaIntegral (planarCurl P Q) (-2) 2 (-2) (-1) at HB
  change boundaryIntegral P Q (-2) (-1) (-1) 1 = areaIntegral (planarCurl P Q) (-2) (-1) (-1) 1 at HL
  change boundaryIntegral P Q 1 2 (-1) 1 = areaIntegral (planarCurl P Q) 1 2 (-1) 1 at HR
  rw [HT,HB,HL,HR]

/-- Math Workspace anchor: h-411e82bc4b6e7e9c -/
theorem frame_punctured : squareFrame ⊆ punctured := by
  intro p hp
  change p ≠ 0
  intro h
  subst p
  exact hp.2 (by norm_num [rectInterior])

/-- Math Workspace anchor: h-411e82bc4b6e7e9c -/
theorem eta_curl_zero {p : Plane} (hp : p ∈ punctured) :
    planarCurl coeffP coeffQ p = 0 := by
  obtain ⟨H1,H2⟩ := partials_equal hp
  simp [planarCurl,H1,H2]

private theorem integral_unit_inv : (∫ t in (-1:ℝ)..1, (1+t^2)⁻¹) = Real.pi/2 := by
  rw [integral_inv_one_add_sq,Real.arctan_neg,Real.arctan_one]
  ring

/-- Math Workspace anchor: h-c6e3a01441c2d50f -/
theorem inner_edges :
    edgeIntegral coeffP coeffQ (planePoint (-1) (-1)) (planePoint 1 (-1)) = Real.pi/2 ∧
    edgeIntegral coeffP coeffQ (planePoint 1 (-1)) (planePoint 1 1) = Real.pi/2 ∧
    edgeIntegral coeffP coeffQ (planePoint 1 1) (planePoint (-1) 1) = Real.pi/2 ∧
    edgeIntegral coeffP coeffQ (planePoint (-1) 1) (planePoint (-1) (-1)) = Real.pi/2 := by
  rw [edgeIntegral_horizontal,edgeIntegral_vertical,edgeIntegral_horizontal,edgeIntegral_vertical]
  have Hbot : (fun x => coeffP (planePoint x (-1))) = fun x => (1+x^2)⁻¹ := by
    funext x
    simp [coeffP,radiusSq,planePoint_x,planePoint_y,add_comm]
  have Hright : (fun y => coeffQ (planePoint 1 y)) = fun y => (1+y^2)⁻¹ := by
    funext y
    simp [coeffQ,radiusSq,planePoint_x,planePoint_y]
  have Htop : (fun x => coeffP (planePoint x 1)) = fun x => - (1+x^2)⁻¹ := by
    funext x
    simp [coeffP,radiusSq,planePoint_x,planePoint_y,add_comm,div_eq_mul_inv]
  have Hleft : (fun y => coeffQ (planePoint (-1) y)) = fun y => - (1+y^2)⁻¹ := by
    funext y
    simp [coeffQ,radiusSq,planePoint_x,planePoint_y,div_eq_mul_inv]
  rw [Hbot,Hright,Htop,Hleft]
  simp only [intervalIntegral.integral_symm (-1:ℝ) 1,intervalIntegral.integral_neg,neg_neg,integral_unit_inv,and_self]

/-- Math Workspace anchor: h-c6e3a01441c2d50f -/
theorem inner_period : boundaryIntegral coeffP coeffQ (-1) 1 (-1) 1 = 2*Real.pi := by
  obtain ⟨h1,h2,h3,h4⟩ := inner_edges
  rw [boundaryIntegral,h1,h2,h3,h4]
  ring

/-- Math Workspace anchor: h-c6e3a01441c2d50f -/
theorem coeffQ_axis {x : ℝ} (hx : x ≠ 0) :
    coeffQ (planePoint x 0) = x⁻¹ := by
  simp [coeffQ,radiusSq,planePoint_x,planePoint_y]
  field_simp

/-- Math Workspace anchor: h-411e82bc4b6e7e9c
No actual continuous extension of Q even on the closed inner square exists. -/
theorem no_continuous_extension (F : Plane → ℝ)
    (hF : ContinuousOn F (rect (-1) 1 (-1) 1))
    (hEq : EqOn F coeffQ (rect (-1) 1 (-1) 1 ∩ punctured)) : False := by
  let g : ℝ → ℝ := fun x => F (planePoint x 0)
  have hg : ContinuousOn g (Icc (-1) 1) :=
    hF.comp (planePoint_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun _ hx => rect_point hx (by norm_num))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hg
  let x : ℝ := (max B 0 + 2)⁻¹
  have hden : 0 < max B 0 + 2 := by linarith [le_max_right B 0]
  have hxpos : 0 < x := inv_pos.mpr hden
  have hxle : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right B 0])
  have hx : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith,hxle⟩
  have hp : planePoint x 0 ∈ punctured := by
    change planePoint x 0 ≠ 0
    intro hz
    have H := congrArg (fun p : Plane => p 0) hz
    simp [planePoint_x] at H
    exact hxpos.ne' H
  have he := hEq (show planePoint x 0 ∈ rect (-1) 1 (-1) 1 ∩ punctured from
    ⟨rect_point hx (by norm_num),hp⟩)
  have hb := hB (mem_image_of_mem g hx)
  change F (planePoint x 0) ≤ B at hb
  rw [he,coeffQ_axis hxpos.ne'] at hb
  change ((max B 0 + 2)⁻¹)⁻¹ ≤ B at hb
  rw [inv_inv] at hb
  linarith [le_max_left B 0]

private theorem area_zero {F : Plane → ℝ} {a b c d : ℝ}
    (hF : EqOn F 0 (rect a b c d)) :
    areaIntegral F a b c d = 0 := by
  rw [areaIntegral, setIntegral_congr_fun (isClosed_Icc.prod isClosed_Icc).measurableSet
    (show EqOn (fun z : ℝ×ℝ => F (planePoint z.1 z.2)) 0 (Icc a b ×ˢ Icc c d) from
      fun z hz => hF (rect_point hz.1 hz.2))]
  simp

/-- Math Workspace anchor: h-c6e3a01441c2d50f -/
theorem frame_curl_area : frameAreaIntegral (planarCurl coeffP coeffQ) = 0 := by
  have H : EqOn (planarCurl coeffP coeffQ) 0 squareFrame :=
    fun _ hp => eta_curl_zero (frame_punctured hp)
  simp [frameAreaIntegral,area_zero (H.mono top_subset),area_zero (H.mono bottom_subset),
    area_zero (H.mono left_subset),area_zero (H.mono right_subset)]

/-- Math Workspace anchor: h-411e82bc4b6e7e9c -/
theorem outer_period : boundaryIntegral coeffP coeffQ (-2) 2 (-2) 2 = 2*Real.pi := by
  have H := frame_stokes punctured_open frame_punctured
    (coeffP_smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞))
    (coeffQ_smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞))
  rw [frame_curl_area,inner_period] at H
  linarith

/-- Math Workspace anchor: h-c6e3a01441c2d50f -/
theorem induced_boundary_period :
    boundaryIntegral coeffP coeffQ (-2) 2 (-2) 2 +
      reverseBoundaryIntegral coeffP coeffQ (-1) 1 (-1) 1 = 0 := by
  rw [reverse_boundary,outer_period,inner_period]
  ring

/-- Math Workspace anchor: h-411e82bc4b6e7e9c
The form is closed on its actual domain, both counterclockwise periods are
nonzero, and the filled inner square admits no continuous extension of Q. -/
theorem punctured_square_stokes :
    (∀ p ∈ punctured, exterior eta p = 0) ∧
    boundaryIntegral coeffP coeffQ (-1) 1 (-1) 1 = 2*Real.pi ∧
    boundaryIntegral coeffP coeffQ (-2) 2 (-2) 2 = 2*Real.pi ∧
    (∀ F : Plane → ℝ, ContinuousOn F (rect (-1) 1 (-1) 1) →
      EqOn F coeffQ (rect (-1) 1 (-1) 1 ∩ punctured) → False) :=
  ⟨fun _ hp => eta_closed hp,inner_period,outer_period,no_continuous_extension⟩

end MathLibrary.DifferentialGeometry.SquareFrameStokes
