import MathLibrary.DifferentialGeometry.ExteriorDerivative
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Green–Stokes on the actual closed planar rectangle, permitting only
interior C¹ and continuous boundary extensions of the coefficients and partials. -/
namespace MathLibrary.DifferentialGeometry.RectangleGreenStokes
open Set Filter Manifold ChartedSpace IsManifold MeasureTheory
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.AlternatingForms
open MathLibrary.DifferentialGeometry.ExteriorDerivative

private theorem plane_coeff (P Q : Plane → ℝ) {e : OpenPartialHomeomorph Plane Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane)
    (I : Increasing 2 1) {x : Plane} (hx : x ∈ e.target) :
    kCoeff (planeForm P Q) e he I x =
      P (e.symm x) * fderiv ℝ (xyChart ∘ e.symm) x (unitVec (I.1 0)) 0 +
      Q (e.symm x) * fderiv ℝ (xyChart ∘ e.symm) x (unitVec (I.1 0)) 1 := by
  classical
  simp only [kCoeff,dif_pos hx]
  change abForm P Q (e.symm x) (coordBasis he (e.map_target hx) (I.1 0)) = _
  simp only [abForm,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,dx0,dy1]
  rw [dx_on_other_basis xy_mem (xy_source (e.symm x)) he (e.map_target hx),
    dx_on_other_basis xy_mem (xy_source (e.symm x)) he (e.map_target hx)]
  simp only [jacobian,e.right_inv hx,unitVec]

/-- Math Workspace anchor: h-deaef61c9fc7a487
Actual C¹ regularity on any given open domain in all smooth charts. -/
theorem planeForm_C1 (P Q : Plane → ℝ) {U : Set Plane}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    CkOn 1 (planeForm P Q) U := by
  intro e he I
  let S := e.target ∩ e.symm ⁻¹' U
  have HD : ContDiffOn ℝ ∞ (e.symm : Plane → Plane) e.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas he)
  have HT : ContDiffOn ℝ ∞ (xyChart ∘ e.symm) e.target := by
    simpa only [overlap,show xyChart.source = univ from rfl,preimage_univ,inter_univ] using transition_smooth xy_mem he
  have HJ := HT.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have hcomp (i : Fin 2) : ContDiffOn ℝ 1
      (fun x => fderiv ℝ (xyChart ∘ e.symm) x (unitVec (I.1 0)) i) S := by
    exact ((modelCoord i).contDiff.comp_contDiffOn ((HJ.clm_apply contDiffOn_const).mono inter_subset_left)).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  have HM : ContDiffOn ℝ 1 (e.symm : Plane → Plane) S :=
    (HD.mono inter_subset_left).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have HP := hP.comp HM (fun _ hx => hx.2)
  have HQ := hQ.comp HM (fun _ hx => hx.2)
  exact ((HP.mul (hcomp 0)).add (HQ.mul (hcomp 1))).congr
    (fun x hx => plane_coeff P Q he I hx.1)

private theorem plane_standardCoeff (P Q : Plane → ℝ) (I : Increasing 2 1) :
    kCoeff (planeForm P Q) xyChart xy_mem I = fun x => if I.1 0 = 0 then P x else Q x := by
  funext x
  classical
  simp only [kCoeff,dif_pos (show x ∈ xyChart.target from mem_univ _)]
  change abForm P Q x (coordBasis xy_mem (xy_source x) (I.1 0)) = _
  have hi : I.1 0 = 0 ∨ I.1 0 = 1 := by omega
  rcases hi with h | h <;> simp [abForm,dx0,dy1,LinearMap.add_apply,dx_on_basis,h]

private def singleIdx (i : Fin 2) : Increasing 2 1 :=
  ⟨fun _ => i,fun a b h => by rw [Subsingleton.elim a b] at h; exact (lt_irrefl _ h).elim⟩

private def indexEquiv : Increasing 2 1 ≃ Fin 2 where
  toFun I := I.1 0
  invFun := singleIdx
  left_inv I := by
    apply Subtype.ext
    funext r
    fin_cases r
    rfl
  right_inv _ := rfl

private theorem wedge_single (p : Plane) (l i : Fin 2) :
    consChartWedge xy_mem (xy_source p) l (singleIdx i) =
      wedgeTwo (dx xy_mem (xy_source p) l) (dx xy_mem (xy_source p) i) := by
  unfold consChartWedge wedgeTwo
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Math Workspace anchor: h-deaef61c9fc7a487
The original actual exterior derivative formula with merely C¹ coefficients,
rather than the stronger smooth assumption in the previous chapter's example. -/
theorem planar_C1_exterior (P Q : Plane → ℝ) {U : Set Plane}
    (hu : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    {p : Plane} (hp : p ∈ U) :
    exterior (planeForm P Q) p =
      (fderiv ℝ Q p (unitVec 0) - fderiv ℝ P p (unitVec 1)) • wedgeTwo (dx0 p) (dy1 p) := by
  have HP := (hP.contDiffAt (hu.mem_nhds hp)).differentiableAt one_ne_zero
  have HQ := (hQ.contDiffAt (hu.mem_nhds hp)).differentiableAt one_ne_zero
  have H (I : Increasing 2 1) : DifferentiableAt ℝ (kCoeff (planeForm P Q) xyChart xy_mem I) p := by
    rw [plane_standardCoeff]
    split_ifs <;> assumption
  change localExterior (planeForm P Q) xy_mem (xy_source p) = _
  rw [localExterior_formula _ xy_mem (xy_source p) H]
  change (∑ I : Increasing 2 1, ∑ l : Fin 2,
    fderiv ℝ (kCoeff (planeForm P Q) xyChart xy_mem I) p (unitVec l) •
    consChartWedge xy_mem (xy_source p) l I) = _
  rw [← Equiv.sum_comp indexEquiv.symm]
  change (∑ i : Fin 2, ∑ l : Fin 2,
    fderiv ℝ (kCoeff (planeForm P Q) xyChart xy_mem (singleIdx i)) p (unitVec l) •
    consChartWedge xy_mem (xy_source p) l (singleIdx i)) = _
  simp only [Fin.sum_univ_two]
  rw [wedge_single p 0 0,wedge_single p 1 0,wedge_single p 0 1,wedge_single p 1 1]
  simp only [plane_standardCoeff,singleIdx]
  norm_num
  ext v
  simp only [AlternatingMap.add_apply,AlternatingMap.smul_apply,smul_eq_mul,wedgeTwo_apply,dx0,dy1]
  ring

/-- Math Workspace anchor: h-deaef61c9fc7a487 -/
theorem planar_C1_exterior_continuous (P Q : Plane → ℝ) {U : Set Plane}
    (hu : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    CkOn 0 (exterior (planeForm P Q)) U :=
  exterior_continuous_coefficients hu (planeForm_C1 P Q hP hQ)

-- Real planar rectangles and their actual affine oriented paths.

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem planePoint_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem planePoint_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem planePoint_continuous : Continuous (fun z : ℝ×ℝ => planePoint z.1 z.2) :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

def rect (a b c d : ℝ) : Set Plane := {p | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d}
def rectInterior (a b c d : ℝ) : Set Plane := {p | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c d}

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem rectInterior_open (a b c d : ℝ) : IsOpen (rectInterior a b c d) :=
  ((modelCoord 0).continuous.isOpen_preimage _ isOpen_Ioo).inter
    ((modelCoord 1).continuous.isOpen_preimage _ isOpen_Ioo)

/-- Math Workspace anchor: h-90ef8ac82d2ad873
The named open rectangle really is the topological interior of the
closed planar rectangle, using the true open Cartesian projections. -/
theorem rectInterior_eq_interior (a b c d : ℝ) : rectInterior a b c d = interior (rect a b c d) := by
  change (modelCoord (n:=2) 0) ⁻¹' Ioo a b ∩ (modelCoord (n:=2) 1) ⁻¹' Ioo c d =
    interior ((modelCoord (n:=2) 0) ⁻¹' Icc a b ∩ (modelCoord (n:=2) 1) ⁻¹' Icc c d)
  have HO (i : Fin 2) : IsOpenMap (modelCoord (n:=2) i) := PiLp.isOpenMap_apply 2 (fun _ : Fin 2 => ℝ) i
  rw [interior_inter,← (HO 0).preimage_interior_eq_interior_preimage (modelCoord 0).continuous,
    ← (HO 1).preimage_interior_eq_interior_preimage (modelCoord 1).continuous,interior_Icc,interior_Icc]

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem rectInterior_subset (a b c d : ℝ) : rectInterior a b c d ⊆ rect a b c d :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem rect_point {a b c d x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    planePoint x y ∈ rect a b c d := by
  change planePoint x y 0 ∈ Icc a b ∧ planePoint x y 1 ∈ Icc c d
  simpa only [planePoint_x,planePoint_y] using And.intro hx hy

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem interior_point {a b c d x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d) :
    planePoint x y ∈ rectInterior a b c d := by
  change planePoint x y 0 ∈ Ioo a b ∧ planePoint x y 1 ∈ Ioo c d
  simpa only [planePoint_x,planePoint_y] using And.intro hx hy

noncomputable def edge (p q : Plane) (t : ℝ) : Plane := (1-t) • p + t • q

/-- Math Workspace anchor: h-90ef8ac82d2ad873
Every actual affine edge joining two points of the rectangle remains
in the rectangle for the source's parameter interval. -/
theorem edge_mem_rect {a b c d : ℝ} {p q : Plane} (hp : p ∈ rect a b c d)
    (hq : q ∈ rect a b c d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    edge p q t ∈ rect a b c d := by
  have h₁ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hc (i : Fin 2) : edge p q t i = (1-t)*p i+t*q i := rfl
  change edge p q t 0 ∈ Icc a b ∧ edge p q t 1 ∈ Icc c d
  rw [hc,hc]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hp.1.1),mul_nonneg ht.1 (sub_nonneg.mpr hq.1.1)]
  · nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hp.1.2),mul_nonneg ht.1 (sub_nonneg.mpr hq.1.2)]
  · nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hp.2.1),mul_nonneg ht.1 (sub_nonneg.mpr hq.2.1)]
  · nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hp.2.2),mul_nonneg ht.1 (sub_nonneg.mpr hq.2.2)]

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem edge_smooth (p q : Plane) : ContDiff ℝ ∞ (edge p q) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem edge_deriv (p q : Plane) (t : ℝ) : HasDerivAt (edge p q) (q-p) t := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).smul_const p).add
    ((hasDerivAt_id t).smul_const q)
  change HasDerivAt ((fun y => (1-y) • p) + fun y => y • q) (q-p) t
  convert h using 1
  simp [sub_eq_add_neg,add_comm]

noncomputable def edgeCurve (p q : Plane) (t : ℝ) : Curve Plane (edge p q t) where
  domain := univ
  domain_open := isOpen_univ
  domain_interval := ordConnected_univ
  zero_mem := mem_univ _
  toFun := fun s => edge p q (t+s)
  at_zero := by simp
  smooth := ((edge_smooth p q).comp (contDiff_const.add contDiff_id)).contMDiff.contMDiffOn

noncomputable def edgeTangent (p q : Plane) (t : ℝ) : Tangent Plane (edge p q t) :=
  cls (edgeCurve p q t)

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem edgeTangent_coord (p q : Plane) (t : ℝ) :
    coordinateLinearEquiv xy_mem (xy_source (edge p q t)) (edgeTangent p q t) = q-p := by
  change deriv (fun s => edge p q (t+s)) 0 = _
  have h := (edge_deriv p q t).scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)
  simpa using h.deriv

noncomputable def edgeIntegral (P Q : Plane → ℝ) (p q : Plane) : ℝ :=
  ∫ t in (0:ℝ)..1, abForm P Q (edge p q t) (edgeTangent p q t)

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem edge_integrand (P Q : Plane → ℝ) (p q : Plane) (t : ℝ) :
    abForm P Q (edge p q t) (edgeTangent p q t) =
      P (edge p q t) * (q-p) 0 + Q (edge p q t) * (q-p) 1 := by
  simp only [abForm,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,dx0,dy1,dx_component,edgeTangent_coord]

private theorem edge_horizontal (a b c t : ℝ) :
    edge (planePoint a c) (planePoint b c) t = planePoint (a+(b-a)*t) c := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  fin_cases i
  · change ((1-t) • planePoint a c + t • planePoint b c) 0 = planePoint (a+(b-a)*t) c 0
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,planePoint_x]
    ring
  · change ((1-t) • planePoint a c + t • planePoint b c) 1 = planePoint (a+(b-a)*t) c 1
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,planePoint_y]
    ring

private theorem edge_vertical (a c d t : ℝ) :
    edge (planePoint a c) (planePoint a d) t = planePoint a (c+(d-c)*t) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i
  fin_cases i
  · change ((1-t) • planePoint a c + t • planePoint a d) 0 = planePoint a (c+(d-c)*t) 0
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,planePoint_x]
    ring
  · change ((1-t) • planePoint a c + t • planePoint a d) 1 = planePoint a (c+(d-c)*t) 1
    simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,planePoint_y]
    ring

/-- Math Workspace anchor: h-90ef8ac82d2ad873
Genuine affine path line integral equals the coordinate integral, in either orientation. -/
theorem edgeIntegral_horizontal (P Q : Plane → ℝ) (a b c : ℝ) :
    edgeIntegral P Q (planePoint a c) (planePoint b c) = ∫ x in a..b, P (planePoint x c) := by
  simp only [edgeIntegral,edge_integrand,edge_horizontal,PiLp.sub_apply,planePoint_x,planePoint_y,
    sub_self,mul_zero,add_zero]
  rw [intervalIntegral.integral_mul_const,mul_comm]
  change (b-a) • (∫ t in (0:ℝ)..1, P (planePoint (a+(b-a)*t) c)) = _
  rw [intervalIntegral.smul_integral_comp_add_mul (fun x => P (planePoint x c))]
  congr 1 <;> ring

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem edgeIntegral_vertical (P Q : Plane → ℝ) (a c d : ℝ) :
    edgeIntegral P Q (planePoint a c) (planePoint a d) = ∫ y in c..d, Q (planePoint a y) := by
  simp only [edgeIntegral,edge_integrand,edge_vertical,PiLp.sub_apply,planePoint_x,planePoint_y,
    sub_self,mul_zero,zero_add]
  rw [intervalIntegral.integral_mul_const,mul_comm]
  change (d-c) • (∫ t in (0:ℝ)..1, Q (planePoint a (c+(d-c)*t))) = _
  rw [intervalIntegral.smul_integral_comp_add_mul (fun y => Q (planePoint a y))]
  congr 1 <;> ring

noncomputable def boundaryIntegral (P Q : Plane → ℝ) (a b c d : ℝ) : ℝ :=
  edgeIntegral P Q (planePoint a c) (planePoint b c) +
  edgeIntegral P Q (planePoint b c) (planePoint b d) +
  edgeIntegral P Q (planePoint b d) (planePoint a d) +
  edgeIntegral P Q (planePoint a d) (planePoint a c)

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem boundary_four_edges (P Q : Plane → ℝ) (a b c d : ℝ) :
    boundaryIntegral P Q a b c d =
      (∫ x in a..b, P (planePoint x c)) + (∫ y in c..d, Q (planePoint b y)) +
      (∫ x in b..a, P (planePoint x d)) + (∫ y in d..c, Q (planePoint a y)) := by
  simp only [boundaryIntegral,edgeIntegral_horizontal,edgeIntegral_vertical]


/-- The source's weak boundary hypotheses: continuous actual functions on
the closed rectangle, C¹ in its interior, and continuous extensions of all
their interior first partial derivatives. No differentiability on the boundary. -/
structure RectData (a b c d : ℝ) (P Q : Plane → ℝ) where
  Pcontinuous : ContinuousOn P (rect a b c d)
  Qcontinuous : ContinuousOn Q (rect a b c d)
  Pinterior : ContDiffOn ℝ 1 P (rectInterior a b c d)
  Qinterior : ContDiffOn ℝ 1 Q (rectInterior a b c d)
  Ppartial : Fin 2 → Plane → ℝ
  Qpartial : Fin 2 → Plane → ℝ
  Ppartial_continuous : ∀ i, ContinuousOn (Ppartial i) (rect a b c d)
  Qpartial_continuous : ∀ i, ContinuousOn (Qpartial i) (rect a b c d)
  Ppartial_eq : ∀ p ∈ rectInterior a b c d, ∀ i,
    Ppartial i p = fderiv ℝ P p (unitVec i)
  Qpartial_eq : ∀ p ∈ rectInterior a b c d, ∀ i,
    Qpartial i p = fderiv ℝ Q p (unitVec i)

private theorem continuous_sliceY {F : Plane → ℝ} {a b c d x : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hx : x ∈ Icc a b) :
    ContinuousOn (fun y => F (planePoint x y)) (Icc c d) := by
  exact hF.comp (planePoint_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ hy => rect_point hx hy)

private theorem continuous_sliceX {F : Plane → ℝ} {a b c d y : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hy : y ∈ Icc c d) :
    ContinuousOn (fun x => F (planePoint x y)) (Icc a b) := by
  exact hF.comp (planePoint_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ hx => rect_point hx hy)

private theorem slice_derivX (x y : ℝ) :
    HasDerivAt (fun s => planePoint s y) (unitVec 0) x := by
  have h := ((hasDerivAt_id x).smul_const (planeSingle 0 1)).add
    ((hasDerivAt_const x y).smul_const (planeSingle 1 1))
  change HasDerivAt ((fun s : ℝ => s • planeSingle 0 1) + fun _ => y • planeSingle 1 1) (unitVec 0) x
  convert h using 1
  simp only [one_smul,zero_smul,add_zero]
  rw [unitVec,EuclideanSpace.basisFun_apply]
  rfl

private theorem slice_derivY (x y : ℝ) :
    HasDerivAt (fun t => planePoint x t) (unitVec 1) y := by
  have h := ((hasDerivAt_const y x).smul_const (planeSingle 0 1)).add
    ((hasDerivAt_id y).smul_const (planeSingle 1 1))
  change HasDerivAt ((fun _ : ℝ => x • planeSingle 0 1) + fun t => t • planeSingle 1 1) (unitVec 1) y
  convert h using 1
  simp only [one_smul,zero_smul,zero_add]
  rw [unitVec,EuclideanSpace.basisFun_apply]
  rfl

/-- Math Workspace anchor: h-90ef8ac82d2ad873
One-dimensional FTC on a full closed vertical segment with derivative on
its interior and a continuous extension to both endpoints. -/
theorem vertical_FTC {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (hcd : c < d) {x : ℝ} (hx : x ∈ Ioo a b) :
    (∫ y in c..d, D.Ppartial 1 (planePoint x y)) =
      P (planePoint x d) - P (planePoint x c) := by
  have Hc := continuous_sliceY D.Pcontinuous (Ioo_subset_Icc_self hx)
  have Hyatt := (continuous_sliceY (D.Ppartial_continuous 1) (Ioo_subset_Icc_self hx)).intervalIntegrable_of_Icc (μ := volume) hcd.le
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le Hc _ Hyatt
  intro y hy
  have hp := interior_point hx hy
  have HD := ((D.Pinterior.contDiffAt ((rectInterior_open a b c d).mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have H := HD.comp_hasDerivAt y (slice_derivY x y)
  simpa only [Function.comp_def,← D.Ppartial_eq _ hp 1] using H

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem horizontal_FTC {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (hab : a < b) {y : ℝ} (hy : y ∈ Ioo c d) :
    (∫ x in a..b, D.Qpartial 0 (planePoint x y)) =
      Q (planePoint b y) - Q (planePoint a y) := by
  have Hc := continuous_sliceX D.Qcontinuous (Ioo_subset_Icc_self hy)
  have Hiat := (continuous_sliceX (D.Qpartial_continuous 0) (Ioo_subset_Icc_self hy)).intervalIntegrable_of_Icc (μ := volume) hab.le
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le Hc _ Hiat
  intro x hx
  have hp := interior_point hx hy
  have HD := ((D.Qinterior.contDiffAt ((rectInterior_open a b c d).mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have H := HD.comp_hasDerivAt x (slice_derivX x y)
  simpa only [Function.comp_def,← D.Qpartial_eq _ hp 0] using H

private theorem interval_eq_on_interior {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (H : EqOn f g (Ioo a b)) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  simp only [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo H

private theorem integral_vertical_FTC {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (hab : a < b) (hcd : c < d) :
    (∫ x in a..b, ∫ y in c..d, D.Ppartial 1 (planePoint x y)) =
      ∫ x in a..b, P (planePoint x d) - P (planePoint x c) :=
  interval_eq_on_interior hab.le fun _ hx => vertical_FTC D hcd hx

private theorem integral_horizontal_FTC {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (hab : a < b) (hcd : c < d) :
    (∫ y in c..d, ∫ x in a..b, D.Qpartial 0 (planePoint x y)) =
      ∫ y in c..d, Q (planePoint b y) - Q (planePoint a y) :=
  interval_eq_on_interior hcd.le fun _ hy => horizontal_FTC D hab hy

/-- The actual standard-area integral using ordinary product Lebesgue
measure in the two Cartesian coordinates. -/
noncomputable def areaIntegral (F : Plane → ℝ) (a b c d : ℝ) : ℝ :=
  ∫ z in Icc a b ×ˢ Icc c d, F (planePoint z.1 z.2) ∂(volume.prod volume)

private theorem area_integrable {F : Plane → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (rect a b c d)) :
    IntegrableOn (fun z : ℝ×ℝ => F (planePoint z.1 z.2))
      (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
  have HC : ContinuousOn (fun z : ℝ×ℝ => F (planePoint z.1 z.2)) (Icc a b ×ˢ Icc c d) :=
    hF.comp planePoint_continuous.continuousOn
      (fun z hz => rect_point hz.1 hz.2)
  exact HC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem area_xy {F : Plane → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hab : a < b) (hcd : c < d) :
    areaIntegral F a b c d = ∫ x in a..b, ∫ y in c..d, F (planePoint x y) := by
  rw [areaIntegral,setIntegral_prod _ (area_integrable hF)]
  simp_rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hcd.le,
    ← integral_Icc_eq_integral_Ioc]

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem area_yx {F : Plane → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hab : a < b) (hcd : c < d) :
    areaIntegral F a b c d = ∫ y in c..d, ∫ x in a..b, F (planePoint x y) := by
  have HI := area_integrable hF
  rw [IntegrableOn,← Measure.prod_restrict] at HI
  rw [areaIntegral,← Measure.prod_restrict,integral_prod_symm _ HI]
  simp_rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hcd.le,
    ← integral_Icc_eq_integral_Ioc]

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem area_sub {F G : Plane → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (rect a b c d)) (hG : ContinuousOn G (rect a b c d)) :
    areaIntegral (F-G) a b c d = areaIntegral F a b c d - areaIntegral G a b c d := by
  unfold areaIntegral
  exact integral_sub (area_integrable hF) (area_integrable hG)

/-- Math Workspace anchor: h-90ef8ac82d2ad873
The full original closed-rectangle Green–Stokes theorem first in its
scalar coefficient form. All boundary values are the actual ones. -/
theorem green_stokes_scalar {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (hab : a < b) (hcd : c < d) :
    boundaryIntegral P Q a b c d =
      areaIntegral (D.Qpartial 0 - D.Ppartial 1) a b c d := by
  have hPa := (continuous_sliceX D.Pcontinuous (left_mem_Icc.mpr hcd.le)).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hPb := (continuous_sliceX D.Pcontinuous (right_mem_Icc.mpr hcd.le)).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hQa := (continuous_sliceY D.Qcontinuous (left_mem_Icc.mpr hab.le)).intervalIntegrable_of_Icc (μ := volume) hcd.le
  have hQb := (continuous_sliceY D.Qcontinuous (right_mem_Icc.mpr hab.le)).intervalIntegrable_of_Icc (μ := volume) hcd.le
  rw [boundary_four_edges,intervalIntegral.integral_symm a b,intervalIntegral.integral_symm c d,
    area_sub (D.Qpartial_continuous 0) (D.Ppartial_continuous 1),
    area_yx (D.Qpartial_continuous 0) hab hcd,area_xy (D.Ppartial_continuous 1) hab hcd,
    integral_horizontal_FTC D hab hcd,integral_vertical_FTC D hab hcd,
    intervalIntegral.integral_sub hQb hQa,intervalIntegral.integral_sub hPb hPa]
  ring

/-- The actual continuous extension of the interior two-form, not merely
a scalar defined separately from the exterior derivative. -/
noncomputable def exteriorExtension {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) : KForm (M:=Plane) (n:=2) 2 :=
  fun p => (D.Qpartial 0 p - D.Ppartial 1 p) • wedgeTwo (dx0 p) (dy1 p)

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem exteriorExtension_interior {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) {p : Plane} (hp : p ∈ rectInterior a b c d) :
    exteriorExtension D p = exterior (planeForm P Q) p := by
  rw [exteriorExtension,planar_C1_exterior P Q (rectInterior_open a b c d) D.Pinterior D.Qinterior hp,
    D.Qpartial_eq _ hp 0,D.Ppartial_eq _ hp 1]

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem exteriorExtension_coefficient {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (p : Plane) :
    exteriorExtension D p ![coordBasis xy_mem (xy_source p) 0,coordBasis xy_mem (xy_source p) 1] =
      D.Qpartial 0 p - D.Ppartial 1 p := by
  simp [exteriorExtension,AlternatingMap.smul_apply,smul_eq_mul,wedgeTwo_apply,dx0,dy1,dx_on_basis]

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem exteriorExtension_continuous {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) :
    ContinuousOn (fun p => exteriorExtension D p
      ![coordBasis xy_mem (xy_source p) 0,coordBasis xy_mem (xy_source p) 1]) (rect a b c d) := by
  simpa only [exteriorExtension_coefficient] using (D.Qpartial_continuous 0).sub (D.Ppartial_continuous 1)

noncomputable def integrateTwoForm (A : KForm (M:=Plane) (n:=2) 2) (a b c d : ℝ) : ℝ :=
  areaIntegral (fun p => A p ![coordBasis xy_mem (xy_source p) 0,coordBasis xy_mem (xy_source p) 1]) a b c d

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem rectangle_green_stokes {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (hab : a < b) (hcd : c < d) :
    boundaryIntegral P Q a b c d = areaIntegral (D.Qpartial 0 - D.Ppartial 1) a b c d ∧
    boundaryIntegral P Q a b c d = integrateTwoForm (exteriorExtension D) a b c d := by
  have H := green_stokes_scalar D hab hcd
  refine ⟨H,?_⟩
  simpa only [integrateTwoForm,exteriorExtension_coefficient,Pi.sub_apply] using H

/-- The source's important sufficient condition: actual restrictions of
C¹ functions defined on any open neighborhood of the entire closed rectangle. -/
noncomputable def RectData.ofNeighborhood {P Q : Plane → ℝ} {a b c d : ℝ} {U : Set Plane}
    (hu : IsOpen U) (hR : rect a b c d ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    RectData a b c d P Q where
  Pcontinuous := hP.continuousOn.mono hR
  Qcontinuous := hQ.continuousOn.mono hR
  Pinterior := hP.mono ((rectInterior_subset a b c d).trans hR)
  Qinterior := hQ.mono ((rectInterior_subset a b c d).trans hR)
  Ppartial := fun i p => fderiv ℝ P p (unitVec i)
  Qpartial := fun i p => fderiv ℝ Q p (unitVec i)
  Ppartial_continuous := fun i =>
    (((hP.fderiv_of_isOpen hu (m:=0) (by norm_num)).clm_apply contDiffOn_const).continuousOn).mono hR
  Qpartial_continuous := fun i =>
    (((hQ.fderiv_of_isOpen hu (m:=0) (by norm_num)).clm_apply contDiffOn_const).continuousOn).mono hR
  Ppartial_eq := fun _ _ _ => rfl
  Qpartial_eq := fun _ _ _ => rfl

noncomputable def reverseBoundaryIntegral (P Q : Plane → ℝ) (a b c d : ℝ) : ℝ :=
  edgeIntegral P Q (planePoint a c) (planePoint a d) +
  edgeIntegral P Q (planePoint a d) (planePoint b d) +
  edgeIntegral P Q (planePoint b d) (planePoint b c) +
  edgeIntegral P Q (planePoint b c) (planePoint a c)

/-- Math Workspace anchor: h-90ef8ac82d2ad873
Reversing the boundary reverses its actual integral, not the two-form. -/
theorem reverse_boundary (P Q : Plane → ℝ) (a b c d : ℝ) :
    reverseBoundaryIntegral P Q a b c d = -boundaryIntegral P Q a b c d := by
  simp only [reverseBoundaryIntegral,boundary_four_edges,edgeIntegral_horizontal,edgeIntegral_vertical]
  simp_rw [intervalIntegral.integral_symm a b,intervalIntegral.integral_symm c d]
  ring

/-- Math Workspace anchor: h-90ef8ac82d2ad873 -/
theorem reverse_green_stokes {P Q : Plane → ℝ} {a b c d : ℝ}
    (D : RectData a b c d P Q) (hab : a < b) (hcd : c < d) :
    reverseBoundaryIntegral P Q a b c d = -integrateTwoForm (exteriorExtension D) a b c d := by
  rw [reverse_boundary,(rectangle_green_stokes D hab hcd).2]

end MathLibrary.DifferentialGeometry.RectangleGreenStokes
