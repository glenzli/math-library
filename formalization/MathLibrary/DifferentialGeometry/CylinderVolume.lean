import MathLibrary.DifferentialGeometry.FlatTorusCut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace MathLibrary.DifferentialGeometry.CylinderVolume
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace MeasureTheory Bundle
open scoped Topology ContDiff BigOperators InnerProductSpace Real ENNReal
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.CotangentOneForms (planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.FlatCylinderCut
open MathLibrary.DifferentialGeometry.FlatTorusCut (radiusScale period_equiv planePoint_norm scale_cancel_right)
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (quarterTurn_norm integral_derivWithin_closed)
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.FlatJacobi

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Icyl" => 𝓘(ℝ,Model)

/-- a is the physical half-period; the real angle of the embedded
unit circle is π/a times the physical arc coordinate. -/
def physicalPoint (a z x : ℝ) : FlatCylinder :=
  cylinderPoint z (Real.pi/a*x)

def quotientCylinderSized (a : ℝ) (ha : 0<a) : AddCircle (2*a) × ℝ ≃ₜ FlatCylinder :=
  ((AddCircle.homeomorphCircle (show 2*a≠0 by positivity)).trans normalizedHomeo.symm).prodCongr
    (Homeomorph.refl ℝ) |>.trans (Homeomorph.prodComm _ _)

theorem quotientCylinderSized_apply (a : ℝ) (ha : 0<a) (x z : ℝ) :
    quotientCylinderSized a ha ((x:AddCircle (2*a)),z)=physicalPoint a z x := by
  apply Prod.ext
  · rfl
  · apply normalizedHomeo.injective
    change normalizedHomeo (normalizedHomeo.symm (AddCircle.homeomorphCircle _ x))=
      normalizedHomeo (circleParam 1 (Real.pi/a*x))
    rw [normalizedHomeo.apply_symm_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    change Circle.exp (2*Real.pi/(2*a)*x)=normalized 1 (circleParam 1 (Real.pi/a*x))
    rw [normalized_param]
    congr 1
    field_simp

theorem physicalPoint_eq (a : ℝ) (ha : 0<a) (z x y : ℝ) :
    physicalPoint a z x=physicalPoint a z y ↔ ∃ k : ℤ, x=y+k*(2*a) := by
  rw [physicalPoint,physicalPoint]
  constructor
  · intro H
    have HH := congrArg angleCircle H
    simp only [cylinderPoint_angle] at HH
    exact (period_equiv a ha x y).mp HH
  · intro H
    have HH := (period_equiv a ha x y).mpr H
    apply Prod.ext
    · rfl
    apply normalized_injective 1
    simpa only [cylinderPoint,normalized_param] using HH

/-- The actual product metric in the embedded circle realization,
with the precise arc scale (a/π)². -/
def scaledInner (a : ℝ) (p : FlatCylinder) (u v : TangentSpace Icyl p) : ℝ :=
  (fun x y : ℝ => x*y) (mfderiv Icyl 𝓘(ℝ) height p u) (mfderiv Icyl 𝓘(ℝ) height p v) +
    radiusScale a^2 * @inner ℝ Plane _ (mfderiv Icyl (𝓘(ℝ,Plane)) ambientCircle p u)
      (mfderiv Icyl (𝓘(ℝ,Plane)) ambientCircle p v)

theorem scaledInner_read (a : ℝ) (p : FlatCylinder) (u v : TangentSpace Icyl p) :
    scaledInner a p u v=u.1*v.1+radiusScale a^2*(u.2 0*v.2 0) := by
  rw [scaledInner,height_derivative,circle_derivative,circle_derivative]
  simp [real_inner_smul_left,real_inner_smul_right,quarterTurn_norm]
  change u.1*v.1+radiusScale a^2*(v.2 0*u.2 0)=u.1*v.1+radiusScale a^2*(u.2 0*v.2 0)
  ring

theorem scaledInner_positive (a : ℝ) (ha : 0<a) (p : FlatCylinder) (v : TangentSpace Icyl p)
    (hv : v≠0) : 0<scaledInner a p v v := by
  have hs : 0<radiusScale a := div_pos ha Real.pi_pos
  rw [scaledInner_read]
  by_contra! H
  have h1 : v.1=0 := by nlinarith [sq_nonneg v.1,mul_nonneg (sq_nonneg (radiusScale a)) (sq_nonneg (v.2 0))]
  have h2 : v.2 0=0 := by
    have HH : radiusScale a^2 * (v.2 0)^2 ≤ 0 := by nlinarith
    by_contra hn
    exact (not_lt_of_ge HH) (mul_pos (sq_pos_of_pos hs) (sq_pos_of_ne_zero hn))
  apply hv
  apply Prod.ext h1
  change v.2=0
  rw [← axisPoint_eta v.2,h2]
  simp [axisPoint]

def physicalSpeed (a : ℝ) (γ : ℝ→FlatCylinder) (l r t : ℝ) : ℝ :=
  Real.sqrt (derivWithin (height ∘ γ) (Icc l r) t ^ 2 +
    radiusScale a^2*‖derivWithin (ambientCircle ∘ γ) (Icc l r) t‖^2)

theorem physicalSpeed_actual (a : ℝ) {γ : ℝ→FlatCylinder} {l r t : ℝ}
    (hlr : l<r) (hγ : ContMDiffOn 𝓘(ℝ) Icyl 1 γ (Icc l r)) (ht : t∈Icc l r) :
    physicalSpeed a γ l r t=Real.sqrt (scaledInner a (γ t)
      (mfderivWithin 𝓘(ℝ) Icyl γ (Icc l r) t 1)
      (mfderivWithin 𝓘(ℝ) Icyl γ (Icc l r) t 1)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc l r) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hlr t ht
  have hr := mfderiv_comp_mfderivWithin t ((height_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  have hc := mfderiv_comp_mfderivWithin t ((ambientCircle_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [mfderivWithin_eq_fderivWithin] at hr hc
  have hr' := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hr
  have hc' := congrArg (fun A : ℝ →L[ℝ] Plane => A 1) hc
  dsimp only at hr' hc'
  rw [fderivWithin_derivWithin] at hr' hc'
  change _ = mfderiv Icyl 𝓘(ℝ) height (γ t) (mfderivWithin 𝓘(ℝ) Icyl γ (Icc l r) t 1) at hr'
  change _ = mfderiv Icyl (𝓘(ℝ,Plane)) ambientCircle (γ t) (mfderivWithin 𝓘(ℝ) Icyl γ (Icc l r) t 1) at hc'
  unfold physicalSpeed scaledInner
  rw [← hr',← hc',real_inner_self_eq_norm_sq]
  ring_nf

def physicalLift (a : ℝ) (γ : ℝ→FlatCylinder) (θ : ℝ→ℝ) (t : ℝ) : Plane :=
  planePoint (height (γ t)) (radiusScale a*θ t)

theorem physicalLift_c1 (a : ℝ) {γ : ℝ→FlatCylinder} {l r : ℝ} {θ : ℝ→ℝ}
    (H : IsAngleLift γ l r θ) (hγ : ContMDiffOn 𝓘(ℝ) Icyl 1 γ (Icc l r)) :
    ContDiffOn ℝ 1 (physicalLift a γ θ) (Icc l r) := by
  have H₁ := height_curve_c1 hγ
  have H₂ : ContDiffOn ℝ 1 (fun t => radiusScale a*θ t) (Icc l r) :=
    contDiffOn_const.mul (lift_closed_c1 H hγ)
  unfold physicalLift planePoint
  exact (H₁.smul contDiffOn_const).add (H₂.smul contDiffOn_const)

theorem physicalLift_derivative (a : ℝ) {γ : ℝ→FlatCylinder} {l r t : ℝ} {θ : ℝ→ℝ}
    (hlr : l<r) (H : IsAngleLift γ l r θ)
    (hγ : ContMDiffOn 𝓘(ℝ) Icyl 1 γ (Icc l r)) (ht : t∈Icc l r) :
    derivWithin (physicalLift a γ θ) (Icc l r) t =
      planePoint (derivWithin (height ∘ γ) (Icc l r) t)
        (radiusScale a*derivWithin θ (Icc l r) t) := by
  have Hh : HasDerivWithinAt (height ∘ γ) _ (Icc l r) t :=
    ((height_curve_c1 hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have Hθ : HasDerivWithinAt θ _ (Icc l r) t :=
    ((lift_closed_c1 H hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have HH := (Hh.smul_const (planeSingle 0 1)).add
    ((Hθ.const_mul (radiusScale a)).smul_const (planeSingle 1 1))
  exact HH.derivWithin (uniqueDiffOn_Icc hlr t ht)

theorem physicalSpeed_lift (a : ℝ) {γ : ℝ→FlatCylinder} {l r t : ℝ} {θ : ℝ→ℝ}
    (hlr : l<r) (H : IsAngleLift γ l r θ) (hγ : ContMDiffOn 𝓘(ℝ) Icyl 1 γ (Icc l r))
    (ht : t∈Icc l r) :
    physicalSpeed a γ l r t=‖derivWithin (physicalLift a γ θ) (Icc l r) t‖ := by
  have Hθ : HasDerivWithinAt θ (derivWithin θ (Icc l r) t) (Icc l r) t :=
    ((lift_closed_c1 H hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have Hc := (circleParam_deriv (θ t)).scomp_hasDerivWithinAt t Hθ
  have Hc' : HasDerivWithinAt (ambientCircle ∘ γ)
      (derivWithin θ (Icc l r) t • quarterTurn (circleParam 1 (θ t):Plane)) (Icc l r) t :=
    Hc.congr_of_mem (fun u hu => congrArg Subtype.val (lift_point H hu).symm) ht
  rw [physicalSpeed,Hc'.derivWithin (uniqueDiffOn_Icc hlr t ht),norm_smul,quarterTurn_norm,Real.norm_eq_abs,
    mul_one,sq_abs,physicalLift_derivative a hlr H hγ ht,planePoint_norm]
  congr 1
  ring

def physicalPieceLength (a : ℝ) (γ : ℝ→FlatCylinder) (l r : ℝ) : ℝ :=
  ∫ t in Icc l r, physicalSpeed a γ l r t

def physicalLength (a : ℝ) {γ : ℝ→FlatCylinder} {l r : ℝ} : FlatPieces γ l r→ℝ
  | .nil _ => 0
  | .cons (a:=l) (b:=m) _ _ tail => physicalPieceLength a γ l m+physicalLength a tail

theorem lift_piece_lower (a : ℝ) {γ : ℝ→FlatCylinder} {l r : ℝ} {θ : ℝ→ℝ}
    (hlr : l<r) (H : IsAngleLift γ l r θ) (hγ : ContMDiffOn 𝓘(ℝ) Icyl 1 γ (Icc l r)) :
    ‖physicalLift a γ θ r-physicalLift a γ θ l‖≤physicalPieceLength a γ l r := by
  rw [← integral_derivWithin_closed hlr (physicalLift_c1 a H hγ)]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact le_of_eq (setIntegral_congr_fun measurableSet_Icc
    (fun t ht => (physicalSpeed_lift a hlr H hγ ht).symm))

theorem lift_finite_lower (a : ℝ) {γ : ℝ→FlatCylinder} {l r : ℝ} (P : FlatPieces γ l r)
    {θ : ℝ→ℝ} (H : IsAngleLift γ l r θ) :
    ‖physicalLift a γ θ r-physicalLift a γ θ l‖≤physicalLength a P := by
  induction P with
  | nil => simp [physicalLength]
  | @cons l m r hlm hγ tail ih =>
    have hx := lift_piece_lower a hlm (H.restrict (Icc_subset_Icc_right (flatPieces_order tail))) hγ
    have hy := ih (H.restrict (Icc_subset_Icc_left hlm.le))
    let F := physicalLift a γ θ
    change ‖F r-F l‖≤physicalPieceLength a γ l m+physicalLength a tail
    calc
      _ = ‖(F m-F l)+(F r-F m)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hx hy

theorem coe_winding (a x : ℝ) (k : ℤ) :
    ((x+(k:ℝ)*(2*a):ℝ):AddCircle (2*a))=(x:AddCircle (2*a)) := by
  rw [AddCircle.coe_add,← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,add_zero]

theorem quotient_norm_le (a x : ℝ) : ‖(x:AddCircle (2*a))‖≤|x| := by
  exact (QuotientAddGroup.norm_mk_le_norm (S:=AddSubgroup.zmultiples (2*a)) (m:=x)).trans_eq (Real.norm_eq_abs _)

theorem lift_endpoint_difference (a : ℝ) (ha : 0<a) {γ : ℝ→FlatCylinder} {l r : ℝ}
    (P : FlatPieces γ l r) (hlr : l<r) (h x₀ z x : ℝ)
    (hp : γ l=physicalPoint a h x₀) (hq : γ r=physicalPoint a (h+z) (x₀+x)) :
    ∃ k : ℤ, ‖planePoint z (x+(k:ℝ)*(2*a))‖≤physicalLength a P := by
  obtain ⟨θ,H,Hθ⟩ := angleLift_exists hlr (flatPieces_continuous P)
    (by rw [hp,physicalPoint,cylinderPoint_angle])
  obtain ⟨k,hk⟩ := lift_endpoint H hlr.le (by simpa [physicalPoint] using hq)
  have H₀ : physicalLift a γ θ l=planePoint h x₀ := by
    rw [physicalLift,hp,Hθ,scale_cancel_right a ha]
    rfl
  have H₁ : physicalLift a γ θ r=planePoint (h+z) (x₀+x+(k:ℝ)*(2*a)) := by
    rw [physicalLift,hq,hk,mul_add,scale_cancel_right a ha]
    have hs : radiusScale a*((k:ℝ)*(2*Real.pi))=(k:ℝ)*(2*a) := by
      unfold radiusScale
      field_simp [Real.pi_ne_zero]
    rw [hs]
    rfl
  have HH : planePoint (h+z) (x₀+x+(k:ℝ)*(2*a))-planePoint h x₀=
      planePoint z (x+(k:ℝ)*(2*a)) := by
    ext i
    fin_cases i
    · simp [planePoint,planeSingle]
    · simp [planePoint,planeSingle]
      ring
  refine ⟨k,?_⟩
  simpa only [H₀,H₁,HH] using lift_finite_lower a P H

def straightPath (a h x₀ z x t : ℝ) : FlatCylinder :=
  physicalPoint a (h+t*z) (x₀+t*x)

theorem straight_smooth (a h x₀ z x : ℝ) :
    ContMDiff 𝓘(ℝ) Icyl ∞ (straightPath a h x₀ z x) := by
  have H₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => h+t*z) := by
    apply ContDiff.contMDiff
    fun_prop
  have H₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => Real.pi/a*(x₀+t*x)) := by
    apply ContDiff.contMDiff
    fun_prop
  rw [modelWithCornersSelf_prod]
  exact H₁.prodMk ((circleParam_smooth 1).comp H₂)

theorem straight_lift (a h x₀ z x l r : ℝ) :
    IsAngleLift (straightPath a h x₀ z x) l r (fun t => Real.pi/a*(x₀+t*x)) := by
  constructor
  · fun_prop
  · intro t _
    exact (cylinderPoint_angle _ _).symm

theorem straight_speed (a : ℝ) (ha : 0<a) (h x₀ z x : ℝ) {l r t : ℝ}
    (hlr : l<r) (ht : t∈Icc l r) :
    physicalSpeed a (straightPath a h x₀ z x) l r t=‖planePoint z x‖ := by
  rw [physicalSpeed_lift a hlr (straight_lift a h x₀ z x l r)
    ((straight_smooth a h x₀ z x).of_le (by simp)).contMDiffOn ht]
  have H : physicalLift a (straightPath a h x₀ z x) (fun u => Real.pi/a*(x₀+u*x)) =
      (fun u => planePoint h x₀ + u • planePoint z x) := by
    funext u
    rw [physicalLift,scale_cancel_right a ha]
    change planePoint (h+u*z) (x₀+u*x)=_
    ext i
    fin_cases i <;> simp [planePoint,planeSingle]
  rw [H,(((hasDerivAt_id' t).smul_const (planePoint z x)).const_add (planePoint h x₀)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hlr t ht)]
  simp

def straightPieces (a h x₀ z x : ℝ) : FlatPieces (straightPath a h x₀ z x) 0 1 :=
  .cons zero_lt_one ((straight_smooth a h x₀ z x).of_le (by simp)).contMDiffOn (.nil 1)

theorem straight_length (a : ℝ) (ha : 0<a) (h x₀ z x : ℝ) :
    physicalLength a (straightPieces a h x₀ z x)=‖planePoint z x‖ := by
  change physicalPieceLength a (straightPath a h x₀ z x) 0 1+0=_
  rw [add_zero,physicalPieceLength]
  calc
    _ = ∫ t in Icc (0:ℝ) 1, ‖planePoint z x‖ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact straight_speed a ha h x₀ z x zero_lt_one ht
    _ = _ := by simp

def lengthSet (a : ℝ) (p q : FlatCylinder) : Set ℝ :=
  {u | ∃ (γ : ℝ→FlatCylinder) (l r : ℝ) (P : FlatPieces γ l r), γ l=p ∧ γ r=q ∧ physicalLength a P=u}

def distance (a : ℝ) (p q : FlatCylinder) : ℝ := sInf (lengthSet a p q)

/-- Genuine shortest length among all original finite-piece competitors. -/
theorem distance_formula (a : ℝ) (ha : 0<a) (h x₀ z x : ℝ) :
    distance a (physicalPoint a h x₀) (physicalPoint a (h+z) (x₀+x)) =
      Real.sqrt (z^2+‖(x:AddCircle (2*a))‖^2) := by
  let S := lengthSet a (physicalPoint a h x₀) (physicalPoint a (h+z) (x₀+x))
  let d := Real.sqrt (z^2+‖(x:AddCircle (2*a))‖^2)
  have hlower : ∀ r∈S, d≤r := by
    rintro v ⟨γ,l,r,P,hp,hq,rfl⟩
    by_cases H : l=r
    · subst r
      have HE := hp.symm.trans hq
      have hz : z=0 := by have he := congrArg Prod.fst HE; change h=h+z at he; linarith
      have hx : (x:AddCircle (2*a))=0 := by
        rw [hz,add_zero] at HE
        obtain ⟨k,hk⟩ := (physicalPoint_eq a ha h (x₀+x) x₀).mp HE.symm
        have hx : x=(k:ℝ)*(2*a) := by linarith
        rw [hx,← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
      change d≤physicalLength a P
      cases P with
      | nil => simp [physicalLength,d,hz,hx]
      | cons hl hγ tail => exact False.elim (not_lt_of_ge (flatPieces_order tail) hl)
    · obtain ⟨k,hk⟩ := lift_endpoint_difference a ha P (lt_of_le_of_ne (flatPieces_order P) H) h x₀ z x hp hq
      rw [planePoint_norm] at hk
      have Hn := quotient_norm_le a (x+(k:ℝ)*(2*a))
      rw [coe_winding] at Hn
      exact (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x:AddCircle (2*a)),abs_nonneg (x+(k:ℝ)*(2*a)),sq_abs (x+(k:ℝ)*(2*a))])).trans hk
  let k : ℤ := -(round ((2*a)⁻¹*x))
  let y := x+(k:ℝ)*(2*a)
  have hy : |y|=‖(x:AddCircle (2*a))‖ := by
    rw [AddCircle.norm_eq]
    simp only [y,k,Int.cast_neg]
    congr 1
    ring
  have hstart : straightPath a h x₀ z y 0=physicalPoint a h x₀ := by simp [straightPath]
  have hend : straightPath a h x₀ z y 1=physicalPoint a (h+z) (x₀+x) := by
    simp only [straightPath,one_mul]
    apply (physicalPoint_eq a ha _ _ _).mpr
    exact ⟨k,by unfold y; ring⟩
  have hmem : d∈S := ⟨straightPath a h x₀ z y,0,1,straightPieces a h x₀ z y,hstart,hend,by
    rw [straight_length a ha,planePoint_norm,← sq_abs y,hy]⟩
  exact le_antisymm (csInf_le ⟨d,hlower⟩ hmem) (le_csInf ⟨_,hmem⟩ hlower)

/-- Verify the actual metric in the physical covering coordinates.
In the already verified local angular covering chart, physical vector
u has angular rate π/a times its second component. The displayed
pairing therefore is exactly the Euclidean dot product in physical
coordinates, at every point of that cover. -/
theorem physicalCover_metric (a : ℝ) (ha : 0<a)
    (q : ↥(flatDomain 2)) (u v : Plane) :
    scaledInner a (planarCover q)
      (nativeTangentEquiv (planarCover q) (coverTangentEquiv q
        ((coordinateLinearEquiv coordinates_mem (coordinates_source q)).symm
          (planePoint (u 0) (Real.pi/a*u 1)))))
      (nativeTangentEquiv (planarCover q) (coverTangentEquiv q
        ((coordinateLinearEquiv coordinates_mem (coordinates_source q)).symm
          (planePoint (v 0) (Real.pi/a*v 1))))) =
      u 0*v 0+u 1*v 1 := by
  rw [coverTangentEquiv_actual,coverTangentEquiv_actual,scaledInner_read,
    planarCover_differential,planarCover_differential,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change planePoint (u 0) (Real.pi/a*u 1) 0*planePoint (v 0) (Real.pi/a*v 1) 0+
    radiusScale a^2*(axisPoint (planePoint (u 0) (Real.pi/a*u 1) 1) 0*
      axisPoint (planePoint (v 0) (Real.pi/a*v 1) 1) 0)=_
  have H₁ := scale_cancel_right a ha (u 1)
  have H₂ := scale_cancel_right a ha (v 1)
  simp [planePoint,planeSingle]
  calc
    _ = (radiusScale a*(Real.pi/a*u 1))*(radiusScale a*(Real.pi/a*v 1)) := by ring
    _ = _ := by rw [H₁,H₂]

/-- Projected rays are actual geodesics: in genuine angular charts
their coordinates are affine and the metric is constant. -/
theorem physical_local_chart (a h x₀ z x t u : ℝ)
    (hu : |Real.pi/a*(u*x-t*x)|<Real.pi/2) :
    cylinderChart (straightPath a h x₀ z x t) (straightPath a h x₀ z x u)=
      (h+u*z,axisPoint (Real.pi/a*(u*x-t*x))) := by
  have H : |Real.pi/a*(x₀+u*x)-Real.pi/a*(x₀+t*x)|<Real.pi/2 := by
    convert hu using 2
    ring
  have he := circleParam_local_coordinate _ _ H
  apply Prod.ext
  · rfl
  change angleForward 1 (circleParam 1 (Real.pi/a*(x₀+t*x)))
    (circleParam 1 (Real.pi/a*(x₀+u*x)))=_
  rw [he]
  congr 1
  ring

theorem physical_ray_local_affine (a h x₀ z x t : ℝ) :
    (fun u : ℝ => cylinderChart (straightPath a h x₀ z x t) (straightPath a h x₀ z x u)) =ᶠ[𝓝 t]
      (fun u => (h+u*z,axisPoint (Real.pi/a*(u*x-t*x)))) := by
  have hc : ContinuousAt (fun u : ℝ => |Real.pi/a*(u*x-t*x)|) t := by fun_prop
  have H : ∀ᶠ u in 𝓝 t, |Real.pi/a*(u*x-t*x)|<Real.pi/2 := by
    apply hc.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
    simp [Real.pi_pos]
  filter_upwards [H] with u hu
  exact physical_local_chart a h x₀ z x t u hu

theorem physical_ray_acceleration (a h x₀ z x t : ℝ) :
    deriv (deriv (fun u : ℝ => cylinderChart (straightPath a h x₀ z x t)
      (straightPath a h x₀ z x u))) t=0 := by
  rw [(physical_ray_local_affine a h x₀ z x t).deriv.deriv_eq]
  have H (u : ℝ) : HasDerivAt
      (fun w : ℝ => (h+w*z,axisPoint (Real.pi/a*(w*x-t*x))))
      (z,axisPoint (Real.pi/a*x)) u := by
    have H₁ : HasDerivAt (fun w : ℝ => h+w*z) z u := by
      simpa using ((hasDerivAt_id' u).mul_const z).const_add h
    have H₂ : HasDerivAt (fun w : ℝ => Real.pi/a*(w*x-t*x)) (Real.pi/a*x) u := by
      simpa using (((hasDerivAt_id' u).mul_const x).sub_const (t*x)).const_mul (Real.pi/a)
    have H₃ : HasDerivAt (fun w : ℝ => axisPoint (Real.pi/a*(w*x-t*x)))
        (axisPoint (Real.pi/a*x)) u := by
      exact H₂.smul_const _
    exact H₁.prodMk H₃
  rw [show deriv (fun u : ℝ => (h+u*z,axisPoint (Real.pi/a*(u*x-t*x))))=
      fun _ : ℝ => (z,axisPoint (Real.pi/a*x)) from funext fun u => (H u).deriv]
  simp

theorem ray_minimal_iff (a : ℝ) (ha : 0<a) (h x₀ z x : ℝ)
    (hunit : z^2+x^2=1) (t : ℝ) (ht : 0≤t) :
    distance a (physicalPoint a h x₀) (straightPath a h x₀ z x t)=t ↔ |t*x|≤a := by
  rw [straightPath,distance_formula a ha]
  have H : (t*z)^2+(t*x)^2=t^2 := by nlinarith [congrArg (fun y : ℝ => t^2*y) hunit]
  constructor
  · intro he
    have hn := Real.sq_sqrt (show 0≤(t*z)^2+‖((t*x:ℝ):AddCircle (2*a))‖^2 by positivity)
    rw [he] at hn
    have hs : ‖((t*x:ℝ):AddCircle (2*a))‖=|t*x| := by
      nlinarith [norm_nonneg ((t*x:ℝ):AddCircle (2*a)),abs_nonneg (t*x),sq_abs (t*x)]
    have hh := (AddCircle.norm_coe_eq_abs_iff (2*a) (by positivity : 2*a≠0)).mp hs
    rwa [abs_of_pos (show 0<2*a by positivity),show 2*a/2=a by ring] at hh
  · intro hh
    have he : ‖((t*x:ℝ):AddCircle (2*a))‖=|t*x| :=
      (AddCircle.norm_coe_eq_abs_iff (2*a) (by positivity : 2*a≠0)).mpr (by
        rw [abs_of_pos (show 0<2*a by positivity)]; linarith)
    rw [he,sq_abs,H,Real.sqrt_sq ht]

theorem ray_unit_speed (a : ℝ) (ha : 0<a) (h x₀ z x : ℝ)
    (hunit : z^2+x^2=1) {l r t : ℝ} (hlr : l<r) (ht : t∈Icc l r) :
    physicalSpeed a (straightPath a h x₀ z x) l r t=1 := by
  rw [straight_speed a ha h x₀ z x hlr ht,planePoint_norm,hunit,Real.sqrt_one]

/-- Actual definition of the cut time as the supremum of all
nonnegative times at which the unit-speed ray remains shortest. -/
def cutTime (a h x₀ z x : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {t : ℝ | 0≤t ∧ distance a (physicalPoint a h x₀)
    (straightPath a h x₀ z x t)=t})

theorem cutTime_formula (a : ℝ) (ha : 0<a) (h x₀ z x : ℝ) (hunit : z^2+x^2=1) :
    cutTime a h x₀ z x = if x=0 then ⊤ else ENNReal.ofReal (a/|x|) := by
  unfold cutTime
  split_ifs with hx
  · apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    rw [ENNReal.coe_nnreal_eq]
    apply le_sSup
    refine ⟨(r:ℝ),⟨r.coe_nonneg,?_⟩,rfl⟩
    apply (ray_minimal_iff a ha h x₀ z x hunit (r:ℝ) r.coe_nonneg).mpr
    simpa [hx] using ha.le
  · have hab := abs_pos.mpr hx
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨t,⟨ht,he⟩,rfl⟩
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ hab).mpr
      have H := (ray_minimal_iff a ha h x₀ z x hunit t ht).mp he
      rwa [abs_mul,abs_of_nonneg ht] at H
    · apply le_sSup
      refine ⟨a/|x|,⟨(div_pos ha hab).le,?_⟩,rfl⟩
      apply (ray_minimal_iff a ha h x₀ z x hunit _ (div_pos ha hab).le).mpr
      rw [abs_mul,abs_of_nonneg (div_pos ha hab).le,div_mul_cancel₀ _ hab.ne']

/-- The physical product distance formula on the literal quotient, proved
from lengths in the actual embedded realization above. -/
def quotientDistance (a : ℝ) (p q : AddCircle (2*a) × ℝ) : ℝ :=
  Real.sqrt ((q.2-p.2)^2+‖q.1-p.1‖^2)

theorem quotientDistance_eq (a : ℝ) (ha : 0<a) (p q : AddCircle (2*a) × ℝ) :
    distance a (quotientCylinderSized a ha p) (quotientCylinderSized a ha q)=quotientDistance a p q := by
  obtain ⟨p,h⟩ := p
  obtain ⟨q,z⟩ := q
  obtain ⟨x₀⟩ := p
  obtain ⟨x⟩ := q
  change distance a (quotientCylinderSized a ha ((x₀:AddCircle (2*a)),h))
    (quotientCylinderSized a ha ((x:AddCircle (2*a)),z))=_
  rw [quotientCylinderSized_apply,quotientCylinderSized_apply]
  have he : physicalPoint a z x=physicalPoint a (h+(z-h)) (x₀+(x-x₀)) := by
    congr 1 <;> ring
  rw [he,distance_formula a ha,quotientDistance,AddCircle.coe_sub]
  rfl

/-- The actual open metric ball in the product quotient. -/
def quotientBall (a : ℝ) (p : AddCircle (2*a) × ℝ) (r : ℝ) : Set (AddCircle (2*a) × ℝ) :=
  {q | quotientDistance a p q<r}

theorem quotientBall_measurable (a : ℝ) (p : AddCircle (2*a) × ℝ) (r : ℝ) :
    MeasurableSet (quotientBall a p r) := by
  have H : Continuous (quotientDistance a p) := by unfold quotientDistance; fun_prop
  exact (isOpen_lt H continuous_const).measurableSet

/-- Genuine product Riemannian volume in the physical quotient:
Mathlib's circle Haar measure is normalized to the physical period
and is the pushforward of Lebesgue measure on every fundamental interval. -/
def volumeMeasure (a : ℝ) [Fact (0<2*a)] : Measure (AddCircle (2*a) × ℝ) :=
  (volume : Measure (AddCircle (2*a))).prod (volume : Measure ℝ)

theorem volumeMeasure_fundamental (a : ℝ) [Fact (0<2*a)] (c : ℝ) :
    Measure.map (Prod.map (fun x : ℝ => (x:AddCircle (2*a))) id)
      ((volume.restrict (Ioc c (c+2*a))).prod (volume : Measure ℝ))=volumeMeasure a := by
  rw [← Measure.map_prod_map _ _ AddCircle.measurable_mk' measurable_id,
    (AddCircle.measurePreserving_mk (2*a) c).map_eq,Measure.map_id,volumeMeasure]

def ballArea (a : ℝ) [Fact (0<2*a)] (p : AddCircle (2*a) × ℝ) (r : ℝ) : ℝ :=
  (volumeMeasure a (quotientBall a p r)).toReal

def sectionHeight (a : ℝ) (p : AddCircle (2*a) × ℝ) (r : ℝ) (x : AddCircle (2*a)) : ℝ :=
  Real.sqrt (r^2-‖x-p.1‖^2)

theorem section_height_eq (a : ℝ) (ha : 0<a) (p : AddCircle (2*a) × ℝ)
    (r : ℝ) (hr : a<r) (x : AddCircle (2*a)) :
    (Prod.mk x) ⁻¹' quotientBall a p r=Ioo (p.2-sectionHeight a p r x) (p.2+sectionHeight a p r x) := by
  have H := AddCircle.norm_le_half_period (2*a) (x:=x-p.1) (by positivity : 2*a≠0)
  rw [abs_of_pos (show 0<2*a by positivity),show 2*a/2=a by ring] at H
  have Hn := norm_nonneg (x-p.1)
  have Hr : 0<r := ha.trans hr
  have Hpos : 0<r^2-‖x-p.1‖^2 := by nlinarith
  have Hs : (sectionHeight a p r x)^2=r^2-‖x-p.1‖^2 := Real.sq_sqrt Hpos.le
  have Hsn : 0≤sectionHeight a p r x := Real.sqrt_nonneg _
  ext y
  change Real.sqrt ((y-p.2)^2+‖x-p.1‖^2)<r ↔
    p.2-sectionHeight a p r x<y ∧ y<p.2+sectionHeight a p r x
  rw [Real.sqrt_lt (by positivity) Hr.le]
  have he : (y-p.2)^2+‖x-p.1‖^2<r^2 ↔ |y-p.2|<sectionHeight a p r x := by
    rw [← sq_lt_sq₀ (abs_nonneg _) Hsn,sq_abs,Hs]
    constructor <;> intro hh <;> linarith
  rw [he,abs_lt]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem section_measure (a : ℝ) (ha : 0<a) [Fact (0<2*a)] (p : AddCircle (2*a) × ℝ)
    (r : ℝ) (hr : a<r) (x : AddCircle (2*a)) :
    (volume : Measure ℝ) ((Prod.mk x) ⁻¹' quotientBall a p r) =
      ENNReal.ofReal (2*sectionHeight a p r x) := by
  rw [section_height_eq a ha p r hr,Real.volume_Ioo]
  congr 1
  ring

theorem ballArea_fubini (a : ℝ) (ha : 0<a) [Fact (0<2*a)] (p : AddCircle (2*a) × ℝ)
    (r : ℝ) (hr : a<r) :
    ballArea a p r=∫ x : AddCircle (2*a), 2*sectionHeight a p r x := by
  have Hc : Continuous (fun x : AddCircle (2*a) => 2*sectionHeight a p r x) := by
    unfold sectionHeight
    fun_prop
  have Hi : Integrable (fun x : AddCircle (2*a) => 2*sectionHeight a p r x) volume :=
    Hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have Hn : 0≤ᵐ[(volume : Measure (AddCircle (2*a)))] (fun x => 2*sectionHeight a p r x) :=
    Eventually.of_forall (fun _ => mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  unfold ballArea volumeMeasure
  rw [Measure.prod_apply (quotientBall_measurable a p r)]
  simp_rw [section_measure a ha p r hr]
  rw [← ofReal_integral_eq_lintegral_ofReal Hi Hn,ENNReal.toReal_ofReal (integral_nonneg_of_ae Hn)]

theorem ballArea_integral (a : ℝ) (ha : 0<a) [Fact (0<2*a)] (p : AddCircle (2*a) × ℝ)
    (r : ℝ) (hr : a<r) :
    ballArea a p r=∫ x in (-a)..a, 2*Real.sqrt (r^2-x^2) := by
  obtain ⟨p,h⟩ := p
  obtain ⟨x₀⟩ := p
  rw [ballArea_fubini a ha _ r hr,← AddCircle.intervalIntegral_preimage (2*a) (x₀-a)]
  rw [show x₀-a+2*a=x₀+a by ring]
  have hl : x₀-a≤x₀+a := by linarith
  calc
    _ = ∫ x in x₀-a..x₀+a, 2*Real.sqrt (r^2-(x-x₀)^2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hl] at hx
      change 2*Real.sqrt (r^2-‖(x:AddCircle (2*a))-(x₀:AddCircle (2*a))‖^2)=_
      rw [← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff (2*a) (by positivity : 2*a≠0)).mpr
        (by rw [abs_of_pos (show 0<2*a by positivity)]; apply abs_le.mpr; constructor <;> linarith [hx.1,hx.2]),sq_abs]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right (f:=fun x : ℝ => 2*Real.sqrt (r^2-x^2)) x₀]
      congr 1 <;> ring

theorem normalized_integrand_bound (a r x : ℝ) (ha : 0<a) (hr : a<r) (hx : x∈Icc (-a) a) :
    2*Real.sqrt (1-(a/r)^2) ≤ 2*Real.sqrt (r^2-x^2)/r ∧
      2*Real.sqrt (r^2-x^2)/r≤2 := by
  have Hr : 0<r := ha.trans hr
  have H₁ : 0≤a+x := by linarith [hx.1]
  have H₂ : 0≤a-x := by linarith [hx.2]
  have Hx : x^2≤a^2 := by nlinarith [mul_nonneg H₁ H₂]
  have hs : Real.sqrt (r^2-x^2)/r=Real.sqrt (1-(x/r)^2) := by
    calc
      _ = Real.sqrt ((r^2-x^2)/r^2) := by
        rw [Real.sqrt_div (by nlinarith : 0≤r^2-x^2),Real.sqrt_sq Hr.le]
      _ = _ := by
        congr 1
        field_simp [Hr.ne']
  have Hs : (x/r)^2≤(a/r)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right Hx (sq_nonneg r)
  rw [mul_div_assoc,hs]
  constructor
  · apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
  · have H := Real.sqrt_le_sqrt (show 1-(x/r)^2≤1 by nlinarith [sq_nonneg (x/r)])
    rw [Real.sqrt_one] at H
    linarith

theorem ballArea_ratio_bounds (a : ℝ) (ha : 0<a) [Fact (0<2*a)] (p : AddCircle (2*a) × ℝ)
    (r : ℝ) (hr : a<r) :
    4*a*Real.sqrt (1-(a/r)^2)≤ballArea a p r/r ∧ ballArea a p r/r≤4*a := by
  rw [ballArea_integral a ha p r hr,← intervalIntegral.integral_div]
  have H₁ : Continuous (fun x : ℝ => 2*Real.sqrt (r^2-x^2)/r) := by fun_prop
  have hI := H₁.intervalIntegrable (μ:=volume) (-a) a
  have hle : -a≤a := by linarith
  have HL := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (μ:=volume) (c:=2*Real.sqrt (1-(a/r)^2))) hI
    (fun x hx => (normalized_integrand_bound a r x ha hr hx).1)
  have HU := intervalIntegral.integral_mono_on hle hI
    (intervalIntegrable_const (μ:=volume) (c:=(2:ℝ)))
    (fun x hx => (normalized_integrand_bound a r x ha hr hx).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at HL HU
  constructor
  · convert HL using 1
    ring
  · convert HU using 1
    ring

theorem ballArea_ratio_limit (a : ℝ) (ha : 0<a) [Fact (0<2*a)] (p : AddCircle (2*a) × ℝ) :
    Tendsto (fun r : ℝ => ballArea a p r/r) atTop (𝓝 (4*a)) := by
  have H₀ : Tendsto (fun r : ℝ => a/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have Hl : Tendsto (fun r : ℝ => 4*a*Real.sqrt (1-(a/r)^2)) atTop (𝓝 (4*a)) := by
    simpa using (tendsto_const_nhds (x:=4*a)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub (H₀.pow 2)).sqrt
  have Hbounds : ∀ᶠ r : ℝ in atTop, a<r := eventually_gt_atTop a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' Hl tendsto_const_nhds
    (Hbounds.mono fun r hr => (ballArea_ratio_bounds a ha p r hr).1)
    (Hbounds.mono fun r hr => (ballArea_ratio_bounds a ha p r hr).2)

/-- Math Workspace anchor: h-231faf7c4743e2ad
The original complete Exercise 17.3 in physical half-period a=L/2:
actual cut time (including the vertical infinite case), exact actual
large-ball area, and limiting quotient 4a=2L, at every center. -/
theorem flat_cylinder_cut_and_volume (a : ℝ) (ha : 0<a) [Fact (0<2*a)]
    (h x₀ z x : ℝ) (hunit : z^2+x^2=1) (p : AddCircle (2*a) × ℝ) :
    cutTime a h x₀ z x=(if x=0 then ⊤ else ENNReal.ofReal (a/|x|)) ∧
    (∀ r>a, ballArea a p r=∫ y in (-a)..a, 2*Real.sqrt (r^2-y^2)) ∧
    Tendsto (fun r : ℝ => ballArea a p r/r) atTop (𝓝 (4*a)) :=
  ⟨cutTime_formula a ha h x₀ z x hunit,fun r hr => ballArea_integral a ha p r hr,
    ballArea_ratio_limit a ha p⟩

end
end MathLibrary.DifferentialGeometry.CylinderVolume
