import MathLibrary.DifferentialGeometry.ClosedSubmanifold
import MathLibrary.DifferentialGeometry.PuncturedConeMetric
import MathLibrary.DifferentialGeometry.GeodesicPlaneExamples
import Mathlib.Analysis.Normed.Module.Connected

namespace MathLibrary.DifferentialGeometry.PuncturedDistance
open Set Filter MeasureTheory Manifold Bundle Topology
open scoped Manifold Bundle ContDiff ENNReal Topology BigOperators
open MathLibrary.DifferentialGeometry.RiemannianDistance
open MathLibrary.DifferentialGeometry.MetricComparison
open MathLibrary.DifferentialGeometry.ClosedSubmanifold
  (IsInducedMetric induced_closed_length ambient_distance_le planeData plane_distance plane_inner)
open MathLibrary.DifferentialGeometry.PuncturedConeMetric
  (puncturedDomain Punctured eastPoint puncturedChart punctured_chart_mem punctured_chart_source
    punctured_chart_target embed embed_smooth embed_chart_inverse)
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples (point_x point_y plane_hasDeriv)

noncomputable section

instance punctNonempty : Nonempty Punctured := ⟨eastPoint⟩

instance punctPreconnected : PreconnectedSpace Punctured := by
  change PreconnectedSpace {p : Plane // p ∈ ({0}:Set Plane)ᶜ}
  apply isPreconnected_iff_preconnectedSpace.mp
  apply (isConnected_compl_singleton_of_one_lt_rank (E:=Plane) ?_ 0).isPreconnected
  rw [← Module.finrank_eq_rank]
  norm_num

theorem embed_ne (p : Punctured) : embed p≠0 := p.property

theorem local_chart_source (p q : Punctured) : q ∈ (chartAt Plane p).source := by
  change q ∈ ((OpenPartialHomeomorph.refl Plane).subtypeRestr ⟨p⟩).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  simp

theorem local_chart_target (p : Punctured) : (chartAt Plane p).target = (puncturedDomain : Set Plane) := by
  change ((OpenPartialHomeomorph.refl Plane).subtypeRestr _).target = _
  rw [OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_target]
  change univ ∩ _ = _
  simp [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem local_chart_inv (p : Punctured) {z : Plane} (hz : z≠0) :
    embed ((chartAt Plane p).symm z) = z :=
  (chartAt Plane p).right_inv (by rw [local_chart_target]; exact hz)

def tangentPlane {p : Punctured} (v : TangentSpace (𝓘(ℝ,Plane)) p) : Plane := v

theorem inclusion_derivative (p : Punctured) (v : TangentSpace (𝓘(ℝ,Plane)) p) :
    mfderiv (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) embed p v = tangentPlane v := by
  unfold mfderiv
  rw [if_pos (embed_smooth.contMDiffAt.mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have HE : (embed ∘ (extChartAt (𝓘(ℝ,Plane)) p).symm) =ᶠ[𝓝 (embed p)] id := by
    filter_upwards [puncturedDomain.isOpen.mem_nhds (show embed p∈puncturedDomain from p.property)] with z hz
    exact local_chart_inv p hz
  change fderiv ℝ (embed ∘ (extChartAt (𝓘(ℝ,Plane)) p).symm) (embed p) v = _
  rw [HE.fderiv_eq,fderiv_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Euclidean metric in the actual open punctured domain, all genuine
Cartesian chart transitions being the identity on the punctured set. -/
def puncturedSmoothMetric : ContMDiffRiemannianMetric (𝓘(ℝ,Plane)) ∞ Plane
    (fun p : Punctured => TangentSpace (𝓘(ℝ,Plane)) p) where
  inner _ := innerSL ℝ (E:=Plane)
  symm p v w := by
    change inner ℝ (tangentPlane v) (tangentPlane w) = inner ℝ (tangentPlane w) (tangentPlane v)
    exact real_inner_comm _ _
  pos p v hv := by
    change 0 < inner ℝ (tangentPlane v) (tangentPlane v)
    exact real_inner_self_pos.2 (show tangentPlane v≠0 from hv)
  isVonNBounded p := by
    change Bornology.IsVonNBounded ℝ {v : Plane | inner ℝ v v < 1}
    have H : Metric.ball (0:Plane) 1 = {v : Plane | inner ℝ v v<1} := by
      ext v
      simp only [Metric.mem_ball,dist_zero_right,real_inner_self_eq_norm_sq,mem_setOf_eq]
      constructor <;> intro H <;> nlinarith [norm_nonneg v]
    rw [← H]
    exact NormedSpace.isVonNBounded_ball ℝ Plane 1
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    convert (contMDiffAt_const (c := innerSL ℝ (E:=Plane))) using 1
    funext q
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,Trivialization.linearMapAt_apply,
      local_chart_source]
    have HE : ((chartAt Plane q) ∘ (chartAt Plane p).symm) =ᶠ[𝓝 (embed q)] id := by
      filter_upwards [puncturedDomain.isOpen.mem_nhds (show embed q∈puncturedDomain from q.property)] with z hz
      exact local_chart_inv p hz
    have HF : fderiv ℝ ((chartAt Plane q) ∘ (chartAt Plane p).symm) (embed q) =
        fderiv ℝ id (embed q) := HE.fderiv_eq
    change inner ℝ (fderiv ℝ ((chartAt Plane q) ∘ (chartAt Plane p).symm) (embed q) v)
      (fderiv ℝ ((chartAt Plane q) ∘ (chartAt Plane p).symm) (embed q) w) = inner ℝ v w
    rw [HF,fderiv_id]
    rfl

def punctData : MetricData Plane Punctured := puncturedSmoothMetric.toContinuousRiemannianMetric

theorem punct_inner (p : Punctured) (v w : TangentSpace (𝓘(ℝ,Plane)) p) :
    punctData.inner p v w = inner ℝ (tangentPlane v) (tangentPlane w) := rfl

theorem punct_induced : IsInducedMetric planeData punctData embed := by
  intro p v w
  rw [punct_inner,plane_inner,inclusion_derivative,inclusion_derivative]
  rfl

theorem punct_distance_ge (p q : Punctured) :
    dist (embed p) (embed q) ≤ distanceOf punctData p q := by
  rw [← plane_distance]
  exact ambient_distance_le planeData punctData embed (embed_smooth.of_le (by simp)) punct_induced p q

/-- Use the genuine inherited inverse chart to lift every ambient curve
that avoids zero on its parameter interval. -/
def lift (f : ℝ → Plane) (t : ℝ) : Punctured := puncturedChart.symm (f t)

theorem lift_read {f : ℝ → Plane} {t : ℝ} (ht : f t≠0) : embed (lift f t)=f t :=
  embed_chart_inverse ((punctured_chart_target _).mpr ht)

theorem lift_smooth {f : ℝ → Plane} {a b : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (havoid : ∀ t∈Icc a b,f t≠0) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 (lift f) (Icc a b) :=
  ((contMDiffOn_symm_of_mem_maximalAtlas punctured_chart_mem).of_le (by simp)).comp hf.contMDiffOn
    (fun t ht => (punctured_chart_target _).mpr (havoid t ht))

theorem closed_length_norm {γ : ℝ → Punctured} {a b : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    lengthOf punctData γ a b = ∫ t in Icc a b, ‖derivWithin (embed ∘ γ) (Icc a b) t‖ := by
  rw [← induced_closed_length planeData punctData embed (embed_smooth.of_le (by simp)) punct_induced hab hγ]
  change (∫ t in Icc a b, speedOf planeData (embed ∘ γ) a b t) = _
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  rw [speed_read,plane_inner,mfderivWithin_eq_fderivWithin]
  change Real.sqrt (inner ℝ ((fderivWithin ℝ (embed ∘ γ) (Icc a b) t) 1) ((fderivWithin ℝ (embed ∘ γ) (Icc a b) t) 1)) = ‖derivWithin (embed ∘ γ) (Icc a b) t‖
  rw [fderivWithin_derivWithin]
  change Real.sqrt (inner ℝ (derivWithin (embed ∘ γ) (Icc a b) t) (derivWithin (embed ∘ γ) (Icc a b) t)) = _
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem lifted_length_norm {f : ℝ → Plane} {a b : ℝ} (hab : a<b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (havoid : ∀ t∈Icc a b,f t≠0) :
    lengthOf punctData (lift f) a b = ∫ t in Icc a b, ‖derivWithin f (Icc a b) t‖ := by
  rw [closed_length_norm hab (lift_smooth hf havoid)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have HE : EqOn (embed ∘ lift f) f (Icc a b) := fun s hs => lift_read (havoid s hs)
  change ‖derivWithin (embed ∘ lift f) (Icc a b) t‖=‖derivWithin f (Icc a b) t‖
  rw [derivWithin_congr HE (HE ht)]

theorem distance_le_piece {γ : ℝ → Punctured} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    distanceOf punctData (γ a) (γ b) ≤ lengthOf punctData γ a b := by
  rw [distanceOf_lengthInf]
  have hb : BddBelow (lengthsOf punctData (γ a) (γ b)) :=
    @lengthSet_bddBelow Plane Punctured _ _ _ _ (bundleOf punctData) (γ a) (γ b)
  apply csInf_le hb
  exact ⟨γ,a,b,.cons hab hγ (.nil b),rfl,rfl,by change lengthOf punctData γ a b+0=lengthOf punctData γ a b; simp⟩

def segment (p q : Plane) (t : ℝ) : Plane := p+t • (q-p)

theorem segment_smooth (p q : Plane) : ContDiff ℝ ∞ (segment p q) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem segment_start (p q : Plane) : segment p q 0=p := by simp [segment]

theorem segment_end (p q : Plane) : segment p q 1=q := by simp [segment]

theorem segment_deriv (p q : Plane) (t : ℝ) : HasDerivAt (segment p q) (q-p) t := by
  simpa [segment] using (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const (q-p))

theorem segment_length (p q : Punctured)
    (havoid : ∀ t∈Icc (0:ℝ) 1, segment (embed p) (embed q) t≠0) :
    lengthOf punctData (lift (segment (embed p) (embed q))) 0 1 = dist (embed p) (embed q) := by
  rw [lifted_length_norm zero_lt_one ((segment_smooth _ _).of_le (by simp)).contDiffOn havoid]
  have H : EqOn (fun t => ‖derivWithin (segment (embed p) (embed q)) (Icc (0:ℝ) 1) t‖)
      (fun _ => ‖embed q-embed p‖) (Icc (0:ℝ) 1) := by
    intro t ht
    change ‖derivWithin (segment (embed p) (embed q)) (Icc (0:ℝ) 1) t‖=‖embed q-embed p‖
    rw [(segment_deriv _ _ t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  rw [setIntegral_congr_fun measurableSet_Icc H,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp [dist_eq_norm_sub',norm_sub_rev]

theorem segment_lift_endpoints (p q : Punctured) :
    lift (segment (embed p) (embed q)) 0=p ∧ lift (segment (embed p) (embed q)) 1=q := by
  constructor
  · apply Subtype.ext
    change embed (lift (segment (embed p) (embed q)) 0) = embed p
    rw [lift_read (by rw [segment_start]; exact embed_ne p),segment_start]
  · apply Subtype.ext
    change embed (lift (segment (embed p) (embed q)) 1) = embed q
    rw [lift_read (by rw [segment_end]; exact embed_ne q),segment_end]

theorem distance_le_segment (p q : Punctured)
    (havoid : ∀ t∈Icc (0:ℝ) 1,segment (embed p) (embed q) t≠0) :
    distanceOf punctData p q ≤ dist (embed p) (embed q) := by
  have H := distance_le_piece zero_lt_one
    (lift_smooth ((segment_smooth (embed p) (embed q)).of_le (by simp)).contDiffOn havoid)
  rw [(segment_lift_endpoints p q).1,(segment_lift_endpoints p q).2,segment_length p q havoid] at H
  exact H


/-- A segment can hit the puncture only when its two nonzero endpoints are
on opposite rays. -/
theorem segment_zero_opposite {p q : Plane} (hp : p≠0) (hq : q≠0)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (Hz : segment p q t=0) :
    ∃ k : ℝ, 0<k ∧ q=-(k • p) := by
  have ht0 : 0<t := by
    by_contra! H
    have he : t=0 := le_antisymm H ht.1
    rw [he,segment_start] at Hz
    exact hp Hz
  have ht1 : t<1 := by
    by_contra! H
    have he : t=1 := le_antisymm ht.2 H
    rw [he,segment_end] at Hz
    exact hq Hz
  refine ⟨(1-t)/t,div_pos (sub_pos.mpr ht1) ht0,?_⟩
  ext i
  have H := congrArg (fun z : Plane => z i) Hz
  change p i+t*(q i-p i)=0 at H
  change q i = -((1-t)/t*p i)
  field_simp [ht0.ne']
  nlinarith

def direction (p : Plane) : Plane := ‖p‖⁻¹ • p

theorem direction_norm {p : Plane} (hp : p≠0) : ‖direction p‖=1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

theorem direction_scale {p : Plane} (hp : p≠0) : ‖p‖ • direction p=p := by
  rw [direction,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp),one_smul]

theorem opposite_direction {p q : Plane} (hp : p≠0) {k : ℝ} (hk : 0<k) (H : q=-(k • p)) :
    q=-(‖q‖ • direction p) := by
  rw [H,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hk,mul_smul,direction_scale hp]

def radialPoint (u : Plane) (hu : ‖u‖=1) (r : ℝ) (hr : r≠0) : Punctured :=
  ⟨r • u,smul_ne_zero hr (by intro h; rw [h,norm_zero] at hu; norm_num at hu)⟩

theorem radialPoint_read (u : Plane) (hu : ‖u‖=1) (r : ℝ) (hr : r≠0) :
    embed (radialPoint u hu r hr)=r • u := rfl

theorem radial_dist (u : Plane) (hu : ‖u‖=1) {r s : ℝ} (hr : r≠0) (hs : s≠0) :
    dist (embed (radialPoint u hu r hr)) (embed (radialPoint u hu s hs)) = |r-s| := by
  rw [radialPoint_read,radialPoint_read,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one]

theorem radial_segment_read (u : Plane) (r s t : ℝ) :
    segment (r • u) (s • u) t = ((1-t)*r+t*s) • u := by
  unfold segment
  module

theorem radial_avoid (u : Plane) (hu : ‖u‖=1) {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    segment (r • u) (s • u) t≠0 := by
  rw [radial_segment_read]
  have H : 0<(1-t)*r+t*s := by
    by_cases h : t=0
    · simpa [h] using hr
    · have h1 := mul_nonneg (sub_nonneg.mpr ht.2) hr.le
      have h2 := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hs
      linarith
  exact smul_ne_zero H.ne' (by intro z; rw [z,norm_zero] at hu; norm_num at hu)

theorem radial_avoid_neg (u : Plane) (hu : ‖u‖=1) {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    segment ((-r) • u) ((-s) • u) t≠0 := by
  have H := radial_avoid (-u) (by simpa using hu) hr hs t ht
  simpa only [smul_neg,neg_smul] using H

theorem radial_distance_le (u : Plane) (hu : ‖u‖=1) {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    distanceOf punctData (radialPoint u hu r hr.ne') (radialPoint u hu s hs.ne')≤ |r-s| := by
  rw [← radial_dist u hu hr.ne' hs.ne']
  apply distance_le_segment
  exact radial_avoid u hu hr hs

theorem radial_distance_le_neg (u : Plane) (hu : ‖u‖=1) {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    distanceOf punctData (radialPoint u hu (-r) (neg_ne_zero.mpr hr.ne'))
      (radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne')) ≤ |r-s| := by
  have H := distance_le_segment (radialPoint u hu (-r) (neg_ne_zero.mpr hr.ne'))
      (radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne')) (radial_avoid_neg u hu hr hs)
  rw [radial_dist u hu] at H
  convert H using 1
  rw [show -r - -s=-(r-s) by ring,abs_neg]

def rotateQuarter (u : Plane) : Plane := planePoint (-u 1) (u 0)

def turn (u : Plane) (a b : ℝ) : Plane := a • u + b • rotateQuarter u

theorem turn_zero (u : Plane) : turn u 1 0=u := by simp [turn]

theorem turn_pi (u : Plane) : turn u (-1) 0 = -u := by simp [turn]

theorem plane_norm_sq (u : Plane) : ‖u‖^2=(u 0)^2+(u 1)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

theorem turn_norm_sq (u : Plane) (a b : ℝ) :
    ‖turn u a b‖^2=(a^2+b^2)*‖u‖^2 := by
  rw [plane_norm_sq,plane_norm_sq]
  change (a*u 0+b*(rotateQuarter u) 0)^2+(a*u 1+b*(rotateQuarter u) 1)^2 = _
  rw [rotateQuarter,point_x,point_y]
  ring

theorem turn_unit (u : Plane) (hu : ‖u‖=1) {a b : ℝ} (h : a^2+b^2=1) :
    ‖turn u a b‖=1 := by
  have H := turn_norm_sq u a b
  rw [h,hu,one_pow,one_mul] at H
  nlinarith [norm_nonneg (turn u a b)]

/-- The genuine semicircle replacement of the deleted diameter,
parametrized by θ between 0 and π. -/
def semicircle (u : Plane) (r : ℝ) (t : ℝ) : Plane := r • turn u (Real.cos t) (Real.sin t)

theorem semicircle_smooth (u : Plane) (r : ℝ) : ContDiff ℝ ∞ (semicircle u r) := by
  change ContDiff ℝ ∞ (fun t : ℝ => r • (Real.cos t • u + Real.sin t • rotateQuarter u))
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => r)).smul
    ((Real.contDiff_cos.smul (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => u))).add
      (Real.contDiff_sin.smul (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => rotateQuarter u))))

theorem semicircle_norm (u : Plane) (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) (t : ℝ) :
    ‖semicircle u r t‖=r := by
  rw [semicircle,norm_smul,Real.norm_eq_abs,abs_of_pos hr,turn_unit u hu (Real.cos_sq_add_sin_sq t),mul_one]

theorem semicircle_avoid (u : Plane) (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) (t : ℝ) :
    semicircle u r t≠0 := by
  intro hz
  have H := semicircle_norm u hu hr t
  rw [hz,norm_zero] at H
  exact hr.ne' H.symm

theorem semicircle_start (u : Plane) (r : ℝ) : semicircle u r 0=r • u := by
  simp [semicircle,turn]

theorem semicircle_end (u : Plane) (r : ℝ) : semicircle u r Real.pi=(-r) • u := by
  simp [semicircle,turn,smul_neg,neg_smul]

theorem semicircle_hasDeriv (u : Plane) (r t : ℝ) :
    HasDerivAt (semicircle u r) (r • turn u (-Real.sin t) (Real.cos t)) t := by
  exact (((Real.hasDerivAt_cos t).smul_const u).add
    ((Real.hasDerivAt_sin t).smul_const (rotateQuarter u))).const_smul r

theorem semicircle_speed (u : Plane) (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) {t : ℝ}
    (ht : t∈Icc (0:ℝ) Real.pi) :
    ‖derivWithin (semicircle u r) (Icc (0:ℝ) Real.pi) t‖=r := by
  rw [(semicircle_hasDeriv u r t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.pi_pos t ht),
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,turn_unit u hu ?_,mul_one]
  rw [neg_sq,add_comm,Real.cos_sq_add_sin_sq]

theorem semicircle_length (u : Plane) (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) :
    lengthOf punctData (lift (semicircle u r)) 0 Real.pi = Real.pi*r := by
  rw [lifted_length_norm Real.pi_pos ((semicircle_smooth _ _).of_le (by simp)).contDiffOn
    (fun t _ => semicircle_avoid u hu hr t)]
  have H : EqOn (fun t => ‖derivWithin (semicircle u r) (Icc (0:ℝ) Real.pi) t‖)
    (fun _ => r) (Icc (0:ℝ) Real.pi) := fun _ ht => semicircle_speed u hu hr ht
  rw [setIntegral_congr_fun measurableSet_Icc H,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp [smul_eq_mul]

theorem semicircle_lift_endpoints (u : Plane) (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) :
    lift (semicircle u r) 0=radialPoint u hu r hr.ne' ∧
    lift (semicircle u r) Real.pi=radialPoint u hu (-r) (neg_ne_zero.mpr hr.ne') := by
  constructor <;> apply Subtype.ext
  · change embed (lift (semicircle u r) 0)=r • u
    rw [lift_read (semicircle_avoid u hu hr 0),semicircle_start]
  · change embed (lift (semicircle u r) Real.pi)=(-r) • u
    rw [lift_read (semicircle_avoid u hu hr Real.pi),semicircle_end]

theorem distance_le_semicircle (u : Plane) (hu : ‖u‖=1) {r : ℝ} (hr : 0<r) :
    distanceOf punctData (radialPoint u hu r hr.ne')
      (radialPoint u hu (-r) (neg_ne_zero.mpr hr.ne'))≤Real.pi*r := by
  have H := distance_le_piece Real.pi_pos
    (lift_smooth ((semicircle_smooth u r).of_le (by simp)).contDiffOn
      (fun t _ => semicircle_avoid u hu hr t))
  rw [(semicircle_lift_endpoints u hu hr).1,(semicircle_lift_endpoints u hu hr).2,
    semicircle_length u hu hr] at H
  exact H

theorem punct_distance_triangle (p q r : Punctured) :
    distanceOf punctData p r ≤ distanceOf punctData p q+distanceOf punctData q r :=
  @dist_triangle Punctured (metricOf punctData).toPseudoMetricSpace p q r

/-- Exact detour bound for every positive radius smaller than the two
endpoint radii. The two radial pieces and true semicircle have total
length r+s+(π−2)ε. -/
theorem opposite_detour (u : Plane) (hu : ‖u‖=1) {r s ε : ℝ}
    (hr : 0<r) (hs : 0<s) (he : 0<ε) (her : ε<r) (hes : ε<s) :
    distanceOf punctData (radialPoint u hu r hr.ne')
      (radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne')) ≤ r+s+(Real.pi-2)*ε := by
  let p := radialPoint u hu r hr.ne'
  let a := radialPoint u hu ε he.ne'
  let b := radialPoint u hu (-ε) (neg_ne_zero.mpr he.ne')
  let q := radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne')
  have Hd := (punct_distance_triangle p a q).trans
    (add_le_add (le_rfl (a:=distanceOf punctData p a)) (punct_distance_triangle a b q))
  have H1 : distanceOf punctData p a≤r-ε := by
    simpa [p,a,abs_of_nonneg (sub_nonneg.mpr her.le)] using radial_distance_le u hu hr he
  have H2 : distanceOf punctData a b≤Real.pi*ε := distance_le_semicircle u hu he
  have H3 : distanceOf punctData b q≤s-ε := by
    simpa [b,q,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hes.le)] using radial_distance_le_neg u hu he hs
  change distanceOf punctData p q ≤ _
  linarith

theorem opposite_distance_le (u : Plane) (hu : ‖u‖=1) {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    distanceOf punctData (radialPoint u hu r hr.ne')
      (radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne'))≤r+s := by
  apply le_of_forall_gt
  intro R hR
  let ε := min (min (r/2) (s/2)) ((R-(r+s))/(Real.pi+1)/2)
  have hp : 0<Real.pi+1 := by positivity
  have he : 0<ε := lt_min (lt_min (by positivity) (by positivity))
    (div_pos (div_pos (sub_pos.mpr hR) hp) (by norm_num))
  have her : ε<r := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hes : ε<s := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hm : ε ≤ (R-(r+s))/(Real.pi+1)/2 := min_le_right _ _
  have Hgap : ε*(Real.pi+1) ≤ (R-(r+s))/2 := by
    have hm' : ε ≤ (R-(r+s))/2/(Real.pi+1) := by
      rw [show (R-(r+s))/2/(Real.pi+1)=(R-(r+s))/(Real.pi+1)/2 by ring]
      exact hm
    exact (le_div_iff₀ hp).mp hm'
  have H := opposite_detour u hu hr hs he her hes
  nlinarith

theorem opposite_distance_real (u : Plane) (hu : ‖u‖=1) {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    dist (embed (radialPoint u hu r hr.ne'))
      (embed (radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne'))) = r+s := by
  rw [radial_dist u hu,show r - -s=r+s by ring,abs_of_pos (add_pos hr hs)]

/-- Math Workspace anchor: h-d49a4e3b771194fa
 Actual punctured-plane distance agrees with ambient Euclidean distance
for every pair, not just for collinear or distinct points. -/
theorem punct_distance (p q : Punctured) :
    distanceOf punctData p q = dist (embed p) (embed q) := by
  apply le_antisymm _ (punct_distance_ge p q)
  by_cases H : ∀ t∈Icc (0:ℝ) 1,segment (embed p) (embed q) t≠0
  · exact distance_le_segment p q H
  · simp only [not_forall,not_ne_iff] at H
    obtain ⟨t,ht,hz⟩ := H
    obtain ⟨k,hk,hq⟩ := segment_zero_opposite (embed_ne p) (embed_ne q) ht hz
    let u := direction (embed p)
    have hu : ‖u‖=1 := direction_norm (embed_ne p)
    have hr : 0<‖embed p‖ := norm_pos_iff.mpr (embed_ne p)
    have hs : 0<‖embed q‖ := norm_pos_iff.mpr (embed_ne q)
    have hp' : p=radialPoint u hu ‖embed p‖ hr.ne' := by
      apply Subtype.ext
      exact (direction_scale (embed_ne p)).symm
    have hq' : q=radialPoint u hu (-‖embed q‖) (neg_ne_zero.mpr hs.ne') := by
      apply Subtype.ext
      change embed q=(-‖embed q‖) • u
      rw [neg_smul]
      exact opposite_direction (embed_ne p) hk hq
    have Hd := opposite_distance_le u hu hr hs
    have HE := opposite_distance_real u hu hr hs
    rw [← hp',← hq'] at Hd HE
    exact HE.symm ▸ Hd



section ExactDetour

/-- Length of a genuine lifted path whose ambient representative agrees
with a constant-speed curve on the entire closed piece. -/
theorem lifted_const_speed_piece {f g : ℝ → Plane} {a b c : ℝ} (hab : a<b)
    (he : EqOn f g (Icc a b)) (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hav : ∀ t∈Icc a b,g t≠0)
    (v : ℝ → Plane) (hd : ∀ t∈Icc a b,HasDerivAt g (v t) t)
    (hn : ∀ t∈Icc a b,‖v t‖=c) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 (lift f) (Icc a b) ∧
      lengthOf punctData (lift f) a b=(b-a)*c := by
  have hf := hg.congr (fun t ht => he ht)
  have havf : ∀ t∈Icc a b,f t≠0 := by
    intro t ht
    rw [he ht]
    exact hav t ht
  refine ⟨lift_smooth hf havf,?_⟩
  rw [lifted_length_norm hab hf havf]
  have H : EqOn (fun t => ‖derivWithin f (Icc a b) t‖) (fun _ => c) (Icc a b) := by
    intro t ht
    change ‖derivWithin f (Icc a b) t‖=c
    rw [derivWithin_congr he (he ht),(hd t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht),hn t ht]
  rw [setIntegral_congr_fun measurableSet_Icc H,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]
  simp [smul_eq_mul]

def detourAmbient (u : Plane) (r s ε t : ℝ) : Plane :=
  if t≤1 then segment (r • u) (ε • u) t
  else if t≤2 then semicircle u ε (Real.pi*(t-1))
  else segment ((-ε) • u) ((-s) • u) (t-2)

theorem detour_first (u : Plane) (r s ε : ℝ) :
    EqOn (detourAmbient u r s ε) (segment (r • u) (ε • u)) (Icc (0:ℝ) 1) :=
  fun _ ht => if_pos ht.2

theorem detour_middle (u : Plane) (r s ε : ℝ) :
    EqOn (detourAmbient u r s ε) (fun t => semicircle u ε (Real.pi*(t-1))) (Icc (1:ℝ) 2) := by
  intro t ht
  by_cases H : t≤1
  · have He : t=1 := le_antisymm H ht.1
    rw [He,detourAmbient,if_pos le_rfl,segment_end]
    simp [semicircle_start]
  · simp [detourAmbient,H,ht.2]

theorem detour_last (u : Plane) (r s ε : ℝ) :
    EqOn (detourAmbient u r s ε) (fun t => segment ((-ε) • u) ((-s) • u) (t-2)) (Icc (2:ℝ) 3) := by
  intro t ht
  have ht1 : ¬t≤1 := by linarith [ht.1]
  by_cases H : t≤2
  · have He : t=2 := le_antisymm H ht.1
    rw [He,detourAmbient,if_neg (by norm_num),if_pos le_rfl]
    change semicircle u ε (Real.pi*(2-1))=segment ((-ε) • u) ((-s) • u) (2-2)
    rw [show (2:ℝ)-1=1 by norm_num,mul_one,sub_self,semicircle_end,segment_start]
  · simp [detourAmbient,ht1,H]

theorem detour_first_piece (u : Plane) (hu : ‖u‖=1) {r s ε : ℝ}
    (hr : 0<r) (he : 0<ε) (her : ε<r) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 (lift (detourAmbient u r s ε)) (Icc (0:ℝ) 1) ∧
      lengthOf punctData (lift (detourAmbient u r s ε)) 0 1 = r-ε := by
  have H := lifted_const_speed_piece zero_lt_one (detour_first u r s ε)
    ((segment_smooth _ _).of_le (by simp)).contDiffOn (radial_avoid u hu hr he)
    (fun _ => ε • u-r • u) (fun t _ => segment_deriv _ _ t)
    (fun t _ => show ‖ε • u-r • u‖=r-ε by
      rw [← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one,abs_of_nonpos (sub_nonpos.mpr her.le)]
      ring)
  simpa using H

theorem detour_middle_piece (u : Plane) (hu : ‖u‖=1) {r s ε : ℝ} (he : 0<ε) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 (lift (detourAmbient u r s ε)) (Icc (1:ℝ) 2) ∧
      lengthOf punctData (lift (detourAmbient u r s ε)) 1 2 =Real.pi*ε := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => Real.pi*(t-1)) := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hD (t : ℝ) : HasDerivAt (fun t : ℝ => Real.pi*(t-1)) Real.pi t := by
    simpa using ((hasDerivAt_id t).sub (hasDerivAt_const t (1:ℝ))).const_mul Real.pi
  let v := fun t : ℝ => Real.pi • (ε • turn u (-Real.sin (Real.pi*(t-1))) (Real.cos (Real.pi*(t-1))))
  have hv (t : ℝ) : HasDerivAt (fun t : ℝ => semicircle u ε (Real.pi*(t-1))) (v t) t := by
    change HasDerivAt (semicircle u ε ∘ (fun z : ℝ => Real.pi*(z-1)))
      (Real.pi • (ε • turn u (-Real.sin (Real.pi*(t-1))) (Real.cos (Real.pi*(t-1))))) t
    exact (semicircle_hasDeriv u ε (Real.pi*(t-1))).scomp t (hD t)
  have hn (t : ℝ) : ‖v t‖=Real.pi*ε := by
    unfold v
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,abs_of_pos he,turn_unit u hu (by
        rw [neg_sq,add_comm,Real.cos_sq_add_sin_sq]),mul_one]
  have H := lifted_const_speed_piece (show (1:ℝ)<2 by norm_num) (detour_middle u r s ε)
    (((semicircle_smooth u ε).of_le (by simp) |>.comp hf).contDiffOn)
    (fun t _ => semicircle_avoid u hu he (Real.pi*(t-1))) v (fun t _ => hv t) (fun t _ => hn t)
  norm_num at H ⊢
  exact H

theorem detour_last_piece (u : Plane) (hu : ‖u‖=1) {r s ε : ℝ}
    (hs : 0<s) (he : 0<ε) (hes : ε<s) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 (lift (detourAmbient u r s ε)) (Icc (2:ℝ) 3) ∧
      lengthOf punctData (lift (detourAmbient u r s ε)) 2 3 =s-ε := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => t-2) := contDiff_id.sub contDiff_const
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t-2) 1 t := by
    simpa only [id_eq,Pi.sub_apply,sub_zero] using (hasDerivAt_id t).sub (hasDerivAt_const t (2:ℝ))
  have H := lifted_const_speed_piece (show (2:ℝ)<3 by norm_num) (detour_last u r s ε)
    (((segment_smooth ((-ε) • u) ((-s) • u)).of_le (by simp) |>.comp hf).contDiffOn)
    (fun t ht => radial_avoid_neg u hu he hs (t-2) ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (fun _ => (-s) • u-(-ε) • u)
    (fun t _ => by simpa using (segment_deriv ((-ε) • u) ((-s) • u) (t-2)).scomp t (hd t))
    (fun t _ => show ‖(-s) • u-(-ε) • u‖=s-ε by
      rw [← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one,abs_of_nonpos (by linarith)]
      ring)
  norm_num at H ⊢
  exact H

/-- Math Workspace anchor: h-d49a4e3b771194fa
 A single actual finite-piece path realizes precisely the total
length asserted in the original paired solution's detour construction. -/
theorem actual_detour (u : Plane) (hu : ‖u‖=1) {r s ε : ℝ}
    (hr : 0<r) (hs : 0<s) (he : 0<ε) (her : ε<r) (hes : ε<s) :
    ∃ P : FinitePieces (E:=Plane) (lift (detourAmbient u r s ε)) 0 3,
      lift (detourAmbient u r s ε) 0=radialPoint u hu r hr.ne' ∧
      lift (detourAmbient u r s ε) 3=radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne') ∧
      finiteOf punctData P=r+s+(Real.pi-2)*ε := by
  obtain ⟨H1,L1⟩ := detour_first_piece (s:=s) u hu hr he her
  obtain ⟨H2,L2⟩ := detour_middle_piece (r:=r) (s:=s) u hu he
  obtain ⟨H3,L3⟩ := detour_last_piece (r:=r) u hu hs he hes
  let P : FinitePieces (E:=Plane) (lift (detourAmbient u r s ε)) 0 3 :=
    .cons zero_lt_one H1 (.cons (by norm_num) H2 (.cons (by norm_num) H3 (.nil 3)))
  have Ha : detourAmbient u r s ε 0=r • u := by simp [detourAmbient,segment_start]
  have Hb : detourAmbient u r s ε 3=(-s) • u := by norm_num [detourAmbient,segment_end]
  refine ⟨P,?_,?_,?_⟩
  · apply Subtype.ext
    change embed (lift (detourAmbient u r s ε) 0)=r • u
    rw [lift_read (by rw [Ha]; exact embed_ne (radialPoint u hu r hr.ne')),Ha]
  · apply Subtype.ext
    change embed (lift (detourAmbient u r s ε) 3)=(-s) • u
    rw [lift_read (by rw [Hb]; exact embed_ne (radialPoint u hu (-s) (neg_ne_zero.mpr hs.ne'))),Hb]
  · change lengthOf punctData (lift (detourAmbient u r s ε)) 0 1 +
      (lengthOf punctData (lift (detourAmbient u r s ε)) 1 2+
        (lengthOf punctData (lift (detourAmbient u r s ε)) 2 3+0)) = _
    rw [L1,L2,L3]
    ring

end ExactDetour

section NoMinimizer
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (integral_derivWithin_closed)

def westPoint : Punctured :=
  ⟨planePoint (-1) 0,by
    intro H
    have HE := congrArg (fun z : Plane => z 0) H
    norm_num [point_x] at HE⟩

theorem west_x : embed westPoint 0=(-1:ℝ) := point_x _ _
theorem west_y : embed westPoint 1=0 := point_y _ _
theorem east_x : embed eastPoint 0=1 := point_x _ _
theorem east_y : embed eastPoint 1=0 := point_y _ _

theorem west_east_distance : distanceOf punctData westPoint eastPoint=2 := by
  rw [punct_distance,dist_eq_norm]
  have H := plane_norm_sq (embed westPoint-embed eastPoint)
  change ‖embed westPoint-embed eastPoint‖^2=
    (embed westPoint 0-embed eastPoint 0)^2+(embed westPoint 1-embed eastPoint 1)^2 at H
  rw [west_x,east_x,west_y,east_y] at H
  nlinarith [norm_nonneg (embed westPoint-embed eastPoint)]

def component (i : Fin 2) (γ : ℝ → Punctured) (t : ℝ) : ℝ := embed (γ t) i

def planarVelocity (γ : ℝ → Punctured) (a b t : ℝ) : Plane :=
  derivWithin (embed ∘ γ) (Icc a b) t

def horizontal (γ : ℝ → Punctured) (a b t : ℝ) : ℝ :=
  derivWithin (component 0 γ) (Icc a b) t

def vertical (γ : ℝ → Punctured) (a b t : ℝ) : ℝ :=
  derivWithin (component 1 γ) (Icc a b) t

theorem ambient_smooth {γ : ℝ → Punctured} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (embed ∘ γ) (Icc a b) :=
  (embed_smooth.of_le (by simp) |>.comp_contMDiffOn hγ).contDiffOn

theorem component_smooth (i : Fin 2) {γ : ℝ → Punctured} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (component i γ) (Icc a b) :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn (ambient_smooth hγ)

theorem component_derivative (i : Fin 2) {γ : ℝ → Punctured} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    derivWithin (component i γ) (Icc a b) t = planarVelocity γ a b t i := by
  have H := ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (((ambient_smooth hγ).differentiableOn one_ne_zero t ht).hasDerivWithinAt))
  exact H.derivWithin (uniqueDiffOn_Icc hab t ht)

theorem norm_ge_x (v : Plane) : v 0≤‖v‖ := by
  have H := plane_norm_sq v
  by_contra! h
  have Hp := norm_nonneg v
  nlinarith [sq_nonneg (v 1)]

theorem norm_eq_x (v : Plane) (H : ‖v‖=v 0) :
    0≤v 0 ∧ v 1=0 := by
  have He := plane_norm_sq v
  rw [H] at He
  exact ⟨H ▸ norm_nonneg v, by nlinarith [sq_nonneg (v 1)]⟩

theorem piece_horizontal_lower {γ : ℝ → Punctured} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b)) :
    component 0 γ b-component 0 γ a≤ lengthOf punctData γ a b := by
  have H := integral_derivWithin_closed hab (component_smooth 0 hγ)
  rw [← H,closed_length_norm hab hγ]
  exact setIntegral_mono_on
    (((component_smooth 0 hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).integrableOn_compact isCompact_Icc)
    (((ambient_smooth hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun t ht => by rw [component_derivative 0 hab hγ ht]; exact norm_ge_x _)

theorem piece_equal_derivatives {γ : ℝ → Punctured} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b))
    (H : lengthOf punctData γ a b=component 0 γ b-component 0 γ a) :
    ∀ t∈Icc a b, 0≤horizontal γ a b t ∧ vertical γ a b t=0 := by
  have hX : ContinuousOn (horizontal γ a b) (Icc a b) :=
    (component_smooth 0 hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hV : ContinuousOn (fun t => ‖planarVelocity γ a b t‖) (Icc a b) :=
    ((ambient_smooth hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
  have hXI : IntegrableOn (horizontal γ a b) (Icc a b) volume := hX.integrableOn_compact isCompact_Icc
  have hVI : IntegrableOn (fun t => ‖planarVelocity γ a b t‖) (Icc a b) volume := hV.integrableOn_compact isCompact_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun t => ‖planarVelocity γ a b t‖-horizontal γ a b t) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [] with t ht
    unfold horizontal
    rw [component_derivative 0 hab hγ ht]
    exact sub_nonneg.mpr (norm_ge_x _)
  have hz : ∫ t in Icc a b, (‖planarVelocity γ a b t‖-horizontal γ a b t)=0 := by
    rw [integral_sub hVI hXI]
    change (∫ t in Icc a b, ‖derivWithin (embed ∘ γ) (Icc a b) t‖) -
      (∫ t in Icc a b, derivWithin (component 0 γ) (Icc a b) t)=0
    rw [← closed_length_norm hab hγ,H,integral_derivWithin_closed hab (component_smooth 0 hγ),sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hVI.sub hXI)).mp hz
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae (hV.sub hX) continuousOn_const
  intro t ht
  have He : ‖planarVelocity γ a b t‖=horizontal γ a b t := sub_eq_zero.mp (heq ht)
  unfold horizontal vertical at *
  rw [component_derivative 0 hab hγ ht] at He ⊢
  rw [component_derivative 1 hab hγ ht]
  exact norm_eq_x _ He

theorem piece_vertical_constant {γ : ℝ → Punctured} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,Plane)) 1 γ (Icc a b))
    (H : lengthOf punctData γ a b=component 0 γ b-component 0 γ a) :
    ∀ t∈Icc a b, component 1 γ t=component 1 γ a := by
  have HD := piece_equal_derivatives hab hγ H
  exact fun t ht => constant_of_derivWithin_zero ((component_smooth 1 hγ).differentiableOn one_ne_zero)
    (fun s hs => (HD s ⟨hs.1,hs.2.le⟩).2) t ht

theorem finite_horizontal_lower {γ : ℝ → Punctured} {a b : ℝ}
    (P : FinitePieces (E:=Plane) γ a b) :
    component 0 γ b-component 0 γ a≤finiteOf punctData P := by
  induction P with
  | nil => simp [finiteOf,finiteLength]
  | @cons a b d hab hγ tail ih =>
      change _ ≤ lengthOf punctData γ a b+finiteOf punctData tail
      have HL := piece_horizontal_lower hab hγ
      linarith

theorem finite_vertical_constant {γ : ℝ → Punctured} {a b : ℝ}
    (P : FinitePieces (E:=Plane) γ a b)
    (H : finiteOf punctData P=component 0 γ b-component 0 γ a) :
    ∀ t∈Icc a b, component 1 γ t=component 1 γ a := by
  induction P with
  | nil a =>
      intro t ht
      rw [Set.Icc_self,Set.mem_singleton_iff] at ht
      rw [ht]
  | @cons a b d hab hγ tail ih =>
      change lengthOf punctData γ a b+finiteOf punctData tail=_ at H
      have h1 := piece_horizontal_lower hab hγ
      have h2 := finite_horizontal_lower tail
      have He1 : lengthOf punctData γ a b=component 0 γ b-component 0 γ a := by linarith
      have He2 : finiteOf punctData tail=component 0 γ d-component 0 γ b := by linarith
      have Hc1 := piece_vertical_constant hab hγ He1
      have Hc2 := ih He2
      intro t ht
      by_cases h : t≤b
      · exact Hc1 t ⟨ht.1,h⟩
      · exact (Hc2 t ⟨le_of_not_ge h,ht.2⟩).trans (Hc1 b ⟨hab.le,le_rfl⟩)

theorem finite_component_continuous (i : Fin 2) {γ : ℝ → Punctured} {a b : ℝ}
    (P : FinitePieces (E:=Plane) γ a b) :
    ContinuousOn (component i γ) (Icc a b) := by
  induction P with
  | nil =>
      rw [Set.Icc_self]
      exact continuousOn_singleton _ _
  | @cons a b d hab hγ tail ih =>
      rw [← Icc_union_Icc_eq_Icc hab.le (finitePieces_order tail)]
      exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
        ⟨(component_smooth i hγ).continuousOn,ih⟩

/-- Math Workspace anchor: h-d49a4e3b771194fa
 No finite piecewise C¹ curve between the opposite unit points realizes
their intrinsic distance 2. Exact equality would keep y constant and
force the missing origin by continuity. -/
theorem west_east_no_minimizer {γ : ℝ → Punctured} {a b : ℝ}
    (P : FinitePieces (E:=Plane) γ a b) (hp : γ a=westPoint) (hq : γ b=eastPoint) :
    finiteOf punctData P≠distanceOf punctData westPoint eastPoint := by
  intro H
  rw [west_east_distance] at H
  have hx : component 0 γ a=(-1:ℝ) := by rw [component,hp,west_x]
  have hy : component 0 γ b=1 := by rw [component,hq,east_x]
  have Hvert := finite_vertical_constant P (show finiteOf punctData P=component 0 γ b-component 0 γ a by rw [hx,hy,H]; norm_num)
  have HC := finite_component_continuous 0 P
  have hm : (0:ℝ)∈Icc (component 0 γ a) (component 0 γ b) := by rw [hx,hy]; norm_num
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc (finitePieces_order P) HC hm
  have hv := Hvert t ht
  change embed (γ t) 1 = embed (γ a) 1 at hv
  rw [hp,west_y] at hv
  have Hzero : embed (γ t)=0 := by
    ext i
    fin_cases i
    · exact hzero
    · exact hv
  exact embed_ne (γ t) Hzero

end NoMinimizer

/-- The actual punctured sequence in the paired answer: 1/n indexed from
n=1, hence 1/(n+1) indexed by all natural numbers. -/
def punctSequence (n : ℕ) : Punctured :=
  ⟨planePoint (1/(n+1:ℝ)) 0,by
    intro H
    have He := congrArg (fun z : Plane => z 0) H
    change (planePoint (1/(n+1:ℝ)) 0) 0=0 at He
    rw [point_x] at He
    exact (ne_of_gt (show 0<1/(n+1:ℝ) by positivity)) He⟩

theorem punct_sequence_ambient_limit :
    Tendsto (embed ∘ punctSequence) atTop (𝓝 (0:Plane)) := by
  have H : Tendsto (fun n : ℕ => (1/(n+1:ℝ)) • planeSingle 0 1) atTop (𝓝 ((0:ℝ) • planeSingle 0 1)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.smul tendsto_const_nhds
  have HE : embed ∘ punctSequence = (fun n : ℕ => (1/(n+1:ℝ)) • planeSingle 0 1) := by
    funext n
    change planePoint (1/(n+1:ℝ)) 0 = _
    simp [planePoint]
  rw [HE]
  simpa only [zero_smul] using H

/-- Math Workspace anchor: h-d49a4e3b771194fa -/
theorem punct_sequence_Cauchy :
    @CauchySeq Punctured ℕ (metricOf punctData).toUniformSpace _ punctSequence := by
  apply (@Metric.cauchySeq_iff Punctured ℕ (metricOf punctData).toPseudoMetricSpace _ _ punctSequence).2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp punct_sequence_ambient_limit.cauchySeq ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  change distanceOf punctData (punctSequence m) (punctSequence n)<ε
  rw [punct_distance]
  exact hN m hm n hn

/-- Math Workspace anchor: h-d49a4e3b771194fa -/
theorem punct_sequence_no_limit (p : Punctured) :
    ¬ Tendsto punctSequence atTop (@nhds Punctured (metricOf punctData).toUniformSpace.toTopologicalSpace p) := by
  intro H
  rw [metricOf_topology] at H
  exact embed_ne p (tendsto_nhds_unique (embed_smooth.continuous.continuousAt.tendsto.comp H)
    punct_sequence_ambient_limit)


section Geodesic
open IsManifold ChartedSpace
open MathLibrary.DifferentialGeometry.PolarMetrics (euclideanField euclidean_reading)
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.PuncturedConeMetric (inducedEuclidean induced_cartesian)
open scoped Matrix

/-- Exact coefficients in any actual legitimate chart of the same
punctured plane, for its curve-quotient tangent Euclidean pullback. -/
theorem source_euclid_coeff {e : OpenPartialHomeomorph Punctured Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured) {p : Punctured} (hp : p ∈ e.source)
    (i j : Fin 2) :
    let A := fderiv ℝ (embed ∘ e.symm) (e p)
    matrixOf (inducedEuclidean p) he hp i j =
      A (EuclideanSpace.basisFun (Fin 2) ℝ i) 0 * A (EuclideanSpace.basisFun (Fin 2) ℝ j) 0 +
      A (EuclideanSpace.basisFun (Fin 2) ℝ i) 1 * A (EuclideanSpace.basisFun (Fin 2) ℝ j) 1 := by
  intro A
  have HA (k : Fin 2) :
      coordinateLinearEquiv xy_mem (xy_source (p : Plane))
        (differential embed embed_smooth (coordBasis he hp k)) =
          A (EuclideanSpace.basisFun (Fin 2) ℝ k) := by
    have H := differential_linear_coordinate_formula embed_smooth he hp xy_mem
      (xy_source (embed p)) (coordBasis he hp k)
    rw [coordBasis_component] at H
    exact H
  rw [matrix_apply]
  change euclideanField (p : Plane) (differential embed embed_smooth (coordBasis he hp i))
    (differential embed embed_smooth (coordBasis he hp j)) = _
  rw [euclidean_reading]
  simp only [dx0,dy1,dx_component,HA i,HA j]

theorem source_euclid_smooth : SmoothBilinField inducedEuclidean := by
  intro e he
  apply (smooth_chart_iff _ he).mpr
  intro i j
  have HF : ContDiffOn ℝ ∞ (embed ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (embed_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have HAD := HF.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  let A : Plane → Fin 2 → Fin 2 → ℝ := fun x a b =>
    fderiv ℝ (embed ∘ e.symm) x (EuclideanSpace.basisFun (Fin 2) ℝ b) a
  have HA (a b : Fin 2) : ContDiffOn ℝ ∞ (fun x => A x a b) e.target := by
    let proj : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) a
    exact proj.contDiff.comp_contDiffOn (HAD.clm_apply contDiffOn_const)
  have HS : ContDiffOn ℝ ∞ (fun x => A x 0 i*A x 0 j+A x 1 i*A x 1 j) e.target :=
    ((HA 0 i).mul (HA 0 j)).add ((HA 1 i).mul (HA 1 j))
  apply HS.congr
  intro x hx
  let p := e.symm x
  have hp : p∈e.source := e.map_target hx
  have Hx : e p=x := e.right_inv hx
  have H := chartCoeff_at inducedEuclidean he hp i j
  rw [source_euclid_coeff he hp,Hx] at H
  exact H

theorem source_cartesian_derivative (p : Punctured) :
    fderiv ℝ (embed ∘ (coordinates puncturedDomain).symm) (embed p) =
        ContinuousLinearMap.id ℝ Plane := by
  have HE : (embed ∘ (coordinates puncturedDomain).symm) =ᶠ[𝓝 (embed p)] id := by
    filter_upwards [puncturedDomain.isOpen.mem_nhds (show embed p∈puncturedDomain from p.property)] with z hz
    change coordinates puncturedDomain ((coordinates puncturedDomain).symm z)=z
    exact (coordinates puncturedDomain).right_inv (by rwa [coordinates_target])
  rw [HE.fderiv_eq,fderiv_id]

theorem source_euclid_matrix (p : Punctured) :
    matrixOf (inducedEuclidean p) coordinates_mem (coordinates_source p) = 1 := by
  ext i j
  rw [source_euclid_coeff coordinates_mem (coordinates_source p)]
  change (fderiv ℝ (embed ∘ (coordinates puncturedDomain).symm) (embed p)
    (EuclideanSpace.basisFun (Fin 2) ℝ i)) 0*
    (fderiv ℝ (embed ∘ (coordinates puncturedDomain).symm) (embed p)
    (EuclideanSpace.basisFun (Fin 2) ℝ j)) 0+
    (fderiv ℝ (embed ∘ (coordinates puncturedDomain).symm) (embed p)
    (EuclideanSpace.basisFun (Fin 2) ℝ i)) 1*
    (fderiv ℝ (embed ∘ (coordinates puncturedDomain).symm) (embed p)
    (EuclideanSpace.basisFun (Fin 2) ℝ j)) 1 = _
  rw [source_cartesian_derivative]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

/-- The true Levi–Civita source metric on the same actual punctured
plane, using the already established actual Euclidean tangent pullback. -/
def sourceMetric : Metric puncturedDomain where
  bilinear := inducedEuclidean
  symmetric p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [source_euclid_matrix]; exact Matrix.PosDef.one)).1
  positive p := ((posDef_iff _ coordinates_mem (coordinates_source p)).mpr
    (by rw [source_euclid_matrix]; exact Matrix.PosDef.one)).2
  smooth := source_euclid_smooth

/-- The actual curve-quotient metric and native tangent Riemannian metric
are exactly the same geometry under the true tangent identification. -/
theorem source_metric_agrees (p : Punctured) (v w : Tangent Plane p) :
    sourceMetric.bilinear p v w =
      punctData.inner p (nativeTangentEquiv p v) (nativeTangentEquiv p w) := by
  have HE : (xyChart ∘ embed ∘ (chartAt Plane p).symm) =ᶠ[𝓝 (embed p)] id := by
    filter_upwards [puncturedDomain.isOpen.mem_nhds (show embed p∈puncturedDomain from p.property)] with z hz
    exact local_chart_inv p hz
  have H (a : Tangent Plane p) :
      coordinateLinearEquiv xy_mem (xy_source (embed p)) (differential embed embed_smooth a) =
        nativeTangentEquiv p a := by
    rw [differential_linear_coordinate_formula embed_smooth (chart_mem_maximalAtlas p) (mem_chart_source Plane p)
      xy_mem (xy_source (embed p))]
    change fderiv ℝ (xyChart ∘ embed ∘ (chartAt Plane p).symm) (embed p) _ = _
    rw [HE.fderiv_eq,fderiv_id]
    rfl
  change euclideanField (p:Plane) (differential embed embed_smooth v) (differential embed embed_smooth w) = _
  rw [euclidean_reading,punct_inner]
  simp only [dx0,dy1,dx_component]
  have Hv : coordinateLinearEquiv xy_mem (xy_source (p:Plane)) (differential embed embed_smooth v) =
      tangentPlane (nativeTangentEquiv p v) := H v
  have Hw : coordinateLinearEquiv xy_mem (xy_source (p:Plane)) (differential embed embed_smooth w) =
      tangentPlane (nativeTangentEquiv p w) := H w
  rw [Hv,Hw,PiLp.inner_apply,Fin.sum_univ_two]
  change _ = tangentPlane (nativeTangentEquiv p w) 0*tangentPlane (nativeTangentEquiv p v) 0+
      tangentPlane (nativeTangentEquiv p w) 1*tangentPlane (nativeTangentEquiv p v) 1
  ring

theorem source_metric_coeff (i j : Fin 2) :
    metricCoeff (metricTensor sourceMetric) i j = realScalar (if i=j then 1 else 0) := by
  apply ContMDiffMap.ext
  intro p
  change inducedEuclidean p (tangentBasis p i) (tangentBasis p j) = _
  unfold tangentBasis
  rw [← matrix_apply _ coordinates_mem (coordinates_source p),source_euclid_matrix]
  by_cases hij : i=j <;> simp [hij,Matrix.one_apply,realScalar_apply]

def beforeOne : TopologicalSpace.Opens ℝ := ⟨Iio 1,isOpen_Iio⟩

/-- Actual geodesic from the west unit point, with unit eastward
initial velocity, on its genuine maximal past-to-future domain t<1. -/
def escapingGeodesic : C2Curve puncturedDomain beforeOne where
  x t := planePoint (t-1) 0
  maps := by
    intro t ht H
    have HB := congrArg (fun z : Plane => z 0) H
    change (planePoint (t-1) 0) 0 = 0 at HB
    rw [point_x] at HB
    change t<1 at ht
    linarith
  c1 := ((contDiff_id.sub contDiff_const).smul (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => planeSingle 0 1))).add
    ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ))).smul contDiff_const) |>.contDiffOn
  c2 := ((contDiff_id.sub contDiff_const).smul (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => planeSingle 0 1))).add
    ((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0:ℝ))).smul contDiff_const) |>.contDiffOn

theorem escaping_deriv (t : ℝ) : deriv escapingGeodesic.x t = planePoint 1 0 := by
  simpa [escapingGeodesic] using (plane_hasDeriv ((hasDerivAt_id t).sub (hasDerivAt_const t (1:ℝ)))
    (hasDerivAt_const t (0:ℝ))).deriv

/-- Math Workspace anchor: h-d49a4e3b771194fa -/
theorem escaping_isGeodesic : IsGeodesic sourceMetric escapingGeodesic := by
  rw [constantMetric_geodesic_iff _ (fun i j => ⟨_,source_metric_coeff i j⟩)]
  intro t k
  simp only [escaping_deriv,deriv_const]

/-- Math Workspace anchor: h-d49a4e3b771194fa -/
theorem escaping_unit_speed (t : beforeOne) : speed sourceMetric escapingGeodesic.toC1Curve t=1 := by
  rw [speed,speedSquared]
  simp only [source_metric_coeff,alongScalar_value,realScalar_apply,escaping_deriv,Fin.sum_univ_two,point_x,point_y]
  norm_num

/-- Even a continuous extension through the finite endpoint is impossible,
so certainly no smooth or geodesic forward extension exists. -/
theorem escaping_no_extension (f : ℝ → Punctured)
    (hf : ContinuousAt f 1) (H : ∀ t<1, embed (f t)=escapingGeodesic.x t) : False := by
  have hf' : Tendsto (embed ∘ f) (𝓝[<] 1) (𝓝 (embed (f 1))) :=
    (embed_smooth.continuous.continuousAt.tendsto.comp hf.tendsto).mono_left nhdsWithin_le_nhds
  have HE : (embed ∘ f) =ᶠ[𝓝[<] (1:ℝ)] escapingGeodesic.x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact H t ht
  have hE : Tendsto escapingGeodesic.x (𝓝[<] 1) (𝓝 (0:Plane)) := by
    have HH : Continuous (escapingGeodesic.x) := by
      change Continuous (fun t : ℝ => planePoint (t-1) 0)
      unfold planePoint
      fun_prop
    have HH' := (HH.continuousAt (x:=(1:ℝ))).tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    convert HH' using 2
    simp [escapingGeodesic,planePoint]
  have hEq : embed (f 1)=0 := tendsto_nhds_unique (hf'.congr' HE) hE
  exact embed_ne (f 1) hEq

/-- Math Workspace anchor: h-d49a4e3b771194fa
 A genuine C² path on a larger open time domain containing t=1
cannot extend this geodesic even as a continuous curve. -/
theorem escaping_no_forward_curve {J : TopologicalSpace.Opens ℝ}
    (γ : C2Curve puncturedDomain J) (h1 : (1:ℝ)∈J)
    (H : ∀ t<1, γ.x t = escapingGeodesic.x t) : False := by
  have hc := γ.c2.continuousOn.continuousAt (J.isOpen.mem_nhds h1)
  have HC : Tendsto γ.x (𝓝[<] (1:ℝ)) (𝓝 (γ.x 1)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have HE : γ.x =ᶠ[𝓝[<] (1:ℝ)] escapingGeodesic.x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact H t ht
  have hE : Tendsto escapingGeodesic.x (𝓝[<] 1) (𝓝 (0:Plane)) := by
    have HH : Continuous escapingGeodesic.x := by
      change Continuous (fun t : ℝ => planePoint (t-1) 0)
      unfold planePoint
      fun_prop
    have HH' := (HH.continuousAt (x:=(1:ℝ))).tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    convert HH' using 2
    simp [escapingGeodesic,planePoint]
  have hEq : γ.x 1=0 := tendsto_nhds_unique (HC.congr' HE) hE
  exact (γ.maps h1) hEq

end Geodesic
end
end MathLibrary.DifferentialGeometry.PuncturedDistance
