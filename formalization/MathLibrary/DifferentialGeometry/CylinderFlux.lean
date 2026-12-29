import MathLibrary.DifferentialGeometry.CylinderVolume
import MathLibrary.DifferentialGeometry.DiskReadout

namespace MathLibrary.DifferentialGeometry.CylinderFlux
open Set Filter MeasureTheory Manifold Bundle
open scoped Real ENNReal InnerProductSpace ContDiff Topology
open MathLibrary.DifferentialGeometry.CylinderVolume (physicalPoint physicalPoint_eq quotientCylinderSized quotientCylinderSized_apply scaledInner scaledInner_read straightPath straight_smooth physical_ray_local_affine physical_ray_acceleration ray_unit_speed physicalSpeed)
open MathLibrary.DifferentialGeometry.FlatCylinderCut (FlatCylinder Model height cylinderChart)
open MathLibrary.DifferentialGeometry.CircleMetrics (Axis axisPoint axisPoint_read axisPoint_eta)
open MathLibrary.DifferentialGeometry.FlatTorusCut (radiusScale scale_cancel_right planePoint_norm_sq)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.CotangentOneForms (planeSingle)
open MathLibrary.DifferentialGeometry.DiskFlux (UnitNormal q_squared)
open MathLibrary.DifferentialGeometry.DiskReadout (normalParam normalParam_read normalParam_continuous normalParam_onto normalParam_injective boundaryMeasure boundaryMeasure_finite)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Icyl" => 𝓘(ℝ,Model)

/-- r is half the original circumference L. The actual cylinder has
circular arc coordinate in AddCircle (2*r) and height in [0,a]. -/
abbrev Circ (r : ℝ) := AddCircle (2*r)
abbrev Point (r : ℝ) := Circ r × ℝ

def closedCylinder (r a : ℝ) : Set (Point r) := univ ×ˢ Icc 0 a
def interior (r a : ℝ) : Set (Point r) := univ ×ˢ Ioo 0 a
def boundary (r a : ℝ) : Set (Point r) := univ ×ˢ ({0,a}:Set ℝ)

def vx (q : UnitNormal) : ℝ := (q:Plane) 0
def vy (q : UnitNormal) : ℝ := (q:Plane) 1

theorem direction_units (q : UnitNormal) : vx q^2+vy q^2=1 := q_squared q

theorem vx_param (θ : ℝ) : vx (normalParam θ)=Real.cos θ := by
  rw [vx,normalParam_read]
  simp [planePoint,planeSingle]

theorem vy_param (θ : ℝ) : vy (normalParam θ)=Real.sin θ := by
  rw [vy,normalParam_read]
  simp [planePoint,planeSingle]

theorem vy_continuous : Continuous vy :=
  (EuclideanSpace.proj (1:Fin 2) : Plane→L[ℝ]ℝ).continuous.comp continuous_subtype_val

/-- Every actual tangent in the product metric is read in the physical
orthonormal frame (circular direction, height direction). -/
def physicalV (r : ℝ) (p : FlatCylinder) (q : UnitNormal) : TangentSpace Icyl p :=
  (vy q,axisPoint (Real.pi/r*vx q))

def lowerNormal (p : FlatCylinder) : TangentSpace Icyl p := (-1,axisPoint 0)
def upperNormal (p : FlatCylinder) : TangentSpace Icyl p := (1,axisPoint 0)

theorem velocity_pairing (r : ℝ) (hr : 0<r) (p : FlatCylinder) (q w : UnitNormal) :
    scaledInner r p (physicalV r p q) (physicalV r p w) = vx q*vx w+vy q*vy w := by
  rw [scaledInner_read]
  change vy q*vy w+radiusScale r^2*((axisPoint (Real.pi/r*vx q)) 0*
    (axisPoint (Real.pi/r*vx w)) 0)=_
  rw [axisPoint_read,axisPoint_read]
  calc
    _ = vy q*vy w+(radiusScale r*(Real.pi/r*vx q))*(radiusScale r*(Real.pi/r*vx w)) := by ring
    _ = _ := by rw [scale_cancel_right r hr,scale_cancel_right r hr]; ring

theorem velocity_unit (r : ℝ) (hr : 0<r) (p : FlatCylinder) (q : UnitNormal) :
    scaledInner r p (physicalV r p q) (physicalV r p q)=1 := by
  rw [velocity_pairing r hr]; nlinarith [direction_units q]

theorem unit_direction_complete (r : ℝ) (hr : 0<r) (p : FlatCylinder)
    (v : TangentSpace Icyl p) (hv : scaledInner r p v v=1) :
    ∃! q : UnitNormal, physicalV r p q=v := by
  have hd : radiusScale r≠0 := (div_pos hr Real.pi_pos).ne'
  let x := radiusScale r*(v.2 0)
  let y := v.1
  have hxy : x^2+y^2=1 := by
    rw [scaledInner_read] at hv
    dsimp [x,y]
    nlinarith
  let q : UnitNormal := ⟨planePoint x y,by
    rw [Metric.mem_sphere,dist_zero_right]
    have H := planePoint_norm_sq x y
    nlinarith [norm_nonneg (planePoint x y)]⟩
  have hqx : vx q=x := by simp [q,vx,planePoint,planeSingle]
  have hqy : vy q=y := by simp [q,vy,planePoint,planeSingle]
  refine ⟨q,?_,?_⟩
  · apply Prod.ext hqy
    change axisPoint (Real.pi/r*vx q)=v.2
    rw [hqx,show Real.pi/r*x=v.2 0 by dsimp [x,radiusScale]; field_simp,axisPoint_eta]
  · intro w hw
    have Hx := congrArg (fun v : TangentSpace Icyl p => radiusScale r*(v.2 0)) hw
    have Hy := congrArg (fun v : TangentSpace Icyl p => v.1) hw
    change radiusScale r*(axisPoint (Real.pi/r*vx w)) 0=x at Hx
    rw [axisPoint_read,scale_cancel_right r hr] at Hx
    change vy w=y at Hy
    apply Subtype.ext
    ext i
    fin_cases i
    · exact Hx.trans hqx.symm
    · exact Hy.trans hqy.symm

theorem normals_unit (r : ℝ) (p : FlatCylinder) :
    scaledInner r p (lowerNormal p) (lowerNormal p)=1 ∧
      scaledInner r p (upperNormal p) (upperNormal p)=1 := by
  simp [scaledInner_read,lowerNormal,upperNormal,axisPoint_read]

theorem normal_pairings (r : ℝ) (p : FlatCylinder) (q : UnitNormal) :
    scaledInner r p (physicalV r p q) (lowerNormal p)= -vy q ∧
      scaledInner r p (physicalV r p q) (upperNormal p)=vy q := by
  simp [scaledInner_read,physicalV,lowerNormal,upperNormal,axisPoint_read]

/-- The actual extended product ray is a full-circle quotient of a straight
unit-speed Euclidean ray. These are all unit geodesic directions. -/
def ray (r h x : ℝ) (q : UnitNormal) (t : ℝ) : Point r :=
  (((x+t*vx q:ℝ):Circ r),h+t*vy q)

theorem ray_height (r h x t : ℝ) (q : UnitNormal) : (ray r h x q t).2=h+t*vy q := rfl

theorem ray_interior_iff (r a h x t : ℝ) (q : UnitNormal) :
    ray r h x q t∈interior r a ↔ h+t*vy q∈Ioo 0 a := by
  simp [interior,ray_height]

theorem ray_boundary_iff (r a h x t : ℝ) (q : UnitNormal) :
    ray r h x q t∈boundary r a ↔ h+t*vy q∈({0,a}:Set ℝ) := by
  simp [boundary,ray_height]

theorem genuine_ray (r : ℝ) (hr : 0<r) (h x : ℝ) (q : UnitNormal) (t : ℝ) :
    quotientCylinderSized r hr (ray r h x q t)=straightPath r h x (vy q) (vx q) t := by
  exact quotientCylinderSized_apply r hr _ _

theorem ray_smooth (r : ℝ) (hr : 0<r) (h x : ℝ) (q : UnitNormal) :
    ContMDiff 𝓘(ℝ) Icyl ∞ (quotientCylinderSized r hr ∘ ray r h x q) := by
  rw [show quotientCylinderSized r hr ∘ ray r h x q=straightPath r h x (vy q) (vx q) from funext (genuine_ray r hr h x q)]
  exact straight_smooth r h x (vy q) (vx q)

theorem ray_speed (r : ℝ) (hr : 0<r) (h x : ℝ) (q : UnitNormal) {l u t : ℝ}
    (hlu : l<u) (ht : t∈Icc l u) :
    physicalSpeed r (quotientCylinderSized r hr ∘ ray r h x q) l u t=1 := by
  have he : quotientCylinderSized r hr ∘ ray r h x q=straightPath r h x (vy q) (vx q) :=
    funext (genuine_ray r hr h x q)
  rw [he]
  exact ray_unit_speed r hr h x _ _ (by nlinarith [direction_units q]) hlu ht

theorem ray_local_velocity (r : ℝ) (hr : 0<r) (h x t : ℝ) (q : UnitNormal) :
    deriv (fun u : ℝ => cylinderChart (quotientCylinderSized r hr (ray r h x q t))
      (quotientCylinderSized r hr (ray r h x q u))) t =
      (vy q,axisPoint (Real.pi/r*vx q)) := by
  simp only [genuine_ray r hr]
  rw [(physical_ray_local_affine r h x (vy q) (vx q) t).deriv_eq]
  have H₁ : HasDerivAt (fun u : ℝ => h+u*vy q) (vy q) t := by
    simpa using ((hasDerivAt_id' t).mul_const (vy q)).const_add h
  have H₂ : HasDerivAt (fun u : ℝ => Real.pi/r*(u*vx q-t*vx q)) (Real.pi/r*vx q) t := by
    simpa using (((hasDerivAt_id' t).mul_const (vx q)).sub_const (t*vx q)).const_mul (Real.pi/r)
  have H₃ : HasDerivAt (fun u : ℝ => axisPoint (Real.pi/r*(u*vx q-t*vx q))) (axisPoint (Real.pi/r*vx q)) t :=
    H₂.smul_const _
  exact (H₁.prodMk H₃).deriv

theorem ray_geodesic (r : ℝ) (hr : 0<r) (h x t : ℝ) (q : UnitNormal) :
    deriv (deriv (fun u : ℝ => cylinderChart (quotientCylinderSized r hr (ray r h x q t))
      (quotientCylinderSized r hr (ray r h x q u)))) t=0 := by
  simp only [genuine_ray r hr]
  exact physical_ray_acceleration r h x (vy q) (vx q) t

def trapped (q : UnitNormal) : Prop := vy q=0

theorem trapped_iff_no_boundary (r : ℝ) {a h : ℝ} (hh : h∈Ioo 0 a) (x : ℝ) (q : UnitNormal) :
    trapped q ↔ ∀ t : ℝ,ray r h x q t∈interior r a := by
  constructor
  · intro ht t
    rw [ray_interior_iff]
    rw [show vy q=0 from ht,mul_zero,add_zero]
    exact hh
  · intro H
    by_contra hne
    have K := H (-h/vy q)
    rw [ray_interior_iff] at K
    rw [div_mul_cancel₀ _ hne,add_neg_cancel] at K
    exact (lt_irrefl 0) K.1

theorem trapped_iff_no_boundary_hit (r : ℝ) {a h : ℝ} (hh : h∈Ioo 0 a)
    (x : ℝ) (q : UnitNormal) :
    trapped q ↔ ∀ t : ℝ,ray r h x q t∉boundary r a := by
  constructor
  · intro ht t H
    rw [ray_boundary_iff] at H
    simp [trapped] at ht
    rw [ht,mul_zero,add_zero] at H
    simp at H
    rcases H with H|H
    · exact hh.1.ne' H
    · exact hh.2.ne H
  · intro H
    by_contra hne
    apply H (-h/vy q)
    rw [ray_boundary_iff]
    rw [div_mul_cancel₀ _ hne,add_neg_cancel]
    simp

/-- Every nontrapped interior ray reaches the two opposite boundary
components in finite positive and negative times; the derivative of the
height, a true defining function, is nonzero at both crossings. -/
theorem interior_two_hits (r : ℝ) {a h : ℝ} (hh : h∈Ioo 0 a) (x : ℝ)
    (q : UnitNormal) (hq : ¬trapped q) :
    ∃ t₀ t₁ : ℝ, (ray r h x q t₀).2=0 ∧ (ray r h x q t₁).2=a ∧
      (t₀<0 ∧ 0<t₁ ∨ t₁<0 ∧ 0<t₀) ∧
      (∀ t, deriv (fun u : ℝ => (ray r h x q u).2) t=vy q ∧ vy q≠0) := by
  have hn : vy q≠0 := hq
  refine ⟨-h/vy q,(a-h)/vy q,?_,?_,?_,?_⟩
  · rw [ray_height,div_mul_cancel₀ _ hn,add_neg_cancel]
  · rw [ray_height,div_mul_cancel₀ _ hn]
    ring
  · rcases lt_or_gt_of_ne hn with H|H
    · exact Or.inr ⟨div_neg_of_pos_of_neg (sub_pos.mpr hh.2) H,
        div_pos_of_neg_of_neg (neg_lt_zero.mpr hh.1) H⟩
    · exact Or.inl ⟨div_neg_of_neg_of_pos (neg_lt_zero.mpr hh.1) H,
        div_pos (sub_pos.mpr hh.2) H⟩
  · intro t
    refine ⟨?_,hn⟩
    have HD : HasDerivAt (fun u : ℝ => (ray r h x q u).2) (vy q) t := by
      change HasDerivAt (fun u : ℝ => h+u*vy q) (vy q) t
      simpa using ((hasDerivAt_id' t).mul_const (vy q)).const_add h
    exact HD.deriv

theorem arbitrary_circumference (L : ℝ) (hL : 0<L) :
    ∃ r : ℝ, 0<r ∧ 2*r=L := ⟨L/2,by positivity,by ring⟩


theorem trapped_two_directions (q : UnitNormal) :
    trapped q ↔ q=normalParam 0 ∨ q=normalParam Real.pi := by
  constructor
  · intro h
    have hs := direction_units q
    change vy q=0 at h
    rw [h,zero_pow (by norm_num : 2≠0),add_zero] at hs
    have hx : vx q=1 ∨ vx q= -1 := sq_eq_one_iff.mp hs
    rcases hx with hx|hx
    · left
      apply Subtype.ext
      ext i
      fin_cases i
      · change vx q=vx (normalParam 0)
        simp [hx,vx_param]
      · change vy q=vy (normalParam 0)
        simp [h,vy_param]
    · right
      apply Subtype.ext
      ext i
      fin_cases i
      · change vx q=vx (normalParam Real.pi)
        simp [hx,vx_param]
      · change vy q=vy (normalParam Real.pi)
        simp [h,vy_param]
  · rintro (rfl|rfl) <;> simp [trapped,vy_param]

theorem two_directions_distinct : normalParam 0≠normalParam Real.pi := by
  intro H
  have K := congrArg vx H
  norm_num [vx_param] at K

/-- Both boundaries have exactly the same lifetime expression in physical
arc coordinates: time equals length for the genuine unit-speed ray. -/
def travelTime (a : ℝ) (q : UnitNormal) := a/|vy q|

def IsEntry (lower : Bool) (q : UnitNormal) : Prop :=
  if lower then 0<vy q else vy q<0

def entryHeight (a : ℝ) (lower : Bool) : ℝ := if lower then 0 else a
def exitHeight (a : ℝ) (lower : Bool) : ℝ := if lower then a else 0

theorem entry_first_exit (r : ℝ) {a : ℝ} (ha : 0<a) (x : ℝ) (q : UnitNormal)
    (lower : Bool) (hq : IsEntry lower q) :
    0<travelTime a q ∧
    ray r (entryHeight a lower) x q 0∈boundary r a ∧
    (ray r (entryHeight a lower) x q (travelTime a q)).2=exitHeight a lower ∧
    (∀ t : ℝ,ray r (entryHeight a lower) x q t∈interior r a ↔ 0<t ∧ t<travelTime a q) ∧
    (∀ t : ℝ,0<t → (ray r (entryHeight a lower) x q t∈boundary r a ↔ t=travelTime a q)) := by
  cases lower
  · have hv : vy q<0 := hq
    have hn : -vy q>0 := by linarith
    have he : travelTime a q=a/(-vy q) := by simp [travelTime,abs_of_neg hv]
    have Hexit : a+(a/(-vy q))*vy q=0 := by field_simp [ne_of_lt hv]; ring
    refine ⟨by rw [he]; positivity,by simp [boundary,ray_height,entryHeight],?_,?_,?_⟩
    · change a+travelTime a q*vy q=0
      rw [he,Hexit]
    · intro t
      rw [ray_interior_iff]
      change a+t*vy q∈Ioo 0 a ↔ 0<t ∧ t<travelTime a q
      rw [he,mem_Ioo,lt_div_iff₀ hn]
      constructor
      · intro H
        have htp : 0<t := by
          by_contra! Ht
          have HH := mul_nonneg_of_nonpos_of_nonpos Ht hv.le
          linarith [H.2]
        constructor
        · exact htp
        · linarith [H.1]
      · intro H
        have HH := mul_neg_of_pos_of_neg H.1 hv
        constructor <;> linarith [H.2]
    · intro t ht
      rw [ray_boundary_iff]
      change a+t*vy q∈({0,a}:Set ℝ) ↔ t=travelTime a q
      rw [he]
      have Ht : t*vy q<0 := mul_neg_of_pos_of_neg ht hv
      constructor
      · intro H
        simp only [mem_insert_iff,mem_singleton_iff] at H
        rcases H with H|H
        · apply (eq_div_iff hn.ne').mpr
          linarith
        · linarith
      · rintro rfl
        simp [Hexit]
  · have hv : 0<vy q := hq
    have he : travelTime a q=a/vy q := by simp [travelTime,abs_of_pos hv]
    refine ⟨by rw [he]; positivity,by simp [boundary,ray_height,entryHeight],?_,?_,?_⟩
    · simp [ray_height,entryHeight,exitHeight,he,div_mul_cancel₀ _ hv.ne']
    · intro t
      rw [ray_interior_iff]
      simp only [entryHeight,if_true,zero_add]
      rw [he,mem_Ioo,lt_div_iff₀ hv,mul_pos_iff_of_pos_right hv]
    · intro t ht
      rw [ray_boundary_iff]
      simp only [entryHeight,if_true,zero_add]
      rw [he]
      constructor
      · intro H
        simp only [mem_insert_iff,mem_singleton_iff] at H
        rcases H with H|H
        · exact False.elim ((mul_pos ht hv).ne' H)
        · exact (eq_div_iff hv.ne').mpr H
      · rintro rfl
        rw [div_mul_cancel₀ _ hv.ne']
        simp

/-- Strictly entering directions (normal component negative against the
corresponding actual outward unit normal). -/
def incoming (lower : Bool) : Set UnitNormal := {q | IsEntry lower q}
def trappedDirections : Set UnitNormal := {q | trapped q}

theorem incoming_measurable (lower : Bool) : MeasurableSet (incoming lower) := by
  cases lower
  · exact isOpen_lt vy_continuous continuous_const |>.measurableSet
  · exact isOpen_lt continuous_const vy_continuous |>.measurableSet

theorem trapped_measurable : MeasurableSet trappedDirections :=
  (isClosed_eq vy_continuous continuous_const).measurableSet

def dirMeasure : Measure UnitNormal := boundaryMeasure 1

instance dirMeasure_finite : IsFiniteMeasure dirMeasure := boundaryMeasure_finite 1

theorem direction_measure_apply (s : Set UnitNormal) (hs : MeasurableSet s) :
    dirMeasure s=volume (normalParam ⁻¹' s ∩ Ioc (-Real.pi) Real.pi) := by
  rw [dirMeasure,boundaryMeasure,ENNReal.ofReal_one,one_smul,
    Measure.map_apply normalParam_continuous.measurable hs,
    Measure.restrict_apply (normalParam_continuous.measurable hs)]

theorem full_direction_mass : dirMeasure univ=ENNReal.ofReal (2*Real.pi) := by
  rw [direction_measure_apply _ MeasurableSet.univ,preimage_univ,univ_inter,Real.volume_Ioc]
  congr 1
  ring

theorem trapped_angle_preimage :
    normalParam ⁻¹' trappedDirections ∩ Ioc (-Real.pi) Real.pi=({0,Real.pi}:Set ℝ) := by
  ext θ
  change (vy (normalParam θ)=0 ∧ θ∈Ioc (-Real.pi) Real.pi) ↔ θ∈({0,Real.pi}:Set ℝ)
  rw [vy_param]
  constructor
  · rintro ⟨hs,hθ⟩
    by_cases h0 : θ=0
    · simp [h0]
    by_cases hp : θ=Real.pi
    · simp [hp]
    rcases lt_or_gt_of_ne h0 with hlt|hgt
    · exact False.elim ((Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ.1).ne hs)
    · exact False.elim ((Real.sin_pos_of_pos_of_lt_pi hgt (lt_of_le_of_ne hθ.2 hp)).ne' hs)
  · intro H
    simp at H
    rcases H with rfl|rfl <;> simp [Real.pi_pos,Real.pi_pos.le,neg_lt_self Real.pi_pos]

theorem trapped_zero : dirMeasure trappedDirections=0 := by
  rw [direction_measure_apply _ trapped_measurable,trapped_angle_preimage]
  exact (by simp : ({0,Real.pi}:Set ℝ).Finite).measure_zero volume

theorem incoming_lower_preimage :
    normalParam ⁻¹' incoming true ∩ Ioc (-Real.pi) Real.pi=Ioo 0 Real.pi := by
  ext θ
  change ((0<vy (normalParam θ)) ∧ θ∈Ioc (-Real.pi) Real.pi) ↔ θ∈Ioo 0 Real.pi
  rw [vy_param]
  constructor
  · rintro ⟨hs,hθ⟩
    refine ⟨?_,?_⟩
    · by_contra! H
      rcases lt_or_eq_of_le H with H|rfl
      · exact (not_lt_of_ge (Real.sin_neg_of_neg_of_neg_pi_lt H hθ.1).le) hs
      · simp at hs
    · exact lt_of_le_of_ne hθ.2 (by intro H; rw [H,Real.sin_pi] at hs; exact (lt_irrefl 0) hs)
  · intro H
    exact ⟨Real.sin_pos_of_pos_of_lt_pi H.1 H.2,⟨by linarith [Real.pi_pos,H.1],H.2.le⟩⟩

theorem incoming_upper_preimage :
    normalParam ⁻¹' incoming false ∩ Ioc (-Real.pi) Real.pi=Ioo (-Real.pi) 0 := by
  ext θ
  change ((vy (normalParam θ)<0) ∧ θ∈Ioc (-Real.pi) Real.pi) ↔ θ∈Ioo (-Real.pi) 0
  rw [vy_param]
  constructor
  · rintro ⟨hs,hθ⟩
    refine ⟨hθ.1,?_⟩
    by_contra! H
    rcases lt_or_eq_of_le H with H|H
    · by_cases hp : θ=Real.pi
      · rw [hp,Real.sin_pi] at hs
        exact (lt_irrefl 0) hs
      · exact (not_lt_of_ge (Real.sin_pos_of_pos_of_lt_pi H (lt_of_le_of_ne hθ.2 hp)).le) hs
    · rw [←H,Real.sin_zero] at hs
      exact (lt_irrefl 0) hs
  · intro H
    exact ⟨Real.sin_neg_of_neg_of_neg_pi_lt H.2 H.1,⟨H.1,by linarith [Real.pi_pos,H.2]⟩⟩

theorem incoming_mass (lower : Bool) : dirMeasure (incoming lower)=ENNReal.ofReal Real.pi := by
  rw [direction_measure_apply _ (incoming_measurable lower)]
  cases lower
  · rw [incoming_upper_preimage,Real.volume_Ioo,sub_neg_eq_add,zero_add]
  · rw [incoming_lower_preimage,Real.volume_Ioo,sub_zero]

def fluxDensity (q : UnitNormal) : ℝ≥0∞ := ENNReal.ofReal |vy q|
def timeReadout (a : ℝ) (q : UnitNormal) : ℝ≥0∞ := ENNReal.ofReal (travelTime a q)

theorem density_measurable : Measurable fluxDensity := by
  exact ENNReal.measurable_ofReal.comp vy_continuous.abs.measurable

theorem time_measurable (a : ℝ) : Measurable (timeReadout a) :=
  ENNReal.measurable_ofReal.comp (measurable_const.div vy_continuous.abs.measurable)

def incomingFlux (lower : Bool) : Measure UnitNormal :=
  (dirMeasure.restrict (incoming lower)).withDensity fluxDensity

theorem flux_time_cancel (a : ℝ) (lower : Bool) {q : UnitNormal} (hq : q∈incoming lower) :
    fluxDensity q*timeReadout a q=ENNReal.ofReal a := by
  have hn : vy q≠0 := by
    cases lower
    · exact (show vy q<0 from hq).ne
    · exact (show 0<vy q from hq).ne' 
  rw [fluxDensity,timeReadout,travelTime,←ENNReal.ofReal_mul (abs_nonneg _),
    mul_div_cancel₀ a (abs_ne_zero.mpr hn)]

instance incomingFlux_sfinite (lower : Bool) : SFinite (incomingFlux lower) := by
  unfold incomingFlux
  infer_instance

theorem incoming_time_integral (a : ℝ) (lower : Bool) :
    (∫⁻ q, timeReadout a q ∂incomingFlux lower)=ENNReal.ofReal (a*Real.pi) := by
  rw [incomingFlux,lintegral_withDensity_eq_lintegral_mul _ density_measurable (time_measurable a)]
  calc
    _ = ∫⁻ q, ENNReal.ofReal a ∂dirMeasure.restrict (incoming lower) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (incoming_measurable lower)] with q hq
      exact flux_time_cancel a lower hq
    _ = ENNReal.ofReal (a*Real.pi) := by
      rw [lintegral_const,Measure.restrict_apply_univ,incoming_mass,←ENNReal.ofReal_mul' Real.pi_pos.le]

variable (r : ℝ) [Fact (0<2*r)]

/-- Actual boundary arc measure is Haar measure on the physical length
quotient, whose fundamental interval has length 2*r. -/
def boundaryFlux (lower : Bool) : Measure (Circ r × UnitNormal) :=
  (volume : Measure (Circ r)).prod (incomingFlux lower)

def phaseMeasure (a : ℝ) : Measure (Point r × UnitNormal) :=
  ((volume : Measure (Circ r)).prod ((volume : Measure ℝ).restrict (Ioo 0 a))).prod dirMeasure

theorem boundary_flux_time (a : ℝ) (lower : Bool) :
    (∫⁻ w, timeReadout a w.2 ∂boundaryFlux r lower)=ENNReal.ofReal (Real.pi*(2*r)*a) := by
  have H : Measurable (fun w : Circ r × UnitNormal => timeReadout a w.2) := (time_measurable a).comp measurable_snd
  rw [boundaryFlux,lintegral_prod _ H.aemeasurable]
  simp only [incoming_time_integral,lintegral_const,AddCircle.measure_univ]
  rw [←ENNReal.ofReal_mul' (Fact.out : 0<2*r).le]
  congr 1
  ring

theorem phase_volume (a : ℝ) :
    (phaseMeasure r a) univ=ENNReal.ofReal (2*Real.pi*(2*r)*a) := by
  rw [phaseMeasure,←univ_prod_univ,Measure.prod_prod,←univ_prod_univ,Measure.prod_prod,
    AddCircle.measure_univ,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,full_direction_mass,
    ←ENNReal.ofReal_mul (Fact.out : 0<2*r).le,←ENNReal.ofReal_mul' (by positivity : 0≤2*Real.pi)]
  congr 1
  ring

theorem trapped_phase_null (a : ℝ) :
    phaseMeasure r a (univ ×ˢ trappedDirections)=0 := by
  rw [phaseMeasure,Measure.prod_prod,trapped_zero,mul_zero]

/-- Math Workspace anchor: h-1d45606f7a180761
Exercise 21.3. On the actual flat cylinder the two trapped directions
violate the pointwise non-trapping hypothesis; nevertheless they have
zero product Liouville measure. Direct incoming flux integrals equal the
full phase volume, with no appeal to the general Santaló theorem. -/
theorem cylinder_flux_exercise (a : ℝ) (ha : 0<a) :
    (∃ (h x : ℝ) (q : UnitNormal), h∈Ioo 0 a ∧ ∀ t : ℝ,ray r h x q t∈interior r a) ∧
    trappedDirections={normalParam 0,normalParam Real.pi} ∧
    phaseMeasure r a (univ ×ˢ trappedDirections)=0 ∧
    (∀ (x : ℝ) (q : UnitNormal) (lower : Bool), IsEntry lower q →
      0<travelTime a q ∧
      (ray r (entryHeight a lower) x q (travelTime a q)).2=exitHeight a lower ∧
      ∀ t : ℝ,0<t → (ray r (entryHeight a lower) x q t∈boundary r a ↔ t=travelTime a q)) ∧
    (∫⁻ w, timeReadout a w.2 ∂boundaryFlux r true)=ENNReal.ofReal (Real.pi*(2*r)*a) ∧
    (∫⁻ w, timeReadout a w.2 ∂boundaryFlux r false)=ENNReal.ofReal (Real.pi*(2*r)*a) ∧
    (∫⁻ w, timeReadout a w.2 ∂boundaryFlux r true)+
      (∫⁻ w, timeReadout a w.2 ∂boundaryFlux r false)=(phaseMeasure r a) univ := by
  refine ⟨⟨a/2,0,normalParam 0,⟨by linarith,by linarith⟩,
    (trapped_iff_no_boundary r ⟨by linarith,by linarith⟩ 0 _).mp (by simp [trapped,vy_param])⟩,
    ?_,trapped_phase_null r a,?_,boundary_flux_time r a true,boundary_flux_time r a false,?_⟩
  · ext q
    simp [trappedDirections,trapped_two_directions,Set.mem_insert_iff]
  · intro x q lower hq
    obtain ⟨ht,_,he,_,hf⟩ := entry_first_exit r ha x q lower hq
    exact ⟨ht,he,hf⟩
  · have hr : 0<2*r := Fact.out
    rw [boundary_flux_time,boundary_flux_time,phase_volume r a,←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end
end MathLibrary.DifferentialGeometry.CylinderFlux
