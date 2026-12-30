import MathLibrary.DifferentialGeometry.CliffordIndex

namespace MathLibrary.DifferentialGeometry.CliffordCoordinateEnergy
open Set Metric MeasureTheory Module
open scoped Topology Real InnerProductSpace RealInnerProductSpace BigOperators ENNReal Pointwise

noncomputable section
open MathLibrary.DifferentialGeometry.FiberMoment (E swap swap_read_self)
open MathLibrary.DifferentialGeometry.CliffordMinimal
  (unitMeasure unitArea unitArea_pos radiusMap radiusMap_continuous radiusMeasure actual_radius_area)
open MathLibrary.DifferentialGeometry.SphericalFoci (Ambient first second shape)

abbrev Sphere (m : ℕ) (r : ℝ) := Metric.sphere (0:E m) r

theorem sphere_norm {m : ℕ} {r : ℝ} (u : Sphere m r) : ‖u.val‖=r := by
  simpa only [Metric.mem_sphere,dist_zero_right] using u.property

/-- Restriction of a true orthogonal map to the actual unit sphere. -/
def sphereIso {m : ℕ} (e : E m≃ₗᵢ[ℝ] E m) : Sphere m 1≃ᵐ Sphere m 1 where
  toFun u := ⟨e u.val,by rw [Metric.mem_sphere,dist_zero_right,e.norm_map,sphere_norm u]⟩
  invFun u := ⟨e.symm u.val,by rw [Metric.mem_sphere,dist_zero_right,e.symm.norm_map,sphere_norm u]⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv u := Subtype.ext (e.apply_symm_apply u.val)
  measurable_toFun := (e.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun := (e.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

theorem sphereIso_read {m : ℕ} (e : E m≃ₗᵢ[ℝ] E m) (u : Sphere m 1) :
    (sphereIso e u).val=e u.val := rfl

theorem sphereIso_cone {m : ℕ} (e : E m≃ₗᵢ[ℝ] E m) (A : Set (Sphere m 1)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (sphereIso e ⁻¹' A))=
      e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨r,hr,e u.val,⟨sphereIso e u,hu,rfl⟩,(e.map_smul r u.val).symm⟩
  · intro hx
    obtain ⟨r,hr,y,⟨u,hu,rfl⟩,hEq⟩ := hx
    let v := (sphereIso e).symm u
    refine ⟨r,hr,v.val,⟨v,?_,rfl⟩,?_⟩
    · change sphereIso e v∈A
      simpa [v] using hu
    · apply e.injective
      rw [e.map_smul]
      have H := congrArg Subtype.val ((sphereIso e).apply_symm_apply u)
      change e v.val=u.val at H
      rw [H]
      exact hEq

/-- Haar polar surface measure is invariant under the actual restricted
orthogonal map; prove via the defining radial cone, not an assumed
coordinate moment. -/
theorem sphereIso_preserves {m : ℕ} (e : E m≃ₗᵢ[ℝ] E m) :
    MeasurePreserving (sphereIso e) (unitMeasure m) (unitMeasure m) := by
  refine ⟨(sphereIso e).measurable,?_⟩
  ext A hA
  rw [Measure.map_apply (sphereIso e).measurable hA]
  change (volume : Measure (E m)).toSphere (sphereIso e ⁻¹' A)=(volume : Measure (E m)).toSphere A
  rw [Measure.toSphere_apply' (volume : Measure (E m)) ((sphereIso e).measurable hA),Measure.toSphere_apply' (volume : Measure (E m)) hA,
    sphereIso_cone]
  have H : (volume : Measure (E m)) (e ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' A))=
      volume (Ioo (0:ℝ) 1 • Subtype.val '' A) := by
    change volume (e.toHomeomorph ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' A))=_
    rw [←e.toHomeomorph.measurableEmbedding.map_apply (volume : Measure (E m))]
    change Measure.map e volume _=_
    rw [e.measurePreserving.map_eq]
  rw [H]

theorem diagonal_equal {m : ℕ} (i j : Fin (m+1)) :
    (∫ u : Sphere m 1,u.val i^2 ∂unitMeasure m)=(∫ u : Sphere m 1,u.val j^2 ∂unitMeasure m) := by
  have H := (sphereIso_preserves (swap i j)).integral_comp'
    (fun u : Sphere m 1=>u.val i^2)
  simp only [sphereIso_read,swap_read_self] at H
  exact H.symm

theorem continuous_coordinate {m : ℕ} {r : ℝ} (i : Fin (m+1)) :
    Continuous (fun u : Sphere m r=>u.val i) :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

theorem unit_coord_integrable {m : ℕ} (i : Fin (m+1)) :
    Integrable (fun u : Sphere m 1=>u.val i^2) (unitMeasure m) := by
  letI : IsFiniteMeasure (unitMeasure m) := by unfold unitMeasure; infer_instance
  exact (continuous_coordinate i).pow 2 |>.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem unit_coord_moment {m : ℕ} (i : Fin (m+1)) :
    (∫ u : Sphere m 1,u.val i^2 ∂unitMeasure m)=unitArea m/(m+1:ℝ) := by
  have Hnorm : (fun _ : Sphere m 1=>(1:ℝ))=(fun u=>∑ j : Fin (m+1),u.val j^2) := by
    funext u
    rw [←EuclideanSpace.real_norm_sq_eq,sphere_norm u,one_pow]
  have H : (∫ u : Sphere m 1,(1:ℝ) ∂unitMeasure m)=
      ∑ j : Fin (m+1),∫ u : Sphere m 1,u.val j^2 ∂unitMeasure m := by
    rw [Hnorm,integral_finset_sum _ (fun j _=>unit_coord_integrable j)]
  rw [integral_const,smul_eq_mul,mul_one] at H
  simp_rw [diagonal_equal _ i] at H
  have HC : unitArea m=(m+1:ℝ)*(∫ u : Sphere m 1,u.val i^2 ∂unitMeasure m) := by
    unfold unitArea
    simpa using H
  apply (eq_div_iff (by positivity : (m+1:ℝ)≠0)).mpr
  rw [mul_comm]
  exact HC.symm

/-- The original coordinate f=u_i on a radius-r sphere parameterized
by x=r u, now defined on the actual radius sphere itself. -/
def coordinate {m : ℕ} {r : ℝ} (i : Fin (m+1)) (x : Sphere m r) : ℝ := x.val i/r

theorem coordinate_continuous {m : ℕ} {r : ℝ} (i : Fin (m+1)) :
    Continuous (coordinate (r:=r) i) := (continuous_coordinate i).div_const r

theorem coordinate_radiusMap {m : ℕ} {r : ℝ} (hr : 0<r) (i : Fin (m+1)) (u : Sphere m 1) :
    coordinate i (radiusMap m r hr u)=u.val i := by
  change r*u.val i/r=u.val i
  field_simp [hr.ne']

theorem radius_coord_moment {m : ℕ} {r : ℝ} (hr : 0<r) (i : Fin (m+1)) :
    (∫ x : Sphere m r,coordinate i x^2 ∂radiusMeasure m r hr)=
      (radiusMeasure m r hr).real univ/(m+1:ℝ) := by
  rw [actual_radius_area,radiusMeasure,integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hr.le _),smul_eq_mul,
    integral_map (radiusMap_continuous m r hr).measurable.aemeasurable
      ((coordinate_continuous i).pow 2).aestronglyMeasurable]
  simp_rw [coordinate_radiusMap hr]
  rw [unit_coord_moment]
  ring

theorem radius_coord_integrable {m : ℕ} {r : ℝ} (hr : 0<r) (i : Fin (m+1)) :
    Integrable (fun x : Sphere m r=>coordinate i x^2) (radiusMeasure m r hr) :=
  (coordinate_continuous i).pow 2 |>.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def unitDirection {m : ℕ} {r : ℝ} (x : Sphere m r) : E m := r⁻¹ • x.val

theorem unitDirection_norm {m : ℕ} {r : ℝ} (hr : 0<r) (x : Sphere m r) :
    ‖unitDirection x‖=1 := by
  rw [unitDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),sphere_norm x,inv_mul_cancel₀ hr.ne']

theorem unitDirection_read {m : ℕ} {r : ℝ} (i : Fin (m+1)) (x : Sphere m r) :
    unitDirection x i=coordinate i x := by
  change r⁻¹*x.val i=x.val i/r
  ring

theorem single_inner {m : ℕ} (i : Fin (m+1)) (x : E m) :
    ⟪EuclideanSpace.single i (1:ℝ),x⟫_ℝ=x i := by
  have H := EuclideanSpace.inner_single_left (𝕜:=ℝ) i 1 x
  simpa using H

theorem single_norm {m : ℕ} (i : Fin (m+1)) : ‖(EuclideanSpace.single i (1:ℝ) : E m)‖=1 := by
  simp [EuclideanSpace.single,PiLp.norm_single]

/-- Actual tangent gradient of the normalized linear coordinate on
the radius sphere. The pairing with every genuine tangent vector
is the derivative of the actual coordinate extension. -/
def gradient {m : ℕ} {r : ℝ} (i : Fin (m+1)) (x : Sphere m r) : E m :=
  r⁻¹ • (EuclideanSpace.single i 1-coordinate i x • unitDirection x)

theorem gradient_tangent {m : ℕ} {r : ℝ} (hr : 0<r) (i : Fin (m+1)) (x : Sphere m r) :
    ⟪unitDirection x,gradient i x⟫_ℝ=0 := by
  have H : ⟪unitDirection x,EuclideanSpace.single i (1:ℝ)⟫_ℝ=coordinate i x := by
    rw [real_inner_comm,single_inner,unitDirection_read]
  rw [gradient,real_inner_smul_right,inner_sub_right,real_inner_smul_right,H,
    real_inner_self_eq_norm_sq,unitDirection_norm hr,one_pow]
  ring

theorem gradient_pair {m : ℕ} {r : ℝ} (i : Fin (m+1)) (x : Sphere m r) (w : E m)
    (hw : ⟪unitDirection x,w⟫_ℝ=0) :
    ⟪gradient i x,w⟫_ℝ=w i/r := by
  rw [gradient,real_inner_smul_left,inner_sub_left,real_inner_smul_left,single_inner,hw]
  ring

theorem coordinate_extension_hasFDerivAt {m : ℕ} (r : ℝ) (i : Fin (m+1)) (x : E m) :
    HasFDerivAt (fun y : E m=>y i/r) (r⁻¹ • (EuclideanSpace.proj i : E m→L[ℝ] ℝ)) x := by
  convert ((EuclideanSpace.proj i : E m→L[ℝ] ℝ).hasFDerivAt.const_smul r⁻¹) using 1
  funext y
  change y i/r=r⁻¹*y i
  ring

theorem coordinate_extension_derivative {m : ℕ} (r : ℝ) (i : Fin (m+1)) (x w : E m) :
    fderiv ℝ (fun y : E m=>y i/r) x w=w i/r := by
  rw [(coordinate_extension_hasFDerivAt r i x).fderiv]
  change r⁻¹*w i=w i/r
  ring

theorem gradient_is_derivative {m : ℕ} {r : ℝ} (i : Fin (m+1)) (x : Sphere m r) (w : E m)
    (hw : ⟪unitDirection x,w⟫_ℝ=0) :
    ⟪gradient i x,w⟫_ℝ=fderiv ℝ (fun y : E m=>y i/r) x.val w := by
  rw [gradient_pair i x w hw,coordinate_extension_derivative]

theorem gradient_square {m : ℕ} {r : ℝ} (hr : 0<r) (i : Fin (m+1)) (x : Sphere m r) :
    ‖gradient i x‖^2=(1-coordinate i x^2)/r^2 := by
  have hunit := unitDirection_norm hr x
  have hc : ⟪(EuclideanSpace.single i (1:ℝ) : E m),unitDirection x⟫_ℝ=coordinate i x := by
    rw [single_inner,unitDirection_read]
  have hc' : ⟪unitDirection x,EuclideanSpace.single i (1:ℝ)⟫_ℝ=coordinate i x := by
    rwa [real_inner_comm]
  rw [gradient,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    ←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [real_inner_smul_left,real_inner_smul_right,hc,hc',real_inner_self_eq_norm_sq,
    single_norm,one_pow]
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hunit,one_pow,mul_one]
  ring

theorem gradient_sq_integrable {m : ℕ} {r : ℝ} (hr : 0<r) (i : Fin (m+1)) :
    Integrable (fun x : Sphere m r=>‖gradient i x‖^2) (radiusMeasure m r hr) := by
  simp_rw [gradient_square hr]
  exact ((integrable_const (1:ℝ)).sub (radius_coord_integrable hr i)).div_const _

theorem gradient_integral {m : ℕ} {r : ℝ} (hr : 0<r) (i : Fin (m+1)) :
    (∫ x : Sphere m r,‖gradient i x‖^2 ∂radiusMeasure m r hr)=
      (m:ℝ)/r^2*(∫ x : Sphere m r,coordinate i x^2 ∂radiusMeasure m r hr) := by
  simp_rw [gradient_square hr]
  rw [integral_div,integral_sub (integrable_const _) (radius_coord_integrable hr i),integral_const,
    smul_eq_mul,mul_one,radius_coord_moment hr i]
  field_simp
  ring

section Product
variable {p q : ℕ} {r s : ℝ}

def productMeasure (p q : ℕ) (r s : ℝ) (hr : 0<r) (hs : 0<s) :
    Measure (Sphere p r × Sphere q s) :=
  (radiusMeasure p r hr).prod (radiusMeasure q s hs)

def f (i : Fin (p+1)) (z : Sphere p r×Sphere q s) : ℝ := coordinate i z.1
def g (i : Fin (p+1)) (j : Fin (q+1)) (z : Sphere p r×Sphere q s) : ℝ :=
  coordinate i z.1*coordinate j z.2

def gradF (i : Fin (p+1)) (z : Sphere p r×Sphere q s) : Ambient p q :=
  first (gradient i z.1)

def gradG (i : Fin (p+1)) (j : Fin (q+1)) (z : Sphere p r×Sphere q s) : Ambient p q :=
  WithLp.toLp 2 (coordinate j z.2 • gradient i z.1,coordinate i z.1 • gradient j z.2)

theorem gradF_square (i : Fin (p+1)) (z : Sphere p r×Sphere q s) :
    ‖gradF i z‖^2=‖gradient i z.1‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖gradient i z.1‖^2+‖(0:E q)‖^2=_
  simp

theorem gradG_square (i : Fin (p+1)) (j : Fin (q+1)) (z : Sphere p r×Sphere q s) :
    ‖gradG i j z‖^2=‖gradient i z.1‖^2*coordinate j z.2^2+
      coordinate i z.1^2*‖gradient j z.2‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖coordinate j z.2 • gradient i z.1‖^2+‖coordinate i z.1 • gradient j z.2‖^2=_
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

/-- Both product-gradient formulae represent genuine first derivatives
in the actual tangent directions, by the linear coordinate extension
and product rule. -/
theorem gradF_pair (i : Fin (p+1)) (z : Sphere p r×Sphere q s) (w : Ambient p q)
    (hw : ⟪unitDirection z.1,w.fst⟫_ℝ=0) :
    ⟪gradF i z,w⟫_ℝ=w.fst i/r := by
  rw [WithLp.prod_inner_apply]
  change ⟪gradient i z.1,w.fst⟫_ℝ+⟪(0:E q),w.snd⟫_ℝ=_
  rw [gradient_pair i z.1 w.fst hw,inner_zero_left,add_zero]

theorem gradG_pair (i : Fin (p+1)) (j : Fin (q+1)) (z : Sphere p r×Sphere q s) (w : Ambient p q)
    (hw₁ : ⟪unitDirection z.1,w.fst⟫_ℝ=0) (hw₂ : ⟪unitDirection z.2,w.snd⟫_ℝ=0) :
    ⟪gradG i j z,w⟫_ℝ=coordinate j z.2*(w.fst i/r)+coordinate i z.1*(w.snd j/s) := by
  rw [WithLp.prod_inner_apply]
  change ⟪coordinate j z.2 • gradient i z.1,w.fst⟫_ℝ+
    ⟪coordinate i z.1 • gradient j z.2,w.snd⟫_ℝ=_
  rw [real_inner_smul_left,real_inner_smul_left,gradient_pair i z.1 w.fst hw₁,
    gradient_pair j z.2 w.snd hw₂]

theorem gradF_actual_derivative (i : Fin (p+1)) (z : Sphere p r×Sphere q s) (w : Ambient p q)
    (hw : ⟪unitDirection z.1,w.fst⟫_ℝ=0) :
    ⟪gradF i z,w⟫_ℝ=fderiv ℝ (fun x : Ambient p q=>x.fst i/r)
      (WithLp.toLp 2 (z.1.val,z.2.val)) w := by
  have H := (coordinate_extension_hasFDerivAt r i z.1.val).comp
    (WithLp.toLp 2 (z.1.val,z.2.val)) (WithLp.fstL 2 ℝ (E p) (E q)).hasFDerivAt
  have HH := H.fderiv
  change fderiv ℝ (fun x : Ambient p q=>x.fst i/r)
    (WithLp.toLp 2 (z.1.val,z.2.val))=_ at HH
  rw [gradF_pair i z w hw,HH]
  change w.fst i/r=r⁻¹*w.fst i
  ring

theorem gradG_actual_derivative (i : Fin (p+1)) (j : Fin (q+1)) (z : Sphere p r×Sphere q s)
    (w : Ambient p q) (hw₁ : ⟪unitDirection z.1,w.fst⟫_ℝ=0)
    (hw₂ : ⟪unitDirection z.2,w.snd⟫_ℝ=0) :
    ⟪gradG i j z,w⟫_ℝ=fderiv ℝ (fun x : Ambient p q=>(x.fst i/r)*(x.snd j/s))
      (WithLp.toLp 2 (z.1.val,z.2.val)) w := by
  have H₁ := (coordinate_extension_hasFDerivAt r i z.1.val).comp
    (WithLp.toLp 2 (z.1.val,z.2.val)) (WithLp.fstL 2 ℝ (E p) (E q)).hasFDerivAt
  have H₂ := (coordinate_extension_hasFDerivAt s j z.2.val).comp
    (WithLp.toLp 2 (z.1.val,z.2.val)) (WithLp.sndL 2 ℝ (E p) (E q)).hasFDerivAt
  have H := H₁.mul H₂
  have HH := H.fderiv
  change fderiv ℝ (fun x : Ambient p q=>(x.fst i/r)*(x.snd j/s))
    (WithLp.toLp 2 (z.1.val,z.2.val))=_ at HH
  rw [gradG_pair i j z w hw₁ hw₂,HH]
  change (z.2.val j/s)*(w.fst i/r)+(z.1.val i/r)*(w.snd j/s)=_
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  change _=(z.1.val i/r)*(s⁻¹*w.snd j)+(z.2.val j/s)*(r⁻¹*w.fst i)
  ring

theorem f_sq_integral (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) :
    (∫ z,f i z^2 ∂productMeasure p q r s hr hs)=
    (∫ x : Sphere p r,coordinate i x^2 ∂radiusMeasure p r hr)*(radiusMeasure q s hs).real univ := by
  unfold productMeasure
  have H : (fun z : Sphere p r×Sphere q s=>f i z^2)=
      (fun z=>coordinate i z.1^2*(1:ℝ)) := by funext z; simp [f]
  rw [H,integral_prod_mul (fun x : Sphere p r=>coordinate i x^2) (fun _ : Sphere q s=>(1:ℝ)),integral_const,smul_eq_mul,mul_one]

theorem g_sq_integral (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) (j : Fin (q+1)) :
    (∫ z,g i j z^2 ∂productMeasure p q r s hr hs)=
    (∫ x : Sphere p r,coordinate i x^2 ∂radiusMeasure p r hr)*
    (∫ y : Sphere q s,coordinate j y^2 ∂radiusMeasure q s hs) := by
  unfold productMeasure
  simp_rw [g,mul_pow]
  exact integral_prod_mul (fun x : Sphere p r=>coordinate i x^2) (fun y : Sphere q s=>coordinate j y^2)

theorem f_energy (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) :
    (∫ z,‖gradF i z‖^2 ∂productMeasure p q r s hr hs)=
    (p:ℝ)/r^2*(∫ z,f i z^2 ∂productMeasure p q r s hr hs) := by
  rw [f_sq_integral]
  unfold productMeasure
  have H : (fun z : Sphere p r×Sphere q s=>‖gradF i z‖^2)=
      (fun z=>‖gradient i z.1‖^2*(1:ℝ)) := by funext z; rw [gradF_square,mul_one]
  rw [H,integral_prod_mul (fun x : Sphere p r=>‖gradient i x‖^2) (fun _ : Sphere q s=>(1:ℝ)),gradient_integral hr i,integral_const,smul_eq_mul,mul_one]
  ring

theorem g_energy (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) (j : Fin (q+1)) :
    (∫ z,‖gradG i j z‖^2 ∂productMeasure p q r s hr hs)=
    ((p:ℝ)/r^2+(q:ℝ)/s^2)*(∫ z,g i j z^2 ∂productMeasure p q r s hr hs) := by
  rw [g_sq_integral]
  unfold productMeasure
  simp_rw [gradG_square]
  rw [integral_add ((gradient_sq_integrable hr i).mul_prod (radius_coord_integrable hs j))
      ((radius_coord_integrable hr i).mul_prod (gradient_sq_integrable hs j)),
    integral_prod_mul (fun x : Sphere p r=>‖gradient i x‖^2) (fun y : Sphere q s=>coordinate j y^2),
    integral_prod_mul (fun x : Sphere p r=>coordinate i x^2) (fun y : Sphere q s=>‖gradient j y‖^2),
    gradient_integral hr i,gradient_integral hs j]
  ring

/-- The actual quadratic form (39.4) at the minimal product, for
which the source established |S|²+n=2n. -/
def QF (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) : ℝ :=
  (∫ z,‖gradF i z‖^2 ∂productMeasure p q r s hr hs)-
    (2*(p+q:ℕ):ℝ)*(∫ z,f i z^2 ∂productMeasure p q r s hr hs)

def QG (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) (j : Fin (q+1)) : ℝ :=
  (∫ z,‖gradG i j z‖^2 ∂productMeasure p q r s hr hs)-
    (2*(p+q:ℕ):ℝ)*(∫ z,g i j z^2 ∂productMeasure p q r s hr hs)

theorem f_sq_integrable (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) :
    Integrable (fun z : Sphere p r×Sphere q s=>f i z^2) (productMeasure p q r s hr hs) := by
  have H : (fun z : Sphere p r×Sphere q s=>f i z^2)=
      (fun z=>coordinate i z.1^2*(1:ℝ)) := by funext z; simp [f]
  rw [H,productMeasure]
  exact (radius_coord_integrable hr i).mul_prod (integrable_const _)

theorem gradF_sq_integrable (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) :
    Integrable (fun z : Sphere p r×Sphere q s=>‖gradF i z‖^2) (productMeasure p q r s hr hs) := by
  have H : (fun z : Sphere p r×Sphere q s=>‖gradF i z‖^2)=
      (fun z=>‖gradient i z.1‖^2*(1:ℝ)) := by funext z; rw [gradF_square,mul_one]
  rw [H,productMeasure]
  exact (gradient_sq_integrable hr i).mul_prod (integrable_const _)

theorem g_sq_integrable (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) (j : Fin (q+1)) :
    Integrable (fun z : Sphere p r×Sphere q s=>g i j z^2) (productMeasure p q r s hr hs) := by
  unfold productMeasure
  simp_rw [g,mul_pow]
  exact (radius_coord_integrable hr i).mul_prod (radius_coord_integrable hs j)

theorem gradG_sq_integrable (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) (j : Fin (q+1)) :
    Integrable (fun z : Sphere p r×Sphere q s=>‖gradG i j z‖^2) (productMeasure p q r s hr hs) := by
  unfold productMeasure
  simp_rw [gradG_square]
  exact ((gradient_sq_integrable hr i).mul_prod (radius_coord_integrable hs j)).add
    ((radius_coord_integrable hr i).mul_prod (gradient_sq_integrable hs j))

theorem QF_actual (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) :
    QF (p:=p) (q:=q) hr hs i=
      ∫ z,‖gradF i z‖^2-(2*(p+q:ℕ):ℝ)*f i z^2 ∂productMeasure p q r s hr hs := by
  rw [integral_sub (gradF_sq_integrable hr hs i)
    ((f_sq_integrable hr hs i).const_mul _),integral_const_mul]
  rfl

theorem QG_actual (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) (j : Fin (q+1)) :
    QG hr hs i j=
      ∫ z,‖gradG i j z‖^2-(2*(p+q:ℕ):ℝ)*g i j z^2 ∂productMeasure p q r s hr hs := by
  rw [integral_sub (gradG_sq_integrable hr hs i j)
    ((g_sq_integrable hr hs i j).const_mul _),integral_const_mul]
  rfl

theorem f_integral_positive (hr : 0<r) (hs : 0<s) (i : Fin (p+1)) :
    0<(∫ z,f i z^2 ∂productMeasure p q r s hr hs) := by
  rw [f_sq_integral,radius_coord_moment hr,actual_radius_area,actual_radius_area]
  exact mul_pos (div_pos (mul_pos (pow_pos hr _) (unitArea_pos p)) (by positivity))
    (mul_pos (pow_pos hs _) (unitArea_pos q))

theorem minimal_frequency (hp : 0<p) (hq : 0<q)
    (hr : r^2=(p:ℝ)/(p+q:ℕ)) (hs : s^2=(q:ℝ)/(p+q:ℕ)) :
    (p:ℝ)/r^2=(p+q:ℕ) ∧ (q:ℝ)/s^2=(p+q:ℕ) := by
  have hp' : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have hn : ((p+q:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : p+q≠0)
  constructor
  · rw [hr]
    field_simp
  · rw [hs]
    field_simp

/-- Math Workspace anchor: h-27d6d9b40e196f11
On the true minimal spherical product with the source radii, the
coordinate mode has negative Jacobi form and the double-coordinate
mode has zero form, as computed by actual measure integration. -/
theorem original_exercise (hp : 0<p) (hq : 0<q) (hr : 0<r) (hs : 0<s)
    (hr₀ : r^2=(p:ℝ)/(p+q:ℕ)) (hs₀ : s^2=(q:ℝ)/(p+q:ℕ))
    (i : Fin (p+1)) (j : Fin (q+1)) :
    QF (p:=p) (q:=q) hr hs i= -((p+q:ℕ):ℝ)*(∫ z,f i z^2 ∂productMeasure p q r s hr hs) ∧
    QF (p:=p) (q:=q) hr hs i<0 ∧ QG hr hs i j=0 := by
  have H := minimal_frequency hp hq hr₀ hs₀
  have hF : QF (p:=p) (q:=q) hr hs i= -((p+q:ℕ):ℝ)*(∫ z,f i z^2 ∂productMeasure p q r s hr hs) := by
    rw [QF,f_energy,H.1]
    push_cast
    ring
  refine ⟨hF,?_,?_⟩
  · rw [hF]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by exact_mod_cast (by omega : 0<p+q))) (f_integral_positive hr hs i)
  · rw [QG,g_energy,H.1,H.2]
    push_cast
    ring

/-- The actual coordinate product is the zero Jacobi eigenfunction
using the source's known first-by-first Laplace eigenfunction
identity. This is not an independent construction of the full
Laplace-Beltrami operator. -/
theorem double_coordinate_kernel (Δ : (Sphere p r×Sphere q s→ℝ)→ₗ[ℝ]
    (Sphere p r×Sphere q s→ℝ)) (i : Fin (p+1)) (j : Fin (q+1))
    (sourceEigen : Δ (g i j)=(-2*((p+q:ℕ):ℝ)) • g i j) :
    Δ (g i j)+(2*((p+q:ℕ):ℝ)) • g i j=0 := by
  rw [sourceEigen]
  module

end Product
end
end MathLibrary.DifferentialGeometry.CliffordCoordinateEnergy
