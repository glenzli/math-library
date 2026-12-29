import MathLibrary.DifferentialGeometry.GeodesicSpeed

namespace MathLibrary.DifferentialGeometry.GeodesicReparam
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I J : Opens ℝ}

/-- The actual C² time map J→I, not required to be injective, monotone,
surjective, or to have nonzero derivative. -/
structure TimeMap (I J : Opens ℝ) where
  f : ℝ → ℝ
  maps : MapsTo f J I
  c2 : ContDiffOn ℝ 2 f J

def timePoint (φ : TimeMap I J) (s : ↥J) : ↥I := ⟨φ.f s,φ.maps s.property⟩

theorem time_hasDeriv (φ : TimeMap I J) (s : ↥J) :
    HasDerivAt φ.f (deriv φ.f s) s :=
  ((φ.c2.contDiffAt (J.isOpen.mem_nhds s.property)).differentiableAt (by norm_num)).hasDerivAt

theorem time_deriv_c1 (φ : TimeMap I J) : ContDiffOn ℝ 1 (deriv φ.f) J :=
  φ.c2.deriv_of_isOpen J.isOpen (by norm_num)

theorem time_second_hasDeriv (φ : TimeMap I J) (s : ↥J) :
    HasDerivAt (deriv φ.f) (deriv (deriv φ.f) s) s :=
  (((time_deriv_c1 φ).contDiffAt (J.isOpen.mem_nhds s.property)).differentiableAt
    (by norm_num)).hasDerivAt

/-- The real composition of the original C² curve and arbitrary true C²
time map, on the new actual parameter domain. -/
def reparam (γ : C2Curve U I) (φ : TimeMap I J) : C2Curve U J where
  x := γ.x ∘ φ.f
  maps := γ.maps.comp φ.maps
  c1 := (γ.c2.comp φ.c2 φ.maps).of_le (by norm_num)
  c2 := γ.c2.comp φ.c2 φ.maps

omit [Nonempty ↥U] in
theorem reparam_point (γ : C2Curve U I) (φ : TimeMap I J) (s : ↥J) :
    point (reparam γ φ).toC1Curve s = point γ.toC1Curve (timePoint φ s) := rfl

omit [Nonempty ↥U] in
/-- The actual vector derivative of the composed C² path. -/
theorem reparam_velocity (γ : C2Curve U I) (φ : TimeMap I J) (s : ↥J) :
    deriv (reparam γ φ).x s = deriv φ.f s • deriv γ.x (φ.f s) :=
  ((curve_hasDeriv γ.toC1Curve (timePoint φ s)).scomp (s : ℝ) (time_hasDeriv φ s)).deriv

omit [Nonempty ↥U] in
theorem reparam_velocity_component (γ : C2Curve U I) (φ : TimeMap I J) (s : ↥J) (i : Fin n) :
    deriv (reparam γ φ).x s i = deriv φ.f s * deriv γ.x (φ.f s) i := by
  rw [reparam_velocity]
  rfl

omit [Nonempty ↥U] in
/-- The actual ordinary second derivative of each reparameterized
coordinate, including zero derivatives of f. -/
theorem reparam_second (γ : C2Curve U I) (φ : TimeMap I J) (s : ↥J) (k : Fin n) :
    deriv (fun r => deriv (reparam γ φ).x r k) s =
      (deriv φ.f s)^2 * deriv (fun r => deriv γ.x r k) (φ.f s) +
      deriv (deriv φ.f) s * deriv γ.x (φ.f s) k := by
  have he : (fun r => deriv (reparam γ φ).x r k) =ᶠ[𝓝 (s:ℝ)]
      (fun r => deriv φ.f r * deriv γ.x (φ.f r) k) := by
    filter_upwards [J.isOpen.mem_nhds s.property] with r hr
    exact reparam_velocity_component γ φ ⟨r,hr⟩ k
  rw [he.deriv_eq]
  have hv : HasDerivAt (fun r => deriv γ.x r k)
      (deriv (fun r => deriv γ.x r k) (φ.f s)) (φ.f s) :=
    (((velocity_c1 γ k).contDiffAt (I.isOpen.mem_nhds (φ.maps s.property))).differentiableAt
      (by norm_num)).hasDerivAt
  have H := ((time_second_hasDeriv φ s).mul (hv.comp (s:ℝ) (time_hasDeriv φ s))).deriv
  change deriv (fun r => deriv φ.f r * deriv γ.x (φ.f r) k) s =
    deriv (deriv φ.f) s * deriv γ.x (φ.f s) k +
      deriv φ.f s * (deriv (fun r => deriv γ.x r k) (φ.f s) * deriv φ.f s) at H
  rw [H]
  ring

/-- Genuine coordinate expression of the covariant acceleration, as already
proved equivalent to the actual curve-quotient tangent vector in (9.3). -/
def equationValue (g : Metric U) (γ : C2Curve U I) (t : ↥I) (k : Fin n) : ℝ :=
  deriv (fun r => deriv γ.x r k) t +
    ∑ i, ∑ j, christoffel g k i j (point γ.toC1Curve t) * deriv γ.x t i * deriv γ.x t j

theorem geodesic_iff_equationValue (g : Metric U) (γ : C2Curve U I) :
    IsGeodesic g γ ↔ ∀ t k, equationValue g γ t k = 0 := geodesic_equation g γ

/-- Math Workspace anchor: h-0ad099392c242260
The true covariant acceleration coordinate equation under the actual real
time change (9.5), with no monotonicity or nonsingularity hypothesis. -/
theorem equation_reparam (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J)
    (s : ↥J) (k : Fin n) :
    equationValue g (reparam γ φ) s k =
      (deriv φ.f s)^2 * equationValue g γ (timePoint φ s) k +
      deriv (deriv φ.f) s * deriv γ.x (φ.f s) k := by
  rw [equationValue,equationValue,reparam_second,reparam_point]
  simp only [reparam_velocity_component]
  change _ = (deriv φ.f s)^2 *
    (deriv (fun r => deriv γ.x r k) (φ.f s) + ∑ i, ∑ j,
      christoffel g k i j (point γ.toC1Curve (timePoint φ s)) * deriv γ.x (φ.f s) i * deriv γ.x (φ.f s) j) +
    deriv (deriv φ.f) s * deriv γ.x (φ.f s) k
  have H : (∑ i, ∑ j, christoffel g k i j (point γ.toC1Curve (timePoint φ s)) *
      (deriv φ.f s * deriv γ.x (φ.f s) i) * (deriv φ.f s * deriv γ.x (φ.f s) j)) =
      (deriv φ.f s)^2 * ∑ i, ∑ j, christoffel g k i j (point γ.toC1Curve (timePoint φ s)) *
        deriv γ.x (φ.f s) i * deriv γ.x (φ.f s) j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H]
  ring

/-- Any genuine time map with zero ordinary second derivative preserves
the actual geodesic equation (including the identically constant maps). -/
theorem zero_second_preserves (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J)
    (hγ : IsGeodesic g γ) (hφ : ∀ s ∈ J, deriv (deriv φ.f) s = 0) :
    IsGeodesic g (reparam γ φ) := by
  rw [geodesic_iff_equationValue] at hγ ⊢
  intro s k
  rw [equation_reparam,hγ,hφ s s.property,mul_zero,zero_mul,add_zero]

/-- A true nonconstant geodesic on a nonempty connected open interval has
nonzero derivative everywhere (the actual constant-speed result). -/
theorem geodesic_nonconstant_velocity (g : Metric U) (γ : C2Curve U I)
    (hγ : IsGeodesic g γ) (hI : (I:Set ℝ).OrdConnected) (hne : (I:Set ℝ).Nonempty)
    (hnc : ¬ ∃ p : U, ∀ t ∈ I, γ.x t = p.val) (t : ↥I) :
    deriv γ.x t ≠ 0 := by
  obtain ⟨c,hc,h⟩ := geodesic_constant_speed g γ hγ hI
  have hpos : 0<c := by
    by_contra h'
    have hz : c=0 := le_antisymm (le_of_not_gt h') hc
    exact hnc (zero_speed_constant g γ hγ hI hne (fun r hr => (h r hr).trans hz))
  have H := positive_speed_regular g γ.toC1Curve c hpos h t
  intro hz
  apply H
  rw [curveVelocity,hz,map_zero]

/-- For a genuine nonconstant geodesic, every true C² time map preserving
the geodesic equation must have vanishing ordinary second derivative. -/
theorem geodesic_reparam_iff_second (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J)
    (hγ : IsGeodesic g γ) (hI : (I:Set ℝ).OrdConnected) (hne : (I:Set ℝ).Nonempty)
    (hnc : ¬ ∃ p : U, ∀ t ∈ I, γ.x t = p.val) :
    IsGeodesic g (reparam γ φ) ↔ ∀ s ∈ J, deriv (deriv φ.f) s = 0 := by
  constructor
  · intro h s hs
    let τ : ↥J := ⟨s,hs⟩
    by_contra hn
    have hv := geodesic_nonconstant_velocity g γ hγ hI hne hnc (timePoint φ τ)
    apply hv
    ext k
    have H := (geodesic_iff_equationValue g (reparam γ φ)).mp h τ k
    rw [equation_reparam,(geodesic_iff_equationValue g γ).mp hγ,mul_zero,zero_add] at H
    exact (mul_eq_zero.mp H).resolve_left hn
  · exact zero_second_preserves g γ φ hγ

/-- The exact affine condition, restricted to the actual original time
interval J (not its arbitrary extension outside). -/
def AffineTime (φ : TimeMap I J) (a b : ℝ) : Prop :=
  EqOn φ.f (fun s => a*s+b) J

theorem affine_time_velocity (φ : TimeMap I J) (a b : ℝ) (h : AffineTime φ a b)
    (s : ↥J) : deriv φ.f s = a := by
  have H : φ.f =ᶠ[𝓝 (s:ℝ)] fun r => a*r+b := by
    filter_upwards [J.isOpen.mem_nhds s.property] with r hr
    exact h hr
  rw [H.deriv_eq]
  simpa only [mul_one] using (((hasDerivAt_id' (s:ℝ)).const_mul a).add_const b).deriv

theorem affine_time_second_zero (φ : TimeMap I J) (a b : ℝ) (h : AffineTime φ a b)
    (s : ↥J) : deriv (deriv φ.f) s = 0 := by
  have H : deriv φ.f =ᶠ[𝓝 (s:ℝ)] fun _ => a := by
    filter_upwards [J.isOpen.mem_nhds s.property] with r hr
    exact affine_time_velocity φ a b h ⟨r,hr⟩
  rw [H.deriv_eq,deriv_const]

/-- Two actual zero-derivative constant-function theorems on J, with the
original connectedness condition: zero second derivative iff affine. -/
theorem second_zero_iff_affine (φ : TimeMap I J) (hJ : (J:Set ℝ).OrdConnected) :
    (∀ s ∈ J, deriv (deriv φ.f) s = 0) ↔ ∃ a b : ℝ, AffineTime φ a b := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
      ((time_deriv_c1 φ).differentiableOn (by norm_num)) h
    let r : ℝ → ℝ := fun s => φ.f s - a*s
    have hr (s : ↥J) : HasDerivAt r 0 s := by
      have H := (time_hasDeriv φ s).sub ((hasDerivAt_id' (s:ℝ)).const_mul a)
      rw [ha s s.property,mul_one,sub_self] at H
      exact H
    obtain ⟨b,hb⟩ := J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
      (fun s hs => (hr ⟨s,hs⟩).differentiableAt.differentiableWithinAt)
      (fun s hs => (hr ⟨s,hs⟩).deriv)
    refine ⟨a,b,fun s hs => ?_⟩
    have H := hb s hs
    change φ.f s-a*s=b at H
    linarith
  · rintro ⟨a,b,h⟩ s hs
    exact affine_time_second_zero φ a b h ⟨s,hs⟩

/-- Math Workspace anchor: h-0ad099392c242260
The exact affine reparameterization classification for actual nonconstant
geodesics and arbitrary true C² time maps between real open intervals. -/
theorem geodesic_reparam_iff_affine (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J)
    (hγ : IsGeodesic g γ) (hI : (I:Set ℝ).OrdConnected) (hne : (I:Set ℝ).Nonempty)
    (hJ : (J:Set ℝ).OrdConnected) (hnc : ¬ ∃ p : U, ∀ t ∈ I, γ.x t = p.val) :
    IsGeodesic g (reparam γ φ) ↔ ∃ a b : ℝ, AffineTime φ a b :=
  (geodesic_reparam_iff_second g γ φ hγ hI hne hnc).trans (second_zero_iff_affine φ hJ)

/-- The true inverse of an affine time map, restricted to its actual image. -/
def affineInverse (a b : ℝ) (t : ℝ) : ℝ := (t-b)/a

/-- Nonzero affine slope gives a genuine bijection onto its image and the
explicit actual smooth inverse on that image, without requiring onto I. -/
theorem affine_inverse (φ : TimeMap I J) (a b : ℝ) (ha : a≠0) (h : AffineTime φ a b) :
    BijOn φ.f (J:Set ℝ) (φ.f '' J) ∧
    MapsTo (affineInverse a b) (φ.f '' J) J ∧
    InvOn (affineInverse a b) φ.f (J:Set ℝ) (φ.f '' J) ∧
    ContDiffOn ℝ ∞ (affineInverse a b) (φ.f '' J) ∧
    IsOpen (φ.f '' J) := by
  have hl : LeftInvOn (affineInverse a b) φ.f (J:Set ℝ) := by
    intro x hx
    rw [affineInverse,h hx]
    change (a*x+b-b)/a=x
    field_simp [ha]
    ring
  have hr : RightInvOn (affineInverse a b) φ.f (φ.f '' J) := by
    rintro y ⟨x,hx,rfl⟩
    rw [hl hx]
  have H : φ.f '' (J:Set ℝ) = (affineInverse a b) ⁻¹' J := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [mem_preimage,hl hx]
      exact hx
    · intro hy
      refine ⟨affineInverse a b y,hy,?_⟩
      rw [h hy,affineInverse]
      field_simp [ha]
      ring
  have hc : ContDiff ℝ ∞ (affineInverse a b) :=
    (contDiff_id.sub contDiff_const).div_const a
  refine ⟨⟨mapsTo_image _ _,?_,subset_rfl⟩,?_,⟨hl,hr⟩,hc.contDiffOn,?_⟩
  · intro x hx y hy hh
    exact (hl hx).symm.trans ((congrArg (affineInverse a b) hh).trans (hl hy))
  · intro y hy
    rw [H] at hy
    exact hy
  · rw [H]
    exact J.isOpen.preimage hc.continuous

/-- Every actual constant C² path is a genuine geodesic, even when its
arbitrary extension outside the true interval is not constant. -/
theorem constant_path_geodesic (g : Metric U) (γ : C2Curve U I) (p : U)
    (h : ∀ t ∈ I, γ.x t = p.val) : IsGeodesic g γ := by
  have hv (t : ↥I) : deriv γ.x t = 0 := by
    have H : γ.x =ᶠ[𝓝 (t:ℝ)] fun _ => p.val := by
      filter_upwards [I.isOpen.mem_nhds t.property] with r hr
      exact h r hr
    rw [H.deriv_eq,deriv_const]
  have ha (t : ↥I) (k : Fin n) : deriv (fun r => deriv γ.x r k) t = 0 := by
    have H : (fun r => deriv γ.x r k) =ᶠ[𝓝 (t:ℝ)] fun _ => (0:ℝ) := by
      filter_upwards [I.isOpen.mem_nhds t.property] with r hr
      rw [hv ⟨r,hr⟩,PiLp.zero_apply]
    rw [H.deriv_eq,deriv_const]
  rw [geodesic_equation]
  intro t k
  simp only [ha,hv,PiLp.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]

/-- Any time map applied to a constant actual original curve gives another
constant actual curve, and therefore preserves its geodesic condition. -/
theorem constant_original_reparam (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J)
    (h : ∃ p : U, ∀ t ∈ I, γ.x t = p.val) : IsGeodesic g (reparam γ φ) := by
  obtain ⟨p,hp⟩ := h
  exact constant_path_geodesic g (reparam γ φ) p (fun s hs => hp (φ.f s) (φ.maps hs))

/-- The affine slope-zero case gives a constant actual composed curve,
without excluding this case from the class of geodesics. -/
theorem zero_affine_reparam (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J)
    (hne : (J:Set ℝ).Nonempty) (b : ℝ) (h : AffineTime φ 0 b) :
    ∃ p : U, (∀ s ∈ J, (reparam γ φ).x s = p.val) ∧ IsGeodesic g (reparam γ φ) := by
  obtain ⟨s₀,hs₀⟩ := hne
  let p := point γ.toC1Curve (timePoint φ ⟨s₀,hs₀⟩)
  have hconst (s : ℝ) (hs : s ∈ J) : (reparam γ φ).x s = p.val := by
    change γ.x (φ.f s) = γ.x (φ.f s₀)
    rw [h hs,h hs₀]
    simp
  exact ⟨p,hconst,constant_path_geodesic g (reparam γ φ) p hconst⟩

/-- The actual speed square transforms by the square of the ordinary time
derivative. No nonzero derivative is needed for this identity. -/
theorem speedSquared_reparam (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J) (s : ↥J) :
    speedSquared g (reparam γ φ).toC1Curve s =
      (deriv φ.f s)^2 * speedSquared g γ.toC1Curve (φ.f s) := by
  change speedSquared g (reparam γ φ).toC1Curve s =
    (deriv φ.f s)^2 * speedSquared g γ.toC1Curve (timePoint φ s)
  rw [speedSquared_actual,speedSquared_actual g γ.toC1Curve (timePoint φ s)]
  change g.bilinear (point γ.toC1Curve (timePoint φ s))
    (curveVelocity (reparam γ φ).toC1Curve s) (curveVelocity (reparam γ φ).toC1Curve s) = _
  have hv : curveVelocity (reparam γ φ).toC1Curve s =
      deriv φ.f s • curveVelocity γ.toC1Curve (timePoint φ s) := by
    rw [curveVelocity,curveVelocity,reparam_velocity,map_smul]
    rfl
  -- Both tangent classes are at precisely the same original point.
  rw [hv]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem speed_reparam (g : Metric U) (γ : C2Curve U I) (φ : TimeMap I J) (s : ↥J) :
    speed g (reparam γ φ).toC1Curve s = |deriv φ.f s| * speed g γ.toC1Curve (φ.f s) := by
  rw [speed,speed,speedSquared_reparam,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

/-- The true inverse affine parameter of s=c(t−t₀), whose domain is exactly
the original time interval under the affine map. -/
def unitDomain (I : Opens ℝ) (t₀ c : ℝ) : Opens ℝ :=
  ⟨(fun s => t₀+s/c) ⁻¹' I,I.isOpen.preimage (continuous_const.add (continuous_id.div_const c))⟩

def unitTimeMap (I : Opens ℝ) (t₀ c : ℝ) : TimeMap I (unitDomain I t₀ c) where
  f s := t₀+s/c
  maps := fun _ h => h
  c2 := ((contDiff_const.add (contDiff_id.div_const c)) : ContDiff ℝ 2 (fun s : ℝ => t₀+s/c)).contDiffOn

theorem unitTime_affine (t₀ c : ℝ) :
    AffineTime (unitTimeMap I t₀ c) (1/c) t₀ := by
  intro s _
  change t₀+s/c=(1/c)*s+t₀
  ring

theorem unitTime_inverse (t₀ c : ℝ) (hc : 0<c) (t : ↥I) :
    c*((t:ℝ)-t₀) ∈ unitDomain I t₀ c ∧
    (unitTimeMap I t₀ c).f (c*((t:ℝ)-t₀))=t := by
  have h : t₀+c*((t:ℝ)-t₀)/c=t := by field_simp [hc.ne']; ring
  exact ⟨by change t₀+c*((t:ℝ)-t₀)/c ∈ I; rw [h]; exact t.property,h⟩

theorem unitDomain_connected (t₀ c : ℝ) (hc : 0<c) (hI : (I:Set ℝ).OrdConnected) :
    ((unitDomain I t₀ c : Opens ℝ) : Set ℝ).OrdConnected := by
  apply hI.preimage_mono
  intro a b hab
  exact add_le_add_right (div_le_div_of_nonneg_right hab hc.le) t₀

theorem unitDomain_nonempty (t₀ c : ℝ) (hc : 0<c) (hne : (I:Set ℝ).Nonempty) :
    ((unitDomain I t₀ c : Opens ℝ) : Set ℝ).Nonempty := by
  obtain ⟨t,ht⟩ := hne
  exact ⟨c*(t-t₀),(unitTime_inverse t₀ c hc ⟨t,ht⟩).1⟩

/-- Math Workspace anchor: h-0ad099392c242260
A positive constant-speed geodesic has the actual affine unit-speed
reparameterization on the genuine new interval, with exactly the inverse
time law t=t₀+s/c. -/
theorem unit_speed_reparam (g : Metric U) (γ : C2Curve U I) (hγ : IsGeodesic g γ)
    (t₀ c : ℝ) (hc : 0<c) (hspeed : ∀ t ∈ I, speed g γ.toC1Curve t = c) :
    IsGeodesic g (reparam γ (unitTimeMap I t₀ c)) ∧
      ∀ s : ↥(unitDomain I t₀ c), speed g (reparam γ (unitTimeMap I t₀ c)).toC1Curve s = 1 := by
  have hφ := unitTime_affine (I := I) t₀ c
  constructor
  · exact zero_second_preserves g γ (unitTimeMap I t₀ c) hγ
      (fun s hs => affine_time_second_zero _ _ _ hφ ⟨s,hs⟩)
  · intro s
    rw [speed_reparam,affine_time_velocity _ _ _ hφ,hspeed _ ((unitTimeMap I t₀ c).maps s.property),
      abs_of_pos (one_div_pos.mpr hc)]
    field_simp [hc.ne']

end
end MathLibrary.DifferentialGeometry.GeodesicReparam
