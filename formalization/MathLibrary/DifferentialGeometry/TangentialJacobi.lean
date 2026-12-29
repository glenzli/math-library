import MathLibrary.DifferentialGeometry.FlatJacobi
import MathLibrary.DifferentialGeometry.GeodesicReparam

namespace MathLibrary.DifferentialGeometry.TangentialJacobi
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicReparam hiding timePoint
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.JacobiVariation

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I : Opens ℝ}

def affineCoeff (a b : ℝ) (t : ℝ) : ℝ := a+b*t

theorem affineCoeff_smooth (a b : ℝ) : ContDiff ℝ ∞ (affineCoeff a b) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem affineCoeff_deriv (a b t : ℝ) : HasDerivAt (affineCoeff a b) b t := by
  convert (hasDerivAt_const t a).add ((hasDerivAt_id' t).const_mul b) using 1
  ring

/-- The actual along-section (a+bt) times the actual tangent velocity. -/
def affineTangentField (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) : SmoothAlongField γ.toC1Curve :=
  smoothFromComponents γ.toC1Curve (fun k t => affineCoeff a b t * deriv γ.x t k)
    (fun k => (affineCoeff_smooth a b).contDiffOn.mul
      (smoothVelocityComponent γ.toC1Curve (geodesic_smooth g γ hg) k))

theorem affineTangent_reading (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (t : I) (k : Fin n) :
    alongCoord γ.toC1Curve (affineTangentField g γ hg a b).toFun k t =
    affineCoeff a b t * deriv γ.x t k :=
  smoothFromComponents_reading γ.toC1Curve _ _ t k

theorem affineTangent_actual (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (t : I) :
    (affineTangentField g γ hg a b).toFun t = affineCoeff a b t • curveVelocity γ.toC1Curve t := by
  apply (tangentBasis (point γ.toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,affineTangent_reading,map_smul,Finsupp.smul_apply,smul_eq_mul,velocity_reading]

theorem affineTangent_derivative (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (t : I) (k : Fin n) :
    deriv (alongCoord γ.toC1Curve (affineTangentField g γ hg a b).toFun k) t =
    b*deriv γ.x t k+affineCoeff a b t*deriv (fun r => deriv γ.x r k) t := by
  have he : alongCoord γ.toC1Curve (affineTangentField g γ hg a b).toFun k
      =ᶠ[𝓝 (t:ℝ)] fun r => affineCoeff a b r * deriv γ.x r k := by
    filter_upwards [I.isOpen.mem_nhds t.property] with r hr
    exact affineTangent_reading g γ hg a b ⟨r,hr⟩ k
  rw [he.deriv_eq]
  have hv := (((smoothVelocityComponent γ.toC1Curve (geodesic_smooth g γ hg) k).contDiffAt
    (I.isOpen.mem_nhds t.property)).differentiableAt (by simp)).hasDerivAt
  exact ((affineCoeff_deriv a b t).mul hv).deriv

/-- The covariant derivative is precisely b times actual tangent velocity,
by the geodesic equation, not a hypothesis that the frame is parallel. -/
theorem affineTangent_cov_reading (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (t : I) (k : Fin n) :
    alongCoord γ.toC1Curve
      (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg)
        (affineTangentField g γ hg a b)).toFun k t = b*deriv γ.x t k := by
  rw [covSmooth_reading]
  unfold smoothCovComponent
  rw [affineTangent_derivative]
  simp only [alongScalar_value,leviCivita_coefficients,affineTangent_reading]
  have H := (geodesic_equation g γ).mp hg t k
  have hs : (∑ i, ∑ j, christoffel g k i j (point γ.toC1Curve t)*deriv γ.x t i *
      (affineCoeff a b t*deriv γ.x t j)) =
      affineCoeff a b t * ∑ i, ∑ j, christoffel g k i j (point γ.toC1Curve t)*deriv γ.x t i*deriv γ.x t j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  rw [add_assoc,← mul_add]
  rw [H,mul_zero,add_zero]

theorem affineTangent_cov_actual (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (t : I) :
    (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg)
      (affineTangentField g γ hg a b)).toFun t = b • curveVelocity γ.toC1Curve t := by
  apply (tangentBasis (point γ.toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,affineTangent_cov_reading,map_smul,Finsupp.smul_apply,smul_eq_mul,velocity_reading]

theorem affineTangent_cov_const (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) :
    covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) (affineTangentField g γ hg a b) =
    affineTangentField g γ hg b 0 := by
  have he : (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg)
      (affineTangentField g γ hg a b)).toFun = (affineTangentField g γ hg b 0).toFun := by
    funext t
    rw [affineTangent_cov_actual,affineTangent_actual]
    simp [affineCoeff]
  cases hc : covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg)
      (affineTangentField g γ hg a b) with
  | mk f hf =>
    cases hd : affineTangentField g γ hg b 0 with
    | mk v hv =>
      simp only [hc,hd] at he
      cases he
      rfl

theorem curvature_self_zero (c : Connection U) (p : U) (v w : Tangent (Euclidean n) p) :
    curvatureAt c p v v w = 0 := by
  have h := curvatureAt_first_skew c p v v w
  have H : (2:ℝ) • curvatureAt c p v v w = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)

/-- Math Workspace anchor: h-5b674675e60625f9
The actual arbitrary affine-parameter geodesic has tangential Jacobi
field (a+bt)γ̇, proved from actual parallel velocity and curvature. -/
theorem affineTangent_isJacobi (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) : IsJacobi g γ hg (affineTangentField g γ hg a b) := by
  intro t
  rw [affineTangent_cov_const,affineTangent_cov_actual,zero_smul,affineTangent_actual,
    curvatureAt_smul_first,curvature_self_zero,smul_zero,add_zero]

/-- The prescribed affine-in-t reparameterization map, with s=0 identity. -/
def reparamRaw (a b : ℝ) (q : Plane) : ℝ :=
  q 1 + q 0 * affineCoeff a b (q 1)

theorem reparamRaw_smooth (a b : ℝ) : ContDiff ℝ ∞ (reparamRaw a b) := by
  let pr0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact pr1.contDiff.add (pr0.contDiff.mul ((affineCoeff_smooth a b).comp pr1.contDiff))

theorem reparamRaw_value {J L : Opens ℝ} (a b : ℝ) (s : J) (t : L) :
    reparamRaw a b (stripPoint s t) = t+(s:ℝ)*(a+b*(t:ℝ)) := by
  simp [reparamRaw,stripPoint,planePoint,planeSingle,affineCoeff]

/-- Explicit uniform parameter domain for any compact closed subinterval
inside the original open interval. It preserves both the closed subinterval
in a slightly larger open domain and the nonzero affine slope. -/
theorem affineVariation_domain (hI : (I:Set ℝ).OrdConnected) {l u : ℝ}
    (hlu : l≤u) (hsub : Icc l u ⊆ (I:Set ℝ)) (a b : ℝ) :
    ∃ δ > 0, ∃ ε > 0, Icc (l-2*δ) (u+2*δ) ⊆ (I:Set ℝ) ∧
      (∀ s ∈ Ioo (-ε) ε, 1+s*b≠0) ∧
      ∀ s∈Ioo (-ε) ε, ∀ t∈Ioo (l-δ) (u+δ), t+s*(a+b*t)∈I := by
  have hl := hsub (left_mem_Icc.mpr hlu)
  have hu := hsub (right_mem_Icc.mpr hlu)
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp I.isOpen l hl
  obtain ⟨r',hr',hr'sub⟩ := Metric.isOpen_iff.mp I.isOpen u hu
  let δ := min r r'/4
  have hδ : 0<δ := div_pos (lt_min hr hr') (by norm_num)
  have hl' : l-2*δ∈I := by
    apply hrsub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [δ]
    constructor <;> linarith [min_le_left r r',lt_min hr hr']
  have hu' : u+2*δ∈I := by
    apply hr'sub
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [δ]
    constructor <;> linarith [min_le_right r r',lt_min hr hr']
  have hbig := hI.out hl' hu'
  let C := |l|+|u|+δ
  let M := |a|+|b| * C
  have hC : 0≤C := by dsimp [C]; positivity
  have hM : 0≤M := by dsimp [M]; positivity
  let ε := min δ 1/(M+|b|+1)
  have hden : 0 < M+|b|+1 := by positivity
  have hε : 0<ε := div_pos (lt_min hδ (by norm_num)) hden
  have heM : ε*(M+|b|+1)=min δ 1 := by dsimp [ε]; field_simp
  have hεM : ε*M≤δ := by nlinarith [min_le_left δ 1, mul_nonneg (le_of_lt hε) (abs_nonneg b)]
  have hεB : ε * |b|≤1 := by nlinarith [min_le_right δ 1,mul_nonneg (le_of_lt hε) hM]
  refine ⟨δ,hδ,ε,hε,hbig,?_,?_⟩
  · intro s hs he
    have hs' : |s|<ε := abs_lt.mpr hs
    have hh : |s*b|<1 := by
      rw [abs_mul]
      by_cases h0 : b=0
      · simp [h0]
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hs' (abs_pos.mpr h0)) hεB
    have he' : s*b = -1 := by linarith
    rw [he',abs_neg,abs_one] at hh
    exact (lt_irrefl 1) hh
  · intro s hs t ht
    have hst : |s|<ε := abs_lt.mpr hs
    have htC : |t|≤C := by
      apply abs_le.mpr
      dsimp [C]
      constructor <;> linarith [ht.1,ht.2,le_abs_self l,neg_abs_le l,le_abs_self u,neg_abs_le u]
    have htM : |a+b*t|≤M := by
      calc
        _ ≤ |a|+|b*t| := abs_add_le _ _
        _ ≤ M := by rw [abs_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htC (abs_nonneg b))
    have hsh : |s*(a+b*t)|<δ := by
      rw [abs_mul]
      by_cases hM0 : M=0
      · have hz : |a+b*t|=0 := le_antisymm (hM0 ▸ htM) (abs_nonneg _)
        rw [hz,mul_zero]
        exact hδ
      · exact lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_of_nonneg_left htM (abs_nonneg s))
          (mul_lt_mul_of_pos_right hst (lt_of_le_of_ne hM (Ne.symm hM0)))) hεM
    have hsh' := abs_lt.mp hsh
    apply hbig
    exact ⟨by linarith [ht.1,hsh'.1],by linarith [ht.2,hsh'.2]⟩


section ExplicitVariation
variable {J L : Opens ℝ} [Nonempty ↥J] [Nonempty ↥L]

omit [Nonempty ↥J] [Nonempty ↥L] in
theorem reparamRaw_maps (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) :
    MapsTo (reparamRaw a b) (stripDomain J L) I := by
  intro q hq
  exact h (q 0) hq.1 (q 1) hq.2

/-- The genuine smooth map F(s,t)=γ(t+s(a+bt)) on its actual product domain. -/
def reparamVariation (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) : ProductVariation J L U :=
  ⟨fun q => ⟨γ.x (reparamRaw a b q),γ.maps (reparamRaw_maps a b h q.property)⟩, by
    let f : Strip J L → U := fun q => ⟨γ.x (reparamRaw a b q),γ.maps (reparamRaw_maps a b h q.property)⟩
    let raw : Plane → Euclidean n := γ.x ∘ reparamRaw a b
    have H : f=(coordinates U).symm ∘ raw ∘ ((↑) : Strip J L → Plane) := by
      funext q
      apply Subtype.ext
      change raw q = (((coordinates U).symm (raw q)):Euclidean n)
      rw [← coordinates_apply ((coordinates U).symm (raw q)),(coordinates U).right_inv
        (by rw [coordinates_target]; exact (f q).property)]
    have hr : ContDiffOn ℝ ∞ raw (stripDomain J L) :=
      (geodesic_smooth g γ hg).comp (reparamRaw_smooth a b).contDiffOn (reparamRaw_maps a b h)
    change ContMDiff _ _ ∞ f
    rw [H,← contMDiffOn_univ]
    apply (contMDiffOn_symm_of_mem_maximalAtlas
      (show coordinates U ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ ↥U from coordinates_mem)).comp
      (hr.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn (fun q _ => q.property))
    intro q _
    rw [coordinates_target]
    exact (f q).property⟩

omit [Nonempty ↥J] [Nonempty ↥L] in
theorem reparamVariation_value (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (s : J) (t : L) :
    (reparamVariation g γ hg a b h (stripPoint s t) : Euclidean n)=γ.x (t+(s:ℝ)*(a+b*t)) := by
  change γ.x (reparamRaw a b (stripPoint s t))=_
  rw [reparamRaw_value]

def affineTimeMap (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I)
    (s : J) : TimeMap I L where
  f t := t+s*(a+b*t)
  maps _ ht := h s s.property _ ht
  c2 := (contDiff_id.add (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id)))).contDiffOn

omit [Nonempty ↥J] [Nonempty ↥L] in
theorem affineTimeMap_affine (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (s : J) :
    AffineTime (affineTimeMap a b h s) (1+s*b) (s*a) := by
  intro t _
  change t+(s:ℝ)*(a+b*t)=(1+s*b)*t+s*a
  ring

omit [Nonempty ↥J] [Nonempty ↥L] in
theorem affineTimeMap_slope (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (s : J) (t : L) :
    deriv (affineTimeMap a b h s).f t=1+s*b :=
  affine_time_velocity _ _ _ (affineTimeMap_affine a b h s) t

/-- On its actual t-domain the genuine smooth variation's time-curve
is exactly the true affine reparametrization of the original geodesic. -/
theorem reparamVariation_time (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (s : J) :
    EqOn (timeCurve (reparamVariation g γ hg a b h) s).x
      (reparam γ (affineTimeMap a b h s)).x L := by
  intro t ht
  change (reparamVariation g γ hg a b h (timePoint s t) : Euclidean n) = γ.x (t+s*(a+b*t))
  rw [show timePoint s t=stripPoint s ⟨t,ht⟩ from timePoint_actual s ⟨t,ht⟩]
  exact reparamVariation_value g γ hg a b h s ⟨t,ht⟩

omit [Nonempty ↥U] [Nonempty ↥L] in
theorem curveEqOn_velocity {γ η : C2Curve U L} (h : EqOn γ.x η.x L) (t : L) :
    deriv γ.x t = deriv η.x t := by
  have he : γ.x =ᶠ[𝓝 (t:ℝ)] η.x := by
    filter_upwards [L.isOpen.mem_nhds t.property] with r hr
    exact h hr
  exact he.deriv_eq

omit [Nonempty ↥L] in
theorem curveEqOn_geodesic (g : Metric U) {γ η : C2Curve U L}
    (h : EqOn γ.x η.x L) (hg : IsGeodesic g η) : IsGeodesic g γ := by
  rw [geodesic_equation]
  intro t k
  have hvel := curveEqOn_velocity h t
  have he : (fun r => deriv γ.x r k) =ᶠ[𝓝 (t:ℝ)] fun r => deriv η.x r k := by
    filter_upwards [L.isOpen.mem_nhds t.property] with r hr
    exact congrArg (fun v : Euclidean n => v k) (curveEqOn_velocity h ⟨r,hr⟩)
  have hp : point γ.toC1Curve t = point η.toC1Curve t := Subtype.ext (h t.property)
  rw [hvel,he.deriv_eq,hp]
  exact (geodesic_equation g η).mp hg t k

theorem reparamVariation_geodesics (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (s : J) :
    IsGeodesic g (timeCurve (reparamVariation g γ hg a b h) s) := by
  apply curveEqOn_geodesic g (reparamVariation_time g γ hg a b h s)
  exact zero_second_preserves g γ _ hg (fun t ht => affine_time_second_zero _ _ _
    (affineTimeMap_affine a b h s) ⟨t,ht⟩)

theorem reparamVariation_center (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (h0 : (0:ℝ)∈J) :
    EqOn (timeCurve (reparamVariation g γ hg a b h) ⟨0,h0⟩).x γ.x L := by
  intro t ht
  rw [reparamVariation_time g γ hg a b h ⟨0,h0⟩ ht]
  change γ.x (t+0*(a+b*t))=γ.x t
  simp

/-- The actual true s-direction derivative of the explicit variation at s=0
is (a+bt)γ̇, on the actual time domain, not just its formal coordinate form. -/
theorem reparamVariation_s_component (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (h0 : (0:ℝ)∈J) (t : L) (k : Fin n) :
    velocity (reparamVariation g γ hg a b h) 0 k (stripPoint ⟨0,h0⟩ t) =
      affineCoeff a b t * deriv γ.x t k := by
  let q := stripPoint (⟨0,h0⟩ : J) t
  let F := reparamVariation g γ hg a b h
  let f := pullScalar F (targetCoordinate k)
  have hq : sliceRaw q 0 0 ∈ stripDomain J L := by simp [sliceRaw]
  have H := sliceScalar_derivative q 0 f 0 hq
  rw [slicePoint_zero] at H
  have he : sliceScalar q 0 f =ᶠ[𝓝 (0:ℝ)] fun s => γ.x (t+s*(a+b*t)) k := by
    filter_upwards [J.isOpen.mem_nhds h0] with s hs
    rw [sliceScalar_value]
    change (F (slicePoint q 0 s) : Euclidean n) k = _
    have hRaw : sliceRaw q 0 s = planePoint s t := by
      change planePoint 0 t+s • EuclideanSpace.basisFun (Fin 2) ℝ 0 = planePoint s t
      ext i
      fin_cases i <;> simp [planePoint,planeSingle,EuclideanSpace.basisFun_apply]
    have hP : slicePoint q 0 s = stripPoint ⟨s,hs⟩ t := by
      apply Subtype.ext
      rw [slicePoint_reading q 0 s (by rw [hRaw]; exact (stripPoint (⟨s,hs⟩:J) t).property),hRaw]
      rfl
    rw [hP]
    exact congrArg (fun z : Euclidean n => z k) (reparamVariation_value g γ hg a b h ⟨s,hs⟩ t)
  have htI : (t:ℝ)∈I := by simpa using h 0 h0 t t.property
  have htime : HasDerivAt (fun s : ℝ => (t:ℝ)+s*(a+b*t)) (a+b*t) 0 := by
    convert (hasDerivAt_const 0 (t:ℝ)).add ((hasDerivAt_id' 0).mul_const (a+b*t)) using 1
    ring
  have hγ := (EuclideanSpace.proj k : Euclidean n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) (curve_hasDeriv γ.toC1Curve ⟨t,htI⟩)
  have hγ' : HasDerivAt (fun r => γ.x r k) (deriv γ.x t k) (t+0*(a+b*t)) := by
    simpa only [zero_mul,add_zero] using hγ
  have hD := hγ'.comp 0 htime
  change HasDerivAt (fun s : ℝ => γ.x (t+s*(a+b*t)) k) _ 0 at hD
  rw [he.deriv_eq,hD.deriv] at H
  change deriv γ.x t k*(a+b*t)=velocity F 0 k q at H
  rw [mul_comm] at H
  exact H.symm

/-- The true field of the actual reparametrized variation and the original
tangential Jacobi field are the same pointwise tangent, transported only
along the equality of the actual central curve and original curve. -/
theorem reparamVariation_field (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (h0 : (0:ℝ)∈J) (t : L) :
    let t' : I := ⟨t,by simpa using h 0 h0 t t.property⟩
    let F := reparamVariation g γ hg a b h
    HEq ((timeAlong F ⟨0,h0⟩ (velocity F 0)).toFun t)
      ((affineTangentField g γ hg a b).toFun t') := by
  dsimp only
  apply tangent_heq_of_repr_eq
    (hp:=Subtype.ext (reparamVariation_center g γ hg a b h h0 t.property))
  intro k
  rw [← alongCoord_read,← alongCoord_read,timeAlong_reading,reparamVariation_s_component,affineTangent_reading]

theorem reparamVariation_differential (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (a b : ℝ) (h : ∀ s∈J, ∀ t∈L, t+s*(a+b*t)∈I) (h0 : (0:ℝ)∈J) (t : L) :
    let t' : I := ⟨t,by simpa using h 0 h0 t t.property⟩
    let F := reparamVariation g γ hg a b h
    HEq (differential F F.contMDiff (tangentBasis (stripPoint ⟨0,h0⟩ t) 0))
      ((affineTangentField g γ hg a b).toFun t') := by
  exact (variation_field_actual (reparamVariation g γ hg a b h) ⟨0,h0⟩ t).symm.trans
    (reparamVariation_field g γ hg a b h h0 t)

end ExplicitVariation
end
end MathLibrary.DifferentialGeometry.TangentialJacobi
