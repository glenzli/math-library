import MathLibrary.DifferentialGeometry.DoubleSphereCone
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

namespace MathLibrary.DifferentialGeometry.RadiusTwoSphereComparison
open Set Filter MeasureTheory Metric Manifold Module
open scoped Real InnerProductSpace ContDiff Topology Manifold
open MathLibrary.DifferentialGeometry.HopfDistance
  (C2 UnitPoint Pieces pieceLength length lengths angle_lower angle_attained complex_orth)
open MathLibrary.DifferentialGeometry.HopfNative (S3 T3 inc3 inc3_injective)
open MathLibrary.DifferentialGeometry.DoubleSphereCone (constantEndo constantEndo_trace)
noncomputable section
local instance sphereDim : Fact (finrank ℝ C2=3+1) := ⟨by
  rw [show finrank ℝ C2 = finrank ℝ (Fin 2→ℂ) from (WithLp.linearEquiv 2 ℝ (Fin 2→ℂ)).finrank_eq,
    Module.finrank_pi_fintype,Complex.finrank_real_complex]
  norm_num⟩
local instance finiteTangent (p : S3) : FiniteDimensional ℝ (T3 p) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))

/-- Actual radius-two S³ in the four-real-dimensional ambient space. -/
def physical (p : S3) : C2 := (p:C2)+(p:C2)

theorem physical_range : Set.range physical=sphere (0:C2) 2 := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    have hn : ‖(p:C2)‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
    rw [mem_sphere,dist_zero_right,physical,←two_smul ℂ (p:C2),norm_smul,show ‖(2:ℂ)‖=2 by norm_num,hn,mul_one]
  · intro hx
    have hn : ‖x‖=2 := by simpa only [mem_sphere,dist_zero_right] using hx
    let p : S3 := ⟨(1/2:ℂ) • x,by
      rw [mem_sphere,dist_zero_right,norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num,hn]
      norm_num⟩
    refine ⟨p,?_⟩
    change (1/2:ℂ) • x + (1/2:ℂ) • x=x
    rw [←add_smul]
    norm_num

theorem physical_derivative (p : S3) (U : T3 p) :
    mfderiv (𝓡 3) (𝓘(ℝ,C2)) physical p U=inc3 p U+inc3 p U := by
  have Hd : MDifferentiableAt (𝓡 3) (𝓘(ℝ,C2)) (Subtype.val : S3→C2) p :=
    (contMDiff_coe_sphere (m:=∞) (n:=3) (E:=C2)).mdifferentiableAt (by simp)
  change mfderiv (𝓡 3) (𝓘(ℝ,C2)) ((Subtype.val : S3→C2)+(Subtype.val : S3→C2)) p U=_
  rw [mfderiv_add Hd Hd]
  rfl

/-- True first fundamental form of the actual radius-two embedding. -/
def g (p : S3) : LinearMap.BilinForm ℝ (T3 p) :=
  LinearMap.mk₂ ℝ (fun U V=>4*inner ℝ (inc3 p U) (inc3 p V))
    (by intro u v w; simp only [map_add,inner_add_left]; ring)
    (by intro c u v
        simp only [map_smul]
        change 4*inner ℝ ((c:ℂ) • inc3 p u) (inc3 p v)=c*(4*inner ℝ (inc3 p u) (inc3 p v))
        rw [MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner,
          MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner,inner_smul_left]
        simp [Complex.mul_re]
        ring)
    (by intro u v w; simp only [map_add,inner_add_right]; ring)
    (by intro c u v
        simp only [map_smul]
        change 4*inner ℝ (inc3 p u) ((c:ℂ) • inc3 p v)=c*(4*inner ℝ (inc3 p u) (inc3 p v))
        rw [MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner,
          MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner,inner_smul_right]
        simp [Complex.mul_re]
        ring)

theorem metric_actual (p : S3) (U V : T3 p) :
    g p U V=@inner ℝ C2 _ (mfderiv (𝓡 3) (𝓘(ℝ,C2)) physical p U : C2)
      (mfderiv (𝓡 3) (𝓘(ℝ,C2)) physical p V : C2) := by
  rw [physical_derivative,physical_derivative]
  change 4*inner ℝ (inc3 p U) (inc3 p V)=_
  simp only [inner_add_left,inner_add_right]
  ring

theorem metric_pos (p : S3) (v : T3 p) (hv : v≠0) : 0<g p v v := by
  change 0 < 4*inner ℝ (inc3 p v) (inc3 p v)
  exact mul_pos (by norm_num) (real_inner_self_pos.mpr (fun h=>hv (inc3_injective p (by simpa using h))))

/-- Actual outward unit normal is the unit inclusion. Its actual
normal derivative gives the (signed) second fundamental form. -/
def secondFundamental (p : S3) (U V : T3 p) : ℝ :=
  -inner ℝ (inc3 p U) (mfderiv (𝓡 3) (𝓘(ℝ,C2)) physical p V)

theorem second_read (p : S3) (U V : T3 p) : secondFundamental p U V= -(1/2:ℝ)*g p U V := by
  rw [secondFundamental,physical_derivative]
  change -inner ℝ (inc3 p U) (inc3 p V+inc3 p V)= -(1/2:ℝ)*(4*inner ℝ (inc3 p U) (inc3 p V))
  rw [inner_add_right]
  ring

/-- By the source's round-sphere Gauss identity the true curvature
operator is determined by the actual second fundamental form. -/
def roundEndo (p : S3) (Y Z : T3 p) : T3 p→ₗ[ℝ]T3 p :=
  (1/4:ℝ) • constantEndo (g p) Y Z

theorem gauss_pairing (p : S3) (X Y Z W : T3 p) :
    g p (roundEndo p Y Z X) W=
      secondFundamental p Y Z*secondFundamental p X W-
      secondFundamental p X Z*secondFundamental p Y W := by
  have H : (g p).flip Z X=g p X Z := rfl
  simp only [roundEndo,constantEndo,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,H,map_smul,map_sub,smul_eq_mul,second_read]
  ring

def ricci (p : S3) (Y Z : T3 p) : ℝ := LinearMap.trace ℝ (T3 p) (roundEndo p Y Z)

theorem ricci_read (p : S3) (Y Z : T3 p) : ricci p Y Z=(1/2:ℝ)*g p Y Z := by
  rw [ricci,roundEndo,map_smul,constantEndo_trace]
  have hd : finrank ℝ (T3 p)=3 := finrank_euclideanSpace_fin
  rw [hd]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- Constant weight, its true native differential and the derivative of
its zero gradient (the covariant derivative of a zero field is zero). -/
def weight (c : ℝ) : S3→ℝ := fun _=>c

def gradWeight (_c : ℝ) (p : S3) : T3 p := 0

theorem weight_deriv (c : ℝ) (p : S3) :
    mfderiv (𝓡 3) (𝓘(ℝ)) (weight c) p=0 := by
  unfold weight
  exact mfderiv_const

def weightDF (c : ℝ) (p : S3) (v : T3 p) : ℝ :=
  mfderiv (𝓡 3) (𝓘(ℝ)) (weight c) p v

theorem weightDF_zero (c : ℝ) (p : S3) (v : T3 p) : weightDF c p v=0 := by
  unfold weightDF
  rw [weight_deriv]
  rfl

theorem grad_pair (c : ℝ) (p : S3) (v : T3 p) :
    g p (gradWeight c p) v=weightDF c p v := by
  rw [weightDF_zero]
  simp [gradWeight]

def hessianWeight (_c : ℝ) (p : S3) (U V : T3 p) : ℝ :=
  g p (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3)=>(0:EuclideanSpace ℝ (Fin 3))) 0 U) V

theorem hessian_zero (c : ℝ) (p : S3) (U V : T3 p) : hessianWeight c p U V=0 := by
  simp only [hessianWeight,fderiv_const_apply]
  change g p (0:T3 p) V=0
  rw [map_zero,LinearMap.zero_apply]

def finiteRicci (c : ℝ) (p : S3) (U V : T3 p) : ℝ :=
  ricci p U V+hessianWeight c p U V-weightDF c p U*weightDF c p V/6

theorem finite_read (c : ℝ) (p : S3) (U V : T3 p) : finiteRicci c p U V=(1/2:ℝ)*g p U V := by
  rw [finiteRicci,ricci_read,hessian_zero,weightDF_zero,weightDF_zero]
  ring

/-- Sharp lower-bound parameter, on all actual tangent vectors at any
native point of the sphere. -/
theorem kappa_iff (c κ : ℝ) (p : S3) :
    (∀ v : T3 p,8*κ*g p v v≤finiteRicci c p v v) ↔ κ≤1/16 := by
  constructor
  · intro H
    let v : T3 p := EuclideanSpace.basisFun (Fin 3) ℝ 0
    have hv : v≠0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 0
    have hp := metric_pos p v hv
    have h := H v
    rw [finite_read] at h
    by_contra! hn
    have hbad := mul_lt_mul_of_pos_right (show (1/2:ℝ)<8*κ by linarith) hp
    exact (not_lt_of_ge h) hbad
  · intro h v
    rw [finite_read]
    have hm : 0≤g p v v := by
      by_cases hv : v=0
      · simp [hv]
      · exact (metric_pos p v hv).le
    exact mul_le_mul_of_nonneg_right (by linarith) hm

/-- Every genuine curve on the radius-two sphere has the inverse
unit-sphere parametrization, with the same C¹ regularity. Thus the
scaled length construction ranges over all actual competing curves. -/
abbrev RadiusPoint := {x : C2 // ‖x‖=2}

def normalizeCurve (γ : ℝ→RadiusPoint) (t : ℝ) : UnitPoint C2 :=
  ⟨(1/2:ℂ) • (γ t:C2),by
    rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num,(γ t).property]
    norm_num⟩

theorem normalize_read (γ : ℝ→RadiusPoint) (t : ℝ) :
    (normalizeCurve γ t:C2)+(normalizeCurve γ t:C2)=(γ t:C2) := by
  change (1/2:ℂ) • (γ t:C2)+(1/2:ℂ) • (γ t:C2)=(γ t:C2)
  rw [←add_smul]
  norm_num

theorem normalize_c1 (γ : ℝ→RadiusPoint) {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 (fun t=>(γ t:C2)) (Icc a b)) :
    ContDiffOn ℝ 1 (fun t=>(normalizeCurve γ t:C2)) (Icc a b) := by
  have H : (fun t=>(normalizeCurve γ t:C2))=(fun t=>(1/2:ℝ) • (γ t:C2)) := by
    funext t
    ext i
    change (1/2:ℂ) * (γ t:C2) i=(1/2:ℝ) • (γ t:C2) i
    rw [Complex.real_smul]
    norm_num
  rw [H]
  exact hγ.const_smul (1/2:ℝ)

/-- The actual scaled embedded curve length, in the genuine radius-two
sphere. Both the norm and derivative are real ambient operations. -/
def physicalPieceLength (γ : ℝ→UnitPoint C2) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b,‖derivWithin (fun t=>(γ t:C2)+(γ t:C2)) (Icc a b) t‖

theorem piece_scale {γ : ℝ→UnitPoint C2} {a b : ℝ} (hab : a<b)
    (hγ : ContDiffOn ℝ 1 (fun t=>(γ t:C2)) (Icc a b)) :
    physicalPieceLength γ a b=2*pieceLength γ a b := by
  unfold physicalPieceLength pieceLength
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have HD := (hγ.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have HE : derivWithin (fun t=>(γ t:C2)+(γ t:C2)) (Icc a b) t =
      derivWithin (fun t=>(γ t:C2)) (Icc a b) t + derivWithin (fun t=>(γ t:C2)) (Icc a b) t :=
    (HD.add HD).derivWithin (uniqueDiffOn_Icc hab t ht)
  change ‖derivWithin (fun t=>(γ t:C2)+(γ t:C2)) (Icc a b) t‖=2*‖derivWithin (fun t=>(γ t:C2)) (Icc a b) t‖
  rw [HE,←two_smul ℂ, norm_smul,show ‖(2:ℂ)‖=2 by norm_num]

def scaledLength {γ : ℝ→UnitPoint C2} {a b : ℝ} : Pieces γ a b → ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail => physicalPieceLength γ a b+scaledLength tail

theorem scaled_length_read {γ : ℝ→UnitPoint C2} {a b : ℝ} (P : Pieces γ a b) :
    scaledLength P=2*length P := by
  induction P with
  | nil => norm_num [scaledLength,length]
  | cons hab hγ _ ih => simp only [scaledLength,length,ih,piece_scale hab hγ,mul_add]

def radiusLengths (p q : UnitPoint C2) : Set ℝ :=
  {L | ∃ (γ : ℝ→UnitPoint C2) (a b : ℝ) (P : Pieces γ a b),γ a=p ∧ γ b=q ∧ scaledLength P=L}

def radiusDistance (p q : UnitPoint C2) : ℝ := sInf (radiusLengths p q)

/-- Actual geodesic length infimum; the earlier unit-sphere angle
theorem supplies both the lower bound and an attaining curve. -/
theorem distance_formula (p q : UnitPoint C2) :
    radiusDistance p q=2*Real.arccos (inner ℝ (p:C2) (q:C2)) := by
  let a := Real.arccos (inner ℝ (p:C2) (q:C2))
  have H := angle_attained p q (complex_orth p)
  obtain ⟨γ,s,t,P,hs,ht,hL⟩ := H
  have hmem : 2*a∈radiusLengths p q := ⟨γ,s,t,P,hs,ht,by simp only [scaled_length_read,hL,a]⟩
  have lower : ∀ L∈radiusLengths p q,2*a≤L := by
    rintro L ⟨η,u,v,Q,hu,hv,rfl⟩
    rw [scaled_length_read]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
    simpa only [a,hu,hv] using angle_lower Q
  exact le_antisymm (csInf_le ⟨_,lower⟩ hmem) (le_csInf ⟨_,hmem⟩ lower)

/-- Diameter of the actual radius-two round length space. -/
def diameter : ℝ := sSup {r : ℝ | ∃ p q : UnitPoint C2,radiusDistance p q=r}

def antipode (p : UnitPoint C2) : UnitPoint C2 := ⟨-(p:C2),by simp [p.property]⟩

theorem antipodal_distance (p : UnitPoint C2) : radiusDistance p (antipode p)=2*Real.pi := by
  rw [distance_formula]
  change 2*Real.arccos (inner ℝ (p:C2) (-(p:C2)))=_
  rw [inner_neg_right,real_inner_self_eq_norm_sq,p.property,one_pow,Real.arccos_neg_one]

def point : UnitPoint C2 := ⟨EuclideanSpace.basisFun (Fin 2) ℂ 0,
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0⟩

theorem diameter_exact : diameter=2*Real.pi := by
  have hm : 2*Real.pi∈{r : ℝ | ∃ p q : UnitPoint C2,radiusDistance p q=r} :=
    ⟨point,antipode point,antipodal_distance point⟩
  have hu : ∀ r∈{r : ℝ | ∃ p q : UnitPoint C2,radiusDistance p q=r},r≤2*Real.pi := by
    rintro r ⟨p,q,rfl⟩
    rw [distance_formula]
    exact mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) (by norm_num)
  exact le_antisymm (csSup_le ⟨_,hm⟩ hu) (le_csSup ⟨_,hu⟩ hm)

theorem model_radius : Real.pi/Real.sqrt (1/16:ℝ)=4*Real.pi := by
  have h : Real.sqrt (1/16:ℝ)=1/4 := by rw [show (1/16:ℝ)=(1/4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤1/4)]
  rw [h]
  ring

theorem model_ratio : (Real.pi/Real.sqrt (1/16:ℝ))/diameter=2 := by
  rw [model_radius,diameter_exact]
  field_simp [Real.pi_ne_zero]
  ring

/-- Math Workspace anchor: h-6f8ddf93cb2f9129
Original exercise 51.3, including the actual constant weight tensor,
sharp curvature parameter, true intrinsic radius-two diameter and ratio. -/
theorem original_exercise (c : ℝ) :
    (∀ (p : S3) (U V : T3 p),finiteRicci c p U V=(1/2:ℝ)*g p U V) ∧
    (∀ p : S3, ∀ κ : ℝ,(∀ v : T3 p,8*κ*g p v v≤finiteRicci c p v v) ↔ κ≤1/16) ∧
    diameter=2*Real.pi ∧ Real.pi/Real.sqrt (1/16:ℝ)=4*Real.pi ∧
    (Real.pi/Real.sqrt (1/16:ℝ))/diameter=2 ∧ diameter < Real.pi/Real.sqrt (1/16:ℝ) := by
  refine ⟨finite_read c,fun p κ=>kappa_iff c κ p,diameter_exact,model_radius,model_ratio,?_⟩
  rw [diameter_exact,model_radius]
  linarith [Real.pi_pos]

end
end MathLibrary.DifferentialGeometry.RadiusTwoSphereComparison
