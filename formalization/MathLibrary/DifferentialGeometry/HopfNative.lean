import MathLibrary.DifferentialGeometry.HopfDistance
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace MathLibrary.DifferentialGeometry.HopfNative
open Set Filter Manifold Module Metric Matrix
open scoped Real InnerProductSpace ContDiff Topology Matrix Manifold BigOperators ComplexConjugate
open MathLibrary.DifferentialGeometry.HopfDistance (C2 R3 UnitPoint hopfVec hopfMatrix hopfUnit hopf_radius hopf_matrix_coordinates actual_half_point actual_fiber_eq phase fiber)
open MathLibrary.DifferentialGeometry.CurvatureExamples (vec3 vec3_0 vec3_1 vec3_2 vec3_dot)

noncomputable section

/-- Real dimension of C² is four, so its true Mathlib sphere manifold
has the expected three-dimensional tangent model. -/
local instance sphere3_dimension : Fact (finrank ℝ C2=3+1) := ⟨by
  rw [show finrank ℝ C2 = finrank ℝ (Fin 2→ℂ) from (WithLp.linearEquiv 2 ℝ (Fin 2→ℂ)).finrank_eq,
    Module.finrank_pi_fintype,Complex.finrank_real_complex]
  norm_num⟩

local instance sphere2_dimension : Fact (finrank ℝ R3=2+1) := ⟨finrank_euclideanSpace_fin⟩

abbrev S3 := sphere (0:C2) 1
abbrev S2 := sphere (0:R3) 1
abbrev T3 (p : S3) := TangentSpace (𝓡 3) p
abbrev T2 (q : S2) := TangentSpace (𝓡 2) q
local instance tangent3Finite (z : S3) : FiniteDimensional ℝ (T3 z) := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
local instance tangent2Finite (z : S2) : FiniteDimensional ℝ (T2 z) := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))

def toUnit3 (z : S3) : UnitPoint C2 := ⟨z,by simpa only [mem_sphere,dist_zero_right] using z.property⟩
def toUnit2 (z : S2) : UnitPoint R3 := ⟨z,by simpa only [mem_sphere,dist_zero_right] using z.property⟩
def fromUnit3 (z : UnitPoint C2) : S3 := ⟨z,by simp [z.property]⟩
def fromUnit2 (z : UnitPoint R3) : S2 := ⟨z,by simp [z.property]⟩

/-- Unit-coordinate version of the actual radius-1/2 base. The
actual physical embedding is 1/2 times the ordinary unit inclusion. -/
def hopf (z : S3) : S2 := fromUnit2 (hopfUnit (toUnit3 z))

def reCoord (i : Fin 2) : C2→L[ℝ]ℝ :=
  Complex.reCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i : C2→L[ℝ]ℂ)

def imCoord (i : Fin 2) : C2→L[ℝ]ℝ :=
  Complex.imCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℂ) i : C2→L[ℝ]ℂ)

theorem reCoord_read (i : Fin 2) (z : C2) : reCoord i z=(z i).re := rfl
theorem imCoord_read (i : Fin 2) (z : C2) : imCoord i z=(z i).im := rfl

def raw (z : C2) : R3 :=
  vec3 (2*(reCoord 0 z*reCoord 0 z+imCoord 0 z*imCoord 0 z)-1)
    (2*(reCoord 0 z*reCoord 1 z+imCoord 0 z*imCoord 1 z))
    (2*(imCoord 0 z*reCoord 1 z-reCoord 0 z*imCoord 1 z))

theorem vec3_smooth_generic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun z => vec3 (f z) (g z) (h z)) := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have H : ContDiff ℝ ∞ (fun z => ![f z,g z,h z]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact e.contDiff.comp H

theorem raw_smooth : ContDiff ℝ ∞ raw := by
  unfold raw
  apply vec3_smooth_generic
  all_goals fun_prop

theorem raw_is_hopf (z : S3) : raw (z:C2)=(hopf z:R3) := by
  change raw (z:C2)=(2:ℝ) • hopfVec (toUnit3 z)
  ext i
  fin_cases i <;>
    simp [raw,hopfVec,toUnit3,MathLibrary.DifferentialGeometry.HopfDistance.tCoord,
      MathLibrary.DifferentialGeometry.HopfDistance.wCoord,reCoord_read,imCoord_read,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      PiLp.smul_apply,smul_eq_mul] <;> ring

theorem hopf_smooth : ContMDiff (𝓡 3) (𝓡 2) ∞ hopf := by
  have H : ContMDiff (𝓡 3) 𝓘(ℝ,R3) ∞ (raw ∘ (Subtype.val : S3→C2)) :=
    raw_smooth.contMDiff.comp contMDiff_coe_sphere
  have HR := H.codRestrict_sphere (n:=2) (fun z => by rw [Function.comp_apply,raw_is_hopf]; exact (hopf z).property)
  convert HR using 1
  funext z
  apply Subtype.ext
  exact (raw_is_hopf z).symm

/-- Genuine derivative of the normalized polynomial projection. -/
def derivHalf (z v : C2) : R3 :=
  vec3 (2*(reCoord 0 z*reCoord 0 v+imCoord 0 z*imCoord 0 v))
    (reCoord 0 v*reCoord 1 z+reCoord 0 z*reCoord 1 v+
      imCoord 0 v*imCoord 1 z+imCoord 0 z*imCoord 1 v)
    (imCoord 0 v*reCoord 1 z+imCoord 0 z*reCoord 1 v-
      reCoord 0 v*imCoord 1 z-reCoord 0 z*imCoord 1 v)

theorem raw_fderiv (z v : C2) : fderiv ℝ raw z v=(2:ℝ) • derivHalf z v := by
  have H := (raw_smooth.differentiable (by simp) z).hasFDerivAt
  have Hr (i : Fin 3) := (EuclideanSpace.proj i : R3→L[ℝ]ℝ).hasFDerivAt.comp z H
  have hR (i : Fin 2) := (reCoord i).hasFDerivAt (x:=z)
  have hI (i : Fin 2) := (imCoord i).hasFDerivAt (x:=z)
  ext i
  fin_cases i
  · have H0 := (((hR 0).mul (hR 0)).add ((hI 0).mul (hI 0))).const_mul (2:ℝ) |>.sub_const 1
    have HH := H0.fderiv.symm.trans (Hr 0).fderiv
    have he := congrArg (fun L : C2→L[ℝ]ℝ => L v) HH
    simp [derivHalf] at he ⊢
    linarith
  · have H1 := (((hR 0).mul (hR 1)).add ((hI 0).mul (hI 1))).const_mul (2:ℝ)
    have HH := H1.fderiv.symm.trans (Hr 1).fderiv
    have he := congrArg (fun L : C2→L[ℝ]ℝ => L v) HH
    simp [derivHalf] at he ⊢
    linarith
  · have H2 := (((hI 0).mul (hR 1)).sub ((hR 0).mul (hI 1))).const_mul (2:ℝ)
    have HH := H2.fderiv.symm.trans (Hr 2).fderiv
    have he := congrArg (fun L : C2→L[ℝ]ℝ => L v) HH
    simp [derivHalf] at he ⊢
    linarith

def inc3 (z : S3) : T3 z→L[ℝ]C2 :=
  mfderiv (𝓡 3) 𝓘(ℝ,C2) (Subtype.val : S3→C2) z

def inc2 (z : S2) : T2 z→L[ℝ]R3 :=
  mfderiv (𝓡 2) 𝓘(ℝ,R3) (Subtype.val : S2→R3) z

theorem inc3_injective (z : S3) : Function.Injective (inc3 z) := mfderiv_coe_sphere_injective z
theorem inc2_injective (z : S2) : Function.Injective (inc2 z) := mfderiv_coe_sphere_injective z

theorem inc3_tangent (z : S3) (v : T3 z) : inner ℝ (z:C2) (inc3 z v)=0 := by
  have H : inc3 z v∈(inc3 z).range := ⟨v,rfl⟩
  rw [show (inc3 z).range=(ℝ ∙ (z:C2))ᗮ from range_mfderiv_coe_sphere (n:=3) (E:=C2) z] at H
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp H

theorem inc3_range (z : S3) (u : C2) (h : inner ℝ (z:C2) u=0) :
    ∃ v : T3 z, inc3 z v=u := by
  have H : u∈(inc3 z).range := by
    rw [show (inc3 z).range=(ℝ ∙ (z:C2))ᗮ from range_mfderiv_coe_sphere (n:=3) (E:=C2) z,Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h
  exact H

def sourceMetric (z : S3) (v w : T3 z) : ℝ := inner ℝ (inc3 z v) (inc3 z w)
def targetMetric (z : S2) (v w : T2 z) : ℝ :=
  inner ℝ ((1/2:ℝ) • inc2 z v) ((1/2:ℝ) • inc2 z w)

theorem source_positive (z : S3) (v : T3 z) (hv : v≠0) : 0<sourceMetric z v v := by
  refine real_inner_self_pos.mpr ?_
  intro he
  apply hv
  exact inc3_injective z (by simpa using he)

theorem target_positive (z : S2) (v : T2 z) (hv : v≠0) : 0<targetMetric z v v := by
  refine real_inner_self_pos.mpr ?_
  intro he
  apply hv
  have hz := (smul_eq_zero.mp he).resolve_left (by norm_num : (1/2:ℝ)≠0)
  exact inc2_injective z (by simpa using hz)

def dp (z : S3) : T3 z→L[ℝ] T2 (hopf z) := mfderiv (𝓡 3) (𝓡 2) hopf z

theorem actual_dp (z : S3) (v : T3 z) :
    (1/2:ℝ) • inc2 (hopf z) (dp z v)=derivHalf (z:C2) (inc3 z v) := by
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ,R3) (Subtype.val : S2→R3) (hopf z) :=
    (contMDiff_coe_sphere (m:=∞) (n:=2) (E:=R3)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡 3) (𝓡 2) hopf z := hopf_smooth.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ,C2) (Subtype.val : S3→C2) z :=
    (contMDiff_coe_sphere (m:=∞) (n:=3) (E:=C2)).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℝ,C2) 𝓘(ℝ,R3) raw (z:C2) :=
    (raw_smooth.differentiable (by simp) (z:C2)).mdifferentiableAt
  have H := mfderiv_comp z h2 hp
  have H' := mfderiv_comp z hr h3
  have he : (Subtype.val : S2→R3) ∘ hopf = raw ∘ (Subtype.val : S3→C2) :=
    funext fun w => (raw_is_hopf w).symm
  rw [he] at H
  change mfderiv (𝓡 3) 𝓘(ℝ,R3) (raw ∘ (Subtype.val : S3→C2)) z =
    (inc2 (hopf z)).comp (dp z) at H
  rw [mfderiv_eq_fderiv] at H'
  change mfderiv (𝓡 3) 𝓘(ℝ,R3) (raw ∘ (Subtype.val : S3→C2)) z =
    (fderiv ℝ raw (z:C2)).comp (inc3 z) at H'
  have HV := congrArg (fun F : T3 z→L[ℝ]R3 => F v) (H.symm.trans H')
  change inc2 (hopf z) (dp z v)=fderiv ℝ raw (z:C2) (inc3 z v) at HV
  rw [HV,raw_fderiv,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]

open MathLibrary.DifferentialGeometry.TangentCurves (Tangent Curve cls differential differential_on_class mapCurve)
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv nativeTangent_velocity)

theorem curve_quotient_dp (z : S3) (v : Tangent (EuclideanSpace ℝ (Fin 3)) z) :
    nativeTangentEquiv (hopf z) (differential hopf hopf_smooth v)=
      dp z (nativeTangentEquiv z v) := by
  refine Quotient.inductionOn v ?_
  intro γ
  change nativeTangentEquiv (hopf z) (differential hopf hopf_smooth (cls γ))=
    dp z (nativeTangentEquiv z (cls γ))
  rw [differential_on_class,nativeTangent_velocity,nativeTangent_velocity,dp]
  change mfderiv 𝓘(ℝ) (𝓡 2) (hopf ∘ γ.toFun) 0 1=
    mfderiv (𝓡 3) (𝓡 2) hopf z (mfderiv 𝓘(ℝ) (𝓡 3) γ.toFun 0 1)
  have hg := (γ.smooth.contMDiffAt (γ.domain_open.mem_nhds γ.zero_mem)).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply _ (hopf_smooth.mdifferentiableAt (by simp)) hg,γ.at_zero]

def physicalBase (p : S2) : R3 := (1/2:ℝ) • (p:R3)

theorem physical_base_radius (p : S2) : ‖physicalBase p‖=1/2 := by
  have hp : ‖(p:R3)‖=1 := (toUnit2 p).property
  rw [physicalBase,norm_smul,hp,mul_one,Real.norm_eq_abs]
  norm_num

theorem physical_base_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,R3) ∞ physicalBase :=
  contMDiff_const.smul (contMDiff_coe_sphere (m:=∞) (n:=2) (E:=R3))

theorem physical_base_derivative (p : S2) (v : T2 p) :
    (mfderiv (𝓡 2) 𝓘(ℝ,R3) physicalBase p v:R3)=(1/2:ℝ) • inc2 p v := by
  let A : R3→L[ℝ]R3 := (1/2:ℝ) • ContinuousLinearMap.id ℝ R3
  have Hd' : MDifferentiableAt 𝓘(ℝ,R3) 𝓘(ℝ,R3) A (p:R3) :=
    A.hasFDerivAt.differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ,R3) (Subtype.val : S2→R3) p :=
    (contMDiff_coe_sphere (m:=∞) (n:=2) (E:=R3)).mdifferentiableAt (by simp)
  change mfderiv (𝓡 2) 𝓘(ℝ,R3) (A ∘ (Subtype.val : S2→R3)) p v=_
  rw [mfderiv_comp_apply p Hd' h2,mfderiv_eq_fderiv,A.fderiv]
  rfl

theorem target_metric_induced (p : S2) (v w : T2 p) :
    targetMetric p v w =
      @inner ℝ R3 _ (mfderiv (𝓡 2) 𝓘(ℝ,R3) physicalBase p v : R3)
        (mfderiv (𝓡 2) 𝓘(ℝ,R3) physicalBase p w : R3) := by
  rw [physical_base_derivative,physical_base_derivative]
  rfl


/-- The actual vertical generator iz belongs to the embedded sphere tangent
hyperplane, and is realized uniquely by a native sphere tangent vector. -/
theorem iz_tangent (z : S3) : inner ℝ (z:C2) (Complex.I • (z:C2))=0 := by
  rw [MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [show ‖(z:C2)‖=1 from (toUnit3 z).property]

def vertical (z : S3) : T3 z := Classical.choose (inc3_range z _ (iz_tangent z))

theorem vertical_actual (z : S3) : inc3 z (vertical z)=Complex.I • (z:C2) :=
  Classical.choose_spec (inc3_range z _ (iz_tangent z))

theorem vertical_unit (z : S3) : sourceMetric z (vertical z) (vertical z)=1 := by
  have hz : ‖(z:C2)‖=1 := (toUnit3 z).property
  rw [sourceMetric,vertical_actual,real_inner_self_eq_norm_sq,norm_smul,Complex.norm_I,hz,mul_one,one_pow]

def readVertical (z : S3) : T3 z→L[ℝ]ℝ :=
  (innerSL ℝ (Complex.I • (z:C2))).comp (inc3 z)

def horizontal (z : S3) : Submodule ℝ (T3 z) := (readVertical z).ker

theorem vertical_read (z : S3) (v : T3 z) :
    readVertical z v=(inner ℂ (z:C2) (inc3 z v)).im := by
  change inner ℝ (Complex.I • (z:C2)) (inc3 z v)=_
  rw [MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner,inner_smul_left]
  simp [Complex.mul_re]

theorem horizontal_iff (z : S3) (v : T3 z) :
    v∈horizontal z ↔ inner ℂ (z:C2) (inc3 z v)=0 := by
  have hr := inc3_tangent z v
  rw [MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner] at hr
  change readVertical z v=0 ↔ _
  rw [vertical_read]
  constructor
  · intro hi
    apply Complex.ext <;> simp [hr,hi]
  · intro h
    rw [h,Complex.zero_im]

theorem horizontal_metric_orthogonal (z : S3) (v : T3 z) :
    v∈horizontal z ↔ sourceMetric z (vertical z) v=0 := by
  change readVertical z v=0 ↔ _
  rw [sourceMetric,vertical_actual]
  rfl

theorem derivative_iz_zero (z : C2) : derivHalf z (Complex.I • z)=0 := by
  ext i
  fin_cases i <;>
    simp [derivHalf,reCoord_read,imCoord_read,PiLp.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]
  all_goals try ring

theorem dp_vertical_zero (z : S3) : dp z (vertical z)=0 := by
  have H := actual_dp z (vertical z)
  rw [vertical_actual,derivative_iz_zero] at H
  have H0 := (smul_eq_zero.mp H).resolve_left (by norm_num : (1/2:ℝ)≠0)
  exact inc2_injective (hopf z) (by simpa using H0)

/-- Polynomial identity on actual ambient vectors: it makes the
horizontal-isometry calculation explicit, without a dimension shortcut. -/
theorem derivative_norm_identity (z v : C2) :
    ‖derivHalf z v‖^2 =
      ‖z‖^2*‖v‖^2+
      (inner ℂ z v).re *
        (3*(reCoord 0 z*reCoord 0 v+imCoord 0 z*imCoord 0 v)-
          (reCoord 1 z*reCoord 1 v+imCoord 1 z*imCoord 1 v))-
      (inner ℂ z v).im^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [derivHalf,vec3_0,vec3_1,vec3_2,reCoord_read,imCoord_read,Complex.sq_norm,
    Complex.normSq_apply,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  ring

theorem horizontal_norm_preserving (z : S3) (v : T3 z) (hv : v∈horizontal z) :
    targetMetric (hopf z) (dp z v) (dp z v)=sourceMetric z v v := by
  have hz : ‖(z:C2)‖=1 := (toUnit3 z).property
  rw [targetMetric,actual_dp,sourceMetric,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    derivative_norm_identity,hz,one_pow,one_mul,(horizontal_iff z v).mp hv]
  simp

theorem horizontal_inner_preserving (z : S3) (v w : T3 z)
    (hv : v∈horizontal z) (hw : w∈horizontal z) :
    targetMetric (hopf z) (dp z v) (dp z w)=sourceMetric z v w := by
  have H := horizontal_norm_preserving z (v+w) ((horizontal z).add_mem hv hw)
  have Hv := horizontal_norm_preserving z v hv
  have Hw := horizontal_norm_preserving z w hw
  simp only [targetMetric,sourceMetric,map_add,smul_add,inner_add_left,inner_add_right] at H Hv Hw ⊢
  have Ht : inner ℝ ((1/2:ℝ) • inc2 (hopf z) (dp z w)) ((1/2:ℝ) • inc2 (hopf z) (dp z v)) =
      inner ℝ ((1/2:ℝ) • inc2 (hopf z) (dp z v)) ((1/2:ℝ) • inc2 (hopf z) (dp z w)) := real_inner_comm _ _
  have Hs : inner ℝ (inc3 z w) (inc3 z v)=inner ℝ (inc3 z v) (inc3 z w) := real_inner_comm _ _
  linarith

theorem vertical_read_one (z : S3) : readVertical z (vertical z)=1 := by
  have H := vertical_unit z
  unfold sourceMetric at H
  rw [vertical_actual] at H
  change inner ℝ (Complex.I • (z:C2)) (inc3 z (vertical z))=1
  rw [vertical_actual]
  exact H

theorem read_surjective (z : S3) : Function.Surjective (readVertical z) := by
  intro a
  exact ⟨a • vertical z,by rw [map_smul,vertical_read_one,smul_eq_mul,mul_one]⟩

theorem horizontal_finrank (z : S3) : finrank ℝ (horizontal z)=2 := by
  have H := LinearMap.finrank_range_add_finrank_ker (readVertical z).toLinearMap
  rw [LinearMap.range_eq_top.mpr (read_surjective z),finrank_top] at H
  change finrank ℝ ℝ + finrank ℝ (horizontal z)=finrank ℝ (EuclideanSpace ℝ (Fin 3)) at H
  rw [finrank_self,finrank_euclideanSpace_fin] at H
  omega

def horizontalDp (z : S3) : horizontal z→ₗ[ℝ] T2 (hopf z) :=
  (dp z).toLinearMap.comp (horizontal z).subtype

theorem horizontal_dp_injective (z : S3) : Function.Injective (horizontalDp z) := by
  intro v w he
  apply sub_eq_zero.mp
  let u := v-w
  have hd : dp z (u:T3 z)=0 := by
    change horizontalDp z (v-w)=0
    rw [map_sub,he,sub_self]
  have H := horizontal_norm_preserving z (u:T3 z) u.property
  rw [hd,targetMetric,map_zero,smul_zero,inner_zero_left] at H
  change u=0
  apply Subtype.ext
  by_contra hn
  linarith [source_positive z (u:T3 z) hn]

theorem horizontal_dp_surjective (z : S3) : Function.Surjective (horizontalDp z) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [horizontal_finrank]; exact (finrank_euclideanSpace_fin (𝕜:=ℝ) (n:=2)).symm)).mp
    (horizontal_dp_injective z)

theorem dp_surjective (z : S3) : Function.Surjective (dp z) := by
  intro w
  obtain ⟨v,hv⟩ := horizontal_dp_surjective z w
  exact ⟨v,hv⟩

theorem tangent_decompose (z : S3) (v : T3 z) :
    v-readVertical z v • vertical z∈horizontal z := by
  change readVertical z (v-readVertical z v • vertical z)=0
  rw [map_sub,map_smul,vertical_read_one,smul_eq_mul,mul_one,sub_self]

theorem true_kernel (z : S3) (v : T3 z) : dp z v=0 ↔ ∃ a : ℝ, v=a • vertical z := by
  constructor
  · intro hv
    let w := v-readVertical z v • vertical z
    have hw := tangent_decompose z v
    have hdp : dp z w=0 := by
      dsimp [w]
      rw [map_sub,map_smul,dp_vertical_zero,smul_zero,sub_zero,hv]
    let x : horizontal z := ⟨w,hw⟩
    have hx : x=0 := horizontal_dp_injective z (by
      change dp z w=horizontalDp z 0
      rw [hdp,map_zero])
    have he : w=0 := congrArg Subtype.val hx
    exact ⟨readVertical z v,sub_eq_zero.mp he⟩
  · rintro ⟨a,rfl⟩
    rw [map_smul,dp_vertical_zero,smul_zero]

theorem horizontal_exact_kernel_complement (z : S3) (v : T3 z) :
    v∈horizontal z ↔ ∀ w : T3 z,dp z w=0→sourceMetric z w v=0 := by
  rw [horizontal_metric_orthogonal]
  constructor
  · intro hv w hw
    obtain ⟨a,rfl⟩ := (true_kernel z w).mp hw
    change inner ℝ (inc3 z (a • vertical z)) (inc3 z v)=0
    rw [map_smul]
    change inner ℝ (a • (inc3 z (vertical z):C2)) (inc3 z v)=0
    calc
      _ = a * inner ℝ (inc3 z (vertical z):C2) (inc3 z v) := real_inner_smul_left _ _ _
      _ = 0 := by rw [show inner ℝ (inc3 z (vertical z)) (inc3 z v)=0 from hv,mul_zero]
  · intro H
    exact H (vertical z) (dp_vertical_zero z)

def complexPair (z w : ℂ) : C2 := WithLp.toLp 2 ![z,w]
@[simp] theorem complexPair_zero (z w : ℂ) : complexPair z w 0=z := rfl
@[simp] theorem complexPair_one (z w : ℂ) : complexPair z w 1=w := rfl

theorem complexPair_norm (z w : ℂ) : ‖complexPair z w‖^2=Complex.normSq z+Complex.normSq w := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,complexPair_zero,complexPair_one,Complex.sq_norm,Complex.sq_norm]

theorem raw_pair_read (z w : ℂ) :
    raw (complexPair z w)=vec3 (2*Complex.normSq z-1) (2*(z*conj w).re) (2*(z*conj w).im) := by
  ext i
  fin_cases i <;>
    simp [raw,reCoord_read,imCoord_read,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]
  all_goals try ring

theorem hopf_surjective : Function.Surjective hopf := by
  intro p
  let a : ℝ := (p:R3) 0
  let b : ℝ := (p:R3) 1
  let c : ℝ := (p:R3) 2
  have Hp : a^2+b^2+c^2=1 := by
    have H := EuclideanSpace.real_norm_sq_eq (p:R3)
    have hnorm : ‖(p:R3)‖=1 := (toUnit2 p).property
    rw [hnorm,one_pow,Fin.sum_univ_three] at H
    exact H.symm
  have ha : -1≤a := by nlinarith [sq_nonneg b,sq_nonneg c]
  by_cases he : a= -1
  · have hb : b=0 := by nlinarith [sq_nonneg c]
    have hc : c=0 := by nlinarith [sq_nonneg b]
    let z : S3 := fromUnit3 ⟨complexPair 0 1,by
      have H : ‖complexPair 0 1‖^2=1 := by rw [complexPair_norm]; norm_num
      nlinarith [norm_nonneg (complexPair 0 1)]⟩
    refine ⟨z,Subtype.ext ?_⟩
    rw [←raw_is_hopf]
    change raw (complexPair 0 1)=(p:R3)
    rw [raw_pair_read]
    ext i
    fin_cases i
    · change 2*Complex.normSq 0-1=a
      simp [he]
    · change 2*(0*conj 1 : ℂ).re=b
      simp [hb]
    · change 2*(0*conj 1 : ℂ).im=c
      simp [hc]
  · let u := Real.sqrt ((1+a)/2)
    have hu : 0<u := Real.sqrt_pos.mpr (by linarith [lt_of_le_of_ne ha (Ne.symm he)])
    have hu2 : u^2=(1+a)/2 := Real.sq_sqrt (by linarith)
    let w : ℂ := ⟨b/(2*u),-c/(2*u)⟩
    have hw : Complex.normSq w=(1-a)/2 := by
      simp only [w,Complex.normSq_apply]
      field_simp
      nlinarith
    have hz2 : ‖complexPair (u:ℂ) w‖^2=1 := by
      rw [complexPair_norm,Complex.normSq_ofReal,hw,←sq,hu2]; ring
    let z : S3 := fromUnit3 ⟨complexPair (u:ℂ) w,by nlinarith [norm_nonneg (complexPair (u:ℂ) w)]⟩
    refine ⟨z,Subtype.ext ?_⟩
    rw [←raw_is_hopf]
    change raw (complexPair (u:ℂ) w)=(p:R3)
    rw [raw_pair_read]
    ext i
    fin_cases i
    · change 2*Complex.normSq (u:ℂ)-1=a
      rw [Complex.normSq_ofReal,←sq,hu2]
      ring
    · change 2*((u:ℂ)*conj w).re=b
      simp [w,Complex.mul_re,Complex.conj_re,Complex.conj_im]
      field_simp
    · change 2*((u:ℂ)*conj w).im=c
      simp [w,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      field_simp

/-- The true Hermitian coordinate identification is linear and isometric
for half the real trace pairing. This reads the physical base derivative. -/
def matrixRead (p : R3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p 0:ℂ),⟨p 1,p 2⟩;⟨p 1,-p 2⟩,-(p 0:ℂ)]

theorem matrixRead_inner (p q : R3) :
    (Matrix.trace (matrixRead p * matrixRead q)).re/2=inner ℝ p q := by
  rw [Matrix.trace_fin_two,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two,
    PiLp.inner_apply,Fin.sum_univ_three]
  simp [matrixRead,Complex.mul_re,Complex.add_re]
  change _=q 0*p 0+q 1*p 1+q 2*p 2
  ring

theorem true_matrix_projection (z : S3) :
    matrixRead ((1/2:ℝ) • (hopf z:R3))=hopfMatrix (toUnit3 z) := by
  change matrixRead ((1/2:ℝ) • (hopfUnit (toUnit3 z):R3))=_
  rw [actual_half_point,hopf_matrix_coordinates]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixRead,hopfVec,MathLibrary.DifferentialGeometry.HopfDistance.tCoord,
      MathLibrary.DifferentialGeometry.HopfDistance.wCoord] <;>
    try (apply Complex.ext <;> simp <;> ring)

theorem matrix_derivative_read (z v : C2) (hv : inner ℝ z v=0) :
    matrixRead (derivHalf z v) =
      (fun i j => v i * conj (z j)+z i * conj (v j) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have Hr := hv
  rw [MathLibrary.DifferentialGeometry.HopfDistance.complex_re_inner,PiLp.inner_apply,Fin.sum_univ_two] at Hr
  simp only [RCLike.inner_apply,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im] at Hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [matrixRead,derivHalf,reCoord_read,imCoord_read,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im] <;>
    linarith

theorem true_matrix_differential (z : S3) (v : T3 z) :
    matrixRead ((1/2:ℝ) • inc2 (hopf z) (dp z v)) =
      (fun i j => (inc3 z v) i*conj ((z:C2) j)+(z:C2) i*conj ((inc3 z v) j) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [actual_dp]
  exact matrix_derivative_read _ _ (inc3_tangent z v)

theorem exact_trace_isometry (z : S3) (v : T3 z) (hv : v∈horizontal z) :
    (Matrix.trace (matrixRead ((1/2:ℝ) • inc2 (hopf z) (dp z v))*
      matrixRead ((1/2:ℝ) • inc2 (hopf z) (dp z v)))).re/2=‖inc3 z v‖^2 := by
  rw [matrixRead_inner]
  change targetMetric (hopf z) (dp z v) (dp z v)=_
  rw [horizontal_norm_preserving z v hv,sourceMetric,real_inner_self_eq_norm_sq]

/-- Math Workspace anchor: h-a68db2bdacb0e527
Proposition 23.1 on the genuine native unit sphere and the physically
radius-half base sphere. The original Hermitian basis and genuine
manifold differential are used, with full horizontal-isometry and
surjectivity, not a formal assumption of a submersion. -/
theorem hopf_riemannian_submersion :
    ContMDiff (𝓡 3) (𝓡 2) ∞ hopf ∧ Function.Surjective hopf ∧
    ∀ z : S3,
      Function.Surjective (dp z) ∧
      (∀ v : T3 z,v∈horizontal z ↔ inner ℂ (z:C2) (inc3 z v)=0) ∧
      (∀ v : T3 z,dp z v=0 ↔ ∃ a : ℝ,v=a • vertical z) ∧
      (∀ v : T3 z,v∈horizontal z ↔ ∀ w : T3 z,dp z w=0→sourceMetric z w v=0) ∧
      (∀ v w : T3 z,v∈horizontal z→w∈horizontal z→
        targetMetric (hopf z) (dp z v) (dp z w)=sourceMetric z v w) ∧
      Function.Bijective (horizontalDp z) :=
  ⟨hopf_smooth,hopf_surjective,fun z =>
    ⟨dp_surjective z,horizontal_iff z,true_kernel z,horizontal_exact_kernel_complement z,
      horizontal_inner_preserving z,⟨horizontal_dp_injective z,horizontal_dp_surjective z⟩⟩⟩

end
end MathLibrary.DifferentialGeometry.HopfNative
