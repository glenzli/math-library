import MathLibrary.AnalyticCombinatorics.RootedTreeBoundary
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv

namespace MathLibrary.AnalyticCombinatorics
open Set Filter Metric Finset Asymptotics
open scoped Topology NNReal ENNReal

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalF (t : ℂ) : ℂ := 1-(1-t)*Complex.exp t

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalF_analytic (t : ℂ) : AnalyticAt ℂ criticalF t := by
  unfold criticalF
  fun_prop

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalF_Taylor :
    poleTaylor criticalF = 1-(1-PowerSeries.X)*PowerSeries.exp ℂ := by
  unfold criticalF
  rw [poleTaylor_sub (f := fun _ : ℂ => (1:ℂ)) contDiffAt_const (by fun_prop),
    poleTaylor_mul (f := fun z : ℂ => 1-z) (by fun_prop) (by fun_prop),
    poleTaylor_sub (f := fun _ : ℂ => (1:ℂ)) (g := fun z : ℂ => z) contDiffAt_const contDiffAt_id,
    poleTaylor_const,map_one,treeTaylor_id,poleTaylor_exp]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalF_coeffs :
    (PowerSeries.coeff 0 (poleTaylor criticalF) = 0) ∧
    (PowerSeries.coeff 1 (poleTaylor criticalF) = 0) ∧
    (PowerSeries.coeff 2 (poleTaylor criticalF) = 1/2) ∧
    (PowerSeries.coeff 3 (poleTaylor criticalF) = 1/3) ∧
    (PowerSeries.coeff 4 (poleTaylor criticalF) = 1/8) := by
  rw [criticalF_Taylor,sub_mul,one_mul]
  simp [map_sub,PowerSeries.coeff_exp,PowerSeries.coeff_one,PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.constantCoeff_X,PowerSeries.constantCoeff_exp]
  norm_num [Nat.factorial]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalF_remainder : ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ t,
    criticalF t = t^2/2 + t^3/3 + t^4/8 + t^5*R t := by
  obtain ⟨R,hR,hr⟩ := (criticalF_analytic 0).exists_eq_sum_add_pow_mul 5
  refine ⟨R,hR,fun t => ?_⟩
  rw [hr t]
  simp only [smul_eq_mul,Finset.sum_range_succ]
  obtain ⟨h0,h1,h2,h3,h4⟩ := criticalF_coeffs
  simp only [poleTaylor_coeff] at h0 h1 h2 h3 h4
  simp only [Finset.range_zero,Finset.sum_empty,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,pow_zero,div_one,iteratedDeriv_zero,pow_one] at *
  norm_num [Nat.factorial] at h0 h1 h2 h3 h4 ⊢
  linear_combination h0 + t*h1 + (t^2/2)*h2 + t^3*h3 + t^4*h4

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalR : ℂ → ℂ := Classical.choose criticalF_remainder

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalR_analytic : AnalyticAt ℂ criticalR 0 :=
  (Classical.choose_spec criticalF_remainder).1

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalR_spec (t : ℂ) :
    criticalF t = t^2/2 + t^3/3 + t^4/8 + t^5*criticalR t :=
  (Classical.choose_spec criticalF_remainder).2 t

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalH (t : ℂ) : ℂ := 1/2 + t/3 + t^2/8 + t^3*criticalR t

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalH_analytic : AnalyticAt ℂ criticalH 0 := by
  unfold criticalH
  have hR := criticalR_analytic
  fun_prop

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalH_zero : criticalH 0 = 1/2 := by simp [criticalH]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalF_factor (t : ℂ) : criticalF t = t^2*criticalH t := by
  rw [criticalR_spec,criticalH]
  ring

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalSqrt (z : ℂ) : ℂ := z ^ ((1/2):ℂ)

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalSqrt_sq (z : ℂ) : criticalSqrt z ^ 2 = z := by
  unfold criticalSqrt
  rw [← Complex.cpow_mul_nat]
  norm_num

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalSqrt_real {r : ℝ} (hr : 0 ≤ r) :
    criticalSqrt (r:ℂ) = (Real.sqrt r:ℂ) := by
  rw [criticalSqrt,Real.sqrt_eq_rpow,Complex.ofReal_cpow hr]
  push_cast
  rfl

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalSqrt_norm (z : ℂ) : ‖criticalSqrt z‖ = Real.sqrt ‖z‖ := by
  rw [criticalSqrt,Real.sqrt_eq_rpow]
  rw [show (1/2:ℂ) = (((1/2:ℝ)):ℂ) by norm_num]
  exact Complex.norm_cpow_real _ _

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalSqrt_analytic {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ criticalSqrt z := by
  have hz0 : z ≠ 0 := by
    intro h; simp [h,Complex.mem_slitPlane_iff] at hz
  have h : (fun x => Complex.exp (Complex.log x*(1/2:ℂ))) =ᶠ[𝓝 z] criticalSqrt := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with x hx
    exact (Complex.cpow_def_of_ne_zero (by simpa using hx) _).symm
  exact ((analyticAt_clog hz).mul analyticAt_const).cexp.congr h

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalPsi (t : ℂ) : ℂ := t*criticalSqrt (criticalH t)

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalPsi_analytic : AnalyticAt ℂ criticalPsi 0 := by
  unfold criticalPsi
  exact analyticAt_id.mul ((criticalSqrt_analytic (by
    rw [criticalH_zero,Complex.mem_slitPlane_iff]; left; norm_num)).comp criticalH_analytic)

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalPsi_sq (t : ℂ) : criticalPsi t^2 = criticalF t := by
  rw [criticalPsi,mul_pow,criticalSqrt_sq,criticalF_factor]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalPsi_zero : criticalPsi 0 = 0 := by simp [criticalPsi]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalPsi_hasDeriv :
    HasDerivAt criticalPsi (Real.sqrt (1/2:ℝ):ℂ) 0 := by
  unfold criticalPsi
  have h : AnalyticAt ℂ (criticalSqrt ∘ criticalH) 0 :=
    (criticalSqrt_analytic (by
      rw [criticalH_zero,Complex.mem_slitPlane_iff]; left; norm_num)).comp criticalH_analytic
  have hd := (hasDerivAt_id (0:ℂ)).mul h.differentiableAt.hasDerivAt
  convert hd using 1
  simp only [id_eq,Function.comp_apply,criticalH_zero,one_mul,zero_mul,add_zero]
  rw [← criticalSqrt_real (by norm_num : 0 ≤ (1/2:ℝ))]
  push_cast
  rfl

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalPsi_deriv_ne_zero : deriv criticalPsi 0 ≠ 0 := by
  rw [criticalPsi_hasDeriv.deriv]
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : 0 < (1/2:ℝ))).ne'

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalInv : ℂ → ℂ :=
  criticalPsi_analytic.hasStrictDerivAt.localInverse _ _ _ criticalPsi_deriv_ne_zero

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInv_analytic : AnalyticAt ℂ criticalInv 0 := by
  have h := criticalPsi_analytic.analyticAt_localInverse criticalPsi_deriv_ne_zero
  simpa [criticalInv,criticalPsi_zero] using h

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInv_left : ∀ᶠ t in 𝓝 0, criticalInv (criticalPsi t) = t :=
  criticalPsi_analytic.hasStrictDerivAt.eventually_left_inverse criticalPsi_deriv_ne_zero

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInv_right : ∀ᶠ w in 𝓝 0, criticalPsi (criticalInv w) = w := by
  simpa [criticalInv,criticalPsi_zero] using
    criticalPsi_analytic.hasStrictDerivAt.eventually_right_inverse criticalPsi_deriv_ne_zero

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInv_zero : criticalInv 0 = 0 := by
  have h := mem_of_mem_nhds (show {t : ℂ | criticalInv (criticalPsi t) = t} ∈ 𝓝 0 from criticalInv_left)
  change criticalInv (criticalPsi 0) = 0 at h
  simpa only [criticalPsi_zero] using h

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInv_hasDeriv :
    HasDerivAt criticalInv ((Real.sqrt 2:ℝ):ℂ) 0 := by
  have hd := (criticalPsi_analytic.hasStrictDerivAt.to_localInverse criticalPsi_deriv_ne_zero).hasDerivAt
  rw [criticalPsi_zero] at hd
  change HasDerivAt criticalInv (deriv criticalPsi 0)⁻¹ 0 at hd
  rw [criticalPsi_hasDeriv.deriv] at hd
  convert hd using 1
  change ((Real.sqrt 2:ℝ):ℂ) = (((Real.sqrt (1/2:ℝ)):ℂ))⁻¹
  rw [← Complex.ofReal_inv,Complex.ofReal_inj,Real.sqrt_div (by norm_num)]
  norm_num

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInv_equation : ∀ᶠ w in 𝓝 0, criticalF (criticalInv w) = w^2 := by
  filter_upwards [criticalInv_right] with w hw
  rw [← criticalPsi_sq,hw]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalTaylor_add {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    poleTaylor (fun z => f z + g z) = poleTaylor f + poleTaylor g := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,map_add,poleTaylor_coeff,poleTaylor_coeff,
    iteratedDeriv_fun_add (hf.of_le (by simp)) (hg.of_le (by simp)),add_div]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalTaylor_pow {f : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (n : ℕ) :
    poleTaylor (fun z => f z ^ n) = (poleTaylor f)^n := by
  induction n with
  | zero => simp [poleTaylor_const]
  | succ n ih =>
    simp only [pow_succ]
    rw [poleTaylor_mul (hf.pow _) hf,ih]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalTaylor_div_const {f : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (c : ℂ) :
    poleTaylor (fun z => f z / c) = poleTaylor f * PowerSeries.C c⁻¹ := by
  simp only [div_eq_mul_inv]
  rw [poleTaylor_mul hf (g := fun _ => c⁻¹) contDiffAt_const,poleTaylor_const]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalInvPS : PowerSeries ℂ := poleTaylor criticalInv

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_zero : PowerSeries.coeff 0 criticalInvPS = 0 := by
  simp [criticalInvPS,poleTaylor_coeff,criticalInv_zero]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_one : PowerSeries.coeff 1 criticalInvPS = (Real.sqrt 2:ℂ) := by
  simp [criticalInvPS,poleTaylor_coeff,criticalInv_hasDeriv.deriv]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalB : ℂ := PowerSeries.coeff 2 criticalInvPS

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalC : ℂ := PowerSeries.coeff 3 criticalInvPS

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_equation :
    PowerSeries.X ^ 2 =
      criticalInvPS^2 * PowerSeries.C (1/2) +
      criticalInvPS^3 * PowerSeries.C (1/3) +
      criticalInvPS^4 * PowerSeries.C (1/8) +
      criticalInvPS^5 * poleTaylor (criticalR ∘ criticalInv) := by
  have hA := criticalInv_analytic.contDiffAt (n:=⊤)
  have hR : AnalyticAt ℂ (criticalR ∘ criticalInv) 0 :=
    (criticalInv_zero.symm ▸ criticalR_analytic).comp criticalInv_analytic
  have h : poleTaylor (criticalF ∘ criticalInv) = poleTaylor (fun w : ℂ => w^2) :=
    poleTaylor_congr criticalInv_equation
  have hfun : criticalF ∘ criticalInv =
      (fun w => criticalInv w^2/2 + criticalInv w^3/3 + criticalInv w^4/8 +
        criticalInv w^5*(criticalR ∘ criticalInv) w) := by
    funext w
    exact criticalR_spec _
  rw [hfun,criticalTaylor_pow (show ContDiffAt ℂ ⊤ (fun z : ℂ => z) 0 from contDiffAt_id),criticalTaylor_add
      (((hA.pow _).div_const _ |>.add ((hA.pow _).div_const _)).add ((hA.pow _).div_const _))
      ((hA.pow _).mul hR.contDiffAt),
      criticalTaylor_add ((hA.pow _).div_const _ |>.add ((hA.pow _).div_const _)) ((hA.pow _).div_const _),
      criticalTaylor_add ((hA.pow _).div_const _) ((hA.pow _).div_const _),
      criticalTaylor_div_const (hA.pow _),criticalTaylor_div_const (hA.pow _),criticalTaylor_div_const (hA.pow _),
      poleTaylor_mul (hA.pow _) hR.contDiffAt,
      criticalTaylor_pow hA,criticalTaylor_pow hA,criticalTaylor_pow hA,criticalTaylor_pow hA,
      treeTaylor_id] at h
  simpa [criticalInvPS,one_div] using h.symm

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_pow_low {k n : ℕ} (hn : n < k) :
    PowerSeries.coeff n (criticalInvPS^k) = 0 := by
  have hdiv : PowerSeries.X ∣ criticalInvPS := PowerSeries.X_dvd_iff.mpr
    (by simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using criticalInvPS_zero)
  exact (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hdiv k)) n hn

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_tail_low {n : ℕ} (hn : n < 5) :
    PowerSeries.coeff n (criticalInvPS^5 * poleTaylor (criticalR ∘ criticalInv)) = 0 := by
  have hdiv : PowerSeries.X ∣ criticalInvPS := PowerSeries.X_dvd_iff.mpr
    (by simpa only [← PowerSeries.coeff_zero_eq_constantCoeff] using criticalInvPS_zero)
  exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdiv 5) _)) n hn

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_sq2 : PowerSeries.coeff 2 (criticalInvPS^2) = (Real.sqrt 2:ℂ)^2 := by
  rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,criticalInvPS_zero,criticalInvPS_one,pow_two]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_sq3 : PowerSeries.coeff 3 (criticalInvPS^2) = 2*(Real.sqrt 2:ℂ)*criticalB := by
  rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,criticalInvPS_zero,criticalInvPS_one,criticalB]
  ring

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_sq4 : PowerSeries.coeff 4 (criticalInvPS^2) =
    2*(Real.sqrt 2:ℂ)*criticalC + criticalB^2 := by
  rw [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,criticalInvPS_zero,criticalInvPS_one,criticalB,criticalC]
  ring

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_cube3 : PowerSeries.coeff 3 (criticalInvPS^3) = (Real.sqrt 2:ℂ)^3 := by
  rw [show (3:ℕ)=2+1 by decide,pow_succ,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,criticalInvPS_zero,criticalInvPS_one,
    criticalInvPS_pow_low (by decide : 0<2),criticalInvPS_pow_low (by decide : 1<2),criticalInvPS_sq2]
  ring

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_cube4 : PowerSeries.coeff 4 (criticalInvPS^3) =
    3*(Real.sqrt 2:ℂ)^2*criticalB := by
  rw [show (3:ℕ)=2+1 by decide,pow_succ,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,criticalInvPS_zero,criticalInvPS_one,criticalB,
    criticalInvPS_pow_low (by decide : 0<2),criticalInvPS_pow_low (by decide : 1<2),
    criticalInvPS_sq2,criticalInvPS_sq3]
  ring

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInvPS_four4 : PowerSeries.coeff 4 (criticalInvPS^4) = (Real.sqrt 2:ℂ)^4 := by
  rw [show (4:ℕ)=3+1 by decide,pow_succ,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,criticalInvPS_zero,criticalInvPS_one,
    criticalInvPS_pow_low (by decide : 0<3),criticalInvPS_pow_low (by decide : 1<3),
    criticalInvPS_pow_low (by decide : 2<3),criticalInvPS_cube3]
  ring

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalSqrtTwo_sq : (Real.sqrt 2:ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalSqrtTwo_ne_zero : (Real.sqrt 2:ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ))).ne'

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalB_eq : criticalB = -2/3 := by
  have h := congrArg (PowerSeries.coeff 3) criticalInvPS_equation
  simp only [PowerSeries.coeff_X_pow,map_add,PowerSeries.coeff_mul_C,
    criticalInvPS_sq3,criticalInvPS_cube3,criticalInvPS_pow_low (by decide : 3<4),
    criticalInvPS_tail_low (by decide : 3<5)] at h
  norm_num at h
  have hs : (Real.sqrt 2:ℂ)^3 = 2*(Real.sqrt 2:ℂ) := by
    rw [show (3:ℕ)=2+1 by decide,pow_succ,criticalSqrtTwo_sq]
  rw [hs] at h
  apply (mul_right_cancel₀ criticalSqrtTwo_ne_zero : _)
  linear_combination -h

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalC_eq : criticalC = 11*(Real.sqrt 2:ℂ)/36 := by
  have h := congrArg (PowerSeries.coeff 4) criticalInvPS_equation
  simp only [PowerSeries.coeff_X_pow,map_add,PowerSeries.coeff_mul_C,
    criticalInvPS_sq4,criticalInvPS_cube4,criticalInvPS_four4,
    criticalInvPS_tail_low (by decide : 4<5),criticalB_eq,criticalSqrtTwo_sq] at h
  have hp : (Real.sqrt 2:ℂ)^4 = 4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,criticalSqrtTwo_sq]
    norm_num
  rw [hp] at h
  norm_num at h
  apply (mul_right_cancel₀ criticalSqrtTwo_ne_zero : _)
  linear_combination -h - (11/36:ℂ)*criticalSqrtTwo_sq

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInv_expansion :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ ∀ w,
      criticalInv w = (Real.sqrt 2:ℂ)*w - (2/3:ℂ)*w^2 +
        (11*(Real.sqrt 2:ℂ)/36)*w^3 + w^4*J w := by
  obtain ⟨J,hJ,hj⟩ := criticalInv_analytic.exists_eq_sum_add_pow_mul 4
  refine ⟨J,hJ,fun w => ?_⟩
  have h0 := criticalInvPS_zero
  have h1 := criticalInvPS_one
  have h2 := criticalB_eq
  have h3 := criticalC_eq
  simp only [criticalB,criticalC,criticalInvPS,poleTaylor_coeff] at h0 h1 h2 h3
  rw [hj w]
  simp only [smul_eq_mul,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  norm_num [Nat.factorial] at h0 h1 h2 h3 ⊢
  linear_combination h0 + w*h1 + w^2*h2 + w^3*h3

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalX (z : ℂ) : ℂ := 1-z/(treeRho:ℂ)

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalT (z : ℂ) : ℂ := 1-rootedTreeAnalytic z

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalX_rho : criticalX (treeRho:ℂ) = 0 := by
  simp [criticalX,show (treeRho:ℂ) ≠ 0 by exact_mod_cast treeRho_pos.ne']

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalT_rho : criticalT (treeRho:ℂ) = 0 := by simp [criticalT,rootedTree_rho]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalX_tendsto :
    Tendsto criticalX (𝓝 (treeRho:ℂ)) (𝓝 0) := by
  have h : ContinuousAt criticalX (treeRho:ℂ) := by unfold criticalX; fun_prop
  simpa only [criticalX_rho] using h.tendsto

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalT_tendsto :
    Tendsto criticalT (𝓝[Metric.closedBall (0:ℂ) treeRho] (treeRho:ℂ)) (𝓝 0) := by
  have hmem : (treeRho:ℂ) ∈ Metric.closedBall 0 treeRho := by
    simp [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos treeRho_pos]
  have h := ((show ContinuousOn (fun _ : ℂ => (1:ℂ)) (Metric.closedBall 0 treeRho) from continuousOn_const).sub rootedTree_continuous) (x:=(treeRho:ℂ)) hmem
  change ContinuousWithinAt criticalT _ _ at h
  simpa only [criticalT_rho] using h.tendsto

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalX_eq_F {z : ℂ} (hz : ‖z‖ ≤ treeRho) :
    criticalX z = criticalF (criticalT z) := by
  have h := treeInverse_equation_closed (z:=z) (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
  rw [treeInverseMap] at h
  unfold criticalX criticalF criticalT
  have hr : (treeRho:ℂ) = Complex.exp (-1) := by
    rw [treeRho,Complex.ofReal_exp]; norm_num
  rw [hr,Complex.exp_neg,div_inv_eq_mul,Complex.exp_sub,div_eq_mul_inv]
  rw [Complex.exp_neg] at h
  linear_combination Complex.exp 1*h

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalTree_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ treeRho) :
    ‖rootedTreeAnalytic z‖ ≤ 1 := by
  have hsum := (rootedTree_summable hz)
  have h := norm_tsum_le_tsum_norm hsum
  have ht := treeReal_eq_sum treeRho
  rw [rootedTree_rho] at ht
  have hg : (∑' n, treeCoeff n * treeRho^n) = 1 := by exact_mod_cast ht.symm
  rw [← hg]
  exact h.trans (Summable.tsum_le_tsum (fun n => rootedTree_term_bound n hz) hsum
    treeCoeff_boundary_summable)

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalT_re_nonneg {z : ℂ} (hz : ‖z‖ ≤ treeRho) : 0 ≤ (criticalT z).re := by
  have h := (Complex.re_le_norm _).trans (criticalTree_norm_le_one hz)
  simp only [criticalT,Complex.sub_re,Complex.one_re]
  linarith

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalX_re_pos {z : ℂ} (hz : ‖z‖ < treeRho) : 0 < (criticalX z).re := by
  have h := (Complex.re_le_norm _).trans_lt hz
  simp only [criticalX,Complex.sub_re,Complex.one_re,Complex.div_ofReal_re]
  exact sub_pos.mpr ((div_lt_one treeRho_pos).mpr h)

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalPsi_principal_sign {t : ℂ} (ht : 0 ≤ t.re)
    (hq : |(criticalSqrt (criticalH t)).im| < (criticalSqrt (criticalH t)).re)
    (hF : 0 < (criticalF t).re) : 0 < (criticalPsi t).re := by
  let q := criticalSqrt (criticalH t)
  let p := criticalPsi t
  have hp : p^2 = criticalF t := criticalPsi_sq _
  have hre := congrArg Complex.re hp
  rw [pow_two,Complex.mul_re] at hre
  by_contra! hn
  have hn' : p.re ≤ 0 := hn
  have hp_abs : |p.im| < -p.re := by
    have h := sq_abs p.im
    nlinarith [abs_nonneg p.im]
  have hprod : p * star q = t * (Complex.normSq q:ℂ) := by
    change (t*q)*star q = _
    rw [mul_assoc]
    exact congrArg (t * ·) (Complex.mul_conj q)
  have hh := congrArg Complex.re hprod
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hh
  change |q.im| < q.re at hq
  have hp_neg : 0 < -p.re := (abs_nonneg p.im).trans_lt hp_abs
  have hupper : p.im*q.im ≤ |p.im| * |q.im| := by
    rw [← abs_mul]; exact le_abs_self _
  have hstrict : |p.im| * |q.im| < (-p.re)*q.re :=
    (mul_le_mul_of_nonneg_right hp_abs.le (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hq hp_neg)
  nlinarith [mul_nonneg ht (Complex.normSq_nonneg q)]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalSqrtH_narrow :
    ∀ᶠ t in 𝓝 0, |(criticalSqrt (criticalH t)).im| < (criticalSqrt (criticalH t)).re := by
  have ha : AnalyticAt ℂ (criticalSqrt ∘ criticalH) 0 :=
    (criticalSqrt_analytic (by rw [criticalH_zero,Complex.mem_slitPlane_iff]; left; norm_num)).comp
      criticalH_analytic
  have hq : (criticalSqrt ∘ criticalH) 0 = (Real.sqrt (1/2:ℝ):ℂ) := by
    rw [Function.comp_apply,criticalH_zero,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
      criticalSqrt_real (by norm_num : 0 ≤ (1/2:ℝ))]
  have hc : ContinuousAt (fun q : ℂ => q.re - |q.im|) ((criticalSqrt ∘ criticalH) 0) := by
    fun_prop
  have hp : 0 < ((criticalSqrt ∘ criticalH) 0).re - |((criticalSqrt ∘ criticalH) 0).im| := by
    rw [hq,Complex.ofReal_re,Complex.ofReal_im,abs_zero,sub_zero]
    positivity
  have he := (hc.tendsto.comp ha.continuousAt.tendsto).eventually
    (Ioi_mem_nhds hp)
  exact he.mono fun t ht => sub_pos.mp ht

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalInside_principal :
    ∀ᶠ z in 𝓝[Metric.closedBall (0:ℂ) treeRho] (treeRho:ℂ),
      ‖z‖ < treeRho → criticalInv (criticalSqrt (criticalX z)) = criticalT z := by
  filter_upwards [criticalT_tendsto.eventually criticalSqrtH_narrow,
    criticalT_tendsto.eventually criticalInv_left] with z hq hl hz
  have hF := criticalX_eq_F hz.le
  have hp : 0 < (criticalPsi (criticalT z)).re :=
    criticalPsi_principal_sign (criticalT_re_nonneg hz.le) hq
      (hF ▸ criticalX_re_pos hz)
  have he : criticalSqrt (criticalX z) = criticalPsi (criticalT z) := by
    rw [hF,← criticalPsi_sq,criticalSqrt]
    convert Complex.sq_cpow_two_inv hp using 2; norm_num
  rw [he,hl]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalW_tendsto :
    Tendsto (criticalSqrt ∘ criticalX) (𝓝 (treeRho:ℂ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp criticalX_tendsto)
  simpa [Function.comp_def,criticalSqrt_norm] using h

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
noncomputable def criticalExtension (z : ℂ) : ℂ := 1-criticalInv (criticalSqrt (criticalX z))

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalExtension_continuation :
    ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ criticalExtension (Metric.ball (treeRho:ℂ) r ∩ {z | criticalX z ∈ Complex.slitPlane}) ∧
      Set.EqOn criticalExtension rootedTreeAnalytic (Metric.ball (treeRho:ℂ) r ∩ Metric.ball 0 treeRho) := by
  obtain ⟨a,ha,hA⟩ := criticalInv_analytic.exists_ball_analyticOnNhd
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp
    (criticalW_tendsto.eventually (Metric.ball_mem_nhds (0:ℂ) ha))
  obtain ⟨c,hc,hC⟩ := Metric.mem_nhdsWithin_iff.mp criticalInside_principal
  refine ⟨min b c,lt_min hb hc,?_,?_⟩
  · intro z hz
    unfold criticalExtension
    have hw : criticalSqrt (criticalX z) ∈ Metric.ball 0 a :=
      hB (Metric.ball_subset_ball (min_le_left _ _) hz.1)
    have hx : AnalyticAt ℂ criticalX z := by unfold criticalX; fun_prop
    have hcomp : AnalyticAt ℂ (criticalInv ∘ (criticalSqrt ∘ criticalX)) z :=
      (AnalyticAt.comp (g:=criticalInv) (f:=criticalSqrt ∘ criticalX) (hA _ hw) ((criticalSqrt_analytic hz.2).comp hx))
    exact analyticAt_const.sub hcomp
  · intro z hz
    have h := hC ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1,Metric.ball_subset_closedBall hz.2⟩
      (by simpa [Metric.mem_ball,dist_zero_right] using hz.2)
    simp [criticalExtension,h,criticalT]

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalExtension_expansion :
    (fun z => criticalExtension z -
      (1-(Real.sqrt 2:ℂ)*criticalSqrt (criticalX z) + (2/3:ℂ)*criticalX z))
      =O[𝓝 (treeRho:ℂ)] (fun z => ‖criticalX z‖ ^ (3/2:ℝ)) := by
  obtain ⟨J,hJ,h⟩ := criticalInv_expansion
  let w := criticalSqrt ∘ criticalX
  have hw : Tendsto w (𝓝 (treeRho:ℂ)) (𝓝 0) := criticalW_tendsto
  have hJb : ∀ᶠ u : ℂ in 𝓝 0, ‖J u‖ ≤ ‖J 0‖+1 :=
    (continuous_norm.continuousAt.tendsto.comp hJ.continuousAt.tendsto).eventually
      (Iic_mem_nhds (by linarith : ‖J 0‖ < ‖J 0‖+1))
  have hwb : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ ≤ 1 :=
    (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.eventually
      (Iic_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))
  refine IsBigO.of_bound (‖(11*(Real.sqrt 2:ℂ)/36)‖ + (‖J 0‖+1)) ?_
  filter_upwards [hw.eventually hJb,hw.eventually hwb] with z hj hz
  have he : criticalExtension z -
      (1-(Real.sqrt 2:ℂ)*criticalSqrt (criticalX z) + (2/3:ℂ)*criticalX z) =
        w z^3 * (-(11*(Real.sqrt 2:ℂ)/36) - w z * J (w z)) := by
    unfold criticalExtension
    change 1-criticalInv (w z) - (1-(Real.sqrt 2:ℂ)*w z + (2/3:ℂ)*criticalX z) = _
    rw [h]
    have hh : criticalX z = w z^2 := (criticalSqrt_sq _).symm
    rw [hh]
    ring
  rw [he,norm_mul,norm_pow]
  have hnorm : ‖w z‖^3 = ‖criticalX z‖^(3/2:ℝ) := by
    change ‖criticalSqrt (criticalX z)‖^3 = _
    rw [criticalSqrt_norm,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hnorm,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    ‖-(11*(Real.sqrt 2:ℂ)/36) - w z * J (w z)‖ ≤ ‖-(11*(Real.sqrt 2:ℂ)/36)‖ + ‖w z * J (w z)‖ :=
      norm_sub_le _ _
    _ ≤ ‖(11*(Real.sqrt 2:ℂ)/36)‖ + (‖J 0‖+1) := by
      rw [norm_neg,norm_mul]
      exact add_le_add_right ((mul_le_mul hz hj (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ))).trans_eq (one_mul _)) _

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_tendsto :
    Tendsto treeReal (𝓝[<] treeRho) (𝓝 1) := by
  have h := (treeReal_continuous treeRho (show treeRho ∈ Set.Icc 0 treeRho from
    ⟨treeRho_pos.le,le_rfl⟩)).tendsto
  have hr : treeReal treeRho = 1 := by simp [treeReal,rootedTree_rho]
  rw [hr] at h
  rw [← nhdsWithin_Ico_eq_nhdsLT treeRho_pos]
  exact h.mono_left (nhdsWithin_mono _ Set.Ico_subset_Icc_self)

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_eventually_mem :
    ∀ᶠ r in 𝓝[<] treeRho, r ∈ Set.Ico 0 treeRho := by
  rw [← nhdsWithin_Ico_eq_nhdsLT treeRho_pos]
  exact self_mem_nhdsWithin

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_factor {r : ℝ} (hr : r ∈ Set.Ico 0 treeRho) :
    1-r/treeRho = (1-treeReal r)^2 * (criticalH (1-(treeReal r:ℂ))).re := by
  have h := criticalX_eq_F (z:=(r:ℂ))
    (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2.le)
  rw [criticalF_factor,criticalX,criticalT,← treeReal_ofReal] at h
  have he : (1-(r:ℂ)/(treeRho:ℂ)) = ((1-r/treeRho:ℝ):ℂ) := by push_cast; rfl
  have he' : (1-(treeReal r:ℂ)) = ((1-treeReal r:ℝ):ℂ) := by push_cast; rfl
  rw [he,he',← Complex.ofReal_pow] at h
  have hc := congrArg Complex.re h
  rw [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hc
  simpa only [Complex.ofReal_sub,Complex.ofReal_one] using hc

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_ratio_exact {r : ℝ} (hr : r ∈ Set.Ico 0 treeRho) :
    Real.sqrt (2*(1-r/treeRho))/(1-treeReal r) =
      Real.sqrt (2*(criticalH (1-(treeReal r:ℂ))).re) := by
  have ht : 0 < 1-treeReal r := sub_pos.mpr (treeReal_lt_one hr)
  rw [criticalReal_factor hr,show 2*((1-treeReal r)^2 * (criticalH (1-(treeReal r:ℂ))).re) =
      (1-treeReal r)^2 * (2*(criticalH (1-(treeReal r:ℂ))).re) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos ht]
  field_simp

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_reciprocal_ratio :
    Tendsto (fun r => Real.sqrt (2*(1-r/treeRho))/(1-treeReal r)) (𝓝[<] treeRho) (𝓝 1) := by
  have ht : Tendsto (fun r => 1-(treeReal r:ℂ)) (𝓝[<] treeRho) (𝓝 0) := by
    have h := tendsto_const_nhds (x:=(1:ℂ)) |>.sub
      (Complex.continuous_ofReal.continuousAt.tendsto.comp criticalReal_tendsto)
    simpa [Function.comp_def] using h
  have hh := Complex.continuous_re.continuousAt.tendsto.comp
    (criticalH_analytic.continuousAt.tendsto.comp ht)
  rw [criticalH_zero] at hh
  have hh' : Tendsto (fun r => 2*(criticalH (1-(treeReal r:ℂ))).re) (𝓝[<] treeRho) (𝓝 1) := by
    simpa [Function.comp_def,Complex.div_re] using hh.const_mul 2
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hh'
  have h := hs.congr' (criticalReal_eventually_mem.mono fun r hr => (criticalReal_ratio_exact hr).symm)
  simpa using h

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_reciprocal :
    (fun r => (1-treeReal r)⁻¹) ~[𝓝[<] treeRho] (fun r => (Real.sqrt (2*(1-r/treeRho)))⁻¹) := by
  apply isEquivalent_of_tendsto_one
  refine criticalReal_reciprocal_ratio.congr' ?_
  filter_upwards [criticalReal_eventually_mem] with r hr
  have h1 : 0 < 1-treeReal r := sub_pos.mpr (treeReal_lt_one hr)
  have h2 : 0 < Real.sqrt (2*(1-r/treeRho)) := Real.sqrt_pos.2
    (mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one treeRho_pos).mpr hr.2)))
  simp only [Pi.div_apply]
  field_simp

/-- Math Workspace anchor: h-fac5d0660fc10337 -/
theorem criticalReal_hasDeriv {r : ℝ} (hr : r ∈ Set.Ico 0 treeRho) :
    HasDerivAt treeReal (Real.exp (treeReal r)/(1-treeReal r)) r := by
  have hz : (r:ℂ) ∈ Metric.ball 0 treeRho := by
    simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2
  have ht := (rootedTree_analytic hz).differentiableAt.hasDerivAt
  have he : (treeInverseMap ∘ rootedTreeAnalytic) =ᶠ[𝓝 (r:ℂ)] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with z hz using treeInverse_equation_open hz
  have hd := ((treeInverseMap_hasDeriv (rootedTreeAnalytic (r:ℂ))).comp (r:ℂ) ht).deriv
  rw [he.deriv_eq,deriv_id] at hd
  have hq : 1-treeReal r ≠ 0 := sub_ne_zero.mpr (ne_of_gt (treeReal_lt_one hr))
  have hd' : deriv rootedTreeAnalytic (r:ℂ) = (Real.exp (treeReal r)/(1-treeReal r):ℝ) := by
    rw [← treeReal_ofReal,← Complex.ofReal_neg,← Complex.ofReal_exp,Real.exp_neg,
      Complex.ofReal_inv,← Complex.ofReal_one,← Complex.ofReal_sub] at hd
    push_cast
    have he0 : (Real.exp (treeReal r):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_ne_zero _)
    have hq0 : (1-(treeReal r:ℂ)) ≠ 0 := by exact_mod_cast hq
    field_simp [he0,hq0] at hd ⊢
    push_cast [Complex.ofReal_exp] at hd ⊢
    linear_combination -hd
  rw [hd'] at ht
  have h := ht.real_of_complex
  simpa only [treeReal,Complex.ofReal_re] using h

/-- Math Workspace anchor: h-fac5d0660fc10337 -/
theorem criticalReal_derivative_ratio :
    Tendsto (fun r => deriv treeReal r * Real.sqrt (2*(1-r/treeRho))/Real.exp 1)
      (𝓝[<] treeRho) (𝓝 1) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp criticalReal_tendsto
  have he' : Tendsto (fun r => Real.exp (treeReal r)/Real.exp 1) (𝓝[<] treeRho) (𝓝 1) := by
    simpa [Function.comp_def,Real.exp_ne_zero] using he.div_const (Real.exp 1)
  have h : Tendsto (fun r => Real.exp (treeReal r)/Real.exp 1 *
      (Real.sqrt (2*(1-r/treeRho))/(1-treeReal r))) (𝓝[<] treeRho) (𝓝 1) := by
    simpa only [one_mul] using he'.mul criticalReal_reciprocal_ratio
  refine h.congr' ?_
  filter_upwards [criticalReal_eventually_mem] with r hr
  rw [(criticalReal_hasDeriv hr).deriv]
  ring

/-- Math Workspace anchor: h-fac5d0660fc10337 -/
theorem criticalReal_derivative_asymptotic :
    (deriv treeReal) ~[𝓝[<] treeRho] (fun r => Real.exp 1/Real.sqrt (2*(1-r/treeRho))) := by
  apply isEquivalent_of_tendsto_one
  refine criticalReal_derivative_ratio.congr' ?_
  filter_upwards [criticalReal_eventually_mem] with r hr
  simp only [Pi.div_apply]
  have hs : 0 < Real.sqrt (2*(1-r/treeRho)) := Real.sqrt_pos.2
    (mul_pos (by norm_num) (sub_pos.mpr ((div_lt_one treeRho_pos).mpr hr.2)))
  field_simp [Real.exp_ne_zero,hs.ne']

/-- Math Workspace anchor: h-3a54ac37a0b4d4b4 -/
theorem criticalRho_no_analytic_extension :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g (treeRho:ℂ) ∧ ∃ r : ℝ, 0 < r ∧
      Set.EqOn g rootedTreeAnalytic (Metric.ball (treeRho:ℂ) r ∩ Metric.ball 0 treeRho) := by
  rintro ⟨g,hg,r,hr,he⟩
  have hmem : (treeRho:ℂ) ∈ Metric.closedBall 0 treeRho := by
    simp [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos treeRho_pos]
  have hcl : (treeRho:ℂ) ∈ closure (Metric.ball (0:ℂ) treeRho) := by
    rwa [closure_ball _ treeRho_pos.ne']
  let L := 𝓝[Metric.ball (0:ℂ) treeRho] (treeRho:ℂ)
  haveI : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hcont := (rootedTree_continuous _ hmem).tendsto.mono_left
    (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  have heq : g =ᶠ[L] rootedTreeAnalytic := by
    filter_upwards [(show ∀ᶠ z in L, z ∈ Metric.ball (treeRho:ℂ) r from nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)),
      self_mem_nhdsWithin (s:=Metric.ball (0:ℂ) treeRho)] with z h1 h2
    exact he ⟨h1,h2⟩
  have hg1 : g (treeRho:ℂ) = 1 := by
    have h := tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left (show L ≤ 𝓝 _ from nhdsWithin_le_nhds))
      (hcont.congr' heq.symm)
    simpa only [rootedTree_rho] using h
  have hH : AnalyticAt ℂ (treeInverseMap ∘ g) (treeRho:ℂ) :=
    (treeInverseMap_analytic _).comp hg
  have hf : (treeInverseMap ∘ g) =ᶠ[L] id := by
    filter_upwards [heq,self_mem_nhdsWithin (s:=Metric.ball (0:ℂ) treeRho)] with z hz hZ
    exact (congrArg treeInverseMap hz).trans (treeInverse_equation_open hZ)
  have hle : L ≤ 𝓝[≠] (treeRho:ℂ) := by
    apply nhdsWithin_mono
    intro z hz hzz
    have heq : z = (treeRho:ℂ) := hzz
    rw [heq,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos treeRho_pos] at hz
    exact lt_irrefl _ hz
  have hev : (treeInverseMap ∘ g) =ᶠ[𝓝 (treeRho:ℂ)] id := (AnalyticAt.frequently_eq_iff_eventually_eq hH analyticAt_id).mp
    (hf.frequently.filter_mono hle)
  have hder := ((treeInverseMap_hasDeriv _).comp _ hg.differentiableAt.hasDerivAt).deriv
  rw [hev.deriv_eq,deriv_id,hg1] at hder
  simp at hder

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_gap_tendsto :
    Tendsto (fun r => 1-treeReal r) (𝓝[<] treeRho) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub criticalReal_tendsto
  · exact criticalReal_eventually_mem.mono (fun r hr => sub_pos.mpr (treeReal_lt_one hr))

/-- Math Workspace anchor: h-c53021c15ebe9deb -/
theorem criticalReal_reciprocal_diverges :
    Tendsto (fun r => (1-treeReal r)⁻¹) (𝓝[<] treeRho) atTop :=
  criticalReal_gap_tendsto.inv_tendsto_nhdsGT_zero

/-- Math Workspace anchor: h-fac5d0660fc10337 -/
theorem criticalReal_derivative_diverges :
    Tendsto (deriv treeReal) (𝓝[<] treeRho) atTop := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp criticalReal_tendsto
  have h := he.pos_mul_atTop (Real.exp_pos 1) criticalReal_reciprocal_diverges
  refine h.congr' ?_
  filter_upwards [criticalReal_eventually_mem] with r hr
  simp [(criticalReal_hasDeriv hr).deriv,div_eq_mul_inv]

end MathLibrary.AnalyticCombinatorics
