import MathLibrary.AnalyticCombinatorics.LabelledTreesRoot
import MathLibrary.AnalyticCombinatorics.OrderedPartitionPole
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds

namespace MathLibrary.AnalyticCombinatorics
open Set Filter Metric Finset
open scoped Topology NNReal ENNReal

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
noncomputable def treeRho : ℝ := Real.exp (-1)

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeRho_pos : 0 < treeRho := Real.exp_pos _

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
noncomputable def treeCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n:ℝ)^(n-1) / n.factorial

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeCoeff_nonneg (n : ℕ) : 0 ≤ treeCoeff n := by
  unfold treeCoeff
  split <;> positivity

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeCoeff_eq_cayley (n : ℕ) :
    (treeCoeff n : ℂ) = PowerSeries.coeff n (rootedTreeEGF.map (Rat.castHom ℂ)) := by
  rw [PowerSeries.coeff_map]
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff,rootedTreeEGF_constant]; simp [treeCoeff]
  | succ n =>
    rw [cayley_rooted_coeff _ (by omega)]
    simp [treeCoeff]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeCoeff_majorant (n : ℕ) :
    treeCoeff n * treeRho^n ≤ (n:ℝ)^(-3/2:ℝ) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [treeCoeff]
  have hnp : 0 < (n:ℝ) := by positivity
  have hfac := Stirling.le_factorial_stirling n
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hs : Real.sqrt (n:ℝ) ≤ Real.sqrt (2 * Real.pi * n) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hf : Real.sqrt (n:ℝ) * ((n:ℝ) / Real.exp 1)^n ≤ n.factorial :=
    (mul_le_mul_of_nonneg_right hs (by positivity)).trans hfac
  have hpow : (n:ℝ)^(n-1) * (n:ℝ) = (n:ℝ)^n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hroot : (n:ℝ)^(-3/2:ℝ) * ((n:ℝ) * Real.sqrt (n:ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 2 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hnp,← Real.rpow_add hnp]
    norm_num
  have hj : treeCoeff n * treeRho^n * ((n:ℝ) * Real.sqrt (n:ℝ)) ≤ 1 := by
    unfold treeCoeff treeRho
    rw [if_neg hn,Real.exp_neg,inv_pow]
    have he : Real.exp 1 ≠ 0 := by positivity
    rw [div_pow] at hf
    have hf' : Real.sqrt (n:ℝ) * (n:ℝ)^n ≤ n.factorial * (Real.exp 1)^n := by
      apply (div_le_iff₀ (by positivity : 0 < (Real.exp 1)^n)).mp
      simpa [mul_div_assoc] using hf
    have heq : (n:ℝ)^(n-1) / n.factorial * ((Real.exp 1)^n)⁻¹ *
        ((n:ℝ) * Real.sqrt (n:ℝ)) =
        (Real.sqrt (n:ℝ) * (n:ℝ)^n) / (n.factorial * (Real.exp 1)^n) := by
      rw [← hpow]
      ring
    rw [heq,div_le_iff₀ (by positivity),one_mul]
    exact hf' 
  apply (le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ) * Real.sqrt (n:ℝ)))
  rw [hroot]
  exact hj

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeCoeff_boundary_summable : Summable (fun n => treeCoeff n * treeRho^n) :=
  (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).of_nonneg_of_le
    (fun n => by positivity [treeCoeff_nonneg n,treeRho_pos]) treeCoeff_majorant

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
noncomputable def rootedTreeAnalytic (z : ℂ) : ℂ := ∑' n, (treeCoeff n : ℂ)*z^n

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_term_bound (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ treeRho) :
    ‖(treeCoeff n:ℂ)*z^n‖ ≤ treeCoeff n * treeRho^n := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (treeCoeff_nonneg n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (treeCoeff_nonneg _)

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_summable {z : ℂ} (hz : ‖z‖ ≤ treeRho) :
    Summable (fun n => ‖(treeCoeff n:ℂ)*z^n‖) :=
  treeCoeff_boundary_summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => rootedTree_term_bound n hz)

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_uniform :
    TendstoUniformlyOn (fun N z => ∑ n ∈ range N, (treeCoeff n:ℂ)*z^n)
      rootedTreeAnalytic atTop (Metric.closedBall 0 treeRho) := by
  unfold rootedTreeAnalytic
  exact tendstoUniformlyOn_tsum_nat treeCoeff_boundary_summable
    (fun n z hz => rootedTree_term_bound n (by simpa [Metric.mem_closedBall,dist_zero_right] using hz))

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_continuous :
    ContinuousOn rootedTreeAnalytic (Metric.closedBall 0 treeRho) := by
  unfold rootedTreeAnalytic
  exact continuousOn_tsum (fun n => by fun_prop) treeCoeff_boundary_summable
    (fun n z hz => rootedTree_term_bound n (by simpa [Metric.mem_closedBall,dist_zero_right] using hz))

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
noncomputable def treeFMLS := FormalMultilinearSeries.ofScalars ℂ (fun n => (treeCoeff n:ℂ))

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_radius_ge : ENNReal.ofReal treeRho ≤ treeFMLS.radius := by
  let r : ℝ≥0 := ⟨treeRho,treeRho_pos.le⟩
  rw [show treeRho = (r:ℝ) from rfl,ENNReal.ofReal_coe_nnreal]
  apply treeFMLS.le_radius_of_summable
  simpa [treeFMLS,FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (treeCoeff_nonneg _),r] using treeCoeff_boundary_summable

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_hasSeries :
    HasFPowerSeriesOnBall rootedTreeAnalytic treeFMLS 0 (ENNReal.ofReal treeRho) := by
  refine ⟨rootedTree_radius_ge,ENNReal.ofReal_pos.mpr treeRho_pos,?_⟩
  intro z hz
  rw [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_ofReal_iff treeRho_pos] at hz
  simp only [treeFMLS,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,rootedTreeAnalytic]
  exact (rootedTree_summable hz.le).of_norm.hasSum

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_analytic {z : ℂ} (hz : z ∈ Metric.ball 0 treeRho) :
    AnalyticAt ℂ rootedTreeAnalytic z := by
  apply rootedTree_hasSeries.analyticAt_of_mem
  rwa [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_ofReal_iff treeRho_pos,
    ← dist_zero_right,← Metric.mem_ball]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_zero : rootedTreeAnalytic 0 = 0 := by
  unfold rootedTreeAnalytic
  rw [tsum_eq_single 0]
  · simp [treeCoeff]
  · intro n hn
    simp [zero_pow hn]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTreeTaylor : poleTaylor rootedTreeAnalytic = rootedTreeEGF.map (Rat.castHom ℂ) := by
  have h := rootedTree_hasSeries.hasFPowerSeriesAt.eq_formalMultilinearSeries
    rootedTree_hasSeries.analyticAt.hasFPowerSeriesAt
  apply PowerSeries.ext
  intro n
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h
  simp [treeFMLS,FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [poleTaylor_coeff,← hc,treeCoeff_eq_cayley]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeTaylor_id : poleTaylor (fun z : ℂ => z) = PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,PowerSeries.coeff_X,iteratedDeriv_fun_id_zero]
  split <;> simp_all

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeTaylor_deriv (f : ℂ → ℂ) :
    poleTaylor (deriv f) = PowerSeries.derivative ℂ (poleTaylor f) := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,PowerSeries.coeff_derivative,poleTaylor_coeff,
    ← iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeTaylor_eventuallyEq {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : poleTaylor f = poleTaylor g) : f =ᶠ[𝓝 0] g := by
  have hs : (fun n => iteratedDeriv n f 0 / (n.factorial:ℂ)) =
      (fun n => iteratedDeriv n g 0 / (n.factorial:ℂ)) := by
    funext n
    simpa only [poleTaylor_coeff] using congrArg (PowerSeries.coeff n) h
  have hh := hg.hasFPowerSeriesAt
  rw [← hs] at hh
  filter_upwards [hf.hasFPowerSeriesAt.eventually_hasSum,hh.eventually_hasSum] with z hz hz'
  simpa only [zero_add] using hz.unique hz'

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeFormalODE :
    PowerSeries.X * ((1-rootedTreeEGF.map (Rat.castHom ℂ)) *
      PowerSeries.derivative ℂ (rootedTreeEGF.map (Rat.castHom ℂ))) =
      rootedTreeEGF.map (Rat.castHom ℂ) := by
  have h := congrArg (PowerSeries.map (Rat.castHom ℂ)) rootedTreeEGF_derivative_pointed
  have hd : (PowerSeries.derivative ℂ) (rootedTreeEGF.map (Rat.castHom ℂ)) =
      ((PowerSeries.derivative ℚ) rootedTreeEGF).map (Rat.castHom ℂ) := by
    apply PowerSeries.ext
    intro n
    simp [PowerSeries.coeff_derivative,PowerSeries.coeff_map]
  rw [hd]
  simpa using h

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_ode {z : ℂ} (hz : z ∈ Metric.ball 0 treeRho) :
    z * ((1-rootedTreeAnalytic z)*deriv rootedTreeAnalytic z) = rootedTreeAnalytic z := by
  let f := fun z : ℂ => z*((1-rootedTreeAnalytic z)*deriv rootedTreeAnalytic z)
  have ha : AnalyticOnNhd ℂ rootedTreeAnalytic (Metric.ball 0 treeRho) :=
    fun _ hz => rootedTree_analytic hz
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 treeRho) := fun x hx =>
    analyticAt_id.mul ((analyticAt_const.sub (ha x hx)).mul ((ha x hx).deriv))
  have h0 : (0:ℂ) ∈ Metric.ball 0 treeRho := by simp [treeRho_pos]
  have ht := (ha 0 h0).contDiffAt (n:=⊤)
  have hd := ((ha 0 h0).deriv).contDiffAt (n:=⊤)
  have he : poleTaylor f = poleTaylor rootedTreeAnalytic := by
    unfold f
    rw [poleTaylor_mul (show ContDiffAt ℂ ⊤ (fun z : ℂ => z) 0 from contDiffAt_id)
        ((show ContDiffAt ℂ ⊤ (fun _ : ℂ => (1:ℂ)) 0 from contDiffAt_const).sub ht |>.mul hd),
      poleTaylor_mul ((show ContDiffAt ℂ ⊤ (fun _ : ℂ => (1:ℂ)) 0 from contDiffAt_const).sub ht) hd,
      poleTaylor_sub (show ContDiffAt ℂ ⊤ (fun _ : ℂ => (1:ℂ)) 0 from contDiffAt_const) ht,
      poleTaylor_const,treeTaylor_id,treeTaylor_deriv,rootedTreeTaylor,map_one,treeFormalODE]
  exact hf.eqOn_of_preconnected_of_eventuallyEq ha (convex_ball _ _).isPreconnected h0
    (treeTaylor_eventuallyEq (hf 0 h0) (ha 0 h0) he) hz

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
noncomputable def treeInverseMap (u : ℂ) : ℂ := u * Complex.exp (-u)

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeInverseMap_analytic (u : ℂ) : AnalyticAt ℂ treeInverseMap u := by
  unfold treeInverseMap
  fun_prop

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeInverseMap_hasDeriv (u : ℂ) :
    HasDerivAt treeInverseMap (Complex.exp (-u)*(1-u)) u := by
  unfold treeInverseMap
  have h := (hasDerivAt_id u).mul ((Complex.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg)
  convert h using 1; simp; ring

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeInverse_ode {z : ℂ} (hz : z ∈ Metric.ball 0 treeRho) :
    z * deriv (treeInverseMap ∘ rootedTreeAnalytic) z =
      treeInverseMap (rootedTreeAnalytic z) := by
  rw [((treeInverseMap_hasDeriv (rootedTreeAnalytic z)).comp z
    (rootedTree_analytic hz).differentiableAt.hasDerivAt).deriv]
  unfold treeInverseMap
  linear_combination Complex.exp (-rootedTreeAnalytic z) * rootedTree_ode hz

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeInverse_series :
    poleTaylor (treeInverseMap ∘ rootedTreeAnalytic) = PowerSeries.X := by
  let g := treeInverseMap ∘ rootedTreeAnalytic
  have h0 : (0:ℂ) ∈ Metric.ball 0 treeRho := by simp [treeRho_pos]
  have hg : AnalyticAt ℂ g 0 := (treeInverseMap_analytic _).comp (rootedTree_analytic h0)
  have he : (fun z : ℂ => z*deriv g z) =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) treeRho_pos] with z hz
    exact treeInverse_ode hz
  have h := poleTaylor_congr he
  rw [poleTaylor_mul (show ContDiffAt ℂ ⊤ (fun z : ℂ => z) 0 from contDiffAt_id)
    hg.deriv.contDiffAt,treeTaylor_id,treeTaylor_deriv] at h
  change poleTaylor g = PowerSeries.X
  apply PowerSeries.ext
  intro n
  have h1 : deriv g 0 = 1 := by
    unfold g
    rw [((treeInverseMap_hasDeriv (rootedTreeAnalytic 0)).comp 0
      (rootedTree_hasSeries.hasFPowerSeriesAt.hasDerivAt)).deriv,rootedTree_zero]
    simp [treeFMLS,treeCoeff]
  cases n with
  | zero =>
    rw [poleTaylor_coeff,PowerSeries.coeff_X]
    simp [g,treeInverseMap,rootedTree_zero]
  | succ n =>
    have hn := congrArg (PowerSeries.coeff (n+1)) h
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative] at hn
    cases n with
    | zero => simp [poleTaylor_coeff,h1,PowerSeries.coeff_X]
    | succ m =>
      have hn0 : ((m+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hm : ((m+1:ℕ):ℂ) * PowerSeries.coeff (m+1+1) (poleTaylor g) = 0 := by
        push_cast at hn ⊢
        linear_combination hn
      rw [(mul_eq_zero.mp hm).resolve_left hn0,PowerSeries.coeff_X]
      simp

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeInverse_equation_open {z : ℂ} (hz : z ∈ Metric.ball 0 treeRho) :
    treeInverseMap (rootedTreeAnalytic z) = z := by
  let g := treeInverseMap ∘ rootedTreeAnalytic
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 treeRho) :=
    fun x hx => (treeInverseMap_analytic _).comp (rootedTree_analytic hx)
  have h0 : (0:ℂ) ∈ Metric.ball 0 treeRho := by simp [treeRho_pos]
  exact hg.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_id)
    (convex_ball _ _).isPreconnected h0
    (treeTaylor_eventuallyEq (hg 0 h0) analyticAt_id (treeInverse_series.trans treeTaylor_id.symm)) hz

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeInverse_equation_closed {z : ℂ} (hz : z ∈ Metric.closedBall 0 treeRho) :
    treeInverseMap (rootedTreeAnalytic z) = z := by
  have hcl : z ∈ closure (Metric.ball (0:ℂ) treeRho) := by
    rwa [closure_ball _ treeRho_pos.ne']
  haveI : (𝓝[Metric.ball (0:ℂ) treeRho] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have ht := (rootedTree_continuous z hz).tendsto.mono_left
    (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  have hg : Tendsto (treeInverseMap ∘ rootedTreeAnalytic)
      (𝓝[Metric.ball (0:ℂ) treeRho] z) (𝓝 (treeInverseMap (rootedTreeAnalytic z))) :=
    (treeInverseMap_analytic _).continuousAt.tendsto.comp ht
  have he : (treeInverseMap ∘ rootedTreeAnalytic) =ᶠ[𝓝[Metric.ball (0:ℂ) treeRho] z] id := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact treeInverse_equation_open hx
  exact tendsto_nhds_unique hg ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' he.symm)

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_equation {z : ℂ} (hz : ‖z‖ ≤ treeRho) :
    rootedTreeAnalytic z = z * Complex.exp (rootedTreeAnalytic z) := by
  have h := treeInverse_equation_closed (z:=z) (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
  unfold treeInverseMap at h
  rw [Complex.exp_neg] at h
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp (by simpa [div_eq_mul_inv] using h)

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
noncomputable def treeReal (r : ℝ) : ℝ := (rootedTreeAnalytic (r:ℂ)).re

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_eq_sum (r : ℝ) :
    rootedTreeAnalytic (r:ℂ) = ((∑' n, treeCoeff n * r^n : ℝ):ℂ) := by
  rw [Complex.ofReal_tsum]
  simp [rootedTreeAnalytic]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_ofReal (r : ℝ) : (treeReal r : ℂ) = rootedTreeAnalytic (r:ℂ) := by
  rw [treeReal,treeReal_eq_sum,Complex.ofReal_re]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ treeReal r := by
  rw [treeReal,treeReal_eq_sum,Complex.ofReal_re]
  exact tsum_nonneg (fun n => mul_nonneg (treeCoeff_nonneg n) (pow_nonneg hr _))

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_continuous : ContinuousOn treeReal (Set.Icc 0 treeRho) := by
  unfold treeReal
  apply Complex.continuous_re.comp_continuousOn
  exact rootedTree_continuous.comp Complex.continuous_ofReal.continuousOn (fun r hr => by
    simpa [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr.1] using hr.2)

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_zero : treeReal 0 = 0 := by simp [treeReal,rootedTree_zero]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_equation {r : ℝ} (hr : r ∈ Set.Icc 0 treeRho) :
    treeReal r * Real.exp (-treeReal r) = r := by
  have h := treeInverse_equation_closed (z:=(r:ℂ)) (by
    simpa [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr.1] using hr.2)
  rw [treeInverseMap,← treeReal_ofReal,← Complex.ofReal_neg,← Complex.ofReal_exp,
    ← Complex.ofReal_mul] at h
  exact_mod_cast h

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_strictMono_inverse :
    StrictMonoOn (fun r : ℝ => r * Real.exp (-r)) (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop)
  intro r hr
  rw [interior_Icc] at hr
  have hd := (hasDerivAt_id r).mul ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg)
  change HasDerivAt (fun r : ℝ => r * Real.exp (-r)) (1 * Real.exp (-r) + r*(Real.exp (-r)*(-1))) r at hd
  rw [hd.deriv]
  nlinarith [Real.exp_pos (-r),mul_pos (sub_pos.mpr hr.2) (Real.exp_pos (-r))]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_le_one {r : ℝ} (hr : r ∈ Set.Icc 0 treeRho) : treeReal r ≤ 1 := by
  by_contra! ht
  have hc : ContinuousOn treeReal (Set.Icc 0 r) :=
    treeReal_continuous.mono (fun x hx => ⟨hx.1,hx.2.trans hr.2⟩)
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hr.1 hc
    (show (1:ℝ) ∈ Set.Icc (treeReal 0) (treeReal r) by simp [treeReal_zero,ht.le])
  have h := treeReal_equation (show s ∈ Set.Icc 0 treeRho from ⟨hs.1,hs.2.trans hr.2⟩)
  rw [hst,one_mul,← treeRho] at h
  have : s = r := le_antisymm hs.2 (h ▸ hr.2)
  rw [this] at hst
  linarith

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem treeReal_lt_one {r : ℝ} (hr : r ∈ Set.Ico 0 treeRho) : treeReal r < 1 := by
  refine lt_of_le_of_ne (treeReal_le_one ⟨hr.1,hr.2.le⟩) ?_
  intro h
  have he := treeReal_equation ⟨hr.1,hr.2.le⟩
  rw [h,one_mul,← treeRho] at he
  exact hr.2.ne he.symm

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_rho : rootedTreeAnalytic (treeRho:ℂ) = 1 := by
  have hmem : treeRho ∈ Set.Icc 0 treeRho := ⟨treeRho_pos.le,le_rfl⟩
  have h : treeReal treeRho = 1 := treeReal_strictMono_inverse.injOn
    ⟨treeReal_nonneg treeRho_pos.le,treeReal_le_one hmem⟩ (by norm_num)
    (by simpa [treeRho] using treeReal_equation hmem)
  rw [← treeReal_ofReal,h,Complex.ofReal_one]

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_strict_boundary {z : ℂ} (hz : ‖z‖ = treeRho)
    (hne : z ≠ (treeRho:ℂ)) : ‖rootedTreeAnalytic z‖ < 1 := by
  have hz0 : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; linarith [treeRho_pos]
  have hc : ‖z+z^2‖ < ‖z‖ + ‖z^2‖ := by
    refine lt_of_le_of_ne (norm_add_le _ _) ?_
    intro h
    have hh := norm_add_eq_iff_real.mp h
    rw [norm_pow,hz] at hh
    change (((treeRho^2 : ℝ):ℂ)*z) = (treeRho:ℂ)*z^2 at hh
    rw [Complex.ofReal_pow] at hh
    have h' : ((treeRho:ℂ)-z) * ((treeRho:ℂ)*z) = 0 := by
      linear_combination hh
    exact hne ((sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right
      (mul_ne_zero (by exact_mod_cast treeRho_pos.ne') hz0))).symm)
  let f : ℕ → ℂ := fun n => (treeCoeff n:ℂ)*z^n
  let g : ℕ → ℝ := fun n => treeCoeff n * treeRho^n
  have hs : Summable f := (rootedTree_summable hz.le).of_norm
  have hgs : Summable g := treeCoeff_boundary_summable
  have htail : Summable (fun n => ‖f (n+3)‖) :=
    (summable_nat_add_iff 3).mpr (rootedTree_summable hz.le)
  have hgtail : Summable (fun n => g (n+3)) := (summable_nat_add_iff 3).mpr treeCoeff_boundary_summable
  have hs0 : f 0 = 0 := by simp [f,treeCoeff]
  have hs1 : f 1 = z := by norm_num [f,treeCoeff]
  have hs2 : f 2 = z^2 := by norm_num [f,treeCoeff]
  have hg0 : g 0 = 0 := by simp [g,treeCoeff]
  have hg1 : g 1 = treeRho := by norm_num [g,treeCoeff]
  have hg2 : g 2 = treeRho^2 := by norm_num [g,treeCoeff]
  have hsum : rootedTreeAnalytic z = z+z^2 + ∑' n, f (n+3) := by
    change ∑' n, f n = _
    rw [hs.tsum_eq_zero_add,hs0,zero_add]
    have h1 : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).mpr hs
    have h2 : Summable (fun n => f (n+2)) := (summable_nat_add_iff 2).mpr hs
    rw [h1.tsum_eq_zero_add,h2.tsum_eq_zero_add]
    change f 1 + (f 2 + ∑' n, f (n+3)) = _
    rw [hs1,hs2,add_assoc]
    
  have htotal : (∑' n, g n) = 1 := by
    have h := treeReal_eq_sum treeRho
    rw [rootedTree_rho] at h
    exact_mod_cast h.symm
  have htotal' : treeRho+treeRho^2 + ∑' n, g (n+3) = 1 := by
    have h1 : Summable (fun n => g (n+1)) := (summable_nat_add_iff 1).mpr hgs
    have h2 : Summable (fun n => g (n+2)) := (summable_nat_add_iff 2).mpr hgs
    rw [hgs.tsum_eq_zero_add,hg0,zero_add,h1.tsum_eq_zero_add,h2.tsum_eq_zero_add] at htotal
    change g 1 + (g 2 + ∑' n, g (n+3)) = 1 at htotal
    rw [hg1,hg2,← add_assoc] at htotal
    exact htotal
  calc
    ‖rootedTreeAnalytic z‖ ≤ ‖z+z^2‖ + ‖∑' n, f (n+3)‖ := by rw [hsum]; exact norm_add_le _ _
    _ < treeRho+treeRho^2 + ∑' n, g (n+3) := by
      rw [norm_pow,hz] at hc
      exact add_lt_add_of_lt_of_le hc ((norm_tsum_le_tsum_norm htail).trans
        (Summable.tsum_le_tsum (fun n => rootedTree_term_bound (n+3) hz.le) htail hgtail))
    _ = 1 := htotal'

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_boundary_extension {z : ℂ} (hz : ‖z‖ = treeRho)
    (hne : z ≠ (treeRho:ℂ)) :
    ∃ g : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ g (Metric.ball z r) ∧
      Set.EqOn g rootedTreeAnalytic (Metric.ball z r ∩ Metric.closedBall 0 treeRho) := by
  have hnorm := rootedTree_strict_boundary hz hne
  have hu : deriv treeInverseMap (rootedTreeAnalytic z) ≠ 0 := by
    rw [(treeInverseMap_hasDeriv _).deriv]
    apply mul_ne_zero (Complex.exp_ne_zero _)
    intro h
    have h' := sub_eq_zero.mp h
    rw [← h',norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  let ha := treeInverseMap_analytic (rootedTreeAnalytic z)
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hu
  have hzcl : z ∈ Metric.closedBall 0 treeRho := by simp [Metric.mem_closedBall,dist_zero_right,hz]
  have he := treeInverse_equation_closed hzcl
  have hg : AnalyticAt ℂ g z := he ▸ ha.analyticAt_localInverse hu
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hu
  have hleft := (rootedTree_continuous z hzcl).tendsto.eventually hl
  have hevent : ∀ᶠ x in 𝓝[Metric.closedBall (0:ℂ) treeRho] z, g x = rootedTreeAnalytic x := by
    filter_upwards [hleft,self_mem_nhdsWithin] with x hx hxcl
    simpa only [treeInverse_equation_closed hxcl] using hx
  obtain ⟨r,hr,hra⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨s,hs,hsa⟩ := Metric.mem_nhdsWithin_iff.mp hevent
  refine ⟨g,min r s,lt_min hr hs,hra.mono (Metric.ball_subset_ball (min_le_left _ _)),?_⟩
  intro x hx
  exact hsa ⟨Metric.ball_subset_ball (min_le_right _ _) hx.1,hx.2⟩

/-- Math Workspace anchor: h-5c69c6d2749d0e83 -/
theorem rootedTree_exact_radius : treeFMLS.radius = ENNReal.ofReal treeRho := by
  apply le_antisymm ?_ rootedTree_radius_ge
  by_contra! h
  have hpos : 0 < treeFMLS.radius := (ENNReal.ofReal_pos.mpr treeRho_pos).trans h
  have hs := treeFMLS.hasFPowerSeriesOnBall hpos
  have hsum : treeFMLS.sum = rootedTreeAnalytic := by
    funext z
    simp [FormalMultilinearSeries.sum,treeFMLS,smul_eq_mul,rootedTreeAnalytic,mul_comm]
  rw [hsum] at hs
  have hrho : (treeRho:ℂ) ∈ Metric.eball 0 treeFMLS.radius := by
    rwa [Metric.mem_eball,edist_dist,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos treeRho_pos]
  have ha := hs.analyticAt_of_mem hrho
  have hfun : AnalyticAt ℂ (treeInverseMap ∘ rootedTreeAnalytic) (treeRho:ℂ) :=
    (treeInverseMap_analytic _).comp ha
  have hderiv : deriv (treeInverseMap ∘ rootedTreeAnalytic) (treeRho:ℂ) = 0 := by
    rw [((treeInverseMap_hasDeriv _).comp _ ha.differentiableAt.hasDerivAt).deriv,rootedTree_rho]
    simp
  have hderiv' : deriv (treeInverseMap ∘ rootedTreeAnalytic) (treeRho:ℂ) = 1 := by
    have hd : AnalyticOnNhd ℂ (treeInverseMap ∘ rootedTreeAnalytic)
        (Metric.eball 0 treeFMLS.radius) := fun _ hz =>
      (treeInverseMap_analytic _).comp (hs.analyticAt_of_mem hz)
    have h0 : (0:ℂ) ∈ Metric.eball 0 treeFMLS.radius := by simp [hpos]
    have he : (treeInverseMap ∘ rootedTreeAnalytic) =ᶠ[𝓝 0] id :=
      treeTaylor_eventuallyEq (hd 0 h0) analyticAt_id (treeInverse_series.trans treeTaylor_id.symm)
    have hpre : IsPreconnected (Metric.eball (0:ℂ) treeFMLS.radius) := by
      exact (convex_eball _ _).isPreconnected
    have heq := hd.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_id) hpre h0 he
    have hev : (treeInverseMap ∘ rootedTreeAnalytic) =ᶠ[𝓝 (treeRho:ℂ)] id := by
      filter_upwards [Metric.isOpen_eball.mem_nhds hrho] with z hz using heq hz
    rw [hev.deriv_eq,deriv_id]
  rw [hderiv] at hderiv'
  exact zero_ne_one hderiv'

end MathLibrary.AnalyticCombinatorics
