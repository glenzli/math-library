import MathLibrary.Probability.BranchingProcesses.ImmigrationChronologicalPGF
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- The genuine immigration mean; no second or higher moment is used. -/
noncomputable def immigration_count_mean (ι : Measure ℕ) : ℝ :=
  ∫ k : ℕ,(k:ℝ) ∂ι

theorem immigration_count_mean_nonneg (ι : Measure ℕ) : 0≤ immigration_count_mean ι :=
  integral_nonneg fun k=>Nat.cast_nonneg k

/-- First order generating-function defect as the exact integrable
geometric count, including the endpoint y=0. -/
noncomputable def immigration_defect_coefficient (ι : Measure ℕ) (y : ℝ) : ℝ :=
  ∫ k : ℕ,geom_count (1-y) k ∂ι

private theorem immigration_geom_count_bounds {s : ℝ} (hs : s∈Set.Icc 0 1) (k : ℕ) :
    0≤ geom_count s k ∧ geom_count s k≤(k:ℝ) := by
  refine ⟨Finset.sum_nonneg fun i _=>pow_nonneg hs.1 i,?_⟩
  calc
    geom_count s k≤∑ _i∈Finset.range k,(1:ℝ) :=
      Finset.sum_le_sum fun i _=>pow_le_one₀ hs.1 hs.2
    _=_:=by simp

private theorem immigration_defect_integrable (ι : Measure ℕ)
    (hi : Integrable (fun k : ℕ=>(k:ℝ)) ι) {y : ℝ} (hy : y∈Set.Icc 0 1) :
    Integrable (fun k : ℕ=>geom_count (1-y) k) ι := by
  have hs : 1-y∈Set.Icc 0 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  apply hi.mono' (measurable_of_countable _).aestronglyMeasurable
  exact ae_of_all _ fun k=>by
    rw [Real.norm_of_nonneg (immigration_geom_count_bounds hs k).1]
    exact (immigration_geom_count_bounds hs k).2

theorem immigration_defect_coefficient_bounds (ι : Measure ℕ)
    (hi : Integrable (fun k : ℕ=>(k:ℝ)) ι) {y : ℝ} (hy : y∈Set.Icc 0 1) :
    0≤ immigration_defect_coefficient ι y ∧
      immigration_defect_coefficient ι y≤ immigration_count_mean ι := by
  have hs : 1-y∈Set.Icc 0 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  exact ⟨integral_nonneg fun k=>(immigration_geom_count_bounds hs k).1,
    integral_mono (immigration_defect_integrable ι hi hy) hi
      (fun k=>(immigration_geom_count_bounds hs k).2)⟩

theorem immigration_pgf_exact_first_defect (ι : Measure ℕ) [IsProbabilityMeasure ι]
    (_hi : Integrable (fun k : ℕ=>(k:ℝ)) ι) {y : ℝ} (hy : y∈Set.Icc 0 1) :
    pgf (fun k=>ι.real {k}) (1-y)=1-y*immigration_defect_coefficient ι y := by
  let s := 1-y
  have hs : s∈Set.Icc 0 1 := ⟨by dsimp [s]; linarith [hy.2],by dsimp [s]; linarith [hy.1]⟩
  have hp : Integrable (fun k : ℕ=>s^k) ι :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun k=>by rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]; exact pow_le_one₀ hs.1 hs.2)
  have he : (fun k : ℕ=>1-s^k)=(fun k=>y*geom_count s k) := by
    funext k
    have h : geom_count s k*(1-s)=1-s^k := geom_sum_mul_neg _ _
    dsimp [s] at h ⊢
    linarith
  have hh := congrArg (fun f : ℕ→ℝ=>∫ k,f k ∂ι) he
  change (∫ k : ℕ,1-s^k ∂ι)=∫ k : ℕ,y*geom_count s k ∂ι at hh
  rw [integral_sub (integrable_const _) hp,integral_const,integral_const_mul,
    integral_countable hp] at hh
  simp only [probReal_univ,smul_eq_mul,one_mul] at hh
  change 1-pgf (fun k=>ι.real {k}) s=y*immigration_defect_coefficient ι y at hh
  change pgf (fun k=>ι.real {k}) s=_
  linarith

/-- Finite immigration mean alone gives the exact one-sided first-order
coefficient limit, by dominated convergence of the finite geometric sums. -/
theorem immigration_defect_coefficient_tendsto (ι : Measure ℕ)
    (hi : Integrable (fun k : ℕ=>(k:ℝ)) ι) :
    Tendsto (immigration_defect_coefficient ι) (𝓝[Set.Icc (0:ℝ) 1] 0)
      (𝓝 (immigration_count_mean ι)) := by
  unfold immigration_defect_coefficient immigration_count_mean
  apply tendsto_integral_filter_of_dominated_convergence (fun k : ℕ=>(k:ℝ))
  · exact Eventually.of_forall fun y=>(measurable_of_countable (fun k : ℕ=>geom_count (1-y) k)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s:=Set.Icc (0:ℝ) 1)] with y hy
    have hs : 1-y∈Set.Icc 0 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    exact ae_of_all _ fun k=>by
      rw [Real.norm_of_nonneg (immigration_geom_count_bounds hs k).1]
      exact (immigration_geom_count_bounds hs k).2
  · exact hi
  · exact ae_of_all _ fun k=>by
      have hcont : Continuous (fun y : ℝ=>geom_count (1-y) k) :=
        continuous_finset_sum _ fun i _=>(continuous_const.sub continuous_id).pow i
      have h : Tendsto (fun y=>geom_count (1-y) k) (𝓝[Set.Icc (0:ℝ) 1] 0)
          (𝓝 (geom_count (1-0) k)) := (hcont.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
      rw [show geom_count (1-0) k=(k:ℝ) by simp [geom_count]] at h
      exact h

private theorem immigration_small_log_error {r : ℝ} (hr : |r| ≤1/2) :
    |Real.log (1+r)-r| ≤2*r^2 := by
  have hlt : |-r|<1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 1
  norm_num [Finset.sum_range_one,abs_neg] at h
  rw [show -r+Real.log (1+r)=Real.log (1+r)-r by ring] at h
  have hden : 0<1-|r| := by linarith
  refine h.trans ?_
  apply (div_le_iff₀ hden).mpr
  have hsq : 0≤ r^2 := sq_nonneg _
  nlinarith [mul_nonneg hsq (show 0≤1-2*|r| by linarith)]

/-- Uniform n-scaled log PGF consistency for every w in a fixed bounded
nonnegative interval, requiring only actual finite immigration mean. -/
theorem immigration_log_uniform_first_order (ι : Measure ℕ) [IsProbabilityMeasure ι]
    (hi : Integrable (fun k : ℕ=>(k:ℝ)) ι) {C : ℝ} (hC : 0≤ C)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ w∈Set.Icc 0 C,
      0<pgf (fun k=>ι.real {k}) (1-w/(n:ℝ)) ∧
      |(n:ℝ)*Real.log (pgf (fun k=>ι.real {k}) (1-w/(n:ℝ)))+
          immigration_count_mean ι*w| ≤ ε := by
  let β := immigration_count_mean ι
  let B := immigration_defect_coefficient ι
  have hβ : 0≤β := immigration_count_mean_nonneg ι
  have hsmall : 0<ε/(2*(C+1)) := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hδclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (immigration_defect_coefficient_tendsto ι hi) (ε/(2*(C+1))) hsmall
  have hCdiv : Tendsto (fun n : ℕ=>C/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hβdiv : Tendsto (fun n : ℕ=>C*β/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have htail : Tendsto (fun n : ℕ=>2*(C*β)^2/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h1 : ∀ᶠ n : ℕ in atTop,C/(n:ℝ)<min δ 1 :=
    hCdiv.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))
  have h2 : ∀ᶠ n : ℕ in atTop,C*β/(n:ℝ)<1/2 :=
    hβdiv.eventually (gt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ n : ℕ in atTop,2*(C*β)^2/(n:ℝ)<ε/2 :=
    htail.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1,h2,h3,eventually_gt_atTop (0:ℕ)] with n hn1 hn2 hn3 hn w hw
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let y := w/(n:ℝ)
  have hy0 : 0≤ y := div_nonneg hw.1 hnR.le
  have hyC : y≤ C/(n:ℝ) := div_le_div_of_nonneg_right hw.2 hnR.le
  have hy : y∈Set.Icc 0 1 := ⟨hy0,hyC.trans ((lt_min_iff.mp hn1).2.le)⟩
  have hBC := immigration_defect_coefficient_bounds ι hi hy
  have hB : |B y-β|<ε/(2*(C+1)) := by
    have hdist : dist y 0<δ := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hy0]
      exact hyC.trans_lt (lt_min_iff.mp hn1).1
    simpa only [Real.dist_eq] using hδclose hy hdist
  let r := y*B y
  have hr : 0≤ r := mul_nonneg hy0 hBC.1
  have hrbound : r≤ C*β/(n:ℝ) := by
    calc
      _ ≤ C/(n:ℝ)*β := mul_le_mul hyC hBC.2 hBC.1 (div_nonneg hC hnR.le)
      _=_:=by ring
  have hrhalf : |(-r:ℝ)| ≤1/2 := by rw [abs_neg,abs_of_nonneg hr]; exact hrbound.trans hn2.le
  have hpgf : pgf (fun k=>ι.real {k}) (1-w/(n:ℝ))=1-r :=
    immigration_pgf_exact_first_defect ι hi hy
  refine ⟨by rw [hpgf]; linarith [hrbound.trans_lt hn2],?_⟩
  have hlog := immigration_small_log_error hrhalf
  have hlog' : |Real.log (1-r)+r| ≤2*r^2 := by simpa [sub_eq_add_neg] using hlog
  rw [hpgf]
  change |(n:ℝ)*Real.log (1-r)+β*w| ≤ε
  have hrw : (n:ℝ)*r=w*B y := by dsimp [r,y]; field_simp
  have he : (n:ℝ)*Real.log (1-r)+β*w=
      (n:ℝ)*(Real.log (1-r)+r)+w*(β-B y) := by linarith
  rw [he]
  calc
    _ ≤ |(n:ℝ)*(Real.log (1-r)+r)|+|w*(β-B y)| := abs_add_le _ _
    _ ≤ (n:ℝ)*(2*r^2)+C*|B y-β| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hnR.le,abs_of_nonneg hw.1,abs_sub_comm β (B y)]
      exact add_le_add (mul_le_mul_of_nonneg_left hlog' hnR.le)
        (mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _))
    _ ≤ 2*(C*β)^2/(n:ℝ)+C*(ε/(2*(C+1))) := by
      apply add_le_add
      · calc
          _ ≤ (n:ℝ)*(2*(C*β/(n:ℝ))^2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrbound _) (by norm_num)) hnR.le
          _=_:=by field_simp
      · exact mul_le_mul_of_nonneg_left hB.le hC
    _ ≤ ε := by
      have h : C*(ε/(2*(C+1)))≤ε/2 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (show 0<2*(C+1) by positivity)).mpr
        nlinarith
      linarith

private theorem immigration_exp_integral_scaled (a : ℝ) :
    Tendsto (fun n : ℕ=>(n:ℝ)*near_critical_exp_integral a (1/(n:ℝ))) atTop (𝓝 1) := by
  by_cases ha : a=0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
    simp [near_critical_exp_integral,ha,hnR]
  · let ν : ℕ→Measure ℕ := fun _=>Measure.dirac 0
    have h : Tendsto (fun n=> -near_critical_weight ν (-a) n 0) atTop (𝓝 a) := by
      simpa only [neg_neg] using (near_critical_weight_initial_limit ν (-a)).neg
    have h' := h.div_const a
    rw [div_self ha] at h'
    refine h'.congr fun n=>?_
    simp [near_critical_exp_integral,ha,near_critical_weight]
    ring_nf

private theorem immigration_flow_state_bound (a : ℝ) {b θ T t : ℝ}
    (hb : 0≤b) (hθ : 0≤θ) (ht : t∈Set.Icc 0 T) :
    near_critical_flow a b t θ∈Set.Icc 0 (θ*Real.exp (|a| *T)) := by
  let I := near_critical_exp_integral a t
  have hI : 0≤I := near_critical_exp_integral_nonneg a ht.1
  refine ⟨near_critical_flow_nonneg a hb ht.1 hθ,?_⟩
  unfold near_critical_flow
  calc
    _ ≤ θ*Real.exp (a*t) :=
      div_le_self (mul_nonneg hθ (Real.exp_pos _).le)
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb hI) hθ))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hθ
      calc
        a*t≤|a| *t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
        _≤_ := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)

/-- Precise uniformly scaled logarithm of each denominator ratio of the
exact near-critical flow, for bounded nonnegative states. -/
private theorem immigration_flow_log_step_uniform (a : ℝ) {b C : ℝ}
    (hb : 0≤b) (_hC : 0≤C) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ w∈Set.Icc 0 C,
      |(n:ℝ)*Real.log (1+b*near_critical_exp_integral a (1/(n:ℝ))*w)-b*w| ≤ε := by
  let I := fun n : ℕ=>near_critical_exp_integral a (1/(n:ℝ))
  have hi : Tendsto (fun n : ℕ=>(n:ℝ)*I n) atTop (𝓝 1) := immigration_exp_integral_scaled a
  have hbound : ∀ᶠ n : ℕ in atTop,(n:ℝ)*I n<2 := hi.eventually (gt_mem_nhds (by norm_num))
  have hclose : Tendsto (fun n : ℕ=>b*C*|(n:ℝ)*I n-1|) atTop (𝓝 0) := by
    simpa using ((hi.sub_const 1).abs.const_mul (b*C))
  have hclose' : ∀ᶠ n : ℕ in atTop,b*C*|(n:ℝ)*I n-1|<ε/2 :=
    hclose.eventually (gt_mem_nhds (by linarith))
  have ht : Tendsto (fun n : ℕ=>2*b*C/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have ht' : ∀ᶠ n : ℕ in atTop,2*b*C/(n:ℝ)<1/2 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  have hsq : Tendsto (fun n : ℕ=>2*(2*b*C)^2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsq' : ∀ᶠ n : ℕ in atTop,2*(2*b*C)^2/(n:ℝ)<ε/2 :=
    hsq.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hbound,hclose',ht',hsq',eventually_gt_atTop (0:ℕ)] with n hnB hnC hnT hnS hn w hw
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hI0 : 0≤I n := near_critical_exp_integral_nonneg a (div_nonneg zero_le_one hnR.le)
  have hI : I n≤2/(n:ℝ) := (le_div_iff₀ hnR).mpr (by linarith)
  let r := b*I n*w
  have hr : 0≤r := mul_nonneg (mul_nonneg hb hI0) hw.1
  have hB : r≤2*b*C/(n:ℝ) := by
    calc
      _≤b*(2/(n:ℝ))*C := mul_le_mul (mul_le_mul_of_nonneg_left hI hb) hw.2 hw.1
        (mul_nonneg hb (div_nonneg (by norm_num) hnR.le))
      _=_:=by ring
  have hrhalf : |r| ≤1/2 := by rw [abs_of_nonneg hr]; exact hB.trans hnT.le
  have hlog := immigration_small_log_error hrhalf
  change |(n:ℝ)*Real.log (1+r)-b*w| ≤ε
  rw [show (n:ℝ)*Real.log (1+r)-b*w=(n:ℝ)*(Real.log (1+r)-r)+b*w*((n:ℝ)*I n-1) by dsimp [r]; ring]
  calc
    _≤|(n:ℝ)*(Real.log (1+r)-r)|+|b*w*((n:ℝ)*I n-1)| := abs_add_le _ _
    _≤(n:ℝ)*(2*r^2)+b*C*|(n:ℝ)*I n-1| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hnR.le,abs_of_nonneg (mul_nonneg hb hw.1)]
      exact add_le_add (mul_le_mul_of_nonneg_left hlog hnR.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.2 hb) (abs_nonneg _))
    _≤_ := by
      have h : (n:ℝ)*(2*r^2)≤2*(2*b*C)^2/(n:ℝ) := by
        calc
          _≤(n:ℝ)*(2*(2*b*C/(n:ℝ))^2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hB _) (by norm_num)) hnR.le
          _=_:=by field_simp
      linarith

/-- The integrated exponential has exactly the derivative used in the
source, including zero drift. -/
private theorem immigration_exp_integral_hasDerivAt (a t : ℝ) :
    HasDerivAt (near_critical_exp_integral a) (Real.exp (a*t)) t := by
  by_cases ha : a=0
  · unfold near_critical_exp_integral
    simp only [ha,zero_mul,Real.exp_zero]
    exact hasDerivAt_id t
  · have h := (((Real.hasDerivAt_exp (a*t)).comp t ((hasDerivAt_id t).const_mul a)).sub_const 1).div_const a
    have he : (Real.exp (a*t)*a)/a=Real.exp (a*t) := mul_div_cancel_right₀ _ ha
    simp only [mul_one,he] at h
    unfold near_critical_exp_integral
    simp only [if_neg ha]
    exact h

/-- The exact time integral appearing in Theorem 15.1, obtained from
the true closed Riccati exponent. -/
theorem immigration_flow_integral (a : ℝ) {b θ t : ℝ}
    (hb : 0<b) (hθ : 0≤θ) (ht : 0≤t) :
    (∫ v in 0..t,near_critical_flow a b v θ)=
      (Real.log (1+near_critical_time_scale a b t*θ))/b := by
  let D := fun s : ℝ=>1+b*near_critical_exp_integral a s*θ
  let H := fun s : ℝ=>Real.log (D s)/b
  have hDpos {s : ℝ} (hs : 0≤s) : 0<D s := by
    have h := near_critical_exp_integral_nonneg a hs
    dsimp [D]
    positivity
  have hd (s : ℝ) (hs : s∈Set.uIcc 0 t) :
      HasDerivAt H (near_critical_flow a b s θ) s := by
    rw [Set.uIcc_of_le ht] at hs
    have hI := immigration_exp_integral_hasDerivAt a s
    have hD : HasDerivAt D (b*Real.exp (a*s)*θ) s :=
      ((hI.const_mul b).mul_const θ).const_add 1
    have h := (hD.log (hDpos hs.1).ne').div_const b
    convert h using 1
    change θ*Real.exp (a*s)/D s=(b*Real.exp (a*s)*θ/D s)/b
    field_simp [hb.ne',(hDpos hs.1).ne']
  have hcont : ContinuousOn (fun s=>near_critical_flow a b s θ) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact (near_critical_flow_continuousAt_time a hb.le hs.1 hθ).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp [H,D,near_critical_time_scale,near_critical_exp_integral_zero]

/-- Exact telescoping logarithm of the Riccati denominators. This gives
the same integral of the exponent as the source's ODE calculation,
but avoids replacing a true finite-age sum by an assumed integral. -/
theorem immigration_flow_log_telescopes (a : ℝ) {b θ : ℝ}
    (hb : 0≤b) (hθ : 0≤θ) (n k : ℕ) :
    (∑ j∈Finset.range k,Real.log (1+b*near_critical_exp_integral a (1/(n:ℝ))*
      near_critical_flow a b ((j:ℝ)/(n:ℝ)) θ))=
      Real.log (1+near_critical_time_scale a b ((k:ℝ)/(n:ℝ))*θ) := by
  let I := near_critical_exp_integral a
  let D := fun j : ℕ=>1+b*I ((j:ℝ)/(n:ℝ))*θ
  have hD (j : ℕ) : 0<D j := by
    have h := near_critical_exp_integral_nonneg a (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg n))
    dsimp [D,I]
    positivity
  have hratio (j : ℕ) : 1+b*I (1/(n:ℝ))*near_critical_flow a b ((j:ℝ)/(n:ℝ)) θ=D (j+1)/D j := by
    have hD' : D (j+1)=D j+b*I (1/(n:ℝ))*θ*Real.exp (a*((j:ℝ)/(n:ℝ))) := by
      dsimp [D,I]
      rw [Nat.cast_succ,add_div,near_critical_exp_integral_add]
      ring
    change 1+b*I (1/(n:ℝ))*(θ*Real.exp (a*((j:ℝ)/(n:ℝ)))/D j)=_
    rw [hD']
    field_simp [(hD j).ne']
  change (∑ j∈Finset.range k,Real.log (1+b*I (1/(n:ℝ))*
      near_critical_flow a b ((j:ℝ)/(n:ℝ)) θ))=Real.log (D k)
  induction k with
  | zero => simp [D,I,near_critical_exp_integral_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,hratio,Real.log_div (hD _).ne' (hD _).ne']
    ring

/-- The exact actual immigrant age product converges on the fixed time
scale, after controlling every term uniformly with only a finite mean. -/
theorem immigration_age_product_tendsto (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    {a b θ t K : ℝ} (hb : 0<b) (hθ : 0≤θ) (ht : 0≤t) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (m : ℕ→ℕ)
    (hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n=>∏ j∈Finset.range (m n),pgf (fun k=>ι.real {k})
      ((pgf (fun k=>(ν n).real {k}))^[j] (Real.exp (-θ/(n:ℝ))))) atTop
      (𝓝 ((1+near_critical_time_scale a b t*θ)^(-immigration_count_mean ι/b))) := by
  let β := immigration_count_mean ι
  let c := β/b
  let T := t+1
  let W := fun n j=>near_critical_weight ν θ n j
  let U := fun (n j : ℕ)=>near_critical_flow a b ((j:ℝ)/(n:ℝ)) θ
  let A := fun (n j : ℕ)=>pgf (fun k=>ι.real {k})
      ((pgf (fun k=>(ν n).real {k}))^[j] (Real.exp (-θ/(n:ℝ))))
  let L := fun n j=>Real.log (A n j)
  let Q := fun (n j : ℕ)=>Real.log (1+b*near_critical_exp_integral a (1/(n:ℝ))*U n j)
  let D := fun s : ℝ=>1+near_critical_time_scale a b s*θ
  have hβ : 0≤β := immigration_count_mean_nonneg _
  have hc : 0≤c := div_nonneg hβ hb.le
  have hT : 0≤T := by dsimp [T]; linarith
  obtain ⟨C,hC,hWbound⟩ := near_critical_weight_uniform_bound ν hi hθ hT hma
  obtain ⟨R,hR,hRlim,hWU⟩ := near_critical_uniform_flow_error ν hi hb.le hθ hT hK0 hma hqb hK
  let C' := θ*Real.exp (|a| *T)
  have hC' : 0≤C' := mul_nonneg hθ (Real.exp_pos _).le
  have hmt : ∀ᶠ n : ℕ in atTop,((m n:ℝ)/(n:ℝ))<T :=
    hm.eventually (gt_mem_nhds (by dsimp [T]; linarith))
  have hmbound : ∀ᶠ n : ℕ in atTop,(m n:ℝ)≤(n:ℝ)*T := by
    filter_upwards [hmt,eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
    exact (div_lt_iff₀ hnR).mp hn |>.le.trans_eq (by ring)
  have hAeq (n j : ℕ) (hn : 0<n) :
      A n j=pgf (fun k=>ι.real {k}) (1-W n j/(n:ℝ)) := by
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    dsimp [A,W,near_critical_weight]
    congr 1
    field_simp
    ring
  have hpos : ∀ᶠ n : ℕ in atTop,∀ j∈Finset.range (m n),0<A n j := by
    have hl := immigration_log_uniform_first_order ι hι hC (ε:=1) one_pos
    filter_upwards [hl,hWbound,hmbound,eventually_gt_atTop (0:ℕ)] with n hnL hnW hnM hn0 j hj
    have hjT : (j:ℝ)≤(n:ℝ)*T := by
      exact (show (j:ℝ)≤(m n:ℝ) by exact_mod_cast (Finset.mem_range.mp hj).le).trans hnM
    rw [hAeq n j hn0]
    exact (hnL (W n j) ⟨(near_critical_weight_value_bounds ν hθ n j).1,hnW j hjT⟩).1
  have hsumzero : Tendsto (fun n=>(∑ j∈Finset.range (m n),L n j)+
      c*Real.log (D ((m n:ℝ)/(n:ℝ)))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε/(T+1)
    have hδ : 0<δ := div_pos hε (by linarith)
    have hδ1 : 0<δ/3 := by linarith
    have hδ2 : 0<δ/(3*(c+1)) := div_pos hδ (by positivity)
    have hl := immigration_log_uniform_first_order ι hι hC hδ1
    have hq := immigration_flow_log_step_uniform a hb.le hC' hδ2
    have hR' : Tendsto (fun n=>β*R n) atTop (𝓝 0) := by simpa using hRlim.const_mul β
    have hRsmall : ∀ᶠ n : ℕ in atTop,β*R n<δ/3 := hR'.eventually (gt_mem_nhds hδ1)
    filter_upwards [hl,hq,hWbound,hWU,hRsmall,hmbound,eventually_gt_atTop (0:ℕ)] with
      n hnL hnQ hnW hnWU hnRsmall hnM hn0
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
    have hcB : c*b=β := by dsimp [c]; field_simp
    have hsmallc : c*(δ/(3*(c+1)))≤δ/3 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0<3*(c+1) by positivity)).mpr
      nlinarith
    have hstep (j : ℕ) (hj : j∈Finset.range (m n)) : |L n j+c*Q n j| ≤δ/(n:ℝ) := by
      have hjT : (j:ℝ)≤(n:ℝ)*T :=
        (show (j:ℝ)≤(m n:ℝ) by exact_mod_cast (Finset.mem_range.mp hj).le).trans hnM
      have hW : W n j∈Set.Icc 0 C :=
        ⟨(near_critical_weight_value_bounds ν hθ n j).1,hnW j hjT⟩
      have hU : U n j∈Set.Icc 0 C' :=
        immigration_flow_state_bound a hb.le hθ
          ⟨div_nonneg (Nat.cast_nonneg _) hnR.le,(div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hjT)⟩
      have hL : |(n:ℝ)*L n j+β*W n j| ≤δ/3 := by
        dsimp [L]
        rw [hAeq n j hn0]
        exact (hnL (W n j) hW).2
      have hQ : |(n:ℝ)*Q n j-b*U n j| ≤δ/(3*(c+1)) := hnQ _ hU
      have hWU' : |U n j-W n j| ≤R n := by rw [abs_sub_comm]; exact hnWU j hjT
      apply (le_div_iff₀ hnR).mpr
      rw [mul_comm,← abs_of_nonneg hnR.le,← abs_mul,
        show (n:ℝ)*(L n j+c*Q n j)=
          ((n:ℝ)*L n j+β*W n j)+c*((n:ℝ)*Q n j-b*U n j)+β*(U n j-W n j) by
          rw [mul_sub,← mul_assoc c b,hcB]; ring]
      calc
        _≤|(n:ℝ)*L n j+β*W n j|+|c*((n:ℝ)*Q n j-b*U n j)|+|β*(U n j-W n j)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _≤δ/3+c*(δ/(3*(c+1)))+β*R n := by
          rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hβ]
          exact add_le_add (add_le_add hL (mul_le_mul_of_nonneg_left hQ hc))
            (mul_le_mul_of_nonneg_left hWU' hβ)
        _≤_ := by linarith
    have htel : (∑ j∈Finset.range (m n),Q n j)=Real.log (D ((m n:ℝ)/(n:ℝ))) :=
      immigration_flow_log_telescopes a hb.le hθ n (m n)
    rw [Real.dist_eq,sub_zero,← htel,Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _≤∑ j∈Finset.range (m n),|L n j+c*Q n j| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _j∈Finset.range (m n),δ/(n:ℝ) :=
        Finset.sum_le_sum hstep
      _=(m n:ℝ)*(δ/(n:ℝ)) := by simp
      _≤T*δ := by
        have hh : (m n:ℝ)/(n:ℝ)≤T := (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hnM)
        convert mul_le_mul_of_nonneg_right hh hδ.le using 1; ring
      _<ε := by
        dsimp [δ]
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (show 0<T+1 by linarith)).mpr
        nlinarith
  have hDpos : 0<D t := by
    have hI := near_critical_exp_integral_nonneg a ht
    dsimp [D,near_critical_time_scale]
    positivity
  have hDcont : Continuous D := by
    exact continuous_const.add ((continuous_const.mul (continuous_near_critical_exp_integral a)).mul continuous_const)
  have hDlim : Tendsto (fun n=>Real.log (D ((m n:ℝ)/(n:ℝ)))) atTop (𝓝 (Real.log (D t))) :=
    ((Real.continuousAt_log hDpos.ne').comp hDcont.continuousAt).tendsto.comp hm
  have hsum : Tendsto (fun n=>∑ j∈Finset.range (m n),L n j) atTop
      (𝓝 (-c*Real.log (D t))) := by
    have hh := hsumzero.sub (hDlim.const_mul c)
    convert hh using 1 <;> simp [neg_mul] 
  have h := (Real.continuous_exp.tendsto _).comp hsum
  have hlim : Real.exp (-c*Real.log (D t))=(D t)^(-β/b) := by
    rw [Real.rpow_def_of_pos hDpos]
    congr 1
    dsimp [c]
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [hpos] with n hn
  have he : (∑ j∈Finset.range (m n),L n j)=Real.log (∏ j∈Finset.range (m n),A n j) := by
    symm
    exact Real.log_prod fun j hj=>(hn j hj).ne'
  change Real.exp (∑ j∈Finset.range (m n),L n j)=∏ j∈Finset.range (m n),A n j
  rw [he,Real.exp_log (Finset.prod_pos hn)]

/-- The ordinary full-shape Gamma law in Mathlib has the actual
Laplace transform of shape α and rate r. This follows from its genuine
probability density via an exact exponential tilt. -/
theorem immigration_gamma_real_laplace (α r : ℝ) (hα : 0<α) (hr : 0<r)
    {ell : ℝ} (hell : 0≤ell) :
    (∫ x,Real.exp (-ell*x) ∂gammaMeasure α r)=(r/(r+ell))^α := by
  have hr' : 0<r+ell := add_pos_of_pos_of_nonneg hr hell
  have hI : (∫ x : ℝ,gammaPDFReal α (r+ell) x)=1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (gammaPDFReal_nonneg hα hr')) (measurable_gammaPDFReal _ _).aestronglyMeasurable]
    change (∫⁻ x : ℝ,gammaPDF α (r+ell) x).toReal=1
    rw [lintegral_gammaPDF_eq_one hα hr',ENNReal.toReal_one]
  unfold gammaMeasure
  have hme : Measurable (gammaPDF α r) := (measurable_gammaPDFReal α r).ennreal_ofReal
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ),gammaPDF α r x<∞ := ae_of_all _ fun _=>ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hme hfin]
  have he : (fun x : ℝ=>(gammaPDF α r x).toReal • Real.exp (-ell*x)) =
      (fun x=>(r/(r+ell))^α*gammaPDFReal α (r+ell) x) := by
    funext x
    rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα hr x),smul_eq_mul]
    by_cases hx : 0≤x
    · simp only [gammaPDFReal,if_pos hx]
      have hpow : (r/(r+ell))^α=(r^α)/((r+ell)^α) := Real.div_rpow hr.le hr'.le α
      rw [hpow,mul_assoc (r^α/Real.Gamma α*x^(α-1)),← Real.exp_add]
      have he : -(r*x)+(-ell*x)= -((r+ell)*x) := by ring
      rw [he]
      have hne : (r+ell)^α≠0 := (Real.rpow_pos_of_pos hr' _).ne'
      field_simp
    · simp [gammaPDFReal,hx]
  rw [he,integral_const_mul,hI,mul_one]

/-- Nonnegative Gamma measure, faithfully pushed forward from the actual
positive real density without losing any negative-mass contribution. -/
noncomputable def immigration_nn_gamma (α r : ℝ) : Measure ℝ≥0 :=
  (gammaMeasure α r).map Real.toNNReal

theorem immigration_nn_gamma_probability (α r : ℝ) (hα : 0<α) (hr : 0<r) :
    IsProbabilityMeasure (immigration_nn_gamma α r) := by
  letI := isProbabilityMeasure_gammaMeasure hα hr
  exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable

theorem immigration_nn_gamma_laplace (α r : ℝ) (hα : 0<α) (hr : 0<r) (ell : ℝ≥0) :
    (∫ y,nn_laplace_test ell y ∂immigration_nn_gamma α r)=(r/(r+(ell:ℝ)))^α := by
  letI := isProbabilityMeasure_gammaMeasure hα hr
  rw [immigration_nn_gamma,integral_map measurable_real_toNNReal.aemeasurable
    (continuous_nn_laplace_test ell).aestronglyMeasurable]
  have hpositive : ∀ᵐ x ∂gammaMeasure α r,0≤x := by
    rw [ae_iff]
    change gammaMeasure α r {x | ¬0≤x}=0
    rw [show {x : ℝ | ¬0≤x}=Set.Iio 0 by ext x; simp,
      gammaMeasure,withDensity_apply _ measurableSet_Iio,lintegral_gammaPDF_of_nonpos le_rfl]
  calc
    _=∫ x,Real.exp (-(ell:ℝ)*x) ∂gammaMeasure α r := by
      apply integral_congr_ae
      filter_upwards [hpositive] with x hx
      simp [nn_laplace_test,Real.coe_toNNReal _ hx]
    _=_:=immigration_gamma_real_laplace α r hα hr ell.2

/-- Actual source shape-scale Gamma density equality, at every positive
argument, with rate taken as the reciprocal of the scale. -/
theorem immigration_gamma_scale_density (α c x : ℝ) (hα : 0<α) (hc : 0<c) (hx : 0<x) :
    gammaPDFReal α (1/c) x=x^(α-1)*Real.exp (-x/c)/(Real.Gamma α*c^α) := by
  simp only [gammaPDFReal,if_pos hx.le]
  rw [Real.div_rpow zero_le_one hc.le,Real.one_rpow,show -(1/c*x)=-x/c by ring]
  have hc' : c^α≠0 := (Real.rpow_pos_of_pos hc _).ne'
  have hG : Real.Gamma α≠0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp

/-- Actual limit of the immigrant contribution, with the correct point
mass at zero when time or the immigration mean is zero. -/
noncomputable def immigration_gamma_component (a b β : ℝ) (hb : 0<b) (hβ : 0≤β)
    (t : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  if h : β=0 ∨ t=0 then ⟨Measure.dirac 0,inferInstance⟩ else
    let α := β/b
    let r := 1/near_critical_time_scale a b t
    ⟨immigration_nn_gamma α r,immigration_nn_gamma_probability α r
      (div_pos (lt_of_le_of_ne hβ (fun he=>h (Or.inl he.symm))) hb)
      (one_div_pos.mpr (near_critical_time_scale_pos a hb
        (by exact_mod_cast pos_iff_ne_zero.mpr (fun ht=>h (Or.inr ht)))))⟩

theorem immigration_gamma_component_laplace (a b β : ℝ) (hb : 0<b) (hβ : 0≤β)
    (t ell : ℝ≥0) :
    (∫ y,nn_laplace_test ell y ∂(immigration_gamma_component a b β hb hβ t:Measure ℝ≥0))=
      (1+near_critical_time_scale a b t*(ell:ℝ))^(-β/b) := by
  by_cases h : β=0∨t=0
  · rw [immigration_gamma_component,dif_pos h]
    change (∫ y,nn_laplace_test ell y ∂Measure.dirac (0:ℝ≥0))=_
    rw [integral_dirac]
    rcases h with hb0|ht0
    · simp [nn_laplace_test,hb0]
    · simp [nn_laplace_test,ht0,near_critical_time_scale,near_critical_exp_integral_zero]
  · have ht : 0<t := pos_iff_ne_zero.mpr (fun ht=>h (Or.inr ht))
    have hβ' : 0<β := lt_of_le_of_ne hβ (fun he=>h (Or.inl he.symm))
    let c := near_critical_time_scale a b t
    have hc : 0<c := near_critical_time_scale_pos a hb (by exact_mod_cast ht)
    have hr : 0<1/c := one_div_pos.mpr hc
    rw [immigration_gamma_component,dif_neg h]
    change (∫ y,nn_laplace_test ell y ∂immigration_nn_gamma (β/b) (1/c))=
      (1+c*(ell:ℝ))^(-β/b)
    rw [immigration_nn_gamma_laplace _ _ (div_pos hβ' hb) hr]
    have hden : 0<1+c*(ell:ℝ) := by positivity
    have hrl : 0<1/c+(ell:ℝ) := add_pos_of_pos_of_nonneg hr ell.2
    have he : (1/c)/(1/c+(ell:ℝ))=1/(1+c*(ell:ℝ)) := by field_simp [hc.ne',hden.ne',hrl.ne']
    rw [he,Real.div_rpow zero_le_one hden.le,Real.one_rpow,one_div,← Real.rpow_neg hden.le,neg_div]

theorem immigration_gamma_component_zero_mean (a b : ℝ) (hb : 0<b) (h0 : 0≤(0:ℝ))
    (t : ℝ≥0) :
    (immigration_gamma_component a b 0 hb h0 t:Measure ℝ≥0)=Measure.dirac 0 := by
  simp [immigration_gamma_component]

theorem immigration_gamma_component_zero_time (a b β : ℝ) (hb : 0<b) (hβ : 0≤β) :
    (immigration_gamma_component a b β hb hβ 0:Measure ℝ≥0)=Measure.dirac 0 := by
  simp [immigration_gamma_component]

theorem immigration_gamma_component_positive_time_mean (a b β : ℝ) (hb : 0<b) (hβ : 0<β)
    {t : ℝ≥0} (ht : 0<t) :
    (immigration_gamma_component a b β hb hβ.le t:Measure ℝ≥0)=
      immigration_nn_gamma (β/b) (1/near_critical_time_scale a b t) := by
  simp [immigration_gamma_component,hβ.ne',ht.ne']

/-- Independent sum of the true prior-generation limit and the
true Gamma immigrant limit, on their actual product probability space. -/
noncomputable def immigration_fixed_time_limit_law (a b β : ℝ) (hb : 0<b)
    (hβ : 0≤β) (t x : ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨((near_critical_limit_law a b hb t x:Measure ℝ≥0).prod
    (immigration_gamma_component a b β hb hβ t:Measure ℝ≥0)).map
      (fun z : ℝ≥0×ℝ≥0=>z.1+z.2),
    Measure.isProbabilityMeasure_map (measurable_fst.add measurable_snd).aemeasurable⟩

theorem immigration_fixed_time_limit_law_zero_time (a b β : ℝ) (hb : 0<b) (hβ : 0≤β)
    (x : ℝ≥0) :
    (immigration_fixed_time_limit_law a b β hb hβ 0 x:Measure ℝ≥0)=Measure.dirac x := by
  change ((near_critical_limit_law a b hb 0 x:Measure ℝ≥0).prod
    (immigration_gamma_component a b β hb hβ 0:Measure ℝ≥0)).map
      (fun z : ℝ≥0×ℝ≥0=>z.1+z.2)=_
  rw [near_critical_limit_law_zero_time,immigration_gamma_component_zero_time,
    Measure.dirac_prod_dirac,Measure.map_dirac' (measurable_fst.add measurable_snd)]
  simp

theorem immigration_fixed_time_limit_law_laplace (a b β : ℝ) (hb : 0<b)
    (hβ : 0≤β) (t x ell : ℝ≥0) :
    (∫ y,nn_laplace_test ell y ∂(immigration_fixed_time_limit_law a b β hb hβ t x:Measure ℝ≥0))=
      Real.exp (-(x:ℝ)*near_critical_flow a b t (ell:ℝ))*
      (1+near_critical_time_scale a b t*(ell:ℝ))^(-β/b) := by
  change (∫ y,nn_laplace_test ell y ∂((near_critical_limit_law a b hb t x:Measure ℝ≥0).prod
    (immigration_gamma_component a b β hb hβ t:Measure ℝ≥0)).map (fun z : ℝ≥0×ℝ≥0=>z.1+z.2))=_
  rw [integral_map (measurable_fst.add measurable_snd).aemeasurable
    (continuous_nn_laplace_test ell).aestronglyMeasurable]
  have he (z : ℝ≥0×ℝ≥0) : nn_laplace_test ell (z.1+z.2)=
      nn_laplace_test ell z.1*nn_laplace_test ell z.2 := by
    unfold nn_laplace_test
    push_cast
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_prod_mul,near_critical_limit_law_laplace,immigration_gamma_component_laplace]

/-- Complete Laplace limit for the actual chronological immigration
population, including its original independent-ancestor contribution. -/
theorem immigration_fixed_time_laplace_limit (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    {a b K : ℝ} (hb : 0<b) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (z m : ℕ→ℕ) (x t ell : ℝ≥0)
    (hz : Tendsto (fun n : ℕ=>(z n:ℝ)/(n:ℝ)) atTop (𝓝 (x:ℝ)))
    (hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n=>∫ y,nn_laplace_test ell y
      ∂(immigration_scaled_law (ν n) ι (z n) (m n) n:Measure ℝ≥0)) atTop
      (𝓝 (Real.exp (-(x:ℝ)*near_critical_flow a b t (ell:ℝ))*
        (1+near_critical_time_scale a b t*(ell:ℝ))^(-immigration_count_mean ι/b))) := by
  let f := fun n : ℕ=>((pgf (fun k=>(ν n).real {k}))^[m n]
    (Real.exp (-(ell:ℝ)/(n:ℝ))))^(z n)
  have hroot : Tendsto f atTop (𝓝 (Real.exp (-(x:ℝ)*near_critical_flow a b t (ell:ℝ)))) := by
    have h := near_critical_forest_laplace_limit ν hi hb.le t.2 hK0 hma hqb hK z m x ell hz hm
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [near_critical_forest_laplace ν (z n) (m n) hn ell]
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    dsimp [f,near_critical_weight]
    congr 1
    field_simp
    ring
  have hage := immigration_age_product_tendsto ν ι hi hι hb ell.2 t.2 hK0 hma hqb hK m hm
  refine (hroot.mul hage).congr fun n=>?_
  exact (immigration_scaled_laplace (ν n) ι (z n) (m n) n ell).symm

/-- Actual probability-measure weak convergence of the immigrating
families to the independent compound-Poisson/Gamma sum. -/
theorem immigration_fixed_time_weak_limit (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    {a b K : ℝ} (hb : 0<b) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (z m : ℕ→ℕ) (x t : ℝ≥0)
    (hz : Tendsto (fun n : ℕ=>(z n:ℝ)/(n:ℝ)) atTop (𝓝 (x:ℝ)))
    (hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n=>immigration_scaled_law (ν n) ι (z n) (m n) n) atTop
      (𝓝 (immigration_fixed_time_limit_law a b (immigration_count_mean ι) hb
        (immigration_count_mean_nonneg ι) t x)) := by
  apply nn_probability_tendsto_of_laplace
  intro j
  rw [immigration_fixed_time_limit_law_laplace]
  exact immigration_fixed_time_laplace_limit ν ι hi hι hb hK0 hma hqb hK z m x t (j:ℝ≥0) hz hm

/-- Complete Theorem 15.1, including exact floor(nt), θ=0, t=0 and
zero immigration mean. No immigration variance assumption. -/
theorem near_critical_immigration_gamma_limit (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    {a b K : ℝ} (hb : 0<b) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (z : ℕ→ℕ) (x t : ℝ≥0)
    (hz : Tendsto (fun n : ℕ=>(z n:ℝ)/(n:ℝ)) atTop (𝓝 (x:ℝ))) :
    (∀ ell : ℝ≥0,Tendsto (fun n=>∫ y,nn_laplace_test ell y
      ∂(immigration_scaled_law (ν n) ι (z n) ⌊(n:ℝ)*t⌋₊ n:Measure ℝ≥0)) atTop
      (𝓝 (Real.exp (-(x:ℝ)*near_critical_flow a b t (ell:ℝ))*
        (1+near_critical_time_scale a b t*(ell:ℝ))^(-immigration_count_mean ι/b)))) ∧
    Tendsto (fun n=>immigration_scaled_law (ν n) ι (z n) ⌊(n:ℝ)*t⌋₊ n) atTop
      (𝓝 (immigration_fixed_time_limit_law a b (immigration_count_mean ι) hb
        (immigration_count_mean_nonneg ι) t x)) := by
  let m := fun n : ℕ=>⌊(n:ℝ)*t⌋₊
  have hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 (t:ℝ)) := by
    have h := (tendsto_nat_floor_mul_div_atTop t.2).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact h.congr fun n=>by simp [m,Function.comp_apply,mul_comm]
  exact ⟨fun ell=>immigration_fixed_time_laplace_limit ν ι hi hι hb hK0 hma hqb hK z m x t ell hz hm,
    immigration_fixed_time_weak_limit ν ι hi hι hb hK0 hma hqb hK z m x t hz hm⟩

end MathLibrary.Probability.BranchingProcesses
