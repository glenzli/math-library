import MathLibrary.ComplexAnalysis.WeierstrassZeroConstruction
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators Classical

noncomputable section

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
def sqrtGenusZero (n : ℕ) : ℂ := (Real.sqrt ((n:ℝ)+1):ℂ)

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
def sqrtGenusTwoDeviation (n : ℕ) (z : ℂ) : ℂ :=
  weierstrassElementaryFactor 2 (z/sqrtGenusZero n)-1

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
def sqrtGenusTwoProduct (z : ℂ) : ℂ := normalProductLimit sqrtGenusTwoDeviation z

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
def sqrtGenusOnePartial (N : ℕ) (z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, weierstrassElementaryFactor 1 (z/sqrtGenusZero n)

private theorem sqrtGenusZero_ne (n : ℕ) : sqrtGenusZero n≠0 := by
  unfold sqrtGenusZero
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

private theorem sqrtGenusZero_norm (n : ℕ) : ‖sqrtGenusZero n‖=Real.sqrt ((n:ℝ)+1) := by
  simp [sqrtGenusZero,Complex.norm_real,Real.sqrt_nonneg]

private theorem sqrtGenusZero_inj : Function.Injective sqrtGenusZero := by
  intro n k h
  have hr : Real.sqrt ((n:ℝ)+1)=Real.sqrt ((k:ℝ)+1) := Complex.ofReal_injective h
  have hs := congrArg (fun x : ℝ => x^2) hr
  change (Real.sqrt ((n:ℝ)+1))^2 = (Real.sqrt ((k:ℝ)+1))^2 at hs
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hs
  exact_mod_cast (add_right_cancel hs : (n:ℝ)=(k:ℝ))

private theorem sqrtGenusZero_norm_tendsto : Tendsto (fun n => ‖sqrtGenusZero n‖) atTop atTop := by
  simp_rw [sqrtGenusZero_norm]
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  exact Real.tendsto_sqrt_atTop.comp h

private theorem sqrtTwo_dev_entire (n : ℕ) : Differentiable ℂ (sqrtGenusTwoDeviation n) := by
  unfold sqrtGenusTwoDeviation
  exact ((weierstrassElementaryFactor_entire 2).comp (differentiable_id.div_const _)).sub_const 1

private theorem sqrt_rpow_three_half (x : ℝ) (hx : 0≤x) : (Real.sqrt x)^3=x^(3/2:ℝ) := by
  calc
    _ = (Real.sqrt x)^(3:ℝ) := (Real.rpow_natCast _ 3).symm
    _ = _ := (Real.rpow_div_two_eq_sqrt (x:=x) 3 hx).symm

private theorem sqrtTwo_normal : NormallySummableDeviation univ sqrtGenusTwoDeviation := by
  intro K hK hn hKU
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
  let R := ‖x‖ + 1
  have hR : 0<R := by dsimp [R]; positivity
  have hbound : ∀ z∈K, ‖z‖≤R := fun z hz => (hmax hz).trans (by dsimp [R]; linarith)
  have hs : Summable (fun n : ℕ => 1/(((n:ℝ)+1)^(3/2:ℝ))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2))
  apply (hs.mul_left ((2*Real.exp 1)/3*R^3)).of_norm_bounded_eventually_nat
  filter_upwards [sqrtGenusZero_norm_tendsto.eventually (eventually_ge_atTop (2*R))] with n hN
  have hb : ∀ z∈K, ‖z/sqrtGenusZero n‖≤1/2 := by
    intro z hz
    rw [norm_div,div_le_iff₀ (by linarith)]
    linarith [hbound z hz]
  have hcont : ContinuousOn (fun z => ‖sqrtGenusTwoDeviation n z‖) K :=
    (sqrtTwo_dev_entire n).continuous.continuousOn.norm
  have hn0 : 0≤compactDeviationSup sqrtGenusTwoDeviation K n :=
    (norm_nonneg _).trans (le_csSup (hK.bddAbove_image hcont) (mem_image_of_mem _ hx))
  rw [Real.norm_eq_abs,abs_of_nonneg hn0,compactDeviationSup,mul_one_div]
  apply csSup_le (hn.image _)
  rintro _ ⟨z,hz,rfl⟩
  have hrem := weierstrassElementaryFactor_remainder_bound (p:=2) (hb z hz)
  change ‖weierstrassElementaryFactor 2 (z/sqrtGenusZero n)-1‖ ≤ _
  apply hrem.trans
  rw [norm_div,div_pow,sqrtGenusZero_norm,sqrt_rpow_three_half _ (by positivity)]
  norm_num
  have hpow := pow_le_pow_left₀ (norm_nonneg z) (hbound z hz) 3
  calc
    _ ≤ (2*Real.exp 1/3)*(R^3/(((n:ℝ)+1)^(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = _ := by ring

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
theorem sqrtGenusTwo_converges :
    TendstoLocallyUniformlyOn (fun N z => ∏ n ∈ Finset.range N,
      weierstrassElementaryFactor 2 (z/sqrtGenusZero n)) sqrtGenusTwoProduct atTop univ ∧
    Differentiable ℂ sqrtGenusTwoProduct := by
  have he : normalProductPartial sqrtGenusTwoDeviation = (fun N z => ∏ n ∈ Finset.range N,
      weierstrassElementaryFactor 2 (z/sqrtGenusZero n)) := by
    funext N z
    simp [normalProductPartial,sqrtGenusTwoDeviation]
  rw [← he]
  exact ⟨normalProduct_locally_uniform isOpen_univ (fun n => (sqrtTwo_dev_entire n).differentiableOn) sqrtTwo_normal,
    differentiableOn_univ.mp (normalProduct_holomorphic isOpen_univ (fun n => (sqrtTwo_dev_entire n).differentiableOn) sqrtTwo_normal)⟩

private theorem sqrtTwo_factor_zero (n : ℕ) (z : ℂ) :
    1+sqrtGenusTwoDeviation n z=0 ↔ z=sqrtGenusZero n := by
  rw [show 1+sqrtGenusTwoDeviation n z=weierstrassElementaryFactor 2 (z/sqrtGenusZero n) by
    simp [sqrtGenusTwoDeviation]]
  rw [weierstrassElementaryFactor_zero_iff,div_eq_iff (sqrtGenusZero_ne n),one_mul]

private theorem sqrtTwo_factor_order (n : ℕ) (z : ℂ) :
    analyticOrderAt (fun w => 1+sqrtGenusTwoDeviation n w) z = if z=sqrtGenusZero n then 1 else 0 := by
  have hEq : (fun w => 1+sqrtGenusTwoDeviation n w) = (weierstrassElementaryFactor 2) ∘ (fun w => w/sqrtGenusZero n) := by
    funext w; simp [sqrtGenusTwoDeviation]
  rw [hEq]
  have hg : Differentiable ℂ (fun w : ℂ => w/sqrtGenusZero n) := differentiable_id.div_const _
  have he := (hg.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hd : deriv (fun w : ℂ => w/sqrtGenusZero n) z≠0 := by simp [deriv_div_const,sqrtGenusZero_ne n]
  rw [analyticOrderAt_comp_of_deriv_ne_zero he hd]
  by_cases h : z=sqrtGenusZero n
  · subst z; simp [sqrtGenusZero_ne n,weierstrassElementaryFactor_simple_zero]
  · have hn : z/sqrtGenusZero n≠1 := by
      intro h'; exact h ((div_eq_iff (sqrtGenusZero_ne n)).mp h' |>.trans (one_mul _))
    have hA : AnalyticAt ℂ (weierstrassElementaryFactor 2) (z/sqrtGenusZero n) :=
      ((weierstrassElementaryFactor_entire 2).differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
    rw [if_neg h,hA.analyticOrderAt_eq_zero.mpr (fun hz => hn ((weierstrassElementaryFactor_zero_iff 2 _).mp hz))]

private theorem sqrtTwo_factor_nontriv (n : ℕ) : ¬ EqOn (fun z => 1+sqrtGenusTwoDeviation n z) 0 univ := by
  intro h
  have he := h (mem_univ (0:ℂ))
  simp [sqrtGenusTwoDeviation,weierstrassElementaryFactor,weierstrassElementaryExponent] at he

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
theorem sqrtGenusTwo_order (z : ℂ) :
    analyticOrderAt sqrtGenusTwoProduct z = if ∃ n, z=sqrtGenusZero n then 1 else 0 := by
  obtain ⟨N,hN,ho,_,_⟩ := normalProduct_zero_orders isOpen_univ isConnected_univ
    (fun n => (sqrtTwo_dev_entire n).differentiableOn) sqrtTwo_factor_nontriv sqrtTwo_normal (mem_univ z)
  change analyticOrderAt (normalProductLimit sqrtGenusTwoDeviation) z = _
  rw [ho]
  simp_rw [sqrtTwo_factor_order]
  split_ifs with h
  · obtain ⟨n,hn⟩ := h
    have hm : n∈Finset.range N := Finset.mem_range.mpr (lt_of_not_ge fun h' => hN n h' ((sqrtTwo_factor_zero n z).mpr hn))
    rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro k hk hne
      exact if_neg (fun hk' => hne (sqrtGenusZero_inj (hk'.symm.trans hn)))
    · intro h; exact (h hm).elim
  · push Not at h
    simp [h]

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
theorem sqrtGenusTwo_zero_iff (z : ℂ) : sqrtGenusTwoProduct z=0 ↔ ∃ n, z=sqrtGenusZero n := by
  unfold sqrtGenusTwoProduct
  rw [normalProduct_zero_iff isOpen_univ isConnected_univ (fun n => (sqrtTwo_dev_entire n).differentiableOn)
    sqrtTwo_factor_nontriv sqrtTwo_normal (mem_univ z)]
  simp_rw [sqrtTwo_factor_zero]

private theorem oneFactor_real_norm_le {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    ‖weierstrassElementaryFactor 1 (x:ℂ)‖≤Real.exp (-x^2/2) := by
  have hS := Real.hasSum_pow_div_log_of_abs_lt_one (x:=x) (by simpa [abs_of_pos hx] using hx1)
  have hs := hS.summable.sum_le_tsum (Finset.range 2) (fun n _ => by positivity)
  rw [hS.tsum_eq] at hs
  have hpre : (∑ n ∈ Finset.range 2, x^(n+1)/(n+1:ℝ)) = x+x^2/2 := by norm_num [Finset.sum_range_succ]
  rw [hpre] at hs
  have he : ∀ z : ℂ, weierstrassElementaryExponent 1 z=z := by
    intro z; simp [weierstrassElementaryExponent]
  rw [weierstrassElementaryFactor,he,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hx1.le),Complex.norm_exp_ofReal,
    ← Real.exp_log (sub_pos.mpr hx1),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

private theorem oneFactor_real_scaled_norm {x : ℝ} (hx : 0<x) (hx1 : x<1) (n : ℕ) :
    ‖weierstrassElementaryFactor 1 ((x:ℂ)/sqrtGenusZero n)‖≤Real.exp (-(x^2/2)/((n:ℝ)+1)) := by
  have hpos : (0:ℝ)<Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hge : (1:ℝ)≤Real.sqrt ((n:ℝ)+1) := by
    rw [Real.le_sqrt (by norm_num : (0:ℝ)≤1) (by positivity)]
    norm_num
  have hx' : 0<x/Real.sqrt ((n:ℝ)+1) := div_pos hx hpos
  have hx1' : x/Real.sqrt ((n:ℝ)+1)<1 := (div_lt_iff₀ hpos).2 (by linarith)
  have h := oneFactor_real_norm_le hx' hx1'
  rw [Complex.ofReal_div] at h
  unfold sqrtGenusZero
  apply h.trans
  rw [div_pow,Real.sq_sqrt (by positivity)]
  apply Real.exp_le_exp.mpr
  ring_nf
  exact le_rfl

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
theorem sqrtGenusOne_real_bound {x : ℝ} (hx : 0<x) (hx1 : x<1) (N : ℕ) :
    ‖sqrtGenusOnePartial N (x:ℂ)‖ ≤ Real.exp (-(x^2/2)*(∑ n ∈ Finset.range N, (1/((n:ℝ)+1)))) := by
  unfold sqrtGenusOnePartial
  rw [norm_prod,Finset.mul_sum]
  rw [Real.exp_sum]
  apply Finset.prod_le_prod (fun n _ => norm_nonneg _)
  intro n hn
  have h := oneFactor_real_scaled_norm hx hx1 n
  rw [mul_one_div] at *
  exact h

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
theorem sqrtGenusOne_real_tendsto_zero {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    Tendsto (fun N => sqrtGenusOnePartial N (x:ℂ)) atTop (𝓝 0) := by
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have ht : Tendsto (fun N : ℕ => -(x^2/2)*(∑ n ∈ Finset.range N, (1/((n:ℝ)+1)))) atTop atBot :=
    Filter.Tendsto.neg_mul_atTop (by nlinarith : -(x^2/2)<0) tendsto_const_nhds hharm
  have he := Real.tendsto_exp_atBot.comp ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun N => norm_nonneg _) (sqrtGenusOne_real_bound hx hx1) (by simpa only [Function.comp_def] using he)

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
theorem sqrtGenusOne_partial_origin (N : ℕ) : sqrtGenusOnePartial N 0=1 := by
  simp [sqrtGenusOnePartial,weierstrassElementaryFactor,weierstrassElementaryExponent]

/-- Math Workspace anchor: h-f6918d9dcdd00ca6 -/
theorem sqrtGenusOne_no_locally_uniform :
    ¬ ∃ P : ℂ→ℂ, TendstoLocallyUniformlyOn sqrtGenusOnePartial P atTop univ := by
  rintro ⟨P,hP⟩
  have hF : ∀ N, DifferentiableOn ℂ (sqrtGenusOnePartial N) univ := by
    intro N; unfold sqrtGenusOnePartial
    exact DifferentiableOn.fun_finset_prod fun n _ => ((weierstrassElementaryFactor_entire 1).comp (differentiable_id.div_const _)).differentiableOn
  have hD := differentiableOn_univ.mp (hP.differentiableOn (Filter.Eventually.of_forall hF) isOpen_univ)
  have hz : P 0=1 := by
    have h := hP.tendsto_at (mem_univ (0:ℂ))
    simp_rw [sqrtGenusOne_partial_origin] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hzero : ∀ x : ℝ, 0<x → x<1 → P (x:ℂ)=0 := by
    intro x hx hx1
    exact tendsto_nhds_unique (hP.tendsto_at (mem_univ (x:ℂ))) (sqrtGenusOne_real_tendsto_zero hx hx1)
  let a : ℕ→ℝ := fun n => 1/((n:ℝ)+2)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have he : a = (fun n : ℕ => 1/((((n+1):ℕ):ℝ)+1)) := by
      funext n; dsimp [a]; push_cast; ring_nf
    rw [he]
    exact h
  have hcast : Tendsto (fun n => (a n:ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ha
  have hlim := (hD.continuous.tendsto (0:ℂ)).comp hcast
  have hall : ∀ n, P (a n:ℂ)=0 := by
    intro n; apply hzero (a n) (by dsimp [a]; positivity)
    dsimp [a]; rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  change Tendsto (fun n => P (a n:ℂ)) atTop (𝓝 (P 0)) at hlim
  simp_rw [hall] at hlim
  exact zero_ne_one ((tendsto_nhds_unique hlim tendsto_const_nhds).symm.trans hz)

end
end MathLibrary.ComplexAnalysis
