import MathLibrary.AnalyticCombinatorics.RootedTreeCritical
import MathLibrary.AnalyticCombinatorics.ThreeHalvesModel

namespace MathLibrary.AnalyticCombinatorics
open Set Filter Metric Asymptotics
open scoped Topology NNReal ENNReal

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
noncomputable def twoPointH (z : ℂ) : ℂ := criticalSqrt (1-z^2)

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_H_zero : twoPointH 0 = 1 := by simp [twoPointH,criticalSqrt]

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_H_sq (z : ℂ) : twoPointH z^2 = 1-z^2 := criticalSqrt_sq _

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
noncomputable def twoPointCoeff (n : ℕ) : ℝ :=
  if n % 2 = 0 then realPowerCoeff (1/2) (n/2) else 0

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPointCoeff_even (m : ℕ) : twoPointCoeff (2*m) = realPowerCoeff (1/2) m := by
  simp [twoPointCoeff]

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPointCoeff_odd (m : ℕ) : twoPointCoeff (2*m+1) = 0 := by
  unfold twoPointCoeff
  rw [if_neg (by omega)]

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_half_series :
    HasFPowerSeriesOnBall (fun z : ℂ => criticalSqrt (1-z))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (realPowerCoeff (1/2) n : ℂ))) 0 1 := by
  apply (realPowerGerm_series (1/2)).congr
  intro z hz
  have hn : 1-z≠0 := by
    have hz' : ‖z‖ < 1 := by simpa [←ENNReal.ofReal_one,Metric.eball_ofReal] using hz
    intro he
    have he' : z=1 := by linear_combination -he
    rw [he',norm_one] at hz'
    exact lt_irrefl 1 hz'
  change realPowerGerm (1/2) z = (1-z)^(1/2:ℂ)
  rw [realPowerGerm,Complex.cpow_def_of_ne_zero hn,mul_comm]
  push_cast
  rfl

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
noncomputable def twoPointFMLS :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (twoPointCoeff n:ℂ))

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_radius_ge : 1 ≤ twoPointFMLS.radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  apply twoPointFMLS.le_radius_of_summable
  have hr' : (r:ℝ≥0∞)^2 < 1 := by
    rw [← ENNReal.coe_pow,← ENNReal.coe_one,ENNReal.coe_lt_coe]
    have h : r < 1 := by exact_mod_cast hr
    exact (pow_lt_pow_left₀ h (by positivity) (by decide : 2≠0)).trans_eq (one_pow _)
  have hhalf := (FormalMultilinearSeries.ofScalars ℂ (fun n => (realPowerCoeff (1/2) n:ℂ))).summable_norm_mul_pow
    (r:=r^2) (by rw [ENNReal.coe_pow]; exact hr'.trans_le twoPoint_half_series.r_le)
  apply Summable.even_add_odd
  · convert hhalf using 1
    funext m
    simp only [twoPointFMLS,FormalMultilinearSeries.ofScalars_norm,twoPointCoeff_even,NNReal.coe_pow,pow_mul]
  · convert (summable_zero : Summable (fun _ : ℕ => (0:ℝ))) using 1
    funext m
    simp [twoPointFMLS,twoPointCoeff_odd]

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (twoPointCoeff n:ℂ)*z^n) (twoPointH z) := by
  have hz2 : z^2 ∈ Metric.eball 0 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,dist_zero_right,norm_pow]
    exact (pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : 2≠0)).trans_eq (one_pow _)
  have h0 := twoPoint_half_series.hasSum hz2
  have h : HasSum (fun m => (realPowerCoeff (1/2) m:ℂ)*(z^2)^m) (twoPointH z) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add,twoPointH] using h0
  let f : ℕ → ℂ := fun n => (twoPointCoeff n:ℂ)*z^n
  have he : HasSum (fun m => f (2*m)) (twoPointH z) := by
    apply h.congr_fun
    intro m
    change (twoPointCoeff (2*m):ℂ)*z^(2*m) = _
    rw [twoPointCoeff_even,pow_mul]
  have ho : HasSum (fun m => f (2*m+1)) 0 := by
    apply (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0).congr_fun
    intro m
    change (twoPointCoeff (2*m+1):ℂ)*z^(2*m+1) = 0
    simp only [twoPointCoeff_odd,Complex.ofReal_zero,zero_mul]
  have hh := HasSum.even_add_odd (f:=f) he ho
  rw [add_zero] at hh
  exact hh

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_actual_series :
    HasFPowerSeriesOnBall twoPointH twoPointFMLS 0 1 := by
  refine ⟨twoPoint_radius_ge,by norm_num,?_⟩
  intro z hz
  have hz' : ‖z‖<1 := by simpa [←ENNReal.ofReal_one,Metric.eball_ofReal] using hz
  simpa only [twoPointFMLS,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using
    twoPoint_hasSum hz'

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_Taylor_coeff (n : ℕ) :
    PowerSeries.coeff n (poleTaylor twoPointH) = (twoPointCoeff n:ℂ) := by
  have h := twoPoint_actual_series.hasFPowerSeriesAt.eq_formalMultilinearSeries
    twoPoint_actual_series.analyticAt.hasFPowerSeriesAt
  have hn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h
  simp [twoPointFMLS,FormalMultilinearSeries.coeff_ofScalars] at hn
  simpa [poleTaylor_coeff] using hn.symm

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_even_Taylor (m : ℕ) :
    PowerSeries.coeff (2*m) (poleTaylor twoPointH) = (realPowerCoeff (1/2) m:ℂ) := by
  rw [twoPoint_Taylor_coeff,twoPointCoeff_even]

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_odd_Taylor (m : ℕ) :
    PowerSeries.coeff (2*m+1) (poleTaylor twoPointH) = 0 := by
  rw [twoPoint_Taylor_coeff,twoPointCoeff_odd,Complex.ofReal_zero]

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_even_asymptotic_m :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun m : ℕ => (m:ℝ)⁻¹) ∧
      ∀ m : ℕ, 1≤m → twoPointCoeff (2*m) =
        (-1/(2*Real.sqrt Real.pi))*(m:ℝ)^(-3/2:ℝ)*(1+e m) := by
  obtain ⟨e,he,h⟩ := halfCoeff_asymptotic
  exact ⟨e,he,fun m hm => (twoPointCoeff_even m).trans (h m hm)⟩

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_constant_rescale :
    (-1/(2*Real.sqrt Real.pi)) =
      -Real.sqrt (2/Real.pi) * (2:ℝ)^(-3/2:ℝ) := by
  rw [Real.sqrt_div (by norm_num : 0≤(2:ℝ)),show (-3/2:ℝ) = -(3/2) by ring,Real.rpow_neg (by norm_num : 0≤(2:ℝ)),
    show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by norm_num : 0<(2:ℝ)),
    Real.rpow_one,← Real.sqrt_eq_rpow]
  field_simp

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_even_asymptotic_n :
    ∃ e : ℕ → ℝ, e =O[atTop] (fun n : ℕ => (n:ℝ)⁻¹) ∧
      ∀ n : ℕ, 2≤n → n%2=0 →
        twoPointCoeff n = -Real.sqrt (2/Real.pi) * (n:ℝ)^(-3/2:ℝ)*(1+e n) := by
  obtain ⟨e,he,h⟩ := halfCoeff_asymptotic
  refine ⟨fun n => e (n/2),?_ ,?_⟩
  · have he' := he.comp_tendsto (Nat.tendsto_div_const_atTop (by decide : 2≠0))
    obtain ⟨C,hC⟩ := isBigO_iff.mp he'
    refine IsBigO.of_bound (4 * |C|) ?_
    filter_upwards [hC,eventually_ge_atTop (2:ℕ)] with n hn hn2
    have hdiv : (n:ℝ) ≤ 4*(n/2:ℕ) := by exact_mod_cast (show n≤4*(n/2) by omega)
    have hn0 : 0 < (n:ℝ) := by positivity
    have hnd : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (show 0<n/2 by omega)
    have hle : (((n/2:ℕ):ℝ))⁻¹ ≤ 4*(n:ℝ)⁻¹ := by
      apply (le_div_iff₀ hn0).mpr
      rw [mul_comm,← div_eq_mul_inv]
      exact (div_le_iff₀ hnd).mpr hdiv
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnd)] at hn
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn0)]
    calc
      |e (n/2)| ≤ C * (((n/2:ℕ):ℝ))⁻¹ := hn
      _ ≤ |C| * (((n/2:ℕ):ℝ))⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ 4 * |C| * (n:ℝ)⁻¹ := by
        calc
          _ ≤ |C| * (4*(n:ℝ)⁻¹) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = _ := by ring
  · intro n hn2 hpar
    have hn : n=2*(n/2) := by omega
    let m := n/2
    have hm : 1≤m := by dsimp [m]; omega
    change n=2*m at hn
    change twoPointCoeff n = _ * _ * (1+e m)
    rw [hn,twoPointCoeff_even,h m hm,twoPoint_constant_rescale,Nat.cast_mul,Nat.cast_ofNat,
      Real.mul_rpow (by norm_num) (by positivity)]
    ring

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_no_extension {p : ℂ} (hp : p=1 ∨ p=-1) :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∃ r : ℝ, 0 < r ∧
      Set.EqOn g twoPointH (Metric.ball p r ∩ Metric.ball 0 1) := by
  rintro ⟨g,hg,r,hr,he⟩
  have hp_norm : ‖p‖ = 1 := by rcases hp with rfl|rfl <;> simp
  have hp_sq : p^2 = 1 := by rcases hp with rfl|rfl <;> norm_num
  have hp0 : p ≠ 0 := by rcases hp with rfl|rfl <;> norm_num
  have hcl : p ∈ closure (Metric.ball (0:ℂ) 1) := by
    rw [closure_ball _ (by norm_num),Metric.mem_closedBall,dist_zero_right,hp_norm]
  let L := 𝓝[Metric.ball (0:ℂ) 1] p
  haveI : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hf : (fun z => g z^2) =ᶠ[L] (fun z => 1-z^2) := by
    filter_upwards [show ∀ᶠ z in L, z ∈ Metric.ball p r from nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr),
      self_mem_nhdsWithin (s:=Metric.ball (0:ℂ) 1)] with z hz hz'
    rw [he ⟨hz,hz'⟩,twoPoint_H_sq]
  have hle : L ≤ 𝓝[≠] p := by
    apply nhdsWithin_mono
    intro z hz hzz
    have heq : z=p := hzz
    rw [heq,Metric.mem_ball,dist_zero_right,hp_norm] at hz
    exact lt_irrefl _ hz
  have ha : AnalyticAt ℂ (fun z : ℂ => 1-z^2) p := by fun_prop
  have hev : (fun z => g z^2) =ᶠ[𝓝 p] (fun z => 1-z^2) :=
    (AnalyticAt.frequently_eq_iff_eventually_eq (hg.pow 2) ha).mp (hf.frequently.filter_mono hle)
  have hgp := hev.eq_of_nhds
  rw [hp_sq,sub_self,pow_eq_zero_iff (by decide : 2≠0)] at hgp
  have hd := (hg.differentiableAt.hasDerivAt.pow 2).deriv
  have hd' := ((hasDerivAt_const p (1:ℂ)).sub ((hasDerivAt_id p).pow 2)).deriv
  change deriv (fun z => g z^2) p = _ at hd
  change deriv (fun z : ℂ => 1-z^2) p = _ at hd'
  rw [hev.deriv_eq,hd',hgp] at hd
  simp at hd
  exact hp0 hd

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_boundary_regular {p : ℂ} (hp : ‖p‖=1) (hp1 : p≠1) (hpn1 : p≠-1) :
    AnalyticAt ℂ twoPointH p := by
  have hpn : ‖p^2‖=1 := by simp [norm_pow,hp]
  have hlt : (p^2).re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq hpn) ?_
    intro he
    have him : (p^2).im = 0 := by
      have h := Complex.sq_norm (p^2)
      rw [hpn,Complex.normSq_apply,he] at h
      nlinarith
    have heq : p^2=1 := by apply Complex.ext <;> simp [he,him]
    have h : (p-1)*(p+1)=0 := by linear_combination heq
    rcases mul_eq_zero.mp h with h|h
    · exact hp1 (sub_eq_zero.mp h)
    · exact hpn1 (eq_neg_of_add_eq_zero_left h)
  have hslit : (1-p^2:ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    simpa [Complex.sub_re] using sub_pos.mpr hlt
  unfold twoPointH
  exact AnalyticAt.comp (g:=criticalSqrt) (f:=fun z : ℂ => 1-z^2)
    (criticalSqrt_analytic hslit) (by fun_prop)

/-- Math Workspace anchor: h-891820fcf3b420a4 -/
theorem twoPoint_exact_radius : twoPointFMLS.radius = 1 := by
  apply le_antisymm ?_ twoPoint_radius_ge
  by_contra! h
  have hpos : 0 < twoPointFMLS.radius := (by norm_num : (0:ℝ≥0∞)<1).trans h
  have hs := twoPointFMLS.hasFPowerSeriesOnBall hpos
  have hmem : (1:ℂ) ∈ Metric.eball 0 twoPointFMLS.radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,norm_one,ENNReal.ofReal_one]
    exact h
  apply twoPoint_no_extension (p:=1) (Or.inl rfl)
  refine ⟨twoPointFMLS.sum,hs.analyticAt_of_mem hmem,1,by norm_num,?_⟩
  intro z hz
  have hz' : z ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
    exact hz.2
  have hz'' := Metric.eball_subset_eball h.le hz'
  simpa only [zero_add] using (hs.hasSum hz'').unique (twoPoint_actual_series.hasSum hz')

end MathLibrary.AnalyticCombinatorics
