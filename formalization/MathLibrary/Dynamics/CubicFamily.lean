import MathLibrary.Dynamics.WeightedRotation
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Filter Metric
open scoped Topology
namespace MathLibrary.Dynamics
noncomputable section

def cubicFamilyField (a : ℝ) (x : ℝ×ℝ) : ℝ×ℝ := (a*x.1^3,-x.2)
def cubicFamilyD (a : ℝ) (x : ℝ×ℝ) (t : ℝ) : ℝ := 1-2*a*x.1^2*t
def cubicFamilyCurve (a : ℝ) (x : ℝ×ℝ) (t : ℝ) : ℝ×ℝ :=
  (x.1/Real.sqrt (cubicFamilyD a x t), x.2*Real.exp (-t))

def cubicFamilyLinear : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (0 : (ℝ×ℝ) →L[ℝ] ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem cubicFamily_derivative (a : ℝ) :
    HasFDerivAt (cubicFamilyField a) cubicFamilyLinear 0 := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=0)).pow 3
  have h1 := h.const_mul a
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=0) |>.neg
  simpa [cubicFamilyField,cubicFamilyLinear] using h1.prodMk h2

theorem cubicFamily_linear_coordinates (x : ℝ×ℝ) : cubicFamilyLinear x=(0,-x.2) := by simp [cubicFamilyLinear]

theorem cubicFamily_curve_velocity (a : ℝ) (x : ℝ×ℝ) (t : ℝ)
    (hd : 0<cubicFamilyD a x t) :
    HasDerivAt (cubicFamilyCurve a x) (cubicFamilyField a (cubicFamilyCurve a x t)) t := by
  have hD : HasDerivAt (cubicFamilyD a x) (-2*a*x.1^2) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul (2*a*x.1^2)) using 1
    ring
  have hS := hD.sqrt hd.ne'
  have h1 := (hasDerivAt_const t x.1).div hS (Real.sqrt_pos.2 hd).ne'
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h2 := he.const_mul x.2
  have h : HasDerivAt (cubicFamilyCurve a x)
     ((0*Real.sqrt (cubicFamilyD a x t)-x.1*((-2*a*x.1^2)/(2*Real.sqrt (cubicFamilyD a x t)))) /
       (Real.sqrt (cubicFamilyD a x t))^2,
       x.2*(-Real.exp (-t))) t := h1.prodMk h2
  convert h using 1
  apply Prod.ext
  · simp [cubicFamilyCurve,cubicFamilyField]
    field_simp
  · simp [cubicFamilyCurve,cubicFamilyField]

theorem cubicFamily_D_shift (a : ℝ) (x : ℝ×ℝ) (s t : ℝ) (hd : 0<cubicFamilyD a x s) :
    cubicFamilyD a (cubicFamilyCurve a x s) t = cubicFamilyD a x (s+t)/cubicFamilyD a x s := by
  unfold cubicFamilyD cubicFamilyCurve
  dsimp
  rw [div_pow,Real.sq_sqrt hd.le]
  unfold cubicFamilyD at hd ⊢
  field_simp [hd.ne']; ring

theorem cubicFamily_curve_shift (a : ℝ) (x : ℝ×ℝ) (s t : ℝ) (hd : 0<cubicFamilyD a x s)
    (he : 0<cubicFamilyD a (cubicFamilyCurve a x s) t) :
    cubicFamilyCurve a (cubicFamilyCurve a x s) t = cubicFamilyCurve a x (s+t) := by
  have hnew : 0<cubicFamilyD a x (s+t) := by
    rw [cubicFamily_D_shift a x s t hd] at he
    exact (div_pos_iff_of_pos_right hd).mp he
  apply Prod.ext
  · change (x.1/Real.sqrt (cubicFamilyD a x s))/Real.sqrt (cubicFamilyD a (cubicFamilyCurve a x s) t)=_
    rw [div_div,← Real.sqrt_mul hd.le,cubicFamily_D_shift a x s t hd]
    rw [show cubicFamilyD a x s * (cubicFamilyD a x (s+t)/cubicFamilyD a x s)=cubicFamilyD a x (s+t) by field_simp [hd.ne']]
    rfl
  · have h : -(s+t)=-s+-t := by ring
    simp [cubicFamilyCurve,h,Real.exp_add,mul_assoc]

def cubicFamilyFlow (a : ℝ) : C1LocalFlow (univ : Set (ℝ×ℝ)) (cubicFamilyField a) where
  domain := {z | 0<cubicFamilyD a z.1 z.2}
  curve z := cubicFamilyCurve a z.1 z.2
  open_domain := by
    apply isOpen_lt continuous_const
    unfold cubicFamilyD
    fun_prop
  smooth := by
    have hD : ContDiff ℝ 1 (fun z : (ℝ×ℝ)×ℝ => cubicFamilyD a z.1 z.2) := by
      unfold cubicFamilyD
      fun_prop
    intro z hz
    have hz' : 0<cubicFamilyD a z.1 z.2 := hz
    have hS : ContDiffAt ℝ 1 (fun z : (ℝ×ℝ)×ℝ => Real.sqrt (cubicFamilyD a z.1 z.2)) z :=
      (Real.contDiffAt_sqrt hz'.ne').comp z hD.contDiffAt
    have h1 : ContDiffAt ℝ 1 (fun z : (ℝ×ℝ)×ℝ => z.1.1) z := by fun_prop
    have h2 : ContDiffAt ℝ 1 (fun z : (ℝ×ℝ)×ℝ => z.1.2*Real.exp (-z.2)) z := by fun_prop
    exact ((h1.div hS (Real.sqrt_pos.2 hz').ne').prodMk h2).contDiffWithinAt
  range_mem := fun _ _ => mem_univ _
  initial_mem := by intro x _; simp [cubicFamilyD]
  initial := by intro x _; ext <;> simp [cubicFamilyCurve,cubicFamilyD]
  time_ordConnected := by
    intro x _
    apply ordConnected_iff.mpr
    intro s hs t ht hst r hr
    change 0<cubicFamilyD a x s at hs
    change 0<cubicFamilyD a x t at ht
    change 0<cubicFamilyD a x r
    unfold cubicFamilyD at *
    by_cases ha : 0≤2*a*x.1^2
    · have hh := mul_le_mul_of_nonneg_left hr.2 ha
      linarith
    · have hh := mul_le_mul_of_nonpos_left hr.1 (le_of_not_ge ha)
      linarith
  velocity := fun x t hd => cubicFamily_curve_velocity a x t hd
  translate_domain := by
    intro x s hd t
    change 0<cubicFamilyD a (cubicFamilyCurve a x s) t ↔ 0<cubicFamilyD a x (s+t)
    rw [cubicFamily_D_shift a x s t hd]
    exact div_pos_iff_of_pos_right hd
  translate_value := fun x s t hd he => cubicFamily_curve_shift a x s t hd he


theorem cubicFamily_nonpos_forward (a : ℝ) (ha : a≤0) (x : ℝ×ℝ) (t : ℝ) (ht : 0≤t) :
    1≤cubicFamilyD a x t := by
  unfold cubicFamilyD
  have h := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (show 2*a≤0 by linarith) (sq_nonneg x.1)) ht
  linarith

theorem cubicFamily_nonpos_bound (a : ℝ) (ha : a≤0) (x : ℝ×ℝ) (t : ℝ) (ht : 0≤t) :
    ‖cubicFamilyCurve a x t‖≤‖x‖ := by
  have h := cubicFamily_nonpos_forward a ha x t ht
  have hs : 1≤Real.sqrt (cubicFamilyD a x t) := by
    simpa using Real.sqrt_le_sqrt h
  have he : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  simp only [Prod.norm_def,Real.norm_eq_abs,cubicFamilyCurve,abs_div,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (Real.exp_pos _)]
  apply max_le
  · exact (div_le_self (abs_nonneg _) hs).trans (le_max_left _ _)
  · exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (le_max_right _ _)

theorem cubicFamily_euclidean_nonincrease (a : ℝ) (ha : a≤0) (x : ℝ×ℝ) (t : ℝ) (ht : 0≤t) :
    planarRadius (cubicFamilyCurve a x t) ≤ planarRadius x := by
  have hd := cubicFamily_nonpos_forward a ha x t ht
  have hs : 1≤Real.sqrt (cubicFamilyD a x t) := by simpa using Real.sqrt_le_sqrt hd
  have he : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : |(cubicFamilyCurve a x t).1|≤|x.1| := by
    simp only [cubicFamilyCurve,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) hs
  have h2 : |(cubicFamilyCurve a x t).2|≤|x.2| := by
    simp only [cubicFamilyCurve,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) he
  have h1s := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h1
  have h2s := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h2
  rw [sq_abs,sq_abs] at h1s h2s
  unfold planarRadius
  exact Real.sqrt_le_sqrt (add_le_add h1s h2s)

theorem cubicFamily_euclidean_comparison (x : ℝ×ℝ) :
    ‖x‖≤planarRadius x ∧ planarRadius x≤2*‖x‖ := by
  have h0 : planarRadius x^2=x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
  have hp : 0≤planarRadius x := Real.sqrt_nonneg _
  have h1 : |x.1|≤planarRadius x := by
    apply (sq_le_sq₀ (abs_nonneg _) hp).mp
    rw [sq_abs,h0]
    nlinarith
  have h2 : |x.2|≤planarRadius x := by
    apply (sq_le_sq₀ (abs_nonneg _) hp).mp
    rw [sq_abs,h0]
    nlinarith
  constructor
  · simpa [Prod.norm_def,Real.norm_eq_abs] using max_le h1 h2
  · have h1m : |x.1|≤‖x‖ := by simp [Prod.norm_def,Real.norm_eq_abs]
    have h2m : |x.2|≤‖x‖ := by simp [Prod.norm_def,Real.norm_eq_abs]
    have hh1 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h1m
    have hh2 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h2m
    rw [sq_abs] at hh1 hh2
    apply (sq_le_sq₀ hp (by positivity)).mp
    rw [h0]
    nlinarith

theorem cubicFamily_nonpos_stable (a : ℝ) (ha : a≤0) : FlowStable (cubicFamilyFlow a) 0 := by
  refine ⟨mem_univ _,by ext <;> simp [cubicFamilyField],?_⟩
  intro ε hε
  refine ⟨ε,hε,subset_univ _,?_⟩
  intro x hx t ht
  have hx' : ‖x‖<ε := by simpa [mem_ball,dist_eq_norm] using hx
  exact ⟨(show 0<cubicFamilyD a x t from lt_of_lt_of_le zero_lt_one (cubicFamily_nonpos_forward a ha x t ht)),by
    simpa [cubicFamilyFlow] using (cubicFamily_nonpos_bound a ha x t ht).trans_lt hx'⟩

theorem cubicFamily_neg_tendsto (x : ℝ×ℝ) :
    Tendsto (cubicFamilyCurve (-1) x) atTop (𝓝 0) := by
  have hv : Tendsto (fun t : ℝ => x.2*Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul x.2
  have hu : Tendsto (fun t : ℝ => x.1/Real.sqrt (cubicFamilyD (-1) x t)) atTop (𝓝 0) := by
    by_cases hx : x.1=0
    · simp [hx]
    · have hD : Tendsto (cubicFamilyD (-1) x) atTop atTop := by
        have hpos : 0<2*x.1^2 := by positivity
        have hh := tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop hpos (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop))
        convert hh using 1
        funext t
        unfold cubicFamilyD
        simp only [id_eq]
        ring
      have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hD)
      simpa [Function.comp_def,div_eq_mul_inv] using hi.const_mul x.1
  exact hu.prodMk_nhds hv

theorem cubicFamily_neg_asymptotic : FlowAsymptoticallyStable (cubicFamilyFlow (-1)) 0 := by
  refine ⟨cubicFamily_nonpos_stable (-1) (by norm_num),mem_univ _,by ext <;> simp [cubicFamilyField],
    1,zero_lt_one,subset_univ _,?_⟩
  intro x hx
  exact ⟨fun t ht => lt_of_lt_of_le zero_lt_one (cubicFamily_nonpos_forward (-1) (by norm_num) x t ht),
    cubicFamily_neg_tendsto x⟩

theorem cubicFamily_small_axis (ρ : ℝ) (hρ : 0<ρ) :
    ∃ u : ℝ, 0<u ∧ u<1 ∧ ((u,0):ℝ×ℝ)∈ball 0 ρ := by
  let u := min ρ 1 / 2
  have hu : 0<u := div_pos (lt_min hρ zero_lt_one) (by norm_num)
  have h1 : u<1 := by dsimp [u]; linarith [min_le_right ρ (1:ℝ)]
  have hρ' : u<ρ := by dsimp [u]; linarith [min_le_left ρ (1:ℝ)]
  exact ⟨u,hu,h1,by simpa [mem_ball,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hu] using And.intro hρ' hρ⟩

theorem cubicFamily_axis_norm (a u t : ℝ) (hu : 0<u) (hd : 0<cubicFamilyD a (u,0) t) :
    ‖cubicFamilyCurve a (u,0) t‖=u/Real.sqrt (cubicFamilyD a (u,0) t) := by
  have hq : 0<u/Real.sqrt (cubicFamilyD a (u,0) t) := div_pos hu (Real.sqrt_pos.2 hd)
  simp [cubicFamilyCurve,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos (Real.sqrt_pos.2 hd),max_eq_left hq.le]

theorem cubicFamily_neg_not_exponential : ¬ FlowExponentiallyStable (cubicFamilyFlow (-1)) 0 := by
  rintro ⟨_,_,ρ,hρ,C,hC,γ,hγ,_,hb⟩
  obtain ⟨u,hu,hu1,hx⟩ := cubicFamily_small_axis ρ hρ
  let t := 1+(C^2*(1+2*u^2)+1)/γ^2
  have ht : 1≤t := by dsimp [t]; exact le_add_of_nonneg_right (by positivity)
  have hd : 0<cubicFamilyD (-1) (u,0) t := lt_of_lt_of_le zero_lt_one
    (cubicFamily_nonpos_forward (-1) (by norm_num) _ _ (by linarith))
  have hs := Real.sqrt_pos.2 hd
  have h := (hb (u,0) hx t (by linarith)).2
  change ‖cubicFamilyCurve (-1) (u,0) t-0‖≤C*Real.exp (-γ*t)*‖((u,0):ℝ×ℝ)-0‖ at h
  simp only [sub_zero] at h
  rw [cubicFamily_axis_norm (-1) u t hu hd] at h
  have hnorm : ‖((u,0):ℝ×ℝ)‖=u := by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hu,max_eq_left hu.le]
  rw [hnorm] at h
  have hc := (div_le_iff₀ hs).mp h
  have h' : 1≤C*Real.exp (-γ*t)*Real.sqrt (cubicFamilyD (-1) (u,0) t) := by
    apply le_of_mul_le_mul_left _ hu
    convert hc using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right h' (Real.exp_pos (γ*t)).le
  rw [one_mul,show C*Real.exp (-γ*t)*Real.sqrt (cubicFamilyD (-1) (u,0) t)*Real.exp (γ*t)=
    C*Real.sqrt (cubicFamilyD (-1) (u,0) t)*(Real.exp (-γ*t)*Real.exp (γ*t)) by ring,
    ←Real.exp_add,show -γ*t+γ*t=0 by ring,Real.exp_zero,mul_one] at hh
  have hlow := Real.add_one_le_exp (γ*t)
  have hlin : γ*t ≤ C*Real.sqrt (cubicFamilyD (-1) (u,0) t) := by linarith
  have hsq := (sq_le_sq₀ (show 0≤γ*t by positivity) (show 0≤C*Real.sqrt (cubicFamilyD (-1) (u,0) t) by positivity)).mpr hlin
  rw [mul_pow,mul_pow,Real.sq_sqrt hd.le] at hsq
  have hd' : cubicFamilyD (-1) (u,0) t=1+2*u^2*t := by simp [cubicFamilyD]
  rw [hd'] at hsq
  have hγt : γ^2*t=γ^2+C^2*(1+2*u^2)+1 := by
    dsimp [t]
    field_simp [show γ≠0 by linarith]; ring
  have hmul := congrArg (fun x : ℝ => x*t) hγt
  have hpos : 0<(γ^2+1)*t := by positivity
  have hC2 := mul_nonneg (sq_nonneg C) (show 0≤t-1 by linarith)
  nlinarith

theorem cubicFamily_zero_not_attractive : ¬ FlowAttractive (cubicFamilyFlow 0) 0 := by
  rintro ⟨_,_,ρ,hρ,_,hb⟩
  obtain ⟨u,hu,_,hx⟩ := cubicFamily_small_axis ρ hρ
  have h := (hb (u,0) hx).2
  change Tendsto (cubicFamilyCurve 0 (u,0)) atTop (𝓝 0) at h
  have hc : cubicFamilyCurve 0 (u,0)=fun _ => (u,0) := by funext t; ext <;> simp [cubicFamilyCurve,cubicFamilyD]
  rw [hc] at h
  have hEq := tendsto_nhds_unique h tendsto_const_nhds
  have h0 := congrArg Prod.fst hEq
  simp at h0
  linarith

theorem cubicFamily_pos_exit (u : ℝ) (hu : 0<u) (hu1 : u<1) :
    ∃ t : ℝ, 0≤t ∧ ( ((u,0):ℝ×ℝ),t)∈(cubicFamilyFlow 1).domain ∧
      cubicFamilyCurve 1 (u,0) t=(1,0) := by
  let t := (u⁻¹^2-1)/2
  have hu0 : u≠0 := hu.ne'
  have hi : 1≤u⁻¹ := (one_le_inv₀ hu).mpr hu1.le
  have ht : 0≤t := by dsimp [t]; nlinarith
  have hD : cubicFamilyD 1 (u,0) t=u^2 := by
    dsimp [cubicFamilyD,t]
    field_simp; ring
  refine ⟨t,ht,?_,?_⟩
  · change 0<cubicFamilyD 1 (u,0) t
    rw [hD]; positivity
  · ext
    · simp [cubicFamilyCurve,hD,Real.sqrt_sq hu.le,hu0]
    · simp [cubicFamilyCurve]

theorem cubicFamily_pos_not_stable : ¬ FlowStable (cubicFamilyFlow 1) 0 := by
  rintro ⟨_,_,hb⟩
  obtain ⟨ρ,hρ,_,h⟩ := hb 1 zero_lt_one
  obtain ⟨u,hu,hu1,hx⟩ := cubicFamily_small_axis ρ hρ
  obtain ⟨t,ht,_,he⟩ := cubicFamily_pos_exit u hu hu1
  have hh := (h (u,0) hx t ht).2
  change ‖cubicFamilyCurve 1 (u,0) t-0‖<1 at hh
  rw [he] at hh
  norm_num [Prod.norm_def] at hh

theorem cubicFamily_pos_not_attractive : ¬ FlowAttractive (cubicFamilyFlow 1) 0 := by
  rintro ⟨_,_,ρ,hρ,_,hb⟩
  obtain ⟨u,hu,_,hx⟩ := cubicFamily_small_axis ρ hρ
  let t := 1/(2*u^2)
  have ht : 0≤t := by dsimp [t]; positivity
  have hh := (hb (u,0) hx).1 t ht
  change 0<cubicFamilyD 1 (u,0) t at hh
  have hD : cubicFamilyD 1 (u,0) t=0 := by
    dsimp [cubicFamilyD,t]
    field_simp; ring
  rw [hD] at hh
  exact (lt_irrefl _ hh)

/-- Math Workspace anchor: h-c4b00d5d4a4883eb
The actual cubic family has a common linearization and three distinct
stability regimes, including genuine positive-time escape and a
nonexponential but attractive negative cubic. -/
theorem cubicFamily_example :
    (∀ a, HasFDerivAt (cubicFamilyField a) cubicFamilyLinear 0) ∧
    FlowAsymptoticallyStable (cubicFamilyFlow (-1)) 0 ∧
    ¬ FlowExponentiallyStable (cubicFamilyFlow (-1)) 0 ∧
    FlowStable (cubicFamilyFlow 0) 0 ∧ ¬ FlowAttractive (cubicFamilyFlow 0) 0 ∧
    ¬ FlowStable (cubicFamilyFlow 1) 0 ∧ ¬ FlowAttractive (cubicFamilyFlow 1) 0 :=
  ⟨cubicFamily_derivative,cubicFamily_neg_asymptotic,cubicFamily_neg_not_exponential,
    cubicFamily_nonpos_stable 0 le_rfl,cubicFamily_zero_not_attractive,
    cubicFamily_pos_not_stable,cubicFamily_pos_not_attractive⟩
end
end MathLibrary.Dynamics
