import MathLibrary.Dynamics.CubicFamily

open Set Filter Metric MeasureTheory
open scoped Topology Interval
namespace MathLibrary.Dynamics
noncomputable section

def forcedCubicField (x : ℝ×ℝ) : ℝ×ℝ := (-x.1^3,-x.2+x.1^2)
def forcedU (a t : ℝ) : ℝ := (cubicFamilyCurve (-1) (a,0) t).1

theorem forcedU_formula (a t : ℝ) : forcedU a t=a/Real.sqrt (1+2*a^2*t) := by
  simp [forcedU,cubicFamilyCurve,cubicFamilyD]

theorem forcedU_velocity (a t : ℝ) (ht : 0≤t) :
    HasDerivAt (forcedU a) (-(forcedU a t)^3) t := by
  have hd : 0<cubicFamilyD (-1) (a,0) t :=
    lt_of_lt_of_le zero_lt_one (cubicFamily_nonpos_forward (-1) (by norm_num) _ _ ht)
  have h : HasDerivAt (fun s => (cubicFamilyCurve (-1) (a,0) s).1)
      (cubicFamilyField (-1) (cubicFamilyCurve (-1) (a,0) t)).1 t :=
    (cubicFamily_curve_velocity (-1) (a,0) t hd).fst
  simpa [forcedU,cubicFamilyField] using h

theorem forcedU_square (a t : ℝ) (ht : 0≤t) :
    (forcedU a t)^2=a^2/(1+2*a^2*t) := by
  rw [forcedU_formula,div_pow,Real.sq_sqrt (by positivity)]

theorem forcedU_abs_bound (a t : ℝ) (ht : 0≤t) : |forcedU a t|≤|a| := by
  rw [forcedU_formula,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (abs_nonneg _) (by simpa using Real.sqrt_le_sqrt (show 1≤1+2*a^2*t from le_add_of_nonneg_right (by positivity)))

theorem forcedU_tendsto (a : ℝ) : Tendsto (forcedU a) atTop (𝓝 0) := by
  exact (continuous_fst.continuousAt (x:=(0:ℝ×ℝ))).tendsto.comp (cubicFamily_neg_tendsto (a,0))

variable (Φ : C1LocalFlow (univ : Set (ℝ×ℝ)) forcedCubicField)

theorem forced_segment (x : ℝ×ℝ) {t : ℝ} (ht : 0≤t) (hdom : (x,t)∈Φ.domain) :
    ∀ s∈Icc 0 t, (x,s)∈Φ.domain := by
  exact fun s hs => (ordConnected_iff.mp (Φ.time_ordConnected x (mem_univ x))) _ (Φ.initial_mem x (mem_univ x)) _ hdom ht hs

theorem forced_actual_first (x : ℝ×ℝ) (t : ℝ) (ht : 0≤t) (hdom : (x,t)∈Φ.domain) :
    (Φ.curve (x,t)).1=forcedU x.1 t := by
  let D := fun s => ((Φ.curve (x,s)).1-forcedU x.1 s)^2
  have hseg := forced_segment Φ x ht hdom
  have hD (s) (hs : s∈Icc 0 t) :
      HasDerivAt D
        (2*((Φ.curve (x,s)).1-forcedU x.1 s)*
         (-((Φ.curve (x,s)).1)^3+(forcedU x.1 s)^3)) s := by
    have h1 : HasDerivAt (fun r => (Φ.curve (x,r)).1) (-((Φ.curve (x,s)).1)^3) s := by
      have hh : HasDerivAt (fun r => (Φ.curve (x,r)).1)
          (forcedCubicField (Φ.curve (x,s))).1 s := (Φ.velocity x s (hseg s hs)).fst
      exact hh
    convert (h1.sub (forcedU_velocity x.1 s hs.1)).pow 2 using 1
    simp only [Pi.sub_apply]
    ring
  have hAnti : AntitoneOn D (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact fun s hs => (hD s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hD s (interior_subset hs)).deriv]
      let a := (Φ.curve (x,s)).1
      let b := forcedU x.1 s
      change 2*(a-b)*(-a^3+b^3)≤0
      have hq : 0≤a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
      rw [show 2*(a-b)*(-a^3+b^3)=-(2*(a-b)^2*(a^2+a*b+b^2)) by ring]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) hq)
  have hh := hAnti ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have h0 : D 0=0 := by simp [D,Φ.initial x (mem_univ x),forcedU_formula]
  rw [h0] at hh
  dsimp [D] at hh
  nlinarith [sq_nonneg ((Φ.curve (x,t)).1-forcedU x.1 t)]

def forcedKernel (a t s : ℝ) : ℝ := Real.exp (-(t-s))*(forcedU a s)^2

theorem forced_kernel_cont (a t l r : ℝ) (hl : 0≤l) :
    ContinuousOn (forcedKernel a t) (Icc l r) := by
  intro s hs
  have h := (forcedU_velocity a s (hl.trans hs.1)).continuousAt
  exact ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousAt.mul (h.pow 2)).continuousWithinAt

theorem forced_exp_integral (t l r : ℝ) :
    (∫ s in l..r, Real.exp (-(t-s)))=Real.exp (-(t-r))-Real.exp (-(t-l)) := by
  have hd (s : ℝ) : HasDerivAt (fun s => Real.exp (-(t-s))) (Real.exp (-(t-s))) s := by
    simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg.exp)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).intervalIntegrable l r)

theorem forced_actual_second (x : ℝ×ℝ) (t : ℝ) (ht : 0≤t) (hdom : (x,t)∈Φ.domain) :
    (Φ.curve (x,t)).2 = Real.exp (-t)*x.2+∫ s in 0..t, forcedKernel x.1 t s := by
  let F := fun s => Real.exp (-(t-s))*(Φ.curve (x,s)).2
  have hseg := forced_segment Φ x ht hdom
  have hF (s) (hs : s∈Icc 0 t) : HasDerivAt F (forcedKernel x.1 t s) s := by
    have he : HasDerivAt (fun s => Real.exp (-(t-s))) (Real.exp (-(t-s))) s := by
      simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg.exp)
    have hv : HasDerivAt (fun r => (Φ.curve (x,r)).2)
        (-(Φ.curve (x,s)).2+((Φ.curve (x,s)).1)^2) s := by
      have hh : HasDerivAt (fun r => (Φ.curve (x,r)).2)
          (forcedCubicField (Φ.curve (x,s))).2 s := (Φ.velocity x s (hseg s hs)).snd
      exact hh
    convert he.mul hv using 1
    rw [forcedKernel,← forced_actual_first Φ x s hs.1 (hseg s hs)]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hF s (by simpa [uIcc_of_le ht] using hs))
    ((forced_kernel_cont x.1 t 0 t le_rfl).intervalIntegrable_of_Icc ht)
  have h1 : F t=(Φ.curve (x,t)).2 := by simp [F]
  have h0 : F 0=Real.exp (-t)*x.2 := by simp [F,Φ.initial x (mem_univ x)]
  rw [h1,h0] at hi
  linarith

theorem forced_kernel_nonneg (a t l r : ℝ) (hlr : l≤r) :
    0≤∫ s in l..r, forcedKernel a t s := by
  exact intervalIntegral.integral_nonneg hlr (fun s _ => by unfold forcedKernel; positivity)

theorem forced_kernel_piece (a t l r B : ℝ) (hl : 0≤l) (hlr : l≤r)
    (hB : ∀ s∈Icc l r, (forcedU a s)^2≤B) :
    (∫ s in l..r, forcedKernel a t s) ≤ B*(Real.exp (-(t-r))-Real.exp (-(t-l))) := by
  have hF := (forced_kernel_cont a t l r hl).intervalIntegrable_of_Icc (μ:=volume) hlr
  have hg : IntervalIntegrable (fun s => B*Real.exp (-(t-s))) volume l r :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on hlr hF hg
    (fun s hs => by
      unfold forcedKernel
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB s hs) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const_mul,forced_exp_integral] at hi
  exact hi

theorem forced_kernel_bound (a t : ℝ) (ht : 0≤t) :
    0≤(∫ s in 0..t, forcedKernel a t s) ∧ (∫ s in 0..t, forcedKernel a t s)≤a^2 := by
  refine ⟨forced_kernel_nonneg a t 0 t ht,?_⟩
  have h := forced_kernel_piece a t 0 t (a^2) le_rfl ht (fun s hs => by
    have hh := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (forcedU_abs_bound a s hs.1)
    rwa [sq_abs,sq_abs] at hh)
  simp at h
  nlinarith [mul_nonneg (sq_nonneg a) (Real.exp_pos (-t)).le]

theorem forced_kernel_split_bound (a t : ℝ) (ht : 0≤t) :
    (∫ s in 0..t, forcedKernel a t s)≤a^2*Real.exp (-t/2)+a^2/(1+a^2*t) := by
  have hm : 0≤t/2 := by linarith
  have hm' : t/2≤t := by linarith
  have h1 := forced_kernel_piece a t 0 (t/2) (a^2) le_rfl hm (fun s hs => by
    have hh := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (forcedU_abs_bound a s hs.1)
    rwa [sq_abs,sq_abs] at hh)
  have h2 := forced_kernel_piece a t (t/2) t (a^2/(1+a^2*t)) hm hm' (fun s hs => by
    rw [forcedU_square a s (hm.trans hs.1)]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs.1 (sq_nonneg a)])
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    ((forced_kernel_cont a t 0 (t/2) le_rfl).intervalIntegrable_of_Icc (μ:=volume) hm)
    ((forced_kernel_cont a t (t/2) t hm).intervalIntegrable_of_Icc (μ:=volume) hm')
  rw [←hsum]
  rw [show -(t-t/2) = -t/2 by ring,sub_zero] at h1
  rw [sub_self,neg_zero,Real.exp_zero,show -(t-t/2) = -t/2 by ring] at h2
  have hA : 0≤a^2/(1+a^2*t) := by positivity
  nlinarith [mul_nonneg (sq_nonneg a) (Real.exp_pos (-t)).le,mul_nonneg hA (Real.exp_pos (-t/2)).le]


theorem forced_actual_bounds (x : ℝ×ℝ) (t : ℝ) (ht : 0≤t) (hd : (x,t)∈Φ.domain) :
    |(Φ.curve (x,t)).1|≤|x.1| ∧ |(Φ.curve (x,t)).2|≤|x.2|+x.1^2 := by
  rw [forced_actual_first Φ x t ht hd,forced_actual_second Φ x t ht hd]
  refine ⟨forcedU_abs_bound x.1 t ht,?_⟩
  have hI := forced_kernel_bound x.1 t ht
  have he : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ |Real.exp (-t)*x.2|+|∫ s in 0..t, forcedKernel x.1 t s| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_nonneg hI.1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) he) hI.2

theorem forced_actual_global (x : ℝ×ℝ) : ∀ t≥0, (x,t)∈Φ.domain := by
  let R := |x.1|+|x.2|+x.1^2
  apply compact_flow_continues Φ (isCompact_closedBall 0 R) (subset_univ _) x (mem_univ x)
  intro t ht hd
  have hb := forced_actual_bounds Φ x t ht hd
  rw [mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (by dsimp [R]; linarith [hb.1,abs_nonneg x.2,sq_nonneg x.1])
    (by dsimp [R]; linarith [hb.2,abs_nonneg x.1])

theorem forced_stable : FlowStable Φ 0 := by
  refine ⟨mem_univ _,by ext <;> simp [forcedCubicField],?_⟩
  intro ε hε
  let δ := min 1 (ε/3)
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδε : δ≤ε/3 := min_le_right _ _
  refine ⟨δ,hδ,subset_univ _,?_⟩
  intro x hx t ht
  have hn : ‖x‖<δ := by simpa [mem_ball,dist_eq_norm] using hx
  have h1 : |x.1|<δ := by
    exact (show |x.1|≤‖x‖ by simp [Prod.norm_def,Real.norm_eq_abs]).trans_lt hn
  have h2 : |x.2|<δ := by
    exact (show |x.2|≤‖x‖ by simp [Prod.norm_def,Real.norm_eq_abs]).trans_lt hn
  have hx1 : x.1^2<δ := by
    have hs := (sq_lt_sq₀ (abs_nonneg _) hδ.le).mpr h1
    rw [sq_abs] at hs
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hd := forced_actual_global Φ x t ht
  have hb := forced_actual_bounds Φ x t ht hd
  refine ⟨hd,?_⟩
  rw [sub_zero,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_lt (by linarith [hb.1]) (by linarith [hb.2])

theorem forced_stable_euclidean (ε : ℝ) (hε : 0<ε) (x : ℝ×ℝ)
    (hx : planarRadius x < min 1 (ε/3)) (t : ℝ) (ht : 0≤t) :
    planarRadius (Φ.curve (x,t)) < ε := by
  let δ := min 1 (ε/3)
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδε : δ≤ε/3 := min_le_right _ _
  have hn : ‖x‖<δ := (cubicFamily_euclidean_comparison x).1.trans_lt hx
  have h1 : |x.1|<δ := (show |x.1|≤‖x‖ by simp [Prod.norm_def,Real.norm_eq_abs]).trans_lt hn
  have h2 : |x.2|<δ := (show |x.2|≤‖x‖ by simp [Prod.norm_def,Real.norm_eq_abs]).trans_lt hn
  have hx1 : x.1^2<δ := by
    have hs := (sq_lt_sq₀ (abs_nonneg _) hδ.le).mpr h1
    rw [sq_abs] at hs
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hd := forced_actual_global Φ x t ht
  have hb := forced_actual_bounds Φ x t ht hd
  have zbound (z : ℝ×ℝ) : planarRadius z≤|z.1|+|z.2| := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg z.1) (abs_nonneg z.2),sq_abs z.1,sq_abs z.2]
  exact (zbound _).trans_lt (by linarith [hb.1,hb.2])

theorem forced_kernel_tendsto (a : ℝ) :
    Tendsto (fun t : ℝ => ∫ s in 0..t, forcedKernel a t s) atTop (𝓝 0) := by
  have hA : Tendsto (fun t : ℝ => a^2*Real.exp (-t/2)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (show 0<(1/2:ℝ) by norm_num) (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop))
    have hh' : Tendsto (fun t : ℝ => Real.exp (-t/2)) atTop (𝓝 0) := by
      convert hh using 1
      funext t
      simp only [Function.comp_apply,id_eq]
      congr 1; ring
    simpa using hh'.const_mul (a^2)
  have hB : Tendsto (fun t : ℝ => a^2/(1+a^2*t)) atTop (𝓝 0) := by
    by_cases ha : a=0
    · simp [ha]
    · have hpos : 0<a^2 := by positivity
      have hh := tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop hpos (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop))
      have hi := tendsto_inv_atTop_zero.comp hh
      simpa [Function.comp_def,div_eq_mul_inv] using hi.const_mul (a^2)
  have hsum : Tendsto (fun t : ℝ => a^2*Real.exp (-t/2)+a^2/(1+a^2*t)) atTop (𝓝 0) := by simpa using hA.add hB
  exact squeeze_zero' ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => forced_kernel_nonneg a t 0 t ht))
    ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => forced_kernel_split_bound a t ht)) hsum

theorem forced_tendsto (x : ℝ×ℝ) : Tendsto (fun t : ℝ => Φ.curve (x,t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (Φ.curve (x,t)).1) atTop (𝓝 0) :=
    (forcedU_tendsto x.1).congr' ((eventually_ge_atTop (0:ℝ)).mono
      (fun t ht => (forced_actual_first Φ x t ht (forced_actual_global Φ x t ht)).symm))
  have he : Tendsto (fun t : ℝ => Real.exp (-t)*x.2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const x.2
  have h2 : Tendsto (fun t : ℝ => (Φ.curve (x,t)).2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => Real.exp (-t)*x.2+∫ s in 0..t, forcedKernel x.1 t s) atTop (𝓝 0) := by
      simpa using he.add (forced_kernel_tendsto x.1)
    exact hh.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun t ht =>
      (forced_actual_second Φ x t ht (forced_actual_global Φ x t ht)).symm))
  exact h1.prodMk_nhds h2

theorem forced_asymptotic : FlowAsymptoticallyStable Φ 0 := by
  refine ⟨forced_stable Φ,mem_univ _,by ext <;> simp [forcedCubicField],1,zero_lt_one,subset_univ _,?_⟩
  intro x hx
  exact ⟨forced_actual_global Φ x,forced_tendsto Φ x⟩

theorem forced_not_exponential : ¬ FlowExponentiallyStable Φ 0 := by
  intro hf
  apply cubicFamily_neg_not_exponential
  obtain ⟨_,_,ρ,hρ,C,hC,γ,hγ,_,hb⟩ := hf
  let γ' := min γ 1
  have hg' : 0<γ' := lt_min hγ zero_lt_one
  have hg1 : γ'≤γ := min_le_left _ _
  have hg2 : γ'≤1 := min_le_right _ _
  refine ⟨mem_univ _,by ext <;> simp [cubicFamilyField],ρ,hρ,C,hC,γ',hg',subset_univ _,?_⟩
  intro x hx t ht
  have hx' : ‖x‖<ρ := by simpa [mem_ball,dist_eq_norm] using hx
  have hd : ((x,t): (ℝ×ℝ)×ℝ)∈(cubicFamilyFlow (-1)).domain :=
    lt_of_lt_of_le zero_lt_one (cubicFamily_nonpos_forward (-1) (by norm_num) x t ht)
  have hh := (hb x hx t ht).2
  simp only [sub_zero] at hh
  have hfirst : |(Φ.curve (x,t)).1| ≤ ‖Φ.curve (x,t)‖ := by simp [Prod.norm_def,Real.norm_eq_abs]
  have hE1 : Real.exp (-γ*t)≤Real.exp (-γ'*t) := Real.exp_le_exp.mpr (by
    have hh := mul_le_mul_of_nonneg_right hg1 ht; linarith)
  have hE2 : Real.exp (-t)≤Real.exp (-γ'*t) := Real.exp_le_exp.mpr (by
    have hh := mul_le_mul_of_nonneg_right hg2 ht; linarith)
  refine ⟨hd,?_⟩
  change ‖cubicFamilyCurve (-1) x t-0‖≤C*Real.exp (-γ'*t)*‖x-0‖
  rw [sub_zero,sub_zero,Prod.norm_def (x:=cubicFamilyCurve (-1) x t),Real.norm_eq_abs,Real.norm_eq_abs]
  apply max_le
  · have heq : (cubicFamilyCurve (-1) x t).1 = forcedU x.1 t := by simp [forcedU,cubicFamilyCurve,cubicFamilyD]
    rw [heq,← forced_actual_first Φ x t ht (forced_actual_global Φ x t ht)]
    exact (hfirst.trans hh).trans (by gcongr)
  · change |x.2*Real.exp (-t)|≤_
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have hv : |x.2|≤‖x‖ := by simp [Prod.norm_def,Real.norm_eq_abs]
    calc
      _ ≤ ‖x‖*Real.exp (-t) := by gcongr
      _ ≤ ‖x‖*Real.exp (-γ'*t) := by gcongr
      _ ≤ C*Real.exp (-γ'*t)*‖x‖ := by
        rw [mul_comm ‖x‖,← one_mul (Real.exp (-γ'*t)*‖x‖),mul_assoc]
        gcongr

/-- Math Workspace anchor: h-b66abd95b503181b
Exact first component and variation of constants for the actual forward
flow; all positive times and asymptotic, nonexponential stability. -/
theorem forced_cubic_exercise :
    (∀ x t, 0≤t → (x,t)∈Φ.domain ∧
      (Φ.curve (x,t)).1=forcedU x.1 t ∧
      (Φ.curve (x,t)).2=Real.exp (-t)*x.2+∫ s in 0..t, forcedKernel x.1 t s) ∧
    FlowAsymptoticallyStable Φ 0 ∧ ¬ FlowExponentiallyStable Φ 0 := by
  refine ⟨?_,forced_asymptotic Φ,forced_not_exponential Φ⟩
  intro x t ht
  have hd := forced_actual_global Φ x t ht
  exact ⟨hd,forced_actual_first Φ x t ht hd,forced_actual_second Φ x t ht hd⟩
end
end MathLibrary.Dynamics
