import MathLibrary.ApproximationTheory.DyadicInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.NonuniformSampling
open HigherJackson DyadicInverse Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def sRiccati (a b L : ℝ) (left : Bool) (t : ℝ) : ℝ :=
  if left then L*Real.tan (L*(b-t)) else -L*Real.tan (L*(t-a))

theorem s_riccati_deriv (a b L : ℝ) (_hab : a≤b) (hL : 0≤L)
    (hsmall : L*(b-a)<Real.pi/2) (left : Bool) (t : ℝ) (ht : t∈Icc a b) :
    HasDerivAt (sRiccati a b L left) (-L^2-(sRiccati a b L left t)^2) t := by
  have hcos (x : ℝ) (hx : 0≤x) (hx' : x≤b-a) : Real.cos (L*x)≠0 := by
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hL hx,Real.pi_pos],(mul_le_mul_of_nonneg_left hx' hL).trans_lt hsmall⟩).ne'
  cases left
  · have hc := hcos (t-a) (by linarith [ht.1]) (by linarith [ht.2])
    have hd := ((Real.hasDerivAt_tan hc).comp t (((hasDerivAt_id t).sub_const a).const_mul L)).const_mul (-L)
    have he : -(L^2)-(sRiccati a b L false t)^2=(-L)*((1/Real.cos (L*(t-a))^2)*(L*1)) := by
      unfold sRiccati
      simp only [Bool.false_eq_true,if_false,Real.tan_eq_sin_div_cos,neg_mul]
      field_simp [hc]
      linear_combination -L^2 * Real.sin_sq_add_cos_sq (L*(t-a))
    rw [he]
    change HasDerivAt (fun y=> -L*Real.tan (L*(y-a))) _ t
    exact hd
  · have hc := hcos (b-t) (by linarith [ht.2]) (by linarith [ht.1])
    have hd := ((Real.hasDerivAt_tan hc).comp t (((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul L)).const_mul L
    have he : -(L^2)-(sRiccati a b L true t)^2=L*((1/Real.cos (L*(b-t))^2)*(L*(0-1))) := by
      unfold sRiccati
      simp only [if_true,Real.tan_eq_sin_div_cos]
      field_simp [hc]
      linear_combination -L^2 * Real.sin_sq_add_cos_sq (L*(b-t))
    rw [he]
    change HasDerivAt (fun y=> L*Real.tan (L*(b-y))) _ t
    exact hd

theorem s_riccati_ac (a b L : ℝ) (hab : a≤b) (hL : 0≤L)
    (hsmall : L*(b-a)<Real.pi/2) (left : Bool) :
    AbsolutelyContinuousOnInterval (sRiccati a b L left) a b := by
  have hd (t:ℝ) (ht:t∈Icc a b) := s_riccati_deriv a b L hab hL hsmall left t ht
  have hc : ContinuousOn (sRiccati a b L left) (Icc a b) := fun t ht=>(hd t ht).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t=> -L^2-(sRiccati a b L left t)^2) (Icc a b) :=
    continuousOn_const.sub (hc.pow _)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hlip : LipschitzOnWith (Real.toNNReal C) (sRiccati a b L left) (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le (fun t ht=>(hd t ht).differentiableAt)
    intro t ht
    rw [(hd t ht).deriv]
    simpa only [norm_toNNReal] using Real.toNNReal_mono (hC t ht)
  rw [← uIcc_of_le hab] at hlip
  exact hlip.absolutelyContinuousOnInterval

theorem s_poincare_real_strict (a b L : ℝ) (hab : a≤b) (hL : 0≤L) (hsmall : L*(b-a)<Real.pi/2)
    (left : Bool) (u : ℝ→ℝ) (hu : AbsolutelyContinuousOnInterval u a b)
    (hz : if left then u a=0 else u b=0) (h2 : IntervalIntegrable (fun t=>deriv u t^2) volume a b) :
    L^2*(∫ t in a..b,u t^2)≤∫ t in a..b,deriv u t^2 := by
  let v:=sRiccati a b L left
  have hv := s_riccati_ac a b L hab hL hsmall left
  let q (t:ℝ):ℝ:=v t*u t^2
  have hq : AbsolutelyContinuousOnInterval q a b := by
    change AbsolutelyContinuousOnInterval (fun t=>v t*u t^2) a b
    simpa [pow_two] using hv.fun_mul (hu.fun_mul hu)
  have hqb : q b-q a=0 := by
    cases left <;> simp [q,v,sRiccati] at hz ⊢ <;> simp [hz]
  have hqFTC := hq.integral_deriv_eq_sub
  rw [hqb] at hqFTC
  have hu2 : IntervalIntegrable (fun t=>u t^2) volume a b := (hu.continuousOn.pow _).intervalIntegrable
  have hAE : ∀ᵐ t ∂volume, t∈uIoc a b → (deriv u t-v t*u t)^2=deriv u t^2-L^2*u t^2-deriv q t := by
    filter_upwards [hu.ae_differentiableAt] with t ht₀ ht
    have ht' : t∈uIcc a b := uIoc_subset_uIcc ht
    have ht'' : t∈Icc a b := by rwa [uIcc_of_le hab] at ht'
    have hd := (ht₀ ht').hasDerivAt
    have hDv := s_riccati_deriv a b L hab hL hsmall left t ht''
    have hDq := hDv.mul (hd.pow 2)
    change HasDerivAt q _ t at hDq
    rw [hDq.deriv]
    simp only [Pi.pow_apply]
    dsimp[v]
    ring
  have hpos : 0≤∫ t in a..b,(deriv u t-v t*u t)^2 :=
    intervalIntegral.integral_nonneg hab (fun _ _=>sq_nonneg _)
  rw [intervalIntegral.integral_congr_ae hAE,intervalIntegral.integral_sub (h2.sub (hu2.const_mul _)) hq.intervalIntegrable_deriv,
    intervalIntegral.integral_sub h2 (hu2.const_mul _),intervalIntegral.integral_const_mul,hqFTC,sub_zero] at hpos
  linarith

theorem s_poincare_real (a b : ℝ) (hab : a<b) (left : Bool) (u : ℝ→ℝ)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hz : if left then u a=0 else u b=0) (h2 : IntervalIntegrable (fun t=>deriv u t^2) volume a b) :
    (∫ t in a..b,u t^2)≤(2*(b-a)/Real.pi)^2*(∫ t in a..b,deriv u t^2) := by
  let κ:=Real.pi/(2*(b-a))
  have hκ : 0<κ := by unfold κ; exact div_pos Real.pi_pos (by linarith)
  have he : κ^2*(∫ t in a..b,u t^2)≤∫ t in a..b,deriv u t^2 := by
    have hc : ContinuousAt (fun L:ℝ=>L^2*(∫ t in a..b,u t^2)) κ := by fun_prop
    apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio κ)))
    have hnear : ∀ᶠ L in 𝓝[<] κ,0≤L := ((eventually_gt_nhds hκ).filter_mono nhdsWithin_le_nhds).mono fun _ h=>h.le
    filter_upwards [hnear,self_mem_nhdsWithin] with L hL hLκ
    have hsmall : L*(b-a)<Real.pi/2 := by
      calc
        _ < κ*(b-a) := mul_lt_mul_of_pos_right hLκ (by linarith)
        _ = _ := by dsimp[κ];field_simp [show b-a≠0 by linarith]
    exact s_poincare_real_strict a b L hab.le hL hsmall left u hu hz h2
  have hprod : 0<κ^2 := by positivity
  have h : (∫ t in a..b,u t^2)≤(∫ t in a..b,deriv u t^2)/κ^2 := (le_div_iff₀ hprod).mpr (by rw [mul_comm]; exact he)
  refine h.trans_eq ?_
  dsimp[κ];field_simp [show b-a≠0 by linarith]

theorem s_ac_project (a b : ℝ) {u : ℝ→ℂ} (hu : AbsolutelyContinuousOnInterval u a b)
    (q : ℂ→ℝ) (hq : ∀ x y,dist (q x) (q y)≤dist x y) :
    AbsolutelyContinuousOnInterval (fun t=>q (u t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hu ε hε
  refine ⟨δ,hδ,fun E hE hlen=>?_⟩
  exact (Finset.sum_le_sum (fun i _=>hq _ _)).trans_lt (h E hE hlen)

theorem s_ac_re (a b : ℝ) {u : ℝ→ℂ} (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t=>(u t).re) a b := by
  apply s_ac_project a b hu
  intro x y
  rw [Real.dist_eq,dist_eq_norm,← Complex.sub_re]
  exact Complex.abs_re_le_norm _

theorem s_ac_im (a b : ℝ) {u : ℝ→ℂ} (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t=>(u t).im) a b := by
  apply s_ac_project a b hu
  intro x y
  rw [Real.dist_eq,dist_eq_norm,← Complex.sub_im]
  exact Complex.abs_im_le_norm _

theorem s_complex_deriv_components (a b : ℝ) (u : ℝ→ℂ) (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t ∂volume,t∈uIcc a b→
      HasDerivAt u (((deriv (fun x:ℝ=>(u x).re) t:ℝ):ℂ)+((deriv (fun x:ℝ=>(u x).im) t:ℝ):ℂ)*Complex.I) t := by
  filter_upwards [(s_ac_re a b hu).ae_differentiableAt,(s_ac_im a b hu).ae_differentiableAt] with t hre him ht
  have hr := ((hre ht).hasDerivAt).ofReal_comp
  have hi := ((him ht).hasDerivAt).ofReal_comp
  have he : (fun x:ℝ=>((u x).re:ℂ)+((u x).im:ℂ)*Complex.I)=u := funext fun x=>Complex.re_add_im _
  have hd := hr.add (hi.mul_const Complex.I)
  convert hd using 1
  exact he.symm

theorem s_complex_deriv_sq (a b : ℝ) (u : ℝ→ℂ) (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t ∂volume,t∈uIcc a b→
      ‖deriv u t‖^2=(deriv (fun x=>(u x).re) t)^2+(deriv (fun x=>(u x).im) t)^2 := by
  filter_upwards [s_complex_deriv_components a b u hu] with t h ht
  rw [(h ht).deriv,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two]

/-- Math Workspace anchor: h-a12d23a8b5c03e5e
任意真实复值绝对连续函数 u，闭区间 [a,b] 的真实 a.e. 导数平方可积且一个端点归零，平方积分≤(2(b−a)/π)^2 倍导数平方积分。 -/
theorem s_complex_poincare (a b : ℝ) (hab : a<b) (left : Bool) (u : ℝ→ℂ)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hz : if left then u a=0 else u b=0)
    (h2 : IntervalIntegrable (fun t=>‖deriv u t‖^2) volume a b) :
    (∫ t in a..b,‖u t‖^2)≤(2*(b-a)/Real.pi)^2*(∫ t in a..b,‖deriv u t‖^2) := by
  let reU := fun t=>(u t).re
  let imU := fun t=>(u t).im
  have hre := s_ac_re a b hu
  have him := s_ac_im a b hu
  have he := s_complex_deriv_sq a b u hu
  have hre2 : IntervalIntegrable (fun t=>deriv reU t^2) volume a b := by
    apply IntervalIntegrable.mono_fun' h2 ((aemeasurable_deriv reU _).pow_const _).aestronglyMeasurable
    filter_upwards [ae_mono Measure.restrict_le_self he,ae_restrict_mem measurableSet_uIoc] with t ht ht'
    rw [ht (uIoc_subset_uIcc ht'),Real.norm_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have him2 : IntervalIntegrable (fun t=>deriv imU t^2) volume a b := by
    apply IntervalIntegrable.mono_fun' h2 ((aemeasurable_deriv imU _).pow_const _).aestronglyMeasurable
    filter_upwards [ae_mono Measure.restrict_le_self he,ae_restrict_mem measurableSet_uIoc] with t ht ht'
    rw [ht (uIoc_subset_uIcc ht'),Real.norm_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hzre : if left then reU a=0 else reU b=0 := by cases left <;> simp_all [reU]
  have hzim : if left then imU a=0 else imU b=0 := by cases left <;> simp_all [imU]
  have hr := s_poincare_real a b hab left reU hre hzre hre2
  have hi := s_poincare_real a b hab left imU him hzim him2
  have hval : (∫ t in a..b,‖u t‖^2)=(∫ t in a..b,reU t^2)+(∫ t in a..b,imU t^2) := by
    rw [← intervalIntegral.integral_add ((hre.continuousOn.pow _).intervalIntegrable) ((him.continuousOn.pow _).intervalIntegrable)]
    apply intervalIntegral.integral_congr
    intro t _
    change ‖u t‖^2=(u t).re^2+(u t).im^2
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have hd : (∫ t in a..b,‖deriv u t‖^2)=(∫ t in a..b,deriv reU t^2)+(∫ t in a..b,deriv imU t^2) := by
    rw [← intervalIntegral.integral_add hre2 him2]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with t ht
    exact fun h=>ht (uIoc_subset_uIcc h)
  rw [hval,hd,mul_add]
  exact add_le_add hr hi

structure SGrid where
  M : ℕ
  size : 2≤M
  theta : ℕ→ℝ
  ordered : ∀ j<M,theta j<theta (j+1)
  wrap : theta M=theta 0+2*Real.pi

def sGap (G : SGrid) (j : ℕ) : ℝ := G.theta (j+1)-G.theta j

def sMid (G : SGrid) (j : ℕ) : ℝ := (G.theta j+G.theta (j+1))/2

def sDelta (G : SGrid) : ℝ :=
  (Finset.range G.M).sup' ⟨0,Finset.mem_range.mpr (by have := G.size;omega)⟩ (sGap G)

theorem s_gap_pos (G : SGrid) {j : ℕ} (hj : j<G.M) : 0<sGap G j := sub_pos.mpr (G.ordered j hj)

theorem s_gap_le (G : SGrid) {j : ℕ} (hj : j<G.M) : sGap G j≤sDelta G :=
  Finset.le_sup' _ (Finset.mem_range.mpr hj)

theorem s_delta_pos (G : SGrid) : 0<sDelta G :=
  (s_gap_pos G (j:=0) (by have:=G.size;omega)).trans_le (s_gap_le G (by have:=G.size;omega))

theorem s_theta_mono (G : SGrid) {i j : ℕ} (hij : i≤j) (hj : j≤G.M) : G.theta i≤G.theta j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases h : i≤j
    · exact (ih h (by omega)).trans (G.ordered j (by omega)).le
    · have hi : i=j+1 := by omega
      simp [hi]

theorem s_theta_strict (G : SGrid) {i j : ℕ} (hij : i<j) (hj : j≤G.M) : G.theta i<G.theta j := by
  exact (G.ordered i (by omega)).trans_le (s_theta_mono G (by omega) hj)

theorem s_mid_bounds (G : SGrid) {j : ℕ} (hj : j<G.M) : G.theta j<sMid G j ∧ sMid G j<G.theta (j+1) := by
  have h:=G.ordered j hj
  dsimp[sMid]
  constructor <;> linarith

theorem s_gap_sum (G : SGrid) : ∑ j∈Finset.range G.M,sGap G j=2*Real.pi := by
  have hs : ∀ m:ℕ,∑ j∈Finset.range m,sGap G j=G.theta m-G.theta 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih,sGap];ring
  rw [hs,G.wrap]
  ring

def sPrev (G : SGrid) (j : ℕ) : ℕ := if j=0 then G.M-1 else j-1

def sWeight (G : SGrid) (j : ℕ) : ℝ := (sGap G (sPrev G j)+sGap G j)/(4*Real.pi)

theorem s_weight_pos (G : SGrid) {j : ℕ} (hj : j<G.M) : 0<sWeight G j := by
  have hp : sPrev G j<G.M := by unfold sPrev; split_ifs <;> have:=G.size <;> omega
  unfold sWeight
  exact div_pos (add_pos (s_gap_pos G hp) (s_gap_pos G hj)) (by positivity)

theorem s_shift_sum (G : SGrid) (f : ℕ→ℝ) :
    (∑ j∈Finset.range G.M,f (sPrev G j))=∑ j∈Finset.range G.M,f j := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have:=G.size;omega : G.M≠0)
  rw [hm,Finset.sum_range_succ',Finset.sum_range_succ]
  simp [sPrev,hm,add_comm]

theorem s_weight_sum (G : SGrid) : ∑ j∈Finset.range G.M,sWeight G j=1 := by
  unfold sWeight
  rw [← Finset.sum_div,Finset.sum_add_distrib,s_shift_sum,s_gap_sum]
  field_simp
  ring

def sLeft (G : SGrid) (j : ℕ) : Set ℝ := Ioc (G.theta j) (sMid G j)
def sRight (G : SGrid) (j : ℕ) : Set ℝ := Ioc (sMid G j) (G.theta (j+1))

def sStep (G : SGrid) (g : ℝ→ℂ) (t : ℝ) : ℂ :=
  ∑ j∈Finset.range G.M,((sLeft G j).indicator (fun _=>g (G.theta j)) t+
    (sRight G j).indicator (fun _=>g (G.theta (j+1))) t)

theorem s_step_measurable (G : SGrid) (g : ℝ→ℂ) : Measurable (sStep G g) := by
  unfold sStep
  apply Finset.measurable_sum
  intro j _
  exact (measurable_const.indicator measurableSet_Ioc).add (measurable_const.indicator measurableSet_Ioc)

theorem s_cell_disjoint (G : SGrid) {i j : ℕ} (hi : i<G.M) (hj : j<G.M) (hij : i≠j)
    {t : ℝ} (ht : t∈Ioc (G.theta j) (G.theta (j+1))) :
    t∉Ioc (G.theta i) (G.theta (i+1)) := by
  intro hti
  by_cases h : i<j
  · have hle := s_theta_mono G (show i+1≤j by omega) hj.le
    exact (not_lt_of_ge (hti.2.trans hle)) ht.1
  · have hle := s_theta_mono G (show j+1 ≤ i by omega) hi.le
    exact (not_lt_of_ge (ht.2.trans hle)) hti.1

theorem s_step_left_eval (G : SGrid) (g : ℝ→ℂ) {j : ℕ} (hj : j<G.M) {t : ℝ} (ht : t∈sLeft G j) :
    sStep G g t=g (G.theta j) := by
  have hm := s_mid_bounds G hj
  unfold sStep
  rw [Finset.sum_eq_single j (fun i hi hij=>?_) (fun hn=>False.elim (hn (Finset.mem_range.mpr hj)))]
  · rw [Set.indicator_of_mem ht,Set.indicator_of_notMem (show t∉sRight G j from fun h=>not_lt_of_ge ht.2 h.1),add_zero]
  · have hd := s_cell_disjoint G (Finset.mem_range.mp hi) hj hij (show t∈Ioc (G.theta j) (G.theta (j+1)) from ⟨ht.1,ht.2.trans hm.2.le⟩)
    have hm' := s_mid_bounds G (Finset.mem_range.mp hi)
    rw [Set.indicator_of_notMem (show t∉sLeft G i from fun h=>hd ⟨h.1,h.2.trans hm'.2.le⟩),
      Set.indicator_of_notMem (show t∉sRight G i from fun h=>hd ⟨hm'.1.trans h.1,h.2⟩),add_zero]

theorem s_step_right_eval (G : SGrid) (g : ℝ→ℂ) {j : ℕ} (hj : j<G.M) {t : ℝ} (ht : t∈sRight G j) :
    sStep G g t=g (G.theta (j+1)) := by
  have hm := s_mid_bounds G hj
  unfold sStep
  rw [Finset.sum_eq_single j (fun i hi hij=>?_) (fun hn=>False.elim (hn (Finset.mem_range.mpr hj)))]
  · rw [Set.indicator_of_notMem (show t∉sLeft G j from fun h=>not_lt_of_ge h.2 ht.1),Set.indicator_of_mem ht,zero_add]
  · have hd := s_cell_disjoint G (Finset.mem_range.mp hi) hj hij (show t∈Ioc (G.theta j) (G.theta (j+1)) from ⟨hm.1.trans ht.1,ht.2⟩)
    have hm' := s_mid_bounds G (Finset.mem_range.mp hi)
    rw [Set.indicator_of_notMem (show t∉sLeft G i from fun h=>hd ⟨h.1,h.2.trans hm'.2.le⟩),
      Set.indicator_of_notMem (show t∉sRight G i from fun h=>hd ⟨hm'.1.trans h.1,h.2⟩),add_zero]

theorem s_step_bounded (G : SGrid) (g : ℝ→ℂ) (t : ℝ) :
    ‖sStep G g t‖≤∑ j∈Finset.range G.M,(‖g (G.theta j)‖+‖g (G.theta (j+1))‖) := by
  unfold sStep
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>?_))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · by_cases ht:t∈sLeft G j <;> simp [ht,norm_nonneg]
  · by_cases ht:t∈sRight G j <;> simp [ht,norm_nonneg]

theorem s_step_memLp (G : SGrid) (g : ℝ→ℂ) (a b : ℝ) :
    MemLp (sStep G g) 2 (volume.restrict (uIoc a b)) := by
  letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := by rw [uIoc];infer_instance
  exact MemLp.of_bound (s_step_measurable G g).aestronglyMeasurable _ (ae_of_all _ (s_step_bounded G g))

def sEnergy (G : SGrid) (g : ℝ→ℂ) : ℝ :=
  (2*Real.pi)⁻¹*(∫ t in G.theta 0..G.theta G.M,‖g t‖^2)

def sNorm (G : SGrid) (g : ℝ→ℂ) : ℝ := Real.sqrt (sEnergy G g)

def sSampleEnergy (G : SGrid) (g : ℝ→ℂ) : ℝ :=
  ∑ j∈Finset.range G.M,sWeight G j*‖g (G.theta j)‖^2

theorem s_energy_nonneg (G : SGrid) (g : ℝ→ℂ) : 0≤sEnergy G g := by
  unfold sEnergy
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (s_theta_mono G (by omega) le_rfl) (fun _ _=>sq_nonneg _))

theorem s_norm_sq (G : SGrid) (g : ℝ→ℂ) : sNorm G g^2=sEnergy G g := Real.sq_sqrt (s_energy_nonneg G g)

theorem s_shift_product (G : SGrid) (f : ℕ→ℝ) (hf : f G.M=f 0) :
    ∑ j∈Finset.range G.M,sGap G j*f (j+1)=∑ j∈Finset.range G.M,sGap G (sPrev G j)*f j := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have:=G.size;omega : G.M≠0)
  rw [hm,Finset.sum_range_succ,Finset.sum_range_succ']
  have hf' : f (m+1)=f 0 := by simpa [hm] using hf
  simp [sPrev,hm,hf',add_comm]

/-- Math Workspace anchor: h-183664c8617be24d
实际一圈严格递增的 M≥2 节点、正间隔、最大空隙、两邻半格采样常函数及正权重 w=(前间隔+后间隔)/(4π)，权重和1及真实连续积分能量=带权样本能量。 -/
theorem s_step_energy (G : SGrid) (g : ℝ→ℂ) (hperiod : Function.Periodic g (2*Real.pi)) :
    sEnergy G (sStep G g)=sSampleEnergy G g := by
  have hMem := s_step_memLp G g (G.theta 0) (G.theta G.M)
  have hi : IntervalIntegrable (fun t=>‖sStep G g t‖^2) volume (G.theta 0) (G.theta G.M) :=
    intervalIntegrable_iff.mpr ((memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).mp hMem)
  have hjInt (j:ℕ) (hj:j<G.M) : IntervalIntegrable (fun t=>‖sStep G g t‖^2) volume (G.theta j) (G.theta (j+1)) :=
    hi.mono_set (by rw [uIcc_of_le (s_theta_mono G (by omega) le_rfl),uIcc_of_le (G.ordered j hj).le]; exact Icc_subset_Icc (s_theta_mono G (by omega) hj.le) (s_theta_mono G (by omega) (by omega)))
  unfold sEnergy
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun j hj'=>hjInt j (by omega))]
  have he (j:ℕ) (hj:j<G.M) :
      (∫ t in G.theta j..G.theta (j+1),‖sStep G g t‖^2)=sGap G j/2*(‖g (G.theta j)‖^2+‖g (G.theta (j+1))‖^2) := by
    have hm := s_mid_bounds G hj
    have hleft : (∫ t in G.theta j..sMid G j,‖sStep G g t‖^2) = (sMid G j-G.theta j)*‖g (G.theta j)‖^2 := by
      rw [← smul_eq_mul,← intervalIntegral.integral_const]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hm.1.le] at ht
      exact congrArg (fun z:ℂ=>‖z‖^2) (s_step_left_eval G g hj ht)
    have hright : (∫ t in sMid G j..G.theta (j+1),‖sStep G g t‖^2) = (G.theta (j+1)-sMid G j)*‖g (G.theta (j+1))‖^2 := by
      rw [← smul_eq_mul,← intervalIntegral.integral_const]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hm.2.le] at ht
      exact congrArg (fun z:ℂ=>‖z‖^2) (s_step_right_eval G g hj ht)
    have hleftInt := (hjInt j hj).mono_set (show uIcc (G.theta j) (sMid G j)⊆uIcc (G.theta j) (G.theta (j+1)) by rw [uIcc_of_le hm.1.le,uIcc_of_le (G.ordered j hj).le];exact Icc_subset_Icc le_rfl hm.2.le)
    have hrightInt := (hjInt j hj).mono_set (show uIcc (sMid G j) (G.theta (j+1))⊆uIcc (G.theta j) (G.theta (j+1)) by rw [uIcc_of_le hm.2.le,uIcc_of_le (G.ordered j hj).le];exact Icc_subset_Icc hm.1.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hleftInt hrightInt,hleft,hright]
    unfold sMid sGap
    ring
  rw [Finset.sum_congr rfl (fun j hj=>he j (Finset.mem_range.mp hj))]
  simp_rw [mul_add,div_mul_eq_mul_div]
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
  rw [s_shift_product G (fun j=>‖g (G.theta j)‖^2) (by dsimp only;rw [G.wrap,hperiod])]
  unfold sSampleEnergy sWeight
  simp_rw [add_div,add_mul,div_mul_eq_mul_div]
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
  ring

theorem s_full_interval (G : SGrid) : G.theta 0<G.theta G.M := s_theta_strict G (by have:=G.size;omega) le_rfl

theorem s_cell_subset (G : SGrid) {j:ℕ} (hj:j<G.M) :
    uIcc (G.theta j) (G.theta (j+1))⊆uIcc (G.theta 0) (G.theta G.M) := by
  rw [uIcc_of_le (G.ordered j hj).le,uIcc_of_le (s_full_interval G).le]
  exact Icc_subset_Icc (s_theta_mono G (by omega) hj.le) (s_theta_mono G (by omega) (by omega))

theorem s_half_subset (G : SGrid) {j : ℕ} (hj : j<G.M) :
    uIcc (G.theta j) (sMid G j)⊆uIcc (G.theta j) (G.theta (j+1)) ∧
    uIcc (sMid G j) (G.theta (j+1))⊆uIcc (G.theta j) (G.theta (j+1)) := by
  have hm := s_mid_bounds G hj
  rw [uIcc_of_le hm.1.le,uIcc_of_le hm.2.le,uIcc_of_le (G.ordered j hj).le]
  exact ⟨Icc_subset_Icc le_rfl hm.2.le,Icc_subset_Icc hm.1.le le_rfl⟩

theorem s_const_ac (a b : ℝ) (c : ℂ) : AbsolutelyContinuousOnInterval (fun _=>c) a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨1,by norm_num,fun E _ _=>?_⟩
  simp [hε]

theorem s_local_error (a b : ℝ) (hab : a<b) (left : Bool) (g : ℝ→ℂ)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (h2 : IntervalIntegrable (fun t=>‖deriv g t‖^2) volume a b) :
    (∫ t in a..b,‖g t-g (if left then a else b)‖^2)≤
      (2*(b-a)/Real.pi)^2*(∫ t in a..b,‖deriv g t‖^2) := by
  let c:=g (if left then a else b)
  have hu := hg.sub (s_const_ac a b c)
  have hz : if left then g a-c=0 else g b-c=0 := by cases left <;> simp[c]
  have he : (fun t:ℝ=>deriv (fun x=>g x-c) t) = deriv g := by funext t; exact deriv_sub_const c
  have h := s_complex_poincare a b hab left (fun t=>g t-c) hu hz (by simp_rw [deriv_sub_const]; exact h2)
  simp_rw [deriv_sub_const] at h
  exact h

theorem s_ac_memLp (a b : ℝ) (g : ℝ→ℂ) (hg : AbsolutelyContinuousOnInterval g a b) :
    MemLp g 2 (volume.restrict (uIoc a b)) := by
  letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := by rw [uIoc];infer_instance
  obtain ⟨C,hC⟩ := hg.exists_bound
  apply MemLp.of_bound
    ((hg.continuousOn.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) C
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact hC t (uIoc_subset_uIcc ht)

theorem s_step_error_energy (G : SGrid) (g : ℝ→ℂ)
    (hg : AbsolutelyContinuousOnInterval g (G.theta 0) (G.theta G.M))
    (h2 : IntervalIntegrable (fun t=>‖deriv g t‖^2) volume (G.theta 0) (G.theta G.M)) :
    sEnergy G (g-sStep G g)≤(sDelta G/Real.pi)^2*sEnergy G (deriv g) := by
  let ε := (sDelta G/Real.pi)^2
  have hε : 0≤ε := sq_nonneg _
  let err := fun t=>‖g t-sStep G g t‖^2
  have hMem := (s_ac_memLp _ _ g hg).sub (s_step_memLp G g _ _)
  have hInt : IntervalIntegrable err volume (G.theta 0) (G.theta G.M) :=
    intervalIntegrable_iff.mpr ((memLp_two_iff_integrable_sq_norm hMem.aestronglyMeasurable).mp hMem)
  have hcell (j:ℕ) (hj:j<G.M) :
      (∫ t in G.theta j..G.theta (j+1),err t)≤ε*(∫ t in G.theta j..G.theta (j+1),‖deriv g t‖^2) := by
    have hm := s_mid_bounds G hj
    have hinc := G.ordered j hj
    have hsub := s_cell_subset G hj
    obtain ⟨hsubL,hsubR⟩ := s_half_subset G hj
    have hL := s_local_error (G.theta j) (sMid G j) hm.1 true g (hg.mono (hsubL.trans hsub)) (h2.mono_set (hsubL.trans hsub))
    have hR := s_local_error (sMid G j) (G.theta (j+1)) hm.2 false g (hg.mono (hsubR.trans hsub)) (h2.mono_set (hsubR.trans hsub))
    simp only [if_true, Bool.false_eq_true, if_false] at hL hR
    have hleft : (∫ t in G.theta j..sMid G j,err t)=(∫ t in G.theta j..sMid G j,‖g t-g (G.theta j)‖^2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hm.1.le] at ht
      exact congrArg (fun z:ℂ=>‖g t-z‖^2) (s_step_left_eval G g hj ht)
    have hright : (∫ t in sMid G j..G.theta (j+1),err t)=(∫ t in sMid G j..G.theta (j+1),‖g t-g (G.theta (j+1))‖^2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hm.2.le] at ht
      exact congrArg (fun z:ℂ=>‖g t-z‖^2) (s_step_right_eval G g hj ht)
    have hΔ := s_gap_le G hj
    have hfacL : 2*(sMid G j-G.theta j)/Real.pi≤sDelta G/Real.pi := by
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      dsimp[sMid,sGap] at *
      linarith
    have hfacR : 2*(G.theta (j+1)-sMid G j)/Real.pi≤sDelta G/Real.pi := by
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      dsimp[sMid,sGap] at *
      linarith
    have hsqL := pow_le_pow_left₀ (show 0≤2*(sMid G j-G.theta j)/Real.pi by exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hm.1.le)) Real.pi_pos.le) hfacL 2
    have hsqR := pow_le_pow_left₀ (show 0≤2*(G.theta (j+1)-sMid G j)/Real.pi by exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hm.2.le)) Real.pi_pos.le) hfacR 2
    have hLB := hL.trans (mul_le_mul_of_nonneg_right hsqL (intervalIntegral.integral_nonneg hm.1.le (fun t _=>sq_nonneg _)))
    have hRB := hR.trans (mul_le_mul_of_nonneg_right hsqR (intervalIntegral.integral_nonneg hm.2.le (fun t _=>sq_nonneg _)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt.mono_set (hsubL.trans hsub)) (hInt.mono_set (hsubR.trans hsub)),
      ← intervalIntegral.integral_add_adjacent_intervals (h2.mono_set (hsubL.trans hsub)) (h2.mono_set (hsubR.trans hsub)),hleft,hright,mul_add]
    exact add_le_add hLB hRB
  unfold sEnergy
  rw [← mul_assoc,mul_comm ε ((2*Real.pi)⁻¹),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ t in G.theta 0..G.theta G.M,err t)≤ε*(∫ t in G.theta 0..G.theta G.M,‖deriv g t‖^2)
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a:=G.theta) (n:=G.M) (fun j hj=>hInt.mono_set (s_cell_subset G hj)),
    ← intervalIntegral.sum_integral_adjacent_intervals (a:=G.theta) (n:=G.M) (fun j hj=>h2.mono_set (s_cell_subset G hj)),Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj=>hcell j (Finset.mem_range.mp hj))

theorem s_step_error (G : SGrid) (g : ℝ→ℂ)
    (hg : AbsolutelyContinuousOnInterval g (G.theta 0) (G.theta G.M))
    (h2 : IntervalIntegrable (fun t=>‖deriv g t‖^2) volume (G.theta 0) (G.theta G.M)) :
    sNorm G (g-sStep G g)≤sDelta G/Real.pi*sNorm G (deriv g) := by
  have h := Real.sqrt_le_sqrt (s_step_error_energy G g hg h2)
  unfold sNorm
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg (s_delta_pos G).le Real.pi_pos.le)] at h
  exact h

theorem s_norm_l2 (G : SGrid) (g : ℝ→ℂ)
    (hg : MemLp g 2 (volume.restrict (uIoc (G.theta 0) (G.theta G.M)))) :
    sNorm G g = Real.sqrt ((2*Real.pi)⁻¹)*‖hg.toLp g‖ := by
  have hh : ‖hg.toLp g‖^2=∫ t in G.theta 0..G.theta G.M,‖g t‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ,MeasureTheory.L2.inner_def,← integral_re]
    · rw [intervalIntegral.integral_of_le (s_full_interval G).le]
      rw [← uIoc_of_le (s_full_interval G).le]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with t ht
      rw [ht,inner_self_eq_norm_sq_to_K]
      change ((‖g t‖:ℂ)^2).re=‖g t‖^2
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
    · exact MeasureTheory.L2.integrable_inner _ _
  unfold sNorm sEnergy
  rw [← hh,Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)]

theorem s_sample_norm_compare (G : SGrid) (g : ℝ→ℂ)
    (hperiod : Function.Periodic g (2*Real.pi))
    (hg : AbsolutelyContinuousOnInterval g (G.theta 0) (G.theta G.M))
    (h2 : IntervalIntegrable (fun t=>‖deriv g t‖^2) volume (G.theta 0) (G.theta G.M)) :
    sNorm G g-sDelta G/Real.pi*sNorm G (deriv g)≤Real.sqrt (sSampleEnergy G g) ∧
    Real.sqrt (sSampleEnergy G g)≤sNorm G g+sDelta G/Real.pi*sNorm G (deriv g) := by
  have hGp := s_ac_memLp _ _ g hg
  have hSp := s_step_memLp G g (G.theta 0) (G.theta G.M)
  have hEp := hGp.sub hSp
  have hTri2 := norm_sub_norm_le (hGp.toLp g) (hSp.toLp (sStep G g))
  have hTri3 := norm_sub_norm_le (hSp.toLp (sStep G g)) (hGp.toLp g)
  rw [norm_sub_rev,← MemLp.toLp_sub hGp hSp] at hTri3
  rw [← MemLp.toLp_sub hGp hSp] at hTri2
  have hC : 0≤Real.sqrt ((2*Real.pi)⁻¹) := Real.sqrt_nonneg _
  have hh2 := mul_le_mul_of_nonneg_left hTri2 hC
  have hh3 := mul_le_mul_of_nonneg_left hTri3 hC
  rw [mul_sub,← s_norm_l2 G g hGp,← s_norm_l2 G _ hSp,← s_norm_l2 G _ hEp] at hh2
  rw [mul_sub,← s_norm_l2 G g hGp,← s_norm_l2 G _ hSp,← s_norm_l2 G _ hEp] at hh3
  have hb := s_step_error G g hg h2
  have he : sNorm G (sStep G g)=Real.sqrt (sSampleEnergy G g) := by unfold sNorm;rw [s_step_energy G g hperiod]
  rw [he] at hh2 hh3
  exact ⟨by linarith,by linarith⟩

def sLift (f : HFun) (t : ℝ) : ℂ := f (t:HCircle)

theorem s_lift_periodic (f : HFun) : Function.Periodic (sLift f) (2*Real.pi) := by
  intro t
  simp [sLift]

theorem s_lift_cont (f : HFun) : Continuous (sLift f) := f.continuous.comp continuous_quotient_mk'

theorem s_lift_recover (a : ℝ) (f : HFun) :
    AddCircle.liftIoc (2*Real.pi) a (sLift f) = (f:HCircle→ℂ) := by
  ext x
  let t: Ioc a (a+2*Real.pi) := AddCircle.equivIoc (2*Real.pi) a x
  have ht : ((t.val:ℝ):HCircle)=x := (AddCircle.equivIoc (2*Real.pi) a).symm_apply_apply x
  rw [← ht,AddCircle.liftIoc_coe_apply t.property]
  rfl

theorem s_coeff_on (G : SGrid) (f : HFun) (k : ℤ) :
    fourierCoeffOn (s_full_interval G) (sLift f) k = fourierCoeff f k := by
  have hb : G.theta 0<G.theta 0+2*Real.pi := by linarith [Real.pi_pos]
  have hh := @fourierCoeff_liftIoc_eq (2*Real.pi) _ (G.theta 0) (sLift f) k
  rw [s_lift_recover] at hh
  have he : fourierCoeffOn (s_full_interval G) (sLift f) k = fourierCoeffOn hb (sLift f) k := by congr 1; exact G.wrap
  exact he.trans hh.symm

theorem s_lift_memLp (a b : ℝ) (f : HFun) :
    MemLp (sLift f) 2 (volume.restrict (uIoc a b)) := by
  letI : IsFiniteMeasure (volume.restrict (uIoc a b)) := by rw [uIoc];infer_instance
  exact MemLp.of_bound (s_lift_cont f).aestronglyMeasurable ‖f‖ (ae_of_all _ (fun t=>f.norm_coe_le_norm (t:HCircle)))

theorem s_energy_parseval (G : SGrid) (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    sEnergy G (sLift f)=∑ k∈hFreqs n,‖fourierCoeff f k‖^2 := by
  have hL := s_lift_memLp (G.theta 0) (G.theta G.M) f
  rw [uIoc_of_le (s_full_interval G).le] at hL
  have hp := hasSum_sq_fourierCoeffOn (s_full_interval G) hL
  simp_rw [s_coeff_on G f] at hp
  rw [G.wrap,add_sub_cancel_left,smul_eq_mul] at hp
  have hs : HasSum (fun k:ℤ=>‖fourierCoeff f k‖^2) (∑ k∈hFreqs n,‖fourierCoeff f k‖^2) :=
    hasSum_sum_of_ne_finset_zero (fun k hk=>by rw [h_trig_coeff_zero n f hf k (lt_of_not_ge (by rwa [h_freqs_mem] at hk)),norm_zero,zero_pow (by decide)])
  have he := hp.unique hs
  unfold sEnergy
  rw [G.wrap]
  exact he

def sDeriv (n : ℕ) (f : HFun) : HFun :=
  ∑ k∈hFreqs n,((Complex.I*(k:ℂ))*fourierCoeff f k) • hFourier k

theorem s_deriv_mem (n : ℕ) (f : HFun) : sDeriv n f∈hTrig n := by
  apply (hTrig n).sum_mem
  intro k hk
  exact (hTrig n).smul_mem _ (h_fourier_mem _ _ ((h_freqs_mem n k).mp hk))

theorem s_deriv_eval (n : ℕ) (f : HFun) (hf : f∈hTrig n) (t : ℝ) :
    HasDerivAt (sLift f) (sLift (sDeriv n f) t) t := by
  have hf' : sLift f=(fun x:ℝ=>∑ k∈hFreqs n,fourierCoeff f k*hFourier k (x:HCircle)) := by
    funext x
    unfold sLift
    nth_rw 1 [d_trig_sum n f hf]
    simp [ContinuousMap.coe_sum,Finset.sum_apply,smul_eq_mul]
  rw [hf']
  have hd (k:ℤ) : HasDerivAt (fun x:ℝ=>fourierCoeff f k*hFourier k (x:HCircle))
      (((Complex.I*(k:ℂ))*fourierCoeff f k)*hFourier k (t:HCircle)) t := by
    have h:= hasDerivAt_fourier (2*Real.pi) k t
    have he : (2:ℂ)*(Real.pi:ℂ)*Complex.I*(k:ℂ)/((2*Real.pi:ℝ):ℂ)=Complex.I*(k:ℂ) := by push_cast;field_simp [Real.pi_ne_zero]
    rw [he] at h
    convert h.const_mul (fourierCoeff f k) using 1
    ring
  have h := HasDerivAt.fun_sum (u:=hFreqs n) (fun k _=>hd k)
  convert h using 1
  simp [sLift,sDeriv,ContinuousMap.coe_sum,Finset.sum_apply,smul_eq_mul]

theorem s_trig_ac (n : ℕ) (f : HFun) (hf : f∈hTrig n) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (sLift f) a b := by
  have h : LipschitzWith ‖sDeriv n f‖₊ (sLift f) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t=>(s_deriv_eval n f hf t).differentiableAt)
    intro t
    rw [(s_deriv_eval n f hf t).deriv]
    exact_mod_cast (sDeriv n f).norm_coe_le_norm (t:HCircle)
  exact h.lipschitzOnWith.absolutelyContinuousOnInterval

theorem s_deriv_coeff (n : ℕ) (f : HFun) (k : ℤ) (hk:k∈hFreqs n) :
    fourierCoeff (sDeriv n f) k=(Complex.I*(k:ℂ))*fourierCoeff f k := by
  change hCoeffLM k (sDeriv n f)=_
  unfold sDeriv
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  rw [Finset.sum_eq_single k (fun j hj hjk=>?_) (fun h=>False.elim (h hk))]
  · change _*fourierCoeff (hFourier k) k=_
    rw [fourierCoeff_fourier,Pi.single_eq_same,mul_one]
  · change _*fourierCoeff (hFourier j) k=0
    rw [fourierCoeff_fourier,Pi.single_eq_of_ne (Ne.symm hjk),mul_zero]

theorem s_deriv_energy (G : SGrid) (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    sEnergy G (deriv (sLift f))≤(n:ℝ)^2*sEnergy G (sLift f) := by
  rw [show deriv (sLift f)=sLift (sDeriv n f) from funext fun t=>(s_deriv_eval n f hf t).deriv,
    s_energy_parseval G n _ (s_deriv_mem n f),s_energy_parseval G n f hf,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [s_deriv_coeff n f k hk,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := (h_freqs_mem n k).mp hk
  exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← Int.cast_abs,← Nat.cast_natAbs];exact_mod_cast h) 2

theorem s_deriv_norm (G : SGrid) (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    sNorm G (deriv (sLift f))≤(n:ℝ)*sNorm G (sLift f) := by
  have h := Real.sqrt_le_sqrt (s_deriv_energy G n f hf)
  unfold sNorm
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at h

/-- Math Workspace anchor: h-20bac04fbb7aeb6d
实际 AC 周期 g、L² 导数的最大空隙采样误差≤Δ/π·‖g′‖₂，所有真实次数 n 三角多项式的带权采样范数同时满足 (1−nΔ/π)‖p‖₂ 和 (1+nΔ/π)‖p‖₂ 界，严格小间隔保证单射。 -/
theorem s_trig_sampling (G : SGrid) (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    (1-(n:ℝ)*sDelta G/Real.pi)*sNorm G (sLift f)≤Real.sqrt (sSampleEnergy G (sLift f)) ∧
    Real.sqrt (sSampleEnergy G (sLift f))≤(1+(n:ℝ)*sDelta G/Real.pi)*sNorm G (sLift f) := by
  have h2 : IntervalIntegrable (fun t=>‖deriv (sLift f) t‖^2) volume (G.theta 0) (G.theta G.M) := by
    rw [show deriv (sLift f)=sLift (sDeriv n f) from funext fun t=>(s_deriv_eval n f hf t).deriv]
    exact ((s_lift_cont _).norm.pow _).intervalIntegrable (μ:=volume) _ _
  have ⟨hL,hR⟩ := s_sample_norm_compare G _ (s_lift_periodic f) (s_trig_ac n f hf _ _) h2
  have hd := mul_le_mul_of_nonneg_left (s_deriv_norm G n f hf) (div_nonneg (s_delta_pos G).le Real.pi_pos.le)
  rw [show sDelta G/Real.pi*((n:ℝ)*sNorm G (sLift f))=(n:ℝ)*sDelta G/Real.pi*sNorm G (sLift f) by ring] at hd
  constructor <;> linarith

theorem s_trig_norm_pos (G : SGrid) (n : ℕ) (f : HFun) (hf : f∈hTrig n) (h0 : f≠0) :
    0<sNorm G (sLift f) := by
  have hs := d_trig_sum n f hf
  have he : ∃ k∈hFreqs n, fourierCoeff f k≠0 := by
    by_contra! h
    apply h0
    rw [hs]
    exact Finset.sum_eq_zero (fun k hk=>by rw [h k hk,zero_smul])
  obtain ⟨k,hk,hk0⟩ := he
  unfold sNorm
  rw [s_energy_parseval G n f hf]
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun k _=>sq_nonneg _) ⟨k,hk,pow_pos (norm_pos_iff.mpr hk0) _⟩)

theorem s_small_gap_inj (G : SGrid) (n : ℕ) (hn : 0<n) (hgap : sDelta G<Real.pi/(n:ℝ))
    (p q : HFun) (hp : p∈hTrig n) (hq:q∈hTrig n)
    (he : ∀ j<G.M,p (G.theta j:HCircle)=q (G.theta j:HCircle)) : p=q := by
  by_contra! h
  let f:=p-q
  have hf : f∈hTrig n := (hTrig n).sub_mem hp hq
  have h0 : f≠0 := sub_ne_zero.mpr h
  have hS : sSampleEnergy G (sLift f)=0 := by
    unfold sSampleEnergy
    exact Finset.sum_eq_zero (fun j hj=>by simp [sLift,f,he j (Finset.mem_range.mp hj)])
  have hL := (s_trig_sampling G n f hf).1
  rw [hS,Real.sqrt_zero] at hL
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hd : (n:ℝ)*sDelta G<Real.pi := by rw [mul_comm]; exact (lt_div_iff₀ hnR).mp hgap
  have hd' : 0<1-(n:ℝ)*sDelta G/Real.pi := by
    have h : (n:ℝ)*sDelta G/Real.pi<1 := (div_lt_iff₀ Real.pi_pos).mpr (by simpa using hd)
    linarith
  exact (not_lt_of_ge hL) (mul_pos hd' (s_trig_norm_pos G n f hf h0))

theorem s_disk_degree (n : ℕ) (f : HFun) : (dDisk n f 1).natDegree≤2*n := by
  unfold dDisk
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hb := (h_freqs_mem n k).mp hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  simp only [Polynomial.natDegree_X_pow,one_mul]
  omega

theorem s_exp_injOn (G : SGrid) :
    Set.InjOn (fun j:ℕ=>Complex.exp ((G.theta j:ℂ)*Complex.I)) (Finset.range G.M : Set ℕ) := by
  intro i hi j hj he
  dsimp only at he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hh : Complex.exp (((G.theta i:ℂ)-(G.theta j:ℂ))*Complex.I)=1 := by
    rw [sub_mul,Complex.exp_sub,he,div_self (Complex.exp_ne_zero _)]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hh
  have hreal : G.theta i-G.theta j=(k:ℝ)*(2*Real.pi) := by
    have h := congrArg Complex.im hk
    simpa [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.mul_re] using h
  have hlo : -(2*Real.pi)<G.theta i-G.theta j := by
    have h1 := s_theta_mono G (show 0 ≤ i by omega) hi'.le
    have h2 := s_theta_strict G hj' le_rfl
    rw [G.wrap] at h2
    linarith
  have hhi : G.theta i-G.theta j<2*Real.pi := by
    have h1 := s_theta_strict G hi' le_rfl
    have h2 := s_theta_mono G (show 0 ≤ j by omega) hj'.le
    rw [G.wrap] at h1
    linarith
  have hki : k=0 := by
    have h1 : (-1:ℝ)<(k:ℝ) := by
      apply (lt_of_mul_lt_mul_right _ (show 0≤2*Real.pi by positivity))
      linarith
    have h2 : (k:ℝ)<1 := by
      apply (lt_of_mul_lt_mul_right _ (show 0≤2*Real.pi by positivity))
      linarith
    exact_mod_cast (show k=0 by
      have h1' : (-1:ℤ)<k := by exact_mod_cast h1
      have h2' : k<1 := by exact_mod_cast h2
      omega)
  rw [hki,Int.cast_zero,zero_mul] at hreal
  have hθ := sub_eq_zero.mp hreal
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact (ne_of_lt (s_theta_strict G h hj'.le)) hθ
  · exact (ne_of_gt (s_theta_strict G h hi'.le)) hθ

/-- Math Workspace anchor: h-4de048c9e33e793b
任意一圈不同的 M≥2n+1 节点，对 n 次三角多项式的样本映射必单射，不要求最大空隙。 -/
theorem s_many_nodes_inj (G : SGrid) (n : ℕ) (hM : 2*n<G.M)
    (f : HFun) (hf : f∈hTrig n) (hzero : ∀ j<G.M, f (G.theta j:HCircle)=0) : f=0 := by
  let p:=dDisk n f 1
  have hp : p=0 := by
    by_contra hne
    let R:Finset ℂ := (Finset.range G.M).image (fun j=>Complex.exp ((G.theta j:ℂ)*Complex.I))
    have hcard : R.card=G.M := by rw [Finset.card_image_of_injOn (s_exp_injOn G),Finset.card_range]
    have hsub : R⊆p.roots.toFinset := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hne]
      change (dDisk n f 1).eval (Complex.exp ((G.theta j:ℂ)*Complex.I))=0
      rw [← mul_one ((G.theta j:ℂ)*Complex.I),← Int.cast_one,d_disk_identity n f 1 (Or.inl rfl),d_complex_real n f hf,hzero j (Finset.mem_range.mp hj),mul_zero]
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    rw [hcard] at hc
    exact (not_le_of_gt hM) (hc.trans (s_disk_degree n f))
  ext x
  induction x using Quotient.inductionOn with
  | _ t =>
    have hh := d_disk_identity n f 1 (Or.inl rfl) (t:ℂ)
    change p.eval _ = _ at hh
    rw [hp,Polynomial.eval_zero,d_complex_real n f hf] at hh
    exact ((mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _)))

theorem s_many_nodes_pair_inj (G : SGrid) (n : ℕ) (hM : 2*n<G.M)
    (f g : HFun) (hf : f∈hTrig n) (hg : g∈hTrig n)
    (he : ∀ j<G.M,f (G.theta j:HCircle)=g (G.theta j:HCircle)) : f=g := by
  apply sub_eq_zero.mp
  exact s_many_nodes_inj G n hM (f-g) ((hTrig n).sub_mem hf hg) (fun j hj=>by rw [ContinuousMap.sub_apply,he j hj,sub_self])

def sEqual (M : ℕ) (hM : 2≤M) : SGrid where
  M:=M
  size:=hM
  theta j := 2*Real.pi*(j:ℝ)/(M:ℝ)
  ordered j _ := by
    have hMp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
    apply div_lt_div_of_pos_right _ hMp
    gcongr;norm_num
  wrap := by
    have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
    simp
    field_simp

theorem s_equal_gap (M : ℕ) (hM : 2≤M) (j : ℕ) : sGap (sEqual M hM) j=2*Real.pi/(M:ℝ) := by
  unfold sGap sEqual
  push_cast
  ring

theorem s_equal_delta (M : ℕ) (hM : 2≤M) : sDelta (sEqual M hM)=2*Real.pi/(M:ℝ) := by
  apply le_antisymm
  · unfold sDelta
    apply Finset.sup'_le
    intro j _
    exact (s_equal_gap M hM j).le
  · rw [← s_equal_gap M hM 0]
    exact s_gap_le (sEqual M hM) (j:=0) (by change 0<M;omega)

theorem s_equal_weights (M : ℕ) (hM : 2≤M) (j : ℕ) : sWeight (sEqual M hM) j=1/(M:ℝ) := by
  unfold sWeight
  rw [s_equal_gap,s_equal_gap]
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  field_simp [Real.pi_ne_zero]
  ring

theorem s_uniform_factors (M n : ℕ) (hM : 2≤M) :
    (1-(n:ℝ)*sDelta (sEqual M hM)/Real.pi)=1-2*(n:ℝ)/(M:ℝ) ∧
    (1+(n:ℝ)*sDelta (sEqual M hM)/Real.pi)=1+2*(n:ℝ)/(M:ℝ) := by
  rw [s_equal_delta]
  constructor <;> field_simp [Real.pi_ne_zero]

/-- Math Workspace anchor: h-1f798e1ab7e1fdef
对每个 n≥1，确有 M=2n 等距样本、最大空隙恰 π/n，而真非零 sin(nθ) 的所有样本为零。 -/
theorem s_critical_gap_example (n : ℕ) (hn : 0<n) :
    ∃ G:SGrid, G.M=2*n ∧ sDelta G=Real.pi/(n:ℝ) ∧
      ∃ p:HFun,p∈hTrig n ∧ p≠0 ∧ (∀ j<G.M,p (G.theta j:HCircle)=0) := by
  let G:=sEqual (2*n) (by omega)
  refine ⟨G,rfl,?_,dSinMode n,d_sin_mem n,?_,?_⟩
  · rw [s_equal_delta]
    push_cast
    ring
  · intro he
    have h:=d_sin_norm n hn
    rw [he,norm_zero] at h
    norm_num at h
  · intro j hj
    rw [d_sin_lift]
    change (Real.sin ((n:ℝ)*(2*Real.pi*(j:ℝ)/(2*n:ℕ):ℝ)):ℂ)=0
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    rw [show (n:ℝ)*(2*Real.pi*(j:ℝ)/(2*n:ℕ):ℝ)=(j:ℝ)*Real.pi by push_cast;field_simp]
    rw [Real.sin_nat_mul_pi,Complex.ofReal_zero]

/-- Math Workspace anchor: h-a4fe7891c9d920a7
真实 u(t)=sin(πt/(2h)) 的平方积分 h/2、导数平方积分 (π/(2h))²h/2，原锐系数不能缩小。 -/
theorem s_sharp_sin_integrals (h : ℝ) (hh : 0<h) :
    (∫ t in 0..h,Real.sin (Real.pi/(2*h)*t)^2)=h/2 ∧
    (∫ t in 0..h,deriv (fun x:ℝ=>Real.sin (Real.pi/(2*h)*x)) t^2)=(Real.pi/(2*h))^2*(h/2) := by
  let c:=Real.pi/(2*h)
  have hc : 0<c := by dsimp[c];positivity
  have hch : c*h=Real.pi/2 := by dsimp[c];field_simp
  have hs : (∫ t in 0..h,Real.sin (c*t)^2)=h/2 := by
    have he := intervalIntegral.integral_comp_mul_left (f:=fun t=>Real.sin t^2) hc.ne' (a:=0) (b:=h)
    dsimp only at he
    rw [mul_zero, hch] at he
    rw [integral_sin_sq,Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,Real.cos_pi_div_two] at he
    change _=_ at he
    rw [he,smul_eq_mul]
    dsimp[c];field_simp;ring
  have hcos : (∫ t in 0..h,Real.cos (c*t)^2)=h/2 := by
    have he := intervalIntegral.integral_comp_mul_left (f:=fun t=>Real.cos t^2) hc.ne' (a:=0) (b:=h)
    dsimp only at he
    rw [mul_zero,hch,integral_cos_sq,Real.sin_zero,Real.cos_zero,Real.sin_pi_div_two,Real.cos_pi_div_two] at he
    change _=_ at he
    rw [he,smul_eq_mul]
    dsimp[c];field_simp;ring
  refine ⟨hs,?_⟩
  have hd (t:ℝ) : deriv (fun x:ℝ=>Real.sin (c*x)) t=c*Real.cos (c*t) := by
    have h := (Real.hasDerivAt_sin (c*t)).comp t ((hasDerivAt_id t).const_mul c)
    simpa only [Function.comp_def,id_eq,mul_one,one_mul,mul_comm] using h.deriv
  change (∫ t in 0..h,deriv (fun x:ℝ=>Real.sin (c*x)) t^2)=c^2*(h/2)
  simp_rw [hd,mul_pow]
  rw [intervalIntegral.integral_const_mul,hcos]

theorem s_sharp_constant (h : ℝ) (hh : 0<h) (C : ℝ)
    (hC : (∫ t in 0..h,Real.sin (Real.pi/(2*h)*t)^2)≤C*(∫ t in 0..h,deriv (fun x:ℝ=>Real.sin (Real.pi/(2*h)*x)) t^2)) :
    (2*h/Real.pi)^2≤C := by
  rw [(s_sharp_sin_integrals h hh).1,(s_sharp_sin_integrals h hh).2] at hC
  have hpos : 0<(Real.pi/(2*h))^2*(h/2) := by positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = h/2 := by field_simp [Real.pi_ne_zero,hh.ne']
    _ ≤ _ := hC

theorem s_equal_geo (M : ℕ) (hM : 2≤M) (k : ℤ) (j : ℕ) :
    hFourier k ((sEqual M hM).theta j:HCircle)=
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/(M:ℂ)))^j := by
  rw [h_fourier_lift,← Complex.exp_nat_mul]
  simp only [sEqual]
  congr 1
  push_cast
  ring

theorem s_equal_roots_sum (M : ℕ) (hM : 2≤M) (k : ℤ) (hk : k.natAbs<M) :
    ∑ j∈Finset.range M,hFourier k ((sEqual M hM).theta j:HCircle)=if k=0 then (M:ℂ) else 0 := by
  split_ifs with hk0
  · subst k;simp
  · let z:=Complex.exp (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)/(M:ℂ))
    have hM0 : (M:ℂ)≠0 := by exact_mod_cast (show M≠0 by omega)
    have hzpow : z^M=1 := by
      unfold z
      rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
      refine ⟨k,?_⟩
      field_simp
    have hzne : z≠1 := by
      intro hz
      obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp hz
      have he := (div_eq_iff hM0).mp hl
      have h := congrArg Complex.im he
      simp [Complex.mul_im,Complex.mul_re] at h
      have hkR : (k:ℝ)=(l:ℝ)*(M:ℝ) := by
        apply mul_right_cancel₀ (show (2:ℝ)*Real.pi≠0 by positivity)
        linarith
      have hki : -(M:ℤ)<k ∧ k<(M:ℤ) := by omega
      have hkl : k=l*(M:ℤ) := by exact_mod_cast hkR
      have hmpos : (0:ℤ)<M := by exact_mod_cast (show 0<M by omega)
      have hml : l≠0 := by intro h;rw [h,zero_mul] at hkl;exact hk0 hkl
      rcases lt_or_gt_of_ne hml with hneg|hpos
      · have hll : l≤-1 := by omega
        have hle := mul_le_mul_of_nonneg_right hll hmpos.le
        rw [← hkl,neg_one_mul] at hle
        exact (not_le_of_gt hki.1) hle
      · have hll : 1≤l := by omega
        have hle := mul_le_mul_of_nonneg_right hll hmpos.le
        rw [← hkl,one_mul] at hle
        exact (not_le_of_gt hki.2) hle
    simp_rw [s_equal_geo]
    change (∑ j∈Finset.range M,z^j)=0
    have hh:=geom_sum_mul z M
    rw [hzpow,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hzne)

theorem s_trig_energy_expand (n : ℕ) (f : HFun) (hf : f∈hTrig n) (x : HCircle) :
    (‖f x‖^2:ℝ) = ((∑ k∈hFreqs n,∑ l∈hFreqs n,
       fourierCoeff f k*star (fourierCoeff f l)*hFourier (k-l) x)).re := by
  have he : f x=∑ k∈hFreqs n,fourierCoeff f k*hFourier k x := by
    nth_rw 1 [d_trig_sum n f hf]
    simp [ContinuousMap.coe_sum,Finset.sum_apply,smul_eq_mul]
  calc
    _ = (f x*star (f x)).re := by
      change _=(f x*(starRingEnd ℂ) (f x)).re
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    _ = _ := by
      apply congrArg Complex.re
      rw [he,show star (∑ k∈hFreqs n,fourierCoeff f k*hFourier k x)=∑ k∈hFreqs n,star (fourierCoeff f k*hFourier k x) by exact map_sum (starRingEnd ℂ) _ _,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [star_mul]
      calc
        _ = (fourierCoeff f k*star (fourierCoeff f l))*(hFourier k x*star (hFourier l x)) := by ring
        _ = _ := by
          change (fourierCoeff f k*star (fourierCoeff f l))*(hFourier k x*(starRingEnd ℂ) (hFourier l x))=_
          rw [← fourier_neg,← fourier_add,sub_eq_add_neg]

/-- Math Workspace anchor: h-a6661bec8e575f4e
真实 M>2n 等距节点中 w=1/M，最大空隙上下因子恰 1−2n/M 和 1+2n/M；实际离散采样能量恰为全部 Fourier 系数模平方和，等于连续能量。 -/
theorem s_equal_sample_energy (M n : ℕ) (hM : 2≤M) (hlarge : 2*n<M)
    (f : HFun) (hf : f∈hTrig n) :
    sSampleEnergy (sEqual M hM) (sLift f)=∑ k∈hFreqs n,‖fourierCoeff f k‖^2 := by
  let G:=sEqual M hM
  let c : ℤ→ℂ := fourierCoeff f
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have hsum : (∑ j∈Finset.range M,∑ k∈hFreqs n,∑ l∈hFreqs n,c k*star (c l)*hFourier (k-l) (G.theta j:HCircle)) =
      ∑ k∈hFreqs n,∑ l∈hFreqs n,c k*star (c l)*(∑ j∈Finset.range M,hFourier (k-l) (G.theta j:HCircle)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
  have hterm (k : ℤ) (hk:k∈hFreqs n) :
      (∑ l∈hFreqs n,c k*star (c l)*(∑ j∈Finset.range M,hFourier (k-l) (G.theta j:HCircle)))=
        (‖c k‖^2:ℝ)*(M:ℂ) := by
    rw [Finset.sum_eq_single k (fun l hl hlk=>?_) (fun h=>False.elim (h hk))]
    · change c k*star (c k)*(∑ j∈Finset.range M,hFourier (k-k) ((sEqual M hM).theta j:HCircle))=_
      rw [sub_self,s_equal_roots_sum M hM 0 (by simp;omega),if_pos rfl]
      change c k*(starRingEnd ℂ) (c k)*(M:ℂ)=_
      rw [Complex.mul_conj',← Complex.ofReal_pow]
    · have hka := (h_freqs_mem n k).mp hk
      have hla := (h_freqs_mem n l).mp hl
      change c k*star (c l)*(∑ j∈Finset.range M,hFourier (k-l) ((sEqual M hM).theta j:HCircle))=0
      rw [s_equal_roots_sum M hM (k-l) (by omega),if_neg (sub_ne_zero.mpr hlk.symm),mul_zero]
  unfold sSampleEnergy
  change (∑ j∈Finset.range M,sWeight G j*‖f (G.theta j:HCircle)‖^2)=_
  simp_rw [show ∀ j, sWeight G j=1/(M:ℝ) from fun j=>s_equal_weights M hM j,← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _=>s_trig_energy_expand n f hf (G.theta j:HCircle)),← Complex.re_sum]
  change 1/(M:ℝ)*(∑ j∈Finset.range M,∑ k∈hFreqs n,∑ l∈hFreqs n,c k*star (c l)*hFourier (k-l) (G.theta j:HCircle)).re=_
  rw [hsum,Finset.sum_congr rfl (fun k hk=>hterm k hk),Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,← Finset.sum_mul]
  field_simp
  rfl

theorem s_equal_parseval (M n : ℕ) (hM : 2≤M) (hlarge : 2*n<M) (f : HFun) (hf : f∈hTrig n) :
    sSampleEnergy (sEqual M hM) (sLift f)=sEnergy (sEqual M hM) (sLift f) := by
  rw [s_equal_sample_energy M n hM hlarge f hf,s_energy_parseval _ n f hf]

def sThree (η : ℝ) (hη : 0<η) (hηπ : η<Real.pi) : SGrid where
  M:=3
  size:=by decide
  theta j := if j=0 then 0 else if j=1 then Real.pi else if j=2 then Real.pi+η else 2*Real.pi
  ordered j hj := by
    interval_cases j <;> norm_num <;> linarith [Real.pi_pos]
  wrap := by norm_num

theorem s_three_sine_energy (η : ℝ) (hη : 0<η) (hηπ : η<Real.pi) :
    sSampleEnergy (sThree η hη hηπ) (sLift (dSinMode 1))=Real.sin η^2/4 ∧
    sEnergy (sThree η hη hηπ) (sLift (dSinMode 1))=1/2 := by
  let G:=sThree η hη hηπ
  have h₀ : sLift (dSinMode 1) (G.theta 0)=0 := by
    change dSinMode 1 ((0:ℝ):HCircle)=0
    rw [d_sin_lift,mul_zero,Real.sin_zero,Complex.ofReal_zero]
  have h₁ : sLift (dSinMode 1) (G.theta 1)=0 := by
    change dSinMode 1 (Real.pi:HCircle)=0
    rw [d_sin_lift,Nat.cast_one,one_mul,Real.sin_pi,Complex.ofReal_zero]
  have h₂ : sLift (dSinMode 1) (G.theta 2)=(-Real.sin η:ℝ) := by
    change dSinMode 1 ((Real.pi+η:ℝ):HCircle)=_
    rw [d_sin_lift,Nat.cast_one,one_mul,Real.sin_add,Real.sin_pi,Real.cos_pi,zero_mul,neg_one_mul,zero_add]
  have hw : sWeight G 2=1/4 := by unfold sWeight sGap sPrev G sThree; norm_num;field_simp [Real.pi_ne_zero];ring
  constructor
  · change sSampleEnergy G _=_
    unfold sSampleEnergy
    change (∑ j∈Finset.range 3,sWeight G j*‖sLift (dSinMode 1) (G.theta j)‖^2)=_
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₀,h₁,h₂,hw,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add,Complex.norm_real,Real.norm_eq_abs,abs_neg,sq_abs]
    ring
  · change sEnergy G _=_
    unfold sEnergy
    change (2*Real.pi)⁻¹*(∫ t in 0..2*Real.pi,‖sLift (dSinMode 1) t‖^2)=_
    simp_rw [sLift,d_sin_lift,Nat.cast_one,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [integral_sin_sq,Real.sin_zero,Real.cos_zero,Real.sin_two_pi,Real.cos_two_pi]
    field_simp [Real.pi_ne_zero]
    ring

theorem s_three_injective (η : ℝ) (hη : 0<η) (hηπ : η<Real.pi) (f g : HFun)
    (hf : f∈hTrig 1) (hg : g∈hTrig 1)
    (h : ∀ j<(sThree η hη hηπ).M,f ((sThree η hη hηπ).theta j:HCircle)=g ((sThree η hη hηπ).theta j:HCircle)) :
    f=g := s_many_nodes_pair_inj _ 1 (by change 2*1<3;decide) f g hf hg h

/-- Math Workspace anchor: h-67148d9aae93ceaf
真实节点 0,π,π+η，0<η<π，对次数1必单射，但 sin θ 样本能量 sin²η/4，真实连续能量1/2；η→0+ 无统一正下界。 -/
theorem s_three_no_uniform_lower (C : ℝ) (hC : 0<C) :
    ∃ η : ℝ,∃ hη : 0<η,∃ hηπ : η<Real.pi,
      sSampleEnergy (sThree η hη hηπ) (sLift (dSinMode 1)) < C*sEnergy (sThree η hη hηπ) (sLift (dSinMode 1)) := by
  let η:=min (Real.pi/2) (Real.sqrt C/2)
  have hη : 0<η := lt_min (by positivity) (by positivity)
  have hηπ : η<Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨η,hη,hηπ,?_⟩
  rw [(s_three_sine_energy η hη hηπ).1,(s_three_sine_energy η hη hηπ).2]
  have hsin : abs (Real.sin η)≤η := by simpa [abs_of_pos hη] using (Real.abs_sin_le_abs (x:=η))
  have hηC : η≤Real.sqrt C/2 := min_le_right _ _
  have hsq : Real.sin η^2≤(Real.sqrt C/2)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsin.trans hηC) 2
  rw [div_pow,Real.sq_sqrt hC.le] at hsq
  linarith

theorem s_three_ratio_limit :
    Tendsto (fun η:ℝ=>Real.sin η^2/2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun η:ℝ=>Real.sin η^2/2) 0 := by fun_prop
  simpa [ContinuousAt] using hc.tendsto.mono_left nhdsWithin_le_nhds

def sSix : SGrid where
  M:=6
  size:=by decide
  theta j := if j=1 then 5*Real.pi/12 else (j:ℝ)*Real.pi/3
  ordered j hj := by interval_cases j <;> norm_num <;> linarith [Real.pi_pos]
  wrap := by norm_num;ring

theorem s_six_gaps (j : ℕ) (hj : j<6) :
    sGap sSix j=if j=0 then 5*Real.pi/12 else if j=1 then Real.pi/4 else Real.pi/3 := by
  interval_cases j <;> norm_num [sGap,sSix] <;> ring

theorem s_six_delta : sDelta sSix=5*Real.pi/12 := by
  apply le_antisymm
  · unfold sDelta
    apply Finset.sup'_le
    intro j hj
    rw [s_six_gaps j (Finset.mem_range.mp hj)]
    split_ifs <;> linarith [Real.pi_pos]
  · rw [← show sGap sSix 0=5*Real.pi/12 by rw [s_six_gaps 0 (by decide)];simp]
    exact s_gap_le sSix (by decide : 0<sSix.M)

/-- Math Workspace anchor: h-159d54391cb11db4
实际六节点仅将第1点右移 π/12，前两间隔5π/12和π/4、其余π/3，六个精确权重(3/16,1/6,7/48,1/6,1/6,1/6)，最大空隙5π/12，n=2 的界因子1/6和11/6。 -/
theorem s_six_weights (j : ℕ) (hj : j<6) :
    sWeight sSix j=if j=0 then 3/16 else if j=2 then 7/48 else 1/6 := by
  interval_cases j <;> norm_num [sWeight,sGap,sPrev,sSix] <;> field_simp [Real.pi_ne_zero] <;> ring

theorem s_six_factors :
    1-(2:ℝ)*sDelta sSix/Real.pi=1/6 ∧ 1+(2:ℝ)*sDelta sSix/Real.pi=11/6 := by
  rw [s_six_delta]
  constructor <;> field_simp [Real.pi_ne_zero] <;> ring

theorem s_cell_cover (G : SGrid) {t : ℝ} (ht : t∈Ioc (G.theta 0) (G.theta G.M)) :
    ∃ j<G.M,t∈Ioc (G.theta j) (G.theta (j+1)) := by
  have h : ∀ m≤G.M,t≤G.theta m → ∃ j<m,t∈Ioc (G.theta j) (G.theta (j+1)) := by
    intro m
    induction m with
    | zero => intro _ hh; exact (not_le_of_gt ht.1 hh).elim
    | succ m ih =>
      intro hm htm
      by_cases hm' : t≤G.theta m
      · obtain ⟨j,hj,h⟩ := ih (by omega) hm'
        exact ⟨j,by omega,h⟩
      · exact ⟨m,by omega,⟨lt_of_not_ge hm',htm⟩⟩
  exact h G.M le_rfl ht.2

theorem s_step_const_on_period (G : SGrid) (g : ℝ→ℂ) (c : ℂ)
    (hg : ∀ j≤G.M,g (G.theta j)=c) (t : ℝ) (ht : t∈Ioc (G.theta 0) (G.theta G.M)) :
    sStep G g t=c := by
  obtain ⟨j,hj,h⟩ := s_cell_cover G ht
  by_cases hmid : t≤sMid G j
  · rw [s_step_left_eval G g hj ⟨h.1,hmid⟩,hg j hj.le]
  · rw [s_step_right_eval G g hj ⟨lt_of_not_ge hmid,h.2⟩,hg (j+1) (by omega)]

def sCircleStep (G : SGrid) (g : ℝ→ℂ) : HCircle→ℂ :=
  AddCircle.liftIoc (2*Real.pi) (G.theta 0) (sStep G g)

theorem s_circle_step_const (G : SGrid) (g : ℝ→ℂ) (c : ℂ)
    (hg : ∀ j≤G.M,g (G.theta j)=c) : sCircleStep G g=fun _=>c := by
  ext x
  let t : Ioc (G.theta 0) (G.theta 0+2*Real.pi) := AddCircle.equivIoc (2*Real.pi) (G.theta 0) x
  have ht : ((t.val:ℝ):HCircle)=x := (AddCircle.equivIoc (2*Real.pi) (G.theta 0)).symm_apply_apply x
  rw [← ht,sCircleStep,AddCircle.liftIoc_coe_apply t.property]
  exact s_step_const_on_period G g c hg t (by rw [G.wrap];exact t.property)

theorem s_alias_values (M : ℕ) (hM : 2≤M) (j : ℕ) :
    sLift (hFourier (M:ℤ)) ((sEqual M hM).theta j)=1 := by
  rw [sLift,h_fourier_lift]
  simp only [sEqual]
  have hM0 : (M:ℂ)≠0 := by exact_mod_cast (show M≠0 by omega)
  rw [show Complex.I*((M:ℤ):ℂ)*((2*Real.pi*(j:ℝ)/(M:ℝ):ℝ):ℂ)=(j:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast;field_simp]
  rw [Complex.exp_nat_mul]
  rw [Complex.exp_two_pi_mul_I,one_pow]

theorem s_alias_step (M : ℕ) (hM : 2≤M) :
    sCircleStep (sEqual M hM) (sLift (hFourier (M:ℤ)))=fun _=>1 :=
  s_circle_step_const _ _ _ (fun j _=>s_alias_values M hM j)

theorem s_alias_deriv_norm (M : ℕ) (hM : 2≤M) : sNorm (sEqual M hM) (deriv (sLift (hFourier (M:ℤ))))=(M:ℝ) := by
  have hd (t:ℝ) : deriv (sLift (hFourier (M:ℤ))) t=Complex.I*(M:ℂ)*hFourier (M:ℤ) (t:HCircle) := by
    have h := (hasDerivAt_fourier (2*Real.pi) (M:ℤ) t).deriv
    change deriv (sLift (hFourier (M:ℤ))) t = _ at h
    rw [h]
    push_cast
    field_simp [Real.pi_ne_zero]
  unfold sNorm sEnergy
  simp_rw [hd,norm_mul,Complex.norm_I,Complex.norm_natCast,fourier_apply,Circle.norm_coe,mul_one,one_mul]
  rw [intervalIntegral.integral_const,smul_eq_mul,(sEqual M hM).wrap,add_sub_cancel_left]
  rw [inv_mul_cancel_left₀ (by positivity : 2*Real.pi≠0),Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Math Workspace anchor: h-9abeb1e01e1a56c8
真实 M≥2 等距点的 g=e^{iMθ} 在所有样本等于1，实际周期分段常数 Sg≡1，归一化误差范数√2、导数范数 M，原界右侧恰为2。 -/
theorem s_alias_error (M : ℕ) (hM : 2≤M) :
    sNorm (sEqual M hM) (sLift (hFourier (M:ℤ))-sStep (sEqual M hM) (sLift (hFourier (M:ℤ))))=Real.sqrt 2 := by
  let G:=sEqual M hM
  let f:=hFourier (M:ℤ)-(1:HFun)
  have hf : f∈hTrig M := (hTrig M).sub_mem (h_fourier_mem M (M:ℤ) (by simp)) (h_trig_mono (by omega : 0≤M) h_trig_one)
  have hstep : ∀ t∈uIoc (G.theta 0) (G.theta G.M), sStep G (sLift (hFourier (M:ℤ))) t=1 := by
    intro t ht
    rw [uIoc_of_le (s_full_interval G).le] at ht
    exact s_step_const_on_period G _ 1 (fun j _=>s_alias_values M hM j) t ht
  have he : sEnergy G (sLift (hFourier (M:ℤ))-sStep G (sLift (hFourier (M:ℤ))))=sEnergy G (sLift f) := by
    unfold sEnergy
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    change ‖sLift (hFourier (M:ℤ)) t-sStep G (sLift (hFourier (M:ℤ))) t‖^2=‖sLift f t‖^2
    simp [hstep t ht,sLift,f]
  unfold sNorm
  rw [he,s_energy_parseval G M f hf]
  congr 1
  have hh (k : ℤ) : fourierCoeff f k=(if k=(M:ℤ) then 1 else 0)-(if k=0 then 1 else 0) := by
    change hCoeffLM k f=_
    unfold f
    rw [map_sub]
    change fourierCoeff (hFourier (M:ℤ)) k-fourierCoeff (1:HFun) k=_
    rw [fourierCoeff_fourier,show (1:HFun)=hFourier 0 by ext x;simp,fourierCoeff_fourier,Pi.single_apply,Pi.single_apply]
  simp_rw [hh]
  have hMne : (M:ℤ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have hs : ({(M:ℤ),0}:Finset ℤ)⊆hFreqs M := by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl <;> apply (h_freqs_mem M _).mpr <;> simp
  rw [← Finset.sum_subset hs (fun k hk hn=>by
    have h1 : k≠(M:ℤ) := by intro h;subst k;exact hn (by simp)
    have h0 : k≠0 := by intro h;subst k;exact hn (by simp)
    simp [h1,h0])]
  rw [Finset.sum_insert (by simpa using hMne),Finset.sum_singleton]
  have hMn : M≠0 := by omega
  norm_num [hMne,Ne.symm hMne,hMn]

theorem s_alias_bound (M : ℕ) (hM : 2≤M) :
    sDelta (sEqual M hM)/Real.pi*sNorm (sEqual M hM) (deriv (sLift (hFourier (M:ℤ))))=2 := by
  rw [s_equal_delta,s_alias_deriv_norm M hM]
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  field_simp [Real.pi_ne_zero,hM0]

end
end MathLibrary.ApproximationTheory.NonuniformSampling
