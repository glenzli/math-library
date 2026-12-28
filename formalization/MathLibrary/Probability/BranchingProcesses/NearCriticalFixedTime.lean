import MathLibrary.Probability.BranchingProcesses.NearCriticalEulerConsistency
import MathLibrary.Probability.BranchingProcesses.CriticalJointForest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- Integrated exponential, in a form also valid at zero drift. -/
noncomputable def near_critical_exp_integral (a t : ℝ) : ℝ :=
  if a=0 then t else (Real.exp (a*t)-1)/a

theorem near_critical_exp_integral_eq_integral (a t : ℝ) :
    near_critical_exp_integral a t=∫ x in 0..t,Real.exp (a*x) := by
  by_cases ha : a=0
  · simp [near_critical_exp_integral,ha]
  · rw [near_critical_exp_integral,if_neg ha]
    have h := intervalIntegral.mul_integral_comp_mul_right (f:=Real.exp) (a:=0) (b:=t) a
    simp only [zero_mul,integral_exp,Real.exp_zero] at h
    rw [show (fun x : ℝ=>Real.exp (x*a))=(fun x=>Real.exp (a*x)) by funext x; rw [mul_comm]] at h
    apply (div_eq_iff ha).mpr
    simpa only [mul_comm] using h.symm

theorem near_critical_exp_integral_zero (a : ℝ) : near_critical_exp_integral a 0=0 := by
  simp [near_critical_exp_integral_eq_integral]

theorem near_critical_exp_integral_pos (a : ℝ) {t : ℝ} (ht : 0<t) :
    0<near_critical_exp_integral a t := by
  by_cases ha : a=0
  · simpa [near_critical_exp_integral,ha] using ht
  rw [near_critical_exp_integral,if_neg ha]
  rcases lt_or_gt_of_ne ha with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos h ht))) h
  · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h ht))) h

theorem near_critical_exp_integral_nonneg (a : ℝ) {t : ℝ} (ht : 0≤t) :
    0≤near_critical_exp_integral a t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h,near_critical_exp_integral_zero]
  · exact (near_critical_exp_integral_pos a h).le

theorem near_critical_exp_integral_add (a s t : ℝ) :
    near_critical_exp_integral a (s+t)=near_critical_exp_integral a s+
      Real.exp (a*s)*near_critical_exp_integral a t := by
  by_cases ha : a=0
  · simp [near_critical_exp_integral,ha]
  · simp only [near_critical_exp_integral,if_neg ha,mul_add,Real.exp_add]
    field_simp
    ring

theorem continuous_near_critical_exp_integral (a : ℝ) :
    Continuous (near_critical_exp_integral a) := by
  by_cases ha : a=0
  · unfold near_critical_exp_integral
    simp only [if_pos ha]
    exact continuous_id
  · unfold near_critical_exp_integral
    simp only [if_neg ha]
    fun_prop

/-- Exact Riccati flow of the near-critical limiting Laplace exponent. -/
noncomputable def near_critical_flow (a b t w : ℝ) : ℝ :=
  w*Real.exp (a*t)/(1+b*near_critical_exp_integral a t*w)

private theorem near_critical_flow_denom_ge_one (a : ℝ) {b t w : ℝ}
    (hb : 0≤b) (ht : 0≤t) (hw : 0≤w) :
    1≤1+b*near_critical_exp_integral a t*w :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb (near_critical_exp_integral_nonneg a ht)) hw)

theorem near_critical_flow_nonneg (a : ℝ) {b t w : ℝ}
    (hb : 0≤b) (ht : 0≤t) (hw : 0≤w) : 0≤near_critical_flow a b t w :=
  div_nonneg (mul_nonneg hw (Real.exp_pos _).le)
    (zero_le_one.trans (near_critical_flow_denom_ge_one a hb ht hw))

theorem near_critical_flow_zero_time (a b w : ℝ) : near_critical_flow a b 0 w=w := by
  simp [near_critical_flow,near_critical_exp_integral_zero]

theorem near_critical_flow_zero_state (a b t : ℝ) : near_critical_flow a b t 0=0 := by
  simp [near_critical_flow]

theorem near_critical_flow_semigroup (a : ℝ) {b s t w : ℝ}
    (hb : 0≤b) (hs : 0≤s) (ht : 0≤t) (hw : 0≤w) :
    near_critical_flow a b (s+t) w =
      near_critical_flow a b t (near_critical_flow a b s w) := by
  let A := 1+b*near_critical_exp_integral a s*w
  let D := 1+b*near_critical_exp_integral a (s+t)*w
  let E := Real.exp (a*s)
  let F := Real.exp (a*t)
  let B := b*near_critical_exp_integral a t
  have hA : A≠0 := ne_of_gt (zero_lt_one.trans_le (near_critical_flow_denom_ge_one a hb hs hw))
  have hD : D≠0 := ne_of_gt (zero_lt_one.trans_le (near_critical_flow_denom_ge_one a hb (add_nonneg hs ht) hw))
  have hD' : D=A+B*(w*E) := by
    dsimp [D,A,B,E]
    rw [near_critical_exp_integral_add]
    ring
  have he : 1+B*(w*E/A)=D/A := by
    rw [hD']
    field_simp [hA]
  unfold near_critical_flow
  rw [mul_add,Real.exp_add]
  change w*(E*F)/D=(w*E/A)*F/(1+B*(w*E/A))
  rw [he]
  field_simp [hA,hD]


/-- On the full nonnegative state line, the exact flow has Lipschitz
constant exp(a t), and hence at most exp(|a|t). -/
theorem near_critical_flow_lipschitz (a : ℝ) {b t v w : ℝ}
    (hb : 0≤b) (ht : 0≤t) (hv : 0≤v) (hw : 0≤w) :
    |near_critical_flow a b t v-near_critical_flow a b t w| ≤
      Real.exp (|a| *t)*|v-w| := by
  let A := 1+b*near_critical_exp_integral a t*v
  let B := 1+b*near_critical_exp_integral a t*w
  have hA : 1≤A := near_critical_flow_denom_ge_one a hb ht hv
  have hB : 1≤B := near_critical_flow_denom_ge_one a hb ht hw
  have hAB : 1≤A*B := by nlinarith
  have hp : 0<A*B := zero_lt_one.trans_le hAB
  have he : near_critical_flow a b t v-near_critical_flow a b t w =
      Real.exp (a*t)*(v-w)/(A*B) := by
    change v*Real.exp (a*t)/A-w*Real.exp (a*t)/B=_
    have hA0 : A≠0 := ne_of_gt (zero_lt_one.trans_le hA)
    have hB0 : B≠0 := ne_of_gt (zero_lt_one.trans_le hB)
    field_simp [hA0,hB0]
    dsimp [A,B]
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hp]
  refine (div_le_self (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hAB).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_abs_self a) ht)) (abs_nonneg _)

theorem near_critical_flow_continuousAt_time (a : ℝ) {b t w : ℝ}
    (hb : 0≤b) (ht : 0≤t) (hw : 0≤w) :
    ContinuousAt (fun s=>near_critical_flow a b s w) t := by
  unfold near_critical_flow
  apply ContinuousAt.div
  · fun_prop
  · exact (continuous_const.add ((continuous_const.mul (continuous_near_critical_exp_integral a)).mul continuous_const)).continuousAt
  · exact ne_of_gt (zero_lt_one.trans_le (near_critical_flow_denom_ge_one a hb ht hw))

private theorem near_critical_exp_scaled_increment (a : ℝ) :
    Tendsto (fun n : ℕ=>(n:ℝ)*(Real.exp (a/(n:ℝ))-1)) atTop (𝓝 a) := by
  let ν : ℕ→Measure ℕ := fun _=>Measure.dirac 0
  have h : Tendsto (fun n=> -near_critical_weight ν (-a) n 0) atTop (𝓝 a) := by
    simpa only [neg_neg] using (near_critical_weight_initial_limit ν (-a)).neg
  refine h.congr ?_
  intro n
  simp [near_critical_weight]
  ring

private theorem near_critical_exp_integral_scaled_increment (a : ℝ) :
    Tendsto (fun n : ℕ=>(n:ℝ)*near_critical_exp_integral a (1/(n:ℝ))) atTop (𝓝 1) := by
  by_cases ha : a=0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
    simp [near_critical_exp_integral,ha,hnR]
  · have h := (near_critical_exp_scaled_increment a).div_const a
    rw [div_self ha] at h
    refine h.congr fun n=>?_
    simp only [near_critical_exp_integral,if_neg ha]
    ring_nf

private theorem near_critical_exp_integral_small_step (a : ℝ) :
    Tendsto (fun n : ℕ=>near_critical_exp_integral a (1/(n:ℝ))) atTop (𝓝 0) := by
  have h := (continuous_near_critical_exp_integral a).continuousAt.tendsto.comp
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  simpa [near_critical_exp_integral_zero] using h

/-- Exact flow is uniformly consistent with the Euler vector field on
each bounded nonnegative state interval. This is established by the
closed fractional-linear expression, not an assumed ODE error bound. -/
theorem near_critical_flow_uniform_consistency (a : ℝ) {b C : ℝ}
    (hb : 0≤b) (hC : 0≤C) :
    ∃ ε : ℕ→ℝ,(∀ n,0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ w∈Set.Icc 0 C,
        |(n:ℝ)*(near_critical_flow a b (1/(n:ℝ)) w-w)-(a*w-b*w^2)| ≤ ε n := by
  let A := fun n : ℕ=>(n:ℝ)*(Real.exp (a/(n:ℝ))-1)
  let B := fun n : ℕ=>(n:ℝ)*b*near_critical_exp_integral a (1/(n:ℝ))
  let I := fun n : ℕ=>near_critical_exp_integral a (1/(n:ℝ))
  let ε := fun n : ℕ=>|A n-a| * C+|B n-b| * C^2+
    (|a| * C+b*C^2)*b*I n*C
  have hI0 (n : ℕ) : 0≤I n := near_critical_exp_integral_nonneg a
    (div_nonneg zero_le_one (Nat.cast_nonneg n))
  have hA : Tendsto A atTop (𝓝 a) := near_critical_exp_scaled_increment a
  have hB : Tendsto B atTop (𝓝 b) := by
    have h := (near_critical_exp_integral_scaled_increment a).mul_const b
    rw [one_mul] at h
    exact h.congr fun n=>by dsimp [B]; ring
  have hI := near_critical_exp_integral_small_step a
  refine ⟨ε,fun n=>by have h0 := hI0 n; dsimp [ε]; positivity,?_,?_⟩
  · have h1 : Tendsto (fun n=>|A n-a| * C) atTop (𝓝 0) := by
      simpa using (hA.sub_const a).abs.mul_const C
    have h2 : Tendsto (fun n=>|B n-b| * C^2) atTop (𝓝 0) := by
      simpa using (hB.sub_const b).abs.mul_const (C^2)
    have h3 : Tendsto (fun n=>(|a| * C+b*C^2)*b*I n*C) atTop (𝓝 0) := by
      simpa [I] using (hI.const_mul ((|a| * C+b*C^2)*b)).mul_const C
    simpa [ε] using (h1.add h2).add h3
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn w hw
    let d := b*I n*w
    have hd : 0≤d := mul_nonneg (mul_nonneg hb (hI0 n)) hw.1
    have hD : 0<1+d := by positivity
    have he : (n:ℝ)*(near_critical_flow a b (1/(n:ℝ)) w-w)-(a*w-b*w^2) =
        ((A n-a)*w+(b-B n)*w^2-(a*w-b*w^2)*d)/(1+d) := by
      unfold near_critical_flow
      change (n:ℝ)*(w*Real.exp (a*(1/(n:ℝ)))/(1+d)-w)-(a*w-b*w^2)=_
      field_simp [hD.ne']
      dsimp [d,A,B,I]
      ring
    rw [he,abs_div,abs_of_pos hD]
    refine (div_le_self (abs_nonneg _) (by linarith)).trans ?_
    have hF : |a*w-b*w^2| ≤ |a| * C+b*C^2 := by
      calc
        _ ≤ |a*w| +|b*w^2| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (a*w) 0 (b*w^2)
        _ = |a| * w+b*w^2 := by
          rw [abs_mul,abs_of_nonneg hw.1,abs_of_nonneg (mul_nonneg hb (sq_nonneg w))]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 _) hb)
    calc
      _ ≤ |(A n-a)*w| +|(b-B n)*w^2| +|(a*w-b*w^2)*d| :=
        (show |_| ≤|((A n-a)*w+(b-B n)*w^2)| +|(a*w-b*w^2)*d| from by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le ((A n-a)*w+(b-B n)*w^2) 0 ((a*w-b*w^2)*d)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = |A n-a| * w+|B n-b| * w^2+|a*w-b*w^2| * d := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hw.1,abs_of_nonneg (sq_nonneg w),
          abs_sub_comm b (B n),abs_of_nonneg hd]
      _ ≤ ε n := by
        apply add_le_add
        · exact add_le_add (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 _) (abs_nonneg _))
        · have hdd : d≤b*I n*C := mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hb (hI0 n))
          calc
            _ ≤ (|a| * C+b*C^2)*(b*I n*C) :=
              mul_le_mul hF hdd hd (by positivity)
            _ = _ := by ring

/-- Entire fixed-window convergence to the exact Riccati flow: the
single-step errors of the genuine iterated PGF and exact flow are
compared, then propagated by the actual flow Lipschitz estimate. -/
theorem near_critical_uniform_flow_error (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a b θ T K : ℝ} (hb : 0≤b) (hθ : 0≤θ) (hT : 0≤T) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) :
    ∃ R : ℕ→ℝ,(∀ n,0≤R n) ∧ Tendsto R atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ k : ℕ,(k:ℝ)≤(n:ℝ)*T →
        |near_critical_weight ν θ n k-near_critical_flow a b ((k:ℝ)/(n:ℝ)) θ| ≤R n := by
  obtain ⟨C,hC,hbound⟩ := near_critical_weight_uniform_bound ν hi hθ hT hma
  obtain ⟨ε,hε,hεlim,hεstep⟩ := near_critical_euler_uniform_consistency ν hi hθ hT hK0 hma hqb hK
  obtain ⟨η,hη,hηlim,hηstep⟩ := near_critical_flow_uniform_consistency a hb hC
  let R := fun n : ℕ=>Real.exp (|a| * T)*(|near_critical_weight ν θ n 0-θ| +T*(ε n+η n))
  refine ⟨R,fun n=>by have h1 := hε n; have h2 := hη n; dsimp [R]; positivity,?_,?_⟩
  · have hinit : Tendsto (fun n=>|near_critical_weight ν θ n 0-θ|) atTop (𝓝 0) := by
      simpa using (near_critical_weight_initial_limit ν θ).sub_const θ |>.abs
    have hsum : Tendsto (fun n=>T*(ε n+η n)) atTop (𝓝 0) := by
      simpa using (hεlim.add hηlim).const_mul T
    simpa [R] using (hinit.add hsum).const_mul (Real.exp (|a| * T))
  · filter_upwards [hbound,hεstep,hηstep,eventually_gt_atTop (0:ℕ)] with n hnC hnε hnη hn
    let W := near_critical_weight ν θ n
    let U := fun k : ℕ=>near_critical_flow a b ((k:ℝ)/(n:ℝ)) θ
    let d := fun k : ℕ=>|W k-U k|
    let E := Real.exp (|a|/(n:ℝ))
    let δ := (ε n+η n)/(n:ℝ)
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    have hδ : 0≤δ := div_nonneg (add_nonneg (hε n) (hη n)) hnR.le
    have hE : 1≤E := Real.one_le_exp_iff.mpr (div_nonneg (abs_nonneg _) hnR.le)
    have hW (k : ℕ) : 0≤W k := (near_critical_weight_value_bounds ν hθ n k).1
    have hU (k : ℕ) : 0≤U k :=
      near_critical_flow_nonneg a hb (div_nonneg (Nat.cast_nonneg k) hnR.le) hθ
    have hd0 : d 0=|W 0-θ| := by simp [d,U,near_critical_flow_zero_time]
    have hlocal (k : ℕ) (hk : (k:ℝ)≤(n:ℝ)*T) :
        |W (k+1)-near_critical_flow a b (1/(n:ℝ)) (W k)| ≤δ := by
      let F := a*W k-b*(W k)^2
      let V := near_critical_flow a b (1/(n:ℝ)) (W k)
      have he1 : |(n:ℝ)*(W (k+1)-W k)-F| ≤ ε n := hnε k hk
      have he2 : |(n:ℝ)*(V-W k)-F| ≤ η n := hnη (W k) ⟨hW k,hnC k hk⟩
      change |W (k+1)-V| ≤ δ
      apply (le_div_iff₀ hnR).mpr
      rw [mul_comm,← abs_of_nonneg hnR.le,← abs_mul,
        show |(n:ℝ)*(W (k+1)-V)| =
          |((n:ℝ)*(W (k+1)-W k)-F)-((n:ℝ)*(V-W k)-F)| by congr 1; ring]
      exact (abs_sub_le _ 0 _).trans (by simpa only [sub_zero,zero_sub,abs_neg] using add_le_add he1 he2)
    have hrec (k : ℕ) (hk : (k:ℝ)≤(n:ℝ)*T) :
        d (k+1)≤δ+E*d k := by
      have heU : U (k+1)=near_critical_flow a b (1/(n:ℝ)) (U k) := by
        unfold U
        rw [Nat.cast_succ,add_div,near_critical_flow_semigroup a hb
          (div_nonneg (Nat.cast_nonneg k) hnR.le) (div_nonneg zero_le_one hnR.le) hθ]
      have hl := near_critical_flow_lipschitz a hb
        (div_nonneg zero_le_one hnR.le) (hW k) (hU k)
      have he' : Real.exp (|a| * (1/(n:ℝ)))=E := by dsimp [E]; ring_nf
      rw [he'] at hl
      unfold d
      rw [heU]
      exact (abs_sub_le _ (near_critical_flow a b (1/(n:ℝ)) (W k)) _).trans
        (add_le_add (hlocal k hk) hl)
    have hind (k : ℕ) (hk : (k:ℝ)≤(n:ℝ)*T) :
        d k≤E^k*(d 0+(k:ℝ)*δ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : (k:ℝ)≤(n:ℝ)*T := by rw [Nat.cast_succ] at hk; linarith
        have hEpow : 1≤E^(k+1) := one_le_pow₀ hE
        calc
          d (k+1) ≤ δ+E*d k := hrec k hk'
          _ ≤ E^(k+1)*δ+E*(E^k*(d 0+(k:ℝ)*δ)) :=
            add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hEpow hδ)
              (mul_le_mul_of_nonneg_left (ih hk') (zero_le_one.trans hE))
          _ = _ := by rw [pow_succ,Nat.cast_succ]; ring
    intro k hk
    change d k≤R n
    refine (hind k hk).trans ?_
    have hpow : E^k≤Real.exp (|a| * T) := by
      dsimp [E]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hnR).mpr
      nlinarith [mul_le_mul_of_nonneg_right hk (abs_nonneg a)]
    have hδk : (k:ℝ)*δ ≤ T*(ε n+η n) := by
      have hkn : (k:ℝ)/(n:ℝ)≤T := (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hk)
      have hh := mul_le_mul_of_nonneg_right hkn (add_nonneg (hε n) (hη n))
      dsimp [δ]
      convert hh using 1; ring
    exact mul_le_mul hpow (add_le_add (le_of_eq hd0) hδk)
      (add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδ))
      (Real.exp_pos _).le

/-- Moving generation parameters, including t=0, are controlled by the
whole-window estimate without using a limit theorem as an assumption. -/
theorem near_critical_weight_fixed_time_limit (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a b θ t K : ℝ} (hb : 0≤b) (hθ : 0≤θ) (ht : 0≤t) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (m : ℕ→ℕ)
    (hmt : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n=>near_critical_weight ν θ n (m n)) atTop
      (𝓝 (near_critical_flow a b t θ)) := by
  obtain ⟨R,hR,hRlim,huniform⟩ := near_critical_uniform_flow_error ν hi hb hθ
    (show 0≤t+1 by linarith) hK0 hma hqb hK
  have hclos : ∀ᶠ n : ℕ in atTop,(m n:ℝ)/(n:ℝ)<t+1 :=
    hmt.eventually (gt_mem_nhds (by linarith))
  have herror : Tendsto (fun n=>|near_critical_weight ν θ n (m n)-
      near_critical_flow a b ((m n:ℝ)/(n:ℝ)) θ|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n=>abs_nonneg _) ?_ hRlim
    filter_upwards [huniform,hclos,eventually_gt_atTop (0:ℕ)] with n h hn hn0
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
    exact h (m n) (by simpa [mul_comm] using ((div_lt_iff₀ hnR).mp hn).le)
  have hflow := (near_critical_flow_continuousAt_time a hb ht hθ).tendsto.comp hmt
  have hdiff : Tendsto (fun n=>near_critical_weight ν θ n (m n)-
      near_critical_flow a b ((m n:ℝ)/(n:ℝ)) θ) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr herror
  have h := hdiff.add hflow
  simpa using h

/-- The actual independent-root generation forest law in the n-th
offspring distribution, normalized by n. This is the previous actual
label-family construction, not an arbitrary family with matched PGFs. -/
noncomputable def near_critical_forest_law (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (z m n : ℕ) : ProbabilityMeasure ℝ≥0 :=
  external_scale_forest_law (infinitePi (fun _ : Label=>ν n))
    (fun v (x : Label→ℕ)=>x v) (fun v=>measurable_pi_apply v) z m n

theorem near_critical_forest_laplace (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (z m : ℕ) {n : ℕ} (hn : 0<n) (ell : ℝ≥0) :
    (∫ x,nn_laplace_test ell x ∂(near_critical_forest_law ν z m n:Measure ℝ≥0)) =
      (1-near_critical_weight ν (ell:ℝ) n m/(n:ℝ))^z := by
  let P := infinitePi (fun _ : Label=>ν n)
  let X := fun v : Label=>fun x : Label→ℕ=>x v
  have hs : Real.exp (-(ell:ℝ)/(n:ℝ))∈Set.Icc 0 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ell.2) (Nat.cast_nonneg _))⟩
  change (∫ x,nn_laplace_test ell x ∂(external_scale_forest_law P X
    (fun v=>measurable_pi_apply v) z m n:Measure ℝ≥0))=_
  rw [external_scale_forest_laplace P X (fun v=>measurable_pi_apply v),
    generation_pgf_eq_iterate P (ν n) X (fun v=>measurable_pi_apply v)
      (iIndepFun_infinitePi (P:=fun _ : Label=>ν n) (fun _=>measurable_id))
      (fun v=>infinitePi_map_eval _ _) m hs]
  congr 1
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold near_critical_weight
  field_simp
  ring

/-- Complete fixed-time Laplace limit for variable n-th offspring law,
number of independent ancestors, and generation index. -/
theorem near_critical_forest_laplace_limit (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a b t K : ℝ} (hb : 0≤b) (ht : 0≤t) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (z m : ℕ→ℕ) (x ell : ℝ≥0)
    (hz : Tendsto (fun n : ℕ=>(z n:ℝ)/(n:ℝ)) atTop (𝓝 (x:ℝ)))
    (hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun n=>∫ y,nn_laplace_test ell y
      ∂(near_critical_forest_law ν (z n) (m n) n:Measure ℝ≥0)) atTop
      (𝓝 (Real.exp (-(x:ℝ)*near_critical_flow a b t (ell:ℝ)))) := by
  let W := fun n=>near_critical_weight ν (ell:ℝ) n (m n)
  let u := near_critical_flow a b t (ell:ℝ)
  let g := fun n : ℕ=> -W n/(n:ℝ)
  have hW : Tendsto W atTop (𝓝 u) :=
    near_critical_weight_fixed_time_limit ν hi hb ell.2 ht hK0 hma hqb hK m hm
  have hg : Tendsto (fun n : ℕ=>(n:ℝ)*g n) atTop (𝓝 (-u)) := by
    refine hW.neg.congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
    dsimp [g]
    field_simp
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h := hW.neg.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
    simpa [g,div_eq_mul_inv] using h
  have hpos : ∀ᶠ n : ℕ in atTop,0<1+g n := by
    have hh : ∀ᶠ n : ℕ in atTop,-1<g n := hg0.eventually (lt_mem_nhds (by norm_num))
    exact hh.mono fun n hn=>by linarith
  have hh := many_ancestor_power_limit z g (x:ℝ) (-u) hz hg hpos
  rw [show (x:ℝ)*(-u)=-(x:ℝ)*u by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [near_critical_forest_laplace ν (z n) (m n) hn ell]
  simp only [g,W,neg_div,sub_eq_add_neg]

/-- The source c_t = b times the integrated exponential. -/
noncomputable def near_critical_time_scale (a b t : ℝ) : ℝ :=
  b*near_critical_exp_integral a t

theorem near_critical_time_scale_eq_integral (a b t : ℝ) :
    near_critical_time_scale a b t=b*(∫ v in 0..t,Real.exp (a*v)) := by
  rw [near_critical_time_scale,near_critical_exp_integral_eq_integral]

theorem near_critical_time_scale_pos (a : ℝ) {b t : ℝ} (hb : 0<b) (ht : 0<t) :
    0<near_critical_time_scale a b t :=
  mul_pos hb (near_critical_exp_integral_pos a ht)

/-- True limit probability measure: for positive time, a Poisson
number of independent exponential jumps of mean c_t, and at zero
time the deterministic initial mass x. -/
noncomputable def near_critical_limit_law (a b : ℝ) (hb : 0<b) (t x : ℝ≥0) :
    ProbabilityMeasure ℝ≥0 :=
  if h : t=0 then ⟨Measure.dirac x,inferInstance⟩ else
    let c := near_critical_time_scale a b t
    let ρ := Real.toNNReal ((x:ℝ)*Real.exp (a*t)/c)
    ⟨compound_exponential_law ρ (1/c),
      compound_exponential_probability ρ (1/c)
        (one_div_pos.mpr (near_critical_time_scale_pos a hb (by exact_mod_cast pos_iff_ne_zero.mpr h)))⟩

theorem near_critical_limit_law_zero_time (a b : ℝ) (hb : 0<b) (x : ℝ≥0) :
    (near_critical_limit_law a b hb 0 x:Measure ℝ≥0)=Measure.dirac x := by
  simp [near_critical_limit_law]

theorem near_critical_limit_law_positive_time (a b : ℝ) (hb : 0<b) {t : ℝ≥0}
    (ht : 0<t) (x : ℝ≥0) :
    (near_critical_limit_law a b hb t x:Measure ℝ≥0)=
      compound_exponential_law (Real.toNNReal ((x:ℝ)*Real.exp (a*t)/near_critical_time_scale a b t))
        (1/near_critical_time_scale a b t) := by
  simp [near_critical_limit_law,ht.ne']

theorem near_critical_limit_law_laplace (a b : ℝ) (hb : 0<b) (t x ell : ℝ≥0) :
    (∫ y,nn_laplace_test ell y ∂(near_critical_limit_law a b hb t x:Measure ℝ≥0)) =
      Real.exp (-(x:ℝ)*near_critical_flow a b t (ell:ℝ)) := by
  by_cases ht : t=0
  · subst t
    rw [near_critical_limit_law_zero_time,integral_dirac,NNReal.coe_zero,near_critical_flow_zero_time]
    unfold nn_laplace_test
    congr 1
    ring
  · have htR : 0<(t:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ht
    let c := near_critical_time_scale a b t
    have hc : 0<c := near_critical_time_scale_pos a hb htR
    have hρ : 0≤(x:ℝ)*Real.exp (a*t)/c :=
      div_nonneg (mul_nonneg x.2 (Real.exp_pos _).le) hc.le
    rw [near_critical_limit_law_positive_time a b hb (pos_iff_ne_zero.mpr ht),compound_exponential_real_laplace]
    · rw [Real.coe_toNNReal _ hρ]
      congr 1
      change (x:ℝ)*Real.exp (a*t)/c*((1/c)/(1/c+(ell:ℝ))-1)=
        -(x:ℝ)*near_critical_flow a b t ell
      have hd : 0<1+c*(ell:ℝ) := by positivity
      have hr : 0<1/c+(ell:ℝ) := add_pos_of_pos_of_nonneg (one_div_pos.mpr hc) ell.2
      change _=-(x:ℝ)*((ell:ℝ)*Real.exp (a*t)/(1+c*(ell:ℝ)))
      have he : (1/c)/(1/c+(ell:ℝ))=1/(1+c*(ell:ℝ)) := by
        field_simp [hc.ne',hd.ne',hr.ne']
      rw [he]
      field_simp [hc.ne',hd.ne']
      ring
    · exact one_div_pos.mpr hc

private theorem near_critical_poisson_real_mean (ρ : ℝ≥0) :
    (∫ k : ℕ,(k:ℝ) ∂poissonMeasure ρ)=(ρ:ℝ) := by
  let f := fun k : ℕ=>poissonPMFReal ρ k*(k:ℝ)
  have hshift (k : ℕ) : f (k+1)=(ρ:ℝ)*poissonPMFReal ρ k := by
    dsimp [f,poissonPMFReal]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have hk : (k:ℝ)+1≠0 := by positivity
    have hf : (k.factorial:ℝ)≠0 := by positivity
    field_simp
  have hsum : HasSum f (ρ:ℝ) := by
    apply (hasSum_nat_add_iff' 1).mp
    have h := (poissonPMFRealSum ρ).mul_left (ρ:ℝ)
    simp only [mul_one] at h
    simp only [hshift,sum_range_one,show f 0=0 by simp [f],sub_zero]
    exact h
  have hf : Integrable (fun k : ℕ=>(k:ℝ)) (poissonMeasure ρ) := by
    rw [← Measure.sum_smul_dirac (poissonMeasure ρ)]
    apply integrable_sum_dirac (fun k=>measure_ne_top _ _)
    simp only [poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg,
      Real.norm_eq_abs]
    convert hsum.summable using 1
    funext k
    dsimp [f]
    rw [abs_of_nonneg (Nat.cast_nonneg k)]
  rw [poissonMeasure,PMF.integral_eq_tsum _ _ hf]
  simp only [← poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg,smul_eq_mul]
  exact hsum.tsum_eq

/-- The actual compound measure is the genuine independent Poisson count
and IID exponential stream random-sum pushforward; its count and jump
means also equal the source parameters. -/
theorem near_critical_limit_true_random_sum (a b : ℝ) (hb : 0<b)
    {t : ℝ≥0} (ht : 0<t) (x : ℝ≥0) :
    let c := near_critical_time_scale a b t
    let ρ := Real.toNNReal ((x:ℝ)*Real.exp (a*t)/c)
    (near_critical_limit_law a b hb t x:Measure ℝ≥0)=
      ((poissonMeasure ρ).prod (infinitePi (fun _ : ℕ=>nn_exponential (1/c)))).map nonnegative_random_sum ∧
    (∫ k : ℕ,(k:ℝ) ∂poissonMeasure ρ)=(x:ℝ)*Real.exp (a*t)/c ∧
    (∫ y : ℝ≥0,(y:ℝ) ∂nn_exponential (1/c))=c := by
  let c := near_critical_time_scale a b t
  let ρ := Real.toNNReal ((x:ℝ)*Real.exp (a*t)/c)
  have hc : 0<c := near_critical_time_scale_pos a hb (by exact_mod_cast ht)
  have hr : 0<1/c := one_div_pos.mpr hc
  have hρ : 0≤(x:ℝ)*Real.exp (a*t)/c :=
    div_nonneg (mul_nonneg x.2 (Real.exp_pos _).le) hc.le
  change (near_critical_limit_law a b hb t x:Measure ℝ≥0)=
      ((poissonMeasure ρ).prod (infinitePi (fun _ : ℕ=>nn_exponential (1/c)))).map nonnegative_random_sum ∧
    (∫ k : ℕ,(k:ℝ) ∂poissonMeasure ρ)=(x:ℝ)*Real.exp (a*t)/c ∧
    (∫ y : ℝ≥0,(y:ℝ) ∂nn_exponential (1/c))=c
  refine ⟨?_,?_,?_⟩
  · rw [near_critical_limit_law_positive_time a b hb ht,compound_exponential_law_eq_independent_random_sum _ _ hr]
  · rw [near_critical_poisson_real_mean]
    exact Real.coe_toNNReal _ hρ
  · rw [nn_exponential_real_mean _ hr]
    simp

/-- The actual fixed-time weak limit, including zero initial mass and
time zero. Only the one-dimensional marginal conclusion is asserted. -/
theorem near_critical_forest_weak_limit (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a b K : ℝ} (hb : 0<b) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (z m : ℕ→ℕ) (x t : ℝ≥0)
    (hz : Tendsto (fun n : ℕ=>(z n:ℝ)/(n:ℝ)) atTop (𝓝 (x:ℝ)))
    (hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n=>near_critical_forest_law ν (z n) (m n) n) atTop
      (𝓝 (near_critical_limit_law a b hb t x)) := by
  apply nn_probability_tendsto_of_laplace
  intro j
  rw [near_critical_limit_law_laplace]
  exact near_critical_forest_laplace_limit ν hi hb.le t.2 hK0 hma hqb hK z m x (j:ℝ≥0) hz hm

/-- Theorem 14.1 at the actual generation floor(nt). The limit is the
real Poisson/exponential count mixture, not only a formal transform. -/
theorem near_critical_branching_fixed_time (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a b K : ℝ} (hb : 0<b) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (z : ℕ→ℕ) (x t : ℝ≥0)
    (hz : Tendsto (fun n : ℕ=>(z n:ℝ)/(n:ℝ)) atTop (𝓝 (x:ℝ))) :
    (∀ ell : ℝ≥0,Tendsto (fun n=>∫ y,nn_laplace_test ell y
      ∂(near_critical_forest_law ν (z n) ⌊(n:ℝ)*t⌋₊ n:Measure ℝ≥0)) atTop
      (𝓝 (Real.exp (-(x:ℝ)*near_critical_flow a b t (ell:ℝ))))) ∧
    Tendsto (fun n=>near_critical_forest_law ν (z n) ⌊(n:ℝ)*t⌋₊ n) atTop
      (𝓝 (near_critical_limit_law a b hb t x)) := by
  let m := fun n : ℕ=>⌊(n:ℝ)*t⌋₊
  have hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 (t:ℝ)) := by
    have h := (tendsto_nat_floor_mul_div_atTop t.2).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact h.congr fun n=>by simp [m,Function.comp_apply,mul_comm]
  exact ⟨fun ell=>near_critical_forest_laplace_limit ν hi hb.le t.2 hK0 hma hqb hK z m x ell hz hm,
    near_critical_forest_weak_limit ν hi hb hK0 hma hqb hK z m x t hz hm⟩

end MathLibrary.Probability.BranchingProcesses
