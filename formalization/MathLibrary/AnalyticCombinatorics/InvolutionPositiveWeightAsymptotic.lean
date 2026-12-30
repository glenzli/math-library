import MathLibrary.AnalyticCombinatorics.InvolutionParityGaussianLimit

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Asymptotics
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- The two original proposed asymptotic main terms, both depending on
the genuine fixed positive u and matched saddle. Math Workspace anchor: h-ffc56590649f9668 -/
def involutionPositiveSaddleMain (u : ℝ≥0) (n : ℕ) : ℝ :=
  (n.factorial:ℝ)*Real.exp ((u:ℝ)*(involutionSaddleRadius u n:ℝ)+(involutionSaddleRadius u n:ℝ)^2/2)/
    (2*Real.sqrt Real.pi*(involutionSaddleRadius u n:ℝ)^(n+1))

/-- Math Workspace anchor: h-ffc56590649f9668 -/
def involutionPositiveSimpleMain (u : ℝ≥0) (n : ℕ) : ℝ :=
  (1/Real.sqrt 2)*(n:ℝ)^((n:ℝ)/2)*
    Real.exp (-(n:ℝ)/2+(u:ℝ)*Real.sqrt (n:ℝ)-(u:ℝ)^2/4)

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveSaddleMain_pos (u : ℝ≥0) (n : ℕ) (hn : 0< n) :
    0< involutionPositiveSaddleMain u n := by
  have hr : 0<(involutionSaddleRadius u n:ℝ):=by exact_mod_cast involutionSaddleRadius_pos u n hn
  unfold involutionPositiveSaddleMain
  positivity

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveSimpleMain_pos (u : ℝ≥0) (n : ℕ) (hn : 0< n) :
    0< involutionPositiveSimpleMain u n := by
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  unfold involutionPositiveSimpleMain
  positivity

/-- Solve the exact conditional-event probability for the actual
positive-u labelled involution total; no asymptotic yet used. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveSaddle_ratio (u : ℝ≥0) (n : ℕ) (hn : 0< n) :
    involutionZreal n u/involutionPositiveSaddleMain u n=2*involutionSaddleScaledTotal u n := by
  let r:ℝ:=involutionSaddleRadius u n
  have hr : 0< r:=by exact_mod_cast involutionSaddleRadius_pos u n hn
  unfold involutionSaddleScaledTotal involutionPositiveSaddleMain
  rw [involutionSaddleScale_radial,involutionPoissonTotal_formula]
  change involutionZreal n u/((n.factorial:ℝ)*Real.exp ((u:ℝ)*r+r^2/2)/(2*Real.sqrt Real.pi*r^(n+1))) =
    2*(Real.sqrt Real.pi*r*(Real.exp (-(u:ℝ)*r-r^2/2)*r^n*involutionZreal n u/n.factorial))
  rw [show -(u:ℝ)*r-r^2/2= -((u:ℝ)*r+r^2/2) by ring,Real.exp_neg,pow_succ]
  have hπ : Real.sqrt Real.pi≠0:=by positivity
  have hnF : (n.factorial:ℝ)≠0:=by positivity
  field_simp [hr.ne',hπ,hnF,Real.exp_ne_zero]
  rw [pow_succ]
  ring

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveSaddle_ratio_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (fun n=>involutionZreal n u/involutionPositiveSaddleMain u n) atTop (𝓝 1) := by
  have h:=(involutionSaddleScaledTotal_limit u hu).const_mul (2:ℝ)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (involutionPositiveSaddle_ratio u n (by omega)).symm

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveSaddle_asymptotic (u : ℝ≥0) (hu : 0< u) :
    (fun n=>involutionZreal n u) ~[atTop] involutionPositiveSaddleMain u :=
  isEquivalent_of_tendsto_one (involutionPositiveSaddle_ratio_limit u hu)

/-- Small expansion variable x=u/(2 sqrt n), and the exact square
root correction d=sqrt(1+x²)-1. Math Workspace anchor: h-ffc56590649f9668 -/
def involutionPositiveX (u : ℝ≥0) (n : ℕ) : ℝ :=
  (u:ℝ)/(2*Real.sqrt (n:ℝ))

/-- Math Workspace anchor: h-ffc56590649f9668 -/
def involutionPositiveD (u : ℝ≥0) (n : ℕ) : ℝ :=
  Real.sqrt (1+(involutionPositiveX u n)^2)-1

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveX_nonneg (u : ℝ≥0) (n : ℕ) : 0≤ involutionPositiveX u n := by
  unfold involutionPositiveX; positivity

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveX_zero (u : ℝ≥0) :
    Tendsto (involutionPositiveX u) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h:=hi.const_mul ((u:ℝ)/2)
  rw [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun n=>by change (u:ℝ)/2*(Real.sqrt (n:ℝ))⁻¹=involutionPositiveX u n; unfold involutionPositiveX; simp only [div_eq_mul_inv,mul_inv_rev]; ring)

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveD_bounds (u : ℝ≥0) (n : ℕ) :
    let x:=involutionPositiveX u n
    let d:=involutionPositiveD u n
    0≤ d ∧ d≤ x ∧ d≤ x^2/2 ∧ d^2+2*d=x^2 := by
  dsimp
  let x:=involutionPositiveX u n
  let d:=involutionPositiveD u n
  have hx:=involutionPositiveX_nonneg u n
  have hS : (Real.sqrt (1+x^2))^2=1+x^2:=Real.sq_sqrt (by positivity)
  have h1 : 1≤ Real.sqrt (1+x^2) := by
    calc
      1=Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hd0 : 0≤ d:=by change 0≤Real.sqrt (1+x^2)-1; linarith
  have hdEq : d^2+2*d=x^2:=by change (Real.sqrt (1+x^2)-1)^2+2*(Real.sqrt (1+x^2)-1)=x^2; nlinarith
  have hdx : d≤ x:=by
    by_contra! h
    have hh:=mul_nonneg (sub_nonneg.mpr h.le) (show 0≤ d+x by positivity)
    nlinarith
  exact ⟨hd0,hdx,by nlinarith [sq_nonneg d],hdEq⟩

/-- Exact normalized representation r/v=1+d-x, v=sqrt n. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveRadius_normalized (u : ℝ≥0) (n : ℕ) (hn : 0< n) :
    (involutionSaddleRadius u n:ℝ)/Real.sqrt (n:ℝ)=
      1+involutionPositiveD u n-involutionPositiveX u n := by
  let v:=Real.sqrt (n:ℝ)
  let r:ℝ:=involutionSaddleRadius u n
  let x:=involutionPositiveX u n
  have hv : 0< v:=by unfold v; positivity
  have hr : 0< r:=by exact_mod_cast involutionSaddleRadius_pos u n hn
  have hv2 : v^2=(n:ℝ):=Real.sq_sqrt (by positivity)
  have hb : r^2+(u:ℝ)*r=n:=involutionSaddleRadius_balance u n
  have hx : 0≤ x:=involutionPositiveX_nonneg u n
  have hsq : (r/v+x)^2=1+x^2 := by
    change (r/v+(u:ℝ)/(2*v))^2=1+((u:ℝ)/(2*v))^2
    field_simp [hv.ne']
    nlinarith
  have he : r/v+x=Real.sqrt (1+x^2) := by
    have h := (sq_eq_sq_iff_abs_eq_abs (r/v+x) (Real.sqrt (1+x^2))).1
      (hsq.trans (Real.sq_sqrt (by positivity : 0≤1+x^2)).symm)
    rwa [abs_of_nonneg (by positivity : 0≤ r/v+x),abs_of_nonneg (Real.sqrt_nonneg _)] at h
  change r/v=1+(Real.sqrt (1+x^2)-1)-x
  linarith

/-- Direct bound on the exact radius correction r-v+u/2 = v d. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveRadius_small (u : ℝ≥0) (n : ℕ) (hn : 0< n) :
    0≤(involutionSaddleRadius u n:ℝ)-Real.sqrt (n:ℝ)+(u:ℝ)/2 ∧
      (involutionSaddleRadius u n:ℝ)-Real.sqrt (n:ℝ)+(u:ℝ)/2≤(u:ℝ)^2/(8*Real.sqrt (n:ℝ)) := by
  let v:=Real.sqrt (n:ℝ)
  let r:ℝ:=involutionSaddleRadius u n
  let x:=involutionPositiveX u n
  let d:=involutionPositiveD u n
  have hv : 0< v:=by unfold v; positivity
  have H:=involutionPositiveD_bounds u n
  change 0≤ d ∧ d≤ x ∧ d≤ x^2/2 ∧ d^2+2*d=x^2 at H
  have hR : r/v=1+d-x:=involutionPositiveRadius_normalized u n hn
  have hxEq : v*x=(u:ℝ)/2:=by unfold x involutionPositiveX v; field_simp [show Real.sqrt (n:ℝ)≠0 by exact hv.ne']
  have hEq : r-v+(u:ℝ)/2=v*d:=by
    have h:= (div_eq_iff hv.ne').1 hR
    nlinarith [hxEq]
  rw [show (involutionSaddleRadius u n:ℝ)-Real.sqrt (n:ℝ)+(u:ℝ)/2=v*d from hEq]
  refine ⟨mul_nonneg hv.le H.1,?_⟩
  calc
    _ ≤ v*(x^2/2):=mul_le_mul_of_nonneg_left H.2.2.1 hv.le
    _ = _:=by change v*(((u:ℝ)/(2*v))^2/2)=(u:ℝ)^2/(8*v); field_simp [hv.ne']; norm_num

/-- The displayed next radius term and its explicit cubic-scale remainder. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveRadius_expansion_bound (u : ℝ≥0) (n : ℕ) (hn : 0< n) :
    |(involutionSaddleRadius u n:ℝ)-(Real.sqrt (n:ℝ)-(u:ℝ)/2+(u:ℝ)^2/(8*Real.sqrt (n:ℝ)))|≤
      (u:ℝ)^4/(128*(Real.sqrt (n:ℝ))^3) := by
  let v:=Real.sqrt (n:ℝ)
  let r:ℝ:=involutionSaddleRadius u n
  let x:=involutionPositiveX u n
  let d:=involutionPositiveD u n
  have hv : 0< v:=by unfold v; positivity
  have H:=involutionPositiveD_bounds u n
  change 0≤ d ∧ d≤ x ∧ d≤ x^2/2 ∧ d^2+2*d=x^2 at H
  have hR : r/v=1+d-x:=involutionPositiveRadius_normalized u n hn
  have hxEq : v*x=(u:ℝ)/2:=by change v*((u:ℝ)/(2*v))=_; field_simp [hv.ne']
  have hx2 : v*(x^2/2)=(u:ℝ)^2/(8*v):=by change v*(((u:ℝ)/(2*v))^2/2)=_; field_simp [hv.ne']; norm_num
  have he : r-(v-(u:ℝ)/2+(u:ℝ)^2/(8*v))= -v*d^2/2:=by
    have h := (div_eq_iff hv.ne').1 hR
    nlinarith [congrArg (fun z : ℝ=>v*z) H.2.2.2,hxEq,hx2]
  change |r-(v-(u:ℝ)/2+(u:ℝ)^2/(8*v))|≤(u:ℝ)^4/(128*v^3)
  rw [he,abs_of_nonpos (by nlinarith [mul_nonneg hv.le (sq_nonneg d)] : -v*d^2/2≤0)]
  have hd2 : d^2≤(x^2/2)^2:=pow_le_pow_left₀ H.1 H.2.2.1 2
  calc
    _ = v*d^2/2:=by ring
    _ ≤ v*(x^2/2)^2/2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hv.le) (by norm_num)
    _ = _:=by change v*(((u:ℝ)/(2*v))^2/2)^2/2=(u:ℝ)^4/(128*v^3); field_simp [hv.ne']; norm_num

/-- The key cancellation of the n^-1 log term, with a genuine cubic
error obtained from the uniform logarithm Taylor remainder. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveLog_bound (u : ℝ≥0) (n : ℕ) (hn : 0< n) (hx : involutionPositiveX u n≤1/2) :
    |Real.log (involutionSaddleRadius u n:ℝ)-Real.log (n:ℝ)/2+involutionPositiveX u n|≤
      3*(involutionPositiveX u n)^3 := by
  let v:=Real.sqrt (n:ℝ)
  let r:ℝ:=involutionSaddleRadius u n
  let x:=involutionPositiveX u n
  let d:=involutionPositiveD u n
  let t:=d-x
  have hv : 0< v:=by unfold v; positivity
  have hr : 0< r:=by exact_mod_cast involutionSaddleRadius_pos u n hn
  have hx0 : 0≤ x:=involutionPositiveX_nonneg u n
  have H:=involutionPositiveD_bounds u n
  change 0≤ d ∧ d≤ x ∧ d≤ x^2/2 ∧ d^2+2*d=x^2 at H
  have hR : r/v=1+t:=by simpa only [t,add_sub_assoc] using involutionPositiveRadius_normalized u n hn
  have ht : |t|≤ x := by unfold t; rw [abs_of_nonpos (sub_nonpos.mpr H.2.1)]; linarith [H.1]
  have hT:=poisson_log_quadratic_bound t (ht.trans hx)
  have he : t+x-t^2/2= -d*t :=by unfold t; nlinarith [H.2.2.2]
  have heB : |t+x-t^2/2|≤ x^3/2:=by
    rw [he,abs_mul,abs_neg,abs_of_nonneg H.1]
    calc
      _ ≤ d*x:=mul_le_mul_of_nonneg_left ht H.1
      _ ≤ (x^2/2)*x:=mul_le_mul_of_nonneg_right H.2.2.1 hx0
      _ = _:=by ring
  have ht3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
  have hlog : Real.log r-Real.log (n:ℝ)/2=Real.log (1+t):=by
    rw [←Real.log_sqrt (by positivity : 0≤(n:ℝ)),←Real.log_div hr.ne' hv.ne',hR]
  change |Real.log r-Real.log (n:ℝ)/2+x|≤3*x^3
  rw [hlog,show Real.log (1+t)+x=(Real.log (1+t)-(t-t^2/2))+(t+x-t^2/2) by ring]
  apply (abs_add_le _ _).trans
  linarith [hT,heB,pow_nonneg hx0 3]

/-- Exact conversion between the source n^-3/2 and the inverse
cube of sqrt(n), for all positive integer n. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveInverseCube (n : ℕ) :
    (n:ℝ)^(-3/2:ℝ)=((Real.sqrt (n:ℝ))^3)⁻¹ := by
  rw [show (-3/2:ℝ)= -(3/2) by ring,Real.rpow_neg (by positivity : 0≤(n:ℝ))]
  congr 1
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤(n:ℝ))]
  norm_num

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveRadius_expansion (u : ℝ≥0) :
    (fun n : ℕ=>(involutionSaddleRadius u n:ℝ)-
      (Real.sqrt (n:ℝ)-(u:ℝ)/2+(u:ℝ)^2/(8*Real.sqrt (n:ℝ)))) =O[atTop]
      (fun n : ℕ=>(n:ℝ)^(-3/2:ℝ)) := by
  apply isBigO_iff.2
  refine ⟨(u:ℝ)^4/128,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h:=involutionPositiveRadius_expansion_bound u n (by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    involutionPositiveInverseCube]
  apply h.trans_eq
  have hv : Real.sqrt (n:ℝ)≠0:=by positivity
  field_simp [hv]

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveLog_expansion (u : ℝ≥0) :
    (fun n : ℕ=>Real.log (involutionSaddleRadius u n:ℝ)-Real.log (n:ℝ)/2+
      (u:ℝ)/(2*Real.sqrt (n:ℝ))) =O[atTop] (fun n : ℕ=>(n:ℝ)^(-3/2:ℝ)) := by
  apply isBigO_iff.2
  refine ⟨3*(u:ℝ)^3/8,?_⟩
  filter_upwards [(involutionPositiveX_zero u).eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n hx hn
  have h:=involutionPositiveLog_bound u n (by omega) hx.le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    involutionPositiveInverseCube]
  apply h.trans_eq
  unfold involutionPositiveX
  have hv : Real.sqrt (n:ℝ)≠0:=by positivity
  field_simp [hv]
  norm_num

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveRadius_small_zero (u : ℝ≥0) :
    Tendsto (fun n : ℕ=>(involutionSaddleRadius u n:ℝ)-Real.sqrt (n:ℝ)+(u:ℝ)/2) atTop (𝓝 0) := by
  have h:= (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul ((u:ℝ)^2/8)
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (involutionPositiveRadius_small u n (by omega)).1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hB:=(involutionPositiveRadius_small u n (by omega)).2
    change _≤(u:ℝ)^2/8*(Real.sqrt (n:ℝ))⁻¹
    apply hB.trans_eq
    have hv : Real.sqrt (n:ℝ)≠0:=by positivity
    field_simp [hv]

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveLog_scaled_zero (u : ℝ≥0) :
    Tendsto (fun n : ℕ=>(n:ℝ)*(Real.log (involutionSaddleRadius u n:ℝ)-Real.log (n:ℝ)/2+
      involutionPositiveX u n)) atTop (𝓝 0) := by
  have h:= (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul (3*(u:ℝ)^3/8)
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [(involutionPositiveX_zero u).eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n hx hn
  let v:=Real.sqrt (n:ℝ)
  have hv : 0< v:=by unfold v; positivity
  have hv2:v^2=(n:ℝ):=Real.sq_sqrt (by positivity)
  have hB:=involutionPositiveLog_bound u n (by omega) hx.le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ))]
  calc
    _ ≤ (n:ℝ)*(3*(involutionPositiveX u n)^3):=mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _:=by
      change (n:ℝ)*(3*((u:ℝ)/(2*v))^3)=3*(u:ℝ)^3/8*v⁻¹
      rw [←hv2]
      field_simp [hv.ne']
      norm_num

/-- Exact log comparison of the two displayed asymptotic terms, retaining
the genuine Stirling gap and the exact two vanishing saddle remainders. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveMain_log_ratio (u : ℝ≥0) (n : ℕ) (hn : 0< n) :
    Real.log (involutionPositiveSaddleMain u n/involutionPositiveSimpleMain u n)=
      stirlingLogGap n-Real.log ((involutionSaddleRadius u n:ℝ)/Real.sqrt (n:ℝ))+
      (u:ℝ)/2*((involutionSaddleRadius u n:ℝ)-Real.sqrt (n:ℝ)+(u:ℝ)/2)-
      (n:ℝ)*(Real.log (involutionSaddleRadius u n:ℝ)-Real.log (n:ℝ)/2+involutionPositiveX u n) := by
  let r:ℝ:=involutionSaddleRadius u n
  let v:=Real.sqrt (n:ℝ)
  have hr : 0< r:=by exact_mod_cast involutionSaddleRadius_pos u n hn
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  have hv : 0< v:=by unfold v; positivity
  have hv2 : v^2=(n:ℝ):=Real.sq_sqrt hnR.le
  have hb : r^2+(u:ℝ)*r=n:=involutionSaddleRadius_balance u n
  have hnX : (n:ℝ)*involutionPositiveX u n=(u:ℝ)*v/2:=by
    change (n:ℝ)*((u:ℝ)/(2*v))=(u:ℝ)*v/2
    rw [←hv2]; field_simp [hv.ne']
  have hA : Real.log (involutionPositiveSaddleMain u n)=
      Real.log (n.factorial:ℝ)+(u:ℝ)*r+r^2/2-(Real.log 2+Real.log Real.pi/2+((n:ℝ)+1)*Real.log r) := by
    unfold involutionPositiveSaddleMain
    change Real.log ((n.factorial:ℝ)*Real.exp ((u:ℝ)*r+r^2/2)/(2*Real.sqrt Real.pi*r^(n+1)))=_
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt Real.pi_pos.le,Real.log_pow]
    push_cast
    ring
  have hB : Real.log (involutionPositiveSimpleMain u n)=
      -Real.log 2/2+(n:ℝ)/2*Real.log (n:ℝ)-(n:ℝ)/2+(u:ℝ)*v-(u:ℝ)^2/4 := by
    unfold involutionPositiveSimpleMain
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_sqrt (by norm_num : 0≤(2:ℝ)),
      Real.log_rpow hnR,Real.log_exp]
    ring
  rw [Real.log_div (involutionPositiveSaddleMain_pos u n hn).ne' (involutionPositiveSimpleMain_pos u n hn).ne',
    hA,hB]
  change _=stirlingLogGap n-Real.log (r/v)+(u:ℝ)/2*(r-v+(u:ℝ)/2)-
    (n:ℝ)*(Real.log r-Real.log (n:ℝ)/2+involutionPositiveX u n)
  rw [Real.log_div hr.ne' hv.ne',show Real.log v=Real.log (n:ℝ)/2 from Real.log_sqrt hnR.le,
    stirlingLogGap_formula n hn]
  have hN : (n:ℝ)*involutionPositiveX u n=(u:ℝ)*v/2:=hnX
  nlinarith [hb,hN]

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveMain_log_zero (u : ℝ≥0) :
    Tendsto (fun n=>Real.log (involutionPositiveSaddleMain u n/involutionPositiveSimpleMain u n)) atTop (𝓝 0) := by
  have hr := (Real.continuousAt_log (x:=(1:ℝ)) (by norm_num)).tendsto.comp (involutionSaddleRadius_ratio u)
  rw [Real.log_one] at hr
  have h := ((stirlingLogGap_tendsto.sub hr).add ((involutionPositiveRadius_small_zero u).const_mul ((u:ℝ)/2))).sub
    (involutionPositiveLog_scaled_zero u)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (involutionPositiveMain_log_ratio u n (by omega)).symm

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveMain_ratio_limit (u : ℝ≥0) :
    Tendsto (fun n=>involutionPositiveSaddleMain u n/involutionPositiveSimpleMain u n) atTop (𝓝 1) := by
  have h:=Real.continuous_exp.continuousAt.tendsto.comp (involutionPositiveMain_log_zero u)
  rw [Real.exp_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact Real.exp_log (div_pos (involutionPositiveSaddleMain_pos u n (by omega))
    (involutionPositiveSimpleMain_pos u n (by omega)))

/-- Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveMain_asymptotic (u : ℝ≥0) :
    involutionPositiveSaddleMain u ~[atTop] involutionPositiveSimpleMain u :=
  isEquivalent_of_tendsto_one (involutionPositiveMain_ratio_limit u)

/-- Both original consecutive equivalences, for every fixed positive u. Math Workspace anchor: h-ffc56590649f9668 -/
theorem involutionPositiveWeight_asymptotic (u : ℝ≥0) (hu : 0< u) :
    (fun n=>involutionZreal n u) ~[atTop] involutionPositiveSimpleMain u :=
  (involutionPositiveSaddle_asymptotic u hu).trans (involutionPositiveMain_asymptotic u)

end
end MathLibrary.AnalyticCombinatorics
