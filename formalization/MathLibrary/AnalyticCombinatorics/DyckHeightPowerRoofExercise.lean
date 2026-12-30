import MathLibrary.AnalyticCombinatorics.DyckHeightScalingLimit
import MathLibrary.AnalyticCombinatorics.DyckThetaTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.AnalyticCombinatorics
open Filter
open scoped Topology
noncomputable section

/-- Math Workspace anchor: h-e0596aaa610b488c -/
def dyckInverseSquareSum : ℝ := ∑' j:ℕ,1/((j:ℝ)+1)^2

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckInverseSquare_summable : Summable (fun j:ℕ=>1/((j:ℝ)+1)^2) := by
  have h := ((Real.summable_one_div_nat_pow (p:=2)).2 (by decide)).comp_injective Nat.succ_injective
  change Summable (fun j:ℕ=>1/((j+1:ℕ):ℝ)^2) at h
  simpa only [Nat.cast_succ] using h

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckInverseSquareSum_nonneg : 0≤dyckInverseSquareSum := by
  unfold dyckInverseSquareSum
  exact tsum_nonneg (fun _=>by positivity)

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckGaussianExp_neg_le_two_div_sq (t : ℝ) (ht:0<t) :
    Real.exp (-t)≤2/t^2 := by
  rw [Real.exp_neg,←one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0<t^2)).2
  have h := Real.pow_div_factorial_le_exp t ht.le 2
  norm_num at h
  linarith

/-- Math Workspace anchor: h-e0596aaa610b488c -/
def dyckThetaSmallBoundConstant : ℝ :=
  (8*Real.pi^(5/2:ℝ)/Real.pi^4)*dyckInverseSquareSum

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckThetaSmallBoundConstant_nonneg : 0≤dyckThetaSmallBoundConstant := by
  unfold dyckThetaSmallBoundConstant
  exact mul_nonneg (by positivity) dyckInverseSquareSum_nonneg

/-- The narrow-cap theta series has a genuine, sufficiently strong
linear upper bound at small x (obtained by Gaussian domination). Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckThetaHeightSeries_small_bound (x : ℝ) (hx:0<x) :
    0≤dyckThetaHeightSeries x ∧
      dyckThetaHeightSeries x≤dyckThetaSmallBoundConstant*x := by
  let a:=Real.pi^2/x^2
  have ha : 0<a:=by unfold a; positivity
  have hp : Real.pi≠0:=Real.pi_ne_zero
  have hterm (j:ℕ) : dyckThetaGaussianTerm a j≤
      (2*x^4/Real.pi^4)*(1/((j:ℝ)+1)^2):=by
    unfold dyckThetaGaussianTerm
    have ht : 0<a*((j:ℝ)+1)^2:=by positivity
    have hj : (j:ℝ)+1≠0:=by positivity
    rw [show -a*((j:ℝ)+1)^2= -(a*((j:ℝ)+1)^2) by ring]
    calc
      _ ≤ ((j:ℝ)+1)^2*(2/(a*((j:ℝ)+1)^2)^2):=
        mul_le_mul_of_nonneg_left (dyckGaussianExp_neg_le_two_div_sq _ ht) (sq_nonneg _)
      _ = _ := by unfold a; field_simp [hj,hx.ne',hp]
  have hs := Summable.tsum_le_tsum hterm (dyckThetaGaussianTerm_summable _ ha)
    (dyckInverseSquare_summable.mul_left (2*x^4/Real.pi^4))
  rw [tsum_mul_left] at hs
  unfold dyckThetaHeightSeries dyckThetaSmallBoundConstant
  rw [if_pos hx]
  constructor
  · exact mul_nonneg (by positivity) (tsum_nonneg fun j=>(dyckThetaGaussianTerm_pos _ j).le)
  · calc
      _ ≤ (4*Real.pi^(5/2:ℝ)/x^3)*((2*x^4/Real.pi^4)*dyckInverseSquareSum):=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _:=by field_simp; ring

/-- Polynomial envelope for the actual wide-cap alternate terms;
the sharper exponential tail is not needed for the scaling exercise. Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckThetaAlternateTerm_abs_bound (x : ℝ) (hx:0<x) (j:ℕ) :
    |dyckThetaAlternateTerm x j|≤(8/x^2)*(1/((j:ℝ)+1)^2) := by
  let t:=((j:ℝ)+1)^2*x^2
  have ht : 0<t:=by unfold t; positivity
  have he : Real.exp (-(t/2))≤2/t:=by
    rw [Real.exp_neg,←one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) ht).2
    have h:=Real.add_one_le_exp (t/2)
    linarith
  have h1 : |1-2*t|≤1+2*t:=abs_le.2 ⟨by linarith,by linarith⟩
  have h2 : 1+2*t≤4*Real.exp (t/2):=by
    linarith [Real.add_one_le_exp (t/2)]
  unfold dyckThetaAlternateTerm
  rw [show 1-2*((j:ℝ)+1)^2*x^2=1-2*t by unfold t; ring,
    show -((j:ℝ)+1)^2*x^2= -t by unfold t; ring]
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (1+2*t)*Real.exp (-t):=mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (4*Real.exp (t/2))*Real.exp (-t):=mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 4*Real.exp (-(t/2)):=by
      rw [mul_assoc,←Real.exp_add,show t/2+ -t= -(t/2) by ring]
    _ ≤ 4*(2/t):=mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _:=by
      have hj : (j:ℝ)+1≠0:=by positivity
      unfold t
      field_simp [hx.ne',hj]
      ring

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckThetaHeightSeries_large_bound (x : ℝ) (hx:0<x) :
    |1-dyckThetaHeightSeries x|≤(16*dyckInverseSquareSum)/x^2 := by
  have ha := (dyckThetaAlternateTerm_summable x hx).norm
  have hsum := Summable.tsum_le_tsum
    (fun j=>by simpa only [Real.norm_eq_abs] using dyckThetaAlternateTerm_abs_bound x hx j)
    ha (dyckInverseSquare_summable.mul_left (8/x^2))
  rw [tsum_mul_left] at hsum
  have hnorm : |∑' j,dyckThetaAlternateTerm x j|≤∑' j,‖dyckThetaAlternateTerm x j‖:=by
    rw [←Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm ha
  rw [dyckThetaHeightSeries_eq_alternate x hx]
  rw [show 1-(1+2*(∑' j,dyckThetaAlternateTerm x j))=(-2)*(∑' j,dyckThetaAlternateTerm x j) by ring,
    abs_mul,show |(-2:ℝ)|=2 by norm_num]
  calc
    _ ≤ 2*(∑' j,‖dyckThetaAlternateTerm x j‖):=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ 2*((8/x^2)*dyckInverseSquareSum):=mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _:=by ring

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckThetaHeightSeries_tendsto_one :
    Tendsto dyckThetaHeightSeries atTop (𝓝 1) := by
  have h : Tendsto (fun x:ℝ=>16*dyckInverseSquareSum/x^2) atTop (𝓝 0):=by
    simpa only [← inv_pow,div_eq_mul_inv,zero_pow (by decide : 2≠0),mul_zero] using
      (tendsto_inv_atTop_zero.pow 2).const_mul (16*dyckInverseSquareSum)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa [Real.norm_eq_abs,abs_sub_comm] using dyckThetaHeightSeries_large_bound x hx

/-- The actual finite probability of a Dyck path lying below the
given integer cap, with all semilength n paths as the denominator. Math Workspace anchor: h-e0596aaa610b488c -/
def dyckRoofProbability (n h : ℕ) : ℝ :=
  (boundedDyckCount n h:ℝ)/(catalan n:ℝ)

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckRoofProbability_mono (n h k : ℕ) (hk : h≤k) :
    dyckRoofProbability n h≤dyckRoofProbability n k := by
  let f : BoundedDyckWord n h→BoundedDyckWord n k:=fun p=>
    ⟨p.val,p.prop.1,boundedDyckCap_mono p.val hk p.prop.2⟩
  have hf : Function.Injective f:=by
    intro a b he
    exact Subtype.ext (congrArg (fun p : BoundedDyckWord n k=>p.val) he)
  have hc : boundedDyckCount n h≤boundedDyckCount n k:=Fintype.card_le_of_injective f hf
  unfold dyckRoofProbability
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckRoofProbability_bounds (n h : ℕ) :
    0≤dyckRoofProbability n h ∧ dyckRoofProbability n h≤1 := by
  let f : BoundedDyckWord n h→{p:DyckWord // p.semilength=n}:=fun p=>⟨p.val,p.prop.1⟩
  have hf : Function.Injective f:=by
    intro a b he
    exact Subtype.ext (congrArg (fun p : {p:DyckWord // p.semilength=n}=>p.val) he)
  have hc : Fintype.card (BoundedDyckWord n h)≤Fintype.card {p:DyckWord // p.semilength=n}:=
    Fintype.card_le_of_injective f hf
  rw [DyckWord.card_dyckWord_semilength_eq_catalan] at hc
  have hcat : 0<(catalan n:ℝ):=by exact_mod_cast (show 0<catalan n by have h:=boundedDyckCatalan_positive n; omega)
  unfold dyckRoofProbability
  exact ⟨by positivity,(div_le_one hcat).2 (by exact_mod_cast hc)⟩

/-- Math Workspace anchor: h-e0596aaa610b488c -/
def dyckPowerRoof (n : ℕ) (c α : ℝ) : ℕ := ⌊c*(n:ℝ)^α⌋₊
/-- Math Workspace anchor: h-e0596aaa610b488c -/
def dyckPowerRoofCDF (n : ℕ) (c α : ℝ) : ℝ := dyckRoofProbability n (dyckPowerRoof n c α)

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckPowerRoof_relative (n : ℕ) (c α : ℝ) (hn:0<n) :
    c*(n:ℝ)^α/Real.sqrt (n:ℝ)=c*(n:ℝ)^(α-1/2):=by
  rw [Real.sqrt_eq_rpow,Real.rpow_sub (by exact_mod_cast hn)]
  ring

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckPowerRoof_eventually_le (c α x : ℝ) (hc:0<c) (ha:α<1/2) (hx:0<x) :
    ∀ᶠ n:ℕ in atTop, dyckPowerRoof n c α≤dyckHeightRoof n x := by
  have h : Tendsto (fun n:ℕ=>c*(n:ℝ)^(α-1/2)) atTop (𝓝 0):=by
    have h' := (tendsto_rpow_neg_atTop (show 0<1/2-α by linarith)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    rw [show -(1/2-α)=α-1/2 by ring] at h'
    simpa only [Function.comp_apply,mul_zero] using h'.const_mul c
  filter_upwards [eventually_gt_atTop 0,h.eventually_le_const hx] with n hn hle
  have hs : 0<Real.sqrt (n:ℝ):=by positivity
  rw [←dyckPowerRoof_relative n c α hn] at hle
  unfold dyckPowerRoof dyckHeightRoof
  exact Nat.le_floor ((Nat.floor_le (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))).trans
    ((div_le_iff₀ hs).1 hle))

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckPowerRoof_eventually_ge (c α x : ℝ) (hc:0<c) (ha:1/2<α) :
    ∀ᶠ n:ℕ in atTop, dyckHeightRoof n x≤dyckPowerRoof n c α := by
  have h' := (tendsto_rpow_atTop (show 0<α-1/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : Tendsto (fun n:ℕ=>c*(n:ℝ)^(α-1/2)) atTop atTop:=
    h'.const_mul_atTop hc
  filter_upwards [eventually_gt_atTop 0,(tendsto_atTop.1 h) x] with n hn hge
  have hs : 0<Real.sqrt (n:ℝ):=by positivity
  rw [←dyckPowerRoof_relative n c α hn] at hge
  unfold dyckPowerRoof dyckHeightRoof
  exact Nat.floor_le_floor ((le_div_iff₀ hs).1 hge)

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckPowerRoofCDF_subcritical (c α : ℝ) (hc:0<c) (ha:α<1/2) :
    Tendsto (fun n:ℕ=>dyckPowerRoofCDF n c α) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let K:=dyckThetaSmallBoundConstant
  have hK : 0≤K:=dyckThetaSmallBoundConstant_nonneg
  let x:=ε/(2*(K+1))
  have hx : 0<x:=by unfold x; positivity
  have hsmall : dyckThetaHeightSeries x<ε:=by
    have h := (dyckThetaHeightSeries_small_bound x hx).2
    have hKx : K*x<ε:=by
      unfold x
      rw [←mul_div_assoc]
      apply (div_lt_iff₀ (show 0<2*(K+1) by positivity)).2
      nlinarith [mul_nonneg hK hε.le]
    exact h.trans_lt hKx
  filter_upwards [dyckPowerRoof_eventually_le c α x hc ha hx,
    (dyckHeightFiniteCDF_tendsto x hx).eventually_lt_const hsmall] with n hn hp
  have hle := dyckRoofProbability_mono n _ _ hn
  change dyckPowerRoofCDF n c α≤dyckHeightFiniteCDF n x at hle
  have hnonneg : 0≤dyckPowerRoofCDF n c α := (dyckRoofProbability_bounds n _).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnonneg]
  exact hle.trans_lt hp

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckPowerRoofCDF_critical (c : ℝ) (hc:0<c) :
    Tendsto (fun n:ℕ=>dyckPowerRoofCDF n c (1/2)) atTop (𝓝 (dyckThetaHeightSeries c)) := by
  apply (dyckHeightFiniteCDF_tendsto c hc).congr
  intro n
  unfold dyckHeightFiniteCDF dyckHeightRoof dyckPowerRoofCDF dyckRoofProbability dyckPowerRoof
  rw [Real.sqrt_eq_rpow]

/-- Math Workspace anchor: h-e0596aaa610b488c -/
theorem dyckPowerRoofCDF_supercritical (c α : ℝ) (hc:0<c) (ha:1/2<α) :
    Tendsto (fun n:ℕ=>dyckPowerRoofCDF n c α) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N,hN⟩:=eventually_atTop.1 (dyckThetaHeightSeries_tendsto_one.eventually_const_lt
    (show 1-ε<1 by linarith))
  let x:=max N 1
  have hx : 0<x:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hxF : 1-ε<dyckThetaHeightSeries x:=hN _ (le_max_left _ _)
  filter_upwards [dyckPowerRoof_eventually_ge c α x hc ha,
    (dyckHeightFiniteCDF_tendsto x hx).eventually_const_lt hxF] with n hn hp
  have hle := dyckRoofProbability_mono n _ _ hn
  change dyckHeightFiniteCDF n x≤dyckPowerRoofCDF n c α at hle
  have hupper : dyckPowerRoofCDF n c α≤1:=(dyckRoofProbability_bounds n _).2
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith

end
end MathLibrary.AnalyticCombinatorics
