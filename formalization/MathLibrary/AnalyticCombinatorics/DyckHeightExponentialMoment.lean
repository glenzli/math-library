import MathLibrary.AnalyticCombinatorics.DyckHeightThetaLaw
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.AnalyticCombinatorics
open Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- All terms of the true upper tail are positive for x≥1. Math Workspace anchor: h-f4ead9e37daadd2f -/
def dyckThetaWideTailTerm (x : ℝ) (n : ℕ) : ℝ :=
  2*(2*((n:ℝ)+1)^2*x^2-1)*Real.exp (-((n:ℝ)+1)^2*x^2)

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
def dyckThetaWideTailRatio : ℝ := 8*Real.exp (-3)

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTailTerm_eq (x : ℝ) (n:ℕ) :
    dyckThetaWideTailTerm x n= -2*dyckThetaAlternateTerm x n := by
  unfold dyckThetaWideTailTerm dyckThetaAlternateTerm
  ring

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTail_eq_tsum (x : ℝ) (hx:0<x) :
    1-dyckThetaHeightSeries x=∑' n,dyckThetaWideTailTerm x n := by
  rw [dyckThetaHeightSeries_eq_alternate x hx]
  simp_rw [dyckThetaWideTailTerm_eq,tsum_mul_left]
  ring

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTailTerm_summable (x : ℝ) (hx:0<x) :
    Summable (dyckThetaWideTailTerm x) := by
  change Summable (fun n=>dyckThetaWideTailTerm x n)
  simp_rw [dyckThetaWideTailTerm_eq]
  exact (dyckThetaAlternateTerm_summable x hx).mul_left (-2)

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTailTerm_nonneg (x : ℝ) (hx:1≤x) (n:ℕ) :
    0≤dyckThetaWideTailTerm x n := by
  have hx2 : 1≤x^2:=by nlinarith
  have hn : 1≤((n:ℝ)+1)^2:=by
    have h:0≤(n:ℝ):=by positivity
    nlinarith
  have hmul : 1≤((n:ℝ)+1)^2*x^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hx2)]
  have hp : 0≤2*((n:ℝ)+1)^2*x^2-1:=by linarith
  unfold dyckThetaWideTailTerm
  positivity

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTailRatio_bounds :
    0<dyckThetaWideTailRatio ∧ dyckThetaWideTailRatio<1 := by
  unfold dyckThetaWideTailRatio
  refine ⟨by positivity,?_⟩
  have h1 : 2<Real.exp 1:=by
    have h := Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)
    norm_num at h
    exact h
  have h3 : 8<Real.exp 3:=by
    have h := pow_lt_pow_left₀ h1 (by norm_num:0≤(2:ℝ)) (by decide:3≠0)
    norm_num at h
    exact h
  rw [Real.exp_neg,←div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  exact h3

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTailTerm_succ_bound (x : ℝ) (hx:1≤x) (n:ℕ) :
    dyckThetaWideTailTerm x (n+1)≤dyckThetaWideTailRatio*dyckThetaWideTailTerm x n := by
  let a:=((n:ℝ)+1)^2*x^2
  let b:=((n:ℝ)+2)^2*x^2
  have hn : 0≤(n:ℝ):=by positivity
  have hx2 : 1≤x^2:=by nlinarith
  have ha : 1≤a:=by
    unfold a
    have hj : 1≤((n:ℝ)+1)^2:=by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hx2)]
  have hab : b≤4*a:=by
    unfold a b
    have hj : ((n:ℝ)+2)^2≤4*((n:ℝ)+1)^2:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg x)]
  have hba : 3≤b-a:=by
    unfold a b
    nlinarith [mul_nonneg hn (sq_nonneg x)]
  have hpoly : 2*(2*b-1)≤8*(2*(2*a-1)):=by linarith
  have hpoly0 : 0≤8*(2*(2*a-1)):=by linarith
  have he : Real.exp (-b)=Real.exp (-(b-a))*Real.exp (-a):=by
    rw [←Real.exp_add]
    congr 1
    ring
  have hexp : Real.exp (-(b-a))≤Real.exp (-3):=Real.exp_le_exp.mpr (by linarith)
  unfold dyckThetaWideTailTerm dyckThetaWideTailRatio
  push_cast
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
  rw [show -((n:ℝ)+2)^2*x^2 = -b by unfold b; ring,
    show -((n:ℝ)+1)^2*x^2 = -a by unfold a; ring,
    show 2*((n:ℝ)+2)^2*x^2 = 2*b by unfold b; ring,
    show 2*((n:ℝ)+1)^2*x^2 = 2*a by unfold a; ring]
  rw [he]
  calc
    _ ≤ (8*(2*(2*a-1)))*(Real.exp (-(b-a))*Real.exp (-a)):=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ (8*(2*(2*a-1)))*(Real.exp (-3)*Real.exp (-a)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (by positivity)) hpoly0
    _ = _:=by ring

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTailTerm_geom (x : ℝ) (hx:1≤x) (n:ℕ) :
    dyckThetaWideTailTerm x n≤dyckThetaWideTailTerm x 0*dyckThetaWideTailRatio^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    calc
      _ ≤ dyckThetaWideTailRatio*dyckThetaWideTailTerm x n:=dyckThetaWideTailTerm_succ_bound x hx n
      _ ≤ dyckThetaWideTailRatio*(dyckThetaWideTailTerm x 0*dyckThetaWideTailRatio^n):=
        mul_le_mul_of_nonneg_left ih dyckThetaWideTailRatio_bounds.1.le
      _ = _:=by rw [pow_succ]; ring

/-- Sharp exponential rate, with positive constants, for the actual
wide-height tail; sufficient to decide the borderline exponential moment. Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckThetaWideTail_bounds (x : ℝ) (hx:1≤x) :
    2*x^2*Real.exp (-x^2)≤1-dyckThetaHeightSeries x ∧
    1-dyckThetaHeightSeries x≤
      (4/(1-dyckThetaWideTailRatio))*x^2*Real.exp (-x^2) := by
  have hx' : 0<x:=lt_of_lt_of_le zero_lt_one hx
  have hx2 : 1≤x^2:=by nlinarith
  have ha := dyckThetaWideTailTerm_summable x hx'
  have hg := (summable_geometric_of_lt_one dyckThetaWideTailRatio_bounds.1.le
    dyckThetaWideTailRatio_bounds.2).mul_left (dyckThetaWideTailTerm x 0)
  have hl := ha.le_tsum 0 (fun n _=>dyckThetaWideTailTerm_nonneg x hx n)
  have hu := Summable.tsum_le_tsum (dyckThetaWideTailTerm_geom x hx) ha hg
  rw [tsum_mul_left,tsum_geometric_of_lt_one dyckThetaWideTailRatio_bounds.1.le
    dyckThetaWideTailRatio_bounds.2] at hu
  have h0 : dyckThetaWideTailTerm x 0=(4*x^2-2)*Real.exp (-x^2):=by
    unfold dyckThetaWideTailTerm
    norm_num
    ring
  rw [h0] at hl hu
  rw [dyckThetaWideTail_eq_tsum x hx']
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith : 2*x^2≤4*x^2-2) (Real.exp_pos _).le).trans hl
  · refine hu.trans ?_
    have h : (4*x^2-2)*Real.exp (-x^2)≤4*x^2*Real.exp (-x^2):=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    calc
      _ ≤ (4*x^2*Real.exp (-x^2))*(1-dyckThetaWideTailRatio)⁻¹:=
        mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sub_nonneg.mpr dyckThetaWideTailRatio_bounds.2.le))
      _ = _:=by ring

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
def dyckHeightExpTail (c x : ℝ) : ℝ :=
  (1-dyckThetaHeightSeries x)*(2*c*x*Real.exp (c*x^2))

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpTail_nonneg (c x : ℝ) (hc:0<c) (hx:0<x) :
    0≤dyckHeightExpTail c x:=by unfold dyckHeightExpTail; exact mul_nonneg (dyckHeightTail_nonneg x) (by positivity)

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpTail_continuous (c : ℝ) : Continuous (dyckHeightExpTail c) := by
  unfold dyckHeightExpTail
  exact (continuous_const.sub dyckThetaHeightSeries_continuous).mul (by fun_prop)

/-- The exact weighted layer-cake identity on the real Stieltjes law
previously constructed, using the actual positive derivative. Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpTail_lintegral (c : ℝ) (hc:0<c) :
    (∫⁻ x:ℝ,ENNReal.ofReal (Real.exp (c*x^2)-1) ∂dyckHeightLimitMeasure)=
      ∫⁻ x in Ioi (0:ℝ),ENNReal.ofReal (dyckHeightExpTail c x) := by
  let g : ℝ→ℝ:=fun x=>2*c*x*Real.exp (c*x^2)
  have hg : Continuous g:=by unfold g; fun_prop
  have hd (z:ℝ) : HasDerivAt (fun x:ℝ=>Real.exp (c*x^2)) (g z) z:=by
    have h := ((hasDerivAt_pow 2 z).const_mul c).exp
    convert h using 1
    unfold g
    norm_num
    ring
  have hint (z:ℝ) : (∫ t in 0..z,g t)=Real.exp (c*z^2)-1:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hg.intervalIntegrable 0 z)]
    simp
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),0≤g t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0<x:=hx
    unfold g
    positivity
  have h := lintegral_comp_eq_lintegral_meas_lt_mul dyckHeightLimitMeasure
    dyckHeightLimitMeasure_ae_nonneg measurable_id.aemeasurable
    (fun t _=>hg.intervalIntegrable 0 t) hnn
  simp only [hint] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change dyckHeightLimitMeasure (Ioi x)*ENNReal.ofReal (g x)=_
  rw [dyckHeightLimitMeasure_Ioi,←ENNReal.ofReal_mul (dyckHeightTail_nonneg x)]
  rfl

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpMoment_integrable_iff_tail (c : ℝ) (hc:0<c) :
    Integrable (fun x:ℝ=>Real.exp (c*x^2)) dyckHeightLimitMeasure ↔
      IntegrableOn (dyckHeightExpTail c) (Ioi (0:ℝ)) := by
  have he : Continuous (fun x:ℝ=>Real.exp (c*x^2)-1):=by fun_prop
  have he0 : ∀ᵐ x ∂dyckHeightLimitMeasure,0≤Real.exp (c*x^2)-1:=
    Eventually.of_forall fun x=>sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have ht0 : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),0≤dyckHeightExpTail c x:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact dyckHeightExpTail_nonneg c x hc hx
  have hiff := (lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable he0).symm
  rw [dyckHeightExpTail_lintegral c hc] at hiff
  have hiff' := lintegral_ofReal_ne_top_iff_integrable
    (dyckHeightExpTail_continuous c).aestronglyMeasurable ht0
  have hEq : Integrable (fun x:ℝ=>Real.exp (c*x^2)-1) dyckHeightLimitMeasure ↔
      IntegrableOn (dyckHeightExpTail c) (Ioi (0:ℝ)):=hiff.trans hiff'
  rw [←hEq]
  constructor
  · intro h
    exact h.sub (integrable_const 1)
  · intro h
    convert h.add (integrable_const 1) using 1
    funext x
    change Real.exp (c*x^2)=Real.exp (c*x^2)-1+1
    ring

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpTail_upper (c x : ℝ) (hc:0<c) (hx:1≤x) :
    dyckHeightExpTail c x≤(8*c/(1-dyckThetaWideTailRatio))*x^3*Real.exp (-(1-c)*x^2) := by
  unfold dyckHeightExpTail
  calc
    _ ≤ ((4/(1-dyckThetaWideTailRatio))*x^2*Real.exp (-x^2))*(2*c*x*Real.exp (c*x^2)):=
      mul_le_mul_of_nonneg_right (dyckThetaWideTail_bounds x hx).2 (by positivity)
    _ = _:=by
      rw [show -(1-c)*x^2=-x^2+c*x^2 by ring,Real.exp_add]
      ring

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpTail_lower (c x : ℝ) (hc:0<c) (hx:1≤x) :
    4*c*x^3*Real.exp ((c-1)*x^2)≤dyckHeightExpTail c x := by
  unfold dyckHeightExpTail
  calc
    _ = (2*x^2*Real.exp (-x^2))*(2*c*x*Real.exp (c*x^2)):=by
      rw [show (c-1)*x^2=-x^2+c*x^2 by ring,Real.exp_add]
      ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (dyckThetaWideTail_bounds x hx).1 (by positivity)

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpTail_integrable_subcritical (c : ℝ) (hc:0<c) (h1:c<1) :
    IntegrableOn (dyckHeightExpTail c) (Ioi (0:ℝ)) := by
  have hsmall : IntegrableOn (dyckHeightExpTail c) (Ioc 0 1):=
    ((dyckHeightExpTail_continuous c).integrableOn_Icc (a:=0) (b:=1)).mono_set Ioc_subset_Icc_self
  have hbase : IntegrableOn (fun x:ℝ=>x^3*Real.exp (-(1-c)*x^2)) (Ioi 0):=by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b:=1-c) (s:=3) (by linarith) (by norm_num)
    rw [show (3:ℝ)=(3:ℕ) by norm_num] at h
    simpa only [Real.rpow_natCast] using h
  have hbig : IntegrableOn (dyckHeightExpTail c) (Ioi 1):=by
    have hm : IntegrableOn (fun x:ℝ=>(8*c/(1-dyckThetaWideTailRatio))*x^3*Real.exp (-(1-c)*x^2)) (Ioi 1):=by
      have hz : Integrable (fun x:ℝ=>x^3*Real.exp (-(1-c)*x^2)) (volume.restrict (Ioi 1)):=
        hbase.mono_set (Ioi_subset_Ioi zero_le_one)
      have hb := hz.const_mul (8*c/(1-dyckThetaWideTailRatio))
      change Integrable _ (volume.restrict (Ioi (1:ℝ)))
      convert hb using 1
      funext x
      change _ = (8*c/(1-dyckThetaWideTailRatio))*(x^3*Real.exp (-(1-c)*x^2))
      ring
    refine hm.mono' (dyckHeightExpTail_continuous c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0<x:=lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs,abs_of_nonneg (dyckHeightExpTail_nonneg c x hc hx')]
    exact dyckHeightExpTail_upper c x hc hx.le
  have hs : Ioc (0:ℝ) 1∪Ioi 1=Ioi 0:=by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨hx,_⟩|hx) <;> linarith
    · intro hx
      by_cases h:x≤1
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [←hs]
  exact hsmall.union hbig

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpTail_not_integrable_critical (c : ℝ) (hc:1≤c) :
    ¬IntegrableOn (dyckHeightExpTail c) (Ioi (0:ℝ)) := by
  intro h
  have hbig : IntegrableOn (dyckHeightExpTail c) (Ioi 1):=
    h.mono_set (Ioi_subset_Ioi zero_le_one)
  have hone : Integrable (fun _:ℝ=>(1:ℝ)) (volume.restrict (Ioi (1:ℝ))):=by
    apply hbig.mono' (continuous_const.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_one]
    have hx' : 1<x:=hx
    have he : 1≤Real.exp ((c-1)*x^2):=Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x))
    have hx3 : 1≤x^3:=by simpa using pow_le_pow_left₀ zero_le_one hx'.le 3
    have hprod : 1≤4*c*x^3*Real.exp ((c-1)*x^2):=by
      calc
        _ ≤ (4:ℝ)*1*1*1:=by norm_num
        _ ≤ _:=by gcongr
    exact hprod.trans (dyckHeightExpTail_lower c x (by linarith) hx'.le)
  have hfin : IsFiniteMeasure (volume.restrict (Ioi (1:ℝ))):=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 hone
  letI := hfin
  have hf : (volume.restrict (Ioi (1:ℝ))) univ<∞:=measure_lt_top _ _
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioi] at hf
  exact (lt_irrefl _ hf)

/-- Ex27.5. Finite exponential moment of the true probability law
holds exactly below c=1, including rigorous divergence at c=1. Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpMoment_integrable_iff (c : ℝ) :
    Integrable (fun x:ℝ=>Real.exp (c*x^2)) dyckHeightLimitMeasure ↔ c<1 := by
  constructor
  · intro h
    by_contra hn
    have hc : 1≤c:=le_of_not_gt hn
    exact dyckHeightExpTail_not_integrable_critical c hc
      ((dyckHeightExpMoment_integrable_iff_tail c (by linarith)).1 h)
  · intro hc
    by_cases hpos:0<c
    · exact (dyckHeightExpMoment_integrable_iff_tail c hpos).2
        (dyckHeightExpTail_integrable_subcritical c hpos hc)
    · have hnonpos : c≤0:=le_of_not_gt hpos
      refine (integrable_const (μ:=dyckHeightLimitMeasure) (1:ℝ)).mono' (by fun_prop) ?_
      exact Eventually.of_forall fun x=>by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hnonpos (sq_nonneg _))

/-- Math Workspace anchor: h-f4ead9e37daadd2f -/
theorem dyckHeightExpMoment_finite_iff (c : ℝ) :
    (∫⁻ x:ℝ,ENNReal.ofReal (Real.exp (c*x^2)) ∂dyckHeightLimitMeasure)<∞ ↔ c<1 := by
  rw [lt_top_iff_ne_top,lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop) (Eventually.of_forall fun _=>(Real.exp_pos _).le)]
  exact dyckHeightExpMoment_integrable_iff c

end
end MathLibrary.AnalyticCombinatorics
