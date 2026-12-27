import MathLibrary.SpecialFunctions.QGammaBeta
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MathLibrary.SpecialFunctions
open Set Filter
open scoped BigOperators Topology

/-- The non-affine logarithmic summands of the real q-Gamma function. -/
noncomputable def qGammaLogTerm (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -Real.log (1-q^(x+(n:ℝ)))

/-- First derivative of the logarithmic summand. -/
noncomputable def qGammaLogTermD (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.log q * q^(x+(n:ℝ)) / (1-q^(x+(n:ℝ)))

/-- Second derivative of the logarithmic summand. -/
noncomputable def qGammaLogTermDD (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.log q)^2 * q^(x+(n:ℝ)) / (1-q^(x+(n:ℝ)))^2

private theorem factor_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (n : ℕ) :
    0 < 1-q^(x+(n:ℝ)) := sub_pos.mpr (Real.rpow_lt_one hq.le hq1 (by positivity))

private theorem pow_deriv {q x : ℝ} (hq : 0 < q) (n : ℕ) :
    HasDerivAt (fun y : ℝ => q^(y+(n:ℝ))) (Real.log q * q^(x+(n:ℝ))) x := by
  simpa only [mul_one, id] using (hasDerivAt_id x |>.add_const (n:ℝ) |>.const_rpow hq)

/-- Math Workspace anchor: h-25c128926d10e387. Actual first derivative of each summand. -/
theorem q_gamma_log_term_deriv {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (n : ℕ) :
    HasDerivAt (qGammaLogTerm q n) (qGammaLogTermD q n x) x := by
  have h := ((pow_deriv (x:=x) hq n).const_sub 1).log (factor_pos hq hq1 hx n).ne'
  simpa only [qGammaLogTerm, qGammaLogTermD, neg_div, neg_neg, Pi.neg_apply] using h.neg

/-- Math Workspace anchor: h-25c128926d10e387. Actual second derivative of each summand. -/
theorem q_gamma_log_term_deriv2 {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (n : ℕ) :
    HasDerivAt (qGammaLogTermD q n) (qGammaLogTermDD q n x) x := by
  have h := pow_deriv (x:=x) hq n
  have hd := (h.const_mul (Real.log q)).div (h.const_sub 1) (factor_pos hq hq1 hx n).ne'
  convert hd using 1
  unfold qGammaLogTermDD
  congr 1
  ring

private theorem pow_bound {q a x : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hax : a < x) (n : ℕ) :
    0 < q^(x+(n:ℝ)) ∧ q^(x+(n:ℝ)) ≤ q^a*q^n ∧
      q^a*q^n ≤ q^a ∧ 0 < 1-q^a ∧ 1-q^a ≤ 1-q^(x+(n:ℝ)) := by
  have hqpos : 0 < q^(x+(n:ℝ)) := Real.rpow_pos_of_pos hq _
  have ha' : 0 < q^a := Real.rpow_pos_of_pos hq _
  have hd : q^(x+(n:ℝ)) ≤ q^a*q^n := by
    rw [← Real.rpow_natCast q n, ← Real.rpow_add hq]
    exact Real.rpow_le_rpow_of_exponent_ge hq hq1.le (by linarith)
  have hqpow : q^n ≤ 1 := pow_le_one₀ hq.le hq1.le
  have hbound : q^a*q^n ≤ q^a := mul_le_of_le_one_right ha'.le hqpow
  have hp : 0 < 1-q^a := sub_pos.mpr (Real.rpow_lt_one hq.le hq1 ha)
  exact ⟨hqpos,hd,hbound,hp,sub_le_sub_left (hd.trans hbound) _⟩

private theorem d1_majorant {q a x : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hax : a < x) (n : ℕ) :
    ‖qGammaLogTermD q n x‖ ≤ (|Real.log q| * q^a/(1-q^a))*q^n := by
  obtain ⟨hp,hb,_,hden,hdenle⟩ := pow_bound hq hq1 ha hax n
  have hnum : 0 ≤ |Real.log q| * q^(x+(n:ℝ)) := mul_nonneg (abs_nonneg _) hp.le
  unfold qGammaLogTermD
  rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp, abs_of_pos (hden.trans_le hdenle)]
  calc
    _ ≤ |Real.log q| * q^(x+(n:ℝ))/(1-q^a) := div_le_div_of_nonneg_left hnum hden hdenle
    _ ≤ |Real.log q| * (q^a*q^n)/(1-q^a) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hden.le
    _ = _ := by ring

private theorem d2_majorant {q a x : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hax : a < x) (n : ℕ) :
    ‖qGammaLogTermDD q n x‖ ≤ ((Real.log q)^2*q^a/(1-q^a)^2)*q^n := by
  obtain ⟨hp,hb,_,hden,hdenle⟩ := pow_bound hq hq1 ha hax n
  have hnum : 0 ≤ (Real.log q)^2*q^(x+(n:ℝ)) := mul_nonneg (sq_nonneg _) hp.le
  have hds : (1-q^a)^2 ≤ (1-q^(x+(n:ℝ)))^2 :=
    (sq_le_sq₀ hden.le (hden.trans_le hdenle).le).2 hdenle
  unfold qGammaLogTermDD
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum (sq_nonneg _))]
  calc
    _ ≤ (Real.log q)^2*q^(x+(n:ℝ))/(1-q^a)^2 := div_le_div_of_nonneg_left hnum (sq_pos_of_pos hden) hds
    _ ≤ (Real.log q)^2*(q^a*q^n)/(1-q^a)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

private theorem term_majorant {q a x : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hax : a < x) (n : ℕ) :
    ‖qGammaLogTerm q n x‖ ≤ (q^a/(1-q^a))*q^n := by
  obtain ⟨hp,hb,_,hden,hdenle⟩ := pow_bound hq hq1 ha hax n
  have hpos : 0 < 1-q^(x+(n:ℝ)) := hden.trans_le hdenle
  have hlt : 1-q^(x+(n:ℝ)) < 1 := by linarith
  unfold qGammaLogTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hlt.le)),
    ← Real.log_inv]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  calc
    _ ≤ (1-q^(x+(n:ℝ)))⁻¹-1 := hlog
    _ = q^(x+(n:ℝ))/(1-q^(x+(n:ℝ))) := by field_simp; ring
    _ ≤ q^(x+(n:ℝ))/(1-q^a) := div_le_div_of_nonneg_left hp.le hden hdenle
    _ ≤ (q^a*q^n)/(1-q^a) := div_le_div_of_nonneg_right hb hden.le
    _ = _ := by ring

private theorem geom_summable {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (C : ℝ) :
    Summable (fun n : ℕ => C*q^n) := (summable_geometric_of_lt_one hq.le hq1).mul_left C

/-- Math Workspace anchor: h-25c128926d10e387. Summable simultaneous majorants on every ray x>a>0. -/
theorem q_gamma_log_series_majorants {q a : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    ∃ M0 M1 M2 : ℕ → ℝ,
      Summable M0 ∧ Summable M1 ∧ Summable M2 ∧
      (∀ n, 0≤M0 n ∧ 0≤M1 n ∧ 0≤M2 n) ∧
      ∀ n x, a < x → ‖qGammaLogTerm q n x‖ ≤ M0 n ∧
        ‖qGammaLogTermD q n x‖ ≤ M1 n ∧ ‖qGammaLogTermDD q n x‖ ≤ M2 n := by
  refine ⟨fun n => (q^a/(1-q^a))*q^n,
    fun n => (|Real.log q| * q^a/(1-q^a))*q^n,
    fun n => ((Real.log q)^2*q^a/(1-q^a)^2)*q^n,
    geom_summable hq hq1 _, geom_summable hq hq1 _, geom_summable hq hq1 _, ?_, ?_⟩
  · have hden := sub_pos.mpr (Real.rpow_lt_one hq.le hq1 ha)
    have hp := Real.rpow_pos_of_pos hq a
    intro n
    exact ⟨mul_nonneg (div_nonneg hp.le hden.le) (pow_nonneg hq.le _),
      mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hp.le) hden.le) (pow_nonneg hq.le _),
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hp.le) (sq_nonneg _)) (pow_nonneg hq.le _)⟩
  · exact fun n x hax => ⟨term_majorant hq hq1 ha hax n,d1_majorant hq hq1 ha hax n,d2_majorant hq hq1 ha hax n⟩

/-- Math Workspace anchor: h-25c128926d10e387. Absolute summation of all three series is uniform on x>a>0. -/
theorem q_gamma_log_series_uniform_absolute {q a : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun x : ℝ => ∑ n ∈ s, ‖qGammaLogTerm q n x‖)
      (fun x : ℝ => ∑' n : ℕ, ‖qGammaLogTerm q n x‖) atTop (Ioi a) ∧
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun x : ℝ => ∑ n ∈ s, ‖qGammaLogTermD q n x‖)
      (fun x : ℝ => ∑' n : ℕ, ‖qGammaLogTermD q n x‖) atTop (Ioi a) ∧
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun x : ℝ => ∑ n ∈ s, ‖qGammaLogTermDD q n x‖)
      (fun x : ℝ => ∑' n : ℕ, ‖qGammaLogTermDD q n x‖) atTop (Ioi a) := by
  obtain ⟨M0,M1,M2,h0,h1,h2,_,hb⟩ := q_gamma_log_series_majorants hq hq1 ha
  exact ⟨tendstoUniformlyOn_tsum h0 (fun n x hx => by simpa only [norm_norm] using (hb n x hx).1),
    tendstoUniformlyOn_tsum h1 (fun n x hx => by simpa only [norm_norm] using (hb n x hx).2.1),
    tendstoUniformlyOn_tsum h2 (fun n x hx => by simpa only [norm_norm] using (hb n x hx).2.2)⟩

private theorem log_sum_deriv {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∑' n, qGammaLogTerm q n y) (∑' n, qGammaLogTermD q n x) x := by
  let a := x/2
  have ha : 0<a := by dsimp [a]; positivity
  have hax : a<x := by dsimp [a]; linarith
  obtain ⟨M0,M1,_,h0,h1,_,_,hb⟩ := q_gamma_log_series_majorants hq hq1 ha
  refine hasDerivAt_tsum_of_isPreconnected h1 (t:=Ioi a) isOpen_Ioi isPreconnected_Ioi
    (fun n y hy => q_gamma_log_term_deriv hq hq1 (ha.trans hy) n) (fun n y hy => (hb n y hy).2.1)
    (y₀:=x) hax (h0.of_norm_bounded (fun n => (hb n x hax).1)) hax

private theorem derivative_sum_deriv {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∑' n, qGammaLogTermD q n y) (∑' n, qGammaLogTermDD q n x) x := by
  let a := x/2
  have ha : 0<a := by dsimp [a]; positivity
  have hax : a<x := by dsimp [a]; linarith
  obtain ⟨_,M1,M2,_,h1,h2,_,hb⟩ := q_gamma_log_series_majorants hq hq1 ha
  refine hasDerivAt_tsum_of_isPreconnected h2 (t:=Ioi a) isOpen_Ioi isPreconnected_Ioi
    (fun n y hy => q_gamma_log_term_deriv2 hq hq1 (ha.trans hy) n)
    (fun n y hy => (hb n y hy).2.2)
    (y₀:=x) hax (h1.of_norm_bounded (fun n => (hb n x hax).2.1)) hax

private theorem log_product_eq {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Real.log (qGammaProduct q x) = -(∑' n, qGammaLogTerm q n x) := by
  let a := x/2
  have ha : 0<a := by dsimp [a]; positivity
  have hax : a<x := by dsimp [a]; linarith
  obtain ⟨M0,_,_,h0,_,_,_,hb⟩ := q_gamma_log_series_majorants hq hq1 ha
  have hs : Summable (fun n => qGammaLogTerm q n x) := h0.of_norm_bounded (fun n => (hb n x hax).1)
  have hlog : Summable (fun n : ℕ => Real.log (1-q^(x+(n:ℝ)))) := by
    simpa only [qGammaLogTerm, neg_neg] using hs.neg
  unfold qGammaProduct
  rw [← Real.rexp_tsum_eq_tprod (factor_pos hq hq1 hx) hlog, Real.log_exp]
  simp only [qGammaLogTerm, tsum_neg, neg_neg]

/-- Math Workspace anchor: h-25c128926d10e387. The actual log-q-Gamma expansion. -/
theorem q_gamma_log_expansion {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Real.log (qGammaReal q x) = (1-x)*Real.log (1-q) + Real.log (qGammaProduct q 1) +
      ∑' n, qGammaLogTerm q n x := by
  have h1 := q_gamma_product_pos hq hq1 zero_lt_one
  have h2 := q_gamma_product_pos hq hq1 hx
  have hq' := sub_pos.mpr hq1
  unfold qGammaReal
  rw [Real.log_mul (Real.rpow_pos_of_pos hq' _).ne' (div_pos h1 h2).ne',
    Real.log_rpow hq', Real.log_div h1.ne' h2.ne', log_product_eq hq hq1 hx]
  ring

/-- Math Workspace anchor: h-d080256ba02267aa. Actual first derivative of log-q-Gamma. -/
theorem q_gamma_log_deriv {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (qGammaReal q y))
      (-Real.log (1-q) + ∑' n, qGammaLogTermD q n x) x := by
  have ha : HasDerivAt (fun y : ℝ => (1-y)*Real.log (1-q) + Real.log (qGammaProduct q 1))
      (-Real.log (1-q)) x := by
    simpa only [id, neg_one_mul] using
      ((((hasDerivAt_id x).const_sub 1).mul_const (Real.log (1-q))).add_const (Real.log (qGammaProduct q 1)))
  have h := ha.add (log_sum_deriv hq hq1 hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact q_gamma_log_expansion hq hq1 hy

/-- Math Workspace anchor: h-d080256ba02267aa. Actual second derivative exists and is the summand derivative sum. -/
theorem q_gamma_log_deriv2_sum {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasDerivAt (deriv (fun y => Real.log (qGammaReal q y))) (∑' n, qGammaLogTermDD q n x) x := by
  have h := (derivative_sum_deriv hq hq1 hx).const_add (-Real.log (1-q))
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (q_gamma_log_deriv hq hq1 hy).deriv

/-- Math Workspace anchor: h-d080256ba02267aa. Exact second derivative formula. -/
theorem q_gamma_log_second_derivative {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    deriv (deriv (fun y => Real.log (qGammaReal q y))) x =
      (Real.log q)^2 * ∑' n : ℕ, q^(x+(n:ℝ))/(1-q^(x+(n:ℝ)))^2 := by
  rw [(q_gamma_log_deriv2_sum hq hq1 hx).deriv, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold qGammaLogTermDD
  ring

/-- Math Workspace anchor: h-d080256ba02267aa. Strictly positive log-q-Gamma curvature. -/
theorem q_gamma_log_curvature_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < deriv (deriv (fun y => Real.log (qGammaReal q y))) x := by
  let a := x/2
  have ha : 0<a := by dsimp [a]; positivity
  have hax : a<x := by dsimp [a]; linarith
  obtain ⟨_,_,M2,_,_,hM2,_,hb⟩ := q_gamma_log_series_majorants hq hq1 ha
  have hsum : Summable (fun n => qGammaLogTermDD q n x) :=
    hM2.of_norm_bounded (fun n => (hb n x hax).2.2)
  have hpos (n : ℕ) : 0 < qGammaLogTermDD q n x :=
    div_pos (mul_pos (sq_pos_of_ne_zero (Real.log_neg hq hq1).ne)
      (Real.rpow_pos_of_pos hq _)) (sq_pos_of_pos (factor_pos hq hq1 hx n))
  rw [(q_gamma_log_deriv2_sum hq hq1 hx).deriv]
  exact hsum.tsum_pos (fun n => (hpos n).le) 0 (hpos 0)

/-- Math Workspace anchor: h-d080256ba02267aa. Strict log-convexity on the positive real axis. -/
theorem q_gamma_real_strict_log_convex {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    StrictConvexOn ℝ (Ioi 0) (fun x => Real.log (qGammaReal q x)) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
  · intro x hx
    exact (q_gamma_log_deriv hq hq1 hx).continuousAt.continuousWithinAt
  · intro x hx
    exact q_gamma_log_curvature_pos hq hq1 hx

end MathLibrary.SpecialFunctions
