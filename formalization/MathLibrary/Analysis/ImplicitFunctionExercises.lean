import MathLibrary.Analysis.InverseImplicit
import MathLibrary.Analysis.LevelSetExamples
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Implicit-function exercises

The local graph and regularity claims here refer to the actual defining
equations. In particular, a failure of a single-valued chart is witnessed by
two different points in every proposed product neighborhood.
-/

open Filter Set
open scoped NNReal Topology

namespace MathLibrary.Analysis

/-- The equation (y+y^3=x) on the stated open unit intervals defines a
function with optimal Lipschitz constant one. -/
theorem cubic_linear_implicit_root :
    ∃ g : ℝ → ℝ,
      (∀ x ∈ Ioo (-1 : ℝ) 1, g x ∈ Ioo (-1 : ℝ) 1 ∧ g x + g x ^ 3 = x ∧
        ∀ y ∈ Ioo (-1 : ℝ) 1, y + y ^ 3 = x → y = g x) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ x' ∈ Ioo (-1 : ℝ) 1, |g x - g x'| ≤ |x - x'|) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (1 / (1 + 3 * g x ^ 2)) x) ∧
      ∀ L : ℝ,
        (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ x' ∈ Ioo (-1 : ℝ) 1, |g x - g x'| ≤ L * |x - x'|) →
        1 ≤ L := by
  let U := Ioo (-1 : ℝ) 1
  let φ (y : ℝ) := y + y ^ 3
  have hder (y : ℝ) : HasDerivAt φ (1 + 3 * y ^ 2) y := by
    simpa only [φ, id, Nat.cast_ofNat] using (hasDerivAt_id y).add (hasDerivAt_pow 3 y)
  have roots (x : ℝ) (hx : x ∈ U) :
      ∃ y ∈ U, φ y - x = 0 ∧
        (∀ z ∈ Icc (-1 : ℝ) 1, φ z - x = 0 → z = y) ∧
        ∀ z ∈ Icc (-1 : ℝ) 1, |z - y| ≤ |φ z - x| := by
    have hd (y : ℝ) : HasDerivAt (fun z => φ z - x) (1 + 3 * y ^ 2) y :=
      (hder y).sub_const x
    have hminus : φ (-1) - x < 0 := by dsimp [φ]; nlinarith [hx.1]
    have hplus : 0 < φ 1 - x := by dsimp [φ]; nlinarith [hx.2]
    simpa only [one_mul] using
      exists_unique_interval_root_with_residual_bound (m := 1) (by norm_num)
        zero_lt_one (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y _ => by rw [(hd y).deriv]; nlinarith [sq_nonneg y]) hminus hplus
  let g (x : ℝ) : ℝ := if h : x ∈ U then (roots x h).choose else 0
  have hg (x : ℝ) (hx : x ∈ U) :
      g x ∈ U ∧ φ (g x) - x = 0 ∧
        (∀ z ∈ Icc (-1 : ℝ) 1, φ z - x = 0 → z = g x) ∧
        ∀ z ∈ Icc (-1 : ℝ) 1, |z - g x| ≤ |φ z - x| := by
    simpa only [g, dif_pos hx] using (roots x hx).choose_spec
  have hgInv (x : ℝ) (hx : x ∈ U) : φ (g x) = x := sub_eq_zero.mp (hg x hx).2.1
  have hLip (x : ℝ) (hx : x ∈ U) (y : ℝ) (hy : y ∈ U) : |g x - g y| ≤ |x - y| := by
    have ht := (hg x hx).2.2.2 (g y) (Ioo_subset_Icc_self (hg y hy).1)
    rwa [hgInv y hy, abs_sub_comm (g y), abs_sub_comm y] at ht
  have hL : LipschitzOnWith 1 g U := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hLip x hx y hy
  have hD (x : ℝ) (hx : x ∈ U) : HasDerivAt g (1 / (1 + 3 * g x ^ 2)) x := by
    have hU : IsOpen U := isOpen_Ioo
    have hcont := (hL.continuousOn x hx).continuousAt (hU.mem_nhds hx)
    have hmem : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
    have hinv : ∀ᶠ z in 𝓝 x, φ (g z) = z := hmem.mono fun z hz => hgInv z hz
    simpa only [one_div] using HasDerivAt.of_local_left_inverse hcont (hder (g x))
      (by positivity) hinv
  have h0 : (0 : ℝ) ∈ U := by norm_num [U]
  have hg0 : g 0 = 0 := ((hg 0 h0).2.2.1 0 (by norm_num) (by norm_num [φ])).symm
  refine ⟨g, fun x hx => ⟨(hg x hx).1, hgInv x hx, fun y hy h =>
    (hg x hx).2.2.1 y (Ioo_subset_Icc_self hy) (sub_eq_zero.mpr h)⟩, hLip, hD, ?_⟩
  intro L hL'
  have h0Deriv : HasDerivAt g 1 0 := by simpa [hg0] using hD 0 h0
  have hU : U ∈ 𝓝[≠] (0 : ℝ) := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0)
  have hslope : ∀ᶠ x in 𝓝[≠] (0 : ℝ), slope g 0 x ≤ L := by
    filter_upwards [hU, self_mem_nhdsWithin] with x hx hxne
    have hne : x ≠ 0 := hxne
    calc
      slope g 0 x ≤ |slope g 0 x| := le_abs_self _
      _ = |g x - g 0| / |x| := by simp only [slope_fun_def_field, sub_zero, abs_div]
      _ ≤ L := (div_le_iff₀ (abs_pos.mpr hne)).mpr (by simpa using hL' x hx 0 h0)
  exact le_of_tendsto h0Deriv.tendsto_slope hslope

/-- Height on the semicubical cusp (y^3=x^2). -/
noncomputable def semicubical_height (x : ℝ) : ℝ :=
  |x| ^ (2 / 3 : ℝ)

theorem semicubical_height_root (x y : ℝ) :
    y ^ 3 - x ^ 2 = 0 ↔ y = semicubical_height x := by
  have hc : semicubical_height x ^ 3 = x ^ 2 := by
    rw [semicubical_height, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x),
      show (2 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two, sq_abs]
  have hmono : StrictMono (fun t : ℝ => t ^ 3) := Odd.strictMono_pow (by decide : Odd (3 : ℕ))
  exact ⟨fun h => hmono.injective ((sub_eq_zero.mp h).trans hc.symm), fun h => sub_eq_zero.mpr (h ▸ hc)⟩

private theorem semicubical_height_zero : semicubical_height 0 = 0 := by
  simp [semicubical_height, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]

theorem semicubical_height_right_quotient :
    (∀ x > (0 : ℝ), (semicubical_height x - semicubical_height 0) / x = x ^ (-1 / 3 : ℝ)) ∧
      Tendsto (fun x => (semicubical_height x - semicubical_height 0) / x) (𝓝[>] 0) atTop := by
  have h (x : ℝ) (hx : 0 < x) :
      (semicubical_height x - semicubical_height 0) / x = x ^ (-1 / 3 : ℝ) := by
    rw [semicubical_height_zero, sub_zero, semicubical_height, abs_of_pos hx,
      show (-1 / 3 : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one hx.ne']
  refine ⟨h, (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 / 3 : ℝ) < 0)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (h x hx).symm

theorem semicubical_origin_regularity :
    let F (p : ℝ × ℝ) := p.2 ^ 3 - p.1 ^ 2
    ContDiff ℝ 1 F ∧ F (0, 0) = 0 ∧ HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) ∧
      ContinuousAt semicubical_height 0 ∧ ¬DifferentiableAt ℝ semicubical_height 0 ∧
      ¬ ∃ L > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x, |x| < δ → |semicubical_height x - semicubical_height 0| ≤ L * |x| := by
  intro F
  have hlim := semicubical_height_right_quotient.2
  refine ⟨by dsimp [F]; fun_prop, by norm_num [F], ?_, ?_, ?_, ?_⟩
  · have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hy : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    simpa [F] using (hy.pow 3).sub (hx.pow 2)
  · exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).comp continuous_abs).continuousAt
  · intro hD
    have hSlope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
      hD.hasDerivAt.hasDerivWithinAt
    rw [show slope semicubical_height 0 =
      (fun x => (semicubical_height x - semicubical_height 0) / x) from
      funext fun _ => by simp only [slope_fun_def_field, sub_zero]] at hSlope
    exact not_tendsto_nhds_of_tendsto_atTop hlim _ hSlope
  · rintro ⟨L, hL, δ, hδ, hbound⟩
    have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝[>] 0 := nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)
    have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        0 < x ∧ |x| < δ ∧ L < (semicubical_height x - semicubical_height 0) / x := by
      filter_upwards [self_mem_nhdsWithin, hball, hlim.eventually_gt_atTop L] with x hx hball hlimx
      exact ⟨hx, by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hball, hlimx⟩
    obtain ⟨x, hx, hNear, hlt⟩ := hnear.exists
    have hh := hbound x hNear
    rw [abs_of_pos hx] at hh
    exact (lt_div_iff₀ hx).mp hlt |>.not_ge ((le_abs_self _).trans hh)

private theorem semicubical_abscissa_square {y : ℝ} (hy : 0 ≤ y) :
    (y ^ (3 / 2 : ℝ)) ^ 2 = y ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy,
    show (3 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]

theorem semicubical_abscissae {y : ℝ} (hy : 0 < y) (x : ℝ) :
    y ^ 3 - x ^ 2 = 0 ↔ x = y ^ (3 / 2 : ℝ) ∨ x = -(y ^ (3 / 2 : ℝ)) := by
  rw [sub_eq_zero, ← semicubical_abscissa_square hy.le, eq_comm]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- Every open rectangle at the cusp contains both abscissas of some
positive height. -/
theorem semicubical_no_abscissa_graph {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (h0U : 0 ∈ U) (h0V : 0 ∈ V) :
    (∃ y ∈ V, 0 < y ∧ y ^ (3 / 2 : ℝ) ∈ U ∧ -(y ^ (3 / 2 : ℝ)) ∈ U ∧
        y ^ 3 - (y ^ (3 / 2 : ℝ)) ^ 2 = 0 ∧ y ^ 3 - (-(y ^ (3 / 2 : ℝ))) ^ 2 = 0) ∧
      ¬ ∃ h : ℝ → ℝ, ∀ x ∈ U, ∀ y ∈ V, y ^ 3 - x ^ 2 = 0 ↔ x = h y := by
  have hc := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hz : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have hp : ∀ᶠ y in 𝓝 (0 : ℝ), y ^ (3 / 2 : ℝ) ∈ U := hc.continuousAt.tendsto (by
    simpa only [hz] using hU.mem_nhds h0U)
  have hn : ∀ᶠ y in 𝓝 (0 : ℝ), -(y ^ (3 / 2 : ℝ)) ∈ U := hc.neg.continuousAt.tendsto (by
    simpa only [hz, neg_zero] using hU.mem_nhds h0U)
  have hVmem : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ V := hV.mem_nhds h0V
  have hnear : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ V ∧ y ^ (3 / 2 : ℝ) ∈ U ∧ -(y ^ (3 / 2 : ℝ)) ∈ U :=
    hVmem.and (hp.and hn)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let y := r / 2
  have hy : 0 < y := by dsimp [y]; positivity
  have hyr : y < r := by dsimp [y]; linarith
  obtain ⟨hyV, hpU, hnU⟩ := hball (show y ∈ Metric.ball (0 : ℝ) r by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy] using hyr)
  have hpz := (semicubical_abscissae hy (y ^ (3 / 2 : ℝ))).mpr (Or.inl rfl)
  have hnz := (semicubical_abscissae hy (-(y ^ (3 / 2 : ℝ)))).mpr (Or.inr rfl)
  refine ⟨⟨y, hyV, hy, hpU, hnU, hpz, hnz⟩, ?_⟩
  rintro ⟨h, hh⟩
  have heq := ((hh _ hpU y hyV).mp hpz).trans ((hh _ hnU y hyV).mp hnz).symm
  linarith [Real.rpow_pos_of_pos hy (3 / 2 : ℝ)]

/-- The quadratic form of the oblique ellipse in the plane. -/
def ellipse_quadratic_form (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

theorem ellipse_quadratic_differential (p h : ℝ × ℝ) :
    fderiv ℝ ellipse_quadratic_form p h = (2 * p.1 + p.2) * h.1 + (p.1 + 2 * p.2) * h.2 := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hd := ((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L h) hd.fderiv
  change fderiv ℝ ellipse_quadratic_form p h = _ at he
  rw [he]
  simp [ContinuousLinearMap.fst, ContinuousLinearMap.snd, smul_eq_mul]
  ring

theorem ellipse_regular_level :
    ContDiff ℝ 1 ellipse_quadratic_form ∧ (∃ p : ℝ × ℝ, ellipse_quadratic_form p = 3) ∧
      ∀ p : ℝ × ℝ, ellipse_quadratic_form p = 3 → fderiv ℝ ellipse_quadratic_form p ≠ 0 := by
  refine ⟨by unfold ellipse_quadratic_form; fun_prop, ⟨(1, 1), by norm_num [ellipse_quadratic_form]⟩, ?_⟩
  intro p hp hzero
  have hfirst := ellipse_quadratic_differential p (1, 0)
  have hsecond := ellipse_quadratic_differential p (0, 1)
  simp only [hzero, ContinuousLinearMap.zero_apply, mul_zero, mul_one, add_zero, zero_add] at hfirst hsecond
  have hx : p.1 = 0 := by linarith
  have hy : p.2 = 0 := by linarith
  norm_num [ellipse_quadratic_form, hx, hy] at hp

/-- The graph represents the entire level set in a product of open coordinate
neighborhoods, and stays inside the vertical neighborhood. -/
def HasVerticalLevelGraphAt (F : ℝ × ℝ → ℝ) (v : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ (U V : Set ℝ) (g : ℝ → ℝ),
    IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ MapsTo g U V ∧
      ∀ x ∈ U, ∀ y ∈ V, F (x, y) = v ↔ y = g x

/-- An affine change of coordinates carries the two circle heights at the
east point to two heights near either vertical tip of this ellipse. -/
theorem ellipse_two_heights_near_tip {s : ℝ} (hs : s ^ 2 = 1) {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hx : 2 * s ∈ U) (hy : -s ∈ V) :
    ∃ x ∈ U, ∃ y ∈ V, ∃ z ∈ V, y ≠ z ∧
      ellipse_quadratic_form (x, y) = 3 ∧ ellipse_quadratic_form (x, z) = 3 := by
  let T (p : ℝ × ℝ) := (2 * s * p.1, Real.sqrt 3 * p.2 - s * p.1)
  have hT : Continuous T := by unfold T; fun_prop
  have hTw : IsOpen (T ⁻¹' (U ×ˢ V)) := (hU.prod hV).preimage hT
  have hEast : ((1, 0) : ℝ × ℝ) ∈ T ⁻¹' (U ×ˢ V) := by
    change (2 * s * 1, Real.sqrt 3 * 0 - s * 1) ∈ U ×ˢ V
    simpa only [mul_one, mul_zero, zero_sub] using (show (2 * s, -s) ∈ U ×ˢ V from ⟨hx, hy⟩)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hTw.mem_nhds hEast)
  have hCircle := (unit_circle_no_vertical_graph_at_east
    (U := Metric.ball 1 r) (V := Metric.ball 0 r) Metric.isOpen_ball Metric.isOpen_ball
    (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)).2.1
  obtain ⟨X, hX, _, t, ht, htV, hnegV, hp, hn⟩ := hCircle
  have htpos : T (X, t) ∈ U ×ˢ V := hball (by rw [← ball_prod_same]; exact ⟨hX, htV⟩)
  have htneg : T (X, -t) ∈ U ×ˢ V := hball (by rw [← ball_prod_same]; exact ⟨hX, hnegV⟩)
  have hform (p : ℝ × ℝ) : ellipse_quadratic_form (T p) = 3 * (p.1 ^ 2 + p.2 ^ 2) := by
    calc
      _ = 3 * s ^ 2 * p.1 ^ 2 + Real.sqrt 3 ^ 2 * p.2 ^ 2 := by
        dsimp [T, ellipse_quadratic_form]
        ring
      _ = _ := by rw [hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hpositive : ellipse_quadratic_form (T (X, t)) = 3 := by
    rw [hform]; change 3 * (X ^ 2 + t ^ 2) = 3; rw [hp, mul_one]
  have hnegative : ellipse_quadratic_form (T (X, -t)) = 3 := by
    rw [hform]; change 3 * (X ^ 2 + (-t) ^ 2) = 3; rw [hn, mul_one]
  refine ⟨2 * s * X, htpos.1, Real.sqrt 3 * t - s * X, htpos.2,
    Real.sqrt 3 * (-t) - s * X, htneg.2, ?_, hpositive, hnegative⟩
  intro h
  linarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) ht]

theorem ellipse_vertical_graph_iff (p : ℝ × ℝ) (hp : ellipse_quadratic_form p = 3) :
    HasVerticalLevelGraphAt ellipse_quadratic_form 3 p ↔ p ≠ (2, -1) ∧ p ≠ (-2, 1) := by
  constructor
  · rintro ⟨U, V, g, hU, hV, hx, hy, _, hG⟩
    have hUnique (x : ℝ) (hx : x ∈ U) (y : ℝ) (hy : y ∈ V) (z : ℝ) (hz : z ∈ V)
        (hyQ : ellipse_quadratic_form (x, y) = 3) (hzQ : ellipse_quadratic_form (x, z) = 3) :
        y = z :=
      ((hG x hx y hy).mp hyQ).trans ((hG x hx z hz).mp hzQ).symm
    constructor
    · intro h
      have hx' : (2 : ℝ) * 1 ∈ U := by simpa [h] using hx
      have hy' : -(1 : ℝ) ∈ V := by simpa [h] using hy
      obtain ⟨x, hx, y, hy, z, hz, hne, hyQ, hzQ⟩ :=
        ellipse_two_heights_near_tip (s := 1) (by norm_num) hU hV hx' hy'
      exact hne (hUnique x hx y hy z hz hyQ hzQ)
    · intro h
      have hx' : (2 : ℝ) * (-1) ∈ U := by simpa [h] using hx
      have hy' : -(-1 : ℝ) ∈ V := by simpa [h] using hy
      obtain ⟨x, hx, y, hy, z, hz, hne, hyQ, hzQ⟩ :=
        ellipse_two_heights_near_tip (s := -1) (by norm_num) hU hV hx' hy'
      exact hne (hUnique x hx y hy z hz hyQ hzQ)
  · rintro ⟨hEast, hWest⟩
    have hy : p.1 + 2 * p.2 ≠ 0 := by
      intro h
      have heq : p.2 = -p.1 / 2 := by linarith
      have hsq : p.1 ^ 2 = 2 ^ 2 := by
        change p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 3 at hp
        rw [heq] at hp
        nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact hEast (Prod.ext hpos (by rw [heq, hpos]; norm_num))
      · exact hWest (Prod.ext hneg (by rw [heq, hneg]; norm_num))
    let G (q : ℝ × ℝ) := ellipse_quadratic_form q - 3
    have hC : ContDiff ℝ 1 G := by dsimp [G, ellipse_quadratic_form]; fun_prop
    have hdiff : fderiv ℝ G p = fderiv ℝ ellipse_quadratic_form p :=
      ((ellipse_regular_level.1.differentiable (by decide) p).hasFDerivAt.sub_const 3).fderiv
    have hne : fderiv ℝ G p (0, 1) ≠ 0 := by
      rw [hdiff, ellipse_quadratic_differential]
      simpa using hy
    obtain ⟨r, hr, s, hs, g, _, _, hg, _, _, hgraph, _⟩ :=
      exists_implicit_graph_on_product (F := G) (a := p.1) (b := p.2)
        isOpen_univ hC.contDiffOn (mem_univ p) (sub_eq_zero.mpr hp) hne
    refine ⟨Metric.ball p.1 r, Metric.ball p.2 s, g, Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self hr, Metric.mem_ball_self hs, hg, ?_⟩
    intro x hx y hy'
    simpa only [G, sub_eq_zero] using hgraph x hx y hy'

theorem ellipse_tangent_at_vertical_tip {s : ℝ} (hs : s ^ 2 = 1) :
    ellipse_quadratic_form (2 * s, -s) = 3 ∧
      ∀ q : ℝ × ℝ,
        fderiv ℝ ellipse_quadratic_form (2 * s, -s) (q - (2 * s, -s)) = 0 ↔ q.1 = 2 * s := by
  constructor
  · dsimp [ellipse_quadratic_form]
    nlinarith
  · intro q
    rw [ellipse_quadratic_differential]
    have h : (2 * (2 * s) + -s) * (q.1 - 2 * s) +
        (2 * s + 2 * -s) * (q.2 - -s) = (3 * s) * (q.1 - 2 * s) := by ring
    change (2 * (2 * s) + -s) * (q.1 - 2 * s) +
      (2 * s + 2 * -s) * (q.2 - -s) = 0 ↔ q.1 = 2 * s
    have hn : 3 * s ≠ 0 := by intro hz; nlinarith
    rw [h, mul_eq_zero, or_iff_right hn, sub_eq_zero]

/-- The equation with two independent parameters and one scalar unknown. -/
def quadratic_parameter_equation (p : (ℝ × ℝ) × ℝ) : ℝ :=
  1 + ((2 * p.1.1 - 1) * p.2 - p.1.2 * p.2 ^ 2)

private theorem quadratic_parameter_diff_origin (h : (ℝ × ℝ) × ℝ) :
    fderiv ℝ quadratic_parameter_equation ((0, 0), 1) h = 2 * h.1.1 - h.1.2 - h.2 := by
  let q : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  let A := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let B := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.1.1) (X.comp A) q :=
    X.hasFDerivAt.comp q A.hasFDerivAt
  have hv : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.1.2) (Y.comp A) q :=
    Y.hasFDerivAt.comp q A.hasFDerivAt
  have hy : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ => p.2) B q := B.hasFDerivAt
  have hD := ((((hu.const_mul (2 : ℝ)).sub_const 1).mul hy).sub (hv.mul (hy.pow 2))).const_add 1
  have he := congrArg (fun L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ => L h) hD.fderiv
  change fderiv ℝ quadratic_parameter_equation ((0, 0), 1) h = _ at he
  rw [he]
  simp [A, B, X, Y, q, smul_eq_mul]
  ring

private theorem quadratic_parameter_error {u v y : ℝ}
    (hzero : quadratic_parameter_equation ((u, v), y) = 0) (hy : |y| ≤ 2) :
    |y - 1 - 2 * u + v| ≤ 24 * (u ^ 2 + v ^ 2) := by
  have hfirst : y - 1 = 2 * u * y - v * y ^ 2 := by
    unfold quadratic_parameter_equation at hzero
    nlinarith
  have hfactor : y - 1 - 2 * u + v = (y - 1) * (2 * u - v * (y + 1)) := by
    linear_combination hfirst
  have hy2 : |y| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy _
  have habs1 : |y - 1| ≤ 4 * (|u| + |v|) := calc
    _ = |2 * u * y - v * y ^ 2| := congrArg abs hfirst
    _ ≤ |2 * u * y| + |v * y ^ 2| := abs_sub _ _
    _ = 2 * |u| * |y| + |v| * |y| ^ 2 := by rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * |u| by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hy2 (abs_nonneg v)
      linarith
  have hyplus : |y + 1| ≤ 3 := by linarith [abs_add_le y (1 : ℝ), abs_one (α := ℝ)]
  have habs2 : |2 * u - v * (y + 1)| ≤ 3 * (|u| + |v|) := calc
    _ ≤ |2 * u| + |v * (y + 1)| := abs_sub _ _
    _ = 2 * |u| + |v| * |y + 1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by
      have hv := mul_le_mul_of_nonneg_left hyplus (abs_nonneg v)
      linarith [abs_nonneg u]
  rw [hfactor, abs_mul]
  calc
    _ ≤ (4 * (|u| + |v|)) * (3 * (|u| + |v|)) :=
      mul_le_mul habs1 habs2 (abs_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]

/-- Local unique (C^1) solution with its full differential and the stated
quadratic bound from the defining equation. -/
theorem quadratic_parameter_implicit_graph :
    ∃ r > (0 : ℝ), ∃ s > (0 : ℝ), ∃ g : ℝ × ℝ → ℝ,
      let U := Metric.ball ((0, 0) : ℝ × ℝ) r
      let V := Metric.ball (1 : ℝ) s
      MapsTo g U V ∧ g (0, 0) = 1 ∧ ContDiffOn ℝ 1 g U ∧
      (∀ p ∈ U, ∀ y ∈ V, quadratic_parameter_equation (p, y) = 0 ↔ y = g p) ∧
      (∀ h : ℝ × ℝ, fderiv ℝ g (0, 0) h = 2 * h.1 - h.2) ∧
      ∃ δ > (0 : ℝ), ∀ p ∈ Metric.ball ((0, 0) : ℝ × ℝ) δ,
        |g p - 1 - 2 * p.1 + p.2| ≤ 24 * (p.1 ^ 2 + p.2 ^ 2) := by
  let a : ℝ × ℝ := (0, 0)
  have hC : ContDiff ℝ 1 quadratic_parameter_equation := by unfold quadratic_parameter_equation; fun_prop
  have hz : quadratic_parameter_equation (a, 1) = 0 := by norm_num [a, quadratic_parameter_equation]
  have hne : fderiv ℝ quadratic_parameter_equation (a, 1) (0, 1) ≠ 0 := by
    rw [show a = (0, 0) from rfl, quadratic_parameter_diff_origin]
    norm_num
  obtain ⟨r, hr, s, hs, g, _, _, hmaps, hga, hCgraph, hgraph, hderiv⟩ :=
    exists_implicit_graph_on_product isOpen_univ hC.contDiffOn (mem_univ (a, 1)) hz hne
  have ha : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  refine ⟨r, hr, s, hs, g, hmaps, hga, hCgraph, hgraph, ?_, ?_⟩
  · intro w
    have hw := hderiv a ha w
    rw [hga] at hw
    change fderiv ℝ g (0, 0) w = _ at hw
    rw [quadratic_parameter_diff_origin, quadratic_parameter_diff_origin] at hw
    change fderiv ℝ g (0, 0) w = -(2 * w.1 - w.2 - 0) / (2 * (0 : ℝ) - 0 - 1) at hw
    rwa [show (2 * (0 : ℝ) - 0 - 1) = -1 by norm_num, div_neg, div_one, neg_neg, sub_zero] at hw
  · have hcont : ContinuousAt g a :=
      (hCgraph.continuousOn a ha).continuousAt (Metric.isOpen_ball.mem_nhds ha)
    have hsmall : ∀ᶠ p in 𝓝 a, g p ∈ Metric.ball (1 : ℝ) 1 :=
      hcont.tendsto (by rw [hga]; exact Metric.ball_mem_nhds _ zero_lt_one)
    have hmem : ∀ᶠ p in 𝓝 a, p ∈ Metric.ball a r := Metric.ball_mem_nhds a hr
    have hnear : ∀ᶠ p in 𝓝 a, p ∈ Metric.ball a r ∧ g p ∈ Metric.ball (1 : ℝ) 1 :=
      hmem.and hsmall
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨δ, hδ, ?_⟩
    intro p hp
    obtain ⟨hpU, hpG⟩ := hball hp
    have hzero := (hgraph p hpU (g p) (hmaps hpU)).mpr rfl
    rw [Metric.mem_ball, Real.dist_eq] at hpG
    have hbound : |g p| ≤ 2 := by
      have h := abs_add_le (g p - 1) (1 : ℝ)
      rw [sub_add_cancel, abs_one] at h
      linarith
    exact quadratic_parameter_error hzero hbound

section LevelParameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def shifted_level_equation (F : E × ℝ → ℝ) (p : (E × ℝ) × ℝ) : ℝ :=
  F (p.1.1, p.2) - p.1.2

omit [CompleteSpace E] in
private theorem shifted_level_differential {F : E × ℝ → ℝ} {x : E} {s y : ℝ}
    (hF : DifferentiableAt ℝ F (x, y)) (h : E × ℝ) (u : ℝ) :
    fderiv ℝ (shifted_level_equation F) ((x, s), y) (h, u) =
      fderiv ℝ F (x, y) (h.1, u) - h.2 := by
  let A := ContinuousLinearMap.fst ℝ E ℝ
  let B := ContinuousLinearMap.snd ℝ E ℝ
  let C := ContinuousLinearMap.fst ℝ (E × ℝ) ℝ
  let D := ContinuousLinearMap.snd ℝ (E × ℝ) ℝ
  let q : (E × ℝ) × ℝ := ((x, s), y)
  have hK : HasFDerivAt (fun p : (E × ℝ) × ℝ => (p.1.1, p.2)) ((A.comp C).prod D) q :=
    (A.hasFDerivAt.comp q C.hasFDerivAt).prodMk D.hasFDerivAt
  have hS : HasFDerivAt (fun p : (E × ℝ) × ℝ => p.1.2) (B.comp C) q :=
    B.hasFDerivAt.comp q C.hasFDerivAt
  have hD := (hF.hasFDerivAt.comp q hK).sub hS
  have he := congrArg (fun L : ((E × ℝ) × ℝ) →L[ℝ] ℝ => L (h, u)) hD.fderiv
  simpa [shifted_level_equation, A, B, C, D, q, Function.comp_def] using he

/-- All levels strictly inside the common bracket have a unique scalar
branch. The parameter set may be any open set, in particular an open
rectangle in finite-dimensional Euclidean space. -/
theorem exists_level_parameter_graph {F : E × ℝ → ℝ} {U : Set E} {W : Set (E × ℝ)}
    {α β m M η : ℝ} (hU : IsOpen U) (hUne : U.Nonempty) (hW : IsOpen W) (hbox : U ×ˢ Icc α β ⊆ W)
    (hF : ContDiffOn ℝ 1 F W) (hαβ : α < β) (hm : 0 < m) (hmM : m ≤ M) (hη : 0 < η)
    (hVert : ∀ x ∈ U, ∀ y ∈ Icc α β,
      m ≤ fderiv ℝ F (x, y) (0, 1) ∧ fderiv ℝ F (x, y) (0, 1) ≤ M)
    (hbracket : ∀ x ∈ U, F (x, α) ≤ -η ∧ η ≤ F (x, β)) :
    ∃ g : E × ℝ → ℝ,
      let V := U ×ˢ Ioo (-η) η
      V.Nonempty ∧ MapsTo g V (Ioo α β) ∧ ContDiffOn ℝ 1 g V ∧
      (∀ p ∈ V, ∀ y ∈ Ioo α β, F (p.1, y) = p.2 ↔ y = g p) ∧
      (∀ p ∈ V, fderiv ℝ g p (0, 1) = 1 / fderiv ℝ F (p.1, g p) (0, 1)) ∧
      ∀ x ∈ U, ∀ s₁ ∈ Ioo (-η) η, ∀ s₂ ∈ Ioo (-η) η, s₁ < s₂ →
        (s₂ - s₁) / M ≤ g (x, s₂) - g (x, s₁) ∧
          g (x, s₂) - g (x, s₁) ≤ (s₂ - s₁) / m := by
  classical
  let V := U ×ˢ Ioo (-η) η
  let G := shifted_level_equation F
  have hV : IsOpen V := hU.prod isOpen_Ioo
  have hdiff (x : E) (hx : x ∈ U) (y : ℝ) (hy : y ∈ Icc α β) : DifferentiableAt ℝ F (x, y) :=
    ((hF (x, y) (hbox ⟨hx, hy⟩)).contDiffAt (hW.mem_nhds (hbox ⟨hx, hy⟩))).differentiableAt (by decide)
  have hslice (x : E) (hx : x ∈ U) (y : ℝ) (hy : y ∈ Icc α β) :
      HasDerivAt (fun t => F (x, t)) (fderiv ℝ F (x, y) (0, 1)) y :=
    (hdiff x hx y hy).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have hroot (p : E × ℝ) (hp : p ∈ V) :
      ∃ y ∈ Ioo α β, F (p.1, y) = p.2 ∧
        ∀ z ∈ Ioo α β, F (p.1, z) = p.2 → z = y := by
    have hlo : F (p.1, α) - p.2 < 0 := by linarith [(hbracket _ hp.1).1, hp.2.1]
    have hhi : 0 < F (p.1, β) - p.2 := by linarith [(hbracket _ hp.1).2, hp.2.2]
    have hds (y : ℝ) (hy : y ∈ Icc α β) :
        HasDerivAt (fun t => F (p.1, t) - p.2) (fderiv ℝ F (p.1, y) (0, 1)) y :=
      (hslice p.1 hp.1 y hy).sub_const _
    obtain ⟨y, hy, hy0, hunique, _⟩ := exists_unique_interval_root_with_residual_bound hαβ hm
      (fun y hy => (hds y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hds y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hds y (Ioo_subset_Icc_self hy)).deriv]; exact (hVert _ hp.1 y (Ioo_subset_Icc_self hy)).1)
      hlo hhi
    exact ⟨y, hy, sub_eq_zero.mp hy0, fun z hz hz0 => hunique z (Ioo_subset_Icc_self hz) (sub_eq_zero.mpr hz0)⟩
  let g (p : E × ℝ) : ℝ := if h : p ∈ V then (hroot p h).choose else 0
  have hg (p : E × ℝ) (hp : p ∈ V) :
      g p ∈ Ioo α β ∧ F (p.1, g p) = p.2 ∧
        ∀ y ∈ Ioo α β, F (p.1, y) = p.2 → y = g p := by
    simpa only [g, dif_pos hp] using (hroot p hp).choose_spec
  let K (w : (E × ℝ) × ℝ) : E × ℝ := (w.1.1, w.2)
  let W' := K ⁻¹' W
  have hKW : IsOpen W' := hW.preimage (by dsimp [K]; fun_prop)
  have hGC : ContDiffOn ℝ 1 G W' := by
    have hK : ContDiff ℝ 1 K := by dsimp [K]; fun_prop
    have hh : ContDiffOn ℝ 1 (F ∘ K) W' := hF.comp hK.contDiffOn (fun _ h => h)
    exact hh.sub (by fun_prop : ContDiffOn ℝ 1 (fun w : (E × ℝ) × ℝ => w.1.2) W')
  have hlocal (p : E × ℝ) (hp : p ∈ V) :
      ContDiffAt ℝ 1 g p ∧ fderiv ℝ g p (0, 1) = 1 / fderiv ℝ F (p.1, g p) (0, 1) := by
    have hgp := hg p hp
    have hgpC := Ioo_subset_Icc_self hgp.1
    have hmem : (p, g p) ∈ W' := hbox ⟨hp.1, hgpC⟩
    have hz : G (p, g p) = 0 := sub_eq_zero.mpr hgp.2.1
    have hFdiff := hdiff p.1 hp.1 (g p) hgpC
    have hnz : fderiv ℝ G (p, g p) (0, 1) ≠ 0 := by
      dsimp only [G]
      rw [shifted_level_differential hFdiff]
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
      exact (hm.trans_le (hVert p.1 hp.1 (g p) hgpC).1).ne'
    obtain ⟨r, hr, s, hs, k, _, _, hmaps, hk0, hCk, hgraph, hDer⟩ :=
      exists_implicit_graph_on_product hKW hGC hmem hz hnz
    have hpB : p ∈ Metric.ball p r := Metric.mem_ball_self hr
    have hkC : ContDiffAt ℝ 1 k p :=
      (hCk p hpB).contDiffAt (Metric.isOpen_ball.mem_nhds hpB)
    have hstay : ∀ᶠ z in 𝓝 p, k z ∈ Ioo α β :=
      hkC.continuousAt.tendsto (by rw [hk0]; exact isOpen_Ioo.mem_nhds hgp.1)
    have heq : g =ᶠ[𝓝 p] k := by
      filter_upwards [Metric.ball_mem_nhds p hr, hV.mem_nhds hp, hstay] with z hzB hzV hzI
      have hzero : G (z, k z) = 0 := (hgraph z hzB (k z) (hmaps hzB)).mpr rfl
      exact ((hg z hzV).2.2 (k z) hzI (sub_eq_zero.mp hzero)).symm
    refine ⟨hkC.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq, hDer p hpB (0, 1), hk0]
    dsimp only [G]
    rw [shifted_level_differential hFdiff, shifted_level_differential hFdiff]
    have hzMap : fderiv ℝ F (p.1, g p) (0, 0) = 0 := (fderiv ℝ F (p.1, g p)).map_zero
    simp [hzMap]
  have hstep (x : E) (hx : x ∈ U) {a b : ℝ} (ha : a ∈ Icc α β) (hb : b ∈ Icc α β) (hab : a ≤ b) :
      m * (b - a) ≤ F (x, b) - F (x, a) ∧ F (x, b) - F (x, a) ≤ M * (b - a) := by
    rcases hab.lt_or_eq with hlt | rfl
    · have hsubset : Icc a b ⊆ Icc α β := Icc_subset_Icc ha.1 hb.2
      have hc : ContinuousOn (fun t => F (x, t)) (Icc a b) :=
        fun t ht => (hslice x hx t (hsubset ht)).continuousAt.continuousWithinAt
      obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope (fun t => F (x, t))
        (fun t => fderiv ℝ F (x, t) (0, 1)) hlt hc
        (fun t ht => hslice x hx t (hsubset (Ioo_subset_Icc_self ht)))
      have heq := (eq_div_iff (sub_pos.mpr hlt).ne').mp ht'
      have hVb := hVert x hx t (hsubset (Ioo_subset_Icc_self ht))
      rw [← heq]
      exact ⟨mul_le_mul_of_nonneg_right hVb.1 (sub_nonneg.mpr hlt.le),
        mul_le_mul_of_nonneg_right hVb.2 (sub_nonneg.mpr hlt.le)⟩
    · simp
  obtain ⟨x, hx⟩ := hUne
  have hVne : V.Nonempty := ⟨(x, 0), hx, neg_lt_zero.mpr hη, hη⟩
  refine ⟨g, hVne, fun p hp => (hg p hp).1, fun p hp => (hlocal p hp).1.contDiffWithinAt,
    fun p hp y hy => ⟨(hg p hp).2.2 y hy, fun h => h ▸ (hg p hp).2.1⟩,
    fun p hp => (hlocal p hp).2, ?_⟩
  intro x hx s₁ hs₁ s₂ hs₂ hs
  have hg₁ := hg (x, s₁) ⟨hx, hs₁⟩
  have hg₂ := hg (x, s₂) ⟨hx, hs₂⟩
  have hy₁ := Ioo_subset_Icc_self hg₁.1
  have hy₂ := Ioo_subset_Icc_self hg₂.1
  have hy : g (x, s₁) ≤ g (x, s₂) := by
    by_contra! h
    have hle := (hstep x hx hy₂ hy₁ h.le).1
    have hpos := mul_pos hm (sub_pos.mpr h)
    linarith [hg₁.2.1, hg₂.2.1]
  have h := hstep x hx hy₁ hy₂ hy
  refine ⟨(div_le_iff₀ (hm.trans_le hmM)).mpr ?_, (le_div_iff₀ hm).mpr ?_⟩
  · rw [mul_comm]
    linarith [h.2, hg₁.2.1, hg₂.2.1]
  · rw [mul_comm]
    linarith [h.1, hg₁.2.1, hg₂.2.1]

end LevelParameter

/-- With all three positive bounds equal to one and (F(x,y)=y), each endpoint
level meets the closed bracket only on its boundary. -/
theorem level_parameter_endpoint_counterexample :
    let F : ℝ × ℝ → ℝ := Prod.snd
    let U := Ioo (-1 : ℝ) 1
    IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContDiff ℝ 1 F ∧
      (∀ x ∈ U, ∀ y ∈ Icc (-1 : ℝ) 1, fderiv ℝ F (x, y) (0, 1) = 1) ∧
      (∀ x ∈ U, F (x, -1) = -1 ∧ F (x, 1) = 1) ∧
      ∀ x ∈ U, (¬ ∃ y ∈ Ioo (-1 : ℝ) 1, F (x, y) = -1) ∧
        ¬ ∃ y ∈ Ioo (-1 : ℝ) 1, F (x, y) = 1 := by
  intro F U
  refine ⟨isOpen_Ioo, by norm_num [U], by dsimp [F]; fun_prop, ?_, ?_, ?_⟩
  · intro x _ y _
    have hd : HasFDerivAt F (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := hasFDerivAt_snd
    rw [hd.fderiv]
    rfl
  · intro x _
    exact ⟨rfl, rfl⟩
  · intro x _
    constructor
    · rintro ⟨y, hy, heq⟩
      change y = -1 at heq
      subst y
      exact (lt_irrefl _) hy.1
    · rintro ⟨y, hy, heq⟩
      change y = 1 at heq
      subst y
      exact (lt_irrefl _) hy.2

end MathLibrary.Analysis
