import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local graphs of planar level sets

The examples distinguish the choice of graph coordinates from degeneracy
of the equation defining the level set.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The difference of squares has zero differential at the origin. Its
zero set consists of both diagonals. -/
theorem crossing_level_set :
    let F : ℝ × ℝ → ℝ := fun p => p.2 ^ 2 - p.1 ^ 2
    ContDiff ℝ 1 F ∧ HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) ∧
      ∀ x y : ℝ, F (x, y) = 0 ↔ y = x ∨ y = -x := by
  dsimp only
  refine ⟨by fun_prop, ?_, ?_⟩
  · have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hy : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    simpa using (hy.pow 2).sub (hx.pow 2)
  · intro x y
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- In every open rectangle containing the origin, the crossing level set
has two different heights at some abscissa and two different abscissas at
some height. Neither coordinate direction gives a single-valued graph. -/
theorem crossing_level_set_no_local_graph {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (h0U : 0 ∈ U) (h0V : 0 ∈ V) :
    (¬ ∃ g : ℝ → ℝ, ∀ x ∈ U, ∀ y ∈ V, y ^ 2 - x ^ 2 = 0 ↔ y = g x) ∧
      (¬ ∃ g : ℝ → ℝ, ∀ x ∈ U, ∀ y ∈ V, y ^ 2 - x ^ 2 = 0 ↔ x = g y) := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp ((hU.inter hV).mem_nhds (show (0 : ℝ) ∈ U ∩ V from ⟨h0U, h0V⟩))
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t < r := by dsimp [t]; linarith
  have hplus : t ∈ U ∩ V := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.le] using htr)
  have hminus : -t ∈ U ∩ V := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.le] using htr)
  constructor
  · rintro ⟨g, hg⟩
    have h₁ := (hg t hplus.1 t hplus.2).mp (by ring)
    have h₂ := (hg t hplus.1 (-t) hminus.2).mp (by ring)
    have ht' := h₁.trans h₂.symm
    linarith
  · rintro ⟨g, hg⟩
    have h₁ := (hg t hplus.1 t hplus.2).mp (by ring)
    have h₂ := (hg (-t) hminus.1 t hplus.2).mp (by ring)
    have ht' := h₁.trans h₂.symm
    linarith

/-- Cubing the difference of the coordinates preserves the diagonal as its
zero set and makes the differential vanish at the origin. The uncubed
equation is regular, as witnessed by its vertical derivative. -/
theorem cubed_diagonal_level_set :
    let G : ℝ × ℝ → ℝ := fun p => (p.2 - p.1) ^ 3
    ContDiff ℝ 1 G ∧ HasFDerivAt G (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) ∧
      (∀ x y : ℝ, G (x, y) = 0 ↔ y = x) ∧
      ∀ p : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.2 - q.1) p (0, 1) = 1 := by
  dsimp only
  have hdiff (p : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => q.2 - q.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.sub hasFDerivAt_fst
  refine ⟨by fun_prop, ?_, ?_, ?_⟩
  · simpa using (hdiff (0, 0)).pow 3
  · intro x y
    refine ⟨fun h => sub_eq_zero.mp (eq_zero_of_pow_eq_zero h), ?_⟩
    rintro rfl
    simp
  · intro p
    simp [(hdiff p).fderiv]

/-- The positive-root height used in the local circle graphs. -/
noncomputable def circle_height (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private theorem sq_lt_quarter_of_mem {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    x ^ 2 < 1 / 4 := by
  have hl : 0 < x + 1 / 2 := by linarith [hx.1]
  have hr : 0 < 1 / 2 - x := sub_pos.mpr hx.2
  nlinarith [mul_pos hl hr]

/-- The two charts of the unit circle use the same positive square root,
with the horizontal and vertical coordinates interchanged. -/
theorem unit_circle_positive_root_charts :
    let small := Ioo (-1 / 2 : ℝ) (1 / 2)
    let high := Ioo (1 / 2 : ℝ) (3 / 2)
    MapsTo circle_height small high ∧ ContDiffOn ℝ 1 circle_height small ∧
      (∀ x ∈ small, ∀ y ∈ high, x ^ 2 + y ^ 2 = 1 ↔ y = circle_height x) ∧
      (∀ x ∈ high, ∀ y ∈ small, x ^ 2 + y ^ 2 = 1 ↔ x = circle_height y) ∧
      ∀ x ∈ small, HasDerivAt circle_height (-x / circle_height x) x := by
  dsimp only
  have harg (x : ℝ) (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < 1 - x ^ 2 := by
    linarith [sq_lt_quarter_of_mem hx]
  have hrange (x : ℝ) (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
      circle_height x ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
    change 1 / 2 < Real.sqrt (1 - x ^ 2) ∧ Real.sqrt (1 - x ^ 2) < 3 / 2
    constructor
    · have hs : Real.sqrt ((1 / 2 : ℝ) ^ 2) < Real.sqrt (1 - x ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_lt_quarter_of_mem hx])
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
    · apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr
      nlinarith [sq_nonneg x]
  have hgraph (x : ℝ) (hx : x ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
      (y : ℝ) (hy : y ∈ Ioo (1 / 2 : ℝ) (3 / 2)) : x ^ 2 + y ^ 2 = 1 ↔ y = circle_height x := by
    have hsq : circle_height x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (harg x hx).le
    constructor
    · intro h
      have hysq : y ^ 2 = circle_height x ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hpos | hneg
      · exact hpos
      · have hypos : (1 / 2 : ℝ) < y := hy.1
        have hgpos : (1 / 2 : ℝ) < circle_height x := (hrange x hx).1
        linarith
    · rintro rfl
      linarith
  refine ⟨hrange, ?_, hgraph, ?_, ?_⟩
  · intro x hx
    have hpoly : ContDiffAt ℝ 1 (fun u : ℝ => 1 - u ^ 2) x := by fun_prop
    have hsqrt := (Real.contDiffAt_sqrt (n := 1) (harg x hx).ne').comp x hpoly
    exact hsqrt.contDiffWithinAt
  · intro x hx y hy
    rw [add_comm]
    exact hgraph y hy x hx
  · intro x hx
    have hsquare : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hradial : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * x)) x :=
      HasDerivAt.const_sub 1 hsquare
    have hroot := hradial.sqrt (harg x hx).ne'
    have hc : circle_height x ≠ 0 := (Real.sqrt_pos.mpr (harg x hx)).ne'
    convert hroot using 1
    change (-x) / circle_height x = -(2 * x) / (2 * circle_height x)
    field_simp

/-- The chart velocities and their parameter lines at the north and east
points of the circle. -/
theorem unit_circle_tangent_lines :
    circle_height 0 = 1 ∧
      HasDerivAt (fun t : ℝ => (t, circle_height t)) (1, 0) 0 ∧
      HasDerivAt (fun t : ℝ => (circle_height t, t)) (0, 1) 0 ∧
      (∀ (x y : ℝ), (∃ t : ℝ, (x, y) = (0, 1) + t • (1, 0)) ↔ y = 1) ∧
      (∀ (x y : ℝ), (∃ t : ℝ, (x, y) = (1, 0) + t • (0, 1)) ↔ x = 1) := by
  have hd : HasDerivAt circle_height 0 0 := by
    simpa [circle_height] using unit_circle_positive_root_charts.2.2.2.2 0 (by norm_num)
  refine ⟨by norm_num [circle_height], (hasDerivAt_id' (0 : ℝ)).prodMk hd,
    hd.prodMk (hasDerivAt_id' (0 : ℝ)), ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      simpa using congrArg Prod.snd ht
    · rintro rfl
      exact ⟨x, by simp⟩
  · intro x y
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      simpa using congrArg Prod.fst ht
    · rintro rfl
      exact ⟨y, by simp⟩

/-- Every open rectangle around the east point of the circle contains an
abscissa with two distinct circle heights, preventing a vertical chart. -/
theorem unit_circle_no_vertical_graph_at_east {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (h1 : 1 ∈ U) (h0 : 0 ∈ V) :
    (∃ x ∈ U, 1 < x ∧ ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 1) ∧
      (∃ x ∈ U, x < 1 ∧ ∃ t > (0 : ℝ),
        t ∈ V ∧ -t ∈ V ∧ x ^ 2 + t ^ 2 = 1 ∧ x ^ 2 + (-t) ^ 2 = 1) ∧
      ¬ ∃ g : ℝ → ℝ, ∀ x ∈ U, ∀ y ∈ V, x ^ 2 + y ^ 2 = 1 ↔ y = g x := by
  have hcont : Continuous circle_height := Real.continuous_sqrt.comp (by fun_prop)
  have hUev : ∀ᶠ t in 𝓝 (0 : ℝ), circle_height t ∈ U := hcont.continuousAt.tendsto (by
    simpa [circle_height] using hU.mem_nhds h1)
  have hVneg : ∀ᶠ t in 𝓝 (0 : ℝ), -t ∈ V :=
    ((continuous_neg : Continuous (Neg.neg : ℝ → ℝ)).continuousAt (x := 0)).tendsto (by
      simpa only [neg_zero] using hV.mem_nhds h0)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), circle_height t ∈ U ∧ t ∈ V ∧ -t ∈ V ∧ t < 1 := by
    filter_upwards [hUev, hV.mem_nhds h0, hVneg, Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)]
      with t htU htV htV' ht
    exact ⟨htU, htV, htV', ht⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t < r := by dsimp [t]; linarith
  have htball : t ∈ Metric.ball (0 : ℝ) r := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.le] using htr
  obtain ⟨hxU, htV, hnegV, ht1⟩ := hball htball
  have harg : 0 ≤ 1 - t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (show (0 : ℝ) ≤ 1 + t by positivity)]
  have hxsq : circle_height t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt harg
  have hx1 : circle_height t < 1 := by
    exact (Real.sqrt_lt' (show (0 : ℝ) < 1 from zero_lt_one)).mpr (by nlinarith [sq_pos_of_pos ht])
  have hp : circle_height t ^ 2 + t ^ 2 = 1 := by linarith
  have hn : circle_height t ^ 2 + (-t) ^ 2 = 1 := by simpa only [neg_sq] using hp
  refine ⟨?_, ⟨circle_height t, hxU, hx1, t, ht, htV, hnegV, hp, hn⟩, ?_⟩
  · obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h1)
    have hs' : (1 : ℝ) + s / 2 ∈ U := hsU (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith)
    refine ⟨1 + s / 2, hs', by linarith, fun y hy => ?_⟩
    nlinarith [sq_nonneg s, sq_nonneg y]
  · rintro ⟨g, hg⟩
    have h₁ := (hg (circle_height t) hxU t htV).mp hp
    have h₂ := (hg (circle_height t) hxU (-t) hnegV).mp hn
    have ht' := h₁.trans h₂.symm
    linarith

end MathLibrary.Analysis
