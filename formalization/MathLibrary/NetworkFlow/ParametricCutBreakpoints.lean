import MathLibrary.NetworkFlow.ParametricCutEnvelope
import Mathlib.Data.Rat.BigOperators

/-! # Exact intersection queries for the parametric minimum cut -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.TerminalParametricProblem

open Set

variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  {G : Network V E} (P : TerminalParametricProblem G)

/-- Math Workspace anchor: h-27a64cf6eaff1b12 -/
abbrev line (S : Finset V) (x : ℝ) : ℝ := G.cutLine P.base P.slope P.origin S x

/-- Math Workspace anchor: h-27a64cf6eaff1b12 -/
noncomputable abbrev value (x : ℝ) : ℝ :=
  G.parametricMinimumValue P.distinct P.base P.slope P.origin x

/-- Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem value_le_line {S : Finset V} (hs : P.source ∈ S) (ht : P.sink ∉ S) (x : ℝ) :
    P.value x ≤ P.line S x :=
  G.parametricMinimumValue_le P.distinct P.base P.slope P.origin x hs ht

/-- Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem leastSide_line_eq_value (x : P.Params) : P.line (P.leastSide x) x = P.value x :=
  (G.minimum_cut_iff_line_attains P.distinct P.base P.slope P.origin x
    (P.leastSide_spec x).1.1 (P.leastSide_spec x).1.2.1).mp (P.leastSide_spec x).1

/-- A legal cut whose line is minimal at both endpoints remains minimal between them.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem line_optimal_between {S : Finset V} (hs : P.source ∈ S) (ht : P.sink ∉ S)
    {a b x : ℝ} (left : P.line S a = P.value a) (right : P.line S b = P.value b)
    (inside : x ∈ Set.Icc a b) : P.line S x = P.value x := by
  have ordered := inside.1.trans inside.2
  rcases lt_or_eq_of_le ordered with proper | equal
  · let z := (x - a) / (b - a)
    let w := 1 - z
    have positive : 0 < b - a := sub_pos.mpr proper
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr inside.1) positive.le
    have hw : 0 ≤ w := sub_nonneg.mpr
      ((div_le_one positive).mpr (sub_le_sub_right inside.2 a))
    have sumWeights : w + z = 1 := by dsimp [w]; ring
    have scaled : z * (b - a) = x - a := div_mul_cancel₀ (x - a) positive.ne'
    have weighted : w * a + z * b = x := by
      dsimp only [w]
      linear_combination scaled
    have concave := (G.parametricMinimumValue_concave P.distinct P.base P.slope P.origin).2
      (Set.mem_univ a) (Set.mem_univ b) hw hz sumWeights
    change w * P.value a + z * P.value b ≤ P.value (w * a + z * b) at concave
    have affine : P.line S (w * a + z * b) = w * P.line S a + z * P.line S b := by
      unfold line Network.cutLine
      linear_combination -(G.cutLineIntercept P.base P.slope P.origin S) * sumWeights
    apply le_antisymm _ (P.value_le_line hs ht x)
    rw [← weighted, affine, left, right]
    exact concave
  · have hx : x = a := le_antisymm (equal ▸ inside.2) inside.1
    exact hx ▸ left

/-- The exact crossing of two endpoint cut lines, with its location certified.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
structure Crossing (a b : P.Params) where
  point : P.Params
  lower : a ≤ point
  upper : point ≤ b
  formula : (point : ℝ) =
    G.cutLineIntersection P.base P.slope P.origin (P.leastSide a) (P.leastSide b)
  lines : P.line (P.leastSide a) point = P.line (P.leastSide b) point

/-- Distinct canonical endpoint cuts cannot have parallel cut lines.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem endpoint_line_slopes_ne {a b : P.Params} (ordered : a ≤ b)
    (different : P.leastSide a ≠ P.leastSide b) :
    G.cutLineSlope P.slope (P.leastSide a) ≠ G.cutLineSlope P.slope (P.leastSide b) := by
  intro sameSlope
  have atA : P.line (P.leastSide a) a ≤ P.line (P.leastSide b) a := by
    rw [P.leastSide_line_eq_value a]
    exact P.value_le_line (P.leastSide_spec b).1.1 (P.leastSide_spec b).1.2.1 a
  have atB : P.line (P.leastSide b) b ≤ P.line (P.leastSide a) b := by
    rw [P.leastSide_line_eq_value b]
    exact P.value_le_line (P.leastSide_spec a).1.1 (P.leastSide_spec a).1.2.1 b
  unfold line Network.cutLine at atA atB
  rw [sameSlope] at atA atB
  have sameIntercept : G.cutLineIntercept P.base P.slope P.origin (P.leastSide a) =
      G.cutLineIntercept P.base P.slope P.origin (P.leastSide b) := by
    linarith only [atA, atB]
  have valueAtB : P.line (P.leastSide a) b = P.value b := by
    rw [← P.leastSide_line_eq_value b]
    simp only [line, Network.cutLine, sameSlope, sameIntercept]
  have minimal := (G.minimum_cut_iff_line_attains P.distinct P.base P.slope P.origin b
    (P.leastSide_spec a).1.1 (P.leastSide_spec a).1.2.1).mpr valueAtB
  exact different (Finset.Subset.antisymm (P.leastSide_mono ordered) ((P.leastSide_spec b).2 minimal))

/-- Query parameter computed by the intersection formula for the two endpoint lines.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
noncomputable def crossing {a b : P.Params} (ordered : a ≤ b)
    (different : P.leastSide a ≠ P.leastSide b) : P.Crossing a b := by
  let A := P.leastSide a
  let B := P.leastSide b
  have slopes := P.endpoint_line_slopes_ne ordered different
  let tau := G.cutLineIntersection P.base P.slope P.origin A B
  have sameValue : P.line A tau = P.line B tau :=
    (G.cutLine_eq_iff_intersection slopes tau).mpr rfl
  let diff := fun x => P.line A x - P.line B x
  have continuous : Continuous diff := (G.cutLine_continuous P.base P.slope P.origin A).sub
    (G.cutLine_continuous P.base P.slope P.origin B)
  have left : diff a ≤ 0 := by
    change P.line A a - P.line B a ≤ 0
    rw [P.leastSide_line_eq_value a]
    exact sub_nonpos.mpr (P.value_le_line (P.leastSide_spec b).1.1 (P.leastSide_spec b).1.2.1 a)
  have right : 0 ≤ diff b := by
    change 0 ≤ P.line A b - P.line B b
    rw [P.leastSide_line_eq_value b]
    exact sub_nonneg.mpr (P.value_le_line (P.leastSide_spec a).1.1 (P.leastSide_spec a).1.2.1 b)
  have realOrder : (a : ℝ) ≤ (b : ℝ) := ordered
  have inside : tau ∈ Set.Icc (a : ℝ) (b : ℝ) := by
    obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc realOrder continuous.continuousOn ⟨left, right⟩
    have eq : x = tau := (G.cutLine_eq_iff_intersection slopes x).mp (sub_eq_zero.mp hzero)
    rwa [← eq]
  let point : P.Params := ⟨tau, ⟨a.property.1.trans inside.1, inside.2.trans b.property.2⟩⟩
  exact ⟨point, inside.1, inside.2, rfl, sameValue⟩

/-- Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem crossing_below_or_equal {a b : P.Params} (query : P.Crossing a b) :
    P.value query.point ≤ P.line (P.leastSide a) query.point :=
  P.value_le_line (P.leastSide_spec a).1.1 (P.leastSide_spec a).1.2.1 query.point

/-- A strictly better queried value puts both the parameter and its canonical
source side strictly between the endpoint data.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem crossing_strictly_between {a b : P.Params} (query : P.Crossing a b)
    (better : P.value query.point < P.line (P.leastSide a) query.point) :
    a < query.point ∧ query.point < b ∧
      P.leastSide a ⊂ P.leastSide query.point ∧ P.leastSide query.point ⊂ P.leastSide b := by
  have leftNe : P.leastSide a ≠ P.leastSide query.point := by
    intro equal
    rw [equal, P.leastSide_line_eq_value query.point] at better
    exact (lt_irrefl _) better
  have rightNe : P.leastSide query.point ≠ P.leastSide b := by
    intro equal
    rw [query.lines, ← equal, P.leastSide_line_eq_value query.point] at better
    exact (lt_irrefl _) better
  exact ⟨lt_of_le_of_ne query.lower (fun eq => leftNe (congrArg P.leastSide eq)),
    lt_of_le_of_ne query.upper (fun eq => rightNe (congrArg P.leastSide eq)),
    Finset.ssubset_iff_subset_ne.mpr ⟨P.leastSide_mono query.lower, leftNe⟩,
    Finset.ssubset_iff_subset_ne.mpr ⟨P.leastSide_mono query.upper, rightNe⟩⟩

/-- A finite trace of the algorithm, starting from the known endpoint queries.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
inductive BreakpointTrace : P.Params → P.Params → Type where
  | constant (a b : P.Params) (ordered : a ≤ b) (same : P.leastSide a = P.leastSide b) :
      BreakpointTrace a b
  | tight (a b : P.Params) (query : P.Crossing a b)
      (attains : P.value query.point = P.line (P.leastSide a) query.point) :
      BreakpointTrace a b
  | split (a b : P.Params) (query : P.Crossing a b)
      (better : P.value query.point < P.line (P.leastSide a) query.point)
      (left : BreakpointTrace a query.point) (right : BreakpointTrace query.point b) :
      BreakpointTrace a b

/-- Query the common point and recurse only for a strictly better cut.
The actual gap in endpoint source-side sizes decreases in both recursive calls.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
noncomputable def solveBreakpoints (a b : P.Params) (ordered : a ≤ b) : P.BreakpointTrace a b :=
  if same : P.leastSide a = P.leastSide b then
    .constant a b ordered same
  else
    let query := P.crossing ordered same
    if attains : P.value query.point = P.line (P.leastSide a) query.point then
      .tight a b query attains
    else
      have better := lt_of_le_of_ne (P.crossing_below_or_equal query) attains
      have strictly := P.crossing_strictly_between query better
      have _leftCard := Finset.card_lt_card strictly.2.2.1
      have _rightCard := Finset.card_lt_card strictly.2.2.2
      .split a b query better (solveBreakpoints a query.point query.lower)
        (solveBreakpoints query.point b query.upper)
termination_by (P.leastSide b).card - (P.leastSide a).card
decreasing_by
  all_goals
    dsimp only [query] at _leftCard _rightCard
    omega

/-- A returned interval and a legal source side whose affine line is used there.
A crossing at an endpoint can give a zero-length interval.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
structure BreakpointSegment where
  left : P.Params
  right : P.Params
  ordered : left ≤ right
  side : Finset V

/-- The ordered value intervals supplied by the algorithm.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
noncomputable def BreakpointTrace.segments {a b : P.Params} :
    P.BreakpointTrace a b → List P.BreakpointSegment
  | .constant a b ordered _ => [⟨a, b, ordered, P.leastSide a⟩]
  | .tight a b query _ =>
    [⟨a, query.point, query.lower, P.leastSide a⟩, ⟨query.point, b, query.upper, P.leastSide b⟩]
  | .split _ _ _ _ left right => left.segments ++ right.segments

/-- The additional parameter queries in the order used by the recursion.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
def BreakpointTrace.queries {a b : P.Params} : P.BreakpointTrace a b → List P.Params
  | .constant _ _ _ _ => []
  | .tight _ _ query _ => [query.point]
  | .split _ _ query _ left right => query.point :: (left.queries ++ right.queries)

/-- Each returned segment carries an actual legal cut, gives the true value
throughout its interval, and lies within the requested interval.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem BreakpointTrace.segments_sound {a b : P.Params} (trace : P.BreakpointTrace a b) :
    ∀ segment ∈ trace.segments,
      a ≤ segment.left ∧ segment.right ≤ b ∧ P.source ∈ segment.side ∧ P.sink ∉ segment.side ∧
        ∀ x ∈ Set.Icc (segment.left : ℝ) (segment.right : ℝ),
          P.line segment.side x = P.value x := by
  induction trace with
  | constant a b ordered same =>
    intro segment mem
    have eq : segment = ⟨a, b, ordered, P.leastSide a⟩ := by simpa [BreakpointTrace.segments] using mem
    subst segment
    refine ⟨le_rfl, le_rfl, (P.leastSide_spec a).1.1, (P.leastSide_spec a).1.2.1, ?_⟩
    intro x hx
    exact P.line_optimal_between (P.leastSide_spec a).1.1 (P.leastSide_spec a).1.2.1
      (P.leastSide_line_eq_value a) (same ▸ P.leastSide_line_eq_value b) hx
  | tight a b query attains =>
    intro segment mem
    simp only [BreakpointTrace.segments, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨le_rfl, query.upper, (P.leastSide_spec a).1.1, (P.leastSide_spec a).1.2.1,
        fun _ h => P.line_optimal_between (P.leastSide_spec a).1.1 (P.leastSide_spec a).1.2.1
          (P.leastSide_line_eq_value a) attains.symm h⟩
    · exact ⟨query.lower, le_rfl, (P.leastSide_spec b).1.1, (P.leastSide_spec b).1.2.1,
        fun _ h => P.line_optimal_between (P.leastSide_spec b).1.1 (P.leastSide_spec b).1.2.1
          (query.lines.symm.trans attains.symm) (P.leastSide_line_eq_value b) h⟩
  | split a b query _ left right ihLeft ihRight =>
    intro segment mem
    rw [BreakpointTrace.segments, List.mem_append] at mem
    rcases mem with mem | mem
    · obtain ⟨hl, hr, rest⟩ := ihLeft segment mem
      exact ⟨hl, hr.trans query.upper, rest⟩
    · obtain ⟨hl, hr, rest⟩ := ihRight segment mem
      exact ⟨query.lower.trans hl, hr, rest⟩

/-- The returned intervals cover the entire requested parameter interval.

Math Workspace anchor: h-27a64cf6eaff1b12 -/
theorem BreakpointTrace.segments_cover {a b : P.Params} (trace : P.BreakpointTrace a b) :
    ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), ∃ segment ∈ trace.segments,
      x ∈ Set.Icc (segment.left : ℝ) (segment.right : ℝ) := by
  induction trace with
  | constant a b ordered _ =>
    intro x hx
    exact ⟨⟨a, b, ordered, P.leastSide a⟩, by simp [BreakpointTrace.segments], hx⟩
  | tight a b query _ =>
    intro x hx
    by_cases left : x ≤ (query.point : ℝ)
    · exact ⟨⟨a, query.point, query.lower, P.leastSide a⟩,
        by simp [BreakpointTrace.segments], ⟨hx.1, left⟩⟩
    · exact ⟨⟨query.point, b, query.upper, P.leastSide b⟩,
        by simp [BreakpointTrace.segments], ⟨(lt_of_not_ge left).le, hx.2⟩⟩
  | split a b query _ left right ihLeft ihRight =>
    intro x hx
    by_cases earlier : x ≤ (query.point : ℝ)
    · obtain ⟨s, mem, hs⟩ := ihLeft x ⟨hx.1, earlier⟩
      exact ⟨s, List.mem_append_left right.segments mem, hs⟩
    · obtain ⟨s, mem, hs⟩ := ihRight x ⟨(lt_of_not_ge earlier).le, hx.2⟩
      exact ⟨s, List.mem_append_right left.segments mem, hs⟩


/-- Rational original coefficients and rational reference parameter produce
rational intersections, before or after restricting to a smaller interval.

Math Workspace anchor: h-c0588a0de7f69df3 -/
theorem cutLineIntersection_is_rational {a b : P.Params} (query : P.Crossing a b)
    (baseQ slopeQ : E → ℚ) (originQ : ℚ)
    (base : ∀ e, P.base e = (baseQ e : ℝ)) (slope : ∀ e, P.slope e = (slopeQ e : ℝ))
    (origin : P.origin = (originQ : ℝ)) :
    ∃ q : ℚ, (query.point : ℝ) = (q : ℝ) := by
  let slopeSum := fun S : Finset V => ∑ e ∈ G.leaving S, slopeQ e
  let intercept := fun S : Finset V => (∑ e ∈ G.leaving S, baseQ e) - originQ * slopeSum S
  have slopeEq (S : Finset V) : G.cutLineSlope P.slope S = (slopeSum S : ℝ) := by
    rw [Network.cutLineSlope, Network.cut_capacity, Rat.cast_sum]
    exact Finset.sum_congr rfl (fun e _ => slope e)
  have interceptEq (S : Finset V) : G.cutLineIntercept P.base P.slope P.origin S = (intercept S : ℝ) := by
    have baseEq : G.cut_capacity P.base S = ((∑ e ∈ G.leaving S, baseQ e : ℚ) : ℝ) := by
      rw [Network.cut_capacity, Rat.cast_sum]
      exact Finset.sum_congr rfl (fun e _ => base e)
    rw [Network.cutLineIntercept, origin, slopeEq, baseEq, Rat.cast_sub, Rat.cast_mul]
  refine ⟨(intercept (P.leastSide b) - intercept (P.leastSide a)) /
    (slopeSum (P.leastSide a) - slopeSum (P.leastSide b)), ?_⟩
  rw [query.formula, Network.cutLineIntersection, slopeEq, slopeEq, interceptEq, interceptEq]
  simp only [Rat.cast_div, Rat.cast_sub]

/-- Math Workspace anchor: h-c0588a0de7f69df3 -/
theorem BreakpointTrace.queries_rational {a b : P.Params} (trace : P.BreakpointTrace a b)
    (baseQ slopeQ : E → ℚ) (originQ : ℚ)
    (base : ∀ e, P.base e = (baseQ e : ℝ)) (slope : ∀ e, P.slope e = (slopeQ e : ℝ))
    (origin : P.origin = (originQ : ℝ)) :
    ∀ x ∈ trace.queries, ∃ q : ℚ, (x : ℝ) = (q : ℝ) := by
  induction trace with
  | constant _ _ _ _ => simp [BreakpointTrace.queries]
  | tight _ _ query _ =>
    intro x mem
    rw [BreakpointTrace.queries, List.mem_singleton] at mem
    exact mem.symm ▸ P.cutLineIntersection_is_rational query baseQ slopeQ originQ base slope origin
  | split _ _ query _ left right ihLeft ihRight =>
    intro x mem
    simp only [BreakpointTrace.queries, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | mem | mem
    · exact P.cutLineIntersection_is_rational query baseQ slopeQ originQ base slope origin
    · exact ihLeft x mem
    · exact ihRight x mem

end MathLibrary.NetworkFlow.TerminalParametricProblem
