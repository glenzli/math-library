import MathLibrary.Topology.PersistenceStability.FiniteCorrespondenceDistance
import Mathlib.Tactic.Linarith

/-!
# The correspondence distance of two-point spaces
-/

open scoped Classical

namespace MathLibrary.Topology.Rips.Correspondence

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Finite X] [Finite Y]
variable [Nonempty X] [Nonempty Y]

private def ofEquivalence (e : X ≃ Y) : Correspondence X Y where
  points := {p : X × Y | e p.1 = p.2}
  fst_surjective x := ⟨⟨(x, e x), rfl⟩, rfl⟩
  snd_surjective y := ⟨⟨(e.symm y, y), e.apply_symm_apply y⟩, rfl⟩

omit [Nonempty Y] in
/-- Surjectivity onto both sides detects the difference of their diameter values. -/
private theorem diameter_difference_le_distortion (R : Correspondence X Y) {a b : ℝ}
    (upperX : ∀ x x' : X, dist x x' ≤ a) (upperY : ∀ y y' : Y, dist y y' ≤ b)
    (hitX : ∃ x x' : X, dist x x' = a) (hitY : ∃ y y' : Y, dist y y' = b) :
    |a - b| ≤ R.distortion := by
  apply abs_le.mpr
  constructor
  · obtain ⟨y, y', endpoint⟩ := hitY
    obtain ⟨v, first⟩ := R.snd_surjective y
    obtain ⟨w, second⟩ := R.snd_surjective y'
    change R.snd v = y at first
    change R.snd w = y' at second
    have lower := (abs_le.mp (R.abs_sub_dist_le_distortion v w)).1
    change -R.distortion ≤ dist (R.fst v) (R.fst w) - dist (R.snd v) (R.snd w) at lower
    rw [first, second, endpoint] at lower
    linarith [upperX (R.fst v) (R.fst w)]
  · obtain ⟨x, x', endpoint⟩ := hitX
    obtain ⟨v, first⟩ := R.fst_surjective x
    obtain ⟨w, second⟩ := R.fst_surjective x'
    change R.fst v = x at first
    change R.fst w = x' at second
    have upper := (abs_le.mp (R.abs_sub_dist_le_distortion v w)).2
    change dist (R.fst v) (R.fst w) - dist (R.snd v) (R.snd w) ≤ R.distortion at upper
    rw [first, second, endpoint] at upper
    linarith [upperY (R.snd v) (R.snd w)]

variable [DecidableEq X] [DecidableEq Y]

omit [Nonempty Y] in
private theorem graph_distortion_bound (e : X ≃ Y) {a b : ℝ}
    (left : ∀ x x' : X, dist x x' = if x = x' then 0 else a)
    (right : ∀ y y' : Y, dist y y' = if y = y' then 0 else b) :
    (ofEquivalence e).distortion ≤ |a - b| := by
  let R := ofEquivalence e
  apply R.distortion_le_of_pair_le
  intro v w
  have imageV : e (R.fst v) = R.snd v := v.property
  have imageW : e (R.fst w) = R.snd w := w.property
  change |dist (R.fst v) (R.fst w) - dist (R.snd v) (R.snd w)| ≤ |a - b|
  rw [left, right]
  by_cases same : R.fst v = R.fst w
  · have sameImage : R.snd v = R.snd w := imageV.symm.trans ((congrArg e same).trans imageW)
    simp [same, sameImage]
  · have distinctImage : R.snd v ≠ R.snd w :=
      fun equal => same (e.injective (imageV.trans (equal.trans imageW.symm)))
    simp [same, distinctImage]

/-- The least distortion of a correspondence equals the difference of the point spacings,
in absolute value.

Math Workspace anchor: h-aa03a8cd2aa3af58 -/
theorem twice_finiteGH_eq_abs_two_point_distances
    (verticesX : Fin 2 ≃ X) (verticesY : Fin 2 ≃ Y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (left : ∀ x x' : X, dist x x' = if x = x' then 0 else a)
    (right : ∀ y y' : Y, dist y y' = if y = y' then 0 else b) :
    2 * finiteGH (X := X) (Y := Y) = |a - b| := by
  have upperX (x x' : X) : dist x x' ≤ a := by
    rw [left]
    split <;> simp [ha.le]
  have upperY (y y' : Y) : dist y y' ≤ b := by
    rw [right]
    split <;> simp [hb.le]
  have hitX : ∃ x x' : X, dist x x' = a := by
    refine ⟨verticesX 0, verticesX 1, ?_⟩
    simp [left, verticesX.injective.ne (show (0 : Fin 2) ≠ 1 by decide)]
  have hitY : ∃ y y' : Y, dist y y' = b := by
    refine ⟨verticesY 0, verticesY 1, ?_⟩
    simp [right, verticesY.injective.ne (show (0 : Fin 2) ≠ 1 by decide)]
  obtain ⟨optimal, has_cost⟩ := distortion_of_minimizer (X := X) (Y := Y)
  have lower := diameter_difference_le_distortion optimal upperX upperY hitX hitY
  rw [has_cost] at lower
  let e := verticesX.symm.trans verticesY
  have graph_cost := graph_distortion_bound e left right
  have upper := finiteGH_le_half_distortion (ofEquivalence e)
  exact le_antisymm (by linarith) lower

end MathLibrary.Topology.Rips.Correspondence
