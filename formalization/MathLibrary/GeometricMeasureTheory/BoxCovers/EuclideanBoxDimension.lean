import MathLibrary.GeometricMeasureTheory.BoxCovers.BoxDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Floor.Semiring

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric Bornology
open scoped Topology

private theorem exists_closed_grid_index {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Icc 0 (m : ℝ)) : ∃ j : Fin m, (j.val : ℝ) ≤ x ∧ x ≤ (j.val : ℝ) + 1 := by
  let k := ⌈x⌉₊ - 1
  have hCeil : ⌈x⌉₊ ≤ m := Nat.ceil_le.2 hx.2
  have hk : k < m := by dsimp only [k]; omega
  refine ⟨⟨k, hk⟩, ?_⟩
  by_cases hZero : x = 0
  · subst x
    simp [k]
  · have hPos := Nat.ceil_pos.2 (lt_of_le_of_ne hx.1 (Ne.symm hZero))
    have hCast : (k : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
      exact_mod_cast (show k + 1 = ⌈x⌉₊ by dsimp only [k]; omega)
    exact ⟨(Nat.lt_ceil.1 (show k < ⌈x⌉₊ by dsimp only [k]; omega)).le,
      hCast.symm ▸ Nat.le_ceil x⟩

private def euclideanGridCube {d m : ℕ} (R step : ℝ) (k : Fin d → Fin m) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (-R + (k i).val * step) (-R + ((k i).val + 1) * step)}

private theorem euclideanGridCube_nonempty {d m : ℕ} (R : ℝ) {step : ℝ}
    (hStep : 0 ≤ step) (k : Fin d → Fin m) : (euclideanGridCube R step k).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i => -R + (k i).val * step), ?_⟩
  intro i
  change (-R + (k i).val * step) ≤ (-R + (k i).val * step) ∧
    (-R + (k i).val * step) ≤ (-R + ((k i).val + 1) * step)
  exact ⟨le_rfl, by linarith⟩

private theorem euclideanGridCube_dist_le {d m : ℕ} {R step : ℝ} (hStep : 0 ≤ step)
    {k : Fin d → Fin m} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanGridCube R step k) (hy : y ∈ euclideanGridCube R step k) :
    dist x y ≤ Real.sqrt d * step := by
  have hCoord (i : Fin d) : dist (x i) (y i) ≤ step := by
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [(hx i).1, (hy i).2]
    · linarith [(hy i).1, (hx i).2]
  calc
    dist x y = Real.sqrt (∑ i, dist (x i) (y i)^2) := EuclideanSpace.dist_eq x y
    _ ≤ Real.sqrt ((d : ℝ) * step^2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _i : Fin d, step^2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ dist_nonneg (hCoord i) _
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hStep]

private theorem exists_euclideanGridCube {d m : ℕ} (hm : 0 < m) {R step : ℝ}
    (hStep : 0 < step) (hSide : step * m = 2 * R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ∈ Icc (-R) R) : ∃ k : Fin d → Fin m, x ∈ euclideanGridCube R step k := by
  have hCoord (i : Fin d) :
      ∃ j : Fin m, (j.val : ℝ) ≤ (x i + R) / step ∧ (x i + R) / step ≤ (j.val : ℝ) + 1 := by
    apply exists_closed_grid_index hm
    refine ⟨div_nonneg (by linarith [(hx i).1]) hStep.le, (div_le_iff₀ hStep).2 ?_⟩
    rw [mul_comm, hSide]
    linarith [(hx i).2]
  choose k hk using hCoord
  refine ⟨k, ?_⟩
  intro i
  have hLeft := (le_div_iff₀ hStep).1 (hk i).1
  have hRight := (div_le_iff₀ hStep).1 (hk i).2
  exact ⟨by linarith, by linarith⟩

/-- The equally spaced subdivision of the bounding Euclidean cube covers the
set at scale r using exactly the stated number of grid pieces.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem exists_euclidean_diameterCover_grid {d : ℕ} (hd : 0 < d)
    {R r : ℝ} (hR : 1 ≤ R) (hr : 0 < r) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : ∀ x ∈ E, ∀ i, x i ∈ Icc (-R) R) :
    ∃ U : Fin (⌈2 * R * Real.sqrt d / r⌉₊^d) → Set (EuclideanSpace ℝ (Fin d)),
      DiameterCover r E U := by
  classical
  let m := ⌈2 * R * Real.sqrt d / r⌉₊
  have hR0 : 0 < R := by linarith
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let step := 2 * R / (m : ℝ)
  have hStep : 0 < step := by dsimp only [step]; positivity
  have hSide : step * m = 2 * R := div_mul_cancel₀ _ hmR.ne'
  have hScale : Real.sqrt d * step ≤ r := by
    have hCeil : 2 * R * Real.sqrt d ≤ (m : ℝ) * r :=
      (div_le_iff₀ hr).1 (Nat.le_ceil _)
    calc
      _ = 2 * R * Real.sqrt d / (m : ℝ) := by dsimp only [step]; ring
      _ ≤ r := (div_le_iff₀ hmR).2 (by simpa only [mul_comm r] using hCeil)
  let e : Fin (m^d) ≃ (Fin d → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin])).symm
  let U (j : Fin (m^d)) := euclideanGridCube R step (e j)
  refine ⟨U, (diameterCover_iff hr.le).2 ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨k, hk⟩ := exists_euclideanGridCube hm hStep hSide (hE x hx)
    exact mem_iUnion.2 ⟨e.symm k, by simpa only [U, e.apply_symm_apply] using hk⟩
  · intro j
    exact ⟨euclideanGridCube_nonempty R hStep.le (e j),
      fun _ hx _ hy => (euclideanGridCube_dist_le hStep.le hx hy).trans hScale⟩

private theorem euclidean_coordinate_bounds {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsBounded E) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ E, ∀ i, x i ∈ Icc (-R) R := by
  obtain ⟨M, _, hM⟩ := hE.exists_pos_norm_le
  refine ⟨max 1 M, le_max_left _ _, fun x hx i => ?_⟩
  have hi : |x i| ≤ max 1 M :=
    (PiLp.norm_apply_le x i).trans ((hM x hx).trans (le_max_right _ _))
  exact ⟨(abs_le.1 hi).1, (abs_le.1 hi).2⟩

/-- Bounded Euclidean sets have minimizing covers for every positive scale.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem exists_euclidean_minimal_diameterCover {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsBounded E) {r : ℝ} (hr : 0 < r) :
    ∃ U : Fin (diameterCoveringNumber r E) → Set (EuclideanSpace ℝ (Fin d)),
      DiameterCover r E U :=
  exists_minimal_diameterCover hr (hE.isCompact_closure.totallyBounded.subset subset_closure)

/-- A single bounding radius provides the polynomial estimate at every scale
between zero and one.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem euclidean_diameterCoveringNumber_estimate {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    ∃ R : ℝ, 1 ≤ R ∧ (∀ x ∈ E, ∀ i, x i ∈ Icc (-R) R) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, 1 ≤ diameterCoveringNumber r E ∧
        diameterCoveringNumber r E ≤ ⌈2 * R * Real.sqrt d / r⌉₊^d ∧
        ((⌈2 * R * Real.sqrt d / r⌉₊^d : ℕ) : ℝ) ≤ (2 * R * Real.sqrt d + 1)^d * (1 / r)^d := by
  obtain ⟨R, hR, hCoordinate⟩ := euclidean_coordinate_bounds hE
  refine ⟨R, hR, hCoordinate, fun r hr => ?_⟩
  obtain ⟨U, hU⟩ := exists_euclidean_diameterCover_grid hd hR hr.1 hCoordinate
  refine ⟨diameterCoveringNumber_pos hr.1
    (hE.isCompact_closure.totallyBounded.subset subset_closure) hne,
    diameterCoveringNumber_le_of_cover hU, ?_⟩
  let A := 2 * R * Real.sqrt d
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hCeil : (⌈A / r⌉₊ : ℝ) ≤ A / r + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hA hr.1.le)).le
  have hOne : (1 : ℝ) ≤ 1 / r := (le_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2.le)
  have hC : (⌈A / r⌉₊ : ℝ) ≤ (A + 1) * (1 / r) := by
    calc
      _ ≤ A / r + 1 := hCeil
      _ ≤ _ := by rw [add_mul, mul_one_div, one_mul]; linarith
  simpa only [Nat.cast_pow, mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hC d

/-- The actual lower and upper box dimensions of a nonempty bounded set in
Euclidean d-space lie between zero and d.

Math Workspace anchor: h-a519f3c7941ac03f
-/
theorem euclidean_boxDimensions_bounds {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    0 ≤ lowerBoxDimension E ∧ lowerBoxDimension E ≤ upperBoxDimension E ∧
      upperBoxDimension E ≤ (d : ℝ) := by
  obtain ⟨R, hR, _, hBound⟩ := euclidean_diameterCoveringNumber_estimate hd hE hne
  apply boxDimensions_bounds_of_covering_number
    (hE.isCompact_closure.totallyBounded.subset subset_closure) hne d
    (C := (2 * R * Real.sqrt d + 1)^d) (by positivity)
  intro r hr
  exact (Nat.cast_le.2 (hBound r hr).2.1).trans (hBound r hr).2.2

end MathLibrary.GeometricMeasureTheory
