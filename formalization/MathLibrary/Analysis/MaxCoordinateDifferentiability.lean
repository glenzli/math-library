import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Differentiability of a finite coordinate maximum

At a unique maximum the function is locally a coordinate projection. A tied
maximum gives different left and right slopes along a coordinate direction.
-/

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped NNReal Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The maximum of a nonempty finite family of real Euclidean coordinates. -/
noncomputable def maxCoordinate (x : EuclideanSpace ℝ ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => x i)

private theorem coordinate_le_maxCoordinate (x : EuclideanSpace ℝ ι) (i : ι) :
    x i ≤ maxCoordinate x :=
  Finset.le_sup' (fun j => x j) (Finset.mem_univ i)

private theorem maxCoordinate_le_iff (x : EuclideanSpace ℝ ι) (a : ℝ) :
    maxCoordinate x ≤ a ↔ ∀ i, x i ≤ a := by
  simp [maxCoordinate]

private theorem exists_coordinate_eq_maxCoordinate (x : EuclideanSpace ℝ ι) :
    ∃ i, x i = maxCoordinate x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => x j)
  exact ⟨i, hi.symm⟩

/-- The maximum changes by at most the largest coordinate displacement. -/
theorem abs_maxCoordinate_sub_le (x y : EuclideanSpace ℝ ι) :
    |maxCoordinate x - maxCoordinate y| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => |x i - y i|) := by
  let d := Finset.univ.sup' Finset.univ_nonempty (fun i => |x i - y i|)
  have hCoord (i : ι) : |x i - y i| ≤ d :=
    Finset.le_sup' (fun j => |x j - y j|) (Finset.mem_univ i)
  have hStep (u v : EuclideanSpace ℝ ι) (h : ∀ i, u i - v i ≤ d) :
      maxCoordinate u - maxCoordinate v ≤ d := by
    rw [sub_le_iff_le_add, maxCoordinate_le_iff]
    intro i
    exact (sub_le_iff_le_add.mp (h i)).trans (add_le_add_right (coordinate_le_maxCoordinate v i) d)
  have hxy := hStep x y fun i => (le_abs_self _).trans (hCoord i)
  have hyx := hStep y x fun i => calc
    y i - x i ≤ |y i - x i| := le_abs_self _
    _ = |x i - y i| := abs_sub_comm _ _
    _ ≤ d := hCoord i
  exact abs_le.mpr ⟨by linarith, hxy⟩

/-- The coordinate maximum is `1`-Lipschitz for the Euclidean norm. -/
theorem maxCoordinate_lipschitz : LipschitzWith 1 (maxCoordinate : EuclideanSpace ℝ ι → ℝ) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
  refine (abs_maxCoordinate_sub_le x y).trans (Finset.sup'_le _ _ fun i _ => ?_)
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

/-- At a unique maximizing coordinate the actual Fréchet derivative is the
projection onto that coordinate. -/
theorem maxCoordinate_hasFDerivAt {x : EuclideanSpace ℝ ι} {i : ι}
    (hi : x i = maxCoordinate x) (hu : ∀ j, x j = maxCoordinate x → j = i) :
    HasFDerivAt maxCoordinate (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hEach (j : ι) : ∀ᶠ y : EuclideanSpace ℝ ι in 𝓝 x, j ≠ i → y j < y i := by
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h => (h hji).elim
    have hStrict : x j < x i := by
      rw [hi]
      exact lt_of_le_of_ne (coordinate_le_maxCoordinate x j) (fun hj => hji (hu j hj))
    have hLT : ∀ᶠ y : EuclideanSpace ℝ ι in 𝓝 x, y j < y i :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.eventually_lt
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt hStrict
    exact hLT.mono fun _ hy _ => hy
  have hLocal : maxCoordinate =ᶠ[𝓝 x] (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) := by
    filter_upwards [eventually_all.mpr hEach] with y hy
    refine le_antisymm ((maxCoordinate_le_iff y (y i)).mpr ?_) (coordinate_le_maxCoordinate y i)
    intro j
    by_cases hji : j = i
    · simp [hji]
    · exact (hy j hji).le
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_of_eventuallyEq hLocal

/-- Moving one of two maximizing coordinates by `t` adds exactly `max t 0`
to the maximum. -/
theorem maxCoordinate_add_smul_single_at_tie [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {i j : ι} (hij : i ≠ j)
    (hi : x i = maxCoordinate x) (hj : x j = maxCoordinate x) (t : ℝ) :
    maxCoordinate (x + t • (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ ι)) = maxCoordinate x + max t 0 := by
  let v : EuclideanSpace ℝ ι := PiLp.single 2 i (1 : ℝ)
  change maxCoordinate (x + t • v) = _
  have hSelf : (x + t • v) i = x i + t := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  have hOther (k : ι) (hk : k ≠ i) : (x + t • v) k = x k := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_eq_of_ne (β := fun _ : ι => ℝ) 2 hk, smul_zero, add_zero]
  refine le_antisymm ((maxCoordinate_le_iff _ _).mpr ?_) ?_
  · intro k
    by_cases hk : k = i
    · subst k
      rw [hSelf, hi]
      exact add_le_add_right (le_max_left t 0) (maxCoordinate x)
    · rw [hOther k hk]
      exact (coordinate_le_maxCoordinate x k).trans
        (le_add_of_nonneg_right (le_max_right t 0))
  · by_cases ht : 0 ≤ t
    · rw [max_eq_left ht, ← hi, ← hSelf]
      exact coordinate_le_maxCoordinate _ i
    · rw [max_eq_right (le_of_not_ge ht), add_zero, ← hj, ← hOther j hij.symm]
      exact coordinate_le_maxCoordinate _ j

/-- The actual difference quotient of a tied coordinate has right value one
and left value zero. -/
theorem maxCoordinate_coordinate_slope_at_tie [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} {i j : ι} (hij : i ≠ j)
    (hi : x i = maxCoordinate x) (hj : x j = maxCoordinate x) (t : ℝ) :
    (maxCoordinate (x + t • (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ ι)) - maxCoordinate x) / t =
      if 0 < t then 1 else 0 := by
  rw [maxCoordinate_add_smul_single_at_tie hij hi hj, add_sub_cancel_left]
  by_cases ht : 0 < t
  · simp [ht, max_eq_left ht.le, ht.ne']
  · simp [ht, max_eq_right (le_of_not_gt ht)]

theorem maxCoordinate_not_differentiableAt_tie {x : EuclideanSpace ℝ ι} {i j : ι}
    (hij : i ≠ j) (hi : x i = maxCoordinate x) (hj : x j = maxCoordinate x) :
    ¬ DifferentiableAt ℝ maxCoordinate x := by
  classical
  intro hDiff
  let v : EuclideanSpace ℝ ι := PiLp.single 2 i (1 : ℝ)
  let slope (t : ℝ) := t⁻¹ • (maxCoordinate (x + t • v) - maxCoordinate x)
  have hLine := hDiff.hasFDerivAt.hasLineDerivAt v
  have hRight : slope =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 1) := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simpa only [slope, v, div_eq_mul_inv, mul_comm, smul_eq_mul, if_pos ht] using
      maxCoordinate_coordinate_slope_at_tie hij hi hj t
  have hLeft : slope =ᶠ[𝓝[<] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change t < 0 at ht
    simpa only [slope, v, div_eq_mul_inv, mul_comm, smul_eq_mul, if_neg (not_lt_of_ge ht.le)] using
      maxCoordinate_coordinate_slope_at_tie hij hi hj t
  have hr := tendsto_nhds_unique_of_eventuallyEq hLine.tendsto_slope_zero_right tendsto_const_nhds hRight
  have hl := tendsto_nhds_unique_of_eventuallyEq hLine.tendsto_slope_zero_left tendsto_const_nhds hLeft
  exact one_ne_zero (hr.symm.trans hl)

/-- Exactly the vectors with a unique maximizing coordinate are points of
Fréchet differentiability. -/
theorem maxCoordinate_differentiableAt_iff (x : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ maxCoordinate x ↔ ∃! i, x i = maxCoordinate x := by
  constructor
  · intro hDiff
    obtain ⟨i, hi⟩ := exists_coordinate_eq_maxCoordinate x
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    exact maxCoordinate_not_differentiableAt_tie hji hj hi hDiff
  · rintro ⟨i, hi, hu⟩
    exact (maxCoordinate_hasFDerivAt hi hu).differentiableAt

/-- The exceptional set lies in a finite union of equality hyperplanes,
indexed by all pairs of distinct coordinates. -/
theorem maxCoordinate_nondiff_subset_diagonals :
    {x : EuclideanSpace ℝ ι | ¬ DifferentiableAt ℝ maxCoordinate x} ⊆
      ⋃ ij : {p : ι × ι // p.1 ≠ p.2}, {x : EuclideanSpace ℝ ι | x ij.1.1 = x ij.1.2} := by
  intro x hx
  obtain ⟨i, hi⟩ := exists_coordinate_eq_maxCoordinate x
  have hNotUnique : ¬ ∀ j, x j = maxCoordinate x → j = i := by
    intro hu
    exact hx (maxCoordinate_hasFDerivAt hi hu).differentiableAt
  push Not at hNotUnique
  obtain ⟨j, hj, hji⟩ := hNotUnique
  exact mem_iUnion.mpr ⟨⟨(j, i), hji⟩, hj.trans hi.symm⟩

omit [Nonempty ι] in
private theorem volume_coordinate_eq_zero {i j : ι} (hij : i ≠ j) :
    volume {x : EuclideanSpace ℝ ι | x i = x j} = 0 := by
  classical
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i - EuclideanSpace.proj j
  have hEq : (L.ker : Set (EuclideanSpace ℝ ι)) = {x | x i = x j} := by
    ext x
    simp [L, sub_eq_zero]
  have hStrict : L.ker ≠ ⊤ := by
    intro hTop
    let a : EuclideanSpace ℝ ι := PiLp.single 2 i (1 : ℝ)
    have ha : a ∈ L.ker := by simp [hTop]
    change L a = 0 at ha
    have hOne : L a = 1 := by simp [L, a, hij]
    exact one_ne_zero (hOne ▸ ha)
  rw [← hEq]
  exact Measure.addHaar_submodule volume L.ker hStrict

/-- Lebesgue measure of the nondifferentiability set in Euclidean space is
zero. -/
theorem maxCoordinate_volume_nondiff :
    volume {x : EuclideanSpace ℝ ι | ¬ DifferentiableAt ℝ maxCoordinate x} = 0 := by
  refine measure_mono_null maxCoordinate_nondiff_subset_diagonals (measure_iUnion_null ?_)
  exact fun ij => volume_coordinate_eq_zero ij.2

end MathLibrary.Analysis
