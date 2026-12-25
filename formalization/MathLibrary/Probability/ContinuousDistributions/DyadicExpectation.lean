import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

/-- Round down to the grid with mesh `2⁻ⁿ`, then truncate at `n`. -/
def dyadicFloorTruncation (n : ℕ) (x : ℝ) : ℝ :=
    min (n : ℝ) ((⌊(2 : ℝ)^n * x⌋₊ : ℝ) / (2 : ℝ)^n)

private theorem dyadicFloor_grid_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((⌊(2 : ℝ)^n * x⌋₊ : ℝ) / (2 : ℝ)^n) ≤ x := by
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).mpr
  rw [mul_comm x]
  exact Nat.floor_le (mul_nonneg (by positivity) hx)

/-- Nonnegativity is pointwise, including before any almost-sure identification. -/
theorem dyadicFloorTruncation_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dyadicFloorTruncation n x :=
  le_min (by positivity) (by positivity)

/-- One refinement doubles the old floor before possibly adding one new grid point. -/
private theorem dyadicFloor_grid_mono (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((⌊(2 : ℝ)^n * x⌋₊ : ℝ) / (2 : ℝ)^n) ≤ ((⌊(2 : ℝ)^(n+1) * x⌋₊ : ℝ) / (2 : ℝ)^(n+1)) := by
  have hn : 0 < (2 : ℝ)^n := by positivity
  have hn' : 0 < (2 : ℝ)^(n+1) := by positivity
  have hfloor := Nat.floor_le (mul_nonneg hn.le hx)
  have hStep : ⌊(2 : ℝ)^n * x⌋₊ * 2 ≤ ⌊(2 : ℝ)^(n+1) * x⌋₊ := by
    apply (Nat.le_floor_iff (mul_nonneg hn'.le hx)).mpr
    push_cast
    rw [pow_succ]
    nlinarith
  have hCast : ((⌊(2 : ℝ)^n * x⌋₊ : ℝ) * 2) ≤ ⌊(2 : ℝ)^(n+1) * x⌋₊ := by exact_mod_cast hStep
  have hMul := mul_le_mul_of_nonneg_right hCast hn.le
  apply (div_le_div_iff₀ hn hn').mpr
  convert hMul using 1
  rw [pow_succ]
  ring

/-- Truncation and refinement both move the rounded approximation upwards. -/
theorem dyadicFloorTruncation_monotone {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun n => dyadicFloorTruncation n x) := by
  apply monotone_nat_of_le_succ
  intro n
  exact min_le_min (by exact_mod_cast n.le_succ) (dyadicFloor_grid_mono n hx)

theorem measurable_dyadicFloorTruncation (n : ℕ) : Measurable (dyadicFloorTruncation n) := by
  have hFloor : Measurable (fun x : ℝ => ⌊(2 : ℝ)^n * x⌋₊) := (measurable_const.mul measurable_id).nat_floor
  have hCast : Measurable (fun k : ℕ => (k : ℝ)) := Measurable.of_discrete
  exact measurable_const.min ((hCast.comp hFloor).div_const _)

/-- The range is contained in the grid of integers between zero and the truncation cap. -/
theorem dyadicFloorTruncation_finite_range (n : ℕ) : (Set.range (dyadicFloorTruncation n)).Finite := by
  classical
  let grid := (Finset.range (n * 2^n + 1)).image (fun k : ℕ => (k : ℝ) / (2 : ℝ)^n)
  apply grid.finite_toSet.subset
  rintro _ ⟨x,rfl⟩
  let k := ⌊(2 : ℝ)^n * x⌋₊
  simp only [Finset.mem_coe, grid, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨min (n*2^n) k, min_le_left _ _, ?_⟩
  change ((min (n*2^n) k : ℕ) : ℝ) / (2 : ℝ)^n = min (n : ℝ) ((k : ℝ) / (2 : ℝ)^n)
  have hp : 0 < (2 : ℝ)^n := by positivity
  rcases le_total (n*2^n) k with h | h
  · have hc : (n : ℝ) * (2 : ℝ)^n ≤ (k : ℝ) := by exact_mod_cast h
    rw [min_eq_left h, min_eq_left ((le_div_iff₀ hp).mpr hc)]
    push_cast
    field_simp [hp.ne']
  · have hc : (k : ℝ) ≤ (n : ℝ) * (2 : ℝ)^n := by exact_mod_cast h
    rw [min_eq_right h, min_eq_right ((div_le_iff₀ hp).mpr hc)]

/-- Once the cap exceeds `x`, the remaining error is at most the dyadic mesh. -/
theorem dyadicFloorTruncation_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => dyadicFloorTruncation n x) atTop (𝓝 x) := by
  have hMesh : Tendsto (fun n : ℕ => 1 / (2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have hLow : Tendsto (fun n : ℕ => x - 1 / (2 : ℝ)^n) atTop (𝓝 x) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hMesh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_
  · obtain ⟨N,hN⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : x ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
    have hd : 0 < (2 : ℝ)^n := by positivity
    rw [dyadicFloorTruncation, min_eq_right ((dyadicFloor_grid_le n hx).trans hc)]
    apply (le_div_iff₀ hd).mpr
    have he : (x - 1 / (2 : ℝ)^n) * (2 : ℝ)^n = (2 : ℝ)^n * x - 1 := by
      field_simp [hd.ne']
    rw [he]
    linarith [Nat.lt_floor_add_one ((2 : ℝ)^n * x)]
  · exact Eventually.of_forall (fun n => (min_le_right _ _).trans (dyadicFloor_grid_le n hx))

/-- The finite grid approximations converge in expectation to the nonnegative integral,
including the case where that integral is infinite. -/
theorem dyadicFloorTruncation_expectation_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) (hn : 0 ≤ᵐ[μ] Y) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (dyadicFloorTruncation n (Y ω)) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ)) := by
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun n => ((measurable_dyadicFloorTruncation n).comp hY).ennreal_ofReal.aemeasurable
  · filter_upwards [hn] with ω hω
    exact fun _ _ hij => ENNReal.ofReal_le_ofReal (dyadicFloorTruncation_monotone hω hij)
  · filter_upwards [hn] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp (dyadicFloorTruncation_tendsto hω)

private theorem lintegral_finiteRange_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : Ω → ℝ} (hY : Measurable Y) (hRange : (Set.range Y).Finite) :
    (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) = ∑ v ∈ hRange.toFinset, ENNReal.ofReal v * μ (Y ⁻¹' {v}) := by
  let F : SimpleFunc Ω ℝ := ⟨Y,fun t => hY (measurableSet_singleton t),hRange⟩
  calc
    _ = (F.map ENNReal.ofReal).lintegral μ := SimpleFunc.lintegral_eq_lintegral _ _
    _ = _ := SimpleFunc.map_lintegral _ _

/-- Each approximating expectation sums over the actual finite range and weights each fiber once. -/
theorem dyadicFloorTruncation_weighted_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Y : Ω → ℝ} (hY : Measurable Y) (n : ℕ) :
    let Yₙ := fun ω => dyadicFloorTruncation n (Y ω)
    let hRange : (Set.range Yₙ).Finite :=
      (dyadicFloorTruncation_finite_range n).subset (fun _ ⟨ω,hω⟩ => ⟨Y ω,hω⟩)
    (∫⁻ ω, ENNReal.ofReal (Yₙ ω) ∂μ) = ∑ v ∈ hRange.toFinset, ENNReal.ofReal v * μ (Yₙ ⁻¹' {v}) :=
  lintegral_finiteRange_sum μ ((measurable_dyadicFloorTruncation n).comp hY) _

/-- For a variable that already takes finitely many values, the limiting expectation is the
original weighted sum over that variable's fibers. -/
theorem dyadicFloorTruncation_tendsto_finite_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) (hn : 0 ≤ᵐ[μ] Y) (hRange : (Set.range Y).Finite) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (dyadicFloorTruncation n (Y ω)) ∂μ) atTop
      (𝓝 (∑ v ∈ hRange.toFinset, ENNReal.ofReal v * μ (Y ⁻¹' {v}))) := by
  rw [← lintegral_finiteRange_sum μ hY hRange]
  exact dyadicFloorTruncation_expectation_tendsto hY hn

end

end MathLibrary.Probability.ContinuousDistributions
