import MathLibrary.ComplexAnalysis.Chapter4PowerSeries

/-! # The rational series and finite-disk examples -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped ENNReal Topology

/-- Math Workspace anchor: h-4774d6afee4d7c9b
The coefficients of `(z+1)/(2-z)` centered at `1`. -/
noncomputable def shiftedRationalCoefficient (n : ℕ) : ℂ := if n = 0 then 2 else 3

/-- Math Workspace anchor: h-4774d6afee4d7c9b -/
theorem shiftedRational_hasSum {z : ℂ} (hz : ‖z - 1‖ < 1) :
    HasSum (fun n => shiftedRationalCoefficient n * (z - 1) ^ n) ((z + 1) / (2 - z)) := by
  have htail : HasSum (fun n => shiftedRationalCoefficient (n + 1) * (z - 1) ^ (n + 1))
      ((3 * (z - 1)) * (1 - (z - 1))⁻¹) := by
    apply ((hasSum_geometric_of_norm_lt_one hz).mul_left (3 * (z - 1))).congr_fun
    intro n
    simp only [shiftedRationalCoefficient, Nat.add_one_ne_zero, if_false, pow_succ]
    ac_rfl
  have hs := (hasSum_nat_add_iff (f := fun n => shiftedRationalCoefficient n * (z - 1) ^ n) 1).1 htail
  have hne : (2 : ℂ) - z ≠ 0 := by
    intro H
    have hz' : z = 2 := (sub_eq_zero.mp H).symm
    norm_num [hz'] at hz
  have hsum : 3 * (z - 1) * (1 - (z - 1))⁻¹ + 2 = (z + 1) / (2 - z) := by
    rw [show 1 - (z - 1) = 2 - z by ring]
    field_simp
    ring
  rw [Finset.sum_range_one] at hs
  change HasSum _ (3 * (z - 1) * (1 - (z - 1))⁻¹ + 2 * (z - 1) ^ 0) at hs
  rwa [pow_zero, mul_one, hsum] at hs

/-- Math Workspace anchor: h-4774d6afee4d7c9b
The open unit disk is the exact convergence set for the ordinary partial sums. -/
theorem shiftedRational_convergence_iff (z : ℂ) :
    (∃ L, Tendsto (fun N => powerSeriesPartialSum 1 shiftedRationalCoefficient N z) atTop (𝓝 L)) ↔
      ‖z - 1‖ < 1 := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra! hz
    have ht : Tendsto (fun n => ‖shiftedRationalCoefficient n * (z - 1) ^ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (powerSeriesTerm_tendsto_zero hL).norm
    have h : (3 : ℝ) ≤ 0 := ge_of_tendsto ht <| by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      rw [shiftedRationalCoefficient, if_neg (by omega), norm_mul, norm_pow, Complex.norm_ofNat]
      exact le_mul_of_one_le_right (show (0 : ℝ) ≤ 3 by norm_num) (one_le_pow₀ hz)
    norm_num at h
  · intro hz
    exact ⟨_, (shiftedRational_hasSum hz).tendsto_sum_nat⟩

/-- Math Workspace anchor: h-4774d6afee4d7c9b
The function is analytic at `0` and has value `1/2`. Its expansion centered at `1` diverges there. -/
theorem shiftedRational_at_boundary_zero :
    (0 + 1 : ℂ) / (2 - 0) = 1 / 2 ∧
      AnalyticAt ℂ (fun z : ℂ => (z + 1) / (2 - z)) 0 ∧
      ¬ ∃ L, Tendsto (fun N => powerSeriesPartialSum 1 shiftedRationalCoefficient N 0) atTop (𝓝 L) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · exact (analyticAt_id.add analyticAt_const).div (analyticAt_const.sub analyticAt_id) (by norm_num)
  · rw [shiftedRational_convergence_iff]
    norm_num

/-- Math Workspace anchor: h-bc8c00daf2ad319a
A nonconstant entire function restricted to any specified finite disk can be bounded by one. -/
theorem finiteDisk_linear_counterexample {R : ℝ} (hR : 0 < R) :
    let f := fun z : ℂ => z / (R : ℂ)
    DifferentiableOn ℂ f (ball 0 R) ∧
      (∀ z ∈ ball 0 R, ‖f z‖ < 1) ∧
      (¬ ∃ c, ∀ z ∈ ball 0 R, f z = c) ∧
      centeredTaylorCoefficient f 0 1 = (R : ℂ)⁻¹ ∧
      ∀ r : ℝ, 0 < r → r < R →
        (∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ = r / R) ∧
          ‖centeredTaylorCoefficient f 0 1‖ = (r / R) / r ^ 1 := by
  dsimp only
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hd : HasDerivAt (fun z : ℂ => z / (R : ℂ)) (1 / (R : ℂ)) 0 :=
    (hasDerivAt_id' 0).div_const _
  have hcoef : centeredTaylorCoefficient (fun z : ℂ => z / (R : ℂ)) 0 1 = (R : ℂ)⁻¹ := by
    rw [centeredTaylorCoefficient, iteratedDeriv_one, hd.deriv]
    simp
  refine ⟨(differentiable_id.div_const _).differentiableOn, ?_, ?_, hcoef, ?_⟩
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_one hR]
    exact hz
  · rintro ⟨c, hc⟩
    have hz : ((R / 2 : ℝ) : ℂ) ∈ ball 0 R := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    have hcz := (hc _ hz).trans (hc 0 (mem_ball_self hR)).symm
    have hpos : 0 < R / 2 := by positivity
    exact (div_ne_zero (ofReal_ne_zero.mpr hpos.ne') hR') (by simpa only [zero_div] using hcz)
  · intro r hr _
    constructor
    · intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      simp [hz, abs_of_pos hR]
    · rw [hcoef, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hR, pow_one]
      field_simp [hr.ne', hR.ne']

/-- Math Workspace anchor: h-9dbd49ab6b5b1ba0
The even and odd coefficients of `1/((3-z)(z+1))` centered at `1`. -/
noncomputable def evenRationalCoefficient (n : ℕ) : ℂ :=
  if n % 2 = 0 then ((4 : ℂ) ^ (n / 2 + 1))⁻¹ else 0

/-- Math Workspace anchor: h-9dbd49ab6b5b1ba0 -/
theorem evenRationalCoefficient_even (k : ℕ) :
    evenRationalCoefficient (2 * k) = ((4 : ℂ) ^ (k + 1))⁻¹ := by
  simp [evenRationalCoefficient, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]

/-- Math Workspace anchor: h-9dbd49ab6b5b1ba0 -/
theorem evenRationalCoefficient_odd (k : ℕ) : evenRationalCoefficient (2 * k + 1) = 0 := by
  simp [evenRationalCoefficient]

private theorem evenRationalTerm (z : ℂ) (k : ℕ) :
    evenRationalCoefficient (2 * k) * (z - 1) ^ (2 * k) =
      (4 : ℂ)⁻¹ * ((z - 1) ^ 2 / 4) ^ k := by
  rw [evenRationalCoefficient_even, pow_mul, div_pow, pow_succ, mul_inv, div_eq_mul_inv]
  ring

/-- Math Workspace anchor: h-9dbd49ab6b5b1ba0 -/
theorem evenRational_hasSum {z : ℂ} (hz : ‖z - 1‖ < 2) :
    HasSum (fun n => evenRationalCoefficient n * (z - 1) ^ n) (1 / ((3 - z) * (z + 1))) := by
  let q := (z - 1) ^ 2 / 4
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [norm_div, norm_pow]
    norm_num
    nlinarith [mul_nonneg (norm_nonneg (z - 1)) (sub_nonneg.mpr hz.le)]
  have h₄ : (4 : ℂ) - (z - 1) ^ 2 ≠ 0 := by
    intro h
    have : q = 1 := by dsimp [q]; rw [← sub_eq_zero.mp h]; norm_num
    simp [this] at hq
  have hsum : (4 : ℂ)⁻¹ * (1 - q)⁻¹ = 1 / ((3 - z) * (z + 1)) := by
    change (4 : ℂ)⁻¹ * (1 - (z - 1) ^ 2 / 4)⁻¹ = _
    rw [show 1 - (z - 1) ^ 2 / 4 = (4 - (z - 1) ^ 2) / 4 by ring,
      show (3 - z) * (z + 1) = 4 - (z - 1) ^ 2 by ring]
    field_simp
  have hsEven : HasSum ((fun n => evenRationalCoefficient n * (z - 1) ^ n) ∘ (fun k : ℕ => 2 * k))
      (1 / ((3 - z) * (z + 1))) := by
    rw [← hsum]
    exact ((hasSum_geometric_of_norm_lt_one hq).mul_left (4 : ℂ)⁻¹).congr_fun (evenRationalTerm z)
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun i j h => by
    change 2 * i = 2 * j at h
    omega
  refine (hinj.hasSum_iff (fun n hn => ?_)).1 hsEven
  have hn' : n = 2 * (n / 2) + 1 := by
    have hm : n ≠ 2 * (n / 2) := fun he => hn ⟨n / 2, he.symm⟩
    omega
  rw [hn', evenRationalCoefficient_odd, zero_mul]

/-- Math Workspace anchor: h-9dbd49ab6b5b1ba0
The whole ordinary series, including the zero odd terms, converges exactly for `|z-1|<2`. -/
theorem evenRational_convergence_iff (z : ℂ) :
    (∃ L, Tendsto (fun N => powerSeriesPartialSum 1 evenRationalCoefficient N z) atTop (𝓝 L)) ↔
      ‖z - 1‖ < 2 := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra! hz
    have hq : 1 ≤ ‖(z - 1) ^ 2 / (4 : ℂ)‖ := by
      rw [norm_div, norm_pow]
      norm_num
      nlinarith [sq_nonneg (‖z - 1‖ - 2)]
    have heven : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
    have ht : Tendsto (fun k => ‖evenRationalCoefficient (2 * k) * (z - 1) ^ (2 * k)‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero, Function.comp_def] using ((powerSeriesTerm_tendsto_zero hL).comp heven).norm
    have h : (4 : ℝ)⁻¹ ≤ 0 := ge_of_tendsto ht <| Eventually.of_forall fun k => by
      rw [evenRationalTerm, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hq)
    norm_num at h
  · intro hz
    exact ⟨_, (evenRational_hasSum hz).tendsto_sum_nat⟩

end MathLibrary.ComplexAnalysis
