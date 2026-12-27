import MathLibrary.NonarchimedeanGeometry.RestrictedSeries
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Weighted Gauss seminorms on restricted series

The weighted supremum at radius zero is the absolute value of the constant
coefficient. At positive radii, polynomial Gauss multiplicativity extends
along the actual polynomial truncations in the restricted series algebra.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.DiscPoints

universe u

/-- The real radii of Gauss points on the unit disc. -/
abbrev UnitRadius := Set.Icc (0 : ℝ) 1

variable {K : Type u} [NontriviallyNormedField K]

/-- The supremum of the weighted coefficient absolute values. -/
noncomputable def discGaussNorm (r : UnitRadius) (f : RestrictedCoefficients K) : ℝ :=
  ⨆ n : ℕ, ‖f n‖ * (r : ℝ) ^ n

theorem discGaussTerm_le_norm (r : UnitRadius) (f : RestrictedCoefficients K) (n : ℕ) :
    ‖f n‖ * (r : ℝ) ^ n ≤ ‖f‖ := by
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ r.property.1 r.property.2)).trans
    (f.norm_apply_le_norm n)

theorem discGaussTerm_le (r : UnitRadius) (f : RestrictedCoefficients K) (n : ℕ) :
    ‖f n‖ * (r : ℝ) ^ n ≤ discGaussNorm r f := by
  have bound : BddAbove (Set.range (fun i : ℕ => ‖f i‖ * (r : ℝ) ^ i)) :=
    ⟨‖f‖, by rintro _ ⟨i, rfl⟩; exact discGaussTerm_le_norm r f i⟩
  exact le_ciSup bound n

theorem discGaussNorm_le (r : UnitRadius) (f : RestrictedCoefficients K) :
    discGaussNorm r f ≤ ‖f‖ :=
  ciSup_le (discGaussTerm_le_norm r f)

theorem discGaussNorm_nonneg (r : UnitRadius) (f : RestrictedCoefficients K) :
    0 ≤ discGaussNorm r f :=
  (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.1 0)).trans (discGaussTerm_le r f 0)

@[simp] theorem discGaussNorm_zero (r : UnitRadius) :
    discGaussNorm r (0 : RestrictedCoefficients K) = 0 := by
  simp [discGaussNorm]

@[simp] theorem discGaussNorm_neg (r : UnitRadius) (f : RestrictedCoefficients K) :
    discGaussNorm r (-f) = discGaussNorm r f := by
  simp [discGaussNorm]

theorem discGaussNorm_radius_zero (r : UnitRadius) (hr : (r : ℝ) = 0)
    (f : RestrictedCoefficients K) : discGaussNorm r f = ‖f 0‖ := by
  apply le_antisymm
  · apply ciSup_le
    intro n
    cases n <;> simp [hr]
  · simpa only [pow_zero, mul_one] using discGaussTerm_le r f 0

theorem discGaussNorm_polynomial (r : UnitRadius) (p : Polynomial K) :
    discGaussNorm r (RestrictedCoefficients.ofPolynomial p) =
      Polynomial.gaussNorm (IsAbsoluteValue.toAbsoluteValue (fun z : K => ‖z‖)) (r : ℝ) p := by
  rw [← Polynomial.gaussNorm_coe_powerSeries _ p r.property.1]
  simp [discGaussNorm, PowerSeries.gaussNorm, IsAbsoluteValue.toAbsoluteValue]

theorem discGaussNorm_C (r : UnitRadius) (c : K) :
    discGaussNorm r (RestrictedCoefficients.ofPolynomial (Polynomial.C c)) = ‖c‖ := by
  rw [discGaussNorm_polynomial, Polynomial.gaussNorm_C]
  rfl

theorem continuous_discGaussNorm_polynomial_radius (p : Polynomial K) :
    Continuous (fun r : UnitRadius => discGaussNorm r (RestrictedCoefficients.ofPolynomial p)) := by
  simp only [discGaussNorm_polynomial, Polynomial.gaussNorm, IsAbsoluteValue.toAbsoluteValue]
  by_cases h : p.support.Nonempty
  · simp only [dif_pos h]
    exact Continuous.finset_sup'_apply h (fun n _ =>
      continuous_const.mul (continuous_subtype_val.pow n))
  · simp only [dif_neg h]
    exact continuous_const

theorem discGaussNorm_T_sub_C (r : UnitRadius) (c : K) :
    discGaussNorm r (RestrictedCoefficients.ofPolynomial (Polynomial.X - Polynomial.C c)) =
      max (r : ℝ) ‖c‖ := by
  let p : Polynomial K := Polynomial.X - Polynomial.C c
  have c0 : RestrictedCoefficients.ofPolynomial p 0 = -c := by
    rw [RestrictedCoefficients.ofPolynomial_apply, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have c1 : RestrictedCoefficients.ofPolynomial p 1 = 1 := by
    rw [RestrictedCoefficients.ofPolynomial_apply, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have c_succ_succ (n : ℕ) : RestrictedCoefficients.ofPolynomial p (n + 1 + 1) = 0 := by
    rw [RestrictedCoefficients.ofPolynomial_apply, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
      if_neg (show 1 ≠ n + 1 + 1 by omega), if_neg (show n + 1 + 1 ≠ 0 by omega), sub_zero]
  change discGaussNorm r (RestrictedCoefficients.ofPolynomial p) = _
  apply le_antisymm
  · apply ciSup_le
    intro n
    cases n with
    | zero =>
      rw [c0, pow_zero, norm_neg, mul_one]
      exact le_max_right _ _
    | succ n =>
      cases n with
      | zero =>
        rw [c1, pow_one, norm_one, one_mul]
        exact le_max_left _ _
      | succ n =>
        rw [c_succ_succ, norm_zero, zero_mul]
        exact r.property.1.trans (le_max_left _ _)
  · apply max_le
    · have h := discGaussTerm_le r (RestrictedCoefficients.ofPolynomial p) 1
      rwa [c1, pow_one, norm_one, one_mul] at h
    · have h := discGaussTerm_le r (RestrictedCoefficients.ofPolynomial p) 0
      rwa [c0, pow_zero, norm_neg, mul_one] at h

theorem discGaussNorm_X (r : UnitRadius) :
    discGaussNorm r (RestrictedCoefficients.ofPolynomial (Polynomial.X : Polynomial K)) = (r : ℝ) := by
  simpa [max_eq_left r.property.1] using discGaussNorm_T_sub_C r (0 : K)

variable [IsUltrametricDist K]

theorem discGaussNorm_add_le (r : UnitRadius) (f g : RestrictedCoefficients K) :
    discGaussNorm r (f + g) ≤ max (discGaussNorm r f) (discGaussNorm r g) := by
  apply ciSup_le
  intro n
  rw [ZeroAtInftyContinuousMap.add_apply]
  have ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.isNonarchimedean_norm
  refine (mul_le_mul_of_nonneg_right (ultra _ _) (pow_nonneg r.property.1 _)).trans ?_
  rcases le_total ‖f n‖ ‖g n‖ with h | h
  · rw [max_eq_right h]
    exact (discGaussTerm_le r g n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (discGaussTerm_le r f n).trans (le_max_left _ _)

theorem discGaussNorm_abs_sub_le (r : UnitRadius) (f g : RestrictedCoefficients K) :
    |discGaussNorm r f - discGaussNorm r g| ≤ ‖f - g‖ := by
  have hf := (discGaussNorm_add_le r (f - g) g).trans
    (max_le_add_of_nonneg (discGaussNorm_nonneg r _) (discGaussNorm_nonneg r _))
  have hg := (discGaussNorm_add_le r (g - f) f).trans
    (max_le_add_of_nonneg (discGaussNorm_nonneg r _) (discGaussNorm_nonneg r _))
  rw [sub_add_cancel] at hf hg
  have h1 := discGaussNorm_le r (f - g)
  have h2 := (discGaussNorm_le r (g - f)).trans_eq (norm_sub_rev g f)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_discGaussNorm_coefficients (r : UnitRadius) :
    Continuous (discGaussNorm (K := K) r) := by
  have h : LipschitzWith 1 (discGaussNorm (K := K) r) :=
    LipschitzWith.of_dist_le_mul (fun f g => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
      exact discGaussNorm_abs_sub_le r f g)
  exact h.continuous

/-- Multiplicativity for the completed restricted series, including radius zero. -/
theorem discGaussNorm_mul (r : UnitRadius) (f g : RestrictedCoefficients K) :
    discGaussNorm r (f.cauchyProduct g) = discGaussNorm r f * discGaussNorm r g := by
  by_cases hr : (r : ℝ) = 0
  · rw [discGaussNorm_radius_zero r hr, discGaussNorm_radius_zero r hr, discGaussNorm_radius_zero r hr]
    simp only [← RestrictedCoefficients.coeff_toPowerSeries]
    rw [RestrictedCoefficients.toPowerSeries_cauchyProduct, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, norm_mul]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    let u := fun n => RestrictedCoefficients.ofPolynomial (f.truncPolynomial n)
    let v := fun n => RestrictedCoefficients.ofPolynomial (g.truncPolynomial n)
    have hu : Tendsto u atTop (𝓝 f) := f.tendsto_polynomial_truncations
    have hv : Tendsto v atTop (𝓝 g) := g.tendsto_polynomial_truncations
    have hc := continuous_discGaussNorm_coefficients (K := K) r
    have heq (n : ℕ) :
        discGaussNorm r ((u n).cauchyProduct (v n)) = discGaussNorm r (u n) * discGaussNorm r (v n) := by
      simp only [u, v, RestrictedCoefficients.cauchyProduct_ofPolynomial, discGaussNorm_polynomial]
      exact Polynomial.gaussNorm_mul IsUltrametricDist.isNonarchimedean_norm hpos _ _
    exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp (RestrictedCoefficients.tendsto_cauchyProduct hu hv))
      (((hc.continuousAt.tendsto.comp hu).mul (hc.continuousAt.tendsto.comp hv)).congr (fun n => (heq n).symm))

/-- Continuity in the radius follows from the radius-independent truncation bound. -/
theorem continuous_discGaussNorm_radius (f : RestrictedCoefficients K) :
    Continuous (fun r : UnitRadius => discGaussNorm r f) := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hε' : 0 < ε / 3 := div_pos hε zero_lt_three
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
    Metric.mem_closure_iff.mp (RestrictedCoefficients.dense_polynomial_coefficients f) (ε / 3) hε'
  rw [dist_eq_norm] at hp
  let q := RestrictedCoefficients.ofPolynomial p
  obtain ⟨δ, hδ, hd⟩ :=
    Metric.continuousAt_iff.mp (continuous_discGaussNorm_polynomial_radius p).continuousAt (ε / 3) hε'
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  have hj : |discGaussNorm s q - discGaussNorm r q| < ε / 3 := by
    simpa only [Real.dist_eq] using hd hs
  have hleft := discGaussNorm_abs_sub_le s f q
  have hright := discGaussNorm_abs_sub_le r q f
  rw [norm_sub_rev q f] at hright
  rw [Real.dist_eq]
  change |discGaussNorm s f - discGaussNorm r f| < ε
  let x := discGaussNorm s f - discGaussNorm s q
  let y := discGaussNorm s q - discGaussNorm r q
  let z := discGaussNorm r q - discGaussNorm r f
  have eq : discGaussNorm s f - discGaussNorm r f = x + y + z := by
    dsimp [x, y, z]
    ring
  rw [eq]
  have hl : |x| ≤ ‖f - q‖ := hleft
  have hm : |y| < ε / 3 := hj
  have hr : |z| ≤ ‖f - q‖ := hright
  have hnorm : ‖f - q‖ < ε / 3 := hp
  exact ((abs_add_le (x + y) z).trans (add_le_add (abs_add_le x y) le_rfl)).trans_lt (by linarith)

end MathLibrary.NonarchimedeanGeometry.DiscPoints
