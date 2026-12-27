import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.BidiscMonomials
import Mathlib.Topology.Algebra.Order.Field

/-!
# Weighted coefficient norms on the closed annulus

In the axis model the weights of T and U are r and |a|/r. At the two ends of
the radial interval, the unweighted coefficient norms on the corresponding
axes are recovered.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {a : K} [small : Fact (‖a‖ < 1)]

/-- The closed interval of admissible radial parameters. -/
abbrev Radius (a : K) := Set.Icc ‖a‖ (1 : ℝ)

/-- The axis coefficients of a quotient class. -/
noncomputable def normalCoefficients (x : AnnulusAlgebra a) : Coefficients K :=
  axisEquiv (a := a) small.out x

theorem norm_normalCoefficients (x : AnnulusAlgebra a) : ‖normalCoefficients x‖ = ‖x‖ := rfl

theorem normalCoefficients_vanish_mixed (x : AnnulusAlgebra a)
    (p : Index) (hi : 0 < p.1) (hj : 0 < p.2) : normalCoefficients x p = 0 :=
  (backward_eq_zero_iff _).mp (axisEquiv (a := a) small.out x).property p hi hj

/-- Multiplicative weights at the two coordinates of a radial parameter. -/
noncomputable def radialWeight (r : Radius a) (p : Index) : ℝ :=
  (r : ℝ) ^ p.1 * (‖a‖ / (r : ℝ)) ^ p.2

omit [IsUltrametricDist K] [CompleteSpace K] small in
theorem radialRadius_pos (h0 : a ≠ 0) (r : Radius a) : 0 < (r : ℝ) :=
  (norm_pos_iff.mpr h0).trans_le r.property.1

omit [IsUltrametricDist K] [CompleteSpace K] small in
theorem radialWeight_nonneg (r : Radius a) (p : Index) : 0 ≤ radialWeight r p :=
  have h : 0 ≤ (r : ℝ) := (norm_nonneg a).trans r.property.1
  mul_nonneg (pow_nonneg h _) (pow_nonneg (div_nonneg (norm_nonneg a) h) _)

omit [IsUltrametricDist K] [CompleteSpace K] small in
theorem radialWeight_pos (h0 : a ≠ 0) (r : Radius a) (p : Index) : 0 < radialWeight r p :=
  mul_pos (pow_pos (radialRadius_pos h0 r) _)
    (pow_pos (div_pos (norm_pos_iff.mpr h0) (radialRadius_pos h0 r)) _)

omit [IsUltrametricDist K] [CompleteSpace K] small in
theorem radialWeight_le_one (h0 : a ≠ 0) (r : Radius a) (p : Index) : radialWeight r p ≤ 1 := by
  have hp := radialRadius_pos h0 r
  have hdiv := (div_le_one hp).mpr r.property.1
  unfold radialWeight
  simpa only [one_mul] using
    mul_le_mul (pow_le_one₀ hp.le r.property.2) (pow_le_one₀ (div_nonneg (norm_nonneg a) hp.le) hdiv)
      (pow_nonneg (div_nonneg (norm_nonneg a) hp.le) _) zero_le_one

/-- The supremum of the weighted absolute values of the normal coefficients. -/
noncomputable def radialGauss (r : Radius a) (x : AnnulusAlgebra a) : ℝ :=
  ⨆ p : Index, ‖normalCoefficients x p‖ * radialWeight r p

theorem radialGauss_term_le_quotient (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a)
    (p : Index) : ‖normalCoefficients x p‖ * radialWeight r p ≤ ‖x‖ := by
  refine (mul_le_of_le_one_right (norm_nonneg _) (radialWeight_le_one h0 r p)).trans ?_
  exact (coeff_norm_le (normalCoefficients x) p).trans_eq (norm_normalCoefficients x)

theorem bddAbove_radialGauss_terms (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    BddAbove (Set.range (fun p : Index => ‖normalCoefficients x p‖ * radialWeight r p)) :=
  ⟨‖x‖, by rintro _ ⟨p, rfl⟩; exact radialGauss_term_le_quotient h0 r x p⟩

theorem radialGauss_term_le (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) (p : Index) :
    ‖normalCoefficients x p‖ * radialWeight r p ≤ radialGauss r x :=
  le_ciSup (bddAbove_radialGauss_terms h0 r x) p

theorem radialGauss_le_quotient (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    radialGauss r x ≤ ‖x‖ :=
  ciSup_le (radialGauss_term_le_quotient h0 r x)

theorem radialGauss_nonneg (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    0 ≤ radialGauss r x :=
  (mul_nonneg (norm_nonneg _) (radialWeight_nonneg r (0, 0))).trans
    (radialGauss_term_le h0 r x (0, 0))

@[simp] theorem radialGauss_zero (r : Radius a) : radialGauss r (0 : AnnulusAlgebra a) = 0 := by
  simp [radialGauss, normalCoefficients]

theorem radialGauss_eq_zero_iff (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    radialGauss r x = 0 ↔ x = 0 := by
  constructor
  · intro hz
    have coefficients_zero : normalCoefficients x = 0 := by
      ext p
      have weighted := radialGauss_term_le h0 r x p
      rw [hz] at weighted
      have h := nonpos_of_mul_nonpos_left weighted (radialWeight_pos h0 r p)
      simpa only [norm_le_zero_iff, ZeroAtInftyContinuousMap.zero_apply] using h
    have hx : ‖x‖ = 0 := by rw [← norm_normalCoefficients, coefficients_zero, norm_zero]
    exact norm_eq_zero.mp hx
  · rintro rfl
    exact radialGauss_zero r

theorem radialGauss_add_le (h0 : a ≠ 0) (r : Radius a) (x y : AnnulusAlgebra a) :
    radialGauss r (x + y) ≤ max (radialGauss r x) (radialGauss r y) := by
  apply ciSup_le
  intro p
  have hcoeff : normalCoefficients (x + y) p = normalCoefficients x p + normalCoefficients y p := by
    simp [normalCoefficients]
  rw [hcoeff]
  have ultra : ∀ c d : K, ‖c + d‖ ≤ max ‖c‖ ‖d‖ := IsUltrametricDist.isNonarchimedean_norm
  refine (mul_le_mul_of_nonneg_right (ultra _ _) (radialWeight_nonneg r p)).trans ?_
  rcases le_total ‖normalCoefficients x p‖ ‖normalCoefficients y p‖ with h | h
  · rw [max_eq_right h]
    exact (radialGauss_term_le h0 r y p).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (radialGauss_term_le h0 r x p).trans (le_max_left _ _)

theorem radialGauss_neg (r : Radius a) (x : AnnulusAlgebra a) :
    radialGauss r (-x) = radialGauss r x := by
  simp [radialGauss, normalCoefficients]

theorem radialGauss_abs_sub_le (h0 : a ≠ 0) (r : Radius a) (x y : AnnulusAlgebra a) :
    |radialGauss r x - radialGauss r y| ≤ ‖x - y‖ := by
  have hxy := radialGauss_add_le h0 r (x - y) y
  have hyx := radialGauss_add_le h0 r (y - x) x
  rw [sub_add_cancel] at hxy hyx
  have hxy' := hxy.trans (max_le_add_of_nonneg (radialGauss_nonneg h0 r _) (radialGauss_nonneg h0 r _))
  have hyx' := hyx.trans (max_le_add_of_nonneg (radialGauss_nonneg h0 r _) (radialGauss_nonneg h0 r _))
  have hx := (radialGauss_le_quotient h0 r (x - y))
  have hy := (radialGauss_le_quotient h0 r (y - x)).trans_eq (norm_sub_rev y x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two endpoint radial parameters. -/
def innerRadius (a : K) [Fact (‖a‖ < 1)] : Radius a := ⟨‖a‖, le_rfl, (Fact.out : ‖a‖ < 1).le⟩
def outerRadius (a : K) [Fact (‖a‖ < 1)] : Radius a := ⟨1, (Fact.out : ‖a‖ < 1).le, le_rfl⟩

theorem norm_eq_max_radialGauss (h0 : a ≠ 0) (x : AnnulusAlgebra a) :
    ‖x‖ = max (radialGauss (innerRadius a) x) (radialGauss (outerRadius a) x) := by
  apply le_antisymm
  · rw [← norm_normalCoefficients x, norm_eq_coefficient_sup]
    apply ciSup_le
    intro p
    by_cases hj : p.2 = 0
    · have weight : radialWeight (outerRadius a) p = 1 := by simp [radialWeight, outerRadius, hj]
      have term := radialGauss_term_le h0 (outerRadius a) x p
      rw [weight, mul_one] at term
      exact term.trans (le_max_right _ _)
    · by_cases hi : p.1 = 0
      · have weight : radialWeight (innerRadius a) p = 1 := by
          simp [radialWeight, innerRadius, hi, norm_ne_zero_iff.mpr h0]
        have term := radialGauss_term_le h0 (innerRadius a) x p
        rw [weight, mul_one] at term
        exact term.trans (le_max_left _ _)
      · rw [normalCoefficients_vanish_mixed x p (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj), norm_zero]
        exact (radialGauss_nonneg h0 _ _).trans (le_max_left _ _)
  · exact max_le (radialGauss_le_quotient h0 (innerRadius a) x)
      (radialGauss_le_quotient h0 (outerRadius a) x)

theorem radialGauss_axis_monomial (h0 : a ≠ 0) (r : Radius a) (p : Index) (c : K)
    (hp : p.1 = 0 ∨ p.2 = 0) :
    radialGauss r (classOf a (ofFiniteSupport (Finsupp.single p c))) = ‖c‖ * radialWeight r p := by
  let f : Coefficients K := ofFiniteSupport (Finsupp.single p c)
  have fixed : backwardShift f = 0 := by
    apply (backward_eq_zero_iff _).mpr
    intro q hi hj
    have neq : p ≠ q := by
      intro eq
      subst q
      exact hp.elim (fun h => (Nat.ne_of_gt hi) h) (fun h => (Nat.ne_of_gt hj) h)
    change Finsupp.single p c q = 0
    rw [Finsupp.single_apply, if_neg neq]
  have hnorm : normalCoefficients (classOf a f) = f :=
    (axisEquiv_classOf small.out f).trans (projection_fixed_on_axes a small.out f fixed)
  change (⨆ q : Index, ‖normalCoefficients (classOf a f) q‖ * radialWeight r q) = _
  apply le_antisymm
  · apply ciSup_le
    intro q
    rw [hnorm]
    change ‖Finsupp.single p c q‖ * radialWeight r q ≤ _
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst q
      exact le_rfl
    · rw [norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (radialWeight_nonneg r _)
  · have h := radialGauss_term_le h0 r (classOf a f) p
    rw [hnorm] at h
    simpa [f] using h

theorem radialGauss_T (h0 : a ≠ 0) (r : Radius a) : radialGauss r (annulusT a) = (r : ℝ) := by
  change radialGauss r (classOf a (ofFiniteSupport (Finsupp.single (1, 0) 1))) = _
  rw [radialGauss_axis_monomial h0 r _ _ (Or.inr rfl)]
  simp [radialWeight]

theorem radialGauss_U (h0 : a ≠ 0) (r : Radius a) :
    radialGauss r (annulusU a) = ‖a‖ / (r : ℝ) := by
  change radialGauss r (classOf a (ofFiniteSupport (Finsupp.single (0, 1) 1))) = _
  rw [radialGauss_axis_monomial h0 r _ _ (Or.inl rfl)]
  simp [radialWeight]

theorem radialGauss_scalar (h0 : a ≠ 0) (r : Radius a) (c : K) :
    radialGauss r (algebraMap K (AnnulusAlgebra a) c) = ‖c‖ := by
  rw [← classOf_constant a c]
  change radialGauss r (classOf a (ofFiniteSupport (Finsupp.single (0, 0) c))) = _
  rw [radialGauss_axis_monomial h0 r _ _ (Or.inl rfl)]
  simp [radialWeight]

end MathLibrary.NonarchimedeanGeometry.Annulus
