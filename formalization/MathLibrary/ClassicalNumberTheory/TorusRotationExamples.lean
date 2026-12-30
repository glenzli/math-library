import MathLibrary.ClassicalNumberTheory.TorusRotations
import Mathlib.Data.Fin.VecNotation

/-! # Two-dimensional examples of Weyl's criterion -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset Real UnitAddTorus
open scoped BigOperators Topology

noncomputable section

unseal Nat.sqrt.iter in
private theorem irrational_sqrt_three : Irrational (√3) := by
  exact irrational_sqrt_natCast_iff.mpr (by decide : ¬IsSquare (3 : ℕ))

unseal Nat.sqrt.iter in
private theorem irrational_sqrt_six : Irrational (√6) := by
  exact irrational_sqrt_natCast_iff.mpr (by decide : ¬IsSquare (6 : ℕ))

/-- An integer relation between the two square roots has both frequency coefficients zero.
Math Workspace anchor: h-6429dc3ce608c91c -/
theorem sqrtTwoSqrtThree_integer_relation {k l m : ℤ}
    (h : (k : ℝ) * √2 + (l : ℝ) * √3 = (m : ℝ)) : k = 0 ∧ l = 0 := by
  by_cases hk : k = 0
  · refine ⟨hk, ?_⟩
    by_contra hl
    exact (irrational_sqrt_three.intCast_mul hl).ne_int m (by simpa [hk] using h)
  by_cases hl : l = 0
  · exact ((irrational_sqrt_two.intCast_mul hk).ne_int m (by simpa [hl] using h)).elim
  have h₂ := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₃ := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h₆ : √2 * √3 = √6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs : (m : ℝ) ^ 2 - 2 * (k : ℝ) ^ 2 - 3 * (l : ℝ) ^ 2 =
      2 * (k : ℝ) * (l : ℝ) * √6 := by
    rw [← h]
    calc
      _ = (k : ℝ) ^ 2 * (√2) ^ 2 + (l : ℝ) ^ 2 * (√3) ^ 2 +
          2 * (k : ℝ) * (l : ℝ) * (√2 * √3) - 2 * (k : ℝ) ^ 2 - 3 * (l : ℝ) ^ 2 := by ring
      _ = _ := by rw [h₂, h₃, h₆]; ring
  let r : ℚ := ((m : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 - 3 * (l : ℚ) ^ 2) / (2 * (k : ℚ) * (l : ℚ))
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hr : (r : ℝ) = √6 := by
    dsimp only [r]
    push_cast
    exact (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hk') hl')).mpr
      (hs.trans (by ring))
  exact (irrational_sqrt_six.ne_rat r hr.symm).elim

/-- Exercise 11.2. The square-root rotation is uniformly distributed in the two-dimensional torus.
Math Workspace anchor: h-6429dc3ce608c91c -/
theorem sqrtTwoSqrtThree_rotation_uniform :
    TorusUniformlyDistributed (linearTorusRotation (![√2, √3] : Fin 2 → ℝ) 0) := by
  refine (linearTorusRotation_uniform_iff _ _).mpr fun k hk => ?_
  rintro ⟨m, hm⟩
  have h := sqrtTwoSqrtThree_integer_relation
    (by simpa [torusDot, Fin.sum_univ_two] using hm)
  apply hk
  funext i
  fin_cases i
  · exact h.1
  · exact h.2

private def relatedTorusStep (a : ℝ) : Fin 2 → ℝ := ![a, 2 * a + 1 / 3]

/-- The orbit in Exercise 11.3, with steps alpha and twice alpha plus one third.
Math Workspace anchor: h-4b357aa46a3bded9 -/
def relatedTorusRotation (a : ℝ) : ℕ → UnitAddTorus (Fin 2) :=
  linearTorusRotation (relatedTorusStep a) 0

private theorem first_mode_dot (a : ℝ) :
    torusDot (![2, -1] : Fin 2 → ℤ) (relatedTorusStep a) = -(1 / 3 : ℝ) := by
  simp [torusDot, relatedTorusStep, Fin.sum_univ_two]

private theorem cancellationRoot_ne_one : weylExp (-(1 / 3 : ℝ)) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := (weylExp_eq_one_iff _).mp h
  have hx : (3 : ℤ) * m = -1 := by
    exact_mod_cast (show (3 : ℝ) * (m : ℝ) = -1 by rw [← hm]; norm_num)
  omega

/-- Exercise 11.3. Both coordinates of the irrational rotation have uniform marginal laws.
Math Workspace anchor: h-4b357aa46a3bded9 -/
theorem relatedTorusRotation_marginals_uniform {a : ℝ} (ha : Irrational a) (i : Fin 2) :
    TorusUniformlyDistributed (d := Unit) (fun n _ => relatedTorusRotation a n i) := by
  have hi : Irrational (relatedTorusStep a i) := by
    fin_cases i
    · simpa [relatedTorusStep] using ha
    · simpa [relatedTorusStep] using (ha.intCast_mul (m := 2) (by decide)).add_ratCast (1 / 3)
  exact irrational_circleRotation_uniform hi 0

/-- At frequency (2, −1), the monomial has phase −n/3.
Math Workspace anchor: h-4b357aa46a3bded9 -/
theorem relatedTorusRotation_first_mode (a : ℝ) (n : ℕ) :
    mFourier (![2, -1] : Fin 2 → ℤ) (relatedTorusRotation a n) = weylExp (-(n : ℝ) / 3) := by
  rw [relatedTorusRotation, linearTorusRotation_fourier, first_mode_dot]
  congr 1
  simp [torusDot]
  ring

/-- Every block of three consecutive values of the first mode sums to zero.
Math Workspace anchor: h-4b357aa46a3bded9 -/
theorem relatedTorusRotation_first_mode_block (a : ℝ) (n : ℕ) :
    (∑ j ∈ range 3, mFourier (![2, -1] : Fin 2 → ℤ) (relatedTorusRotation a (n + j))) = 0 := by
  let z := weylExp (-(1 / 3 : ℝ))
  have hz : z ≠ 1 := cancellationRoot_ne_one
  have hc : z ^ 3 = 1 := by
    calc
      _ = weylExp (((3 : ℕ) : ℝ) * -(1 / 3 : ℝ)) := (weylExp_nat_mul 3 _).symm
      _ = weylExp ((-1 : ℤ) : ℝ) := congrArg weylExp (by norm_num)
      _ = 1 := weylExp_intCast (-1)
  have ht (j : ℕ) :
      mFourier (![2, -1] : Fin 2 → ℤ) (relatedTorusRotation a (n + j)) =
        weylExp (-(n : ℝ) / 3) * z ^ j := by
    rw [relatedTorusRotation_first_mode]
    have hphase : -((n + j : ℕ) : ℝ) / 3 = -(n : ℝ) / 3 + (j : ℝ) * -(1 / 3 : ℝ) := by
      push_cast
      ring
    rw [hphase, weylExp_add, weylExp_nat_mul]
  simp_rw [ht]
  rw [← mul_sum, geom_sum_eq hz, hc, sub_self, zero_div, mul_zero]

/-- The first mode passes the Weyl test.
Math Workspace anchor: h-4b357aa46a3bded9 -/
theorem relatedTorusRotation_first_mean_tendsto (a : ℝ) :
    Tendsto (torusFourierMean (relatedTorusRotation a) (![2, -1] : Fin 2 → ℤ)) atTop (𝓝 0) := by
  refine linearTorusRotation_mean_tendsto (relatedTorusStep a) 0 (![2, -1] : Fin 2 → ℤ) ?_
  rw [first_mode_dot]
  exact cancellationRoot_ne_one

/-- At the triple frequency (6, −3), every monomial value is one.
Math Workspace anchor: h-4b357aa46a3bded9 -/
theorem relatedTorusRotation_triple_mode (a : ℝ) (n : ℕ) :
    mFourier (![6, -3] : Fin 2 → ℤ) (relatedTorusRotation a n) = 1 := by
  rw [relatedTorusRotation, linearTorusRotation_fourier]
  have hphase : (n : ℝ) * torusDot (![6, -3] : Fin 2 → ℤ) (relatedTorusStep a) +
      torusDot (![6, -3] : Fin 2 → ℤ) 0 = ((-(n : ℤ)) : ℝ) := by
    simp [torusDot, relatedTorusStep, Fin.sum_univ_two]
    ring
  exact (congrArg weylExp hphase).trans (by
    simpa only [Int.cast_neg] using weylExp_intCast (-(n : ℤ)))

/-- The triple mode has mean one on every nonempty sample.
Math Workspace anchor: h-4b357aa46a3bded9 -/
theorem relatedTorusRotation_triple_mean (a : ℝ) {N : ℕ} (hN : 0 < N) :
    torusFourierMean (relatedTorusRotation a) (![6, -3] : Fin 2 → ℤ) N = 1 := by
  have hc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [torusFourierMean, relatedTorusRotation_triple_mode, nsmul_eq_mul, hc]

/-- Exercise 11.3. The joint law is not uniform, as witnessed by the triple frequency.
Math Workspace anchor: h-4b357aa46a3bded9 -/
theorem relatedTorusRotation_not_uniform (a : ℝ) :
    ¬TorusUniformlyDistributed (relatedTorusRotation a) := by
  intro h
  let k : Fin 2 → ℤ := ![6, -3]
  have hk : k ≠ 0 := by
    intro he
    have h0 := congrFun he (0 : Fin 2)
    change (6 : ℤ) = 0 at h0
    norm_num at h0
  have h₀ := (torus_weyl_criterion _).mp h k hk
  have h₁ : Tendsto (torusFourierMean (relatedTorusRotation a) k) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hN =>
      (relatedTorusRotation_triple_mean a hN).symm)
  exact one_ne_zero (tendsto_nhds_unique h₁ h₀)

end

end MathLibrary.ClassicalNumberTheory
