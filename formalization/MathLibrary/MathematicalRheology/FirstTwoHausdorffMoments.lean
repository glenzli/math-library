import MathLibrary.MathematicalRheology.HankelPositivity
import Mathlib.Data.Real.StarOrdered
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first two Hausdorff moments on the unit interval -/

namespace MathLibrary.MathematicalRheology

open Matrix MeasureTheory Set
open scoped ENNReal

/-- The actual `D = 2` Hankel block for zeroth moment one and moments `m,s`.

Math Workspace anchor: h-60babb287f4004bb
-/
def twoMomentHankel (m s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, m; m, s]

/-- The actual `D = 2` interval localizing block for the weight `x(1-x)`.

Math Workspace anchor: h-60babb287f4004bb
-/
def twoMomentLocalizing (m s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![m - s]

/-- The two displayed blocks are exactly the Hankel and shifted-difference
blocks in (41.3) for the three specified moments.

Math Workspace anchor: h-60babb287f4004bb
-/
theorem first_two_moment_blocks (m s : ℝ) :
    let moments : ℕ → ℝ := fun k => match k with
      | 0 => 1
      | 1 => m
      | _ => s
    sampledHankel 2 moments = twoMomentHankel m s ∧
      sampledHankel 1 (fun j => moments (j + 1) - moments (j + 2)) = twoMomentLocalizing m s := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sampledHankel, twoMomentHankel]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [sampledHankel, twoMomentLocalizing]

private theorem two_moment_hankel_iff (m s : ℝ) :
    (twoMomentHankel m s).PosSemidef ↔ m ^ 2 ≤ s := by
  have hForm (v : Fin 2 → ℝ) :
      star v ⬝ᵥ (twoMomentHankel m s *ᵥ v) =
        (v 0 + m * v 1) ^ 2 + (s - m ^ 2) * (v 1) ^ 2 := by
    simp [twoMomentHankel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  constructor
  · intro h
    have hProbe := h.dotProduct_mulVec_nonneg ![-m, 1]
    rw [hForm] at hProbe
    exact sub_nonneg.mp (by simpa using hProbe)
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · change (twoMomentHankel m s)ᴴ = twoMomentHankel m s
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoMomentHankel]
    · rw [hForm]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

private theorem two_moment_localizing_iff (m s : ℝ) :
    (twoMomentLocalizing m s).PosSemidef ↔ s ≤ m := by
  have hDiag : twoMomentLocalizing m s = diagonal (fun _ : Fin 1 => m - s) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [twoMomentLocalizing]
  rw [hDiag, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h => sub_nonneg.mp (h 0), fun h _ => sub_nonneg.mpr h⟩

private theorem unit_bounds_from_two_moments {m s : ℝ} (h₁ : m ^ 2 ≤ s) (h₂ : s ≤ m) :
    0 ≤ m ∧ m ≤ 1 := by
  refine ⟨(sq_nonneg m).trans (h₁.trans h₂), ?_⟩
  by_contra! h
  nlinarith [mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)]

/-- Both genuine semidefinite tests are equivalent to the four displayed
bounds on the normalized first and second moments.

Math Workspace anchor: h-60babb287f4004bb
-/
theorem first_two_moment_psd_iff (m s : ℝ) :
    (twoMomentHankel m s).PosSemidef ∧ (twoMomentLocalizing m s).PosSemidef ↔
      0 ≤ m ∧ m ≤ 1 ∧ m ^ 2 ≤ s ∧ s ≤ m := by
  rw [two_moment_hankel_iff, two_moment_localizing_iff]
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => h.2.2⟩
  obtain ⟨hm₀, hm₁⟩ := unit_bounds_from_two_moments h₁ h₂
  exact ⟨hm₀, hm₁, h₁, h₂⟩

private noncomputable def unitIntervalMixture (a b : unitInterval) (p : ℝ) : Measure unitInterval :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

private theorem unit_interval_mixture_mass (a b : unitInterval) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) : unitIntervalMixture a b p univ = 1 := by
  simp only [unitIntervalMixture, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp') hp, sub_add_cancel, ENNReal.ofReal_one]

private theorem unit_interval_mixture_integral (a b : unitInterval) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (f : unitInterval → ℝ) :
    ∫ x, f x ∂(unitIntervalMixture a b p) = (1 - p) * f a + p * f b := by
  have ha : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  have hb : Integrable f (Measure.dirac b) := integrable_dirac (by simp)
  rw [unitIntervalMixture, integral_add_measure (ha.smul_measure ENNReal.ofReal_ne_top)
    (hb.smul_measure ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp'), ENNReal.toReal_ofReal hp, smul_eq_mul]

/-- The bounds are necessary for any Borel probability measure on `[0,1]`
and sufficient by an explicit measure supported at at most two points.

Math Workspace anchor: h-60babb287f4004bb
-/
theorem first_two_hausdorff_moments_iff (m s : ℝ) :
    (∃ μ : Measure unitInterval, μ univ = 1 ∧
      (∫ x : unitInterval, (x : ℝ) ∂μ) = m ∧ (∫ x : unitInterval, (x : ℝ) ^ 2 ∂μ) = s) ↔
      0 ≤ m ∧ m ≤ 1 ∧ m ^ 2 ≤ s ∧ s ≤ m := by
  constructor
  · rintro ⟨μ, hMass, hm, hs⟩
    letI : IsProbabilityMeasure μ := ⟨hMass⟩
    have hx : Integrable (fun x : unitInterval => (x : ℝ)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg x.2.1]
        exact x.2.2)
    have hxs : Integrable (fun x : unitInterval => (x : ℝ) ^ 2) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa using pow_le_pow_left₀ x.2.1 x.2.2 2)
    have hUpper : s ≤ m := by
      rw [← hs, ← hm]
      exact integral_mono hxs hx fun x => by
        nlinarith [mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)]
    have hVariance : (∫ x : unitInterval, ((x : ℝ) - m) ^ 2 ∂μ) = s - m ^ 2 := by
      have hExpand : (fun x : unitInterval => ((x : ℝ) - m) ^ 2) =
          (fun x : unitInterval => (x : ℝ) ^ 2 - (2 * m) * (x : ℝ) + m ^ 2) := by
        funext x
        ring
      have hWeighted : Integrable (fun x : unitInterval => (2 * m) * (x : ℝ)) μ :=
        hx.const_mul (2 * m)
      calc
        _ = (∫ x : unitInterval, (x : ℝ) ^ 2 - (2 * m) * (x : ℝ) ∂μ) +
              ∫ _ : unitInterval, m ^ 2 ∂μ := by
          rw [hExpand]
          exact integral_add (hxs.sub hWeighted) (integrable_const _)
        _ = _ := by
          rw [integral_sub hxs hWeighted, integral_const_mul, hm, hs, integral_const, probReal_univ, one_smul]
          ring
    have hLower : m ^ 2 ≤ s := by
      have hNonneg : 0 ≤ ∫ x : unitInterval, ((x : ℝ) - m) ^ 2 ∂μ :=
        integral_nonneg fun x => sq_nonneg _
      rwa [hVariance, sub_nonneg] at hNonneg
    obtain ⟨hm₀, hm₁⟩ := unit_bounds_from_two_moments hLower hUpper
    exact ⟨hm₀, hm₁, hLower, hUpper⟩
  · rintro ⟨hm₀, _, hLower, hUpper⟩
    rcases eq_or_lt_of_le hm₀ with hZero | hPos
    · subst m
      have hZeroS : s = 0 := by linarith
      subst s
      exact ⟨Measure.dirac (0 : unitInterval), by simp, by simp, by simp⟩
    · have hS : 0 < s := (sq_pos_of_pos hPos).trans_le hLower
      let p := m ^ 2 / s
      let b : unitInterval := ⟨s / m, div_nonneg hS.le hPos.le, (div_le_iff₀ hPos).mpr (by simpa using hUpper)⟩
      have hp : 0 ≤ p := div_nonneg (sq_nonneg _) hS.le
      have hp' : p ≤ 1 := (div_le_iff₀ hS).mpr (by simpa using hLower)
      refine ⟨unitIntervalMixture 0 b p, unit_interval_mixture_mass 0 b hp hp', ?_, ?_⟩
      · rw [unit_interval_mixture_integral 0 b hp hp']
        change (1 - p) * 0 + p * (s / m) = m
        norm_num [p]
        field_simp [hS.ne', hPos.ne']
      · rw [unit_interval_mixture_integral 0 b hp hp']
        change (1 - p) * (0 : ℝ) ^ 2 + p * (s / m) ^ 2 = s
        norm_num [p]
        field_simp [hS.ne', hPos.ne']

end MathLibrary.MathematicalRheology
