import MathLibrary.MathematicalGeophysicalModels.TopographicRossbyCosine
import Mathlib.Tactic.IntervalCases

namespace MathLibrary.MathematicalGeophysicalModels

/-- A nonzero along-flow wavenumber resonates at total squared wavenumber β/U. -/
theorem topographic_rossby_frequency_zero_iff (deformation β U k ℓ : ℝ)
    (hdeformation : 0 ≤ deformation) (hU : 0 < U) (hk : k ≠ 0) :
    topographicRossbyFrequency deformation β U k ℓ = 0 ↔ k ^ 2 + ℓ ^ 2 = β / U := by
  have hμ : 0 < topographicRossbyInversionFactor deformation k ℓ := by
    unfold topographicRossbyInversionFactor
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (sq_nonneg ℓ))
      hdeformation
  unfold topographicRossbyFrequency
  rw [mul_eq_zero, or_iff_right hk, sub_eq_zero, eq_comm, div_eq_iff hμ.ne',
    topographicRossbyBackgroundGradient, topographicRossbyInversionFactor, eq_div_iff hU.ne']
  constructor <;> intro h <;> linear_combination -h

/-- The radius-squared-five wavevectors for periods 2π in both directions. -/
def topographicRossbySquareLatticeModes : Finset (ℤ × ℤ) :=
  {(1, 2), (1, -2), (-1, 2), (-1, -2), (2, 1), (2, -1), (-2, 1), (-2, -1)}

/-- The radius-squared-five wavevectors with the along-flow period shortened to π. -/
def topographicRossbyShortLatticeModes : Finset (ℤ × ℤ) :=
  {(2, 1), (2, -1), (-2, 1), (-2, -1)}

/-- The two rectangular periodic domains in Exercise 17.4 admit eight and four potential
resonances. A mode in the list is forced exactly when its topographic coefficient is nonzero.

Math Workspace anchor: h-0c4c5704cba4f8fc
Math Workspace anchor: h-79132bec477d2e74
-/
theorem topographic_rossby_resonant_lattices (deformation : ℝ) (hdeformation : 0 ≤ deformation) :
    let resonance := fun k ℓ : ℤ =>
      k ≠ 0 ∧ topographicRossbyFrequency deformation 5 1 k ℓ = 0
    (∀ k ℓ : ℤ, resonance k ℓ ↔ (k, ℓ) ∈ topographicRossbySquareLatticeModes) ∧
    (∀ k ℓ : ℤ, Even k ∧ resonance k ℓ ↔ (k, ℓ) ∈ topographicRossbyShortLatticeModes) ∧
    topographicRossbySquareLatticeModes.card = 8 ∧ topographicRossbyShortLatticeModes.card = 4 ∧
    (∀ (k ℓ : ℤ) (h : ℂ), (k, ℓ) ∈ topographicRossbySquareLatticeModes →
      (Complex.I * (k : ℂ) * h / ↑(topographicRossbyInversionFactor deformation k ℓ) ≠ 0 ↔ h ≠ 0)) := by
  dsimp only
  have bound (a : ℤ) (ha : a ^ 2 ≤ 5) : -2 ≤ a ∧ a ≤ 2 := by
    have habs : |a| < 3 := by
      apply (sq_lt_sq₀ (abs_nonneg a) (by norm_num : (0 : ℤ) ≤ 3)).mp
      rw [sq_abs]
      exact ha.trans_lt (by norm_num)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
    omega
  have enumerate (k ℓ : ℤ) : k ^ 2 + ℓ ^ 2 = 5 ↔ (k, ℓ) ∈ topographicRossbySquareLatticeModes := by
    constructor
    · intro h
      obtain ⟨hklo, hkhi⟩ := bound k (by nlinarith only [h, sq_nonneg ℓ])
      obtain ⟨hllo, hlhi⟩ := bound ℓ (by nlinarith only [h, sq_nonneg k])
      interval_cases k <;> interval_cases ℓ <;> norm_num at h <;> decide
    · simp only [topographicRossbySquareLatticeModes, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  have full (k ℓ : ℤ) :
      (k ≠ 0 ∧ topographicRossbyFrequency deformation 5 1 k ℓ = 0) ↔
        (k, ℓ) ∈ topographicRossbySquareLatticeModes := by
    have hfreq (hk : k ≠ 0) :
        topographicRossbyFrequency deformation 5 1 k ℓ = 0 ↔ k ^ 2 + ℓ ^ 2 = 5 := by
      rw [topographic_rossby_frequency_zero_iff deformation 5 1 k ℓ hdeformation (by norm_num)
        (by exact_mod_cast hk), div_one]
      norm_cast
    constructor
    · rintro ⟨hk, hzero⟩
      exact (enumerate k ℓ).mp ((hfreq hk).mp hzero)
    · intro h
      have hk : k ≠ 0 := by
        simp only [topographicRossbySquareLatticeModes, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      exact ⟨hk, (hfreq hk).mpr ((enumerate k ℓ).mpr h)⟩
  have short : topographicRossbySquareLatticeModes.filter (fun p => Even p.1) =
      topographicRossbyShortLatticeModes := by decide
  refine ⟨full, ?_, by decide, by decide, ?_⟩
  · intro k ℓ
    rw [full k ℓ, ← short, Finset.mem_filter, and_comm]
  · intro k ℓ h hmem
    have hk := ((full k ℓ).mpr hmem).1
    have hk_real : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hk_complex : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hμ : 0 < topographicRossbyInversionFactor deformation k ℓ := by
      unfold topographicRossbyInversionFactor
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk_real) (sq_nonneg _)) hdeformation
    have hμ' := Complex.ofReal_ne_zero.mpr hμ.ne'
    constructor
    · intro hdrive hz
      exact hdrive (by simp [hz])
    · intro hh
      exact div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hk_complex) hh) hμ'

end MathLibrary.MathematicalGeophysicalModels
