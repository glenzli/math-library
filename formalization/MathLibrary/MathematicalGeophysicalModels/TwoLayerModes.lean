import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Normal modes of the equal-depth two-layer quasigeostrophic model

The two coordinates of an amplitude vector are the barotropic and baroclinic
amplitudes. The original layer amplitudes are their sum and difference.
-/

namespace MathLibrary.MathematicalGeophysicalModels

/-- The two layer equations for a normal mode of relative phase speed `C`.
The common nonzero Fourier factor `i k` has been canceled. -/
def twoLayerModeEquations (s F β U C : ℂ) (v : Fin 2 → ℂ) : Prop :=
  let φ₁ := v 0 + v 1
  let φ₂ := v 0 - v 1
  let r₁ := -(s + F) * φ₁ + F * φ₂
  let r₂ := -(s + F) * φ₂ + F * φ₁
  (U - C) * r₁ + (β + 2 * F * U) * φ₁ = 0 ∧
    (-U - C) * r₂ + (β - 2 * F * U) * φ₂ = 0

/-- Taking the half-sum and half-difference of the layer equations gives the two modal rows. -/
theorem twoLayerModeEquations_iff_rows (s F β U C : ℂ) (v : Fin 2 → ℂ) :
    twoLayerModeEquations s F β U C v ↔
      (s * C + β) * v 0 + (-s * U) * v 1 = 0 ∧
        ((2 * F - s) * U) * v 0 + ((s + 2 * F) * C + β) * v 1 = 0 := by
  dsimp only [twoLayerModeEquations]
  constructor
  · rintro ⟨hupper, hlower⟩
    constructor
    · linear_combination (hupper + hlower) / 2
    · linear_combination (hupper - hlower) / 2
  · rintro ⟨hbarotropic, hbaroclinic⟩
    constructor
    · linear_combination hbarotropic + hbaroclinic
    · linear_combination hbarotropic - hbaroclinic

/-- With equal layer speeds, each channel separately requires its phase speed whenever its
amplitude is nonzero.

Math Workspace anchor: h-31ccb890c738d35b
-/
theorem twoLayer_zero_shear_modes_iff (F β mean k ℓ : ℝ) (hF : 0 < F) (hk : 0 < k)
    (c : ℂ) (v : Fin 2 → ℂ) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    twoLayerModeEquations s F β 0 (c - mean) v ↔
      (c = ((mean - β / s : ℝ) : ℂ) ∨ v 0 = 0) ∧
        (c = ((mean - β / (s + 2 * F) : ℝ) : ℂ) ∨ v 1 = 0) := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2 with hs_def
  have hs : 0 < s := by
    rw [hs_def]
    exact add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg ℓ)
  have ht : 0 < s + 2 * F := add_pos hs (mul_pos (by norm_num) hF)
  have channel (d : ℝ) (hd : 0 < d) :
      (d : ℂ) * (c - mean) + β = 0 ↔ c = ((mean - β / d : ℝ) : ℂ) := by
    have hd₀ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    rw [Complex.ofReal_sub, Complex.ofReal_div]
    constructor
    · intro h
      field_simp [hd₀]
      linear_combination h
    · rintro rfl
      field_simp [hd₀]
      ring
  rw [twoLayerModeEquations_iff_rows]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_eq_zero]
  have hcast : ((s + 2 * F : ℝ) : ℂ) = (s : ℂ) + 2 * F := by
    push_cast
    rfl
  rw [← hcast, channel s hs, channel (s + 2 * F) ht]

/-- Exercise 15.2. Both channel frequencies, their strictly ordered westward speeds relative
to the mean flow, and the resulting zero growth rate of every nonzero mode.

Math Workspace anchor: h-11b328d4aacea193
Math Workspace anchor: h-31ccb890c738d35b
-/
theorem twoLayer_equal_speeds_frequencies (F β mean k ℓ : ℝ)
    (hF : 0 < F) (hβ : 0 < β) (hk : 0 < k) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    (∀ c : ℂ, twoLayerModeEquations s F β 0 (c - mean) ![1, 0] ↔
      (k : ℂ) * c = ((k * (mean - β / s) : ℝ) : ℂ)) ∧
    (∀ c : ℂ, twoLayerModeEquations s F β 0 (c - mean) ![0, 1] ↔
      (k : ℂ) * c = ((k * (mean - β / (s + 2 * F)) : ℝ) : ℂ)) ∧
    0 < β / (s + 2 * F) ∧ β / (s + 2 * F) < β / s ∧
    ∀ (c : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      twoLayerModeEquations s F β 0 (c - mean) v → k * c.im = 0 := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2 with hs_def
  have hs : 0 < s := by
    rw [hs_def]
    exact add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg ℓ)
  have hst : s < s + 2 * F := lt_add_of_pos_right _ (mul_pos (by norm_num) hF)
  have hk₀ : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have frequency (c : ℂ) (phase : ℝ) :
      c = (phase : ℂ) ↔ (k : ℂ) * c = ((k * phase : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, mul_right_inj' hk₀]
  have hmode (c : ℂ) (v : Fin 2 → ℂ) :
      twoLayerModeEquations s F β 0 (c - mean) v ↔
        (c = ((mean - β / s : ℝ) : ℂ) ∨ v 0 = 0) ∧
          (c = ((mean - β / (s + 2 * F) : ℝ) : ℂ) ∨ v 1 = 0) :=
    twoLayer_zero_shear_modes_iff F β mean k ℓ hF hk c v
  refine ⟨?_, ?_, div_pos hβ (hs.trans hst), div_lt_div_of_pos_left hβ hs hst, ?_⟩
  · intro c
    rw [hmode]
    simpa using frequency c (mean - β / s)
  · intro c
    rw [hmode]
    simpa using frequency c (mean - β / (s + 2 * F))
  · intro c v hv hm
    have h := (hmode c v).mp hm
    rcases h with ⟨hbarotropic | hp, hbaroclinic | hz⟩
    · rw [hbarotropic, Complex.ofReal_im, mul_zero]
    · rw [hbarotropic, Complex.ofReal_im, mul_zero]
    · rw [hbaroclinic, Complex.ofReal_im, mul_zero]
    · exact (hv (funext (Fin.forall_fin_two.mpr ⟨hp, hz⟩))).elim

end MathLibrary.MathematicalGeophysicalModels
