import MathLibrary.MathematicalGeophysicalModels.TwoLayerBetaThreshold
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MathLibrary.MathematicalGeophysicalModels

open scoped Matrix

/-- The two contributions to the normalized discriminant balance at the threshold. -/
theorem twoLayer_critical_centering (F β U s : ℝ) (hF : 0 < F)
    (hs : s = F * Real.sqrt 2) (hU : |U| = β / (2 * F)) :
    (2 * F - s) / (s + 2 * F) * U ^ 2 = ((β / s - β / (s + 2 * F)) / 2) ^ 2 := by
  have hspos : 0 < s := by rw [hs]; positivity
  set t : ℝ := s + 2 * F with ht
  have htpos : 0 < t := by rw [ht]; positivity
  have hsSq : s ^ 2 = 2 * F ^ 2 := by
    rw [hs, mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), mul_comm]
  have hUsq : U ^ 2 = β ^ 2 / (2 * F) ^ 2 := by
    have heq := congrArg (fun x : ℝ => x ^ 2) hU
    change |U| ^ 2 = (β / (2 * F)) ^ 2 at heq
    simpa only [sq_abs, div_pow] using heq
  have hproduct : (2 * F - s) * t * s ^ 2 = (2 * F) ^ 2 * F ^ 2 := by
    calc
      (2 * F - s) * t * s ^ 2 = s ^ 2 * (4 * F ^ 2 - s ^ 2) := by rw [ht]; ring
      _ = (2 * F) ^ 2 * F ^ 2 := by rw [hsSq]; ring
  have hdifference : (β / s - β / t) / 2 = β * F / (s * t) := by
    field_simp [hspos.ne', htpos.ne']
    rw [ht]
    ring
  rw [hUsq, hdifference, div_pow, mul_pow β]
  field_simp [hspos.ne', htpos.ne', hF.ne']
  linear_combination β ^ 2 * hproduct

/-- The normalized dispersion polynomial is a square at the critical shear and optimal
total wavenumber.

Math Workspace anchor: h-4f0d0c19a076aa0e
Math Workspace anchor: h-34b7bf16831d273d
-/
theorem twoLayer_critical_dispersion_square (F β U s mean : ℝ) (c : ℂ)
    (hF : 0 < F) (hs : s = F * Real.sqrt 2) (hU : |U| = β / (2 * F)) :
    let C := c - mean
    let Cstar : ℝ := -(β / s + β / (s + 2 * F)) / 2
    (C + β / (s : ℂ)) * (C + β / ((s : ℂ) + 2 * F)) +
      (2 * (F : ℂ) - s) / ((s : ℂ) + 2 * F) * (U : ℂ) ^ 2 = (C - Cstar) ^ 2 := by
  dsimp only
  have hcenter := congrArg (fun x : ℝ => (x : ℂ)) (twoLayer_critical_centering F β U s hF hs hU)
  push_cast at hcenter ⊢
  rw [hcenter]
  ring

/-- The phase-speed matrix after dividing the two normal-mode rows by their respective
potential-vorticity inversion factors. -/
noncomputable def twoLayerPhaseSpeedMatrix (F β U s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(-(β / s) : ℝ), ↑U;
    ↑(-((2 * F - s) / (s + 2 * F) * U) : ℝ), ↑(-(β / (s + 2 * F)) : ℝ)]

/-- The normalized phase-speed eigenvector equation represents the original two layers. -/
theorem twoLayer_mode_iff_phase_eigenvector (F β U s : ℝ) (C : ℂ)
    (v : Fin 2 → ℂ) (hF : 0 < F) (hs : 0 < s) :
    twoLayerModeEquations s F β U C v ↔ twoLayerPhaseSpeedMatrix F β U s *ᵥ v = C • v := by
  have ht : 0 < s + 2 * F := by positivity
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have ht' : (s : ℂ) + 2 * F ≠ 0 := by exact_mod_cast ht.ne'
  rw [twoLayerModeEquations_iff_rows, funext_iff, Fin.forall_fin_two]
  simp [twoLayerPhaseSpeedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro ⟨hp, hz⟩
    constructor
    · field_simp [hs']
      linear_combination -hp
    · field_simp [ht']
      linear_combination -hz
  · intro ⟨hp, hz⟩
    field_simp [hs'] at hp
    field_simp [ht'] at hz
    exact ⟨by linear_combination -hp, by linear_combination -hz⟩

/-- At the double root the phase-speed matrix has a nonzero square-zero shifted part.
Its upper-right entry is the layer half-shear.

Math Workspace anchor: h-34b7bf16831d273d
-/
theorem twoLayer_critical_phase_matrix (F β U s : ℝ) (hF : 0 < F) (hβ : 0 < β)
    (hs : s = F * Real.sqrt 2) (hU : |U| = β / (2 * F)) :
    let Cstar : ℝ := -(β / s + β / (s + 2 * F)) / 2
    let J := twoLayerPhaseSpeedMatrix F β U s - (Cstar : ℂ) • 1
    J ≠ 0 ∧ J * J = 0 ∧ J 0 1 = (U : ℂ) := by
  dsimp only
  let Cstar : ℝ := -(β / s + β / (s + 2 * F)) / 2
  let J := twoLayerPhaseSpeedMatrix F β U s - (Cstar : ℂ) • 1
  let a : ℝ := (β / s - β / (s + 2 * F)) / 2
  let b : ℝ := -((2 * F - s) / (s + 2 * F) * U)
  change J ≠ 0 ∧ J * J = 0 ∧ J 0 1 = (U : ℂ)
  have hblock : J = !![↑(-a : ℝ), (U : ℂ); ↑b, ↑a] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, twoLayerPhaseSpeedMatrix, Cstar, a, b] <;> ring
  have hUpos : 0 < |U| := by rw [hU]; positivity
  have hUne : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hUpos)
  have hentry : J 0 1 = (U : ℂ) := by simp [hblock]
  have hnil : (↑(a ^ 2 + U * b : ℝ) : ℂ) = 0 := by
    norm_cast
    dsimp only [a, b]
    rw [← twoLayer_critical_centering F β U s hF hs hU]
    ring
  refine ⟨fun h => hUne (by simpa [h] using hentry.symm), ?_, hentry⟩
  rw [hblock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    push_cast at hnil ⊢ <;>
    ring_nf at hnil ⊢ <;> exact hnil

/-- At critical shear the common real phase speed is the only speed of a nonzero mode. -/
theorem twoLayer_critical_phase_speed (F β U mean k ℓ : ℝ) (c : ℂ)
    (hF : 0 < F) (hk : 0 < k) (hs : k ^ 2 + ℓ ^ 2 = F * Real.sqrt 2)
    (hU : |U| = β / (2 * F)) :
    let s := k ^ 2 + ℓ ^ 2
    let Cstar : ℝ := -(β / s + β / (s + 2 * F)) / 2
    (∃ v : Fin 2 → ℂ, (v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0) ∧
      twoLayerModeEquations s F β U (c - mean) v) ↔ c = (↑(mean + Cstar : ℝ) : ℂ) := by
  dsimp only
  have hdisp := twoLayer_dispersion_iff F β U mean k ℓ hF hk c
  have hquad := twoLayer_critical_dispersion_square F β U (k ^ 2 + ℓ ^ 2) mean c hF hs hU
  dsimp only at hdisp hquad
  rw [hdisp, hquad, pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_iff_eq_add,
    Complex.ofReal_add, add_comm (mean : ℂ)]

/-- At the critical shear the exact linear time evolution has a term linear in time.
The initial amplitude concentrated in the second coordinate gives a first-coordinate
magnitude of k |U| |t|.

Math Workspace anchor: h-4f0d0c19a076aa0e
Math Workspace anchor: h-34b7bf16831d273d
-/
theorem twoLayer_critical_linear_modulation (F β U mean k ℓ : ℝ)
    (hF : 0 < F) (hβ : 0 < β) (hk : 0 < k) (hU : |U| = β / (2 * F))
    (hs : k ^ 2 + ℓ ^ 2 = F * Real.sqrt 2) :
    let s := k ^ 2 + ℓ ^ 2
    let Cstar : ℝ := -(β / s + β / (s + 2 * F)) / 2
    let H := twoLayerPhaseSpeedMatrix F β U s
    let J := H - (Cstar : ℂ) • 1
    let α := -(k : ℂ) * Complex.I
    let ω := α * (↑(mean + Cstar : ℝ) : ℂ)
    let evolution := fun (u : Fin 2 → ℂ) (t : ℝ) =>
      Complex.exp (ω * (t : ℂ)) • (u + (α * (t : ℂ)) • (J *ᵥ u))
    (∀ u : Fin 2 → ℂ, evolution u 0 = u ∧ ∀ (t : ℝ) (i : Fin 2),
      HasDerivAt (fun z : ℝ => evolution u z i)
        (α * ((((mean : ℂ) • 1 + H) *ᵥ evolution u t) i)) t) ∧
    (∃ u : Fin 2 → ℂ, J *ᵥ u ≠ 0 ∧ ∀ t : ℝ, ‖evolution u t 0‖ = k * |U| * |t|) := by
  dsimp only
  let s := k ^ 2 + ℓ ^ 2
  let Cstar : ℝ := -(β / s + β / (s + 2 * F)) / 2
  let H := twoLayerPhaseSpeedMatrix F β U s
  let J := H - (Cstar : ℂ) • 1
  let α := -(k : ℂ) * Complex.I
  let ω := α * (↑(mean + Cstar : ℝ) : ℂ)
  let evolution := fun (u : Fin 2 → ℂ) (t : ℝ) =>
    Complex.exp (ω * (t : ℂ)) • (u + (α * (t : ℂ)) • (J *ᵥ u))
  change (∀ u : Fin 2 → ℂ, evolution u 0 = u ∧ ∀ (t : ℝ) (i : Fin 2),
      HasDerivAt (fun z : ℝ => evolution u z i)
        (α * ((((mean : ℂ) • 1 + H) *ᵥ evolution u t) i)) t) ∧
    (∃ u : Fin 2 → ℂ, J *ᵥ u ≠ 0 ∧ ∀ t : ℝ, ‖evolution u t 0‖ = k * |U| * |t|)
  obtain ⟨_, hJ, hentry⟩ := twoLayer_critical_phase_matrix F β U s hF hβ hs hU
  change J * J = 0 at hJ
  change J 0 1 = (U : ℂ) at hentry
  have hH : H = (Cstar : ℂ) • 1 + J := by
    dsimp only [J]
    abel
  have applyFull (v : Fin 2 → ℂ) :
      ((mean : ℂ) • 1 + H) *ᵥ v = (↑(mean + Cstar : ℝ) : ℂ) • v + J *ᵥ v := by
    rw [hH, ← add_assoc, ← add_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Complex.ofReal_add]
  have timeDeriv (t : ℝ) : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  constructor
  · intro u
    refine ⟨by simp [evolution], fun t i => ?_⟩
    let g := J *ᵥ u
    have applyJ : J *ᵥ evolution u t = Complex.exp (ω * (t : ℂ)) • g := by
      dsimp only [evolution]
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJ,
        Matrix.zero_mulVec, smul_zero, add_zero]
    have rotating : HasDerivAt (fun z : ℝ => Complex.exp (ω * (z : ℂ)))
        (Complex.exp (ω * (t : ℂ)) * ω) t := by
      simpa only [mul_one] using ((timeDeriv t).const_mul ω).cexp
    have affine : HasDerivAt (fun z : ℝ => u i + (α * (z : ℂ)) * g i) (α * g i) t := by
      simpa only [mul_one] using (((timeDeriv t).const_mul α).mul_const (g i)).const_add (u i)
    rw [applyFull, applyJ]
    convert rotating.mul affine using 1
    simp only [evolution, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ω]
    ring
  · let u : Fin 2 → ℂ := ![0, 1]
    have hfirst : (J *ᵥ u) 0 = (U : ℂ) := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hentry
    have hUne : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (by rw [hU]; positivity))
    have hg : J *ᵥ u ≠ 0 := by
      intro h
      exact hUne (by simpa [h] using hfirst.symm)
    refine ⟨u, hg, fun t => ?_⟩
    have hunit : ‖Complex.exp (ω * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hreal : (ω * (t : ℂ)).re = 0 := by
        simp [ω, α, Complex.mul_re, Complex.mul_im]
      rw [hreal, Real.exp_zero]
    change ‖Complex.exp (ω * (t : ℂ)) * (u 0 + (α * (t : ℂ)) * (J *ᵥ u) 0)‖ = _
    rw [hfirst, show u 0 = 0 by rfl, zero_add, norm_mul, hunit, one_mul]
    simp [α, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    ring

/-- The threshold mode can have linear growth in time, while its real phase speed
gives zero exponential growth rate.

Math Workspace anchor: h-34b7bf16831d273d
-/
theorem twoLayer_critical_no_exponential_growth (F β U mean k ℓ : ℝ)
    (hF : 0 < F) (hk : 0 < k) (hs : k ^ 2 + ℓ ^ 2 = F * Real.sqrt 2)
    (hU : |U| = β / (2 * F)) :
    ¬ ∃ c : ℂ, twoLayerGrowingMode F β U mean k ℓ c := by
  rintro ⟨c, hi, hm⟩
  have hc := (twoLayer_critical_phase_speed F β U mean k ℓ c hF hk hs hU).mp hm
  rw [hc, Complex.ofReal_im] at hi
  exact (lt_irrefl 0) hi

end MathLibrary.MathematicalGeophysicalModels
