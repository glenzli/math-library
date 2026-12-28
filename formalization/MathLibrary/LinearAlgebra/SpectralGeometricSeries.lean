import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Filter Matrix Set
open scoped ENNReal NNReal Matrix.Norms.Operator Topology

/-- The Gelfand formula gives exactly the spectral threshold for geometric summability
and decay of powers. When it holds, the sum supplies the actual two-sided inverse.
Math Workspace anchor: h-12bb5eed180da204 -/
theorem geometric_series_spectral_criterion {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [Nontrivial B] [NormOneClass B] (a : B) :
    (spectralRadius ℂ a < 1 ↔ Tendsto (fun k : ℕ => a ^ k) atTop (𝓝 0)) ∧
    (spectralRadius ℂ a < 1 ↔ Summable (fun k : ℕ => a ^ k)) ∧
    (spectralRadius ℂ a < 1 → ∃ u : Bˣ, (↑u : B) = 1 - a ∧
      HasSum (fun k : ℕ => a ^ k) (↑(u⁻¹) : B)) := by
  have hSummable (h : spectralRadius ℂ a < 1) : Summable (fun k : ℕ => a ^ k) := by
    have hFinite : spectralRadius ℂ a ≠ ⊤ := (h.trans_le le_top).ne
    have hReal : (spectralRadius ℂ a).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hFinite ENNReal.one_ne_top).mpr h
    obtain ⟨q, hqR, hq1⟩ := exists_between hReal
    have hq : 0 < q := ENNReal.toReal_nonneg.trans_lt hqR
    have hqRadius : spectralRadius ℂ a < ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_toReal hFinite]
      exact (ENNReal.ofReal_lt_ofReal_iff hq).mpr hqR
    have hRoots := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually
      (gt_mem_nhds hqRadius)
    have hNorm : ∀ᶠ k : ℕ in atTop, ‖a ^ k‖ ≤ q ^ k := by
      filter_upwards [hRoots, eventually_ge_atTop (1 : ℕ)] with k hroot hk
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
      have hl : ‖a ^ k‖ ^ (1 / (k : ℝ)) < q := (ENNReal.ofReal_lt_ofReal_iff hq).mp hroot
      have hp := Real.rpow_lt_rpow (by positivity : 0 ≤ ‖a ^ k‖ ^ (1 / (k : ℝ))) hl hk0
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk0.ne', Real.rpow_one,
        Real.rpow_natCast] at hp
      exact hp.le
    exact (summable_geometric_of_lt_one hq.le hq1).of_norm_bounded_eventually_nat hNorm
  have hBack (h : Tendsto (fun k : ℕ => a ^ k) atTop (𝓝 0)) : spectralRadius ℂ a < 1 := by
    have hNorm := h.norm
    rw [norm_zero] at hNorm
    obtain ⟨m, hm⟩ := (hNorm.eventually (gt_mem_nhds zero_lt_one)).exists
    apply spectrum.spectralRadius_lt_of_forall_lt a
    intro z hz
    have hzPow : ‖z ^ m‖ ≤ ‖a ^ m‖ := spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow a m hz)
    have hl : ‖z‖ < 1 := by
      by_contra! hlarge
      have hp : 1 ≤ ‖z‖ ^ m := one_le_pow₀ hlarge
      rw [← norm_pow] at hp
      exact (not_lt_of_ge (hp.trans hzPow)) hm
    exact_mod_cast hl
  have hDecay (h : spectralRadius ℂ a < 1) := (hSummable h).tendsto_atTop_zero
  refine ⟨⟨hDecay, hBack⟩, ⟨hSummable, fun hs => hBack hs.tendsto_atTop_zero⟩, ?_⟩
  intro h
  have hs := hSummable h
  let u : Bˣ := ⟨1 - a, ∑' k : ℕ, a ^ k, hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩
  exact ⟨u, rfl, hs.hasSum⟩

/-- In the usual coordinate matrix norm, the actual Neumann series equals the
nonsingular matrix inverse, and both convergence criteria are equivalent to radius < 1.
Math Workspace anchor: h-12bb5eed180da204 -/
theorem matrix_geometric_series_spectral_criterion {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (spectralRadius ℂ A < 1 ↔ Tendsto (fun k : ℕ => A ^ k) atTop (𝓝 0)) ∧
    (spectralRadius ℂ A < 1 ↔ Summable (fun k : ℕ => A ^ k)) ∧
    (spectralRadius ℂ A < 1 → IsUnit (1 - A) ∧ HasSum (fun k : ℕ => A ^ k) (1 - A)⁻¹) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : NormOneClass (Matrix (Fin n) (Fin n) ℂ) := Matrix.linfty_opNormOneClass
  obtain ⟨hPow, hSummable, hSum⟩ := geometric_series_spectral_criterion A
  refine ⟨hPow, hSummable, ?_⟩
  intro h
  obtain ⟨u, hu, hHasSum⟩ := hSum h
  refine ⟨hu ▸ u.isUnit, ?_⟩
  simpa only [Matrix.coe_units_inv, hu] using hHasSum

/-- A basis in any finite-dimensional complex normed space transports the same criteria
and inverse to its bounded linear operator, with its actual induced operator norm.
Math Workspace anchor: h-12bb5eed180da204 -/
theorem matrix_geometric_series_in_normed_basis {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (b : Module.Basis ι ℂ E) (A : Matrix ι ι ℂ) :
    let T := (Matrix.toLinAlgEquiv b).trans (Module.End.toContinuousLinearMap (𝕜 := ℂ) E)
    (spectralRadius ℂ A < 1 ↔ Tendsto (fun k : ℕ => (T A) ^ k) atTop (𝓝 0)) ∧
    (spectralRadius ℂ A < 1 ↔ Summable (fun k : ℕ => (T A) ^ k)) ∧
    (spectralRadius ℂ A < 1 → IsUnit (1 - A) ∧ HasSum (fun k : ℕ => (T A) ^ k) (T ((1 - A)⁻¹))) := by
  intro T
  let i : ι := Classical.choice inferInstance
  letI : Nontrivial E := ⟨⟨b i, 0, b.ne_zero i⟩⟩
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hSpectrum : spectralRadius ℂ (T A) = spectralRadius ℂ A := by
    unfold spectralRadius
    rw [AlgEquiv.spectrum_eq]
  obtain ⟨hPow, hSummable, hSum⟩ := geometric_series_spectral_criterion (T A)
  rw [hSpectrum] at hPow hSummable hSum
  refine ⟨hPow, hSummable, ?_⟩
  intro h
  obtain ⟨v, hv, hHasSum⟩ := hSum h
  let u := v.map T.symm.toMonoidHom
  have hu : (↑u : Matrix ι ι ℂ) = 1 - A := by
    change T.symm (↑v : E →L[ℂ] E) = _
    rw [hv, map_sub, map_one, T.symm_apply_apply]
  have hInverse : T ((1 - A)⁻¹) = (↑(v⁻¹) : E →L[ℂ] E) := by
    rw [← hu, ← Matrix.coe_units_inv]
    exact T.apply_symm_apply _
  exact ⟨hu ▸ u.isUnit, hInverse.symm ▸ hHasSum⟩

end MathLibrary.LinearAlgebra
