import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh

set_option autoImplicit false
noncomputable section
open Set RCLike Module End
open scoped ComplexConjugate
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
variable (T : H →L[𝕜] H)

/-- The source convention is linear in the first argument, so reverse Mathlib's arguments.
The predicate itself and the real-valued quadratic readout are already Mathlib's. -/
example : T.toLinearMap.IsSymmetric ↔ ∀ x y : H, ⟪y,T x⟫ = ⟪T y,x⟫ :=
  ⟨fun h x y => (h y x).symm,fun h x y => (h y x).symm⟩

example (hT : T.toLinearMap.IsSymmetric) (x : H) :
    conj ⟪x,T x⟫ = ⟪x,T x⟫ := by
  rw [inner_conj_symm,hT.apply_clm x x]

example (hT : T.toLinearMap.IsSymmetric) (x : H) :
    (T.reApplyInnerSelf x : 𝕜) = ⟪x,T x⟫ := by
  rw [hT.coe_reApplyInnerSelf_apply,hT.apply_clm x x]

/-- Source quotient formula in the first-linear convention, not merely reality of the root. -/
example (hT : T.toLinearMap.IsSymmetric) (x : H) (hx : x ≠ 0) {μ : 𝕜} (he : T x = μ • x) :
    conj μ = μ ∧ μ = ⟪x,T x⟫ / ((‖x‖ ^ 2 : ℝ):𝕜) := by
  have hμ : HasEigenvalue T.toLinearMap μ := hasEigenvalue_of_hasEigenvector
    ⟨(mem_eigenspace_iff.mpr he),hx⟩
  refine ⟨hT.conj_eigenvalue_eq_self hμ,?_⟩
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have hn : ((‖x‖ ^ 2 : ℝ):𝕜) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  exact (eq_div_iff hn).mpr (by push_cast; rfl)

/-- Mathlib already proves the Rayleigh-quotient norm theorem.  This verification
only aligns the unit-sphere and first-linear source normalization. -/
example [Nontrivial H] (hT : T.toLinearMap.IsSymmetric) :
    ‖T‖ = sSup {r : ℝ | ∃ x : H, ‖x‖=1 ∧ r=‖⟪x,T x⟫‖} := by
  let S : Set ℝ := {r | ∃ x : H, ‖x‖=1 ∧ r=‖⟪x,T x⟫‖}
  have hunit (x : H) (hx : ‖x‖=1) : |T.rayleighQuotient x| = ‖⟪x,T x⟫‖ := by
    rw [ContinuousLinearMap.rayleighQuotient,hx,one_pow,div_one]
    rw [← hT.apply_clm x x,← hT.coe_reApplyInnerSelf_apply x,RCLike.norm_ofReal]
  have hnormalize (x : H) (hx : x ≠ 0) : ∃ y : H, ‖y‖=1 ∧
      T.rayleighQuotient y = T.rayleighQuotient x := by
    let c : 𝕜 := (‖x‖⁻¹ : ℝ)
    have hc : c ≠ 0 := by
      change ((‖x‖⁻¹ : ℝ):𝕜) ≠ 0
      exact_mod_cast (inv_ne_zero (norm_ne_zero_iff.mpr hx))
    refine ⟨c • x,?_,T.rayleigh_smul x hc⟩
    rw [norm_smul]
    change ‖((‖x‖⁻¹ : ℝ):𝕜)‖*‖x‖=1
    rw [RCLike.norm_ofReal,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨z,hz⟩ := exists_ne (0:H)
  obtain ⟨u,hu,_⟩ := hnormalize z hz
  have hnon : S.Nonempty := ⟨_,u,hu,rfl⟩
  have hb : BddAbove S := by
    refine ⟨‖T‖,?_⟩
    rintro r ⟨x,hx,rfl⟩
    rw [← hunit x hx]
    exact T.rayleighQuotient_le_norm x
  have h0 : 0≤sSup S := (norm_nonneg _).trans (le_csSup hb ⟨u,hu,rfl⟩)
  change ‖T‖=sSup S
  apply le_antisymm
  · rw [T.norm_eq_iSup_rayleighQuotient hT]
    apply ciSup_le
    intro x
    by_cases hx : x=0
    · simpa [hx] using h0
    · obtain ⟨y,hy,he⟩ := hnormalize x hx
      rw [← he,hunit y hy]
      exact le_csSup hb ⟨y,hy,rfl⟩
  · exact csSup_le hnon (by
      rintro r ⟨x,hx,rfl⟩
      rw [← hunit x hx]
      exact T.rayleighQuotient_le_norm x)

end MathLibrary.FunctionalAnalysis
