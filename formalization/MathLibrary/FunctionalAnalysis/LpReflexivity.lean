import MathLibrary.FunctionalAnalysis.LpSequenceDuality
import MathLibrary.FunctionalAnalysis.BidualCanonical

set_option autoImplicit false
set_option synthInstance.maxSize 256
noncomputable section
open scoped ENNReal
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "Lp" => lp (fun _ : ℕ => 𝕜) p
local notation "Lq" => lp (fun _ : ℕ => 𝕜) q
local instance lpDualNormedAddCommGroup : NormedAddCommGroup (Lp →L[𝕜] 𝕜) := inferInstance
local instance lpDualNormedSpace : NormedSpace 𝕜 (Lp →L[𝕜] 𝕜) := inferInstance

/-- The actual bidual functional composed with the first dual identification. -/
def lpBidualReadout (hpq : p.toReal.HolderConjugate q.toReal)
    (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Lp)) : StrongDual 𝕜 Lq :=
  Ψ.comp (lpSequenceDualEquiv (𝕜 := 𝕜) hpq).toContinuousLinearEquiv.toContinuousLinearMap

theorem lpBidualReadout_apply (hpq : p.toReal.HolderConjugate q.toReal)
    (Ψ : StrongDual 𝕜 (StrongDual 𝕜 Lp)) (a : Lq) :
    lpBidualReadout hpq Ψ a = Ψ (lpSequenceDualEquiv (𝕜 := 𝕜) hpq a) := rfl

/-- Applying the genuine lq and lp dual identifications successively gives
the source's actual canonical evaluation, not just an abstract isomorphism.
Math Workspace anchor: h-2bc8a3c3abf3cb1e 一般数列空间反射性 -/
theorem lp_banachReflexive (hpq : p.toReal.HolderConjugate q.toReal) :
    BanachReflexive 𝕜 Lp := by
  intro Ψ
  obtain ⟨x,hx⟩ := (lpSequenceDualEquiv (𝕜 := 𝕜) hpq.symm).surjective
    (lpBidualReadout hpq Ψ)
  refine ⟨x,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨a,rfl⟩ := (lpSequenceDualEquiv (𝕜 := 𝕜) hpq).surjective f
  have h := congrArg (fun g : StrongDual 𝕜 Lq => g a) hx
  change (lpSequenceDualEquiv (𝕜 := 𝕜) hpq.symm) x a = lpBidualReadout hpq Ψ a at h
  rw [lpSequenceDualEquiv_apply, lpBidualReadout_apply] at h
  rw [NormedSpace.dual_def, lpSequenceDualEquiv_apply]
  simpa only [mul_comm] using h

/-- Every source real exponent r>1 gives a canonical reflexive sequence space. -/
theorem lp_banachReflexive_real (r : ℝ) (hr : 1 < r) :
    letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
    BanachReflexive 𝕜 (lp (fun _ : ℕ => 𝕜) (ENNReal.ofReal r)) := by
  letI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
  have h := lpSequenceDual_real_exponents r hr
  letI : Fact (1 ≤ ENNReal.ofReal (r/(r-1))) := ⟨h.2.2⟩
  exact lp_banachReflexive (𝕜 := 𝕜) h.1

end MathLibrary.FunctionalAnalysis
