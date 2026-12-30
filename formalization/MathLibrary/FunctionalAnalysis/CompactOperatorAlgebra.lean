import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.RCLike.Basic

set_option autoImplicit false
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 W X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Exact standard Mathlib compact operator algebra, checked against the
source's actual normed spaces and bounded linear maps. No new named
declaration duplicates the standard closure properties. -/
example (K L : X →L[𝕜] Y) (A : W →L[𝕜] X) (B : Y →L[𝕜] Z)
    (hK : IsCompactOperator K) (hL : IsCompactOperator L) :
    IsCompactOperator (K+L) ∧ IsCompactOperator (B.comp (K.comp A)) :=
  ⟨hK.add hL, (hK.comp_clm A).clm_comp B⟩

end MathLibrary.FunctionalAnalysis
