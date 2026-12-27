import MathLibrary.Topology.PseudocompactGDelta
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Stone–Čech characterization of pseudocompactness
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.StoneCechPseudocompact

open PseudocompactGDelta

/-- Math Workspace anchor: h-1ca86f36cae02d92
A nonempty space is pseudocompact iff its canonical image in the Stone–Čech
compact Hausdorff space is Gδ-dense. For completely regular Hausdorff spaces
the canonical map is a dense embedding (Mathlib's
`isDenseEmbedding_stoneCechUnit`), giving the classical compactification
statement. The image formulation needs no separation hypothesis on the source. -/
theorem pseudocompact_iff_gdelta_dense_stoneCech (X : Type*)
    [TopologicalSpace X] [Nonempty X] :
    Pseudocompact X ↔ GDeltaDense (range (stoneCechUnit : X → StoneCech X)) := by
  constructor
  · exact gdelta_dense_of_pseudocompact continuous_stoneCechUnit denseRange_stoneCechUnit
  intro hd f hf
  let h : X → ℝ := fun x => (1 + |f x|)⁻¹
  have hden (x : X) : 0 < 1 + |f x| := by positivity
  have hpos (x : X) : 0 < h x := inv_pos.mpr (hden x)
  have hle (x : X) : h x ≤ 1 := by
    change (1 + |f x|)⁻¹ ≤ 1
    rw [inv_le_one₀ (hden x)]
    linarith [abs_nonneg (f x)]
  have hc : Continuous h := (continuous_const.add hf.abs).inv₀ fun x => ne_of_gt (hden x)
  let hI : X → Icc (0 : ℝ) 1 :=
    fun x => ⟨h x, (hpos x).le, hle x⟩
  have hcI : Continuous hI := hc.subtype_mk _
  let HI : StoneCech X → Icc (0 : ℝ) 1 := stoneCechExtend hcI
  let H : StoneCech X → ℝ := fun z => (HI z : ℝ)
  have hH : Continuous H := continuous_subtype_val.comp (continuous_stoneCechExtend hcI)
  have hHnonneg (z : StoneCech X) : 0 ≤ H z := (HI z).2.1
  have hext (x : X) : H (stoneCechUnit x) = h x := by
    dsimp [H, HI]
    rw [stoneCechExtend_stoneCechUnit]
  have hne : (univ : Set (StoneCech X)).Nonempty :=
    ⟨stoneCechUnit (Classical.choice ‹Nonempty X›), mem_univ _⟩
  obtain ⟨z, -, hzmin⟩ := isCompact_univ.exists_isMinOn hne hH.continuousOn
  have hzpos : 0 < H z := by
    apply lt_of_le_of_ne (hHnonneg z)
    intro hz
    have hG : IsGδ (H ⁻¹' ({0} : Set ℝ)) :=
      isGδ_induced hH isClosed_singleton.isGδ
    have hGne : (H ⁻¹' ({0} : Set ℝ)).Nonempty := ⟨z, hz.symm⟩
    obtain ⟨w, hw, x, hx⟩ := hd _ hG hGne
    have hzero : H w = 0 := hw
    rw [← hx, hext] at hzero
    exact (ne_of_gt (hpos x)) hzero
  refine ⟨(H z)⁻¹, fun x => ?_⟩
  have hbound : H z ≤ h x := by
    rw [← hext]
    exact hzmin (mem_univ _)
  have hmul : H z * (1 + |f x|) ≤ 1 := by
    change H z ≤ (1 + |f x|)⁻¹ at hbound
    rw [← one_div] at hbound
    exact (le_div_iff₀ (hden x)).mp hbound
  rw [← one_div]
  apply (le_div_iff₀ hzpos).mpr
  nlinarith

end MathLibrary.Topology.StoneCechPseudocompact
