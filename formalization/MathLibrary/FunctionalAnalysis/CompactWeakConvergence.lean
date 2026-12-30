import MathLibrary.FunctionalAnalysis.CompactOperatorSequences
import MathLibrary.FunctionalAnalysis.WeakLimitEstimates
import MathLibrary.FunctionalAnalysis.ReflexiveWeakSubsequences

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The source's sequential meaning of complete continuity, namely weak
convergence of a sequence implies norm convergence of its image.
Math Workspace anchor: h-5da29c88fb26ade1 本章采用的完全连续 -/
def CompletelyContinuousOperator (T : X →L[𝕜] Y) : Prop :=
  ∀ (u : ℕ → X) (x : X),
    Tendsto (fun n => toWeakSpace 𝕜 X (u n)) atTop (𝓝 (toWeakSpace 𝕜 X x)) →
    Tendsto (fun n => T (u n)) atTop (𝓝 (T x))

/-- Compactness makes weak convergence into norm convergence of the whole
output sequence; neither input nor target completeness is assumed.
Math Workspace anchor: h-21d72f7b53beef9a 紧性与弱到强 -/
theorem compactOperator_completelyContinuous (T : X →L[𝕜] Y) (hT : IsCompactOperator T) :
    CompletelyContinuousOperator T := by
  intro u x hw
  have hb := weakSeq_bddAbove_norm (𝕜 := 𝕜) u x hw
  obtain ⟨R,hR⟩ := hb
  have hR' (n : ℕ) : ‖u n‖ ≤ R := hR (mem_range_self n)
  have hTw := weakSeq_map T u x hw
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε,hε,hbad⟩ := h
  have hf : ∃ᶠ n in atTop, ε ≤ dist (T (u n)) (T x) :=
    frequently_atTop.mpr hbad
  obtain ⟨φ,hφ,hφbad⟩ := extraction_of_frequently_atTop hf
  let v := fun n => u (φ n)
  have hV : Bornology.IsBounded (range v) :=
    (compactOperator_sequence_bounded_iff v).mpr ⟨R,fun n => hR' (φ n)⟩
  obtain ⟨y,ψ,hψ,hstrong⟩ := (compactOperator_iff_boundedSequence T).mp hT v hV
  let w := fun n => T (v (ψ n))
  have hweakY : Tendsto (fun n => toWeakSpace 𝕜 Y (w n)) atTop
      (𝓝 (toWeakSpace 𝕜 Y y)) :=
    (toWeakSpaceCLM 𝕜 Y).continuous.continuousAt.tendsto.comp hstrong
  have hweakX : Tendsto (fun n => toWeakSpace 𝕜 Y (w n)) atTop
      (𝓝 (toWeakSpace 𝕜 Y (T x))) :=
    (hTw.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  have he := weakSeq_limit_unique (𝕜 := 𝕜) w y (T x) hweakY hweakX
  have hs : Tendsto w atTop (𝓝 (T x)) := he ▸ hstrong
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hs ε hε
  exact (not_lt_of_ge (hφbad (ψ N))) (hN N le_rfl)

/-- The reverse implication needs reflexivity and completeness of the
input, by actual weak subsequences, but never completeness of the target.
Math Workspace anchor: h-21d72f7b53beef9a 紧性与弱到强 -/
theorem completelyContinuous_compactOperator [CompleteSpace X] (T : X →L[𝕜] Y)
    (hX : BanachReflexive 𝕜 X) (hT : CompletelyContinuousOperator T) :
    IsCompactOperator T := by
  apply (compactOperator_iff_boundedSequence T).mpr
  intro u hu
  obtain ⟨R,hR⟩ := (compactOperator_sequence_bounded_iff u).mp hu
  obtain ⟨φ,x,hφ,_,_,hw⟩ := reflexive_bounded_weak_subseq_closedSpan hX u R hR
  exact ⟨T x,φ,hφ,hT (fun n => u (φ n)) x hw⟩

end MathLibrary.FunctionalAnalysis
