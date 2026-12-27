import MathLibrary.Topology.PseudocompactGDelta

/-!
# Pseudocompactness is equivalent to compactness of all real-valued images
-/

open Set Filter Topology TopologicalSpace Metric

namespace MathLibrary.Topology.PseudocompactRealImage

open PseudocompactGDelta

/-- Math Workspace anchor: h-2db39ae04f1582ae
A topological space is pseudocompact exactly when the range of every
continuous real-valued function is compact. No nonemptiness or
separation hypothesis is required. -/
theorem pseudocompact_iff_compact_real_range (X : Type*) [TopologicalSpace X] :
    Pseudocompact X ↔ ∀ f : X → ℝ, Continuous f → IsCompact (range f) := by
  constructor
  · intro hp f hf
    obtain ⟨M, hM⟩ := hp f hf
    have hc : IsClosed (range f) := closure_subset_iff_isClosed.mp (by
      intro a ha
      by_contra hnot
      have hpos (x : X) : 0 < |f x - a| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun heq => hnot ⟨x, heq⟩))
      let g : X → ℝ := fun x => |f x - a|⁻¹
      have hg : Continuous g := (hf.sub continuous_const).abs.inv₀
        (fun x => ne_of_gt (hpos x))
      obtain ⟨N, hN⟩ := hp g hg
      let R := |N| + 1
      have hR : 0 < R := by dsimp [R]; positivity
      obtain ⟨b, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp ha (1 / R) (one_div_pos.mpr hR)
      have hsmall : |f x - a| < 1 / R := by
        rwa [dist_comm, Real.dist_eq] at hx
      have hl : R < g x := by
        change R < |f x - a|⁻¹
        rw [← one_div]
        apply (lt_div_iff₀ (hpos x)).mpr
        rw [mul_comm]
        exact (lt_div_iff₀ hR).mp hsmall
      have hb : g x ≤ N := (le_abs_self _).trans (hN x)
      have hNR : N < R := (le_abs_self N).trans_lt (by dsimp [R]; linarith)
      exact (not_lt_of_ge hb) (hNR.trans hl))
    exact isCompact_Icc.of_isClosed_subset hc (by
      rintro _ ⟨x, rfl⟩
      exact abs_le.mp (hM x))
  · intro hc f hf
    obtain ⟨M, hM⟩ := (hc (fun x => |f x|) hf.abs).bddAbove
    exact ⟨M, fun x => hM (mem_range_self x)⟩

end MathLibrary.Topology.PseudocompactRealImage
