import MathLibrary.FunctionalAnalysis.WeakSequences
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.RCLike.Lemmas

set_option autoImplicit false
noncomputable section
open Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A separable Hilbert space has weakly sequentially compact norm balls;
use the sequential Banach–Alaoglu theorem (already in Mathlib) and the
conjugate-linear isometric Riesz equivalence. -/
theorem hilbert_separable_bounded_weak_subseq [SeparableSpace H]
    (u : ℕ → H) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (x : H), StrictMono φ ∧ ‖x‖ ≤ R ∧
      Tendsto (fun n => toWeakSpace 𝕜 H (u (φ n))) atTop (𝓝 (toWeakSpace 𝕜 H x)) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  let z (n : ℕ) : WeakDual 𝕜 H :=
    StrongDual.toWeakDual (InnerProductSpace.toDual 𝕜 H (u n))
  have hz (n : ℕ) : z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual 𝕜 H) R := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual 𝕜 H (u n)‖ ≤ R
    simpa only [LinearIsometryEquiv.norm_map] using hR n
  obtain ⟨w, hw, φ, hφ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall 𝕜 H (0 : StrongDual 𝕜 H) R) hz
  obtain ⟨x, hx⟩ := (InnerProductSpace.toDual 𝕜 H).surjective (WeakDual.toStrongDual w)
  have hxn : ‖x‖ ≤ R := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ← hx,
      LinearIsometryEquiv.norm_map] at hw
    exact hw
  refine ⟨φ, x, hφ, hxn, (hilbert_weakSeq_iff_inner _ _).mpr ?_⟩
  intro y
  have he := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim) y
  have hxval : w y = ⟪x,y⟫_𝕜 := by
    rw [← WeakDual.toStrongDual_apply, ← hx, InnerProductSpace.toDual_apply_apply]
  change Tendsto (fun n => ⟪u (φ n),y⟫_𝕜) atTop (𝓝 (w y)) at he
  rw [hxval] at he
  simpa only [Function.comp_def, inner_conj_symm] using
    (RCLike.continuous_conj.continuousAt.tendsto.comp he)

omit [CompleteSpace H] in
/-- The closed linear span of the actual countable sequence is separable.
Math Workspace anchor: h-5f74f188cab14c19 Hilbert 空间的有界序列有弱收敛子列 -/
theorem sequence_closedSpan_isSeparable (u : ℕ → H) :
    IsSeparable ((Submodule.span 𝕜 (Set.range u)).topologicalClosure : Set H) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  letI : SeparableSpace 𝕜 := inferInstance
  rw [Submodule.topologicalClosure_coe]
  exact ((Set.countable_range u).isSeparable.span (R := 𝕜)).closure

/-- No separability of the ambient Hilbert space is required: pass to the real
norm-closed span of the sequence in its original scalar field. The weak limit
belongs to that very subspace and keeps the original radius bound.
Math Workspace anchor: h-5f74f188cab14c19 Hilbert 空间的有界序列有弱收敛子列 -/
theorem hilbert_bounded_weak_subseq_closedSpan (u : ℕ → H) (R : ℝ)
    (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (x : H), StrictMono φ ∧
      x ∈ (Submodule.span 𝕜 (Set.range u)).topologicalClosure ∧ ‖x‖ ≤ R ∧
      Tendsto (fun n => toWeakSpace 𝕜 H (u (φ n))) atTop (𝓝 (toWeakSpace 𝕜 H x)) := by
  let M : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  letI hSep : SeparableSpace M := (sequence_closedSpan_isSeparable (𝕜 := 𝕜) u).separableSpace
  letI hComp : CompleteSpace M := (Submodule.isClosed_topologicalClosure (Submodule.span 𝕜 (Set.range u))).completeSpace_coe
  let v (n : ℕ) : M := ⟨u n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩
  have hv (n : ℕ) : ‖v n‖ ≤ R := hR n
  obtain ⟨φ, x, hφ, hxn, hlim⟩ := @hilbert_separable_bounded_weak_subseq 𝕜 M _ _ _ hComp hSep v R hv
  refine ⟨φ, (x : H), hφ, x.property, hxn, ?_⟩
  apply (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mpr
  intro f
  have he := (weakSeq_iff_dual (𝕜 := 𝕜) (fun n => v (φ n)) x).mp hlim (f.comp M.subtypeL)
  exact he

end MathLibrary.FunctionalAnalysis
