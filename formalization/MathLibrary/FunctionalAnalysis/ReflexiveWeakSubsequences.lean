import MathLibrary.FunctionalAnalysis.SeparableReflexiveDual
import MathLibrary.FunctionalAnalysis.WeakSequences
import Mathlib.Analysis.Normed.Module.WeakDual

set_option autoImplicit false
noncomputable section
open Filter Set TopologicalSpace
open scoped Topology
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The countable sequence has separable norm-closed linear span over the
actual real/complex scalar field. -/
theorem banachSequence_closedSpan_isSeparable (u : ℕ → X) :
    IsSeparable ((Submodule.span 𝕜 (Set.range u)).topologicalClosure : Set X) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  letI : SeparableSpace 𝕜 := inferInstance
  rw [Submodule.topologicalClosure_coe]
  exact ((Set.countable_range u).isSeparable.span (R := 𝕜)).closure

set_option backward.isDefEq.respectTransparency false in
/-- In a separable actual reflexive Banach space, use the standard sequential
Banach--Alaoglu theorem on the weak-star bidual. Its predual is separable by
the previous source lemma, and canonical reflexivity returns the limit. -/
theorem reflexive_separable_bounded_weak_subseq [CompleteSpace X] [SeparableSpace X]
    (hX : BanachReflexive 𝕜 X) (u : ℕ → X) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ ‖x‖ ≤ R ∧
      Tendsto (fun n => toWeakSpace 𝕜 X (u (φ n))) atTop (𝓝 (toWeakSpace 𝕜 X x)) := by
  letI : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  letI : SeparableSpace (StrongDual 𝕜 X) := separable_reflexive_dual hX
  let z (n : ℕ) : WeakDual 𝕜 (StrongDual 𝕜 X) :=
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 X (u n))
  have hz (n : ℕ) : z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) R := by
    rw [Set.mem_preimage, Metric.mem_closedBall]
    change dist (NormedSpace.inclusionInDoubleDual 𝕜 X (u n)) (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) ≤ R
    calc
      dist (NormedSpace.inclusionInDoubleDual 𝕜 X (u n)) (0 : StrongDual 𝕜 (StrongDual 𝕜 X))
          = ‖NormedSpace.inclusionInDoubleDual 𝕜 X (u n)‖ := by
            exact dist_zero_right (NormedSpace.inclusionInDoubleDual 𝕜 X (u n))
      _ ≤ R := (NormedSpace.double_dual_bound 𝕜 X (u n)).trans (hR n)
  obtain ⟨w,hw,φ,hφ,hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall 𝕜 (StrongDual 𝕜 X)
      (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) R) hz
  obtain ⟨x,hx⟩ := hX (WeakDual.toStrongDual w)
  have hxn : ‖x‖ ≤ R := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ← hx] at hw
    have hn : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ = ‖x‖ :=
      (NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).norm_map x
    exact hn ▸ hw
  refine ⟨φ,x,hφ,hxn,(weakSeq_iff_dual (𝕜 := 𝕜) _ _).mpr ?_⟩
  intro f
  have he := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim) f
  have hxval : w f = f x := by
    rw [← WeakDual.toStrongDual_apply, ← hx, NormedSpace.dual_def]
  change Tendsto (fun n => f (u (φ n))) atTop (𝓝 (w f)) at he
  rwa [hxval] at he

/-- The original theorem for arbitrary actual reflexive Banach spaces (no
ambient separability): restrict to the actual closed span of the sequence.
Math Workspace anchor: h-2abec0a894a3bdc8 反射空间的有界序列有弱收敛子列 -/
theorem reflexive_bounded_weak_subseq_closedSpan [CompleteSpace X]
    (hX : BanachReflexive 𝕜 X) (u : ℕ → X) (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧
      x ∈ (Submodule.span 𝕜 (Set.range u)).topologicalClosure ∧ ‖x‖ ≤ R ∧
      Tendsto (fun n => toWeakSpace 𝕜 X (u (φ n))) atTop (𝓝 (toWeakSpace 𝕜 X x)) := by
  let M : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  have hc : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
  letI hSep : SeparableSpace M := (banachSequence_closedSpan_isSeparable (𝕜 := 𝕜) u).separableSpace
  letI hComp : CompleteSpace M := hc.completeSpace_coe
  have hr : @BanachReflexive 𝕜 M _ _ _ hComp := closedSubspace_banachReflexive hX M hc
  let v (n : ℕ) : M := ⟨u n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩
  have hv (n : ℕ) : ‖v n‖ ≤ R := hR n
  obtain ⟨φ,x,hφ,hxn,hlim⟩ := @reflexive_separable_bounded_weak_subseq 𝕜 M _ _ _ hComp hSep hr v R hv
  refine ⟨φ,(x : X),hφ,x.property,hxn,?_⟩
  apply (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mpr
  intro f
  have he := (weakSeq_iff_dual (𝕜 := 𝕜) (fun n => v (φ n)) x).mp hlim (f.comp M.subtypeL)
  exact he

end MathLibrary.FunctionalAnalysis
