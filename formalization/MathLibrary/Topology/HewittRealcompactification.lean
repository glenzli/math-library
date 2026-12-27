import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The Hewitt realcompactification and its extension property
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.HewittRealcompactification

/-- Evaluation in all real-valued continuous coordinates, with no boundedness
restriction. -/
def evaluation {X : Type*} [TopologicalSpace X] (x : X) : C(X, ℝ) → ℝ :=
  fun f => f x

/-- The actual Hewitt realcompactification: closed subspace of the real product. -/
abbrev Hewitt (X : Type*) [TopologicalSpace X] :=
  ↥(closure (range (evaluation : X → C(X, ℝ) → ℝ)))

def hewittUnit {X : Type*} [TopologicalSpace X] (x : X) : Hewitt X :=
  ⟨evaluation x, subset_closure (mem_range_self x)⟩

theorem continuous_evaluation {X : Type*} [TopologicalSpace X] :
    Continuous (evaluation : X → C(X, ℝ) → ℝ) :=
  continuous_pi (fun f => f.continuous)

theorem continuous_hewittUnit {X : Type*} [TopologicalSpace X] :
    Continuous (hewittUnit : X → Hewitt X) :=
  continuous_evaluation.subtype_mk (fun x => subset_closure (mem_range_self x))

private theorem denseRange_hewittUnit {X : Type*} [TopologicalSpace X] :
    DenseRange (hewittUnit : X → Hewitt X) := by
  let h : range (evaluation : X → C(X, ℝ) → ℝ) ⊆
      closure (range (evaluation : X → C(X, ℝ) → ℝ)) := subset_closure
  have hd : DenseRange (Set.inclusion h) := (denseRange_inclusion_iff h).mpr subset_rfl
  exact hd.comp Set.rangeFactorization_surjective.denseRange (continuous_inclusion h)

private theorem injective_hewittUnit {X : Type*} [TopologicalSpace X] [T35Space X] :
    Function.Injective (hewittUnit : X → Hewitt X) := by
  intro x y h
  by_contra hxy
  obtain ⟨f, hf, hne⟩ := separatesPoints_continuous_of_t35Space hxy
  let F : C(X, ℝ) := ⟨f, hf⟩
  exact hne (congrArg (fun z : Hewitt X => z.val F) h)

/-- Math Workspace anchor: h-c4e600a61a9906fb
The Hewitt space is a closed subspace of the actual real coordinate product. -/
theorem hewitt_closedEmbedding {X : Type*} [TopologicalSpace X] :
    IsClosedEmbedding (Subtype.val : Hewitt X → C(X, ℝ) → ℝ) :=
  isClosed_closure.isClosedEmbedding_subtypeVal

/-- Math Workspace anchor: h-c4e600a61a9906fb
For a completely regular Hausdorff source, evaluation into its Hewitt space
is a dense embedding in the original source topology. -/
theorem hewittUnit_isDenseEmbedding {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsDenseEmbedding (hewittUnit : X → Hewitt X) := by
  refine IsDenseEmbedding.mk' _ continuous_hewittUnit denseRange_hewittUnit
    injective_hewittUnit ?_
  intro x s hs
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
  obtain ⟨b, hbcont, hbzero, hbone⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
  let f : C(X, ℝ) := ⟨fun y => (b y : ℝ), continuous_subtype_val.comp hbcont⟩
  let V : Set (Hewitt X) := {z | z.val f < 1/2}
  have hVo : IsOpen V := isOpen_lt ((continuous_apply f).comp continuous_subtype_val) continuous_const
  have hxV : hewittUnit x ∈ V := by
    change (b x : ℝ) < 1/2
    rw [hbzero]
    norm_num
  refine ⟨V, hVo.mem_nhds hxV, ?_⟩
  intro y hy
  apply hUs
  by_contra hnot
  have hb := hbone hnot
  change (b y : ℝ) < 1/2 at hy
  rw [hb] at hy
  norm_num at hy

/-- Math Workspace anchor: h-c4e600a61a9906fb
For every realcompact target, expressed by a closed embedding into an actual
product of real lines, a continuous map from X extends uniquely to its Hewitt
realcompactification. -/
theorem hewitt_extension_unique {X Y I : Type*}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y]
    {i : Y → I → ℝ} (hi : IsClosedEmbedding i)
    (p : X → Y) (hp : Continuous p) :
    ∃! q : Hewitt X → Y, Continuous q ∧ ∀ x, q (hewittUnit x) = p x := by
  let F (a : I) : C(X, ℝ) :=
    ⟨fun x => i (p x) a, (continuous_apply a).comp (hi.continuous.comp hp)⟩
  let G (z : Hewitt X) : I → ℝ := fun a => z.val (F a)
  have hG : Continuous G := continuous_pi fun a => (continuous_apply (F a)).comp continuous_subtype_val
  have hGi (x : X) : G (hewittUnit x) = i (p x) := rfl
  have hsub : range (hewittUnit : X → Hewitt X) ⊆ G ⁻¹' range i := by
    rintro _ ⟨x, rfl⟩
    exact ⟨p x, (hGi x).symm⟩
  have hc : IsClosed (G ⁻¹' range i) := hi.isClosed_range.preimage hG
  have hGmem (z : Hewitt X) : G z ∈ range i := by
    have h := closure_minimal hsub hc
    rw [hewittUnit_isDenseEmbedding.dense.closure_range] at h
    exact h (mem_univ z)
  let B (z : Hewitt X) : range i := ⟨G z, hGmem z⟩
  have hB : Continuous B := hG.subtype_mk hGmem
  let e := hi.isEmbedding.toHomeomorph
  let q := e.symm ∘ B
  have hq : Continuous q := e.symm.continuous.comp hB
  have he (x : X) : q (hewittUnit x) = p x := by
    change e.symm (B (hewittUnit x)) = p x
    have hB' : B (hewittUnit x) = e (p x) := Subtype.ext (hGi x)
    rw [hB']
    exact e.symm_apply_apply (p x)
  letI : T2Space Y := hi.isEmbedding.t2Space
  refine ⟨q, ⟨hq, he⟩, ?_⟩
  intro q' hq'
  apply hewittUnit_isDenseEmbedding.dense.equalizer hq'.1 hq
  funext x
  exact (hq'.2 x).trans (he x).symm

end MathLibrary.Topology.HewittRealcompactification
