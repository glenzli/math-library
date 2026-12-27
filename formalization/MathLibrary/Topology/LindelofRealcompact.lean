import MathLibrary.Topology.HewittRealcompactification
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lindelöf completely regular Hausdorff spaces are realcompact
-/

open Set Filter Topology TopologicalSpace
open scoped BigOperators

namespace MathLibrary.Topology.LindelofRealcompact

open HewittRealcompactification

/-- Math Workspace anchor: h-01b0fe32fb59f6b5
A Lindelöf completely regular Hausdorff space has no additional points in its
actual Hewitt realcompactification. -/
theorem hewittUnit_surjective_of_lindelof {X : Type*} [TopologicalSpace X]
    [T35Space X] [LindelofSpace X] :
    Function.Surjective (hewittUnit : X → Hewitt X) := by
  classical
  intro z
  by_contra h
  have hcover : (univ : Set X) ⊆ ⋃ f : C(X, ℝ), { x | f x ≠ z.val f } := by
    intro x _
    have hne : ∃ f : C(X, ℝ), f x ≠ z.val f := by
      by_contra hn
      push Not at hn
      apply h
      refine ⟨x, Subtype.ext ?_⟩
      funext f
      exact hn f
    obtain ⟨f, hf⟩ := hne
    exact mem_iUnion.mpr ⟨f, hf⟩
  letI : Nonempty C(X, ℝ) := ⟨ContinuousMap.const X 0⟩
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun f : C(X, ℝ) => {x | f x ≠ z.val f})
    (fun f => isOpen_ne_fun f.continuous continuous_const) hcover
  let term (n : ℕ) (w : Hewitt X) : ℝ :=
    (1/2 : ℝ)^(n+1) * min 1 |w.val (f n) - z.val (f n)|
  have hweight : Summable (fun n : ℕ => (1/2 : ℝ)^(n+1)) := by
    simpa [pow_succ] using summable_geometric_two.mul_right (1/2 : ℝ)
  have hnonneg (n : ℕ) (w : Hewitt X) : 0 ≤ term n w := by
    exact mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
  have hbound (n : ℕ) (w : Hewitt X) : term n w ≤ (1/2 : ℝ)^(n+1) :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hsum (w : Hewitt X) : Summable (fun n : ℕ => term n w) :=
    hweight.of_nonneg_of_le (fun n => hnonneg n w) (fun n => hbound n w)
  have hcont (n : ℕ) : Continuous (term n) :=
    continuous_const.mul (continuous_const.min
      (((continuous_apply (f n)).comp continuous_subtype_val).sub continuous_const).abs)
  let T (w : Hewitt X) : ℝ := ∑' n, term n w
  have hT : Continuous T := continuous_tsum hcont hweight fun n w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg n w)]
    exact hbound n w
  have hTz : T z = 0 := by simp [T, term]
  have hTpos (x : X) : 0 < T (hewittUnit x) := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hf (mem_univ x))
    have hne : f n x ≠ z.val (f n) := hn
    have hp : 0 < term n (hewittUnit x) := by
      change 0 < (1/2 : ℝ)^(n+1) * min 1 |f n x - z.val (f n)|
      exact mul_pos (by positivity) (lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne)))
    exact hp.trans_le ((hsum (hewittUnit x)).le_tsum n fun k _ => hnonneg k _)
  let r : C(X, ℝ) := ⟨fun x => (T (hewittUnit x))⁻¹,
    (hT.comp continuous_hewittUnit).inv₀ fun x => (hTpos x).ne'⟩
  let R (w : Hewitt X) : ℝ := w.val r
  have hR : Continuous R := (continuous_apply r).comp continuous_subtype_val
  have he : (fun w => T w * R w) = fun _ => (1 : ℝ) := by
    apply hewittUnit_isDenseEmbedding.dense.equalizer (hT.mul hR) continuous_const
    funext x
    change T (hewittUnit x) * (T (hewittUnit x))⁻¹ = 1
    exact mul_inv_cancel₀ (hTpos x).ne'
  have hez := congrFun he z
  simp [hTz] at hez

/-- Math Workspace anchor: h-01b0fe32fb59f6b5
The actual evaluation in all continuous real functions of such a space is
a closed embedding into the real product, witnessing realcompactness. -/
theorem lindelof_realcompact {X : Type*} [TopologicalSpace X] [T35Space X]
    [LindelofSpace X] :
    IsClosedEmbedding (evaluation : X → C(X, ℝ) → ℝ) := by
  have he : IsEmbedding (evaluation : X → C(X, ℝ) → ℝ) :=
    hewitt_closedEmbedding.isEmbedding.comp hewittUnit_isDenseEmbedding.isEmbedding
  refine ⟨he, ?_⟩
  have hr : range (evaluation : X → C(X, ℝ) → ℝ) =
      closure (range (evaluation : X → C(X, ℝ) → ℝ)) := by
    apply le_antisymm subset_closure
    intro z hz
    obtain ⟨x, hx⟩ := hewittUnit_surjective_of_lindelof ⟨z, hz⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  rw [hr]
  exact isClosed_closure

end MathLibrary.Topology.LindelofRealcompact
