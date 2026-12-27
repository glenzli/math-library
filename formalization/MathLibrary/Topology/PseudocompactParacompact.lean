import MathLibrary.Topology.PseudocompactGDelta
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.BigOperators.Finprod

/-!
# A completely regular pseudocompact paracompact space is compact
-/

open Set Filter Topology TopologicalSpace Function

namespace MathLibrary.Topology.PseudocompactParacompact

open PseudocompactGDelta

private theorem finite_nonempty_of_locallyFinite
    {X ι : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    (hp : Pseudocompact X) {U : ι → Set X}
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) : {i | (U i).Nonempty}.Finite := by
  classical
  by_contra hi
  let e := Set.Infinite.natEmbedding {i | (U i).Nonempty} hi
  let V : ℕ → Set X := fun n => U (e n).1
  have hVopen (n : ℕ) : IsOpen (V n) := ho _
  have hVne (n : ℕ) : (V n).Nonempty := (e n).2
  have hVlf : LocallyFinite V := hl.comp_injective (Subtype.val_injective.comp e.injective)
  choose x hx using hVne
  have hbump (n : ℕ) :=
    CompletelyRegularSpace.completely_regular_isOpen (x n) (V n) (hVopen n) (hx n)
  choose g hgcont hgzero hgone using hbump
  let f (n : ℕ) (y : X) : ℝ := ((n : ℝ) + 1) * (1 - (g n y : ℝ))
  have hfcont (n : ℕ) : Continuous (f n) :=
    continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp (hgcont n)))
  have hfnn (n : ℕ) (y : X) : 0 ≤ f n y := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (g n y).2.2
  have hfV (n : ℕ) : support (f n) ⊆ V n := by
    intro y hy
    by_contra hnot
    exact hy (by simp [f, hgone n hnot])
  have hflf : LocallyFinite (fun n => support (f n)) := hVlf.subset hfV
  let F : X → ℝ := fun y => ∑ᶠ n, f n y
  have hF : Continuous F := continuous_finsum hfcont hflf
  obtain ⟨M, hM⟩ := hp F hF
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hfs : (support (fun j => f j (x n))).Finite := hflf.point_finite (x n)
  have hlarge : f n (x n) ≤ F (x n) :=
    single_le_finsum n hfs (fun j => hfnn j (x n))
  have hpoint : f n (x n) = (n : ℝ) + 1 := by simp [f, hgzero n]
  have hbound : F (x n) ≤ M := (le_abs_self _).trans (hM (x n))
  rw [hpoint] at hlarge
  linarith

/-- Math Workspace anchor: h-18dd512fad2af33b
A completely regular pseudocompact paracompact space is compact.
Complete regularity suffices; no separate Hausdorff or nonemptiness
hypothesis is needed. -/
theorem compact_of_pseudocompact_paracompact
    {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    [ParacompactSpace X] (hp : Pseudocompact X) : CompactSpace X := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
  intro ι U hU hcover
  obtain ⟨V, hVo, hVc, hVlf, hVU⟩ := precise_refinement U hU (eq_univ_of_univ_subset hcover)
  have hfin := finite_nonempty_of_locallyFinite hp hVo hVlf
  refine ⟨hfin.toFinset, ?_⟩
  intro x _
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, V i by simp [hVc])
  have hi' : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨x, hi⟩
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi', hVU i hi⟩⟩

end MathLibrary.Topology.PseudocompactParacompact
