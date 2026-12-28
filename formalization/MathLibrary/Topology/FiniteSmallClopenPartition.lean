import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite small clopen partitions

Compactness selects a finite clopen subcover with each member sitting
in a small ball. Reuse Mathlib's finite clopen refinement theorem with
empty prescribed closed sets, then discard precisely the empty cells
and reindex the surviving finite type by Fin m.
-/

open Set Filter Topology TopologicalSpace Metric
open scoped Function

namespace MathLibrary.Topology.FiniteSmallClopenPartition

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Math Workspace anchor: h-81fa1f9045702590 each nonempty clopen set in a compact clopen-basis metric
space has a genuine finite partition into nonempty clopens of strictly
small diameter. Every member is indexed once by a positive Fin m. -/
theorem exists_finite_small_clopen_partition
    (hZ : IsTopologicalBasis {U : Set X | IsClopen U})
    {A : Set X} (hA : IsClopen A) (hAn : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → Set X,
      (∀ i, (P i).Nonempty ∧ IsClopen (P i) ∧ Bornology.IsBounded (P i) ∧
        Metric.diam (P i) < ε) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = A := by
  classical
  haveI : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen hZ
  haveI : TotallyDisconnectedSpace X := inferInstance
  let r := ε / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : 2*r < ε := by dsimp [r]; linarith
  have hChoose (x : A) : ∃ U : Set X, IsClopen U ∧ x.val ∈ U ∧ U ⊆ A ∩ ball x.val r :=
    hZ.mem_nhds_iff.mp (inter_mem (hA.isOpen.mem_nhds x.2) (ball_mem_nhds _ hr))
  choose U hU hxU hUsub using hChoose
  have hcover : A ⊆ ⋃ x : A, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨F,hF⟩ := hA.isClosed.isCompact.elim_finite_subcover U (fun x => (hU x).isOpen) hcover
  let I := {i : A // i ∈ F}
  let D : I → Set X := fun i => U i.val
  have hDcov : A ⊆ ⋃ i : I, D i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨C,hCcl,_,hCsub,hCcov,hCd⟩ :=
    exists_clopen_partition_of_clopen_cover (Z := fun _ : I => (∅ : Set X)) (D := D)
      (fun _ => isClosed_empty) (fun i => hU i.val) (fun _ => empty_subset _)
      (by intro i hi j hj hij; simp)
  have hCunion : (⋃ i, C i) = A :=
    le_antisymm (iUnion_subset (fun i => (hCsub i).trans ((hUsub i.val).trans inter_subset_left)))
      (hDcov.trans hCcov)
  have hCball (i : I) : C i ⊆ ball i.val.val r :=
    (hCsub i).trans ((hUsub i.val).trans inter_subset_right)
  let J := {i : I // (C i).Nonempty}
  haveI : Nonempty J := by
    obtain ⟨x,hx⟩ := hAn
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCunion.symm ▸ hx)
    exact ⟨⟨i,⟨x,hi⟩⟩⟩
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let P : Fin (Fintype.card J) → Set X := fun i => C (e i).val
  refine ⟨Fintype.card J, Fintype.card_pos, P, ?_, ?_, ?_⟩
  · intro i
    have hb := hCball (e i).val
    refine ⟨(e i).property,hCcl _,isBounded_ball.subset hb,?_⟩
    exact ((Metric.diam_mono hb isBounded_ball).trans (Metric.diam_ball hr.le)).trans_lt hrε
  · intro i j hij
    apply hCd (mem_univ _) (mem_univ _)
    intro h
    exact hij (e.injective (Subtype.ext h))
  · apply le_antisymm
    · exact (iUnion_subset (fun i => subset_iUnion C (e i).val)).trans hCunion.subset
    · intro x hx
      obtain ⟨i,hxi⟩ := mem_iUnion.mp (hCunion.symm ▸ hx)
      let j : J := ⟨i,⟨x,hxi⟩⟩
      refine mem_iUnion.mpr ⟨e.symm j,?_⟩
      change x ∈ C (e (e.symm j)).val
      rw [e.apply_symm_apply]
      exact hxi

end MathLibrary.Topology.FiniteSmallClopenPartition
