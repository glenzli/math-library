import MathLibrary.Geometry.DesarguesCoordinate
import MathLibrary.Geometry.DicksonPlane
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace MathLibrary.Geometry.Dickson

open Module Submodule

variable {F : Type*} [Field F]

private theorem distinct_projective_reps {x y : Projectivization F (Fin 3 → F)} (h : x ≠ y) :
    y.rep ∉ Submodule.span F ({x.rep} : Set (Fin 3 → F)) := by
  intro hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
  apply h
  rw [← x.mk_rep, ← y.mk_rep]
  exact ((Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨c, hc⟩).symm

private theorem projective_pair_span {x y : Projectivization F (Fin 3 → F)}
    (h : x ≠ y) (S : Submodule F (Fin 3 → F)) (hS : finrank F S = 2)
    (hx : x.rep ∈ S) (hy : y.rep ∈ S) :
    Submodule.span F ({x.rep, y.rep} : Set (Fin 3 → F)) = S := by
  classical
  have hn : ∀ c : F, c • x.rep ≠ y.rep := by
    intro c hc
    exact distinct_projective_reps h (Submodule.mem_span_singleton.mpr ⟨c, hc⟩)
  have ind := linearIndepOn_id_pair x.rep_nonzero hn
  let points : Finset (Fin 3 → F) := {x.rep, y.rep}
  have points_coe : (↑points : Set (Fin 3 → F)) = {x.rep, y.rep} := by
    simp only [points, Finset.coe_insert, Finset.coe_singleton]
  have hr := finrank_span_finset_eq_card (s := points) (by simpa [points] using ind)
  rw [points_coe] at hr
  have hne : x.rep ≠ y.rep := by simpa using hn 1
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩)
  · rw [hS]
    exact (by simpa [points, hne] using hr : finrank F (Submodule.span F {x.rep, y.rep}) = 2).ge

private theorem coordinate_dual_kernel_rank (f : Module.Dual F (Fin 3 → F)) (hf : f ≠ 0) :
    finrank F (LinearMap.ker f) = 2 := by
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have dim : finrank F (Fin 3 → F) = 3 := by simp
  rw [dim] at hr
  omega

private theorem coordinate_span_of_noncollinear (v : Fin 3 → Fin 3 → F)
    (h : ∀ S : Submodule F (Fin 3 → F), finrank F S = 2 → ¬∀ i, v i ∈ S) :
    ⊤ ≤ Submodule.span F (Set.range v) := by
  classical
  by_contra hSpan
  let W := Submodule.span F (Set.range v)
  have hAnnihilator : W.dualAnnihilator ≠ ⊥ := by
    intro hzero
    exact hSpan (Submodule.dualAnnihilator_eq_bot_iff.mp hzero).ge
  obtain ⟨f, hf, hnonzero⟩ := W.dualAnnihilator.ne_bot_iff.mp hAnnihilator
  exact h (LinearMap.ker f) (coordinate_dual_kernel_rank f hnonzero) fun i =>
    LinearMap.mem_ker.mpr ((W.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem pair_in_edge_table (i j : Fin 3) (hij : i ≠ j) :
    ∃ e, endpointPair e = (i, j) ∨ endpointPair e = (j, i) := by
  exact (by decide : ∀ i j : Fin 3, i ≠ j → ∃ e,
    endpointPair e = (i, j) ∨ endpointPair e = (j, i)) i j hij

/-- The completed Dickson plane has no incidence-preserving identification with
the projective plane of a three-dimensional vector space over a field. -/
theorem no_field_plane_isomorphism
    (points : Point ≃ Projectivization F (Fin 3 → F))
    (lines : Line ≃ {S : Submodule F (Fin 3 → F) // finrank F S = 2})
    (preserves_incidence : ∀ p l, incident p l ↔ (points p).submodule ≤ (lines l).val) : False := by
  classical
  obtain ⟨joins, _, _, triangles, sides, _, no_axis⟩ := non_desargues_configuration
  let center := finitePoint 0 0
  let rep : Point → Fin 3 → F := fun p => (points p).rep
  have incidences (p : Point) (l : Line) : incident p l ↔ rep p ∈ (lines l).val := by
    rw [preserves_incidence, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
  have spanPair (p q : Point) (l : Line) (hne : p ≠ q)
      (hp : incident p l) (hq : incident q l) :
      Submodule.span F ({rep p, rep q} : Set (Fin 3 → F)) = (lines l).val :=
    projective_pair_span (points.injective.ne hne) _ (lines l).property
      ((incidences p l).mp hp) ((incidences q l).mp hq)
  have basisOf (v : Fin 3 → Point)
      (h : ∀ l, ¬(incident (v 0) l ∧ incident (v 1) l ∧ incident (v 2) l)) :
      ∃ basis : Module.Basis (Fin 3) F (Fin 3 → F), ∀ i, basis i = rep (v i) := by
    have spans : ⊤ ≤ Submodule.span F (Set.range (rep ∘ v)) := by
      apply coordinate_span_of_noncollinear
      intro S hS hcontained
      obtain ⟨l, hl⟩ := lines.surjective ⟨S, hS⟩
      have subspace : (lines l).val = S := congrArg Subtype.val hl
      apply h l
      exact ⟨(incidences _ _).mpr (subspace ▸ hcontained 0),
        (incidences _ _).mpr (subspace ▸ hcontained 1),
        (incidences _ _).mpr (subspace ▸ hcontained 2)⟩
    refine ⟨basisOfTopLeSpanOfCardEqFinrank (rep ∘ v) spans (by simp), ?_⟩
    simp
  obtain ⟨a, ha⟩ := basisOf firstVertex fun l => (triangles l).1
  obtain ⟨b, hb⟩ := basisOf secondVertex fun l => (triangles l).2
  have hjoin (i : Fin 3) : b i ∈ Submodule.span F ({a i, rep center} : Set (Fin 3 → F)) := by
    obtain ⟨_, hca, _, hC, hA, hB⟩ := joins i
    rw [ha, hb, spanPair _ _ _ hca.symm hA hC]
    exact (incidences _ _).mp hB
  have hvertices (i : Fin 3) : b i ∉ Submodule.span F ({a i} : Set (Fin 3 → F)) := by
    rw [ha, hb]
    exact distinct_projective_reps (points.injective.ne (joins i).1)
  have hcenter (i : Fin 3) : b i ∉ Submodule.span F ({rep center} : Set (Fin 3 → F)) := by
    rw [hb]
    exact distinct_projective_reps (points.injective.ne (joins i).2.2.1)
  have axes (e : Fin 3) :
      Submodule.span F ({a (endpointPair e).1, a (endpointPair e).2} : Set (Fin 3 → F)) =
        (lines (firstEdge e)).val ∧
      Submodule.span F ({b (endpointPair e).1, b (endpointPair e).2} : Set (Fin 3 → F)) =
        (lines (secondEdge e)).val := by
    obtain ⟨_, ha₁, ha₂, hb₁, hb₂, _, _⟩ := sides e
    have hne : (endpointPair e).1 ≠ (endpointPair e).2 :=
      (by decide : ∀ e : Fin 3, (endpointPair e).1 ≠ (endpointPair e).2) e
    refine ⟨?_, ?_⟩
    · rw [ha, ha, spanPair _ _ _ ?_ ha₁ ha₂]
      exact fun h => hne (a.injective ((ha _).trans ((congrArg rep h).trans (ha _).symm)))
    · rw [hb, hb, spanPair _ _ _ ?_ hb₁ hb₂]
      exact fun h => hne (b.injective ((hb _).trans ((congrArg rep h).trans (hb _).symm)))
  have hdifferent (i j : Fin 3) (hij : i ≠ j) :
      Submodule.span F ({a i, a j} : Set (Fin 3 → F)) ≠
        Submodule.span F ({b i, b j} : Set (Fin 3 → F)) := by
    obtain ⟨e, he | he⟩ := pair_in_edge_table i j hij
    · have hA := (axes e).1
      have hB := (axes e).2
      rw [he] at hA hB
      rw [hA, hB]
      exact fun h => (sides e).1 (lines.injective (Subtype.ext h))
    · have hA := (axes e).1
      have hB := (axes e).2
      rw [he, Set.pair_comm] at hA hB
      rw [hA, hB]
      exact fun h => (sides e).1 (lines.injective (Subtype.ext h))
  obtain ⟨axis, hf, hAxis⟩ := desargues_axis_of_bases a b (rep center) hjoin hvertices hcenter hdifferent
  obtain ⟨l, hl⟩ := lines.surjective ⟨LinearMap.ker axis, coordinate_dual_kernel_rank axis hf⟩
  have axisSubspace : (lines l).val = LinearMap.ker axis := congrArg Subtype.val hl
  have onAxis (e : Fin 3) : incident (edgePoint e) l := by
    obtain ⟨_, _, _, _, _, hA, hB⟩ := sides e
    have hne : (endpointPair e).1 ≠ (endpointPair e).2 :=
      (by decide : ∀ e : Fin 3, (endpointPair e).1 ≠ (endpointPair e).2) e
    apply (incidences _ _).mpr
    rw [axisSubspace, LinearMap.mem_ker]
    exact (hAxis _ _ hne).2 _ ((axes e).1 ▸ (incidences _ _).mp hA)
      ((axes e).2 ▸ (incidences _ _).mp hB)
  exact no_axis l ⟨onAxis 0, onAxis 1, onAxis 2⟩

end MathLibrary.Geometry.Dickson
