import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact finite clopen splitting

Split a nonempty clopen into two by separating two different points
with the actual clopen basis. Given a partition, split exactly one
member, thereby adding exactly one nonempty piece without enlarging
any existing piece. Iterate to any prescribed larger positive count.
-/

open Set Filter Topology TopologicalSpace Metric
open scoped Function

namespace MathLibrary.Topology.ExactClopenSplitting

variable {X : Type*} [MetricSpace X]
  (hZ : IsTopologicalBasis {U : Set X | IsClopen U})
  (hNo : ∀ x : X, ¬ IsOpen ({x} : Set X))

def IsClopenPartition {ι : Type*} (A : Set X) (P : ι → Set X) : Prop :=
  (∀ i, (P i).Nonempty ∧ IsClopen (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = A

include hZ hNo

/-- Math Workspace anchor: h-568ce128445e0fe7 every nonempty clopen can be split into two nonempty clopen pieces. -/
theorem exists_clopen_split {A : Set X} (hA : IsClopen A) (hAn : A.Nonempty) :
    ∃ V : Set X, V ⊆ A ∧ V.Nonempty ∧ IsClopen V ∧
      (A \ V).Nonempty ∧ IsClopen (A \ V) := by
  classical
  obtain ⟨x,hx⟩ := hAn
  have hns : ¬ A ⊆ {x} := by
    intro hs
    have he : A = {x} := le_antisymm hs (singleton_subset_iff.mpr hx)
    exact hNo x (he ▸ hA.isOpen)
  obtain ⟨y,hy,hyn⟩ := not_subset.mp hns
  have hxy : x ≠ y := fun h => hyn (by simp [h])
  have hopen : IsOpen (A \ {y}) := hA.isOpen.sdiff isClosed_singleton
  have hmem : x ∈ A \ {y} := ⟨hx,by simpa using hxy⟩
  obtain ⟨V,hVcl,hxV,hVsub⟩ := hZ.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  have hVy : y ∉ V := fun hyV => (hVsub hyV).2 (mem_singleton y)
  exact ⟨V,hVsub.trans diff_subset,⟨x,hxV⟩,hVcl,⟨y,hy,hVy⟩,hA.diff hVcl⟩

private theorem refine_succ {A : Set X} {m : ℕ} (hm : 0 < m)
    {P : Fin m → Set X} (hP : IsClopenPartition A P) :
    ∃ Q : Fin (m+1) → Set X, IsClopenPartition A Q ∧ ∀ j, ∃ i, Q j ⊆ P i := by
  classical
  let i₀ : Fin m := ⟨0,hm⟩
  obtain ⟨V,hVsub,hVne,hVcl,hWne,hWcl⟩ :=
    exists_clopen_split hZ hNo (hP.1 i₀).2 (hP.1 i₀).1
  let W := P i₀ \ V
  have hWsub : W ⊆ P i₀ := diff_subset
  have hVW : Disjoint V W := Set.disjoint_left.mpr fun _ hx hw => hw.2 hx
  let R : Option (Fin m) → Set X
    | none => W
    | some i => if i = i₀ then V else P i
  have hRsub (i : Option (Fin m)) : R i ⊆ P (i.getD i₀) := by
    cases i with
    | none => exact hWsub
    | some i =>
      by_cases hi : i = i₀
      · subst i; simpa [R] using hVsub
      · simp [R,hi]
  have hRcl (i : Option (Fin m)) : (R i).Nonempty ∧ IsClopen (R i) := by
    cases i with
    | none => exact ⟨hWne,hWcl⟩
    | some i => by_cases hi : i = i₀ <;> simp [R,hi,hVne,hVcl, hP.1 i]
  have hRd : Pairwise (Disjoint on R) := by
    intro a b hab
    change Disjoint (R a) (R b)
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some j =>
        by_cases hj : j = i₀
        · subst j; simpa [R] using hVW.symm
        · exact (hP.2.1 (fun h => hj h.symm)).mono (hRsub none) (hRsub (some j))
    | some i =>
      cases b with
      | none =>
        by_cases hi : i = i₀
        · subst i; simpa [R] using hVW
        · exact (hP.2.1 hi).mono (hRsub (some i)) (hRsub none)
      | some j =>
        exact (hP.2.1 (fun hij => hab (congrArg some hij))).mono (hRsub (some i)) (hRsub (some j))
  have hRcov : (⋃ i, R i) = A := by
    apply le_antisymm
    · exact (iUnion_subset fun i => (hRsub i).trans (subset_iUnion P _)).trans hP.2.2.subset
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hP.2.2.symm ▸ hx)
      by_cases h : i = i₀
      · subst i
        by_cases hxV : x ∈ V
        · exact mem_iUnion.mpr ⟨some i₀,by simpa [R] using hxV⟩
        · exact mem_iUnion.mpr ⟨none,show x ∈ W from ⟨hi,hxV⟩⟩
      · exact mem_iUnion.mpr ⟨some i,by simpa [R,h] using hi⟩
  let e : Fin (m+1) ≃ Option (Fin m) := finSuccEquiv' 0
  let Q : Fin (m+1) → Set X := R ∘ e
  refine ⟨Q,⟨fun j => hRcl (e j),fun a b hab => hRd (fun he => hab (e.injective he)),?_⟩,?_⟩
  · exact (e.surjective.iUnion_comp R).trans hRcov
  · intro j
    exact ⟨(e j).getD i₀,hRsub (e j)⟩

/-- Math Workspace anchor: h-568ce128445e0fe7 any given finite nonempty clopen partition can be refined
to exactly k pieces for every larger finite cardinal. -/
theorem exists_refinement_exact_card {A : Set X} {m k : ℕ} (hm : 0 < m)
    (hmk : m ≤ k) {P : Fin m → Set X} (hP : IsClopenPartition A P) :
    ∃ Q : Fin k → Set X, IsClopenPartition A Q ∧ ∀ j, ∃ i, Q j ⊆ P i := by
  induction k, hmk using Nat.le_induction with
  | base => exact ⟨P,hP,fun j => ⟨j,Subset.rfl⟩⟩
  | succ n hmn ih =>
    obtain ⟨Q,hQ,hsub⟩ := ih
    obtain ⟨R,hR,hRsub⟩ := refine_succ hZ hNo (hm.trans_le hmn) hQ
    refine ⟨R,hR,fun j => ?_⟩
    obtain ⟨i,hi⟩ := hRsub j
    obtain ⟨a,ha⟩ := hsub i
    exact ⟨a,hi.trans ha⟩

/-- Math Workspace anchor: h-568ce128445e0fe7 arbitrary prescribed positive number of actual nonempty clopen cells. -/
theorem exists_exact_clopen_partition {A : Set X} (hA : IsClopen A) (hAn : A.Nonempty)
    {m : ℕ} (hm : 0 < m) :
    ∃ P : Fin m → Set X, IsClopenPartition A P := by
  have hP : IsClopenPartition A (fun _ : Fin 1 => A) :=
    ⟨fun _ => ⟨hAn,hA⟩,fun i j hij => (hij (Subsingleton.elim i j)).elim,by
      ext x
      exact ⟨fun h => (mem_iUnion.mp h).choose_spec, fun h => mem_iUnion.mpr ⟨0,h⟩⟩⟩
  obtain ⟨Q,hQ,_⟩ := exists_refinement_exact_card hZ hNo (by decide : 0<1) hm hP
  exact ⟨Q,hQ⟩

/-- Math Workspace anchor: h-568ce128445e0fe7

 The refinement preserves a strict diameter bound on every old piece. -/
theorem exists_refinement_exact_small {A : Set X} {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k)
    {P : Fin m → Set X} (hP : IsClopenPartition A P) {ε : ℝ}
    (hsmall : ∀ i, Bornology.IsBounded (P i) ∧ Metric.diam (P i) < ε) :
    ∃ Q : Fin k → Set X, IsClopenPartition A Q ∧
      (∀ j, ∃ i, Q j ⊆ P i) ∧
      ∀ j, Bornology.IsBounded (Q j) ∧ Metric.diam (Q j) < ε := by
  obtain ⟨Q,hQ,hsub⟩ := exists_refinement_exact_card hZ hNo hm hmk hP
  refine ⟨Q,hQ,hsub,fun j => ?_⟩
  obtain ⟨i,hi⟩ := hsub j
  exact ⟨(hsmall i).1.subset hi,(Metric.diam_mono hi (hsmall i).1).trans_lt (hsmall i).2⟩

end MathLibrary.Topology.ExactClopenSplitting
