import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Clopen
import Mathlib.Order.Disjointed
import Mathlib.Logic.Denumerable

/-!
# Countably infinite small clopen partitions

In a complete separable metric space with a clopen basis and no point having
a compact neighborhood, every nonempty clopen set admits a genuinely
countably infinite partition into nonempty clopens of arbitrarily small
diameter. We use the standard Lindelöf and finite-prefix disjointing lemmas,
and prove that the surviving nonempty pieces are infinite by contradicting
the failure of total boundedness.
-/

open Set Filter Topology TopologicalSpace Metric
open scoped Function

namespace MathLibrary.Topology.CountablyInfiniteClopenPartition

variable {X : Type*} [MetricSpace X]

private theorem disjointed_clopen (W : ℕ → Set X) (hW : ∀ n, IsClopen (W n))
    (n : ℕ) : IsClopen (disjointed W n) := by
  rw [disjointed_apply]
  change IsClopen (W n \ (Finset.Iio n).sup W)
  rw [Finset.sup_eq_iSup]
  exact (hW n).diff (isClopen_biUnion_finset (fun i _ => hW i))

/-- Math Workspace anchor: h-64c4fb58a7685e8a

 the pieces are genuinely indexed by all natural numbers,
with each piece nonempty and clopen, bounded and of strictly small diameter.
Pairwise disjointness and exact covering then ensure no repetitions. -/
theorem exists_countablyInfinite_clopen_partition [CompleteSpace X] [SeparableSpace X]
    (hZ : IsTopologicalBasis {U : Set X | IsClopen U})
    (hNo : ∀ (x : X) (K : Set X), K ∈ 𝓝 x → ¬ IsCompact K)
    {A : Set X} (hA : IsClopen A) (hAn : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ → Set X, (∀ n, (P n).Nonempty ∧ IsClopen (P n) ∧
      Bornology.IsBounded (P n) ∧ Metric.diam (P n) < ε) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, P n) = A := by
  classical
  have hAc : ¬ IsCompact A := by
    obtain ⟨x,hx⟩ := hAn
    exact hNo x A (hA.isOpen.mem_nhds hx)
  have hAt : ¬ TotallyBounded A := fun ht => hAc (ht.isCompact_of_isComplete hA.isClosed.isComplete)
  have hex : ∃ η : ℝ, 0 < η ∧ ¬ ∃ t : Set X, t.Finite ∧ A ⊆ ⋃ y ∈ t, ball y η := by
    by_contra hn
    apply hAt
    rw [Metric.totallyBounded_iff]
    intro η hη
    by_contra ht
    exact hn ⟨η,hη,ht⟩
  obtain ⟨η,hη,hηcover⟩ := hex
  let r := min η ε / 4
  have hr : 0 < r := div_pos (lt_min hη hε) (by norm_num)
  have hrη : 2*r < η := by
    dsimp [r]
    have hm := min_le_left η ε
    linarith [lt_min hη hε]
  have hrε : 2*r < ε := by
    dsimp [r]
    have hm := min_le_right η ε
    linarith [lt_min hη hε]
  have hChoose (x : A) : ∃ U : Set X, IsClopen U ∧ x.val ∈ U ∧ U ⊆ A ∩ ball x.val r :=
    hZ.mem_nhds_iff.mp (inter_mem (hA.isOpen.mem_nhds x.2) (ball_mem_nhds _ hr))
  choose U hUcl hxU hUsub using hChoose
  have hUcover : A ⊆ ⋃ x : A, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, hxU ⟨x,hx⟩⟩
  letI : Nonempty A := hAn.to_subtype
  obtain ⟨f,hf⟩ :=
    (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover U
      (fun x => (hUcl x).isOpen) hUcover
  let W : ℕ → Set X := fun n => U (f n)
  let V : ℕ → Set X := disjointed W
  have hVcl (n : ℕ) : IsClopen (V n) :=
    disjointed_clopen W (fun m => hUcl (f m)) n
  have hVD : Pairwise (Disjoint on V) := disjoint_disjointed W
  have hVsubBall (n : ℕ) : V n ⊆ ball (f n).val r :=
    (disjointed_subset W n).trans ((hUsub (f n)).trans inter_subset_right)
  have hVbounded (n : ℕ) : Bornology.IsBounded (V n) := isBounded_ball.subset (hVsubBall n)
  have hVdiam (n : ℕ) : Metric.diam (V n) ≤ 2*r :=
    (Metric.diam_mono (hVsubBall n) isBounded_ball).trans (Metric.diam_ball hr.le)
  have hVcover : (⋃ n, V n) = A := by
    rw [show (⋃ n, V n) = ⋃ n, W n from iUnion_disjointed]
    exact le_antisymm (iUnion_subset fun n => (hUsub (f n)).trans inter_subset_left) hf
  let I : Set ℕ := {n | (V n).Nonempty}
  have hIinf : I.Infinite := by
    intro hIfin
    letI : Finite I := hIfin.to_subtype
    let c : I → X := fun n => n.property.some
    let t : Set X := range c
    have ht : t.Finite := finite_range c
    apply hηcover
    refine ⟨t,ht,?_⟩
    intro x hx
    obtain ⟨n,hxn⟩ := mem_iUnion.mp (hVcover.symm ▸ hx)
    let i : I := ⟨n,⟨x,hxn⟩⟩
    have hc : c i ∈ V n := i.property.some_mem
    have hd : dist x (c i) < η :=
      ((dist_le_diam_of_mem (hVbounded n) hxn hc).trans (hVdiam n)).trans_lt hrη
    exact mem_iUnion.mpr ⟨c i, mem_iUnion.mpr ⟨mem_range_self i, mem_ball.mpr hd⟩⟩
  letI : Infinite I := hIinf.to_subtype
  let e : ℕ ≃ I := (nonempty_equiv_of_countable (α := ℕ) (β := I)).some
  let P : ℕ → Set X := fun n => V (e n).val
  refine ⟨P, fun n => ⟨(e n).property, hVcl _, hVbounded _, (hVdiam _).trans_lt hrε⟩, ?_, ?_⟩
  · intro i j hij
    exact hVD (fun h => hij (e.injective (Subtype.ext h)))
  · apply le_antisymm
    · rw [← hVcover]
      exact iUnion_subset (fun n => subset_iUnion V (e n).val)
    · rw [← hVcover]
      intro x hx
      obtain ⟨n,hxn⟩ := mem_iUnion.mp hx
      let i : I := ⟨n,⟨x,hxn⟩⟩
      refine mem_iUnion.mpr ⟨e.symm i, ?_⟩
      change x ∈ V (e (e.symm i)).val
      rw [e.apply_symm_apply]
      exact hxn

end MathLibrary.Topology.CountablyInfiniteClopenPartition
