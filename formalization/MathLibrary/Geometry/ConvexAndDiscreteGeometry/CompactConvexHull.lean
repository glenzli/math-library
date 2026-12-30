import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators

noncomputable section

/--
The combination map on `d + 1` coefficients and `d + 1` points in the coordinate space.
Math Workspace anchor: h-3217c5adfdb949f5
-/
def simplexCombination {d : ℕ} (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Fin d → ℝ)) :
    Fin d → ℝ := ∑ i, p.1 i • p.2 i

/--
The coefficient simplex times the `d + 1`-fold Cartesian product of the generating set.
Math Workspace anchor: h-3217c5adfdb949f5
-/
def simplexCombinationDomain {d : ℕ} (K : Set (Fin d → ℝ)) :
    Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → Fin d → ℝ)) :=
  stdSimplex ℝ (Fin (d + 1)) ×ˢ univ.pi (fun _ => K)

/--
The map is continuous jointly in the weights and the chosen points.
Math Workspace anchor: h-3217c5adfdb949f5
-/
theorem continuous_simplexCombination (d : ℕ) : Continuous (@simplexCombination d) := by
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

private theorem sum_over_embedding {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (e : ι ↪ κ) (f : κ → M) (hf : ∀ j ∉ range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc
    _ = ∑ j ∈ (Finset.univ : Finset ι).map e, f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hf j
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    _ = _ := Finset.sum_map _ _ _

/--
Carathéodory's representation fills the `d + 1` slots by padding with zero weights.
Math Workspace anchor: h-3217c5adfdb949f5
-/
theorem convexHull_eq_simplexCombination_image {d : ℕ} {K : Set (Fin d → ℝ)} (hK : K.Nonempty) :
    convexHull ℝ K = simplexCombination '' simplexCombinationDomain K := by
  classical
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨ι, _, z, w, hz, hi, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin (d + 1)) := by
      have hbound := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      simpa [Module.finrank_fintype_fun_eq_card] using hbound
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨z₀, hz₀⟩ := hK
    let W := Function.extend e w (fun _ => 0)
    let Z := Function.extend e z (fun _ => z₀)
    have hW (i) : W (e i) = w i := e.injective.extend_apply _ _ _
    have hZ (i) : Z (e i) = z i := e.injective.extend_apply _ _ _
    have hW₀ (j) (hj : j ∉ range e) : W j = 0 := Function.extend_apply' _ _ _ hj
    refine ⟨(W, Z), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro j
      change 0 ≤ W j
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hW]
        exact (hw i).le
      · simp [hW₀ j hj]
    · change ∑ j, W j = 1
      rw [sum_over_embedding e W hW₀]
      simpa only [hW] using hsum
    · apply mem_univ_pi.mpr
      intro j
      change Z j ∈ K
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hZ]
        exact hz (mem_range_self i)
      · have he : Z j = z₀ := Function.extend_apply' _ _ _ hj
        exact he.symm ▸ hz₀
    · change (∑ j, W j • Z j) = x
      rw [sum_over_embedding e (fun j => W j • Z j) (fun j hj => by simp [hW₀ j hj])]
      simpa only [hW, hZ] using hx
  · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (mem_univ_pi.mp hz) rfl

/--
The coefficient simplex and the finite product of the compact point set form a compact domain.
Math Workspace anchor: h-3217c5adfdb949f5
-/
theorem isCompact_simplexCombinationDomain {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    IsCompact (simplexCombinationDomain K) :=
  (isCompact_stdSimplex ℝ (Fin (d + 1))).prod (isCompact_univ_pi fun _ => hK)

/--
The hull of a nonempty compact set is compact by its fixed-slot simplex representation.
Math Workspace anchor: h-3217c5adfdb949f5
-/
theorem isCompact_convexHull_of_simplexCombination {d : ℕ} {K : Set (Fin d → ℝ)}
    (hne : K.Nonempty) (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  rw [convexHull_eq_simplexCombination_image hne]
  exact (isCompact_simplexCombinationDomain hK).image (continuous_simplexCombination d)

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
