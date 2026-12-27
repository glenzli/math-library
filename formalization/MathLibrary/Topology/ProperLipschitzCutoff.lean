import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Explicit metric cutoff with compact topological support
-/

open Set Metric Function Topology

namespace MathLibrary.Topology.ProperLipschitzCutoff

variable {X : Type*} [MetricSpace X]

/-- The explicitly scaled cutoff of the textbook. Empty sets are treated
by the zero function separately. -/
noncomputable def cutoff (C : Set X) (δ : ℝ) (x : X) : ℝ :=
  max 0 (1 - infDist x C / δ)

private theorem closed_neighborhood_eq {C : Set X} (hne : C.Nonempty) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    {x : X | infDist x C ≤ δ} = cthickening δ C := by
  ext x
  rw [mem_cthickening_iff]
  exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) hδ).symm

/-- Math Workspace anchor: h-8e25f96b91ebfd19
The cutoff has values in the unit interval, equals one on the given set,
and has Lipschitz constant at most the reciprocal of the chosen scale. -/
theorem cutoff_readings (C : Set X) {δ : ℝ} (hδ : 0 < δ) :
    (∀ x, 0 ≤ cutoff C δ x ∧ cutoff C δ x ≤ 1) ∧
      (∀ x ∈ C, cutoff C δ x = 1) ∧
      LipschitzWith (Real.toNNReal (1 / δ)) (cutoff C δ) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
    have hn : 0 ≤ infDist x C / δ := div_nonneg infDist_nonneg hδ.le
    linarith
  · intro x hx
    simp [cutoff,infDist_zero_of_mem hx]
  · have h : LipschitzWith (Real.toNNReal (1 / δ)) (fun x : X => 1 - infDist x C / δ) := by
      apply LipschitzWith.of_le_add_mul' (1 / δ)
      intro x y
      have hxy := (lipschitz_infDist_pt C).le_add_mul y x
      simp only [NNReal.coe_one,one_mul,dist_comm y x] at hxy
      have hdiv := div_le_div_of_nonneg_right hxy hδ.le
      rw [add_div] at hdiv
      rw [one_div_mul_eq_div]
      linarith
    exact h.const_max 0

/-- Math Workspace anchor: h-8e25f96b91ebfd19
The actual topological support lies in the closed distance neighborhood.
The compact-support conclusion follows in proper metric spaces. -/
theorem cutoff_support [ProperSpace X] {C : Set X} (hC : IsCompact C)
    (hne : C.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (cutoff C δ) ∧
      tsupport (cutoff C δ) ⊆ {x | infDist x C ≤ δ} := by
  have hs : tsupport (cutoff C δ) ⊆ {x | infDist x C ≤ δ} := by
    apply closure_minimal _ (isClosed_le (continuous_infDist_pt C) continuous_const)
    intro x hx
    change cutoff C δ x ≠ 0 at hx
    change infDist x C ≤ δ
    by_contra hn
    have hd : 1 ≤ infDist x C / δ := (le_div_iff₀ hδ).mpr (by linarith)
    exact hx (max_eq_left (by linarith : 1 - infDist x C / δ ≤ 0))
  have hc : IsCompact {x : X | infDist x C ≤ δ} := by
    rw [closed_neighborhood_eq hne hδ.le]
    exact hC.cthickening
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,hs⟩

/-- Math Workspace anchor: h-8e25f96b91ebfd19
A scale can be chosen so that even the entire closed distance neighborhood,
and hence the cutoff's actual compact topological support, is inside an
arbitrary prescribed open set containing the compact set. -/
theorem cutoff_support_inside [ProperSpace X] {C U : Set X}
    (hC : IsCompact C) (hne : C.Nonempty) (hU : IsOpen U) (hsub : C ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧
      HasCompactSupport (cutoff C δ) ∧
      tsupport (cutoff C δ) ⊆ {x | infDist x C ≤ δ} ∧
      {x | infDist x C ≤ δ} ⊆ U ∧
      (∀ x, 0 ≤ cutoff C δ x ∧ cutoff C δ x ≤ 1) ∧
      (∀ x ∈ C, cutoff C δ x = 1) ∧
      LipschitzWith (Real.toNNReal (1 / δ)) (cutoff C δ) := by
  obtain ⟨δ,hδ,hδU⟩ := hC.exists_cthickening_subset_open hU hsub
  obtain ⟨hc,hs⟩ := cutoff_support hC hne hδ
  obtain ⟨hb,h1,hl⟩ := cutoff_readings C hδ
  refine ⟨δ,hδ,hc,hs,?_,hb,h1,hl⟩
  rwa [closed_neighborhood_eq hne hδ.le]

end MathLibrary.Topology.ProperLipschitzCutoff
