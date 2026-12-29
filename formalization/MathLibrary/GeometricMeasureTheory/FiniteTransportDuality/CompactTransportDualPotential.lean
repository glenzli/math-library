import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # The bounded Lipschitz potential from finitely many transport prices -/

open Finset
open scoped BigOperators NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {X I J : Type*} [MetricSpace X]

private def compactTransportPriceCone (L : ℝ≥0) (p : I → X) (u : I → ℝ)
    (z : X) : Option I → ℝ
  | none => -1
  | some i => 1 - u i - (L : ℝ) * dist (p i) z

private def compactTransportPriceEnvelope [Fintype I] (L : ℝ≥0) (p : I → X)
    (u : I → ℝ) (z : X) : ℝ :=
  (univ : Finset (Option I)).sup' univ_nonempty (compactTransportPriceCone L p u z)

private theorem priceCone_le_priceEnvelope [Fintype I] (L : ℝ≥0) (p : I → X) (u : I → ℝ)
    (z : X) (i : Option I) :
    compactTransportPriceCone L p u z i ≤ compactTransportPriceEnvelope L p u z :=
  le_sup' _ (mem_univ i)

private theorem priceEnvelope_le_of_priceCone_le [Fintype I] (L : ℝ≥0) (p : I → X)
    (u : I → ℝ) (z : X) {a : ℝ} (ha : ∀ i, compactTransportPriceCone L p u z i ≤ a) :
    compactTransportPriceEnvelope L p u z ≤ a :=
  sup'_le _ _ fun i _ => ha i

/-- Take the upper envelope of the source price cones and of the constant
function minus one, then cap it at one. The added constant also defines the
potential when the source index type is empty. -/
def compactTransportDualPotential [Fintype I] (L : ℝ≥0) (p : I → X) (u : I → ℝ)
    (z : X) : ℝ :=
  min 1 (compactTransportPriceEnvelope L p u z)

/-- With a nonempty source list this is the finite maximum formula (34.5).

Math Workspace anchor: h-75ba7ae044a0ddd2
-/
theorem compact_transport_dual_potential_eq_max_formula [Fintype I] [Nonempty I]
    (L : ℝ≥0) (p : I → X) (u : I → ℝ) (z : X) :
    compactTransportDualPotential L p u z =
      min 1 (max (-1) (univ.sup' univ_nonempty
        (fun i => 1 - u i - (L : ℝ) * dist (p i) z))) := by
  unfold compactTransportDualPotential
  apply congrArg (min 1)
  apply le_antisymm
  · apply priceEnvelope_le_of_priceCone_le
    intro i
    cases i with
    | none => exact le_max_left _ _
    | some i =>
      have hi := le_sup' (fun k : I => 1 - u k - (L : ℝ) * dist (p k) z) (mem_univ i)
      exact hi.trans (le_max_right _ _)
  · refine max_le (priceCone_le_priceEnvelope L p u z none) ?_
    exact sup'_le _ _ fun i _ => priceCone_le_priceEnvelope L p u z (some i)

theorem compact_transport_dual_potential_lipschitz [Fintype I] (L : ℝ≥0)
    (p : I → X) (u : I → ℝ) : LipschitzWith L (compactTransportDualPotential L p u) := by
  have hCone (i : Option I) :
      LipschitzWith L (fun z => compactTransportPriceCone L p u z i) := by
    cases i with
    | none => exact (LipschitzWith.const (-1 : ℝ)).weaken (zero_le L)
    | some i =>
      apply LipschitzWith.of_le_add_mul L
      intro x y
      have hTriangle := mul_le_mul_of_nonneg_left (dist_triangle (p i) x y) L.coe_nonneg
      rw [mul_add] at hTriangle
      simp only [compactTransportPriceCone]
      linarith
  have hEnvelope : LipschitzWith L (compactTransportPriceEnvelope L p u) := by
    apply LipschitzWith.of_le_add_mul L
    intro x y
    apply priceEnvelope_le_of_priceCone_le
    intro i
    exact ((hCone i).le_add_mul x y).trans
      (add_le_add (priceCone_le_priceEnvelope L p u y i) le_rfl)
  exact hEnvelope.const_min 1

theorem abs_compact_transport_dual_potential_le_one [Fintype I] (L : ℝ≥0) (p : I → X)
    (u : I → ℝ) (z : X) : |compactTransportDualPotential L p u z| ≤ 1 :=
  abs_le.mpr ⟨le_min (by norm_num) (priceCone_le_priceEnvelope L p u z none), min_le_left _ _⟩

theorem one_sub_le_compact_transport_dual_potential [Fintype I] (L : ℝ≥0) (p : I → X)
    (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (i : I) :
    1 - u i ≤ compactTransportDualPotential L p u (p i) := by
  refine le_min (sub_le_self _ (hu i)) ?_
  simpa only [compactTransportPriceCone, dist_self, mul_zero, sub_zero] using
    priceCone_le_priceEnvelope L p u (p i) (some i)

theorem compact_transport_dual_potential_le_sub_one [Fintype I] (L : ℝ≥0) (p : I → X)
    (q : J → X) (u : I → ℝ) (v : J → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hFeasible : ∀ i j, 2 - (L : ℝ) * dist (p i) (q j) ≤ u i + v j) (j : J) :
    compactTransportDualPotential L p u (q j) ≤ v j - 1 := by
  refine (min_le_right _ _).trans ?_
  apply priceEnvelope_le_of_priceCone_le
  intro i
  cases i with
  | none =>
    change -1 ≤ v j - 1
    linarith [hv j]
  | some i =>
    simp only [compactTransportPriceCone]
    linarith [hFeasible i j]

theorem compact_transport_dual_potential_eq_neg_one_of_isEmpty [Fintype I] [IsEmpty I]
    (L : ℝ≥0) (p : I → X) (u : I → ℝ) (z : X) :
    compactTransportDualPotential L p u z = -1 := by
  apply le_antisymm _ (abs_le.mp (abs_compact_transport_dual_potential_le_one L p u z)).1
  refine (min_le_right _ _).trans ?_
  apply priceEnvelope_le_of_priceCone_le
  intro i
  cases i with
  | none => exact le_rfl
  | some i => exact isEmptyElim i

/-- Nonnegative endpoint masses convert the pointwise inequalities into a
lower bound on the signed atomic action of the potential. -/
theorem compact_transport_dual_potential_weighted_bound [Fintype I] [Fintype J]
    (L : ℝ≥0) (p : I → X) (q : J → X) (u : I → ℝ) (v : J → ℝ)
    (a : I → ℝ) (b : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hFeasible : ∀ i j, 2 - (L : ℝ) * dist (p i) (q j) ≤ u i + v j)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    (∑ i, a i) + (∑ j, b j) - (∑ i, a i * u i) - (∑ j, b j * v j) ≤
      (∑ i, a i * compactTransportDualPotential L p u (p i)) -
        (∑ j, b j * compactTransportDualPotential L p u (q j)) := by
  have hSource :
      (∑ i, a i) - (∑ i, a i * u i) ≤
        ∑ i, a i * compactTransportDualPotential L p u (p i) := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left
      (one_sub_le_compact_transport_dual_potential L p u hu i) (ha i)
  have hTarget :
      (∑ j, b j * compactTransportDualPotential L p u (q j)) ≤
        (∑ j, b j * v j) - (∑ j, b j) := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left
      (compact_transport_dual_potential_le_sub_one L p q u v hv hFeasible j) (hb j)
  linarith

end MathLibrary.GeometricMeasureTheory
