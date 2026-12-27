import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyGapPolynomialComparison
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.MetricSpace.Infsep

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Filter Polynomial Set
open scoped ENNReal Topology

private theorem jetTaylor_eq_polynomial_iteratedDeriv {m j : ℕ} {E : Set ℝ}
    {f : ℕ → ℝ → ℝ} {P : Polynomial ℝ} (hDegree : P.natDegree ≤ m)
    (hData : ∀ j ≤ m, EqOn (f j) (iteratedDeriv j P.eval) E)
    (hj : j ≤ m) {p : ℝ} (hp : p ∈ E) (x : ℝ) :
    jetTaylor m j f p x = iteratedDeriv j P.eval x := by
  rw [jetTaylor, iteratedDeriv_polynomial_eval_recenter hDegree hj p x]
  apply Finset.sum_congr rfl
  intro k hk
  have hOrder := Finset.mem_range.mp hk
  rw [hData (j + k) (by omega) hp]

/-- At each center in the data set the jet polynomial is the original polynomial. -/
theorem jetPolynomial_eq_of_polynomial_data {m : ℕ} {E : Set ℝ} {f : ℕ → ℝ → ℝ}
    {P : Polynomial ℝ} (hDegree : P.natDegree ≤ m)
    (hData : ∀ j ≤ m, EqOn (f j) (iteratedDeriv j P.eval) E) {p : ℝ} (hp : p ∈ E) :
    jetPolynomial m f p = P := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono ?_)
  intro x _
  calc
    (jetPolynomial m f p).eval x = jetTaylor m 0 f p x := by
      simpa only [iteratedDeriv_zero] using
        iteratedDeriv_jetPolynomial_eq_jetTaylor (Nat.zero_le m) f p x
    _ = P.eval x := by
      simpa only [iteratedDeriv_zero] using
        jetTaylor_eq_polynomial_iteratedDeriv hDegree hData (Nat.zero_le m) hp x

/-- Polynomial jet data of the given degree have zero remainder modulus at every scale.

Math Workspace anchor: h-5ff433c1abe05556
-/
theorem jetRemainderModulus_eq_zero_of_polynomial_data {m : ℕ} {E : Set ℝ}
    {f : ℕ → ℝ → ℝ} {P : Polynomial ℝ} (hDegree : P.natDegree ≤ m)
    (hData : ∀ j ≤ m, EqOn (f j) (iteratedDeriv j P.eval) E) (r : ℝ) :
    jetRemainderModulus m E f r = 0 := by
  refine le_antisymm (jetRemainderModulus_le_iff.mpr ?_) bot_le
  intro p hp q hq j hj _ _
  rw [jetRemainderRatio, jetTaylor_eq_polynomial_iteratedDeriv hDegree hData hj hp q,
    hData j hj hq, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]

/-- Every jet on a finite set has zero remainder modulus below a positive scale. -/
theorem finite_jetRemainderModulus_eq_zero_below {E : Set ℝ} (hE : E.Finite)
    (m : ℕ) (f : ℕ → ℝ → ℝ) :
    ∃ δ > 0, ∀ r < δ, jetRemainderModulus m E f r = 0 := by
  have hIsolation : ∃ δ > 0, ∀ p ∈ E, ∀ q ∈ E, p ≠ q → δ ≤ |q - p| := by
    by_cases hNontrivial : E.Nontrivial
    · refine ⟨E.infsep, hE.infsep_pos_iff_nontrivial.mpr hNontrivial, ?_⟩
      intro p hp q hq hpq
      simpa only [Real.dist_eq] using infsep_le_dist_of_mem hq hp hpq.symm
    · have hSingle : E.Subsingleton := not_nontrivial_iff.mp hNontrivial
      refine ⟨1, zero_lt_one, fun p hp q hq hpq => ?_⟩
      exact (hpq (hSingle hp hq)).elim
  obtain ⟨δ, hδ, hDistance⟩ := hIsolation
  refine ⟨δ, hδ, fun r hr => le_antisymm (jetRemainderModulus_le_iff.mpr ?_) bot_le⟩
  intro p hp q hq _ _ hPos hNear
  have hpq : p ≠ q := by
    intro hEq
    subst q
    simp at hPos
  exact (hr.not_ge ((hDistance p hp q hq hpq).trans hNear)).elim

/-- Every finite jet satisfies the right-limit Whitney compatibility condition.

Math Workspace anchor: h-5ff433c1abe05556
-/
theorem finite_jetRemainderModulus_tendsto_zero {E : Set ℝ} (hE : E.Finite)
    (m : ℕ) (f : ℕ → ℝ → ℝ) :
    Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨δ, hδ, hZero⟩ := finite_jetRemainderModulus_eq_zero_below hE m f
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  exact (hZero r hr).symm

end MathLibrary.Analysis.WhitneyFiniteOrder
