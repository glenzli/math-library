import MathLibrary.Analysis.WhitneyReciprocalExamples
import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyJetDefs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace MathLibrary.Analysis.Whitney

open Filter Set WhitneyFiniteOrder
open scoped ENNReal Topology

/-- The values and first derivatives are zero, and the second derivatives are one. -/
def reciprocalSecondOrderJet (j : ℕ) (_ : ℝ) : ℝ := if j = 2 then 1 else 0

theorem reciprocalSecondOrderJet_continuousOn (j : ℕ) :
    ContinuousOn (reciprocalSecondOrderJet j) reciprocalWhitneySet :=
  continuous_const.continuousOn

/-- The three Taylor readouts of the second-order jet based at `p`. -/
theorem reciprocalSecondOrderJet_taylor (p x : ℝ) :
    jetTaylor 2 0 reciprocalSecondOrderJet p x = (x - p) ^ 2 / 2 ∧
      jetTaylor 2 1 reciprocalSecondOrderJet p x = x - p ∧
      jetTaylor 2 2 reciprocalSecondOrderJet p x = 1 := by
  norm_num [jetTaylor, Finset.sum_range_succ, reciprocalSecondOrderJet]
  ring

/-- The normalized zeroth and first remainders are respectively `1/2` and `1`
at every pair of distinct points, including zero and every reciprocal node. -/
theorem reciprocalSecondOrderJet_remainderRatios {p q : ℝ} (hpq : p ≠ q) :
    jetRemainderRatio 2 0 reciprocalSecondOrderJet p q = 1 / 2 ∧
      jetRemainderRatio 2 1 reciprocalSecondOrderJet p q = 1 ∧
      jetRemainderRatio 2 2 reciprocalSecondOrderJet p q = 0 := by
  obtain ⟨h0, h1, h2⟩ := reciprocalSecondOrderJet_taylor p q
  have hDist : |q - p| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hpq.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [jetRemainderRatio, h0, show reciprocalSecondOrderJet 0 q = 0 by rfl,
      zero_sub, abs_neg, abs_div, abs_pow, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    change (|q - p| ^ 2 / 2) / |q - p| ^ 2 = 1 / 2
    field_simp [pow_ne_zero 2 hDist]
  · rw [jetRemainderRatio, h1, show reciprocalSecondOrderJet 1 q = 0 by rfl, zero_sub, abs_neg]
    rw [show (2 : ℕ) - 1 = 1 by decide, pow_one]
    exact div_self hDist
  · rw [jetRemainderRatio, h2]
    simp [reciprocalSecondOrderJet]

/-- At every positive scale the actual normalized remainder modulus is one.

Math Workspace anchor: h-c278d2e6593b86d0
-/
theorem reciprocalSecondOrderJet_modulus {r : ℝ} (hr : 0 < r) :
    jetRemainderModulus 2 reciprocalWhitneySet reciprocalSecondOrderJet r = 1 := by
  refine le_antisymm (jetRemainderModulus_le_iff.mpr ?_) ?_
  · intro p _ q _ j hj hDist _
    have hpq : p ≠ q := by
      intro hEq
      subst q
      simp at hDist
    obtain ⟨h0, h1, h2⟩ := reciprocalSecondOrderJet_remainderRatios hpq
    have hCases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hCases with rfl | rfl | rfl
    · rw [h0, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · simp only [h1, ENNReal.ofReal_one, le_refl]
    · simp only [h2, ENNReal.ofReal_zero, zero_le]
  · obtain ⟨n, hn⟩ := (reciprocalWhitneyNode_tendsto.eventually (Iio_mem_nhds hr)).exists
    have hNode : 0 < reciprocalWhitneyNode n := reciprocalWhitneyNode_pos n
    have hDist : 0 < |reciprocalWhitneyNode n - 0| := by
      simpa only [sub_zero, abs_of_pos hNode] using hNode
    have hNear : |reciprocalWhitneyNode n - 0| ≤ r := by
      simpa only [sub_zero, abs_of_pos hNode] using (le_of_lt hn)
    have hRatio := (reciprocalSecondOrderJet_remainderRatios (ne_of_lt hNode)).2.1
    have hWitness := ofReal_jetRemainderRatio_le_modulus
      (m := 2) (E := reciprocalWhitneySet) (f := reciprocalSecondOrderJet) (j := 1)
      (mem_insert 0 _) (mem_insert_of_mem _ (mem_range_self n)) (by norm_num) hDist hNear
    simpa only [hRatio, ENNReal.ofReal_one] using hWitness

theorem reciprocalSecondOrderJet_incompatible :
    ¬ Tendsto (jetRemainderModulus 2 reciprocalWhitneySet reciprocalSecondOrderJet)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro h
  have hSmall := h.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hBound⟩ := (hPos.and hSmall).exists
  exact (not_lt_of_ge (reciprocalSecondOrderJet_modulus hr).ge) hBound

/-- The difference quotients of a zero first-derivative trace along the
positive reciprocal nodes force the second derivative at zero to vanish. -/
theorem second_derivative_zero_of_reciprocal_zero_first_derivatives {F : ℝ → ℝ} {d : ℝ}
    (hFirst : EqOn (deriv F) (fun _ => 0) reciprocalWhitneySet)
    (hd : HasDerivAt (deriv F) d 0) : d = 0 := by
  have hNodes : Tendsto reciprocalWhitneyNode atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨reciprocalWhitneyNode_tendsto,
      Eventually.of_forall fun n => (reciprocalWhitneyNode_pos n).ne'⟩
  have hSlope := hd.tendsto_slope.comp hNodes
  have hZero : slope (deriv F) 0 ∘ reciprocalWhitneyNode = fun _ => (0 : ℝ) := by
    funext n
    rw [Function.comp_apply, slope_def_field, hFirst (mem_insert_of_mem _ (mem_range_self n)),
      hFirst (mem_insert 0 _)]
    simp
  rw [hZero] at hSlope
  exact tendsto_nhds_unique hSlope tendsto_const_nhds

/-- The continuous data on the reciprocal set have no global `C²` extension.
The obstruction uses the actual second-derivative difference quotient.

Math Workspace anchor: h-c278d2e6593b86d0
-/
theorem reciprocalSecondOrderJet_no_extension :
    ¬ ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧
      ∀ j ≤ 2, EqOn (iteratedDeriv j F) (reciprocalSecondOrderJet j) reciprocalWhitneySet := by
  rintro ⟨F, hSmooth, hData⟩
  have hFirst : EqOn (deriv F) (fun _ => 0) reciprocalWhitneySet := by
    intro x hx
    simpa [iteratedDeriv_one, reciprocalSecondOrderJet] using hData 1 (by norm_num) hx
  have hTwo : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd : HasDerivAt (deriv F) (iteratedDeriv 2 F 0) 0 := by
    rw [hTwo]
    exact (hSmooth.differentiable_deriv_two 0).hasDerivAt
  have hBySlopes := second_derivative_zero_of_reciprocal_zero_first_derivatives hFirst hd
  have hPrescribed : iteratedDeriv 2 F 0 = 1 := by
    simpa [reciprocalSecondOrderJet] using hData 2 le_rfl (mem_insert 0 (range reciprocalWhitneyNode))
  exact zero_ne_one (hBySlopes.symm.trans hPrescribed)

end MathLibrary.Analysis.Whitney
