import MathLibrary.Analysis.StieltjesHellySelection
import MathLibrary.Analysis.StieltjesMidpointQuadrature

/-!
# A common subsequence for finite positive atomic readings

The subsequence is selected from the cumulative functions before choosing
a continuous test function. Each finite index type may vary with the term
of the sequence, and nodes may coincide or occur at either endpoint.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open BoxIntegral Filter Set
open scoped BigOperators BoxIntegral Topology
open MathLibrary.Analysis.Darboux (intervalBox)

variable {ι : ℕ → Type*} [∀ j, Fintype (ι j)]

/-- Nonnegative finite atomic weights with bounded total mass admit one
subsequence whose readings converge against every continuous test function
to the Riemann–Stieltjes integral of a single limiting cumulative function. -/
theorem exists_finite_atomic_readings_subsequence {a b M : ℝ} (hab : a < b)
    (node weight : (j : ℕ) → ι j → ℝ)
    (hnode : ∀ j i, node j i ∈ Icc a b) (hw : ∀ j i, 0 ≤ weight j i)
    (hMass : ∀ j, (∑ i : ι j, weight j i) ≤ M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ α : ℝ → ℝ,
      MonotoneOn α (Icc a b) ∧ BoundedVariationOn α (Icc a b) ∧ α a = 0 ∧
      (eVariationOn α (Icc a b)).toReal ≤ M ∧
      (∀ x ∈ Icc a b,
        Tendsto (fun n => atomicCumulative a (node (ψ n)) (weight (ψ n)) x) atTop (𝓝 (α x))) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
        Integrable (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0)) (increments α).toSMul ∧
        Tendsto (fun n => ∑ i : ι (ψ n), weight (ψ n) i * f (node (ψ n) i)) atTop
          (𝓝 (integral (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0)) (increments α).toSMul)) := by
  let u (j : ℕ) := atomicCumulative a (node j) (weight j)
  have hMon (j : ℕ) : Monotone (u j) := atomicCumulative_monotone a (node j) (hw j)
  have hNonneg (j : ℕ) : 0 ≤ ∑ i : ι j, weight j i := Finset.sum_nonneg fun i _ => hw j i
  have hM₀ := (hNonneg 0).trans (hMass 0)
  have hA (j : ℕ) : u j a = 0 := atomicCumulative_at_left a (node j) (weight j)
  have hB (j : ℕ) : u j b = ∑ i : ι j, weight j i := atomicCumulative_at_right hab (hnode j)
  have hLower (j : ℕ) {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ u j x := by
    rw [← hA j]
    exact hMon j hx.1
  have hUpper (j : ℕ) {x : ℝ} (hx : x ∈ Icc a b) : u j x ≤ M :=
    (hMon j hx.2).trans ((hB j).trans_le (hMass j))
  obtain ⟨ψ, hψ, α, hαMono, hPoint⟩ :=
    MathLibrary.Analysis.hellySelection_monotoneOn_Icc hab.le u (fun j => (hMon j).monotoneOn _)
      (fun j _ hx => ⟨(neg_nonpos.mpr hM₀).trans (hLower j hx), hUpper j hx⟩)
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hαBV : BoundedVariationOn α (Icc a b) := by
    simpa only [inter_self] using hαMono.locallyBoundedVariationOn a b ha hb
  have hαLeft : α a = 0 := by
    have hT : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (α a)) := by
      simpa only [hA] using hPoint a ha
    exact tendsto_nhds_unique hT tendsto_const_nhds
  have hαRight : α b ≤ M := le_of_tendsto' (hPoint b hb) fun j => hUpper (ψ j) hb
  have hαVariation : (eVariationOn α (Icc a b)).toReal ≤ M := by
    have hVar : eVariationOn α (Icc a b) ≤ ENNReal.ofReal (α b) := by
      simpa only [inter_self, hαLeft, sub_zero] using hαMono.eVariationOn_le ha hb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hVar.trans (ENNReal.ofReal_le_ofReal hαRight))).trans_eq (ENNReal.toReal_ofReal hM₀)
  have hVar (j : ℕ) : eVariationOn (u j) (Icc a b) = ENNReal.ofReal (∑ i : ι j, weight j i) :=
    atomicCumulative_eVariationOn hab (hnode j) (hw j)
  have hBV (j : ℕ) : BoundedVariationOn (u j) (Icc a b) := by
    unfold BoundedVariationOn
    rw [hVar j]
    exact ENNReal.ofReal_ne_top
  have hUniform : BddAbove (range fun n => (eVariationOn (u (ψ n)) (Icc a b)).toReal) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    change (eVariationOn (u (ψ n)) (Icc a b)).toReal ≤ M
    rw [hVar, ENNReal.toReal_ofReal (hNonneg (ψ n))]
    exact hMass (ψ n)
  refine ⟨ψ, hψ, α, hαMono, hαBV, hαLeft, hαVariation, hPoint, ?_⟩
  intro f hf
  have hHB := tendsto_integral_hellyBray (β := fun n => u (ψ n)) (D := Ioo a b) hab
    Subset.rfl subset_closure (fun n => hBV (ψ n)) hαBV hUniform (hPoint a ha) (hPoint b hb)
    (fun x hx => hPoint x (Ioo_subset_Icc_self hx)) hf
  have hRead (n : ℕ) :
      integral (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0))
        (increments (u (ψ n))).toSMul = ∑ i : ι (ψ n), weight (ψ n) i * f (node (ψ n) i) :=
    (hasIntegral_atomicCumulative (weight := weight (ψ n)) hab (hnode (ψ n)) hf).integral_eq
  exact ⟨hHB.2.1, by simpa only [hRead] using hHB.2.2⟩

end MathLibrary.Analysis.RiemannStieltjes
