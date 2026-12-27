import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

open Filter Set
open scoped ContDiff ENat Topology

namespace MathLibrary.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A nonzero derivative in the selected real direction makes the derivative
of the scalar coordinate replacement an actual continuous linear equivalence. -/
theorem hasFDerivAt_scalar_coordinate_equiv {h : ℝ × E → ℝ}
    {L : (ℝ × E) →L[ℝ] ℝ} {x : ℝ × E}
    (hh : HasFDerivAt h L x) (hPivot : L (1, 0) ≠ 0) :
    ∃ D : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt (fun z : ℝ × E => (h z, z.2)) (D : (ℝ × E) →L[ℝ] (ℝ × E)) x ∧
        ∀ z : ℝ × E, D z = (L z, z.2) := by
  let A := L.prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hSplit (t : ℝ) (y : E) : L (t, y) = t * L (1, 0) + L (0, y) := by
    calc
      L (t, y) = L (t • ((1, 0) : ℝ × E) + (0, y)) := by simp
      _ = _ := by rw [L.map_add, L.map_smul, smul_eq_mul]
  have hInjective : Function.Injective A := by
    rintro ⟨t, y⟩ ⟨s, z⟩ hEq
    have hy : y = z := congrArg Prod.snd hEq
    subst z
    have hFirst : L (t, y) = L (s, y) := congrArg Prod.fst hEq
    rw [hSplit t y, hSplit s y] at hFirst
    exact Prod.ext (mul_right_cancel₀ hPivot (add_right_cancel hFirst)) rfl
  have hSurjective : Function.Surjective A := by
    rintro ⟨t, y⟩
    refine ⟨((t - L (0, y)) / L (1, 0), y), Prod.ext ?_ rfl⟩
    change L ((t - L (0, y)) / L (1, 0), y) = t
    rw [hSplit, div_mul_cancel₀ _ hPivot, sub_add_cancel]
  let D := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hInjective) (LinearMap.range_eq_top.mpr hSurjective)
  refine ⟨D, ?_, fun _ => rfl⟩
  dsimp only [D]
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact hh.prodMk hasFDerivAt_snd

/-- A smooth scalar readout with nonzero derivative in the selected direction
is the first coordinate of a smooth local chart, whose inverse preserves the
remaining coordinates. The chart's source lies in the original open domain.

Math Workspace anchor: h-238d51524ce744d5
-/
theorem exists_smooth_scalar_coordinate_chart {U : Set (ℝ × E)} (hU : IsOpen U)
    {h : ℝ × E → ℝ} (hh : ContDiffOn ℝ ∞ h U) {x₀ : ℝ × E} (hx₀ : x₀ ∈ U)
    (hPivot : fderiv ℝ h x₀ (1, 0) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      x₀ ∈ e.source ∧ e.source ⊆ U ∧ (e : (ℝ × E) → ℝ × E) = (fun z => (h z, z.2)) ∧
        ContDiffOn ℝ ∞ (e : (ℝ × E) → ℝ × E) e.source ∧
        ContDiffOn ℝ ∞ (e.symm : (ℝ × E) → ℝ × E) e.target ∧
        ∀ y ∈ e.target, (e.symm y).2 = y.2 ∧ h (e.symm y) = y.1 := by
  let Φ (z : ℝ × E) := (h z, z.2)
  have hΦ : ContDiffOn ℝ ∞ Φ U := hh.prodMk contDiffOn_snd
  let V := {z ∈ U | fderiv ℝ h z (1, 0) ≠ 0}
  have hPivotContinuous : ContinuousOn (fun z => fderiv ℝ h z (1, 0)) U :=
    (hh.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hVOpen : IsOpen V := hPivotContinuous.isOpen_inter_preimage hU isOpen_compl_singleton
  have hx₀V : x₀ ∈ V := ⟨hx₀, hPivot⟩
  have hDeriv (z : ℝ × E) (hz : z ∈ V) : ∃ D : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt Φ (D : (ℝ × E) →L[ℝ] (ℝ × E)) z := by
    have hDiff := (hh.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
    obtain ⟨D, hD, -⟩ := hasFDerivAt_scalar_coordinate_equiv hDiff.hasFDerivAt hz.2
    exact ⟨D, hD⟩
  obtain ⟨D₀, hD₀⟩ := hDeriv x₀ hx₀V
  have hΦ₀ := hΦ.contDiffAt (hU.mem_nhds hx₀)
  have hInf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e₀ := hΦ₀.toOpenPartialHomeomorph Φ hD₀ hInf
  let e := e₀.restrOpen V hVOpen
  have hSource : e.source = e₀.source ∩ V := e₀.restrOpen_source V hVOpen
  have hSourceV : e.source ⊆ V := hSource ▸ inter_subset_right
  have hSourceU : e.source ⊆ U := fun _ hz => (hSourceV hz).1
  have hxSource : x₀ ∈ e.source := by
    rw [hSource]
    exact ⟨hΦ₀.mem_toOpenPartialHomeomorph_source hD₀ hInf, hx₀V⟩
  have he : (e : (ℝ × E) → ℝ × E) = Φ := rfl
  have heSmooth : ContDiffOn ℝ ∞ (e : (ℝ × E) → ℝ × E) e.source := by
    rw [he]
    exact hΦ.mono hSourceU
  refine ⟨e, hxSource, hSourceU, he, heSmooth, ?_, ?_⟩
  · intro y hy
    have hz := e.map_target hy
    obtain ⟨D, hD⟩ := hDeriv (e.symm y) (hSourceV hz)
    have hEDeriv : HasFDerivAt e (D : (ℝ × E) →L[ℝ] (ℝ × E)) (e.symm y) := by
      rw [he]
      exact hD
    have hAt := e.contDiffAt_symm hy hEDeriv (heSmooth.contDiffAt (e.open_source.mem_nhds hz))
    exact hAt.contDiffWithinAt
  · intro y hy
    have hPair : Φ (e.symm y) = y := by
      rw [← he]
      exact e.right_inv hy
    have hOther := congrArg Prod.snd hPair
    have hScalar := congrArg Prod.fst hPair
    exact ⟨hOther, hScalar⟩

end MathLibrary.Analysis
