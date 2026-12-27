import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Equiv

namespace MathLibrary.Analysis

open MeasureTheory Set

/-- The standard two real coordinates of the Euclidean plane. -/
noncomputable def sardPlaneCoordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem sardPlaneCoordinates_apply (p : EuclideanSpace ℝ (Fin 2)) :
    sardPlaneCoordinates p = (p 0, p 1) := rfl

theorem sardPlaneCoordinates_measurePreserving :
    MeasurePreserving sardPlaneCoordinates :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- The map `(x,y) ↦ (x,y²)` on the Euclidean plane. -/
noncomputable def euclideanSquareFold (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  sardPlaneCoordinates.symm (p 0, (p 1) ^ 2)

theorem euclideanSquareFold_coordinates (p : EuclideanSpace ℝ (Fin 2)) :
    sardPlaneCoordinates (euclideanSquareFold p) = (p 0, (p 1) ^ 2) :=
  sardPlaneCoordinates.apply_symm_apply _

private def productSquareFold (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 ^ 2)

private theorem hasFDerivAt_productSquareFold (p : ℝ × ℝ) :
    HasFDerivAt productSquareFold
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hSquare : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p.2) p.2 := by
    simpa using hasDerivAt_pow 2 p.2
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
    (hSquare.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)

/-- The actual Fréchet derivative in Euclidean coordinates has diagonal entries
`1` and `2*y`. -/
theorem fderiv_euclideanSquareFold_coordinates (p h : EuclideanSpace ℝ (Fin 2)) :
    sardPlaneCoordinates ((fderiv ℝ euclideanSquareFold p) h) = (h 0, 2 * p 1 * h 1) := by
  let e := sardPlaneCoordinates
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 * (e p).2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hD : HasFDerivAt euclideanSquareFold
      (e.symm.toContinuousLinearMap.comp (D.comp e.toContinuousLinearMap)) p :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp p
      ((hasFDerivAt_productSquareFold (e p)).comp p e.toContinuousLinearMap.hasFDerivAt)
  rw [hD.fderiv]
  change e (e.symm (D (e h))) = _
  rw [e.apply_symm_apply]
  change ((e h).1, (2 * (e p).2) * (e h).2) = _
  rw [sardPlaneCoordinates_apply, sardPlaneCoordinates_apply]

theorem euclideanSquareFold_critical_iff (p : EuclideanSpace ℝ (Fin 2)) :
    (¬ Function.Surjective (fderiv ℝ euclideanSquareFold p)) ↔ p 1 = 0 := by
  constructor
  · intro hFail
    by_contra hy
    apply hFail
    intro q
    let w := sardPlaneCoordinates q
    let h := sardPlaneCoordinates.symm (w.1, w.2 / (2 * p 1))
    have hCoords : sardPlaneCoordinates h = (w.1, w.2 / (2 * p 1)) :=
      sardPlaneCoordinates.apply_symm_apply _
    have h₁ := congrArg Prod.fst hCoords
    have h₂ := congrArg Prod.snd hCoords
    change h 0 = w.1 at h₁
    change h 1 = w.2 / (2 * p 1) at h₂
    refine ⟨h, sardPlaneCoordinates.injective ?_⟩
    rw [fderiv_euclideanSquareFold_coordinates, h₁, h₂]
    change (w.1, 2 * p 1 * (w.2 / (2 * p 1))) = w
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hy)]
  · intro hy hOnto
    obtain ⟨h, hh⟩ := hOnto (sardPlaneCoordinates.symm (0, 1))
    have hCoords := congrArg sardPlaneCoordinates hh
    rw [fderiv_euclideanSquareFold_coordinates, sardPlaneCoordinates.apply_symm_apply] at hCoords
    have hBad := congrArg Prod.snd hCoords
    norm_num [hy] at hBad

/-- The critical locus is exactly the horizontal axis.

Math Workspace anchor: h-2822c1ad0f445673
-/
theorem euclideanSquareFold_criticalSet :
    {p | ¬ Function.Surjective (fderiv ℝ euclideanSquareFold p)} =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} :=
  Set.ext euclideanSquareFold_critical_iff

/-- The critical-value set is the same horizontal axis in the target.

Math Workspace anchor: h-2822c1ad0f445673
-/
theorem euclideanSquareFold_criticalValues :
    euclideanSquareFold '' {p | ¬ Function.Surjective (fderiv ℝ euclideanSquareFold p)} =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hpy := (euclideanSquareFold_critical_iff p).mp hp
    have hSecond : (euclideanSquareFold p) 1 = (p 1) ^ 2 :=
      congrArg Prod.snd (euclideanSquareFold_coordinates p)
    exact hSecond.trans (by simp [hpy])
  · intro hv
    have hvZero : v 1 = 0 := hv
    refine ⟨v, (euclideanSquareFold_critical_iff v).mpr hv, sardPlaneCoordinates.injective ?_⟩
    rw [euclideanSquareFold_coordinates, sardPlaneCoordinates_apply, hvZero]
    simp

/-- The scalar target coordinate on the input line with first coordinate `t`. -/
noncomputable def euclideanSquareFoldVertical (t y : ℝ) : ℝ :=
  (euclideanSquareFold (sardPlaneCoordinates.symm (t, y))) 1

theorem euclideanSquareFoldVertical_eq_square (t : ℝ) :
    euclideanSquareFoldVertical t = fun y => y ^ 2 := by
  funext y
  have h := congrArg Prod.snd (euclideanSquareFold_coordinates (sardPlaneCoordinates.symm (t, y)))
  have hy : (sardPlaneCoordinates.symm (t, y)) 1 = y :=
    congrArg Prod.snd (sardPlaneCoordinates.apply_symm_apply (t, y))
  change euclideanSquareFoldVertical t y = (sardPlaneCoordinates.symm (t, y) 1) ^ 2 at h
  exact h.trans (by rw [hy])

theorem deriv_euclideanSquareFoldVertical (t y : ℝ) :
    deriv (euclideanSquareFoldVertical t) y = 2 * y := by
  rw [euclideanSquareFoldVertical_eq_square]
  simp

private theorem fderiv_euclideanSquareFoldVertical_apply (t y h : ℝ) :
    fderiv ℝ (euclideanSquareFoldVertical t) y h = (2 * y) * h := by
  rw [fderiv_eq_smul_deriv, deriv_euclideanSquareFoldVertical, smul_eq_mul, mul_comm h]

theorem euclideanSquareFoldVertical_critical_iff (t y : ℝ) :
    (¬ Function.Surjective (fderiv ℝ (euclideanSquareFoldVertical t) y)) ↔ y = 0 := by
  constructor
  · intro hFail
    by_contra hy
    apply hFail
    intro w
    obtain ⟨h, hh⟩ := mul_left_surjective₀ (mul_ne_zero two_ne_zero hy) w
    exact ⟨h, (fderiv_euclideanSquareFoldVertical_apply t y h).trans hh⟩
  · intro hy hOnto
    obtain ⟨h, hh⟩ := hOnto 1
    rw [fderiv_euclideanSquareFoldVertical_apply, hy] at hh
    norm_num at hh

theorem euclideanSquareFoldVertical_criticalValues (t : ℝ) :
    euclideanSquareFoldVertical t '' {y | ¬ Function.Surjective (fderiv ℝ (euclideanSquareFoldVertical t) y)}
      = ({0} : Set ℝ) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [euclideanSquareFoldVertical_eq_square, (euclideanSquareFoldVertical_critical_iff t y).mp hy]
    simp
  · intro hz
    refine ⟨0, (euclideanSquareFoldVertical_critical_iff t 0).mpr rfl, ?_⟩
    rw [euclideanSquareFoldVertical_eq_square, mem_singleton_iff.mp hz]
    simp

/-- Each target section is exactly the critical-value set of the scalar
map on the corresponding input line.

Math Workspace anchor: h-2822c1ad0f445673
-/
theorem euclideanSquareFold_criticalValues_section (t : ℝ) :
    {z : ℝ | sardPlaneCoordinates.symm (t, z) ∈
        euclideanSquareFold '' {p | ¬ Function.Surjective (fderiv ℝ euclideanSquareFold p)}} =
      euclideanSquareFoldVertical t '' {y | ¬ Function.Surjective (fderiv ℝ (euclideanSquareFoldVertical t) y)} := by
  rw [euclideanSquareFold_criticalValues, euclideanSquareFoldVertical_criticalValues]
  ext z
  have hz : (sardPlaneCoordinates.symm (t, z)) 1 = z :=
    congrArg Prod.snd (sardPlaneCoordinates.apply_symm_apply (t, z))
  change (sardPlaneCoordinates.symm (t, z)) 1 = 0 ↔ z ∈ ({0} : Set ℝ)
  rw [hz, mem_singleton_iff]

theorem volume_euclideanSquareFold_criticalValues_section (t : ℝ) :
    volume {z : ℝ | sardPlaneCoordinates.symm (t, z) ∈
        euclideanSquareFold '' {p | ¬ Function.Surjective (fderiv ℝ euclideanSquareFold p)}} = 0 := by
  rw [euclideanSquareFold_criticalValues_section, euclideanSquareFoldVertical_criticalValues,
    Real.volume_singleton]

/-- The critical-value set is null for the standard Euclidean area measure.

Math Workspace anchor: h-2822c1ad0f445673
-/
theorem volume_euclideanSquareFold_criticalValues :
    volume (euclideanSquareFold '' {p | ¬ Function.Surjective (fderiv ℝ euclideanSquareFold p)}) = 0 := by
  rw [euclideanSquareFold_criticalValues]
  have hAxis : {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} =
      sardPlaneCoordinates ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    ext p
    simp [sardPlaneCoordinates_apply]
  have hMeas : MeasurableSet ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_singleton 0)
  rw [hAxis, sardPlaneCoordinates_measurePreserving.measure_preimage hMeas.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0
  apply Measure.measure_prod_null_of_ae_null hMeas
  filter_upwards [] with t
  have hSection : Prod.mk t ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) =
      {z : ℝ | sardPlaneCoordinates.symm (t, z) ∈
        euclideanSquareFold '' {p | ¬ Function.Surjective (fderiv ℝ euclideanSquareFold p)}} := by
    rw [euclideanSquareFold_criticalValues, hAxis]
    ext z
    simp
  rw [hSection, volume_euclideanSquareFold_criticalValues_section, Pi.zero_apply]

end MathLibrary.Analysis
