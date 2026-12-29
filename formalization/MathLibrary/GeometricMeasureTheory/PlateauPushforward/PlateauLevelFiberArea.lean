import MathLibrary.GeometricMeasureTheory.PlateauPushforward.PlateauPushforward

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Gradient

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The actual level fiber in the open rectangle.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
def plateauFiber (t : ℝ) : Set 𝔼[2] := plateauDomain ∩ plateauMap ⁻¹' {t}

/-- A vertical open unit segment at the indicated first coordinate.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
def plateauVerticalSlice (u : ℝ) : Set 𝔼[2] := {z | z 0 = u ∧ z 1 ∈ Ioo 0 1}

private theorem plateauVerticalSlice_measurable (u : ℝ) : MeasurableSet (plateauVerticalSlice u) :=
  (measurableSet_singleton u).preimage (contDiff_piLp_apply (𝕜 := ℝ) (n := 1) 2).continuous.measurable
    |>.inter (measurableSet_Ioo.preimage
      (contDiff_piLp_apply (𝕜 := ℝ) (n := 1) 2).continuous.measurable)

private theorem hausdorffCubeConstant_one : hausdorffCubeConstant 1 = 1 := by
  let e (y : ℝ) : 𝔼[1] := PiLp.single 2 (0 : Fin 1) y
  have he : Isometry e := Isometry.of_dist_eq fun _ _ => by simp [e]
  have hImage : e '' Icc (0 : ℝ) 1 = euclideanUnitCube 1 := by
    ext z
    change z ∈ e '' Icc (0 : ℝ) 1 ↔ WithLp.ofLp z ∈ Icc 0 1
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor
      · intro i
        fin_cases i
        simpa [e] using hy.1
      · intro i
        fin_cases i
        simpa [e] using hy.2
    · intro hz
      refine ⟨z 0, ⟨hz.1 0, hz.2 0⟩, ?_⟩
      apply WithLp.ofLp_injective
      funext i
      fin_cases i
      simp [e]
  unfold hausdorffCubeConstant
  rw [← hImage, he.hausdorffMeasure_image (Or.inl (by positivity)), Nat.cast_one,
    hausdorffMeasure_real, Real.volume_Icc]
  norm_num

/-- Under the textbook normalization every such open vertical segment has
one-dimensional Hausdorff measure one.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauVerticalSlice_measure (u : ℝ) :
    normalizedHausdorffMeasure 1 (plateauVerticalSlice u) = 1 := by
  let e (y : ℝ) : 𝔼[2] := PiLp.single 2 0 u + PiLp.single 2 (1 : Fin 2) y
  have he : Isometry e := Isometry.of_dist_eq fun _ _ => by simp [e]
  have hImage : e '' Ioo (0 : ℝ) 1 = plateauVerticalSlice u := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [plateauVerticalSlice, e, PiLp.single_apply] using hy
    · intro hz
      refine ⟨z 1, hz.2, ?_⟩
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> simp [e, hz.1]
  rw [normalizedHausdorffMeasure, hausdorffCubeConstant_one, inv_one, one_smul, ← hImage,
    he.hausdorffMeasure_image (Or.inl (by positivity)), Nat.cast_one, hausdorffMeasure_real, Real.volume_Ioo]
  norm_num

/-- For every (0<t<4) the actual level fiber is the stated vertical
segment, and the gradient length there is (2sqrt t).

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauFiber_positive {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 4) :
    plateauFiber t = plateauVerticalSlice (1 + Real.sqrt t) ∧
      ∀ z ∈ plateauFiber t, ‖∇ plateauMap z‖ = 2 * Real.sqrt t := by
  have hFiber : plateauFiber t = plateauVerticalSlice (1 + Real.sqrt t) := by
    ext z
    constructor
    · intro hz
      exact ⟨(plateauHeight_eq_positive_iff ht.1).1 hz.2, hz.1.2⟩
    · intro hz
      have hFirst : z 0 ∈ Ioo (1 : ℝ) 3 := by
        rw [hz.1]
        exact (plateauHeight_positive_inverse ht).1
      exact ⟨⟨⟨by linarith [hFirst.1], hFirst.2⟩, hz.2⟩,
        (plateauHeight_eq_positive_iff ht.1).2 hz.1⟩
  refine ⟨hFiber, ?_⟩
  intro z hz
  have hz' : z ∈ plateauVerticalSlice (1 + Real.sqrt t) := hFiber ▸ hz
  rw [plateauMap_norm_gradient, hz'.1, show 1 + Real.sqrt t - 1 = Real.sqrt t by ring,
    max_eq_left (Real.sqrt_nonneg t)]

private theorem plateauFiber_outside_empty {t : ℝ} (ht₀ : t ≠ 0) (ht : t ∉ Ioo (0 : ℝ) 4) :
    plateauFiber t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz
  have hValue : plateauHeight (z 0) = t := hz.2
  have hFirst : 1 < z 0 := lt_of_not_ge fun h =>
    ht₀ (hValue.symm.trans ((plateauHeight_eq_zero_iff (z 0)).2 h))
  exact ht (hValue ▸ plateauHeight_maps_positive ⟨hFirst, hz.1.1.2⟩)

private theorem plateauFiber_zero_gradient (z : 𝔼[2]) (hz : z ∈ plateauFiber 0) :
    ∇ plateauMap z = 0 := by
  have hz₀ : z 0 ≤ 1 := (plateauHeight_eq_zero_iff (z 0)).1 hz.2
  apply norm_eq_zero.1
  rw [plateauMap_norm_gradient, max_eq_right (sub_nonpos.2 hz₀), mul_zero]

private theorem plateauFiber_zero_measure : normalizedHausdorffMeasure 1 (plateauFiber 0) = ⊤ := by
  let c (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hc j : c j ∈ Ioc (0 : ℝ) 1 := by
    have hge : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨by dsimp [c]; positivity, inv_le_one_of_one_le₀ hge⟩
  have hcInjective : Injective c := by
    intro i j h
    have h' : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_injective h
    exact_mod_cast add_right_cancel h'
  have hSub (j : ℕ) : plateauVerticalSlice (c j) ⊆ plateauFiber 0 := by
    intro z hz
    have h₁ : z 0 ∈ Ioc (0 : ℝ) 1 := by
      rw [hz.1]
      exact hc j
    exact ⟨⟨⟨h₁.1, by linarith [h₁.2]⟩, hz.2⟩, (plateauHeight_eq_zero_iff _).2 h₁.2⟩
  have hPair : Pairwise (Disjoint on fun j => plateauVerticalSlice (c j)) := by
    intro i j hij
    exact disjoint_left.2 fun _ hi hj => hij (hcInjective (hi.1.symm.trans hj.1))
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ = normalizedHausdorffMeasure 1 (⋃ j, plateauVerticalSlice (c j)) := by
      rw [measure_iUnion hPair (fun j => plateauVerticalSlice_measurable (c j))]
      simp only [plateauVerticalSlice_measure]
    _ ≤ normalizedHausdorffMeasure 1 (plateauFiber 0) := measure_mono (iUnion_subset hSub)

/-- The zero level is entirely critical and its normalized one-dimensional
Hausdorff measure is infinite, as witnessed by disjoint unit segments.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauFiber_zero_critical_area :
    normalizedHausdorffMeasure 1 (plateauFiber 0 ∩ {z | ∇ plateauMap z = 0}) = ⊤ := by
  have hEq : plateauFiber 0 ∩ {z : 𝔼[2] | ∇ plateauMap z = 0} = plateauFiber 0 :=
    inter_eq_left.2 plateauFiber_zero_gradient
  rw [hEq]
  exact plateauFiber_zero_measure

/-- The actual full fiber area at every height, including the infinite
value at zero.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauFiber_area (t : ℝ) :
    normalizedHausdorffMeasure 1 (plateauFiber t) =
      if t = 0 then ⊤ else if t ∈ Ioo (0 : ℝ) 4 then 1 else 0 := by
  by_cases h₀ : t = 0
  · subst t
    simp [plateauFiber_zero_measure]
  · by_cases h : t ∈ Ioo (0 : ℝ) 4
    · simp [h₀, h, (plateauFiber_positive h).1, plateauVerticalSlice_measure]
    · simp [h₀, h, plateauFiber_outside_empty h₀ h]

/-- The extended one-dimensional fiber area is a measurable function of
height, including its infinite value at zero.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauFiber_area_measurable :
    Measurable (fun t => normalizedHausdorffMeasure 1 (plateauFiber t)) := by
  classical
  simp_rw [plateauFiber_area]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Ioo measurable_const measurable_const)

/-- Lebesgue integration of all the fiber areas gives four, even though
the critical height has infinite area.

Math Workspace anchor: h-fdbc0245ed8d8335
-/
theorem plateauFiber_area_lintegral :
    (∫⁻ t, normalizedHausdorffMeasure 1 (plateauFiber t)) = 4 := by
  have hNe : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  have hAE : (fun t => normalizedHausdorffMeasure 1 (plateauFiber t)) =ᵐ[volume]
      (Ioo (0 : ℝ) 4).indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hNe] with t ht
    rw [plateauFiber_area, if_neg ht]
    by_cases h : t ∈ Ioo (0 : ℝ) 4 <;> simp [h]
  rw [lintegral_congr_ae hAE, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  norm_num

/-- Both integrals in the scalar coarea identity agree for this specific
function and its full fibers.

Math Workspace anchor: h-777f277772b0505f
-/
theorem plateau_coarea_identity :
    (∫⁻ z in plateauDomain, ENNReal.ofReal ‖∇ plateauMap z‖) =
      ∫⁻ t, normalizedHausdorffMeasure 1 (plateauFiber t) := by
  have hInt : Integrable (fun z => ‖∇ plateauMap z‖) ((volume : Measure 𝔼[2]).restrict plateauDomain) := by
    by_contra h
    have hZero := integral_undef h
    rw [plateau_gradient_integral] at hZero
    norm_num at hZero
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => norm_nonneg _),
    plateau_gradient_integral, plateauFiber_area_lintegral]
  norm_num

end MathLibrary.GeometricMeasureTheory
