import MathLibrary.GeometricMeasureTheory.VectorCoareaPlateau.VectorCoareaPlateauMap
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates

namespace MathLibrary.GeometricMeasureTheory

open Function MeasureTheory Metric Set WithLp
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The critical set of the actual derivative on the open cube.

Math Workspace anchor: h-f94e03e2fe291587
-/
def vectorCoareaPlateauCritical : Set 𝔼[3] :=
  vectorCoareaPlateauDomain ∩ {p | ¬ Surjective (fderiv ℝ vectorCoareaPlateauMap p)}

/-- The exact fiber on the open cube, with the original source and target dimensions.

Math Workspace anchor: h-f94e03e2fe291587
-/
def vectorCoareaPlateauFiber (t : 𝔼[2]) : Set 𝔼[3] :=
  vectorCoareaPlateauDomain ∩ vectorCoareaPlateauMap ⁻¹' {t}

theorem vector_coarea_plateau_critical_eq :
    vectorCoareaPlateauCritical = vectorCoareaPlateauDomain ∩ {p | p 1 ≤ 0} := by
  ext p
  change (_ ∧ ¬ Surjective (fderiv ℝ vectorCoareaPlateauMap p)) ↔ (_ ∧ p 1 ≤ 0)
  rw [vector_coarea_plateau_fderiv_surjective_iff, not_lt]

theorem vector_coarea_plateau_critical_measurableSet : MeasurableSet vectorCoareaPlateauCritical := by
  have hCoord (i : Fin 3) : Measurable (fun p : 𝔼[3] => p i) := (PiLp.continuous_apply 2 _ i).measurable
  have hCubeEq : vectorCoareaPlateauDomain = ⋂ i : Fin 3, (fun p : 𝔼[3] => p i) ⁻¹' Ioo (-1 : ℝ) 1 := by
    ext p
    simp [vectorCoareaPlateauDomain]
  have hCube : MeasurableSet vectorCoareaPlateauDomain := by
    rw [hCubeEq]
    exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (hCoord i)
  rw [vector_coarea_plateau_critical_eq]
  exact hCube.inter (measurableSet_Iic.preimage (hCoord 1))

/-- The critical values are exactly the indicated open horizontal interval.

Math Workspace anchor: h-f94e03e2fe291587
-/
theorem vector_coarea_plateau_critical_values :
    vectorCoareaPlateauMap '' vectorCoareaPlateauCritical =
      {t | t 0 ∈ Ioo (-1 : ℝ) 1 ∧ t 1 = 0} := by
  rw [vector_coarea_plateau_critical_eq]
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1 0, expNegInvGlue.zero_of_nonpos hp.2⟩
  · intro ht
    refine ⟨toLp 2 ![t 0, 0, 0], ⟨?_, show (0 : ℝ) ≤ 0 from le_rfl⟩, ?_⟩
    intro i
    fin_cases i
    · exact ht.1
    · norm_num
    · norm_num
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change expNegInvGlue 0 = t 1
      exact expNegInvGlue.zero.trans ht.2.symm

/-- The critical values have two-dimensional Lebesgue measure zero.

Math Workspace anchor: h-f94e03e2fe291587
-/
theorem vector_coarea_plateau_critical_values_volume :
    (volume : Measure 𝔼[2]) (vectorCoareaPlateauMap '' vectorCoareaPlateauCritical) = 0 := by
  rw [vector_coarea_plateau_critical_values]
  let H : Set (Fin 2 → ℝ) := {v | v 1 = 0}
  have hH : MeasurableSet H :=
    (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply (1 : Fin 2))
  have hNull : (volume : Measure (Fin 2 → ℝ)) H = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) 1 0
  have hNull' : (volume : Measure 𝔼[2]) (WithLp.ofLp ⁻¹' H) = 0 :=
    ((PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hH.nullMeasurableSet).trans hNull
  exact measure_mono_null (fun _ ht => ht.2) hNull'

/-- At a critical value the true fiber includes the open rectangle and its edge at height zero.

Math Workspace anchor: h-f94e03e2fe291587
-/
theorem vector_coarea_plateau_zero_fiber_eq {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    vectorCoareaPlateauFiber (toLp 2 ![a, 0]) =
      {p | p 0 = a ∧ p 1 ∈ Ioc (-1 : ℝ) 0 ∧ p 2 ∈ Ioo (-1 : ℝ) 1} := by
  ext p
  constructor
  · intro hp
    have hv : vectorCoareaPlateauMap p = toLp 2 ![a, 0] := hp.2
    have hx : p 0 = a := congrArg (fun t : 𝔼[2] => t 0) hv
    have hy : expNegInvGlue (p 1) = 0 := congrArg (fun t : 𝔼[2] => t 1) hv
    exact ⟨hx, ⟨(hp.1 1).1, expNegInvGlue.zero_iff_nonpos.mp hy⟩, hp.1 2⟩
  · intro hp
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hp.1.symm ▸ ha
      · exact ⟨hp.2.1.1, hp.2.1.2.trans_lt zero_lt_one⟩
      · exact hp.2.2
    · change vectorCoareaPlateauMap p = toLp 2 ![a, 0]
      apply PiLp.ext
      intro i
      fin_cases i
      · exact hp.1
      · exact expNegInvGlue.zero_of_nonpos hp.2.1.2

private def plateauVerticalSegment (a b : ℝ) : Set 𝔼[3] :=
  {p | p 0 = a ∧ p 1 = b ∧ p 2 ∈ Ioo (-1 : ℝ) 1}

private theorem plateauVerticalSegment_measurable (a b : ℝ) :
    MeasurableSet (plateauVerticalSegment a b) := by
  have h (i : Fin 3) : Measurable (fun p : 𝔼[3] => p i) := (PiLp.continuous_apply 2 _ i).measurable
  exact ((measurableSet_singleton a).preimage (h 0)).inter
    (((measurableSet_singleton b).preimage (h 1)).inter (measurableSet_Ioo.preimage (h 2)))

private theorem plateauVerticalSegment_length (a b : ℝ) :
    normalizedHausdorffMeasure 1 (plateauVerticalSegment a b) = 2 := by
  let e (u : ℝ) : 𝔼[3] := (PiLp.single 2 (0 : Fin 3) a + PiLp.single 2 1 b) + PiLp.single 2 2 u
  have he : Isometry e := Isometry.of_dist_eq fun _ _ => by simp [e]
  have hImage : e '' Ioo (-1 : ℝ) 1 = plateauVerticalSegment a b := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [plateauVerticalSegment, e, PiLp.single_apply] using hu
    · intro hp
      refine ⟨p 2, hp.2.2, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [e, hp.1, hp.2.1]
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure, ← hImage,
    he.hausdorffMeasure_image (Or.inl (by positivity : (0 : ℝ) ≤ 1)), hausdorffMeasure_real, Real.volume_Ioo]
  norm_num

/-- Every fiber at a critical value has infinite true normalized one-dimensional Hausdorff measure.

Math Workspace anchor: h-f94e03e2fe291587
-/
theorem vector_coarea_plateau_zero_fiber_length {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    normalizedHausdorffMeasure 1 (vectorCoareaPlateauFiber (toLp 2 ![a, 0])) = ⊤ := by
  let b (j : ℕ) : ℝ := -((j : ℝ) + 2)⁻¹
  have hb (j : ℕ) : b j ∈ Ioo (-1 : ℝ) 0 := by
    have hj : 1 < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨neg_lt_neg (inv_lt_one_of_one_lt₀ hj), neg_lt_zero.mpr (inv_pos.mpr (zero_lt_one.trans hj))⟩
  have hInjective : Injective b := by
    intro i j h
    have hc : (i : ℝ) + 2 = (j : ℝ) + 2 := inv_injective (neg_injective h)
    exact_mod_cast add_right_cancel hc
  let S := fun j => plateauVerticalSegment a (b j)
  have hPairwise : Pairwise (Disjoint on S) := by
    intro i j hij
    exact disjoint_left.2 fun _ hi hj => hij (hInjective (hi.2.1.symm.trans hj.2.1))
  have hSub (j : ℕ) : S j ⊆ vectorCoareaPlateauFiber (toLp 2 ![a, 0]) := by
    rw [vector_coarea_plateau_zero_fiber_eq ha]
    intro p hp
    exact ⟨hp.1, hp.2.1.symm ▸ ⟨(hb j).1, (hb j).2.le⟩, hp.2.2⟩
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ, (2 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ = normalizedHausdorffMeasure 1 (⋃ j, S j) := by
      rw [measure_iUnion hPairwise (fun j => plateauVerticalSegment_measurable a (b j))]
      simp only [S, plateauVerticalSegment_length]
    _ ≤ normalizedHausdorffMeasure 1 (vectorCoareaPlateauFiber (toLp 2 ![a, 0])) :=
      measure_mono (iUnion_subset hSub)

theorem vector_coarea_plateau_jacobian_zero_on_critical {p : 𝔼[3]} (hp : p ∈ vectorCoareaPlateauCritical) :
    vectorCoareaPlateauJacobian p = 0 := by
  rw [vector_coarea_plateau_critical_eq] at hp
  rw [vector_coarea_plateau_jacobian_eq,
    (vector_coarea_plateau_glue_deriv_sign (p 1)).1.mpr hp.2, abs_zero]

/-- For any nonnegative weight, the critical contributions on both sides of coarea vanish.

Math Workspace anchor: h-10b5811d959e0deb
-/
theorem vector_coarea_plateau_critical_contributions_zero (g : 𝔼[3] → ℝ≥0∞) :
    (∫⁻ p in vectorCoareaPlateauCritical, g p * ENNReal.ofReal (vectorCoareaPlateauJacobian p)) = 0 ∧
      (∫⁻ t : 𝔼[2], ∫⁻ p in vectorCoareaPlateauFiber t ∩ vectorCoareaPlateauCritical, g p
        ∂(normalizedHausdorffMeasure 1 : Measure 𝔼[3])) = 0 := by
  constructor
  · apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem vector_coarea_plateau_critical_measurableSet] with p hp
    simp [vector_coarea_plateau_jacobian_zero_on_critical hp]
  · apply lintegral_eq_zero_of_ae_eq_zero
    have hAvoid := measure_eq_zero_iff_ae_notMem.mp vector_coarea_plateau_critical_values_volume
    filter_upwards [hAvoid] with t ht
    have hEmpty : vectorCoareaPlateauFiber t ∩ vectorCoareaPlateauCritical = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      exact ht ⟨p, hp.2, hp.1.2⟩
    rw [hEmpty, Measure.restrict_empty, lintegral_zero_measure, Pi.zero_apply]

end MathLibrary.GeometricMeasureTheory
