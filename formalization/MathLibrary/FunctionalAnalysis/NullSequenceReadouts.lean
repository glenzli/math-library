import MathLibrary.FunctionalAnalysis.BaireFiniteSupportReadouts
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Finite support and weighted readouts in the space of null sequences

Coordinate `j` in Lean denotes coordinate `j + 1` in the text. The discrete
cocompact filter on the naturals is the usual filter at infinity.
-/

open Filter Set
open scoped BoundedContinuousFunction Topology ZeroAtInfty

namespace MathLibrary.FunctionalAnalysis

abbrev RealC0Sequences := C₀(ℕ, ℝ)

local notation "RealFiniteSupport" => finiteSupportSequences ℝ

theorem realC0_tendsto_zero (x : RealC0Sequences) : Tendsto x atTop (𝓝 0) := by
  simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x

private def realC0OfTendstoZero (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) : RealC0Sequences where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using hf

theorem realC0_norm_eq_iSup (x : RealC0Sequences) : ‖x‖ = ⨆ j : ℕ, ‖x j‖ :=
  BoundedContinuousFunction.norm_eq_iSup_norm x.toBCF

private theorem realC0_norm_apply_le (x : RealC0Sequences) (j : ℕ) : ‖x j‖ ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm j

private theorem finiteSupportCoe_tendsto_zero (x : RealFiniteSupport) :
    Tendsto (x : ℕ →ᵇ ℝ) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := finiteSupport_coordinates_eventually_zero x
  apply (tendsto_congr' ?_).mpr tendsto_const_nhds
  filter_upwards [eventually_gt_atTop N] with j hj
  exact hN j hj

/-- Include the same finitely supported sequences used in Example 7.7. -/
noncomputable def finiteSupportToC0 : RealFiniteSupport →ₗᵢ[ℝ] RealC0Sequences where
  toFun x := realC0OfTendstoZero (x : ℕ →ᵇ ℝ) (finiteSupportCoe_tendsto_zero x)
  map_add' x y := ZeroAtInftyContinuousMap.ext fun _ => rfl
  map_smul' c x := ZeroAtInftyContinuousMap.ext fun _ => rfl
  norm_map' x := by
    change ‖(realC0OfTendstoZero (x : ℕ →ᵇ ℝ) (finiteSupportCoe_tendsto_zero x)).toBCF‖ =
      ‖(x : ℕ →ᵇ ℝ)‖
    congr 1

@[simp]
theorem finiteSupportToC0_apply (x : RealFiniteSupport) (j : ℕ) :
    finiteSupportToC0 x j = (x : ℕ →ᵇ ℝ) j := rfl

/-- The first `m` coordinates, followed by zeros. -/
noncomputable def realC0Truncation (x : RealC0Sequences) (m : ℕ) : RealFiniteSupport := by
  let f (j : ℕ) : ℝ := if j < m then x j else 0
  let v := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f ‖x‖ fun j => by
    by_cases hj : j < m
    · simpa only [f, if_pos hj] using realC0_norm_apply_le x j
    · simpa only [f, if_neg hj, norm_zero] using norm_nonneg x
  refine ⟨v, (Set.finite_lt_nat m).subset fun j hj => ?_⟩
  change j < m
  by_contra h
  exact hj (if_neg h)

@[simp]
theorem realC0Truncation_apply (x : RealC0Sequences) (m j : ℕ) :
    (realC0Truncation x m : ℕ →ᵇ ℝ) j = if j < m then x j else 0 := rfl

/-- The supremum norm of the truncation error is the supremum of the omitted coordinate norms. -/
theorem realC0Truncation_error_norm (x : RealC0Sequences) (m : ℕ) :
    ‖x - finiteSupportToC0 (realC0Truncation x m)‖ = ⨆ j : {j : ℕ // m ≤ j}, ‖x j‖ := by
  letI : Nonempty {j : ℕ // m ≤ j} := ⟨⟨m, le_rfl⟩⟩
  have hb : BddAbove (range fun j : {j : ℕ // m ≤ j} => ‖x j‖) := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact realC0_norm_apply_le x j
  have herror (j : ℕ) :
      (x - finiteSupportToC0 (realC0Truncation x m)) j = if j < m then 0 else x j := by
    rw [ZeroAtInftyContinuousMap.sub_apply, finiteSupportToC0_apply, realC0Truncation_apply]
    split <;> simp_all
  apply le_antisymm
  · rw [realC0_norm_eq_iSup]
    apply ciSup_le
    intro j
    rw [herror]
    by_cases hj : j < m
    · rw [if_pos hj, norm_zero]
      exact (norm_nonneg (x m)).trans (le_ciSup hb ⟨m, le_rfl⟩)
    · rw [if_neg hj]
      exact le_ciSup hb ⟨j, le_of_not_gt hj⟩
  · apply ciSup_le
    intro j
    have hle := realC0_norm_apply_le (x - finiteSupportToC0 (realC0Truncation x m)) j
    rwa [herror, if_neg (not_lt_of_ge j.property)] at hle

theorem realC0Truncation_tendsto (x : RealC0Sequences) :
    Tendsto (fun m : ℕ => finiteSupportToC0 (realC0Truncation x m)) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (realC0_tendsto_zero x) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_comm, dist_eq_norm, realC0Truncation_error_norm]
  letI : Nonempty {j : ℕ // m ≤ j} := ⟨⟨m, le_rfl⟩⟩
  refine (ciSup_le fun j => ?_).trans_lt (half_lt_self hε)
  have hj : ‖x j‖ < ε / 2 := by
    simpa only [dist_zero_right] using hN (j : ℕ) (hm.trans j.property)
  exact hj.le

/-- The sup norm space of null sequences is Banach, and finitely supported sequences are dense.

Math Workspace anchor: h-0e33ff9d778ddd10
-/
theorem realC0_complete_and_finiteSupport_dense :
    CompleteSpace RealC0Sequences ∧ DenseRange finiteSupportToC0 := by
  refine ⟨inferInstance, fun x => ?_⟩
  exact mem_closure_of_tendsto (realC0Truncation_tendsto x)
    (Eventually.of_forall fun m => mem_range_self (realC0Truncation x m))

private noncomputable def realC0ToBounded : RealC0Sequences →ₗᵢ[ℝ] (ℕ →ᵇ ℝ) where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- The same weighted evaluation as in Example 7.7, on all null sequences. -/
noncomputable def realC0WeightedReadout (j : ℕ) : RealC0Sequences →L[ℝ] ℝ :=
  ((j : ℝ) + 1) • ((BoundedContinuousFunction.evalCLM ℝ j).comp realC0ToBounded.toContinuousLinearMap)

@[simp]
theorem realC0WeightedReadout_apply (j : ℕ) (x : RealC0Sequences) :
    realC0WeightedReadout j x = ((j : ℝ) + 1) * x j := rfl

theorem realC0WeightedReadout_restrict (j : ℕ) (x : RealFiniteSupport) :
    realC0WeightedReadout j (finiteSupportToC0 x) = finiteSupportWeightedReadout j x := rfl

theorem realC0WeightedReadout_norm (j : ℕ) : ‖realC0WeightedReadout j‖ = (j : ℝ) + 1 := by
  have hj : 0 ≤ (j : ℝ) + 1 := by positivity
  apply le_antisymm
  · apply (realC0WeightedReadout j).opNorm_le_bound hj
    intro x
    rw [realC0WeightedReadout_apply, norm_mul, Real.norm_eq_abs ((j : ℝ) + 1), abs_of_nonneg hj]
    exact mul_le_mul_of_nonneg_left (realC0_norm_apply_le x j) hj
  · have h := (realC0WeightedReadout j).le_opNorm (finiteSupportToC0 (finiteSupportCoordinateUnit j))
    rw [realC0WeightedReadout_apply, finiteSupportToC0_apply, finiteSupportCoordinateUnit_apply, if_pos rfl,
      mul_one, LinearIsometry.norm_map, finiteSupportCoordinateUnit_norm, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hj] at h
    exact h

private theorem sqrt_coordinate_tendsto_atTop : Tendsto (fun j : ℕ => √((j : ℝ) + 1)) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) atTop atTop at h
  exact Real.tendsto_sqrt_atTop.comp (by simpa only [Nat.cast_add, Nat.cast_one] using h)

/-- The null sequence with positive coordinate `n` equal to `1 / √n`. -/
noncomputable def inverseSquareRootC0 : RealC0Sequences :=
  realC0OfTendstoZero (fun j => 1 / √((j : ℝ) + 1))
    (by simpa only [one_div] using sqrt_coordinate_tendsto_atTop.inv_tendsto_atTop)

theorem inverseSquareRootC0_apply (j : ℕ) : inverseSquareRootC0 j = 1 / √((j : ℝ) + 1) := rfl

theorem realC0WeightedReadout_inverseSquareRoot (j : ℕ) :
    realC0WeightedReadout j inverseSquareRootC0 = √((j : ℝ) + 1) := by
  rw [realC0WeightedReadout_apply, inverseSquareRootC0_apply, mul_one_div]
  have hpos : 0 < √((j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact (div_eq_iff hpos.ne').mpr (by rw [← pow_two, Real.sq_sqrt (by positivity)])

theorem realC0WeightedReadout_inverseSquareRoot_tendsto :
    Tendsto (fun j => realC0WeightedReadout j inverseSquareRootC0) atTop atTop := by
  simp_rw [realC0WeightedReadout_inverseSquareRoot]
  exact sqrt_coordinate_tendsto_atTop

/-- These readouts vanish eventually on the dense finite-support subspace, but have
unbounded norms and are unbounded at the specified null sequence.

Math Workspace anchor: h-3aca59a457f3553d
-/
theorem realC0WeightedReadout_dense_subspace_counterexample :
    (∀ x : RealFiniteSupport, ∀ᶠ j in atTop, realC0WeightedReadout j (finiteSupportToC0 x) = 0) ∧
      ¬ BddAbove (range fun j => realC0WeightedReadout j inverseSquareRootC0) ∧
      ¬ BddAbove (range fun j => ‖realC0WeightedReadout j‖) := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simpa only [realC0WeightedReadout_restrict] using finiteSupportWeightedReadout_eventually_zero x
  · rintro ⟨C, hC⟩
    obtain ⟨j, hj⟩ := ((tendsto_atTop.mp realC0WeightedReadout_inverseSquareRoot_tendsto) (C + 1)).exists
    have h := hj.trans (hC (mem_range_self j))
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨j, hj⟩ := exists_nat_gt C
    have h := hC (mem_range_self j)
    rw [realC0WeightedReadout_norm] at h
    linarith

end MathLibrary.FunctionalAnalysis
