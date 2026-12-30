import MathLibrary.FunctionalAnalysis.FiniteSupportOperators
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Deleting countably many points and weighted finite-support readouts

Natural coordinate `j` denotes coordinate `j + 1` in the text.
-/

open Filter Set
open scoped BoundedContinuousFunction Topology

namespace MathLibrary.FunctionalAnalysis

section CountableDeletion

variable {S : Type*} [MetricSpace S] [CompleteSpace S]

/-- Deleting a countable set of nonisolated points leaves a dense set.

Math Workspace anchor: h-5627eccc560d571c
-/
theorem dense_compl_countable_nonisolated {D : Set S} (hD : D.Countable)
    (hD' : ∀ p ∈ D, ¬ IsOpen ({p} : Set S)) : Dense Dᶜ := by
  have ho (p : S) (_ : p ∈ D) : IsOpen (({p} : Set S)ᶜ) := isOpen_compl_singleton
  have hd (p : S) (hp : p ∈ D) : Dense (({p} : Set S)ᶜ) := by
    letI : NeBot (𝓝[≠] p) := ⟨fun h => hD' p hp ((isOpen_singleton_iff_punctured_nhds p).mpr h)⟩
    exact dense_compl_singleton p
  have heq : (⋂ p ∈ D, ({p} : Set S)ᶜ) = Dᶜ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h hx => h x hx rfl, fun h p hp hxp => h (hxp ▸ hp)⟩
  rw [← heq]
  exact dense_biInter_of_isOpen ho hD hd

/-- In a countable complete metric space, the isolated points form a dense set.

Math Workspace anchor: h-82f8db2fd7cfb9b4
-/
theorem dense_isolatedPoints_countable [Countable S] : Dense {p : S | IsOpen ({p} : Set S)} := by
  have h := dense_compl_countable_nonisolated
    (Set.to_countable {p : S | ¬ IsOpen ({p} : Set S)}) (fun _ hp => hp)
  simpa only [compl_setOf, not_not] using h

end CountableDeletion

section FiniteSupport

local notation "RealFiniteSupport" => finiteSupportSequences ℝ

/-- The sequence supported at coordinate `j` and equal to one there. -/
noncomputable def finiteSupportCoordinateUnit (j : ℕ) : RealFiniteSupport := by
  let f (k : ℕ) : ℝ := if k = j then 1 else 0
  let v := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f 1 fun k => by
    by_cases h : k = j <;> simp [f, h]
  refine ⟨v, (Set.finite_singleton j).subset fun k hk => ?_⟩
  change k = j
  by_contra h
  exact hk (if_neg h)

theorem finiteSupportCoordinateUnit_apply (j k : ℕ) :
    (finiteSupportCoordinateUnit j : ℕ →ᵇ ℝ) k = if k = j then 1 else 0 :=
  rfl

theorem finiteSupportCoordinateUnit_norm (j : ℕ) : ‖finiteSupportCoordinateUnit j‖ = 1 := by
  change ‖(finiteSupportCoordinateUnit j : ℕ →ᵇ ℝ)‖ = 1
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro k
    rw [finiteSupportCoordinateUnit_apply]
    split <;> simp
  · have h := (finiteSupportCoordinateUnit j : ℕ →ᵇ ℝ).norm_coe_le_norm j
    rw [finiteSupportCoordinateUnit_apply, if_pos rfl, norm_one] at h
    exact h

/-- The functional `x ↦ (j + 1) x_j` on finitely supported sequences. -/
noncomputable def finiteSupportWeightedReadout (j : ℕ) : RealFiniteSupport →L[ℝ] ℝ :=
  ((j : ℝ) + 1) •
    ((BoundedContinuousFunction.evalCLM ℝ j).comp (finiteSupportSequences ℝ).subtypeL)

theorem finiteSupportWeightedReadout_apply (j : ℕ) (x : RealFiniteSupport) :
    finiteSupportWeightedReadout j x = ((j : ℝ) + 1) * (x : ℕ →ᵇ ℝ) j :=
  rfl

/-- Use the usual operator norm for real functionals on the finite-support subspace. -/
noncomputable instance instNormedAddCommGroupFiniteSupportReadouts :
    NormedAddCommGroup (RealFiniteSupport →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ RealFiniteSupport ℝ
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

theorem finiteSupportWeightedReadout_norm (j : ℕ) : ‖finiteSupportWeightedReadout j‖ = (j : ℝ) + 1 := by
  have hj : 0 ≤ (j : ℝ) + 1 := by positivity
  apply le_antisymm
  · apply (finiteSupportWeightedReadout j).opNorm_le_bound hj
    intro x
    change ‖((j : ℝ) + 1) * (x : ℕ →ᵇ ℝ) j‖ ≤ ((j : ℝ) + 1) * ‖x‖
    rw [norm_mul, Real.norm_eq_abs ((j : ℝ) + 1), abs_of_nonneg hj]
    exact mul_le_mul_of_nonneg_left ((x : ℕ →ᵇ ℝ).norm_coe_le_norm j) hj
  · have h := (finiteSupportWeightedReadout j).le_opNorm (finiteSupportCoordinateUnit j)
    change ‖((j : ℝ) + 1) * (finiteSupportCoordinateUnit j : ℕ →ᵇ ℝ) j‖ ≤
      ‖finiteSupportWeightedReadout j‖ * ‖finiteSupportCoordinateUnit j‖ at h
    rw [finiteSupportCoordinateUnit_apply, if_pos rfl,
      mul_one, finiteSupportCoordinateUnit_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hj] at h
    exact h

theorem finiteSupport_coordinates_eventually_zero (x : RealFiniteSupport) :
    ∃ N : ℕ, ∀ j : ℕ, N < j → (x : ℕ →ᵇ ℝ) j = 0 := by
  have hfinite : (Function.support (x : ℕ →ᵇ ℝ)).Finite := x.property
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  exact ⟨N, fun j hj => by
    by_contra h
    exact (not_le_of_gt hj) (hN (show j ∈ Function.support (x : ℕ →ᵇ ℝ) from h))⟩

theorem finiteSupportWeightedReadout_eventually_zero (x : RealFiniteSupport) :
    ∀ᶠ j in atTop, finiteSupportWeightedReadout j x = 0 := by
  obtain ⟨N, hN⟩ := finiteSupport_coordinates_eventually_zero x
  filter_upwards [eventually_gt_atTop N] with j hj
  rw [finiteSupportWeightedReadout_apply, hN j hj, mul_zero]

/-- The weighted readouts on `c₀₀` are pointwise bounded and have unbounded norms.

Math Workspace anchor: h-73844b6caefb4216
-/
theorem finiteSupportWeightedReadout_counterexample :
    ¬ CompleteSpace RealFiniteSupport ∧
      (∀ x : RealFiniteSupport, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖finiteSupportWeightedReadout j x‖ ≤ C) ∧
      ¬ BddAbove (range fun j => ‖finiteSupportWeightedReadout j‖) := by
  refine ⟨(finiteSupportSequences_and_operators_not_complete ℝ).2.1, ?_, ?_⟩
  · intro x
    obtain ⟨N, hN⟩ := finiteSupport_coordinates_eventually_zero x
    refine ⟨((N : ℝ) + 1) * ‖x‖, by positivity, fun j => ?_⟩
    by_cases hj : N < j
    · rw [finiteSupportWeightedReadout_apply, hN j hj, mul_zero, norm_zero]
      positivity
    · have hcast : (j : ℝ) ≤ N := by exact_mod_cast le_of_not_gt hj
      calc
        ‖finiteSupportWeightedReadout j x‖ ≤ ‖finiteSupportWeightedReadout j‖ * ‖x‖ :=
          (finiteSupportWeightedReadout j).le_opNorm x
        _ ≤ ((N : ℝ) + 1) * ‖x‖ := by
          rw [finiteSupportWeightedReadout_norm]
          exact mul_le_mul_of_nonneg_right (add_le_add hcast le_rfl) (norm_nonneg x)
  · rintro ⟨C, hC⟩
    obtain ⟨j, hj⟩ := exists_nat_gt C
    have h := hC (mem_range_self j)
    rw [finiteSupportWeightedReadout_norm] at h
    linarith

/-- The closed level sets in the uniform boundedness proof, indexed by positive integers. -/
def finiteSupportReadoutLevel (m : ℕ) : Set RealFiniteSupport :=
  {x | ∀ j, ‖finiteSupportWeightedReadout j x‖ ≤ (m : ℝ) + 1}

theorem finiteSupportReadoutLevel_closed (m : ℕ) : IsClosed (finiteSupportReadoutLevel m) := by
  have heq : finiteSupportReadoutLevel m =
      ⋂ j : ℕ, {x | ‖finiteSupportWeightedReadout j x‖ ≤ (m : ℝ) + 1} := by
    ext x
    simp [finiteSupportReadoutLevel]
  rw [heq]
  exact isClosed_iInter fun j => isClosed_le (finiteSupportWeightedReadout j).continuous.norm continuous_const

theorem finiteSupportReadoutLevel_cover : (⋃ m : ℕ, finiteSupportReadoutLevel m) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨C, _, hC⟩ := finiteSupportWeightedReadout_counterexample.2.1 x
  obtain ⟨m, hm⟩ := exists_nat_gt C
  exact mem_iUnion.mpr ⟨m, fun j => (hC j).trans (by linarith)⟩

/-- Each closed level set has empty interior, witnessed by a perturbation in one coordinate. -/
theorem finiteSupportReadoutLevel_no_ball (m : ℕ) (x : RealFiniteSupport) {r : ℝ} (hr : 0 < r) :
    ¬ Metric.ball x r ⊆ finiteSupportReadoutLevel m := by
  intro hball
  obtain ⟨N, hN⟩ := finiteSupport_coordinates_eventually_zero x
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ((m : ℝ) + 1) / r)
  let j := max (N + 1) k
  have hNj : N < j := (Nat.lt_succ_self N).trans_le (le_max_left _ _)
  have hkj : (k : ℝ) ≤ j := by exact_mod_cast (le_max_right (N + 1) k)
  have hlarge : (m : ℝ) + 1 < ((j : ℝ) + 1) * (r / 2) := by
    have hkr := (div_lt_iff₀ hr).mp hk
    have hjr := mul_le_mul_of_nonneg_right hkj hr.le
    nlinarith only [hkr, hjr, hr]
  let y := x + (r / 2) • finiteSupportCoordinateUnit j
  have hy : y ∈ Metric.ball x r := by
    change dist (y : ℕ →ᵇ ℝ) (x : ℕ →ᵇ ℝ) < r
    rw [dist_eq_norm]
    change ‖y - x‖ < r
    rw [show y - x = (r / 2) • finiteSupportCoordinateUnit j by
      dsimp [y]
      abel, norm_smul, finiteSupportCoordinateUnit_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  have hyj : (y : ℕ →ᵇ ℝ) j = r / 2 := by
    change (x : ℕ →ᵇ ℝ) j + (r / 2) * (finiteSupportCoordinateUnit j : ℕ →ᵇ ℝ) j = _
    rw [hN j hNj, finiteSupportCoordinateUnit_apply, if_pos rfl, mul_one, zero_add]
  have h := hball hy j
  rw [finiteSupportWeightedReadout_apply, hyj, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  exact (not_lt_of_ge h) hlarge

theorem finiteSupportReadoutLevel_interior (m : ℕ) : interior (finiteSupportReadoutLevel m) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact finiteSupportReadoutLevel_no_ball m x hr hball

end FiniteSupport

end MathLibrary.FunctionalAnalysis
