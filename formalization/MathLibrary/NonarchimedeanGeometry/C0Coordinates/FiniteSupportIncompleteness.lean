import MathLibrary.NonarchimedeanGeometry.C0OperatorTails.GeometricRankOne

/-!
# Incompleteness of finitely supported sequences

The natural-number coordinate zero has value one. Cutting at coordinate `N` leaves
a tail of exact norm `‖π‖^N`.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.C0Coordinates

open C0OperatorTails

variable {K : Type*} [NontriviallyNormedField K]

/-- The finite-support space carries the topology inherited from the null sequences. -/
def finiteSupportSpace : Set (RestrictedCoefficients K) :=
  {x | (Function.support fun j => x j).Finite}

/-- The geometric sequence starting at power zero. -/
noncomputable def geometricSequence (π : K) (hπ : ‖π‖ < 1) : RestrictedCoefficients K :=
  π⁻¹ • geometricVector π hπ

theorem geometricSequence_apply {π : K} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) (j : ℕ) :
    geometricSequence π hπ j = π^j := by
  rw [geometricSequence, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul,
    geometricVector_apply, pow_succ, ← mul_assoc, mul_comm π⁻¹, mul_assoc, inv_mul_cancel₀ hπ₀,
    mul_one]

theorem geometricSequence_not_finiteSupport {π : K} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) :
    geometricSequence π hπ ∉ finiteSupportSpace := by
  have hsupport : Function.support (fun j => geometricSequence π hπ j) = Set.univ := by
    ext j
    simp [geometricSequence_apply hπ₀ hπ, pow_ne_zero _ hπ₀]
  intro h
  change (Function.support fun j => geometricSequence π hπ j).Finite at h
  rw [hsupport] at h
  exact Set.infinite_univ.not_finite h

/--
Math Workspace anchor: #h-182785e0b6ed44bc

The geometric truncation has the exact textbook error.
-/
theorem norm_geometricSequence_truncation_error {π : K} (hπ₀ : π ≠ 0)
    (hπ : ‖π‖ < 1) (N : ℕ) :
    ‖geometricSequence π hπ - coordinate_truncation N (geometricSequence π hπ)‖ = ‖π‖^N := by
  rw [norm_sub_coordinate_truncation_eq_iSup]
  simp only [geometricSequence_apply hπ₀ hπ, norm_pow]
  letI : Nonempty (Set.Ici N) := ⟨⟨N, Set.mem_Ici.mpr le_rfl⟩⟩
  have hbound (j : Set.Ici N) : ‖π‖^(j : ℕ) ≤ ‖π‖^N :=
    pow_le_pow_of_le_one (norm_nonneg π) hπ.le j.property
  exact le_antisymm (ciSup_le hbound) (le_ciSup ⟨‖π‖^N, by
    rintro _ ⟨j, rfl⟩
    exact hbound j⟩ (⟨N, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici N))

/-- The actual coordinate truncations as elements of the finite-support space. -/
noncomputable def geometricFiniteTruncation (π : K) (hπ : ‖π‖ < 1) (N : ℕ) :
    finiteSupportSpace (K := K) :=
  ⟨coordinate_truncation N (geometricSequence π hπ), support_coordinate_truncation_finite _ _⟩

theorem geometricFiniteTruncation_cauchySeq (π : K) (hπ : ‖π‖ < 1) :
    CauchySeq (geometricFiniteTruncation π hπ) := by
  have h := (tendsto_coordinate_truncation (geometricSequence π hπ)).cauchySeq
  unfold CauchySeq at *
  apply isUniformEmbedding_subtype_val.isUniformInducing.cauchy_map_iff.mp
  simpa only [Filter.map_map] using h

/--
Math Workspace anchor: #h-182785e0b6ed44bc

No finite-support element can be the limit of this sequence of truncations.
-/
theorem geometricFiniteTruncation_no_limit {π : K} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1)
    (x : finiteSupportSpace (K := K)) :
    ¬ Tendsto (geometricFiniteTruncation π hπ) atTop (𝓝 x) := by
  intro h
  have h₁ : Tendsto (fun N => coordinate_truncation N (geometricSequence π hπ)) atTop (𝓝 x.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp h
  have hid := tendsto_nhds_unique h₁ (tendsto_coordinate_truncation (geometricSequence π hπ))
  exact geometricSequence_not_finiteSupport hπ₀ hπ (hid ▸ x.property)

theorem finiteSupportSpace_not_complete {π : K} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) :
    ¬ CompleteSpace (finiteSupportSpace (K := K)) := by
  intro h
  letI := h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (geometricFiniteTruncation_cauchySeq π hπ)
  exact geometricFiniteTruncation_no_limit hπ₀ hπ x hx

end MathLibrary.NonarchimedeanGeometry.C0Coordinates
