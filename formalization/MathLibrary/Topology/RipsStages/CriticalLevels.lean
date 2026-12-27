import MathLibrary.Topology.Rips.Filtration
import Mathlib.Data.Finset.Sort

/-!
# Finite threshold stages of a Rips filtration

The pairwise distances include the diagonal. Each real threshold determines the greatest
entered distance, or a fixed level below every pairwise distance if none has entered.
The finite ordered set of levels reproduces all the original Rips complexes.
-/

namespace MathLibrary.Topology.RipsStages

open Finset Set
open MathLibrary.Topology.Rips (rips rips_mono mem_rips_faces)

noncomputable section

variable {V : Type*} [Fintype V] (d : V → V → ℝ)

/-- The set of values of the distance function on ordered pairs, including diagonal pairs. -/
def pairwise_thresholds : Finset ℝ :=
  Finset.univ.image (fun p : V × V => d p.1 p.2)

theorem mem_pairwise_thresholds {a : ℝ} :
    a ∈ pairwise_thresholds d ↔ ∃ u v, d u v = a := by
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, _, he⟩ := Finset.mem_image.mp h
    exact ⟨u, v, he⟩
  · rintro ⟨u, v, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (u, v))

/-- A distinguished level strictly below the pairwise thresholds, with zero as the
convention for an empty vertex type.

Math Workspace anchor: h-153721933f4b7ad2 -/
def initial_level : ℝ :=
  if h : (pairwise_thresholds d).Nonempty then (pairwise_thresholds d).min' h - 1 else 0

/-- Math Workspace anchor: h-153721933f4b7ad2 -/
theorem initial_level_lt {a : ℝ} (ha : a ∈ pairwise_thresholds d) :
    initial_level d < a := by
  rw [initial_level, dif_pos ⟨a, ha⟩]
  exact (sub_lt_self _ zero_lt_one).trans_le (Finset.min'_le _ a ha)

/-- The finite chain of levels consists of the pairwise thresholds and the initial level. -/
def critical_levels : Finset ℝ :=
  insert (initial_level d) (pairwise_thresholds d)

/-- Pairwise thresholds at or below the input threshold. -/
def entered_levels (r : ℝ) : Finset ℝ :=
  (pairwise_thresholds d).filter (· ≤ r)

theorem mem_entered_levels {a r : ℝ} :
    a ∈ entered_levels d r ↔ a ∈ pairwise_thresholds d ∧ a ≤ r :=
  Finset.mem_filter

theorem entered_levels_mono : Monotone (entered_levels d) := by
  intro r s hrs a ha
  obtain ⟨hp, hr⟩ := (mem_entered_levels d).mp ha
  exact (mem_entered_levels d).mpr ⟨hp, hr.trans hrs⟩

/-- Use the largest entered distance. Below the first pairwise threshold, use the initial
level even if the input threshold is itself below this representative. -/
def threshold_level (r : ℝ) : ℝ :=
  if h : (entered_levels d r).Nonempty then (entered_levels d r).max' h else initial_level d

theorem threshold_level_eq_initial {r : ℝ} (h : ¬(entered_levels d r).Nonempty) :
    threshold_level d r = initial_level d := by
  rw [threshold_level, dif_neg h]

theorem threshold_level_is_greatest {r : ℝ} (h : (entered_levels d r).Nonempty) :
    IsGreatest (↑(entered_levels d r) : Set ℝ) (threshold_level d r) := by
  rw [threshold_level, dif_pos h]
  exact ⟨Finset.max'_mem _ h, fun a ha => Finset.le_max' _ a ha⟩

theorem threshold_level_mono : Monotone (threshold_level d) := by
  intro r s hrs
  by_cases hr : (entered_levels d r).Nonempty
  · have hmem : threshold_level d r ∈ entered_levels d s :=
      entered_levels_mono d hrs (threshold_level_is_greatest d hr).1
    exact (threshold_level_is_greatest d ⟨_, hmem⟩).2 hmem
  · rw [threshold_level_eq_initial d hr]
    by_cases hs : (entered_levels d s).Nonempty
    · have hmem := (mem_entered_levels d).mp (threshold_level_is_greatest d hs).1
      exact (initial_level_lt d hmem.1).le
    · rw [threshold_level_eq_initial d hs]

theorem threshold_level_mem_critical (r : ℝ) : threshold_level d r ∈ critical_levels d := by
  by_cases hr : (entered_levels d r).Nonempty
  · have hmem := (mem_entered_levels d).mp (threshold_level_is_greatest d hr).1
    exact Finset.mem_insert_of_mem hmem.1
  · rw [threshold_level_eq_initial d hr]
    exact Finset.mem_insert_self _ _

theorem threshold_level_eq_self_of_mem {a : ℝ} (ha : a ∈ critical_levels d) :
    threshold_level d a = a := by
  rcases Finset.mem_insert.mp ha with rfl | hp
  · apply threshold_level_eq_initial
    rintro ⟨b, hb⟩
    obtain ⟨hpair, hle⟩ := (mem_entered_levels d).mp hb
    exact (initial_level_lt d hpair).not_ge hle
  · have hb : a ∈ entered_levels d a := (mem_entered_levels d).mpr ⟨hp, le_rfl⟩
    have hmax := threshold_level_is_greatest d ⟨_, hb⟩
    exact le_antisymm ((mem_entered_levels d).mp hmax.1).2 (hmax.2 hb)

theorem range_threshold_level :
    Set.range (threshold_level d) = (↑(critical_levels d) : Set ℝ) := by
  ext a
  constructor
  · rintro ⟨r, rfl⟩
    exact threshold_level_mem_critical d r
  · intro ha
    exact ⟨a, threshold_level_eq_self_of_mem d ha⟩

theorem finite_range_threshold_level : (Set.range (threshold_level d)).Finite := by
  rw [range_threshold_level]
  exact Finset.finite_toSet _

/-- Replacement of a threshold by its representative preserves every pairwise test. -/
theorem pairwise_le_threshold_level_iff {a : ℝ} (ha : a ∈ pairwise_thresholds d) (r : ℝ) :
    a ≤ threshold_level d r ↔ a ≤ r := by
  constructor
  · intro h
    by_cases hr : (entered_levels d r).Nonempty
    · exact h.trans ((mem_entered_levels d).mp (threshold_level_is_greatest d hr).1).2
    · rw [threshold_level_eq_initial d hr] at h
      exact ((initial_level_lt d ha).not_ge h).elim
  · intro h
    have hmem : a ∈ entered_levels d r := (mem_entered_levels d).mpr ⟨ha, h⟩
    exact (threshold_level_is_greatest d ⟨a, hmem⟩).2 hmem

/-- Math Workspace anchor: h-153721933f4b7ad2 -/
theorem distance_le_threshold_level_iff (u v : V) (r : ℝ) :
    d u v ≤ threshold_level d r ↔ d u v ≤ r :=
  pairwise_le_threshold_level_iff d ((mem_pairwise_thresholds d).mpr ⟨u, v, rfl⟩) r

/-- Each representative has exactly the same faces as the original threshold. -/
theorem rips_threshold_level (r : ℝ) : rips d (threshold_level d r) = rips d r := by
  apply PreAbstractSimplicialComplex.ext
  ext σ
  simp only [mem_rips_faces, distance_le_threshold_level_iff]

/-- Math Workspace anchor: h-153721933f4b7ad2 -/
theorem rips_initial_level : rips d (initial_level d) = ⊥ := by
  apply le_antisymm _ bot_le
  intro σ hσ
  obtain ⟨v, hv⟩ := hσ.1
  have hpair : d v v ∈ pairwise_thresholds d :=
    (mem_pairwise_thresholds d).mpr ⟨v, v, rfl⟩
  exact (initial_level_lt d hpair).not_ge (hσ.2 v hv v hv)

theorem pairwise_thresholds_of_is_empty [IsEmpty V] : pairwise_thresholds d = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨v, _, _⟩ := (mem_pairwise_thresholds d).mp ha
  exact isEmptyElim v

theorem threshold_level_of_is_empty [IsEmpty V] (r : ℝ) : threshold_level d r = 0 := by
  simp [threshold_level, entered_levels, initial_level, pairwise_thresholds_of_is_empty d]

/-- The order isomorphism enumerating all critical levels, from lowest to highest. -/
def ordered_levels : Fin (critical_levels d).card ≃o critical_levels d :=
  (critical_levels d).orderIsoOfFin rfl

/-- The index of a real threshold in the finite enumeration of stages. -/
def stage_index : ℝ →o Fin (critical_levels d).card where
  toFun r := (ordered_levels d).symm ⟨threshold_level d r, threshold_level_mem_critical d r⟩
  monotone' := fun _ _ h => (ordered_levels d).symm.monotone (threshold_level_mono d h)

/-- Math Workspace anchor: h-153721933f4b7ad2 -/
theorem stage_index_surjective : Function.Surjective (stage_index d) := by
  intro j
  let a := ordered_levels d j
  refine ⟨a.val, ?_⟩
  apply (ordered_levels d).injective
  change ordered_levels d ((ordered_levels d).symm
    ⟨threshold_level d a.val, threshold_level_mem_critical d a.val⟩) = a
  rw [OrderIso.apply_symm_apply]
  exact Subtype.ext (threshold_level_eq_self_of_mem d a.property)

/-- The finite filtration evaluated at the enumerated levels. -/
def finite_stages : Fin (critical_levels d).card →o PreAbstractSimplicialComplex V where
  toFun i := rips d (ordered_levels d i).val
  monotone' := fun _ _ h => rips_mono d ((ordered_levels d).monotone h)

/-- The real-indexed filtration factors through the finite chain of stages.

Math Workspace anchor: h-153721933f4b7ad2 -/
theorem rips_factors_through_finite_stages :
    rips d = finite_stages d ∘ stage_index d := by
  funext r
  change rips d r = rips d (ordered_levels d ((ordered_levels d).symm
    ⟨threshold_level d r, threshold_level_mem_critical d r⟩)).val
  rw [OrderIso.apply_symm_apply]
  exact (rips_threshold_level d r).symm

end

end MathLibrary.Topology.RipsStages
