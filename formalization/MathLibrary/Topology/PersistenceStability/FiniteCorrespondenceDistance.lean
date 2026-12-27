import MathLibrary.Topology.Rips.Correspondence
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# The finite correspondence definition of the Gromov--Hausdorff distance
-/

open scoped Classical

namespace MathLibrary.Topology.Rips.Correspondence

variable {X Y : Type*}
variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]

noncomputable section

private def fullCorrespondence : Correspondence X Y where
  points := Set.univ
  fst_surjective x := ⟨⟨(x, Classical.choice inferInstance), Set.mem_univ _⟩, rfl⟩
  snd_surjective y := ⟨⟨(Classical.choice inferInstance, y), Set.mem_univ _⟩, rfl⟩

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y] in
private theorem finite_correspondences : Finite (Correspondence X Y) :=
  Finite.of_injective (fun R : Correspondence X Y => R.points) (by
    intro R S h
    cases R
    cases S
    congr)

private def distortions : Finset ℝ :=
  letI : Finite (Correspondence X Y) := finite_correspondences
  letI : Fintype (Correspondence X Y) := Fintype.ofFinite _
  Finset.univ.image (fun R : Correspondence X Y => R.distortion)

omit [Nonempty Y] in
private theorem mem_distortions (value : ℝ) :
    value ∈ (distortions (X := X) (Y := Y)) ↔ ∃ R : Correspondence X Y, R.distortion = value := by
  letI : Finite (Correspondence X Y) := finite_correspondences
  letI : Fintype (Correspondence X Y) := Fintype.ofFinite _
  change value ∈ Finset.univ.image (fun R : Correspondence X Y => R.distortion) ↔ _
  simp

private theorem distortions_nonempty : (distortions (X := X) (Y := Y)).Nonempty :=
  ⟨(fullCorrespondence (X := X) (Y := Y)).distortion, (mem_distortions _).mpr ⟨fullCorrespondence, rfl⟩⟩

/-- For finite nonempty spaces, minimize the correspondence distortion and divide by two.

Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
def finiteGH : ℝ :=
  (distortions (X := X) (Y := Y)).min' distortions_nonempty / 2

/-- Math Workspace anchor: h-bb3ad69c1d2cc6dd -/
theorem distortion_of_minimizer :
    ∃ R : Correspondence X Y, R.distortion = 2 * finiteGH (X := X) (Y := Y) := by
  have member := Finset.min'_mem (distortions (X := X) (Y := Y)) distortions_nonempty
  obtain ⟨R, equals⟩ := (mem_distortions _).mp member
  exact ⟨R, by rw [finiteGH, equals]; ring⟩

theorem finiteGH_le_half_distortion (R : Correspondence X Y) :
    finiteGH (X := X) (Y := Y) ≤ R.distortion / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.min'_le _ _ ((mem_distortions _).mpr ⟨R, rfl⟩)

end

end MathLibrary.Topology.Rips.Correspondence
