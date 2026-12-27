import MathLibrary.Topology.Rips.Filtration
import Mathlib.Tactic.NormNum

/-! # A duplicated vertex in a two-point Rips filtration -/

namespace MathLibrary.Topology.Rips

open Finset

/-- The vertices \(0,1\) are copies of the first point, and vertex \(2\) is the other point. -/
def duplicate_projection (i : Fin 3) : Bool := decide (i = 2)

/-- The dissimilarity is zero within each fiber and one between the two different fibers. -/
def duplicate_dist : Fin 3 → Fin 3 → ℝ :=
  pullback (fun x y : Bool => if x = y then 0 else 1) duplicate_projection

/-- At threshold zero there is one edge on the duplicated vertices and one isolated vertex.

Math Workspace anchor: h-90418482e4dfcfe7 重复点的两个 Rips 层。 -/
theorem duplicate_zero_faces (σ : Finset (Fin 3)) :
    σ ∈ (rips duplicate_dist 0).faces ↔
      σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {2}) := by
  constructor
  · intro hσ
    refine ⟨hσ.1, ?_⟩
    by_cases h₂ : (2 : Fin 3) ∈ σ
    · right
      intro w hw
      have he : duplicate_projection w = duplicate_projection 2 := by
        by_contra h
        have hab := hσ.2 w hw 2 h₂
        change (if duplicate_projection w = duplicate_projection 2 then (0 : ℝ) else 1) ≤ 0 at hab
        rw [if_neg h] at hab
        norm_num at hab
      have he' : w = (2 : Fin 3) := by
        simpa [duplicate_projection] using he
      simp [he']
    · left
      intro w hw
      have hw₂ : w ≠ (2 : Fin 3) := fun e => h₂ (e ▸ hw)
      fin_cases w <;> simp_all
  · rintro ⟨hne, hσ⟩
    refine ⟨hne, ?_⟩
    intro u hu v hv
    have he : duplicate_projection u = duplicate_projection v := by
      rcases hσ with hσ | hσ
      · have hu' : u ≠ (2 : Fin 3) := fun e => (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (e ▸ hσ hu)
        have hv' : v ≠ (2 : Fin 3) := fun e => (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (e ▸ hσ hv)
        simp [duplicate_projection, hu', hv']
      · have hu' := Finset.mem_singleton.mp (hσ hu)
        have hv' := Finset.mem_singleton.mp (hσ hv)
        rw [hu', hv']
    simp [duplicate_dist, pullback, he]

/-- At threshold one the full three-vertex simplex is present.

Math Workspace anchor: h-90418482e4dfcfe7 重复点的两个 Rips 层。 -/
theorem duplicate_one_full : rips duplicate_dist 1 = ⊤ := by
  apply le_antisymm le_top _
  intro σ hσ
  refine ⟨hσ, ?_⟩
  intro u _ v _
  by_cases h : duplicate_projection u = duplicate_projection v
  · norm_num [duplicate_dist, pullback, h]
  · simp [duplicate_dist, pullback, h]

end MathLibrary.Topology.Rips
