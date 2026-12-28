import MathLibrary.Topology.ContinuousCompositionModulus
import Mathlib.Topology.Algebra.Group.Defs

/-!
# Uniform topology on the homeomorphism group of a compact metric space

The metric is exactly the one induced from the compact-domain uniform
metric on continuous maps. The inverse estimate uses the actual supremum
modulus of the fixed inverse, constructed in the preceding source theorem.
No stronger metric is installed globally.
-/

open Set Filter Topology
open MathLibrary.Topology.ContinuousCompositionModulus

namespace MathLibrary.Topology.HomeomorphismUniformGroup

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A homeomorphism as an actual continuous map. -/
def homeoMap (f : X ≃ₜ X) : C(X, X) := ⟨f, f.continuous⟩

omit [CompactSpace X] in
theorem homeoMap_injective : Function.Injective (homeoMap (X := X)) := by
  intro f g h
  ext x
  exact congrArg (fun k : C(X, X) => k x) h

/-- The exact uniform metric, as a named local structure. -/
noncomputable abbrev uniformMetric : MetricSpace (X ≃ₜ X) :=
  MetricSpace.induced homeoMap homeoMap_injective inferInstance

/-- The usual algebraic group with multiplication given by composition. -/
abbrev homeoGroup : Group (X ≃ₜ X) where
  mul f g := g.trans f
  one := Homeomorph.refl X
  inv := Homeomorph.symm
  one_mul f := by ext x; rfl
  mul_one f := by ext x; rfl
  mul_assoc f g h := by ext x; rfl
  inv_mul_cancel f := by ext x; exact f.symm_apply_apply x

noncomputable local instance : MetricSpace (X ≃ₜ X) := uniformMetric
local instance : Group (X ≃ₜ X) := homeoGroup

theorem homeoMap_isometry : Isometry (homeoMap (X := X)) :=
  Isometry.of_dist_eq fun _ _ => rfl

variable [Nonempty X]

/-- The exact inverse error inequality of the textbook.
Math Workspace anchor: h-a15ae01a59ce4459
-/
theorem dist_inverse_le (h h' : X ≃ₜ X) :
    dist h'.symm h.symm ≤ modulus (homeoMap h.symm) (dist h' h) := by
  change dist (homeoMap h'.symm) (homeoMap h.symm) ≤ _
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro y
  change dist (h'.symm y) (h.symm y) ≤ _
  calc
    dist (h'.symm y) (h.symm y) =
        dist (h.symm (h (h'.symm y))) (h.symm (h' (h'.symm y))) := by simp
    _ ≤ modulus (homeoMap h.symm) (dist h' h) := by
      apply dist_le_modulus (homeoMap h.symm) (x := h (h'.symm y)) (y := h' (h'.symm y))
      change dist (h (h'.symm y)) (h' (h'.symm y)) ≤ dist (homeoMap h') (homeoMap h)
      rw [dist_comm (h (h'.symm y)) (h' (h'.symm y))]
      exact ContinuousMap.dist_apply_le_dist (f := homeoMap h') (g := homeoMap h) (h'.symm y)

/-- Inversion is continuous in the original uniform metric.
Math Workspace anchor: h-a15ae01a59ce4459
-/
theorem continuous_inverse : Continuous (Homeomorph.symm : (X ≃ₜ X) → (X ≃ₜ X)) := by
  rw [Metric.continuous_iff]
  intro h ε hε
  obtain ⟨δ, hδ, hd⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (modulus_tendsto_zero (homeoMap h.symm))) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro h' hht
  have hb : modulus (homeoMap h.symm) (dist h' h) < ε := by
    by_cases hz : dist h' h = 0
    · rw [hz, modulus_zero]
      exact hε
    · have hp : 0 < dist h' h := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
      have ht : dist h' h ∈ Set.Ioi (0 : ℝ) := hp
      have hh := hd ht (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hht)
      simpa [Real.dist_eq, abs_of_nonneg (modulus_nonneg _ _)] using hh
  exact (dist_inverse_le h h').trans_lt hb

omit [Nonempty X] in
/-- Composition is jointly continuous in the induced compact-open topology. -/
theorem continuous_compose : Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) => p.1 * p.2) := by
  apply homeoMap_isometry.isEmbedding.continuous_iff.mpr
  exact ContinuousMap.continuous_comp'.comp
    ((homeoMap_isometry.continuous.comp continuous_snd).prodMk
      (homeoMap_isometry.continuous.comp continuous_fst))

/-- The actual homeomorphism group is a topological group in the uniform topology.
Math Workspace anchor: h-a15ae01a59ce4459
-/
theorem uniform_topological_group : IsTopologicalGroup (X ≃ₜ X) := by
  letI : ContinuousMul (X ≃ₜ X) := ⟨continuous_compose⟩
  letI : ContinuousInv (X ≃ₜ X) := ⟨continuous_inverse⟩
  exact ⟨⟩

end MathLibrary.Topology.HomeomorphismUniformGroup
