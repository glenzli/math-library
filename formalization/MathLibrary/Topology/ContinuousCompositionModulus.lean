import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Quantitative continuity of composition for compact metric spaces

The modulus is the actual supremum of output distances over all pairs
whose input distance is at most the given threshold. The distance on
continuous maps is Mathlib's actual compact-domain uniform distance.
-/

open Set Filter Topology Metric

namespace MathLibrary.Topology.ContinuousCompositionModulus

variable {X : Type*} [MetricSpace X]

/-- The actual supremum modulus in the textbook. -/
noncomputable def modulus (f : C(X, X)) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, dist x y ≤ t ∧ r = dist (f x) (f y)}

private theorem modulus_bdd [CompactSpace X] (f : C(X, X)) (t : ℝ) :
    BddAbove {r : ℝ | ∃ x y : X, dist x y ≤ t ∧ r = dist (f x) (f y)} := by
  refine ⟨diam (univ : Set X), ?_⟩
  rintro r ⟨x, y, _, rfl⟩
  exact dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)

theorem modulus_nonneg (f : C(X, X)) (t : ℝ) : 0 ≤ modulus f t := by
  apply Real.sSup_nonneg
  rintro r ⟨x, y, _, rfl⟩
  exact dist_nonneg

theorem dist_le_modulus [CompactSpace X] (f : C(X, X)) {t : ℝ} {x y : X} (h : dist x y ≤ t) :
    dist (f x) (f y) ≤ modulus f t :=
  le_csSup (modulus_bdd f t) ⟨x, y, h, rfl⟩

private theorem modulus_le (f : C(X, X)) {t M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y : X, dist x y ≤ t → dist (f x) (f y) ≤ M) :
    modulus f t ≤ M := by
  apply Real.sSup_le _ hM
  rintro r ⟨x, y, hxy, rfl⟩
  exact h x y hxy

theorem modulus_mono [CompactSpace X] (f : C(X, X)) : Monotone (modulus f) := by
  intro s t h
  apply modulus_le f (modulus_nonneg f t)
  intro x y hxy
  exact dist_le_modulus f (hxy.trans h)

theorem modulus_zero (f : C(X, X)) : modulus f 0 = 0 := by
  refine le_antisymm (modulus_le f le_rfl ?_) (modulus_nonneg f 0)
  intro x y h
  have e : x = y := dist_eq_zero.mp (le_antisymm h dist_nonneg)
  simp [e]

theorem modulus_tendsto_zero [CompactSpace X] (f : C(X, X)) :
    Tendsto (modulus f) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro t ht htδ
  have htp : 0 < t := ht
  have ht' : t < δ := by
    simpa [Real.dist_eq, abs_of_nonneg htp.le] using htδ
  have hb : modulus f t ≤ ε / 2 := by
    apply modulus_le f (by positivity)
    intro x y hxy
    exact (h (hxy.trans_lt ht')).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulus_nonneg f t)]
  exact hb.trans_lt (half_lt_self hε)

/-- The exact quantitative composition estimate, for all continuous maps.
Math Workspace anchor: h-3771940ea1b7b8d2
-/
theorem dist_comp_le [CompactSpace X] [Nonempty X] (f f' g g' : C(X, X)) :
    dist (f'.comp g') (f.comp g) ≤ dist f' f + modulus f (dist g' g) := by
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro x
  change dist (f' (g' x)) (f (g x)) ≤ _
  calc
    dist (f' (g' x)) (f (g x)) ≤
        dist (f' (g' x)) (f (g' x)) + dist (f (g' x)) (f (g x)) := dist_triangle _ _ _
    _ ≤ dist f' f + modulus f (dist g' g) :=
      add_le_add (ContinuousMap.dist_apply_le_dist _) (dist_le_modulus f (ContinuousMap.dist_apply_le_dist _))

end MathLibrary.Topology.ContinuousCompositionModulus
