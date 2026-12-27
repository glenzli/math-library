import MathLibrary.Topology.CompactIsometryGroup

/-!
# Controlling uniform distances between isometries using a finite net
-/

open Set Metric BoundedContinuousFunction

namespace MathLibrary.Topology.IsometryFiniteNet

open MathLibrary.Topology.CompactIsometryGroup

variable {X : Type*} [MetricSpace X] [CompactSpace X]

noncomputable local instance uniformMetricInst : MetricSpace (X ≃ᵢ X) := uniformMetric X

/-- Math Workspace anchor: h-9cfb5588a4351a96
For a nonempty finite strict delta-net, the maximum pointwise distance
on the net lies below the uniform distance, and the latter exceeds
the net maximum by less than 2 * delta. -/
theorem finite_net_uniform_dist (P : Finset X) (hP : P.Nonempty)
    {δ : ℝ} (hnet : ∀ x : X, ∃ y ∈ P, dist x y < δ) (f g : X ≃ᵢ X) :
    P.sup' hP (fun y => dist (f y) (g y)) ≤ dist f g ∧
      dist f g < 2 * δ + P.sup' hP (fun y => dist (f y) (g y)) := by
  constructor
  · apply Finset.sup'_le hP
    intro y _
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := toBounded f) (g := toBounded g) y
  · haveI : Nonempty X := ⟨hP.choose⟩
    obtain ⟨x, hx⟩ := uniform_dist_attained f g
    obtain ⟨y, hy, hxy⟩ := hnet x
    have h₁ := dist_triangle (f x) (f y) (g x)
    have h₂ := dist_triangle (f y) (g y) (g x)
    rw [f.dist_eq] at h₁
    rw [g.dist_eq, dist_comm y x] at h₂
    have hymax : dist (f y) (g y) ≤ P.sup' hP (fun y => dist (f y) (g y)) :=
      Finset.le_sup' (fun z : X => dist (f z) (g z)) hy
    rw [hx]
    linarith

end MathLibrary.Topology.IsometryFiniteNet
