import Mathlib.Topology.Homotopy.Lifting

namespace MathLibrary.AlgebraicTopology

open Set unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A covering map induces an injective homomorphism on the fundamental group. -/
theorem covering_fundamental_group_injective (cover : IsCoveringMap p) (e : E) :
    Function.Injective (FundamentalGroup.map ⟨p, cover.continuous⟩ e) :=
  cover.injective_path_homotopic_map e e

/-- Math Workspace anchor: h-c43d1d80c0a32b0d. The image of a covering map on fundamental
groups consists of the classes with closed lifts. -/
theorem covering_fundamental_group_range_iff (cover : IsCoveringMap p) (e : E)
    (γ : Path.Homotopic.Quotient (p e) (p e)) :
    FundamentalGroup.fromPath γ ∈ (FundamentalGroup.map ⟨p, cover.continuous⟩ e).range ↔
      cover.monodromy γ ⟨e, rfl⟩ = ⟨e, rfl⟩ := by
  constructor
  · rintro ⟨a, rfl⟩
    exact cover.monodromy_map (FundamentalGroup.toPath a)
  · obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    intro closed
    let Γ := cover.liftPath α.toContinuousMap e α.source
    have end_eq : Γ 1 = e := congrArg Subtype.val closed
    let lifted : Path e e := ⟨Γ, cover.liftPath_zero .., end_eq⟩
    refine ⟨FundamentalGroup.fromPath (.mk lifted), ?_⟩
    have projection : lifted.map cover.continuous = α := by
      ext t
      exact congrFun (cover.liftPath_lifts α.toContinuousMap e α.source) t
    change FundamentalGroup.fromPath (.mk (lifted.map cover.continuous)) = _
    rw [projection]

end MathLibrary.AlgebraicTopology
