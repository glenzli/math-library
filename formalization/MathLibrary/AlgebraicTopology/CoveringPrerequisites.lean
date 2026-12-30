import Mathlib.Topology.Bases
import Mathlib.Topology.Homotopy.Lifting
import MathLibrary.AlgebraicTopology.BasepointChange

namespace MathLibrary.AlgebraicTopology

open Set TopologicalSpace

section LiftingCriterion

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  {p : E → X} {f : C(Y, X)} {y₀ : Y} {e : E}

/-- A based lift factors the induced fundamental group homomorphism through the covering map. -/
theorem covering_lift_subgroup_le (cover : IsCoveringMap p) (he : p e = f y₀)
    {F : C(Y, E)} (F_base : F y₀ = e) (F_lifts : p ∘ F = f) :
    (FundamentalGroup.map f y₀).range ≤
      (FundamentalGroup.mapOfEq ⟨p, cover.continuous⟩ he).range := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  let lifted : Path e e := (α.map F.continuous).cast F_base.symm F_base.symm
  refine ⟨FundamentalGroup.fromPath (.mk lifted), ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath (.mk ((lifted.map cover.continuous).cast he.symm he.symm)) =
    FundamentalGroup.fromPath (.mk (α.map f.continuous))
  apply congrArg (fun β : Path (f y₀) (f y₀) => FundamentalGroup.fromPath (.mk β))
  apply Path.ext
  funext t
  exact congrFun F_lifts (α t)

/-- Math Workspace anchor: h-f87fac7974269384. A based lift exists uniquely exactly when the
induced fundamental group has image contained in the subgroup of the covering. -/
theorem covering_lift_criterion [PathConnectedSpace Y] [LocPathConnectedSpace Y]
    (cover : IsCoveringMap p) (he : p e = f y₀) :
    (∃! F : C(Y, E), F y₀ = e ∧ p ∘ F = f) ↔
      (FundamentalGroup.map f y₀).range ≤
        (FundamentalGroup.mapOfEq ⟨p, cover.continuous⟩ he).range := by
  refine ⟨?_, cover.existsUnique_continuousMap_lifts_of_range_le he⟩
  rintro ⟨F, ⟨F_base, F_lifts⟩, _⟩
  exact covering_lift_subgroup_le cover he F_base F_lifts

end LiftingCriterion

section Neighborhoods

variable {X : Type*} [TopologicalSpace X]

/-- Each point has an open neighborhood whose based loops contract in the ambient space. -/
def SemilocallySimplyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ ∃ hx : x ∈ U,
    ∀ α : Path (⟨x, hx⟩ : U) ⟨x, hx⟩,
      (α.map continuous_subtype_val).Homotopic (Path.refl x)

/-- An admissible open is path connected, and all its loops contract in the ambient space. -/
def IsAdmissibleCoveringOpen (U : Set X) : Prop :=
  IsOpen U ∧ IsPathConnected U ∧ ∀ x : U, ∀ α : Path x x,
    (α.map continuous_subtype_val).Homotopic (Path.refl (x : X))

/-- In a path-connected subspace, triviality of ambient loop classes at one basepoint implies
triviality at every basepoint. -/
theorem loops_nullhomotopic_of_basepoint {U : Set X} (hU : IsPathConnected U) (x₀ : U)
    (h₀ : ∀ α : Path x₀ x₀, (α.map continuous_subtype_val).Homotopic (Path.refl (x₀ : X)))
    (x : U) (α : Path x x) :
    (α.map continuous_subtype_val).Homotopic (Path.refl (x : X)) := by
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hU
  let u := PathConnectedSpace.somePath x x₀
  let mapped := u.map continuous_subtype_val
  have conjugate : (mapped.symm.trans ((α.map continuous_subtype_val).trans mapped)).Homotopic
      (Path.refl (x₀ : X)) := by
    simpa only [Path.map_trans, ← Path.map_symm] using h₀ (u.symm.trans (α.trans u))
  have conjugate_eq : based_loop_class (mapped.symm.trans
      ((α.map continuous_subtype_val).trans mapped)) = 1 := by
    apply MulOpposite.unop_injective
    exact Path.Homotopic.Quotient.eq.mpr conjugate
  have loop_eq : based_loop_class (α.map continuous_subtype_val) = 1 := by
    apply (change_basepoint mapped).injective
    rw [map_one, change_basepoint_path]
    exact conjugate_eq
  exact Path.Homotopic.Quotient.eq.mp (congrArg MulOpposite.unop loop_eq)

/-- Math Workspace anchor: h-34797543a2195289. In a locally path-connected, semilocally simply
connected space, admissible open sets form a topological basis. -/
theorem admissible_covering_open_basis [LocPathConnectedSpace X] (h : SemilocallySimplyConnected X) :
    IsTopologicalBasis {U : Set X | IsAdmissibleCoveringOpen U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU => hU.1) ?_
  intro x V hxV hV
  obtain ⟨U, hU, hxU, hloops⟩ := h x
  let W := pathComponentIn (U ∩ V) x
  have hxW : x ∈ W := mem_pathComponentIn_self ⟨hxU, hxV⟩
  have hW_connected : IsPathConnected W := isPathConnected_pathComponentIn ⟨hxU, hxV⟩
  have hW_open : IsOpen W := (hU.inter hV).pathComponentIn x
  have hWU : W ⊆ U := fun _ hz => (pathComponentIn_subset hz).1
  have hWV : W ⊆ V := fun _ hz => (pathComponentIn_subset hz).2
  have hW_loops (α : Path (⟨x, hxW⟩ : W) ⟨x, hxW⟩) :
      (α.map continuous_subtype_val).Homotopic (Path.refl x) := by
    let j := ContinuousMap.inclusion hWU
    simpa only [Path.map_map] using hloops (α.map j.continuous)
  exact ⟨W, ⟨hW_open, hW_connected, loops_nullhomotopic_of_basepoint hW_connected ⟨x, hxW⟩ hW_loops⟩,
    hxW, hWV⟩

end Neighborhoods

end MathLibrary.AlgebraicTopology
