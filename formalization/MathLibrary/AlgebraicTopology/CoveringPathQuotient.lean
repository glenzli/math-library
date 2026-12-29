import Mathlib.Data.Setoid.Basic
import Mathlib.GroupTheory.Coset.Defs
import MathLibrary.AlgebraicTopology.CoveringDeckGroup

namespace MathLibrary.AlgebraicTopology

open Set

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- The loop obtained by following the first path and returning by the reverse of the second. -/
def path_return_loop_class {x y : X} (α β : Path.Homotopic.Quotient x y) :
    (FundamentalGroup X x)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (α.trans β.symm))

private theorem path_return_loop_self {x y : X} (α : Path.Homotopic.Quotient x y) :
    path_return_loop_class α α = 1 := by
  apply MulOpposite.unop_injective
  exact Path.Homotopic.Quotient.trans_symm α

private theorem path_return_loop_mul {x y : X} (α β γ : Path.Homotopic.Quotient x y) :
    path_return_loop_class α β * path_return_loop_class β γ = path_return_loop_class α γ := by
  apply MulOpposite.unop_injective
  change (α.trans β.symm).trans (β.trans γ.symm) = α.trans γ.symm
  rw [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc β.symm β γ.symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Paths with the same endpoints are equivalent modulo the subgroup when their return loop
belongs to that subgroup. -/
def subgroupPathSetoid {x : X} (H : Subgroup (FundamentalGroup X x)ᵐᵒᵖ) (y : X) :
    Setoid (Path.Homotopic.Quotient x y) where
  r α β := path_return_loop_class α β ∈ H
  iseqv := by
    refine ⟨fun α => ?_, ?_, ?_⟩
    · rw [path_return_loop_self]
      exact H.one_mem
    · intro α β h
      have h_mul := (path_return_loop_mul α β α).trans (path_return_loop_self α)
      rw [eq_inv_of_mul_eq_one_right h_mul]
      exact H.inv_mem h
    · intro α β γ h₁ h₂
      rw [← path_return_loop_mul α β γ]
      exact H.mul_mem h₁ h₂

/-- Classes of paths ending at `y`, modulo a subgroup of the fundamental group of the source. -/
abbrev SubgroupPathQuotient {x : X} (H : Subgroup (FundamentalGroup X x)ᵐᵒᵖ) (y : X) :=
  Quotient (subgroupPathSetoid H y)

theorem subgroup_path_setoid_mk_iff {x y : X} (H : Subgroup (FundamentalGroup X x)ᵐᵒᵖ)
    (α β : Path x y) :
    subgroupPathSetoid H y (.mk α) (.mk β) ↔ based_loop_class (α.trans β.symm) ∈ H := Iff.rfl

private theorem path_class_symm_trans_rev {x y z : X}
    (α : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y z) :
    (α.trans β).symm = β.symm.trans α.symm := by
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective α
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm a b)

private theorem path_return_loop_append {x y z : X} (α β : Path.Homotopic.Quotient x y)
    (γ : Path.Homotopic.Quotient y z) :
    path_return_loop_class (α.trans γ) (β.trans γ) = path_return_loop_class α β := by
  apply MulOpposite.unop_injective
  change (α.trans γ).trans (β.trans γ).symm = α.trans β.symm
  rw [path_class_symm_trans_rev, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc γ γ.symm β.symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- Right concatenation of paths descends to the subgroup path quotient. -/
def subgroupPathAppend {x y z : X} (H : Subgroup (FundamentalGroup X x)ᵐᵒᵖ)
    (γ : Path.Homotopic.Quotient y z) : SubgroupPathQuotient H y → SubgroupPathQuotient H z :=
  Quotient.map' (fun α => α.trans γ) (by
    intro α β h
    change path_return_loop_class (α.trans γ) (β.trans γ) ∈ H
    rw [path_return_loop_append]
    exact h)

variable {E : Type*} [TopologicalSpace E] {p : E → X}

/-- Two lifted paths reach the same point exactly when their return loop lies in the covering
subgroup. -/
theorem covering_path_endpoint_eq_iff (cover : IsCoveringMap p) {x y : X} (a : ↥(p ⁻¹' {x}))
    (α β : Path.Homotopic.Quotient x y) :
    cover.monodromy α a = cover.monodromy β a ↔ path_return_loop_class α β ∈ covering_subgroup cover a := by
  rw [covering_subgroup_mem_iff]
  change cover.monodromy α a = cover.monodromy β a ↔ cover.monodromy (α.trans β.symm) a = a
  have cancel : cover.monodromy β.symm (cover.monodromy β a) = a := by
    rw [← cover.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, cover.monodromy_refl]
    rfl
  rw [cover.monodromy_trans_apply]
  constructor
  · intro h
    rw [h, cancel]
  · intro h
    exact (cover.monodromy_bijective β.symm).injective (h.trans cancel.symm)

/-- The endpoint of the lift gives a bijection from the subgroup path quotient onto the
actual fibre at `y`. -/
def covering_path_endpoint_equiv [PathConnectedSpace E] (cover : IsCoveringMap p) {x y : X}
    (a : ↥(p ⁻¹' {x})) : SubgroupPathQuotient (covering_subgroup cover a) y ≃ ↥(p ⁻¹' {y}) := by
  let f := fun α : Path.Homotopic.Quotient x y => cover.monodromy α a
  have same (α β : Path.Homotopic.Quotient x y) :
      subgroupPathSetoid (covering_subgroup cover a) y α β ↔ Setoid.ker f α β :=
    (covering_path_endpoint_eq_iff cover a α β).symm
  exact (Quotient.congrRight same).trans
    (Setoid.quotientKerEquivOfSurjective f (covering_path_monodromy_surjective cover a))

theorem covering_path_endpoint_equiv_mk [PathConnectedSpace E] (cover : IsCoveringMap p) {x y : X}
    (a : ↥(p ⁻¹' {x})) (α : Path.Homotopic.Quotient x y) :
    covering_path_endpoint_equiv cover a (Quotient.mk _ α) = cover.monodromy α a := rfl

/-- Math Workspace anchor: h-e438620519eb61cc. The endpoint bijection on the subgroup
path classes above all endpoints. -/
def covering_path_space_equiv [PathConnectedSpace E] (cover : IsCoveringMap p) {x : X}
    (a : ↥(p ⁻¹' {x})) : (Σ y : X, SubgroupPathQuotient (covering_subgroup cover a) y) ≃ E :=
  (Equiv.sigmaCongrRight (fun _ => covering_path_endpoint_equiv cover a)).trans (Equiv.sigmaFiberEquiv p)

theorem covering_path_space_equiv_mk [PathConnectedSpace E] (cover : IsCoveringMap p) {x y : X}
    (a : ↥(p ⁻¹' {x})) (α : Path.Homotopic.Quotient x y) :
    covering_path_space_equiv cover a ⟨y, Quotient.mk _ α⟩ = (cover.monodromy α a : E) := rfl

theorem covering_path_space_equiv_projects [PathConnectedSpace E] (cover : IsCoveringMap p) {x : X}
    (a : ↥(p ⁻¹' {x})) (z : Σ y : X, SubgroupPathQuotient (covering_subgroup cover a) y) :
    p (covering_path_space_equiv cover a z) = z.1 :=
  (covering_path_endpoint_equiv cover a z.2).property

theorem covering_path_endpoint_equiv_append [PathConnectedSpace E] (cover : IsCoveringMap p)
    {x y z : X} (a : ↥(p ⁻¹' {x})) (α : SubgroupPathQuotient (covering_subgroup cover a) y)
    (β : Path.Homotopic.Quotient y z) :
    covering_path_endpoint_equiv cover a (subgroupPathAppend (covering_subgroup cover a) β α) =
      cover.monodromy β (covering_path_endpoint_equiv cover a α) := by
  refine Quotient.inductionOn' α ?_
  intro α
  exact cover.monodromy_trans_apply α β a

private def loop_class_equiv (x : X) : (FundamentalGroup X x)ᵐᵒᵖ ≃ Path.Homotopic.Quotient x x where
  toFun g := FundamentalGroup.toPath g.unop
  invFun γ := MulOpposite.op (FundamentalGroup.fromPath γ)
  left_inv _ := rfl
  right_inv _ := rfl

/-- For loops, the subgroup path quotient is the quotient by right cosets. -/
def subgroup_path_quotient_right_coset_equiv {x : X} (H : Subgroup (FundamentalGroup X x)ᵐᵒᵖ) :
    Quotient (QuotientGroup.rightRel H) ≃ SubgroupPathQuotient H x :=
  Quotient.congr (loop_class_equiv x) (by
    intro g h
    rw [QuotientGroup.rightRel_apply]
    change h * g⁻¹ ∈ H ↔ g * h⁻¹ ∈ H
    rw [← H.inv_mem_iff (x := h * g⁻¹), mul_inv_rev, inv_inv])

/-- Right multiplication by `g` sends the right coset `Ha` to `Hag`. -/
def rightCosetTranslate {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H) :=
  Quotient.map' (fun h => h * g) (by
    intro h k hk
    rw [QuotientGroup.rightRel_apply] at hk ⊢
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using hk)

theorem rightCosetTranslate_mk {G : Type*} [Group G] (H : Subgroup G) (g h : G) :
    rightCosetTranslate H g (Quotient.mk _ h) = Quotient.mk _ (h * g) := rfl

/-- Right cosets of the covering subgroup label the points of the fibre. -/
def covering_fibre_right_coset_equiv [PathConnectedSpace E] (cover : IsCoveringMap p)
    {x : X} (a : ↥(p ⁻¹' {x})) : Quotient (QuotientGroup.rightRel (covering_subgroup cover a)) ≃
      ↥(p ⁻¹' {x}) :=
  (subgroup_path_quotient_right_coset_equiv (covering_subgroup cover a)).trans
    (covering_path_endpoint_equiv cover a)

theorem covering_fibre_right_coset_equiv_mk [PathConnectedSpace E] (cover : IsCoveringMap p)
    {x : X} (a : ↥(p ⁻¹' {x})) (g : (FundamentalGroup X x)ᵐᵒᵖ) :
    covering_fibre_right_coset_equiv cover a (Quotient.mk _ g) = covering_loop_monodromy cover g a := rfl

/-- Math Workspace anchor: h-41aa6104cef354e0. Under the right-coset labelling, lifting a
loop acts by right multiplication. -/
theorem covering_fibre_right_coset_monodromy [PathConnectedSpace E] (cover : IsCoveringMap p)
    {x : X} (a : ↥(p ⁻¹' {x})) (q : Quotient (QuotientGroup.rightRel (covering_subgroup cover a)))
    (g : (FundamentalGroup X x)ᵐᵒᵖ) :
    covering_fibre_right_coset_equiv cover a (rightCosetTranslate (covering_subgroup cover a) g q) =
      covering_loop_monodromy cover g (covering_fibre_right_coset_equiv cover a q) := by
  refine Quotient.inductionOn' q ?_
  intro h
  exact covering_loop_monodromy_mul cover h g a

end

end MathLibrary.AlgebraicTopology
