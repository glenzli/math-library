import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

namespace MathLibrary.AlgebraicTopology

noncomputable section

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A based loop class in the convention where multiplication traverses the left loop first. -/
def based_loop_class (p : Path x x) : (FundamentalGroup X x)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))

theorem based_loop_class_mul (p q : Path x x) :
    based_loop_class p * based_loop_class q = based_loop_class (p.trans q) := rfl

/-- Math Workspace anchor: h-6f87603d2036afd2. Change of basepoint in the fundamental groups
with the left-to-right traversal convention of the textbook. -/
def change_basepoint (u : Path x y) : (FundamentalGroup X x)ᵐᵒᵖ ≃* (FundamentalGroup X y)ᵐᵒᵖ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath u).op

theorem change_basepoint_path (u : Path x y) (a : Path x x) :
    change_basepoint u (based_loop_class a) = based_loop_class (u.symm.trans (a.trans u)) := rfl

/-- The conjugating loop starts at the new basepoint, first reverses `v`, and then follows `u`. -/
def basepoint_conjugator (u v : Path x y) : (FundamentalGroup X y)ᵐᵒᵖ :=
  based_loop_class (v.symm.trans u)

theorem basepoint_conjugator_inv (u v : Path x y) :
    (basepoint_conjugator u v)⁻¹ = based_loop_class (u.symm.trans v) := by
  change based_loop_class (v.symm.trans u).symm = based_loop_class (u.symm.trans v)
  rw [Path.trans_symm, Path.symm_symm]

/-- Math Workspace anchor: h-2647f62080387304. Changing the path used for a basepoint change
conjugates the resulting isomorphism by the class of the loop at the new basepoint. -/
theorem change_basepoint_conj (u v : Path x y) (a : (FundamentalGroup X x)ᵐᵒᵖ) :
    basepoint_conjugator u v * change_basepoint u a * (basepoint_conjugator u v)⁻¹ =
      change_basepoint v a := by
  rw [basepoint_conjugator_inv]
  apply MulOpposite.unop_injective
  let path_u := Path.Homotopic.Quotient.mk u
  let path_v := Path.Homotopic.Quotient.mk v
  let loop := FundamentalGroup.toPath a.unop
  change ((path_v.symm.trans path_u).trans (path_u.symm.trans (loop.trans path_u))).trans
      (path_u.symm.trans path_v) = path_v.symm.trans (loop.trans path_v)
  have cancel (suffix : Path.Homotopic.Quotient x y) :
      path_u.trans (path_u.symm.trans suffix) = suffix := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, cancel]

end

end MathLibrary.AlgebraicTopology
