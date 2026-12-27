import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Reorienting the cells along a weighted discrete Morse path
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.DiscreteMorse.PathOrientation

universe u v

variable {Upper : Type u} {Lower : Type v}

private def orientationUnit (flip : Bool) : ℤˣ := if flip then -1 else 1

@[simp] private theorem orientationUnit_inv (flip : Bool) :
    (orientationUnit flip)⁻¹ = orientationUnit flip := by
  cases flip <;> simp [orientationUnit]

@[simp] private theorem orientationUnit_square (flip : Bool) :
    (orientationUnit flip : ℤ) * (orientationUnit flip : ℤ) = 1 := by
  cases flip <;> simp [orientationUnit]

/-- Reorient the input and output basis elements of the integral incidence matrix.

Math Workspace anchor: h-6b8936e209d253c8 -/
def reorientedIncidence (incidence : Lower → Upper → ℤ) (flip : Sum Upper Lower → Bool)
    (lower : Lower) (upper : Upper) : ℤ :=
  (orientationUnit (flip (.inr lower)) * orientationUnit (flip (.inl upper)) : ℤˣ) *
    incidence lower upper

/-- Reorienting cells preserves precisely which incidence coefficients are zero.

Math Workspace anchor: h-6b8936e209d253c8 -/
theorem reorientedIncidence_zero_iff (incidence : Lower → Upper → ℤ)
    (flip : Sum Upper Lower → Bool) (lower : Lower) (upper : Upper) :
    reorientedIncidence incidence flip lower upper = 0 ↔ incidence lower upper = 0 := by
  unfold reorientedIncidence
  exact mul_eq_zero.trans (or_iff_right (Units.ne_zero _))

/-- Reversing the same orientations twice recovers the actual original coefficients.

Math Workspace anchor: h-6b8936e209d253c8 -/
theorem reorientedIncidence_involutive (incidence : Lower → Upper → ℤ)
    (flip : Sum Upper Lower → Bool) :
    reorientedIncidence (reorientedIncidence incidence flip) flip = incidence := by
  funext lower upper
  simp only [reorientedIncidence, Units.val_mul]
  calc
    _ = ((orientationUnit (flip (.inr lower)) : ℤ) * (orientationUnit (flip (.inr lower)) : ℤ)) *
        ((orientationUnit (flip (.inl upper)) : ℤ) * (orientationUnit (flip (.inl upper)) : ℤ)) *
        incidence lower upper := by ring
    _ = _ := by rw [orientationUnit_square, orientationUnit_square, one_mul, one_mul]

/-- A downward edge is an unpaired nonzero incidence. An upward edge reverses an actual
matching coefficient which is an integer unit. -/
inductive Step (incidence : Lower → Upper → ℤ) (matched : Upper → Lower → Prop) :
    Sum Upper Lower → Sum Upper Lower → Type (max u v)
  | down {upper lower} :
      ¬ matched upper lower → incidence lower upper ≠ 0 → Step incidence matched (.inl upper) (.inr lower)
  | up {upper lower} :
      matched upper lower → (coefficient : ℤˣ) → (coefficient : ℤ) = incidence lower upper →
        Step incidence matched (.inr lower) (.inl upper)

namespace Step

variable {incidence : Lower → Upper → ℤ} {matched : Upper → Lower → Prop}
variable {source target : Sum Upper Lower}

/-- Descending uses the incidence itself. Reversing a match uses its negative inverse. -/
def weight : Step incidence matched source target → ℤ
  | @Step.down _ _ _ _ upper lower _ _ => incidence lower upper
  | up _ coefficient _ => -((coefficient⁻¹ : ℤˣ) : ℤ)

/-- The same matched or unpaired edge after reorienting the incidence matrix.

Math Workspace anchor: h-6b8936e209d253c8 -/
def reorient (flip : Sum Upper Lower → Bool) :
    Step incidence matched source target → Step (reorientedIncidence incidence flip) matched source target
  | @Step.down _ _ _ _ upper lower unmatched nonzero =>
      .down unmatched (mul_ne_zero (Units.ne_zero _) nonzero)
  | @Step.up _ _ _ _ upper lower paired coefficient actual =>
      .up paired (orientationUnit (flip (.inr lower)) * coefficient * orientationUnit (flip (.inl upper))) (by
        simp only [reorientedIncidence, Units.val_mul, actual]
        ring)

/-- Math Workspace anchor: h-6b8936e209d253c8 -/
theorem weight_reorient (flip : Sum Upper Lower → Bool) (edge : Step incidence matched source target) :
    (edge.reorient flip).weight =
      (orientationUnit (flip source) : ℤ) * edge.weight * (orientationUnit (flip target) : ℤ) := by
  cases edge
  · simp only [reorient, weight, reorientedIncidence, Units.val_mul]
    ring
  · simp only [reorient, weight, mul_inv_rev, orientationUnit_inv, Units.val_mul]
    ring

end Step

/-- A finite path of legitimate matched and unpaired steps. -/
inductive Path (incidence : Lower → Upper → ℤ) (matched : Upper → Lower → Prop) :
    Sum Upper Lower → Sum Upper Lower → Type (max u v)
  | nil (cell) : Path incidence matched cell cell
  | cons {source middle target} : Step incidence matched source middle →
      Path incidence matched middle target → Path incidence matched source target

namespace Path

variable {incidence : Lower → Upper → ℤ} {matched : Upper → Lower → Prop}
variable {source target : Sum Upper Lower}

/-- The product of all downward and upward weights. -/
def weight : {start finish : Sum Upper Lower} → Path incidence matched start finish → ℤ
  | _, _, .nil _ => 1
  | _, _, .cons edge rest => edge.weight * weight rest

/-- Reorientation preserves the underlying route and changes only its coefficients.

Math Workspace anchor: h-6b8936e209d253c8 -/
def reorient (flip : Sum Upper Lower → Bool) :
    {start finish : Sum Upper Lower} → Path incidence matched start finish →
      Path (reorientedIncidence incidence flip) matched start finish
  | _, _, .nil cell => .nil cell
  | _, _, .cons edge rest => .cons (edge.reorient flip) (reorient flip rest)

/-- Each internal orientation sign occurs twice in the product. Only the two endpoint
signs remain when comparing the path weights.

Math Workspace anchor: h-6b8936e209d253c8 -/
theorem weight_reorient (flip : Sum Upper Lower → Bool) (path : Path incidence matched source target) :
    (path.reorient flip).weight =
      (orientationUnit (flip source) : ℤ) * path.weight * (orientationUnit (flip target) : ℤ) := by
  induction path with
  | nil cell =>
      simpa only [reorient, weight, mul_one] using (orientationUnit_square (flip cell)).symm
  | @cons source middle target edge rest rest_weights =>
      simp only [reorient, weight, Step.weight_reorient, rest_weights]
      have square := orientationUnit_square (flip middle)
      calc
        _ = (orientationUnit (flip source) : ℤ) * edge.weight * rest.weight *
            (orientationUnit (flip target) : ℤ) *
            ((orientationUnit (flip middle) : ℤ) * (orientationUnit (flip middle) : ℤ)) := by ring
        _ = _ := by rw [square, mul_one]; ring

/-- Changing any orientations away from the two endpoints preserves the weight of every
actual matching path.

Math Workspace anchor: h-6b8936e209d253c8 -/
theorem weight_reorient_fixed_endpoints (flip : Sum Upper Lower → Bool)
    (path : Path incidence matched source target) (source_fixed : flip source = false)
    (target_fixed : flip target = false) :
    (path.reorient flip).weight = path.weight := by
  rw [weight_reorient, source_fixed, target_fixed]
  simp [orientationUnit]

/-- Reversing the orientation of a single cell leaves paths with other endpoints unchanged.

Math Workspace anchor: h-6b8936e209d253c8 -/
theorem weight_change_single_internal (cell : Sum Upper Lower)
    (path : Path incidence matched source target) (source_ne : source ≠ cell) (target_ne : target ≠ cell) :
    ((path.reorient (fun x => by classical exact decide (x = cell))).weight) = path.weight := by
  classical
  exact weight_reorient_fixed_endpoints _ path (by simp [source_ne]) (by simp [target_ne])

end Path

end MathLibrary.Topology.DiscreteMorse.PathOrientation
