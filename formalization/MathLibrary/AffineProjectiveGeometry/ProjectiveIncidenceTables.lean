import MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateChanges
import MathLibrary.AffineProjectiveGeometry.ProjectivePlaneDuality
import Mathlib.LinearAlgebra.Dual.Basis

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTables

open Module ProjectiveCoordinateChanges ProjectivePlaneDuality
open scoped Matrix

noncomputable section

variable {ι κ ν : Type*} [Fintype ι]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The representative vectors of the given points, assembled as columns in the basis. -/
def pointColumns (b : Basis ι ℝ V) (v : κ → V) : Matrix ι κ ℝ := fun i j => b.repr (v j) i

/-- The functional equations of the given lines, assembled as rows in the basis. -/
def equationRows (b : Basis ι ℝ V) (f : ν → Dual ℝ V) : Matrix ν ι ℝ := fun i j => equationRow b (f i) j

/-- The corresponding matrix entry is the actual value of the functional on the representative. -/
theorem incidenceTable_apply (b : Basis ι ℝ V) (f : ν → Dual ℝ V) (v : κ → V) (i : ν) (j : κ) :
    (equationRows b f * pointColumns b v) i j = f i (v j) :=
  (evaluation_eq_dotProduct b (f i) (v j)).symm

/-- A zero entry is exactly the incidence of the corresponding point and line. -/
theorem incidenceTable_zero_iff [FiniteDimensional ℝ V] (hDim : finrank ℝ V = 3)
    (b : Basis ι ℝ V) (f : ν → Dual ℝ V) (v : κ → V)
    (hf : ∀ i, f i ≠ 0) (hv : ∀ j, v j ≠ 0) (i : ν) (j : κ) :
    (equationRows b f * pointColumns b v) i j = 0 ↔
      Incident (Projectivization.mk ℝ (v j) (hv j)) (functionalLine hDim (f i) (hf i)) := by
  rw [incidenceTable_apply, mk_incident_functionalLine_iff]

/-- Scaling the chosen representatives scales the corresponding row and column in the table. -/
theorem incidenceTable_scale_apply (b : Basis ι ℝ V) (f : ν → Dual ℝ V) (v : κ → V)
    (r : ν → ℝ) (s : κ → ℝ) (i : ν) (j : κ) :
    (equationRows b (fun k => r k • f k) * pointColumns b (fun k => s k • v k)) i j =
      (r i * s j) * (equationRows b f * pointColumns b v) i j := by
  rw [incidenceTable_apply, incidenceTable_apply]
  simp [LinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]

/-- Nonzero changes of representatives preserve precisely the zero entries. -/
theorem incidenceTable_scale_zero_iff (b : Basis ι ℝ V) (f : ν → Dual ℝ V) (v : κ → V)
    (r : ν → ℝ) (s : κ → ℝ) (i : ν) (j : κ) (hr : r i ≠ 0) (hs : s j ≠ 0) :
    (equationRows b (fun k => r k • f k) * pointColumns b (fun k => s k • v k)) i j = 0 ↔
      (equationRows b f * pointColumns b v) i j = 0 := by
  rw [incidenceTable_scale_apply, mul_eq_zero, or_iff_right (mul_ne_zero hr hs)]

/-- In the dual basis the old equation rows become the columns of the new points. -/
theorem dual_pointColumns [DecidableEq ι] (b : Basis ι ℝ V) (f : ν → Dual ℝ V) :
    pointColumns b.dualBasis f = (equationRows b f).transpose := by
  ext i j
  exact b.dualBasis_repr (f j) i

/-- Evaluating at an old point gives a dual equation whose row is the old column transposed. -/
theorem dual_equationRows [DecidableEq ι] (b : Basis ι ℝ V) (v : κ → V) :
    equationRows b.dualBasis (fun j => Dual.eval ℝ V (v j)) = (pointColumns b v).transpose := by
  ext i j
  exact b.dualBasis_apply j (v i)

/-- Math Workspace anchor: h-cff03502533cc0e5. The dual incidence table is the transpose. -/
theorem dual_incidenceTable_transpose [DecidableEq ι] (b : Basis ι ℝ V) (f : ν → Dual ℝ V) (v : κ → V) :
    equationRows b.dualBasis (fun j => Dual.eval ℝ V (v j)) * pointColumns b.dualBasis f =
      (equationRows b f * pointColumns b v).transpose := by
  rw [dual_equationRows, dual_pointColumns, Matrix.transpose_mul]

/-- A row in coordinates represents the linear functional given by its row-column product. -/
def functionalFromRow (a : ι → ℝ) : Dual ℝ (ι → ℝ) := ∑ i, a i • LinearMap.proj i

@[simp] theorem functionalFromRow_apply (a u : ι → ℝ) : functionalFromRow a u = a ⬝ᵥ u := by
  simp [functionalFromRow, LinearMap.sum_apply, smul_eq_mul, dotProduct]

/-- A nonzero row gives a nonzero functional. -/
theorem functionalFromRow_ne_zero [DecidableEq ι] {a : ι → ℝ} (ha : a ≠ 0) : functionalFromRow a ≠ 0 := by
  intro h
  apply ha
  funext i
  have he := congrArg (fun f : Dual ℝ (ι → ℝ) => f (Pi.single i 1)) h
  simpa [dotProduct_single_one] using he

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTables
