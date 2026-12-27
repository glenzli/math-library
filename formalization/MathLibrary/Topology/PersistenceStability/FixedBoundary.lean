import MathLibrary.Topology.PersistenceStability.CommonOrderBarcodes
import MathLibrary.Topology.PersistenceStability.OrderedBoundary

/-!
# Two filtrations of the same finite based chain complex
-/

open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals PersistenceStability

universe u v

variable {ι : Type u} [Fintype ι] {F : Type v} [Field F]

noncomputable section

/-- The matrix of a fixed finite based chain complex in nonnegative degrees. -/
structure FixedBoundary (ι : Type u) [Fintype ι] (F : Type v) [Field F] where
  matrix : Matrix ι ι F
  degree : ι → ℕ
  square_zero : matrix * matrix = 0
  degree_step : ∀ i j, matrix i j ≠ 0 → degree j = degree i + 1

namespace FixedBoundary

variable (P : FixedBoundary ι F)

/-- Each nonzero boundary coefficient respects the filtration. -/
def Admissible (f : ι → ℝ) : Prop :=
  ∀ i j, P.matrix i j ≠ 0 → f i ≤ f j

/-- The fixed boundary in the given enumeration, before assigning its grades. -/
def matrixIn (basis : OrderedBasis P.matrix) : FilteredBoundary F (Fintype.card ι) :=
  basis.filtered_boundary P.degree P.square_zero P.degree_step

/-- One complete legal reduction for the fixed enumeration. -/
def reductionIn (basis : OrderedBasis P.matrix) : (P.matrixIn basis).Reduction :=
  (P.matrixIn basis).chooseReduction

/-- Nonempty interval labels recorded by the indicated common reduction. -/
abbrev BarcodeLabelsIn (basis : OrderedBasis P.matrix) (f : ι → ℝ) (k : ℕ) :=
  NonemptyLabels (realBirth (P.reductionIn basis) (f ∘ basis.enumerate) k)
    (realDeath (P.reductionIn basis) (f ∘ basis.enumerate) k)

def barcodeIn (basis : OrderedBasis P.matrix) (f : ι → ℝ) (k : ℕ) :
    P.BarcodeLabelsIn basis f k → Interval :=
  realBarcode (P.reductionIn basis) (f ∘ basis.enumerate) k

/-- Read the original labels along the two enumerations. -/
def coordinateChange (left right : OrderedBasis P.matrix) (f : ι → ℝ) :
    CoordinateChange (P.matrixIn left) (P.matrixIn right) (f ∘ left.enumerate) (f ∘ right.enumerate) where
  sourceIndex := right.enumerate.trans left.enumerate.symm
  degree_eq i := by
    change P.degree (right.enumerate i) = P.degree (left.enumerate (left.enumerate.symm (right.enumerate i)))
    rw [Equiv.apply_symm_apply]
  boundary_eq i j := by
    change P.matrix (right.enumerate i) (right.enumerate j) =
      P.matrix (left.enumerate (left.enumerate.symm (right.enumerate i)))
        (left.enumerate (left.enumerate.symm (right.enumerate j)))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  grade_eq i := by
    change f (right.enumerate i) = f (left.enumerate (left.enumerate.symm (right.enumerate i)))
    rw [Equiv.apply_symm_apply]

/-- Barcodes obtained in different valid orders of the same grading match at cost zero.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem reorder_hasMatching_zero (left right : OrderedBasis P.matrix) (f : ι → ℝ)
    (orderL : Monotone (f ∘ left.enumerate)) (orderR : Monotone (f ∘ right.enumerate)) (k : ℕ) :
    HasMatching (P.barcodeIn left f k) (P.barcodeIn right f k) 0 :=
  (P.coordinateChange left right f).reduction_hasMatching_zero orderL orderR
    (P.reductionIn left) (P.reductionIn right) k

variable [LinearOrder ι]

/-- A choice of sorted order, using degree and the fixed label order to break ties. -/
def basisAt (f : ι → ℝ) (valid : P.Admissible f) : OrderedBasis P.matrix :=
  OrderedBasis.of_grade P.matrix P.degree f P.degree_step valid

theorem basisAt_monotone (f : ι → ℝ) (valid : P.Admissible f) :
    Monotone (f ∘ (P.basisAt f valid).enumerate) :=
  monotone_enumerate_grade P.degree f

abbrev BarcodeLabels (f : ι → ℝ) (valid : P.Admissible f) (k : ℕ) :=
  P.BarcodeLabelsIn (P.basisAt f valid) f k

/-- This choice of the actual barcode uses the sorted enumeration. -/
def barcode (f : ι → ℝ) (valid : P.Admissible f) (k : ℕ) : P.BarcodeLabels f valid k → Interval :=
  P.barcodeIn (P.basisAt f valid) f k

/-- Proposition 20.3 in matching form, with both actual barcodes read in their own orders.
A common compatible enumeration gives the cost bound.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem common_basis_match (basis : OrderedBasis P.matrix) (f g : ι → ℝ)
    (validF : P.Admissible f) (validG : P.Admissible g)
    (orderF : Monotone (f ∘ basis.enumerate)) (orderG : Monotone (g ∘ basis.enumerate))
    (k : ℕ) {ε : ℝ} (nonnegative : 0 ≤ ε) (bound : ∀ i, |f i - g i| ≤ ε) :
    HasMatching (P.barcode f validF k) (P.barcode g validG k) ε := by
  have left := P.reorder_hasMatching_zero (P.basisAt f validF) basis f
    (P.basisAt_monotone f validF) orderF k
  have midpoint := common_order_hasMatching (P.reductionIn basis) (f ∘ basis.enumerate) (g ∘ basis.enumerate)
    k nonnegative (fun i => bound (basis.enumerate i))
  have right := P.reorder_hasMatching_zero basis (P.basisAt g validG) g orderG
    (P.basisAt_monotone g validG) k
  simpa only [zero_add, add_zero] using (left.trans midpoint).trans right

end FixedBoundary

end

end MathLibrary.Topology.Persistence.Stability
