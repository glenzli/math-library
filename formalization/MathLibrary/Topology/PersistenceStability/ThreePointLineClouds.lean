import MathLibrary.Topology.PersistenceStability.ThreePointPathBarcode
import MathLibrary.Topology.PersistenceStability.TwoPointRipsBarcode
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The line clouds {0, 1, 2} and {0, 2} in the ambient real metric
-/

namespace MathLibrary.Topology.Persistence.Stability

noncomputable section

/-- The three-point line cloud with its ambient real metric.

Math Workspace anchor: h-09a075916603b7f2 -/
def threePointLineCloud : Finset ℝ := {0, 1, 2}

/-- The two endpoints of the three-point line cloud.

Math Workspace anchor: h-09a075916603b7f2 -/
def twoPointEndpointsCloud : Finset ℝ := {0, 2}

theorem threePointLineCloud_nonempty : threePointLineCloud.Nonempty :=
  ⟨0, by simp [threePointLineCloud]⟩

theorem twoPointEndpointsCloud_nonempty : twoPointEndpointsCloud.Nonempty :=
  ⟨0, by simp [twoPointEndpointsCloud]⟩

/-- Enumerate the line cloud by its three coordinates in increasing order. -/
def threePointLineCloudEquiv : Fin 3 ≃ ↥(threePointLineCloud : Set ℝ) where
  toFun i := ⟨(i.val : ℝ), by
    change (i.val : ℝ) ∈ threePointLineCloud
    fin_cases i <;> norm_num [threePointLineCloud]⟩
  invFun x := if x.val = 0 then 0 else if x.val = 1 then 1 else 2
  left_inv i := by
    change (if (i.val : ℝ) = 0 then 0 else if (i.val : ℝ) = 1 then 1 else 2) = i
    fin_cases i <;> norm_num [Fin.ext_iff]
  right_inv x := by
    apply Subtype.ext
    change (((if x.val = 0 then (0 : Fin 3) else if x.val = 1 then 1 else 2).val : ℕ) : ℝ) = x.val
    have member := x.property
    change x.val ∈ threePointLineCloud at member
    simp only [threePointLineCloud, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with h0 | h1 | h2
    · norm_num [h0]
    · norm_num [h1]
    · norm_num [h2]

/-- Enumerate the endpoints by coordinates twice the index. -/
def twoPointEndpointsCloudEquiv : Fin 2 ≃ ↥(twoPointEndpointsCloud : Set ℝ) where
  toFun i := ⟨2 * (i.val : ℝ), by
    change 2 * (i.val : ℝ) ∈ twoPointEndpointsCloud
    fin_cases i <;> norm_num [twoPointEndpointsCloud]⟩
  invFun x := if x.val = 0 then 0 else 1
  left_inv i := by
    change (if 2 * (i.val : ℝ) = 0 then 0 else 1) = i
    fin_cases i <;> norm_num
  right_inv x := by
    apply Subtype.ext
    change 2 * (((if x.val = 0 then (0 : Fin 2) else 1).val : ℕ) : ℝ) = x.val
    have member := x.property
    change x.val ∈ twoPointEndpointsCloud at member
    simp only [twoPointEndpointsCloud, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with h0 | h2
    · norm_num [h0]
    · norm_num [h2]

@[simp] theorem threePointLineCloudEquiv_val (i : Fin 3) :
    (threePointLineCloudEquiv i : ℝ) = (i.val : ℝ) :=
  rfl

@[simp] theorem twoPointEndpointsCloudEquiv_val (i : Fin 2) :
    (twoPointEndpointsCloudEquiv i : ℝ) = 2 * (i.val : ℝ) :=
  rfl

/-- The real metric on the line cloud pulls back to the three-point path distance.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem threePointLineCloud_pullback_dist :
    Rips.pullback (dist : ↥(threePointLineCloud : Set ℝ) → ↥(threePointLineCloud : Set ℝ) → ℝ)
      threePointLineCloudEquiv = threePointPathDist := by
  funext i j
  change dist (threePointLineCloudEquiv i : ℝ) (threePointLineCloudEquiv j : ℝ) =
    threePointPathDist i j
  simp only [Real.dist_eq, threePointLineCloudEquiv_val, threePointPathDist]

/-- The real metric on the two endpoints pulls back to the two-point distance at separation two.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem twoPointEndpointsCloud_pullback_dist :
    Rips.pullback (dist : ↥(twoPointEndpointsCloud : Set ℝ) → ↥(twoPointEndpointsCloud : Set ℝ) → ℝ)
      twoPointEndpointsCloudEquiv = twoPointDist 2 := by
  funext i j
  change dist (twoPointEndpointsCloudEquiv i : ℝ) (twoPointEndpointsCloudEquiv j : ℝ) =
    twoPointDist 2 i j
  simp only [Real.dist_eq, twoPointEndpointsCloudEquiv_val]
  fin_cases i <;> fin_cases j <;> norm_num [twoPointDist, Fin.ext_iff]

/-- Fold the middle vertex to zero and retain both endpoints. -/
def threePointLineFold (x : ↥(threePointLineCloud : Set ℝ)) : ↥(twoPointEndpointsCloud : Set ℝ) :=
  twoPointEndpointsCloudEquiv (if x.val = 2 then 1 else 0)

@[simp] theorem threePointLineFold_enum_val (i : Fin 3) :
    (threePointLineFold (threePointLineCloudEquiv i) : ℝ) = if i = 2 then 2 else 0 := by
  fin_cases i <;> norm_num [threePointLineFold, Fin.ext_iff]

/-- The distance discrepancy for a pair of indexed points under the fold. -/
def threePointLineFoldDiscrepancy (i j : Fin 3) : ℝ :=
  |dist (threePointLineCloudEquiv i) (threePointLineCloudEquiv j) -
    dist (threePointLineFold (threePointLineCloudEquiv i))
      (threePointLineFold (threePointLineCloudEquiv j))|

/-- Math Workspace anchor: h-09a075916603b7f2 -/
theorem threePointLineFold_pair_discrepancies :
    threePointLineFoldDiscrepancy 0 1 = 1 ∧
      threePointLineFoldDiscrepancy 0 2 = 0 ∧
      threePointLineFoldDiscrepancy 1 2 = 1 := by
  have formula (i j : Fin 3) :
      threePointLineFoldDiscrepancy i j =
        |dist (threePointLineCloudEquiv i : ℝ) (threePointLineCloudEquiv j : ℝ) -
          dist (threePointLineFold (threePointLineCloudEquiv i) : ℝ)
            (threePointLineFold (threePointLineCloudEquiv j) : ℝ)| := rfl
  norm_num [formula, Real.dist_eq, Fin.ext_iff]

end

end MathLibrary.Topology.Persistence.Stability
