import MathLibrary.Analysis.SharpC11.SharpWhitneyPairConstant
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set

/-- The ordered abscissae in Exercise 35.4. -/
def threeNodeAbscissa : Fin 3 → ℝ := ![0, 1, 3]

/-- The given heights on the three nodes. -/
noncomputable def threeNodeHeight (x : ℝ) : ℝ := by
  classical
  exact if x = 0 then 0 else 1

theorem threeNodeAbscissa_strictMono : StrictMono threeNodeAbscissa := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change (0 : ℝ) < 1
    norm_num
  · change (1 : ℝ) < 3
    norm_num

theorem range_threeNodeAbscissa : range threeNodeAbscissa = ({0, 1, 3} : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> norm_num [threeNodeAbscissa]
  · intro hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by norm_num [threeNodeAbscissa]⟩
    · exact ⟨1, by norm_num [threeNodeAbscissa]⟩
    · exact ⟨2, rfl⟩

theorem threeNodeHeight_data : threeNodeHeight 0 = 0 ∧ threeNodeHeight 1 = 1 ∧
    threeNodeHeight 3 = 1 := by norm_num [threeNodeHeight]

/-- Zero endpoint slopes reduce the pair cost to four times the absolute
height difference divided by the squared interval length. -/
theorem sharpJetPairConstant_zero_slope (f : ℝ → ℝ) (p q : ℝ) :
    sharpJetPairConstant f (fun _ => 0) p q = 4 * |f q - f p| / (q - p) ^ 2 := by
  simp only [sharpJetPairConstant, endpointOptimalSlopeConstant, add_zero, mul_zero, zero_div,
    sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hSqrt : Real.sqrt (4 * (f q - f p) ^ 2) = 2 * |f q - f p| := by
    rw [show 4 * (f q - f p) ^ 2 = (2 * |f q - f p|) ^ 2 by rw [mul_pow, sq_abs]; ring,
      Real.sqrt_sq (by positivity)]
  rw [hSqrt]
  ring

/-- The increasing pair at the first two nodes has sharp cost four. -/
theorem threeNode_cost_zero_one :
    sharpJetPairConstant threeNodeHeight (fun _ => 0) 0 1 = 4 := by
  norm_num [sharpJetPairConstant_zero_slope, threeNodeHeight]

/-- The second adjacent pair has zero cost because both heights agree. -/
theorem threeNode_cost_one_three :
    sharpJetPairConstant threeNodeHeight (fun _ => 0) 1 3 = 0 := by
  norm_num [sharpJetPairConstant_zero_slope, threeNodeHeight]

/-- The nonadjacent pair has sharp cost four ninths. -/
theorem threeNode_cost_zero_three :
    sharpJetPairConstant threeNodeHeight (fun _ => 0) 0 3 = 4 / 9 := by
  norm_num [sharpJetPairConstant_zero_slope, threeNodeHeight]

theorem threeNode_adjacent_costs (i : Fin 2) :
    sharpJetPairConstant threeNodeHeight (fun _ => 0)
      (threeNodeAbscissa i.castSucc) (threeNodeAbscissa i.succ) = (![4, 0] : Fin 2 → ℝ) i := by
  fin_cases i
  · simpa [threeNodeAbscissa, Fin.castSucc, Fin.succ] using threeNode_cost_zero_one
  · simpa [threeNodeAbscissa, Fin.castSucc, Fin.succ] using threeNode_cost_one_three

theorem threeNode_adjacent_cost_max :
    max (sharpJetPairConstant threeNodeHeight (fun _ => 0) 0 1)
      (sharpJetPairConstant threeNodeHeight (fun _ => 0) 1 3) = 4 := by
  rw [threeNode_cost_zero_one, threeNode_cost_one_three, max_eq_left (by norm_num)]

theorem threeNode_nonadjacent_le_adjacent_cost_max :
    sharpJetPairConstant threeNodeHeight (fun _ => 0) 0 3 ≤
      max (sharpJetPairConstant threeNodeHeight (fun _ => 0) 0 1)
        (sharpJetPairConstant threeNodeHeight (fun _ => 0) 1 3) := by
  rw [threeNode_cost_zero_three, threeNode_adjacent_cost_max]
  norm_num

end MathLibrary.Analysis.WhitneyFiniteOrder
