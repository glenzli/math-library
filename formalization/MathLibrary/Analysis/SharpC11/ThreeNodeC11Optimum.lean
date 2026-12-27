import MathLibrary.Analysis.SharpC11.ThreeNodeC11Costs
import MathLibrary.Analysis.SharpC11.SharpWhitneyFiniteOptimum

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set
open scoped NNReal ENNReal ContDiff

/-- The shared adjacent maximum on the ordered list `0,1,3` is four.

Math Workspace anchor: h-a02ee6856645d606
-/
theorem threeNode_adjacentSharpJetConstant :
    adjacentSharpJetConstant (N := 2) threeNodeAbscissa threeNodeHeight (fun _ => 0) = 4 := by
  unfold adjacentSharpJetConstant
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [threeNode_adjacent_costs]
    fin_cases i <;> norm_num
  · have hAtZero := le_iSup (fun i : Fin 2 => ENNReal.ofReal
      (sharpJetPairConstant threeNodeHeight (fun _ => 0)
        (threeNodeAbscissa i.castSucc) (threeNodeAbscissa i.succ))) (0 : Fin 2)
    have hCost : sharpJetPairConstant threeNodeHeight (fun _ => 0)
        (threeNodeAbscissa (0 : Fin 2).castSucc) (threeNodeAbscissa (0 : Fin 2).succ) = 4 := by
      simpa using threeNode_adjacent_costs 0
    rw [hCost] at hAtZero
    simpa using hAtZero

/-- The global two-point optimum on the three specified nodes is the
computed adjacent maximum.

Math Workspace anchor: h-a02ee6856645d606
-/
theorem threeNode_sharpJetOptimalConstant :
    sharpJetOptimalConstant ({0, 1, 3} : Set ℝ) threeNodeHeight (fun _ => 0) = 4 := by
  rw [← range_threeNodeAbscissa,
    sharpJetOptimalConstant_range_eq_adjacent (N := 2) threeNodeAbscissa_strictMono,
    threeNode_adjacentSharpJetConstant]

/-- The adjacent maximum is attained by a global extension and is its
least feasible derivative Lipschitz constant for the three-node data.

Math Workspace anchor: h-a02ee6856645d606
-/
theorem isLeast_threeNode_global_c11 :
    IsLeast {M : ℝ≥0 | ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      EqOn F threeNodeHeight ({0, 1, 3} : Set ℝ) ∧
      EqOn (deriv F) (fun _ => 0) ({0, 1, 3} : Set ℝ)} 4 := by
  rw [← range_threeNodeAbscissa]
  have h := isLeast_global_c11_adjacentSharpJetConstant (N := 2)
    threeNodeAbscissa_strictMono threeNodeHeight (fun _ => 0)
  rw [threeNode_adjacentSharpJetConstant] at h
  simpa using h

end MathLibrary.Analysis.WhitneyFiniteOrder
