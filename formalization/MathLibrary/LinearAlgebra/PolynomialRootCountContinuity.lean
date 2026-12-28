import MathLibrary.LinearAlgebra.BrauerOvalRootCount

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Polynomial Set

/-- Math Workspace anchor: h-1354b27401dc42dc
For a fixed-degree monic family with continuous coefficients on the unit interval,
its root multiplicity count in an isolated compact part is constant. -/
theorem root_count_constant_on_unit_interval {n : ℕ}
    (p : Set.Icc (0 : ℝ) 1 → ℂ[X]) (hMonic : ∀ t, (p t).Monic)
    (hDegree : ∀ t, (p t).natDegree = n) (hCoeff : ∀ k : ℕ, Continuous fun t => (p t).coeff k)
    {U V : Set ℂ} (hU : IsCompact U) (hV : IsCompact V) (hDis : Disjoint U V)
    (hRoots : ∀ t z, (p t).IsRoot z → z ∈ U ∪ V) (s t : Set.Icc (0 : ℝ) 1) :
    ((p s).roots.filter fun z => z ∈ U).card = ((p t).roots.filter fun z => z ∈ U).card := by
  have hEval : Continuous fun t => fun z => (p t).eval z := by
    refine continuous_pi fun z => ?_
    simp only [Polynomial.eval_eq_sum_range, hDegree]
    exact continuous_finset_sum _ fun k _ => (hCoeff k).mul continuous_const
  have hCount := continuous_root_count_of_disjoint_compacts hU hV hDis p hMonic hDegree hEval
    (fun t z hz => hRoots t z ((Polynomial.mem_roots (hMonic t).ne_zero).mp hz))
  have hConnected : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hConnected.constant hCount (x := s) (y := t)

end MathLibrary.LinearAlgebra
