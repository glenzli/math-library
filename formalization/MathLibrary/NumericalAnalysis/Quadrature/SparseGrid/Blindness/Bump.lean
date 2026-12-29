import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Anisotropic.Weighted
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Error.Cube
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # A smooth function invisible to any fixed finite collection of blocks -/

open Finset Set MeasureTheory
open scoped ContDiff

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- All actual points sampled by a product of finite stencils. -/
def stencilNodes {d : ℕ} (rules : Fin d → AxisRule) : Finset (Fin d → ℝ) := by
  classical
  exact Fintype.piFinset (fun i => ((rules i).map Prod.fst).toFinset)

private theorem stencilNodes_mem {d : ℕ} {rules : Fin d → AxisRule} {x : Fin d → ℝ} :
    x ∈ stencilNodes rules ↔ ∀ i, x i ∈ (rules i).map Prod.fst := by
  classical
  simp [stencilNodes, Fintype.mem_piFinset]

/-- The actual product stencil evaluates to zero on a function vanishing at every one of its sample points. -/
theorem tensorEval_eq_zero_of_stencilNodes {d : ℕ} {rules : Fin d → AxisRule}
    {g : (Fin d → ℝ) → ℝ} (zero : ∀ x ∈ stencilNodes rules, g x = 0) :
    tensorEval rules g = 0 := by
  induction d with
  | zero =>
    apply zero
    exact stencilNodes_mem.mpr (fun i => Fin.elim0 i)
  | succ d ih =>
    change axisEval (rules 0) (fun x => tensorEval (Fin.tail rules) (fun z => g (Fin.cons x z))) = 0
    calc
      _ = axisEval (rules 0) (fun _ => 0) := by
        apply axisEval_congr
        intro p hp
        apply ih
        intro z hz
        apply zero
        apply stencilNodes_mem.mpr
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact List.mem_map.mpr ⟨p, hp, rfl⟩
        · exact stencilNodes_mem.mp hz j
      _ = 0 := by simp [axisEval]

private def openCube (d : ℕ) : Set (Fin d → ℝ) :=
  (Set.univ : Set (Fin d)).pi (fun _ => Ioo 0 1)

private theorem openCube_subset (d : ℕ) : openCube d ⊆ unitCube d := by
  intro x hx
  exact ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

private theorem openCube_isOpen (d : ℕ) : IsOpen (openCube d) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

private theorem unit_open_infinite : (Ioo (0 : ℝ) 1).Infinite := by
  let point := fun n : ℕ => ((n : ℝ) + 2)⁻¹
  have injective : Function.Injective point := by
    intro a b h
    have e := inv_injective h
    change (a : ℝ) + 2 = (b : ℝ) + 2 at e
    exact_mod_cast add_right_cancel e
  apply (Set.infinite_range_of_injective injective).mono
  rintro t ⟨n, rfl⟩
  have h : (1 : ℝ) < (n : ℝ) + 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by unfold point; positivity, inv_lt_one_of_one_lt₀ h⟩

private theorem cube_avoiding_finite {d : ℕ} (p : Finset (Fin (d + 1) → ℝ)) :
    ∃ center ∈ openCube (d + 1) \ (p : Set (Fin (d + 1) → ℝ)),
      ∃ r > (0 : ℝ), Metric.ball center r ⊆ openCube (d + 1) \ (p : Set (Fin (d + 1) → ℝ)) := by
  classical
  let projected := p.image (fun z => z 0)
  obtain ⟨t, ht, absent⟩ := (unit_open_infinite.diff projected.finite_toSet).nonempty
  let center : Fin (d + 1) → ℝ := fun _ => t
  have outside : center ∉ p := fun h => absent (mem_image.mpr ⟨center, h, rfl⟩)
  have inside : center ∈ openCube (d + 1) \ (p : Set (Fin (d + 1) → ℝ)) :=
    ⟨fun _ _ => ht, outside⟩
  have is_open : IsOpen (openCube (d + 1) \ (p : Set (Fin (d + 1) → ℝ))) :=
    (openCube_isOpen _).sdiff p.finite_toSet.isClosed
  obtain ⟨r, positive, ball⟩ := Metric.isOpen_iff.mp is_open center inside
  exact ⟨center, inside, r, positive, ball⟩

/-- Math Workspace anchor: h-dba3fceeeabb5fc1
A nonnegative smooth bump supported inside the unit cube and disjoint from finite sampling. -/
theorem smooth_bump_avoids_finite {d : ℕ} (p : Finset (Fin (d + 1) → ℝ)) :
    ∃ (g : (Fin (d + 1) → ℝ) → ℝ), ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x ∈ p, g x = 0) ∧ 0 < cubeIntegral g := by
  obtain ⟨center, _, r, rpos, ball⟩ := cube_avoiding_finite p
  let bump : ContDiffBump center := ⟨r / 2, r, by linarith, by linarith⟩
  have nonzero (x : Fin (d + 1) → ℝ) (h : bump x ≠ 0) :
      x ∈ openCube (d + 1) \ (p : Set (Fin (d + 1) → ℝ)) := by
    apply ball
    have present : x ∈ Function.support (bump : (Fin (d + 1) → ℝ) → ℝ) := h
    rw [bump.support_eq] at present
    exact present
  refine ⟨bump, bump.contDiff, bump.nonneg', ?_, ?_⟩
  · intro x hx
    by_contra! h
    exact (nonzero x h).2 hx
  · rw [cubeIntegral_as_setIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact bump.integral_pos
    · intro x hx
      by_contra! h
      exact hx (openCube_subset _ (nonzero x h).1)

/-- Math Workspace anchor: h-dba3fceeeabb5fc1
For every positive target integral, a smooth nonnegative input gives zero at all fixed blocks. -/
theorem smolyak_fixed_blocks_invisible {d : ℕ}
    (levels : Finset (Fin (d + 1) → ℕ)) {target : ℝ} (positive : 0 < target) :
    ∃ (g : (Fin (d + 1) → ℝ) → ℝ), ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ l ∈ levels, dyadicBlock l g = 0) ∧ cubeIntegral g = target := by
  classical
  let p := levels.biUnion (fun l => stencilNodes (fun i => deltaStencil (l i)))
  obtain ⟨bump, regular, nonnegative, zero, pos⟩ := smooth_bump_avoids_finite p
  let c := target / cubeIntegral bump
  have c0 : 0 ≤ c := (div_pos positive pos).le
  refine ⟨fun x => c * bump x, contDiff_const.mul regular, fun x => mul_nonneg c0 (nonnegative x),
    ?_, ?_⟩
  · intro l hl
    apply tensorEval_eq_zero_of_stencilNodes
    intro x hx
    rw [zero x (Finset.mem_biUnion.mpr ⟨l, hl, hx⟩), mul_zero]
  · change (∫ x, c * bump x ∂cubeMeasure (d + 1)) = target
    rw [MeasureTheory.integral_const_mul]
    exact div_mul_cancel₀ target pos.ne'

/-- Math Workspace anchor: h-4431662a59efc088
Arbitrarily prescribed positive integrals give all-zero records on any fixed finite collection of cutoffs. -/
theorem smolyak_fixed_cutoffs_invisible {d : ℕ} (rate : Fin (d + 1) → ℝ)
    (cutoffs : Finset ℝ) {target : ℝ} (positive : 0 < target) :
    ∃ (g : (Fin (d + 1) → ℝ) → ℝ), ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ L ∈ cutoffs, weightedRule rate L g = 0) ∧
      (∀ L ∈ cutoffs, ∀ l ∈ weightedIndices (smoothnessWeight rate) L, dyadicBlock l g = 0) ∧
      cubeIntegral g = target := by
  classical
  let levels := cutoffs.biUnion (weightedIndices (smoothnessWeight rate))
  obtain ⟨g, regular, nonnegative, zero, integral⟩ := smolyak_fixed_blocks_invisible levels positive
  have included (L : ℝ) (h : L ∈ cutoffs) (l : Fin (d + 1) → ℕ)
      (hl : l ∈ weightedIndices (smoothnessWeight rate) L) : dyadicBlock l g = 0 :=
    zero l (Finset.mem_biUnion.mpr ⟨L, h, hl⟩)
  exact ⟨g, regular, nonnegative, fun L h => Finset.sum_eq_zero (included L h), included, integral⟩

/-- Math Workspace anchor: h-4431662a59efc088
Fixed zero observations are compatible with arbitrarily large error from any recorded estimate. -/
theorem no_finite_absolute_certificate {d : ℕ} (rate : Fin (d + 1) → ℝ)
    (cutoffs : Finset ℝ) (estimate bound : ℝ) :
    ∃ (g : (Fin (d + 1) → ℝ) → ℝ), ContDiff ℝ ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ L ∈ cutoffs, weightedRule rate L g = 0) ∧ bound < |cubeIntegral g - estimate| := by
  let target := |estimate| + |bound| + 1
  have h : 0 < target := by unfold target; positivity
  obtain ⟨g, regular, nonnegative, zero, _, integral⟩ := smolyak_fixed_cutoffs_invisible rate cutoffs h
  refine ⟨g, regular, nonnegative, zero, ?_⟩
  rw [integral]
  exact (show bound < target - estimate by unfold target; linarith [le_abs_self estimate, le_abs_self bound]).trans_le
    (le_abs_self _)

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
