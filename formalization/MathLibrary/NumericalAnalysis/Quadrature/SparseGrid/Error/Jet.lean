import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Error.Tensor

/-! # Mixed second derivatives and the bound on an actual tensor block -/

open Set Filter
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Ordered mixed regularity on the cube, with the common bound for every selected derivative.

At each step the first coordinate is either fixed or differentiated twice, then the same
condition is checked on the remaining coordinates. The twice differentiated function
is required to be the actual derivative on each coordinate slice. -/
def MixedRegular (M : ℝ) : {d : ℕ} → ((Fin d → ℝ) → ℝ) → Prop
  | 0, f => ∀ x ∈ unitCube 0, |f x| ≤ M
  | d + 1, f =>
      ContinuousOn f (unitCube (d + 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, MixedRegular M (fun z : Fin d → ℝ => f (Fin.cons x z))) ∧
      ∃ second : (Fin (d + 1) → ℝ) → ℝ, ContinuousOn second (unitCube (d + 1)) ∧
        (∀ z ∈ unitCube d, ∃ first, C2OnInterval (fun x => f (Fin.cons x z))
          first (fun x => second (Fin.cons x z)) 0 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, MixedRegular M (fun z : Fin d → ℝ => second (Fin.cons x z))

theorem MixedRegular.continuousOn {d : ℕ} {M : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : MixedRegular M f) : ContinuousOn f (unitCube d) := by
  cases d with
  | zero => exact continuous_of_discreteTopology.continuousOn
  | succ d => exact hf.1

theorem MixedRegular.pointwise {d : ℕ} {M : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : MixedRegular M f) (x : Fin d → ℝ) (hx : x ∈ unitCube d) : |f x| ≤ M := by
  induction d with
  | zero => exact hf x hx
  | succ d ih =>
    have hhead : x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1 0, hx.2 0⟩
    have htail : Fin.tail x ∈ unitCube d := ⟨fun j => hx.1 j.succ, fun j => hx.2 j.succ⟩
    simpa only [Fin.cons_self_tail] using ih (hf.2.1 (x 0) hhead) (Fin.tail x) htail

private theorem axisEval_param_cont {r : AxisRule} {s : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hc : ∀ p ∈ r, ContinuousOn (fun x => F x p.1) s) :
    ContinuousOn (fun x => axisEval r (F x)) s := by
  induction r with
  | nil => simpa only [axisEval, List.map_nil, List.sum_nil] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) s)
  | cons p r ih =>
    have tail := ih (fun q hq => hc q (List.mem_cons_of_mem p hq))
    exact (continuousOn_const.mul (hc p List.mem_cons_self)).add tail

private theorem axisEval_param_deriv {r : AxisRule} {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {x : ℝ}
    (h : ∀ p ∈ r, HasDerivAt (fun t => F t p.1) (D p.1) x) :
    HasDerivAt (fun t => axisEval r (F t)) (axisEval r D) x := by
  induction r with
  | nil => simpa [axisEval] using hasDerivAt_const x (0 : ℝ)
  | cons p r ih =>
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    exact ((h p List.mem_cons_self).const_mul p.2).add tail

theorem tensorEval_param_cont {d : ℕ} {rules : Fin d → AxisRule} {s : Set ℝ}
    {F : ℝ → (Fin d → ℝ) → ℝ}
    (hs : ∀ i p, p ∈ rules i → p.1 ∈ Icc (0 : ℝ) 1)
    (hc : ∀ y ∈ unitCube d, ContinuousOn (fun x => F x y) s) :
    ContinuousOn (fun x => tensorEval rules (F x)) s := by
  induction d with
  | zero =>
    apply hc
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    apply axisEval_param_cont
    intro p hp
    exact ih (fun i q hq => hs i.succ q hq)
      (fun y hy => hc (Fin.cons p.1 y) (cons_in_cube (hs 0 p hp) hy))

theorem tensorEval_param_deriv {d : ℕ} {rules : Fin d → AxisRule}
    {F : ℝ → (Fin d → ℝ) → ℝ} {D : (Fin d → ℝ) → ℝ} {x : ℝ}
    (hs : ∀ i p, p ∈ rules i → p.1 ∈ Icc (0 : ℝ) 1)
    (hd : ∀ y ∈ unitCube d, HasDerivAt (fun t => F t y) (D y) x) :
    HasDerivAt (fun x => tensorEval rules (F x)) (tensorEval rules D) x := by
  induction d with
  | zero =>
    apply hd
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    apply axisEval_param_deriv
    intro p hp
    exact ih (fun i q hq => hs i.succ q hq)
      (fun y hy => hd (Fin.cons p.1 y) (cons_in_cube (hs 0 p hp) hy))

private theorem tail_total (d : ℕ) (level : Fin (d + 1) → ℕ) :
    (∑ i, level i) = level 0 + ∑ i : Fin d, Fin.tail level i :=
  Fin.sum_univ_succ level

/-- Math Workspace anchor: h-3ced95fe45ef36b9
The actual signed tensor block has the mixed derivative decay in Theorem 17.1. -/
theorem dyadicBlock_mixed_bound {d : ℕ} {M : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hM : 0 ≤ M) (hf : MixedRegular M f) (level : Fin d → ℕ) :
    |dyadicBlock level f| ≤ M * (1 / 4 : ℝ) ^ (∑ i, level i) := by
  induction d with
  | zero =>
    simp only [dyadicBlock, tensorEval, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one]
    exact hf _ ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨_, common, second, _, slices, active⟩ := hf
    let rules : Fin d → AxisRule := fun i => deltaStencil (Fin.tail level i)
    let F := fun (x : ℝ) (y : Fin d → ℝ) => f (Fin.cons x y)
    let D := fun (x : ℝ) (y : Fin d → ℝ) => second (Fin.cons x y)
    let C := M * (1 / 4 : ℝ) ^ (∑ i : Fin d, Fin.tail level i)
    have C0 : 0 ≤ C := by positivity
    have supported (i : Fin d) (p : ℝ × ℝ) (hp : p ∈ rules i) :
        p.1 ∈ Icc (0 : ℝ) 1 := deltaStencil_support _ p hp
    change |axisEval (deltaStencil (level 0)) (fun x => tensorEval rules (F x))| ≤ _
    rw [deltaStencil_eval, tail_total, pow_add, ← mul_assoc, mul_comm M]
    cases hfirst : level 0 with
    | zero =>
      simp only [pow_zero, one_mul]
      exact dyadic_zero_bound (fun x hx => ih (common x hx) (Fin.tail level))
    | succ n =>
      classical
      choose f₁ h₁ using slices
      let First (x : ℝ) (z : Fin d → ℝ) := if hz : z ∈ unitCube d then f₁ z hz x else 0
      have on_z (z : Fin d → ℝ) (hz : z ∈ unitCube d) (x : ℝ) : First x z = f₁ z hz x :=
        dif_pos hz
      have smooth : C2OnInterval (fun x => tensorEval rules (F x))
          (fun x => tensorEval rules (First x)) (fun x => tensorEval rules (D x)) 0 1 := by
        refine ⟨tensorEval_param_cont supported (fun z hz => (h₁ z hz).continuous_f),
          tensorEval_param_cont supported (fun z hz => ?_),
          tensorEval_param_cont supported (fun z hz => (h₁ z hz).continuous_second), ?_, ?_⟩
        · have eq : (fun x => First x z) = f₁ z hz := funext (fun x => on_z z hz x)
          rw [eq]
          exact (h₁ z hz).continuous_first
        · intro x hx
          apply tensorEval_param_deriv supported
          intro z hz
          rw [on_z z hz x]
          exact (h₁ z hz).deriv_f x hx
        · intro x hx
          apply tensorEval_param_deriv supported
          intro z hz
          have eq : (fun t => First t z) = f₁ z hz := funext (fun t => on_z z hz t)
          rw [eq]
          exact (h₁ z hz).deriv_first x hx
      have bound := dyadic_difference_bound n smooth (fun x hx => ih (active x hx) (Fin.tail level))
      refine bound.trans ?_
      have kpos : 0 < (4 : ℝ) ^ (n + 1) := by positivity
      have endpoint : C / (4 ^ (n + 1) : ℝ) =
          (1 / 4 : ℝ) ^ (n + 1) * M * (1 / 4 : ℝ) ^ (∑ i : Fin d, Fin.tail level i) := by
        rw [one_div, inv_pow]
        simp only [C, div_eq_mul_inv]
        ring
      rw [← endpoint]
      exact div_le_div_of_nonneg_left C0 kpos (by linarith)

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
