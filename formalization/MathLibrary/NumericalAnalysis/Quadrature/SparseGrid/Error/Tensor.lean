import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Difference.Midpoints
import Mathlib.Data.Fintype.BigOperators

/-! # Finite tensor evaluation by the actual dyadic rules -/

open Finset Filter Set
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Each pair is a sampling point and its signed weight. -/
abbrev AxisRule := List (ℝ × ℝ)

/-- Evaluate a finite weighted list, retaining repeated nodes. -/
def axisEval (rule : AxisRule) (f : ℝ → ℝ) : ℝ :=
  (rule.map (fun p => p.2 * f p.1)).sum

theorem axisEval_append (a b : AxisRule) (f : ℝ → ℝ) :
    axisEval (a ++ b) f = axisEval a f + axisEval b f := by
  simp [axisEval]

theorem axisEval_sub (rule : AxisRule) (f g : ℝ → ℝ) :
    axisEval rule (fun x => f x - g x) = axisEval rule f - axisEval rule g := by
  induction rule with
  | nil => simp [axisEval]
  | cons p rule ih =>
    simp only [axisEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem axisEval_sum {ι : Type*} (rule : AxisRule) (s : Finset ι) (f : ι → ℝ → ℝ) :
    axisEval rule (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, axisEval rule (f i) := by
  induction rule with
  | nil => simp [axisEval]
  | cons p rule ih =>
    change p.2 * (∑ i ∈ s, f i p.1) + axisEval rule (fun x => ∑ i ∈ s, f i x) =
      ∑ i ∈ s, (p.2 * f i p.1 + axisEval rule (f i))
    rw [ih, Finset.sum_add_distrib, Finset.mul_sum]

private theorem axisEval_range (n : ℕ) (p : ℕ → ℝ × ℝ) (f : ℝ → ℝ) :
    axisEval ((List.range n).map p) f = ∑ i ∈ range n, (p i).2 * f (p i).1 := by
  induction n with
  | zero => simp [axisEval]
  | succ n ih =>
    rw [List.range_succ, List.map_append, axisEval_append, ih, Finset.sum_range_succ]
    simp [axisEval]

theorem axisEval_congr {r : AxisRule} {f g : ℝ → ℝ}
    (h : ∀ p ∈ r, f p.1 = g p.1) : axisEval r f = axisEval r g := by
  unfold axisEval
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [h p hp]

/-- The two half-weight endpoints and the interior nodes of the original dyadic rule. -/
def dyadicStencil (n : ℕ) : AxisRule :=
  let h := dyadicStep n
  [(0, h / 2), (1, h / 2)] ++
    (List.range ((2 : ℕ) ^ n - 1)).map (fun j : ℕ => (((j : ℝ) + 1) / (2 : ℝ) ^ n, h))

/-- Math Workspace anchor: h-3ced95fe45ef36b9
The finite dyadic stencil gives exactly the actual trapezoid. -/
theorem dyadicStencil_eval (n : ℕ) (f : ℝ → ℝ) :
    axisEval (dyadicStencil n) f = dyadicTrapezoid n f := by
  rw [dyadicStencil, axisEval_append, axisEval_range]
  simp only [axisEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    dyadicStep, dyadicTrapezoid, trapezoidal_integral, sub_zero, Nat.cast_pow,
    Nat.cast_ofNat, mul_one, zero_add, one_div]
  rw [← Finset.mul_sum]
  ring

theorem dyadicStencil_support (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ dyadicStencil n) :
    p.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ p.2 := by
  have hp' := hp
  simp only [dyadicStencil, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_map, List.mem_range] at hp'
  rcases hp' with (rfl | rfl) | ⟨j, hj, rfl⟩
  · exact ⟨⟨le_rfl, zero_le_one⟩, by unfold dyadicStep; positivity⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, by unfold dyadicStep; positivity⟩
  · have jle : (j : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      have nle : j + 1 ≤ (2 : ℕ) ^ n := (Nat.succ_le_of_lt hj).trans (Nat.sub_le _ _)
      exact_mod_cast nle
    exact ⟨⟨by positivity, (div_le_one (by positivity : 0 < (2 : ℝ) ^ n)).mpr jle⟩,
      by unfold dyadicStep; positivity⟩

private theorem axisEval_neg (r : AxisRule) (f : ℝ → ℝ) :
    axisEval (r.map (fun p => (p.1, -p.2))) f = -axisEval r f := by
  induction r with
  | nil => simp [axisEval]
  | cons p r ih => simp only [axisEval, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

/-- The actual signed stencil for the dyadic difference. -/
def deltaStencil (n : ℕ) : AxisRule :=
  match n with
  | 0 => dyadicStencil 0
  | k + 1 => dyadicStencil (k + 1) ++ (dyadicStencil k).map (fun p => (p.1, -p.2))

/-- Math Workspace anchor: h-3ced95fe45ef36b9
The signed stencil gives exactly the difference of the two actual rules. -/
theorem deltaStencil_eval (n : ℕ) (f : ℝ → ℝ) :
    axisEval (deltaStencil n) f = dyadicDifference n f := by
  cases n with
  | zero => exact dyadicStencil_eval 0 f
  | succ n => simp [deltaStencil, dyadicDifference, axisEval_append, axisEval_neg, dyadicStencil_eval, sub_eq_add_neg]

theorem deltaStencil_support (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ deltaStencil n) :
    p.1 ∈ Icc (0 : ℝ) 1 := by
  cases n with
  | zero => exact (dyadicStencil_support 0 p hp).1
  | succ n =>
    simp only [deltaStencil, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact (dyadicStencil_support (n + 1) p hp).1
    · exact (dyadicStencil_support n q hq).1

theorem dyadicStencil_mass (n : ℕ) : axisEval (dyadicStencil n) (fun _ => 1) = 1 := by
  rw [dyadicStencil_eval]
  have positive : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h : (↑((2 : ℕ) ^ n - 1) : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt positive), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  simp only [dyadicTrapezoid, trapezoidal_integral, sub_zero, Nat.cast_pow, Nat.cast_ofNat,
    sum_const, card_range, nsmul_eq_mul, mul_one, h]
  field_simp
  ring

theorem axisEval_abs {r : AxisRule} {f : ℝ → ℝ} {M : ℝ}
    (positive : ∀ p ∈ r, 0 ≤ p.2) (pointwise : ∀ p ∈ r, |f p.1| ≤ M) :
    |axisEval r f| ≤ (axisEval r (fun _ => 1)) * M := by
  induction r with
  | nil => simp [axisEval]
  | cons p tail ih =>
    change |p.2 * f p.1 + axisEval tail f| ≤ (p.2 * 1 + axisEval tail (fun _ => 1)) * M
    have w0 := positive p (List.mem_cons_self)
    have pt := pointwise p (List.mem_cons_self)
    have ht := ih (fun q h => positive q (List.mem_cons_of_mem p h))
      (fun q h => pointwise q (List.mem_cons_of_mem p h))
    have head : |p.2 * f p.1| ≤ p.2 * M := by
      rw [abs_mul, abs_of_nonneg w0]
      exact mul_le_mul_of_nonneg_left pt w0
    exact ((abs_add_le _ _).trans (add_le_add head ht)).trans_eq (by ring)

theorem dyadic_abs {f : ℝ → ℝ} {M : ℝ} (n : ℕ) (bound : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    |dyadicTrapezoid n f| ≤ M := by
  rw [← dyadicStencil_eval]
  have h := axisEval_abs
    (fun p hp => (dyadicStencil_support n p hp).2)
    (fun p hp => bound p.1 (dyadicStencil_support n p hp).1)
  simpa only [dyadicStencil_mass, one_mul] using h

/-- The tuple of actual sample points lies in the closed unit cube. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Icc 0 1

theorem cons_in_cube {d : ℕ} {x : ℝ} {t : Fin d → ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ unitCube d) : Fin.cons x t ∈ unitCube (d + 1) := by
  exact ⟨fun i => Fin.cases hx.1 (fun j => ht.1 j) i, fun i => Fin.cases hx.2 (fun j => ht.2 j) i⟩

/-- Tensor rule by repeated evaluation of one-coordinate slices. -/
def tensorEval : {d : ℕ} → (Fin d → AxisRule) → ((Fin d → ℝ) → ℝ) → ℝ
  | 0, _, f => f (fun i => i.elim0)
  | _ + 1, rules, f => axisEval (rules 0) (fun x => tensorEval (Fin.tail rules) (fun y => f (Fin.cons x y)))

theorem tensorEval_sum {ι : Type*} {d : ℕ} (rules : Fin d → AxisRule) (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) :
    tensorEval rules (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, tensorEval rules (f i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [tensorEval]
    have eq (x : ℝ) := ih (Fin.tail rules) (fun i y => f i (Fin.cons x y))
    simp_rw [eq, axisEval_sum]

/-- The signed contribution of one multi-index. -/
def dyadicBlock {d : ℕ} (level : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  tensorEval (fun i => deltaStencil (level i)) f

/-- The full tensor dyadic trapezoid on the original closed cube. -/
def tensorTrapezoid {d : ℕ} (n : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  tensorEval (fun _ => dyadicStencil n) f

theorem dyadic_sum_telescope (K : ℕ) (f : ℝ → ℝ) :
    ∑ n ∈ range (K + 1), dyadicDifference n f = dyadicTrapezoid K f := by
  induction K with
  | zero => simp [dyadicDifference]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, dyadicDifference]
    ring

private theorem piFinset_cons {d : ℕ} (s : Finset ℕ) :
    Fintype.piFinset (fun _ : Fin (d + 1) => s) =
      (s ×ˢ Fintype.piFinset (fun _ : Fin d => s)).map
        ⟨fun z : ℕ × (Fin d → ℕ) => (Fin.cons z.1 z.2 : Fin (d + 1) → ℕ), by
          intro a b h
          change (Fin.cons a.1 a.2 : Fin (d + 1) → ℕ) = Fin.cons b.1 b.2 at h
          exact Prod.ext (by simpa only [Fin.cons_zero] using congrFun h 0)
            (by simpa only [Fin.tail_cons] using congrArg Fin.tail h)⟩ := by
  ext l
  simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Prod.exists]
  constructor
  · intro h
    exact ⟨l 0, Fin.tail l, ⟨h 0, fun i => h i.succ⟩, Fin.cons_self_tail l⟩
  · rintro ⟨head, tail, ⟨hhead, htail⟩, rfl⟩
    exact fun i => Fin.cases hhead htail i

/-- Math Workspace anchor: h-3ced95fe45ef36b9
Rectangular summation really telescopes to the full tensor trapezoid. -/
theorem tensor_rectangular_telescope {d : ℕ} (K : ℕ) (f : (Fin d → ℝ) → ℝ) :
    ∑ l ∈ Fintype.piFinset (fun _ : Fin d => range (K + 1)), dyadicBlock l f = tensorTrapezoid K f := by
  induction d with
  | zero =>
    simp only [dyadicBlock, tensorTrapezoid, tensorEval]
    rw [sum_const, nsmul_eq_mul, Fintype.card_piFinset, Finset.univ_eq_empty, Finset.prod_empty,
      Nat.cast_one, one_mul]
  | succ d ih =>
    rw [piFinset_cons, Finset.sum_map, Finset.sum_product]
    change (∑ j ∈ range (K + 1), ∑ l ∈ Fintype.piFinset (fun _ : Fin d => range (K + 1)),
      axisEval (deltaStencil j) (fun x =>
        tensorEval (fun i => deltaStencil (l i)) (fun y => f (Fin.cons x y)))) =
      axisEval (dyadicStencil K) (fun x => tensorTrapezoid K (fun y => f (Fin.cons x y)))
    have values (x : ℝ) :
        (∑ l ∈ Fintype.piFinset (fun _ : Fin d => range (K + 1)),
            tensorEval (fun i => deltaStencil (l i)) (fun y => f (Fin.cons x y))) =
          tensorTrapezoid K (fun y => f (Fin.cons x y)) := ih _
    simp_rw [← axisEval_sum, values, deltaStencil_eval]
    rw [dyadic_sum_telescope, dyadicStencil_eval]

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
