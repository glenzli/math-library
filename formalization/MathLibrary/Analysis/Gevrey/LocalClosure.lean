import MathLibrary.Analysis.Gevrey.Defs
import MathLibrary.Analysis.Gevrey.GevreyProduct
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Set
open scoped ContDiff Topology

namespace GevreyOn

variable {s : ℝ} {f g : ℝ → ℝ} {I : Set ℝ}

/-- Addition preserves the local derivative bound at the same order.

Math Workspace anchor: h-ab16b2b3d431c549
-/
theorem add (hf : GevreyOn s f I) (hg : GevreyOn s g I) (hI : IsOpen I) :
    GevreyOn s (fun x => f x + g x) I := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro a b hab
  obtain ⟨Cf, Af, hCf, hAf, fBound⟩ := hf.2 hab
  obtain ⟨Cg, Ag, hCg, hAg, gBound⟩ := hg.2 hab
  let A := max Af Ag
  have hA : 0 < A := hAf.trans_le (le_max_left _ _)
  refine ⟨Cf + Cg, A, add_pos hCf hCg, hA, ?_⟩
  intro n x hx
  have hfAt : ContDiffAt ℝ n f x := ((contDiffOn_infty.mp hf.1) n).contDiffAt (hI.mem_nhds (hab hx))
  have hgAt : ContDiffAt ℝ n g x := ((contDiffOn_infty.mp hg.1) n).contDiffAt (hI.mem_nhds (hab hx))
  rw [iteratedDeriv_fun_add hfAt hgAt]
  have hPowerF : Af ^ n ≤ A ^ n := pow_le_pow_left₀ hAf.le (le_max_left _ _) _
  have hPowerG : Ag ^ n ≤ A ^ n := pow_le_pow_left₀ hAg.le (le_max_right _ _) _
  have hFact : 0 ≤ (n.factorial : ℝ) ^ s := Real.rpow_nonneg (by positivity) _
  calc
    |iteratedDeriv n f x + iteratedDeriv n g x| ≤
        |iteratedDeriv n f x| + |iteratedDeriv n g x| := abs_add_le _ _
    _ ≤ Cf * Af ^ n * (n.factorial : ℝ) ^ s + Cg * Ag ^ n * (n.factorial : ℝ) ^ s :=
      add_le_add (fBound n x hx) (gBound n x hx)
    _ ≤ Cf * A ^ n * (n.factorial : ℝ) ^ s + Cg * A ^ n * (n.factorial : ℝ) ^ s := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowerF hCf.le) hFact)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowerG hCg.le) hFact)
    _ = _ := by ring

/-- Differentiation preserves Gevrey order, at the cost of an exponential
factor `2^s` in the derivative estimate.

Math Workspace anchor: h-ab16b2b3d431c549
-/
theorem deriv (hf : GevreyOn s f I) (hI : IsOpen I) (hs : 1 ≤ s) :
    GevreyOn s (deriv f) I := by
  refine ⟨(contDiffOn_infty_iff_deriv_of_isOpen hI).mp hf.1 |>.2, ?_⟩
  intro a b hab
  obtain ⟨C, A, hC, hA, hBound⟩ := hf.2 hab
  have hTwo : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C * A, (2 : ℝ) ^ s * A, mul_pos hC hA, mul_pos hTwo hA, ?_⟩
  intro n x hx
  have hnNat : (n + 1 : ℕ) ≤ 2 ^ n := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_le_two_pow n 1
  have hn : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hnNat
  have hScale : ((n : ℝ) + 1) ^ s ≤ ((2 : ℝ) ^ s) ^ n := by
    rw [Real.rpow_pow_comm (by norm_num : 0 ≤ (2 : ℝ))]
    exact Real.rpow_le_rpow (by positivity) hn (by linarith)
  rw [← iteratedDeriv_succ']
  calc
    |iteratedDeriv (n + 1) f x| ≤ C * A ^ (n + 1) * ((n + 1).factorial : ℝ) ^ s :=
      hBound (n + 1) x hx
    _ = C * A ^ (n + 1) * ((n : ℝ) + 1) ^ s * (n.factorial : ℝ) ^ s := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ C * A ^ (n + 1) * ((2 : ℝ) ^ s) ^ n * (n.factorial : ℝ) ^ s := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hScale (by positivity)) (by positivity)
    _ = C * A * ((2 : ℝ) ^ s * A) ^ n * (n.factorial : ℝ) ^ s := by
      rw [mul_pow, pow_succ]
      ring

/-- Increasing the Gevrey order preserves membership. -/
theorem mono_order {t : ℝ} (hf : GevreyOn s f I) (hst : s ≤ t) :
    GevreyOn t f I := by
  refine ⟨hf.1, ?_⟩
  intro a b hab
  obtain ⟨C, A, hC, hA, hBound⟩ := hf.2 hab
  refine ⟨C, A, hC, hA, fun n x hx => (hBound n x hx).trans ?_⟩
  have hFact : 1 ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hFact hst) (by positivity)

/-- The Leibniz bound preserves the local Gevrey order for products.

Math Workspace anchor: h-ab16b2b3d431c549
-/
theorem mul (hf : GevreyOn s f I) (hg : GevreyOn s g I) (hI : IsOpen I)
    (hs : 1 ≤ s) : GevreyOn s (fun x => f x * g x) I := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro a b hab
  obtain ⟨Cf, Af, hCf, hAf, fBound⟩ := hf.2 hab
  obtain ⟨Cg, Ag, hCg, hAg, gBound⟩ := hg.2 hab
  let A := max Af Ag
  have hA : 0 < A := hAf.trans_le (le_max_left _ _)
  have widen {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hBA : B ≤ A) (n : ℕ) :
      C * B ^ n * (n.factorial : ℝ) ^ s ≤ C * A ^ n * (n.factorial : ℝ) ^ s :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hBA n) hC) (by positivity)
  refine ⟨Cf * Cg, 2 * A, mul_pos hCf hCg, by positivity, ?_⟩
  exact GevreyProduct.iteratedDeriv_product_bound hI hab hf.1 hg.1 hs hCf.le hCg.le hA.le
    (fun n x hx => (fBound n x hx).trans (widen hCf.le hAf.le (le_max_left _ _) n))
    (fun n x hx => (gBound n x hx).trans (widen hCg.le hAg.le (le_max_right _ _) n))

/-- Every fixed-order derivative stays in the same local Gevrey class.

Math Workspace anchor: h-ab16b2b3d431c549
-/
theorem iterated (hf : GevreyOn s f I) (hI : IsOpen I) (hs : 1 ≤ s) (n : ℕ) :
    GevreyOn s (iteratedDeriv n f) I := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hI hs

end GevreyOn

private theorem contDiffOn_iteratedDeriv_on_open {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) I := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiffOn_infty_iff_deriv_of_isOpen hI).mp ih |>.2

/-- The iterated chain rule for an affine change uses only smoothness on the open source domain. -/
theorem iteratedDeriv_comp_affine_on_open {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (a b : ℝ) (n : ℕ) :
    EqOn (iteratedDeriv n (fun x => f (a * x + b)))
      (fun x => a ^ n * iteratedDeriv n f (a * x + b)) ((fun x => a * x + b) ⁻¹' I) := by
  have hAffine : Continuous (fun x : ℝ => a * x + b) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hJ := hI.preimage hAffine
  induction n with
  | zero =>
    intro x _
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    intro x hx
    have hIn : a * x + b ∈ I := hx
    have hNear : iteratedDeriv n (fun y => f (a * y + b)) =ᶠ[𝓝 x]
        (fun y => a ^ n * iteratedDeriv n f (a * y + b)) := by
      filter_upwards [hJ.mem_nhds hx] using fun y hy => ih hy
    have hOuterAt := ((contDiffOn_infty.mp (contDiffOn_iteratedDeriv_on_open hI hf n)) 1).contDiffAt
      (hI.mem_nhds hIn)
    have hOuter : DifferentiableAt ℝ (iteratedDeriv n f) (a * x + b) :=
      hOuterAt.differentiableAt (by norm_num)
    have hInner : HasDerivAt (fun y : ℝ => a * y + b) a x :=
      (hasDerivAt_const_mul a).add_const b
    have hChain := (hOuter.hasDerivAt.comp x hInner).const_mul (a ^ n)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hNear.deriv_eq]
    change deriv (fun y => a ^ n * iteratedDeriv n f (a * y + b)) x = _
    have hDerivative :
        deriv (fun y => a ^ n * iteratedDeriv n f (a * y + b)) x =
          a ^ n * (deriv (iteratedDeriv n f) (a * x + b) * a) := by
      simpa only [Function.comp_apply] using hChain.deriv
    rw [hDerivative, pow_succ]
    ring

/-- Pullback by an arbitrary nonzero real affine change preserves local Gevrey order.

Math Workspace anchor: h-ab16b2b3d431c549
-/
theorem GevreyOn.affine {s : ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    (hf : GevreyOn s f I) (hI : IsOpen I) (a b : ℝ) (ha : a ≠ 0) :
    GevreyOn s (fun x => f (a * x + b)) ((fun x => a * x + b) ⁻¹' I) := by
  let T := fun x : ℝ => a * x + b
  have hSmooth : ContDiff ℝ ∞ T := (contDiff_const.mul contDiff_id).add contDiff_const
  refine ⟨hf.1.comp hSmooth.contDiffOn (fun _ hx => hx), ?_⟩
  intro l r hSub
  by_cases hlr : l ≤ r
  · have hImage : T '' Icc l r = uIcc (T l) (T r) := by
      rw [← uIcc_of_le hlr]
      change (fun x => a * x + b) '' uIcc l r = uIcc (a * l + b) (a * r + b)
      calc
        _ = (fun y : ℝ => y + b) '' ((fun y : ℝ => a * y) '' uIcc l r) :=
          (image_image (g := fun y : ℝ => y + b) (f := fun y : ℝ => a * y) (uIcc l r)).symm
        _ = _ := by rw [image_const_mul_uIcc, image_add_const_uIcc]
    have hTarget : uIcc (T l) (T r) ⊆ I := by
      rw [← hImage]
      exact image_subset_iff.mpr hSub
    obtain ⟨C, A, hC, hA, hBound⟩ := hf.2 hTarget
    refine ⟨C, |a| * A, hC, mul_pos (abs_pos.mpr ha) hA, ?_⟩
    intro n x hx
    have hxImage : T x ∈ uIcc (T l) (T r) := hImage ▸ mem_image_of_mem T hx
    rw [iteratedDeriv_comp_affine_on_open hI hf.1 a b n (hSub hx), abs_mul, abs_pow]
    calc
      _ ≤ |a| ^ n * (C * A ^ n * (n.factorial : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left (hBound n _ hxImage) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro _ _ hx
    exact (hlr (hx.1.trans hx.2)).elim

end MathLibrary.Analysis
