import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Derivatives of the positive rational Stieltjes bracket width -/

namespace MathLibrary.MathematicalRheology

open Set
open scoped BigOperators Topology

/-- The bracket width in formula (39.6), with one factor for each combined node.

Math Workspace anchor: h-4b20808ebd2a1ee8
-/
noncomputable def stieltjesBracketWidth {k : ℕ} (C : ℝ) (nodes : Fin (k + 2) → ℝ)
    (s : ℝ) : ℝ :=
  C / ∏ i, (s + nodes i)

/-- The positive rational width strictly decreases on the positive axis and its
logarithm is strictly convex there. The three derivative formulas hold pointwise.

Math Workspace anchor: h-4b20808ebd2a1ee8
-/
theorem stieltjes_bracket_width_shape {k : ℕ} {a b C : ℝ} (nodes : Fin (k + 2) → ℝ)
    (ha : 0 < a) (hC : 0 < C) (hNodes : ∀ i, nodes i ∈ Icc a b) :
    let Δ := stieltjesBracketWidth C nodes
    (∀ s > 0, (∀ i, 0 < s + nodes i) ∧ 0 < Δ s ∧
      deriv Δ s = -(Δ s * ∑ i, (s + nodes i)⁻¹) ∧
      deriv (fun t => Real.log (Δ t)) s = -(∑ i, (s + nodes i)⁻¹) ∧
      deriv (deriv fun t => Real.log (Δ t)) s = ∑ i, (1 : ℝ) / (s + nodes i) ^ 2) ∧
    StrictAntiOn Δ (Ioi 0) ∧ StrictConvexOn ℝ (Ioi 0) (fun t => Real.log (Δ t)) := by
  let Δ := stieltjesBracketWidth C nodes
  have hFactor (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) (i : Fin (k + 2)) : 0 < s + nodes i :=
    add_pos hs (ha.trans_le (hNodes i).1)
  have hProd (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 < ∏ i, (s + nodes i) :=
    Finset.prod_pos fun i _ => hFactor s hs i
  have hWidth (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 < Δ s := div_pos hC (hProd s hs)
  have hLogDeriv (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t => Real.log (Δ t)) (-(∑ i, (s + nodes i)⁻¹)) s := by
    have hEach (i : Fin (k + 2)) (_ : i ∈ Finset.univ) :
        HasDerivAt (fun t => Real.log (t + nodes i)) (s + nodes i)⁻¹ s := by
      simpa only [id_eq, one_div] using
        (((hasDerivAt_id s).add_const (nodes i)).log (hFactor s hs i).ne')
    refine ((HasDerivAt.fun_sum hEach).const_sub (Real.log C)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (Real.log_div hC.ne' (hProd t ht).ne').trans
      (congrArg (Real.log C - ·) (Real.log_prod fun i _ => (hFactor t ht i).ne'))
  have hWidthDeriv (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivAt Δ (-(Δ s * ∑ i, (s + nodes i)⁻¹)) s := by
    have hLocal : Δ =ᶠ[𝓝 s] (fun t => Real.exp (Real.log (Δ t))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact (Real.exp_log (hWidth t ht)).symm
    simpa only [Real.exp_log (hWidth s hs), mul_neg] using
      (hLogDeriv s hs).exp.congr_of_eventuallyEq hLocal
  have hLogDeriv₂ (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivAt (deriv fun t => Real.log (Δ t)) (∑ i, (1 : ℝ) / (s + nodes i) ^ 2) s := by
    have hEach (i : Fin (k + 2)) (_ : i ∈ Finset.univ) :
        HasDerivAt (fun t => (t + nodes i)⁻¹) (-(1 / (s + nodes i) ^ 2)) s := by
      simpa only [id_eq, neg_div] using
        (((hasDerivAt_id s).add_const (nodes i)).inv (hFactor s hs i).ne')
    have hSum := (HasDerivAt.fun_sum hEach).neg
    simp only [Finset.sum_neg_distrib, neg_neg] at hSum
    refine hSum.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (hLogDeriv t ht).deriv
  refine ⟨fun s hs => ⟨hFactor s hs, hWidth s hs, (hWidthDeriv s hs).deriv, (hLogDeriv s hs).deriv,
    (hLogDeriv₂ s hs).deriv⟩, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun s hs => (hWidthDeriv s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    have hsum : 0 < ∑ i, (s + nodes i)⁻¹ :=
      Finset.sum_pos (fun i _ => inv_pos.mpr (hFactor s hs' i)) Finset.univ_nonempty
    rw [(hWidthDeriv s hs').deriv]
    exact neg_neg_of_pos (mul_pos (hWidth s hs') hsum)
  · refine strictConvexOn_of_deriv2_pos (convex_Ioi 0)
      (fun s hs => (hLogDeriv s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    change 0 < deriv (deriv fun t => Real.log (Δ t)) s
    rw [(hLogDeriv₂ s hs').deriv]
    exact Finset.sum_pos
      (fun i _ => div_pos zero_lt_one (pow_pos (hFactor s hs' i) 2)) Finset.univ_nonempty

end MathLibrary.MathematicalRheology
