import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped Topology

noncomputable def boundaryEqualityF (z : ℂ) : ℂ := z
noncomputable def boundaryEqualityG (z : ℂ) : ℂ := (1 - z) / 2
noncomputable def boundaryEqualityH (z : ℂ) : ℂ := boundaryEqualityF z + boundaryEqualityG z

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEqualityH_eq (z : ℂ) : boundaryEqualityH z = (z + 1) / 2 := by
  unfold boundaryEqualityH boundaryEqualityF boundaryEqualityG
  ring

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_holomorphic :
    Differentiable ℂ boundaryEqualityF ∧ Differentiable ℂ boundaryEqualityG ∧
      Differentiable ℂ boundaryEqualityH := by
  unfold boundaryEqualityH boundaryEqualityF boundaryEqualityG
  constructor
  · fun_prop
  constructor <;> fun_prop

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_boundary (z : ℂ) (hz : ‖z‖ = 1) :
    ‖boundaryEqualityG z‖ ^ 2 = (2 - 2 * z.re) / 4 ∧
      ‖boundaryEqualityG z‖ ≤ ‖boundaryEqualityF z‖ ∧
      (‖boundaryEqualityG z‖ = ‖boundaryEqualityF z‖ ↔ z = -1) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h : normSq z = 1 := by rw [normSq_eq_norm_sq, hz]; norm_num
    rw [normSq_apply] at h
    nlinarith
  have hb : -1 ≤ z.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
    simpa [hz] using h
  have hg : ‖boundaryEqualityG z‖ ^ 2 = (2 - 2 * z.re) / 4 := by
    unfold boundaryEqualityG
    rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num, div_pow, Complex.sq_norm, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im]
    nlinarith
  refine ⟨hg, ?_, ?_⟩
  · unfold boundaryEqualityF
    rw [hz]
    apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one : 0 ≤ (1 : ℝ))).mp
    linarith [hg]
  · unfold boundaryEqualityF
    rw [hz]
    constructor
    · intro h
      have hre : z.re = -1 := by rw [h] at hg; linarith
      have him : z.im = 0 := by
        apply sq_eq_zero_iff.mp
        rw [hre] at hsq
        linarith
      apply Complex.ext <;> simp [hre, him]
    · intro h
      rw [h]
      norm_num [boundaryEqualityG]

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_zeros :
    (∀ z : ℂ, boundaryEqualityF z = 0 ↔ z = 0) ∧
    (∀ z : ℂ, boundaryEqualityH z = 0 ↔ z = -1) ∧
    (0 : ℂ) ∈ ball 0 1 ∧ (-1 : ℂ) ∈ sphere 0 1 ∧
    (∀ z ∈ ball (0 : ℂ) 1, boundaryEqualityH z ≠ 0) := by
  have hH (z : ℂ) : boundaryEqualityH z = 0 ↔ z = -1 := by
    rw [boundaryEqualityH_eq, div_eq_zero_iff]
    simp only [show (2:ℂ) ≠ 0 by norm_num, or_false]
    constructor <;> intro h <;> linear_combination h
  refine ⟨fun z => Iff.rfl, hH, by simp, by simp, ?_⟩
  intro z hz hzero
  rw [(hH z).mp hzero] at hz
  simp at hz

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_zero_simple :
    analyticOrderAt boundaryEqualityF 0 = 1 := by
  have ha : AnalyticAt ℂ boundaryEqualityF 0 := by unfold boundaryEqualityF; fun_prop
  have hd : HasDerivAt boundaryEqualityF 1 (0 : ℂ) := hasDerivAt_id 0
  exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by rw [hd.deriv]; norm_num)

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_homotopy (t : ℝ) :
    boundaryEqualityF (-1) + (t : ℂ) * boundaryEqualityG (-1) = -1 + (t : ℂ) := by
  norm_num [boundaryEqualityF, boundaryEqualityG]

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_homotopy_no_zero_before (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    boundaryEqualityF z + (t : ℂ) * boundaryEqualityG z ≠ 0 := by
  intro h
  have heq : boundaryEqualityF z = -((t : ℂ) * boundaryEqualityG z) := by linear_combination h
  have hh := congrArg norm heq
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0] at hh
  have hb := (boundaryEquality_boundary z hz).2.1
  change ‖z‖ = t * ‖boundaryEqualityG z‖ at hh
  change ‖boundaryEqualityG z‖ ≤ ‖z‖ at hb
  rw [hz] at hh hb
  have h := mul_le_mul_of_nonneg_left hb ht0
  linarith

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_homotopy_collision (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    boundaryEqualityF z + (t : ℂ) * boundaryEqualityG z = 0 ↔ t = 1 ∧ z = -1 := by
  constructor
  · intro h
    have ht : t = 1 := by
      by_contra hne
      exact boundaryEquality_homotopy_no_zero_before t ht0 (lt_of_le_of_ne ht1 hne) z hz h
    refine ⟨ht, ?_⟩
    have hH : boundaryEqualityH z = 0 := by
      simpa [ht, boundaryEqualityH] using h
    exact (boundaryEquality_zeros.2.1 z).mp hH
  · rintro ⟨rfl, rfl⟩
    norm_num [boundaryEqualityF, boundaryEqualityG]

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_logDerivative (z : ℂ) :
    deriv boundaryEqualityH z / boundaryEqualityH z = (z + 1)⁻¹ := by
  have hder : HasDerivAt boundaryEqualityH (1 / 2) z := by
    rw [show boundaryEqualityH = fun w => (w + 1) / 2 from funext boundaryEqualityH_eq]
    simpa using ((hasDerivAt_id z).add_const 1).div_const (2:ℂ)
  rw [hder.deriv, boundaryEqualityH_eq]
  by_cases h : z + 1 = 0
  · simp [h]
  · field_simp

/-- Math Workspace anchor: h-bac767b88a2433f1 -/
theorem boundaryEquality_boundary_pole :
    meromorphicOrderAt (fun z => deriv boundaryEqualityH z / boundaryEqualityH z) (-1) = -1 := by
  rw [show (fun z => deriv boundaryEqualityH z / boundaryEqualityH z) = fun z => (z+1)⁻¹ from
    funext boundaryEquality_logDerivative]
  apply (meromorphicOrderAt_eq_int_iff (by fun_prop)).2
  refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
  filter_upwards [] with z
  simp [sub_neg_eq_add]

end MathLibrary.ComplexAnalysis
