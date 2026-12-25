import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Positive matrices and Collatz–Wielandt

The index is finite and nonempty. Positivity is entrywise. The simplex
construction gives the real Perron pair before passing to the complex spectrum.
-/

open scoped BigOperators Matrix ENNReal Matrix.Norms.Operator
open Filter Topology
open Matrix Finset

namespace MathLibrary.LinearAlgebra.PerronFrobenius

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The least coordinatewise ratio `(Ax)ᵢ/xᵢ`. -/
noncomputable def lower_ratio (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => (A *ᵥ x) i / x i

/-- The greatest coordinatewise ratio `(Ax)ᵢ/xᵢ`. -/
noncomputable def upper_ratio (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => (A *ᵥ x) i / x i

private theorem le_upper_ratio (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (A *ᵥ x) i / x i ≤ upper_ratio A x :=
  le_sup' (fun i => (A *ᵥ x) i / x i) (mem_univ i)

/-- Both coordinatewise ratios are homogeneous of degree zero on the positive cone. -/
theorem ratios_pos_smul (A : Matrix ι ι ℝ) (x : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    lower_ratio A (c • x) = lower_ratio A x ∧ upper_ratio A (c • x) = upper_ratio A x := by
  have h (i : ι) : (A *ᵥ (c • x)) i / (c • x) i = (A *ᵥ x) i / x i := by
    rw [Matrix.mulVec_smul]
    change (c * (A *ᵥ x) i) / (c * x i) = (A *ᵥ x) i / x i
    exact mul_div_mul_left _ _ hc.ne'
  exact ⟨by unfold lower_ratio; simp_rw [h], by unfold upper_ratio; simp_rw [h]⟩

omit [Nonempty ι] in
private theorem mul_vec_pos_of_nonneg_of_pos {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j) {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hx' : ∃ j, 0 < x j) (i : ι) : 0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ := hx'
  exact sum_pos' (fun k _ => mul_nonneg (hA i k).le (hx k))
    ⟨j, mem_univ j, mul_pos (hA i j) hj⟩

private theorem mul_vec_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {x : ι → ℝ} (hx : ∀ j, 0 < x j) (i : ι) : 0 < (A *ᵥ x) i :=
  mul_vec_pos_of_nonneg_of_pos hA (fun j => (hx j).le)
    (let ⟨j⟩ := ‹Nonempty ι›; ⟨j, hx j⟩) i

private theorem upper_ratio_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {x : ι → ℝ} (hx : ∀ j, 0 < x j) : 0 < upper_ratio A x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (div_pos (mul_vec_pos hA hx i) (hx i)).trans_le (le_upper_ratio A x i)

private theorem upper_ratio_le_iff (A : Matrix ι ι ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (r : ℝ) : upper_ratio A x ≤ r ↔ ∀ i, (A *ᵥ x) i ≤ r * x i := by
  simp only [upper_ratio, sup'_le_iff, mem_univ, true_implies, div_le_iff₀ (hx _)]

private theorem le_lower_ratio_iff (A : Matrix ι ι ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (r : ℝ) : r ≤ lower_ratio A x ↔ ∀ i, r * x i ≤ (A *ᵥ x) i := by
  simp only [lower_ratio, le_inf'_iff, mem_univ, true_implies, le_div_iff₀ (hx _)]

private theorem normalize_mem_simplex {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    (∑ i, x i)⁻¹ • x ∈ stdSimplex ℝ ι := by
  have hsum : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) univ_nonempty
  refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hsum.le) (hx i).le, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hsum.ne']

/-- Minimizing the upper ratio on a compact sublevel of the simplex yields a
strictly positive right eigenvector for a strictly positive matrix. -/
theorem exists_positive_right (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  let x₀ : ι → ℝ := fun _ => 1
  have hx₀ : ∀ i, 0 < x₀ i := fun _ => zero_lt_one
  let R := upper_ratio A x₀
  have hR : 0 < R := upper_ratio_pos hA hx₀
  let S : Set ((ι → ℝ) × ℝ) :=
    (stdSimplex ℝ ι ×ˢ Set.Icc 0 R) ∩ {p | ∀ i, (A *ᵥ p.1) i ≤ p.2 * p.1 i}
  have hc : IsCompact S := by
    refine ((isCompact_stdSimplex ℝ ι).prod isCompact_Icc).inter_right ?_
    rw [show {p : (ι → ℝ) × ℝ | ∀ i, (A *ᵥ p.1) i ≤ p.2 * p.1 i} =
      ⋂ i, {p : (ι → ℝ) × ℝ | (A *ᵥ p.1) i ≤ p.2 * p.1 i} by ext; simp]
    refine isClosed_iInter fun i => isClosed_le ?_ (continuous_snd.mul ?_)
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
    · exact (continuous_apply i).comp continuous_fst
  have hS {x : ι → ℝ} (hx : ∀ i, 0 < x i) (h : upper_ratio A x ≤ R) :
      ((∑ i, x i)⁻¹ • x, upper_ratio A x) ∈ S := by
    have hsum : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) univ_nonempty
    have hs : ∀ i, 0 < ((∑ j, x j)⁻¹ • x) i := fun i => mul_pos (inv_pos.mpr hsum) (hx i)
    refine ⟨⟨normalize_mem_simplex hx, (upper_ratio_pos hA hx).le, h⟩, ?_⟩
    exact (upper_ratio_le_iff A hs _).mp (le_of_eq (ratios_pos_smul A x (inv_pos.mpr hsum)).2)
  obtain ⟨⟨v, r⟩, hp, hmin⟩ := hc.exists_isMinOn ⟨_, hS hx₀ le_rfl⟩ continuous_snd.continuousOn
  have hsimplex : v ∈ stdSimplex ℝ ι := hp.1.1
  have hv_le : ∀ i, 0 ≤ v i := hsimplex.1
  have hv_nontrivial : ∃ i, 0 < v i := by
    by_contra! h
    have hz : ∀ i, v i = 0 := fun i => le_antisymm (h i) (hv_le i)
    simpa only [hz, sum_const_zero, zero_ne_one] using hsimplex.2
  have hA_v := mul_vec_pos_of_nonneg_of_pos hA hv_le hv_nontrivial
  have hfeasible : ∀ i, (A *ᵥ v) i ≤ r * v i := hp.2
  have hv : ∀ i, 0 < v i := fun i => by
    by_contra! hi
    have hi' := (hA_v i).trans_le (hfeasible i)
    rw [le_antisymm hi (hv_le i), mul_zero] at hi'
    exact (lt_irrefl 0) hi'
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr : 0 < r := pos_of_mul_pos_left ((hA_v i₀).trans_le (hfeasible i₀)) (hv_le i₀)
  refine ⟨r, hr, v, hv, ?_⟩
  by_contra heq
  have hslack : ∀ i, 0 ≤ (r • v - A *ᵥ v) i := fun i => sub_nonneg.mpr (hfeasible i)
  have hslack_pos : ∃ i, 0 < (r • v - A *ᵥ v) i := by
    by_contra! h
    exact heq (funext fun i => sub_eq_zero.mp (le_antisymm (h i) (hslack i)) |>.symm)
  have hlt : upper_ratio A (A *ᵥ v) < r := by
    unfold upper_ratio
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => (A *ᵥ (A *ᵥ v)) i / (A *ᵥ v) i)
    rw [hi]
    apply (div_lt_iff₀ (hA_v i)).mpr
    have hi := mul_vec_pos_of_nonneg_of_pos hA hslack hslack_pos i
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at hi
    exact sub_pos.mp hi
  have hbetter := hS hA_v (hlt.le.trans hp.1.2.2)
  exact (not_lt_of_ge (hmin hbetter)) hlt

private theorem dot_pos {v w : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    0 < v ⬝ᵥ w := sum_pos (fun i _ => mul_pos (hv i) (hw i)) univ_nonempty

/-- Strict positivity yields positive right and left eigenvectors for the same
strictly positive Perron eigenvalue. -/
theorem exists_positive_perron_pair (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v w : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = r • v ∧ w ᵥ* A = r • w := by
  obtain ⟨r, hr, v, hv, hAv⟩ := exists_positive_right A hA
  obtain ⟨s, -, w, hw, hAw⟩ := exists_positive_right Aᵀ fun i j => hA j i
  rw [Matrix.mulVec_transpose] at hAw
  have hpair : r * (w ⬝ᵥ v) = s * (w ⬝ᵥ v) := by
    calc
      r * (w ⬝ᵥ v) = w ⬝ᵥ (A *ᵥ v) := by rw [hAv, dotProduct_smul, smul_eq_mul]
      _ = (w ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = s * (w ⬝ᵥ v) := by rw [hAw, smul_dotProduct, smul_eq_mul]
  have hsr : r = s := (mul_left_inj' (dot_pos hw hv).ne').mp hpair
  exact ⟨r, hr, v, w, hv, hw, hAv, hsr ▸ hAw⟩

omit [Nonempty ι] in
private theorem left_pairing {A : Matrix ι ι ℝ} {w : ι → ℝ} {r : ℝ}
    (hwA : w ᵥ* A = r • w) (x : ι → ℝ) : w ⬝ᵥ (A *ᵥ x) = r * (w ⬝ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, hwA, smul_dotProduct, smul_eq_mul]

omit [Nonempty ι] in
private theorem dot_le {w x y : ι → ℝ} (hw : ∀ i, 0 < w i) (h : ∀ i, x i ≤ y i) :
    w ⬝ᵥ x ≤ w ⬝ᵥ y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i).le

omit [Nonempty ι] in
private theorem dot_lt {w x y : ι → ℝ} (hw : ∀ i, 0 < w i) (h : ∀ i, x i ≤ y i)
    (h' : ∃ i, x i < y i) : w ⬝ᵥ x < w ⬝ᵥ y := by
  obtain ⟨i, hi⟩ := h'
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hw j).le)
    ⟨i, mem_univ i, mul_lt_mul_of_pos_left hi (hw i)⟩

private theorem ratios_eq_of_mul_vec_eq {A : Matrix ι ι ℝ} {x : ι → ℝ} {r : ℝ}
    (hx : ∀ i, 0 < x i) (hAx : A *ᵥ x = r • x) :
    lower_ratio A x = r ∧ upper_ratio A x = r := by
  have h (i : ι) : (A *ᵥ x) i / x i = r := by
    rw [hAx, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hx i).ne']
  simp only [lower_ratio, upper_ratio, h, inf'_const, sup'_const, and_self]

/-- The trial-vector bounds and the equality characterizations for both ratios. -/
theorem collatz_wielandt_bounds {A : Matrix ι ι ℝ} {r : ℝ} {w x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hwA : w ᵥ* A = r • w) (hx : ∀ i, 0 < x i) :
    lower_ratio A x ≤ r ∧ r ≤ upper_ratio A x ∧
      (lower_ratio A x = r ↔ A *ᵥ x = r • x) ∧ (upper_ratio A x = r ↔ A *ᵥ x = r • x) := by
  have hlow := (le_lower_ratio_iff A hx _).mp le_rfl
  have hupp := (upper_ratio_le_iff A hx _).mp le_rfl
  have hlow' := dot_le hw (x := (lower_ratio A x) • x) (y := A *ᵥ x) hlow
  have hupp' := dot_le hw (x := A *ᵥ x) (y := (upper_ratio A x) • x) hupp
  rw [left_pairing hwA, dotProduct_smul, smul_eq_mul] at hlow' hupp'
  have hpair := dot_pos hw hx
  refine ⟨le_of_mul_le_mul_right hlow' hpair, le_of_mul_le_mul_right hupp' hpair,
    ⟨?_, fun h => (ratios_eq_of_mul_vec_eq hx h).1⟩, ⟨?_, fun h => (ratios_eq_of_mul_vec_eq hx h).2⟩⟩
  · intro hl
    rw [hl] at hlow
    by_contra hne
    have hex : ∃ i, (r • x) i < (A *ᵥ x) i := by
      by_contra! hn
      exact hne (funext fun i => le_antisymm (hn i) (hlow i))
    have hstrict := dot_lt hw (x := r • x) (y := A *ᵥ x) hlow hex
    rw [left_pairing hwA, dotProduct_smul, smul_eq_mul] at hstrict
    exact (lt_irrefl _) hstrict
  · intro hu
    rw [hu] at hupp
    by_contra hne
    have hex : ∃ i, (A *ᵥ x) i < (r • x) i := by
      by_contra! hn
      exact hne (funext fun i => le_antisymm (hupp i) (hn i))
    have hstrict := dot_lt hw (x := A *ᵥ x) (y := r • x) hupp hex
    rw [left_pairing hwA, dotProduct_smul, smul_eq_mul] at hstrict
    exact (lt_irrefl _) hstrict

/-- A positive Perron vector attains the maximum of the lower ratio and the
minimum of the upper ratio over all strictly positive trial vectors. -/
theorem collatz_wielandt {A : Matrix ι ι ℝ} {r : ℝ} {v w : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hAv : A *ᵥ v = r • v)
    (hwA : w ᵥ* A = r • w) :
    IsGreatest (lower_ratio A '' {x | ∀ i, 0 < x i}) r ∧
      IsLeast (upper_ratio A '' {x | ∀ i, 0 < x i}) r := by
  obtain ⟨hl, hu⟩ := ratios_eq_of_mul_vec_eq hv hAv
  refine ⟨⟨⟨v, hv, hl⟩, ?_⟩, ⟨⟨v, hv, hu⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (collatz_wielandt_bounds hw hwA hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (collatz_wielandt_bounds hw hwA hx).2.1

/-- For nonconstant row sums both row-sum bounds are strict. -/
theorem row_sum_bounds {A : Matrix ι ι ℝ} {r : ℝ} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hwA : w ᵥ* A = r • w) :
    (univ.inf' univ_nonempty fun i => ∑ j, A i j) ≤ r ∧
      r ≤ (univ.sup' univ_nonempty fun i => ∑ j, A i j) ∧
      ((∃ i j, (∑ k, A i k) ≠ ∑ k, A j k) →
        (univ.inf' univ_nonempty fun i => ∑ j, A i j) < r ∧
          r < (univ.sup' univ_nonempty fun i => ∑ j, A i j)) := by
  let x : ι → ℝ := fun _ => 1
  have hx : ∀ i, 0 < x i := fun _ => zero_lt_one
  obtain ⟨h₁, h₂, heq₁, heq₂⟩ := collatz_wielandt_bounds hw hwA hx
  have hrow (i : ι) : (A *ᵥ x) i = ∑ j, A i j := by simp [Matrix.mulVec, dotProduct, x]
  simp only [lower_ratio, upper_ratio, hrow, show ∀ i, x i = 1 from fun _ => rfl, div_one] at h₁ h₂ heq₁ heq₂
  refine ⟨h₁, h₂, ?_⟩
  rintro ⟨i, j, hij⟩
  have hn (h : A *ᵥ x = r • x) : False := by
    have hi (k : ι) : (∑ j, A k j) = r := by
      rw [← hrow, h]
      simp [x]
    exact hij ((hi i).trans (hi j).symm)
  exact ⟨lt_of_le_of_ne h₁ (hn ∘ heq₁.mp), lt_of_le_of_ne h₂ (hn ∘ heq₂.mp ∘ Eq.symm)⟩

/-- Diagonal scaling by a positive right eigenvector and its eigenvalue. -/
noncomputable def perron_scaled_matrix (A : Matrix ι ι ℝ) (r : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => (A i j * v j) / (r * v i)

omit [Fintype ι] [Nonempty ι] in
/-- The scaled matrix is strictly positive. -/
theorem perron_scaled_matrix_pos {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hr : 0 < r) (hv : ∀ i, 0 < v i) (i j : ι) :
    0 < perron_scaled_matrix A r v i j :=
  div_pos (mul_pos (hA i j) (hv j)) (mul_pos hr (hv i))

omit [Nonempty ι] in
/-- Multiplying by the right Perron vector makes all row sums equal to one. -/
theorem perron_scaled_matrix_mem_row_stochastic [DecidableEq ι] {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hA : ∀ i j, 0 < A i j) (hr : 0 < r) (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    perron_scaled_matrix A r v ∈ Matrix.rowStochastic ℝ ι := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j => (perron_scaled_matrix_pos hA hr hv i j).le, ?_⟩
  intro i
  simp only [perron_scaled_matrix, ← sum_div]
  change (A *ᵥ v) i / (r * v i) = 1
  rw [hAv]
  exact div_self (mul_pos hr (hv i)).ne'

omit [Nonempty ι] in
/-- The pointwise scaling is conjugation of `r⁻¹ • A` by `diagonal v`. Each of the
explicit diagonal matrices is the other's two-sided inverse. -/
theorem perron_scaled_matrix_conjugation [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    perron_scaled_matrix A r v = diagonal (fun i => (v i)⁻¹) * (r⁻¹ • A) * diagonal v ∧
      diagonal (fun i => (v i)⁻¹) * diagonal v = 1 ∧ diagonal v * diagonal (fun i => (v i)⁻¹) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [perron_scaled_matrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hv i).ne'
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hv i).ne'

omit [Nonempty ι] in
/-- The scaled matrix and the normalized matrix are similar through an actual
matrix unit. In particular, any Jordan form of either also serves for the other. -/
theorem perron_scaled_matrix_is_conj [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    IsConj (r⁻¹ • A) (perron_scaled_matrix A r v) := by
  obtain ⟨h, hleft, hright⟩ := perron_scaled_matrix_conjugation A r hv
  let U : (Matrix ι ι ℝ)ˣ := ⟨diagonal (fun i => (v i)⁻¹), diagonal v, hleft, hright⟩
  refine ⟨U, ?_⟩
  change diagonal (fun i => (v i)⁻¹) * (r⁻¹ • A) = perron_scaled_matrix A r v * diagonal (fun i => (v i)⁻¹)
  rw [h, Matrix.mul_assoc _ (diagonal v), hright, mul_one]

omit [Nonempty ι] in
/-- Conjugation preserves the characteristic polynomial of the normalized matrix. -/
theorem perron_scaled_matrix_charpoly [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (perron_scaled_matrix A r v).charpoly = (r⁻¹ • A).charpoly := by
  obtain ⟨hp, -, hd⟩ := perron_scaled_matrix_conjugation A r hv
  rw [hp, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hd, one_mul]

variable [DecidableEq ι]

omit [Nonempty ι] in
/-- A row-stochastic matrix contracts the supremum norm of every complex vector. -/
theorem row_stochastic_norm_mul_vec_le {P : Matrix ι ι ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ ι) (z : ι → ℂ) :
    ‖P.map Complex.ofReal *ᵥ z‖ ≤ ‖z‖ := by
  obtain ⟨hp, hsum⟩ := Matrix.mem_rowStochastic_iff_sum.mp hP
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  calc
    ‖∑ j, (P i j : ℂ) * z j‖ ≤ ∑ j, ‖(P i j : ℂ) * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, P i j * ‖z‖ := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (hp i j)
    _ = ‖z‖ := by rw [← sum_mul, hsum i, one_mul]

omit [DecidableEq ι] in
private theorem exists_norm_eq (z : ι → ℂ) : ∃ i, ‖z i‖ = ‖z‖ := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => ‖z i‖)
  have hle (j : ι) : ‖z j‖ ≤ ‖z i‖ := hi ▸ le_sup' (fun i => ‖z i‖) (mem_univ j)
  exact ⟨i, le_antisymm (norm_le_pi_norm z i) ((pi_norm_le_iff_of_nonneg (norm_nonneg (z i))).mpr hle)⟩

omit [Nonempty ι] [DecidableEq ι] in
/-- If an averaging row attains a uniform bound on the complex moduli, each
summand with positive weight equals the average. -/
theorem complex_weighted_average_eq {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {z : ι → ℂ} {R : ℝ} (hz : ∀ i, ‖z i‖ ≤ R)
    (heq : ‖∑ i, (p i : ℂ) * z i‖ = R) :
    ∀ j, 0 < p j → z j = ∑ i, (p i : ℂ) * z i := by
  let y := ∑ i, (p i : ℂ) * z i
  have hre : y.re = ∑ i, p i * (z i).re := by simp [y, Complex.mul_re]
  have him : y.im = ∑ i, p i * (z i).im := by simp [y, Complex.mul_im]
  have hs : StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
    (show Even (2 : ℕ) by decide).strictConvexOn_pow (by decide)
  have hnonneg (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ p i := hp i
  have hj_re : y.re ^ 2 ≤ ∑ i, p i * (z i).re ^ 2 := by
    rw [hre]
    simpa only [smul_eq_mul] using hs.convexOn.map_sum_le (w := p) (p := fun i => (z i).re)
      hnonneg hsum (fun _ _ => Set.mem_univ _)
  have hj_im : y.im ^ 2 ≤ ∑ i, p i * (z i).im ^ 2 := by
    rw [him]
    simpa only [smul_eq_mul] using hs.convexOn.map_sum_le (w := p) (p := fun i => (z i).im)
      hnonneg hsum (fun _ _ => Set.mem_univ _)
  have hbound : (∑ i, p i * (z i).re ^ 2) + (∑ i, p i * (z i).im ^ 2) ≤ y.re ^ 2 + y.im ^ 2 := by
    calc
      _ = ∑ i, p i * ‖z i‖ ^ 2 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ ≤ ∑ i, p i * R ^ 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz i) 2) (hp i)
      _ = y.re ^ 2 + y.im ^ 2 := by
        rw [← sum_mul, hsum, one_mul, ← heq]
        change ‖y‖ ^ 2 = _
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
  have hre_eq : y.re ^ 2 = ∑ i, p i * (z i).re ^ 2 := by linarith
  have him_eq : y.im ^ 2 = ∑ i, p i * (z i).im ^ 2 := by linarith
  intro j hj
  apply Complex.ext
  · rw [hre] at hre_eq ⊢
    exact (hs.map_sum_eq_iff' (w := p) (p := fun i => (z i).re) hnonneg hsum
      (fun _ _ => Set.mem_univ _)).mp hre_eq j (mem_univ j) hj.ne'
  · rw [him] at him_eq ⊢
    exact (hs.map_sum_eq_iff' (w := p) (p := fun i => (z i).im) hnonneg hsum
      (fun _ _ => Set.mem_univ _)).mp him_eq j (mem_univ j) hj.ne'

/-- A strictly positive stochastic matrix has only the constant direction at the
periphery of its complex spectrum, and the peripheral value is one. -/
theorem row_stochastic_peripheral {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι)
    (hp : ∀ i j, 0 < P i j) {z : ι → ℂ} (hz : z ≠ 0) {μ : ℂ}
    (hμ : P.map Complex.ofReal *ᵥ z = μ • z) :
    ‖μ‖ ≤ 1 ∧ (‖μ‖ = 1 → μ = 1 ∧ ∃ c : ℂ, z = fun _ => c) := by
  obtain ⟨i, hi⟩ := exists_norm_eq z
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hctr := row_stochastic_norm_mul_vec_le hP z
  rw [hμ, norm_smul] at hctr
  refine ⟨le_of_mul_le_mul_right (by simpa only [one_mul] using hctr) hnorm, ?_⟩
  intro hμnorm
  have hadd : ‖∑ j, (P i j : ℂ) * z j‖ = ‖z‖ := by
    change ‖(P.map Complex.ofReal *ᵥ z) i‖ = _
    rw [hμ, Pi.smul_apply, smul_eq_mul, norm_mul, hμnorm, one_mul, hi]
  let c := ∑ j, (P i j : ℂ) * z j
  have hcon : z = fun _ => c := funext fun j => complex_weighted_average_eq (fun j => (hp i j).le)
    ((Matrix.mem_rowStochastic_iff_sum.mp hP).2 i) (norm_le_pi_norm z) hadd j (hp i j)
  have hc : c ≠ 0 := fun hc => hz (hcon.trans (funext fun _ => hc))
  have he := congrFun hμ i
  change c = μ * z i at he
  rw [hcon] at he
  exact ⟨(mul_left_inj' hc).mp (he.symm.trans (one_mul c).symm), c, hcon⟩

omit [Nonempty ι] [DecidableEq ι] in
private theorem complex_right_pair {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ}
    (hAv : A *ᵥ v = r • v) : A.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) = (r : ℂ) • (fun i => (v i : ℂ)) := by
  funext i
  have h := congrArg Complex.ofReal (congrFun hAv i)
  simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.map_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul] using h

omit [Nonempty ι] [DecidableEq ι] in
private theorem complex_left_pair {A : Matrix ι ι ℝ} {r : ℝ} {w : ι → ℝ}
    (hwA : w ᵥ* A = r • w) : (fun i => (w i : ℂ)) ᵥ* A.map Complex.ofReal = (r : ℂ) • (fun i => (w i : ℂ)) := by
  funext i
  have h := congrArg Complex.ofReal (congrFun hwA i)
  simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, Matrix.map_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul] using h

omit [Fintype ι] [DecidableEq ι] in
private theorem complex_pos_vector_ne_zero {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (fun i => (v i : ℂ)) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  exact (hv i).ne' (Complex.ofReal_eq_zero.mp (congrFun h i))

/-- Every complex eigenvalue is bounded by the positive eigenvalue. Equality in
modulus occurs only at that eigenvalue, with eigenvectors on the Perron line. -/
theorem perron_complex_peripheral {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v)
    {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0) (hμ : A.map Complex.ofReal *ᵥ z = μ • z) :
    ‖μ‖ ≤ r ∧ (‖μ‖ = r → μ = (r : ℂ) ∧ ∃ c : ℂ, z = c • (fun i => (v i : ℂ))) := by
  let P := perron_scaled_matrix A r v
  let y : ι → ℂ := fun i => z i / (v i : ℂ)
  have hvc (i : ι) : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hy : y ≠ 0 := by
    intro h
    apply hz
    funext i
    exact (div_eq_zero_iff.mp (congrFun h i)).resolve_right (hvc i)
  have hPy : P.map Complex.ofReal *ᵥ y = (μ / (r : ℂ)) • y := by
    funext i
    calc
      (P.map Complex.ofReal *ᵥ y) i = (∑ j, (A i j : ℂ) * z j) / ((r : ℂ) * (v i : ℂ)) := by
        rw [Matrix.mulVec, dotProduct, sum_div]
        refine sum_congr rfl fun j _ => ?_
        simp only [Matrix.map_apply, P, perron_scaled_matrix, Complex.ofReal_div, Complex.ofReal_mul, y]
        field_simp [hvc i, hvc j, hrc]
      _ = ((μ / (r : ℂ)) • y) i := by
        change (A.map Complex.ofReal *ᵥ z) i / ((r : ℂ) * (v i : ℂ)) = _
        rw [hμ]
        simp only [Pi.smul_apply, smul_eq_mul, y]
        field_simp
  obtain ⟨hb, hs⟩ := row_stochastic_peripheral (perron_scaled_matrix_mem_row_stochastic hA hr hv hAv)
    (perron_scaled_matrix_pos hA hr hv) hy hPy
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] at hb hs
  refine ⟨by simpa only [one_mul] using (div_le_iff₀ hr).mp hb, ?_⟩
  intro he
  obtain ⟨hμr, c, hc⟩ := hs (by rw [he, div_self hr.ne'])
  refine ⟨by simpa only [one_mul] using (div_eq_iff hrc).mp hμr, c, ?_⟩
  funext i
  exact (div_eq_iff (hvc i)).mp (congrFun hc i)

omit [Nonempty ι] in
/-- A complex matrix spectral value is exactly an eigenvalue with a nonzero
coordinate vector. -/
theorem mem_matrix_spectrum_iff (B : Matrix ι ι ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ B ↔ ∃ z : ι → ℂ, z ≠ 0 ∧ B *ᵥ z = μ • z := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := h.exists_hasEigenvector
    exact ⟨z, hz.2, hz.apply_eq_smul⟩
  · rintro ⟨z, hz, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hz⟩

/-- The positive eigenvalue belongs to the complex spectrum, is the spectral
radius, and strictly dominates every other complex spectral value. -/
theorem perron_spectrum {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) :
    (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      spectralRadius ℂ (A.map Complex.ofReal) = (ENNReal.ofReal r) ∧
      ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → ‖μ‖ < r := by
  have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := (mem_matrix_spectrum_iff _ _).mpr
    ⟨_, complex_pos_vector_ne_zero hv, complex_right_pair hAv⟩
  have hbound (μ : ℂ) (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
      ‖μ‖ ≤ r ∧ (‖μ‖ = r → μ = (r : ℂ)) := by
    obtain ⟨z, hz, hAz⟩ := (mem_matrix_spectrum_iff _ _).mp hμ
    obtain ⟨hb, he⟩ := perron_complex_peripheral hA hr hv hAv hz hAz
    exact ⟨hb, fun hm => (he hm).1⟩
  refine ⟨hmem, ?_, ?_⟩
  · unfold spectralRadius
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) ?_
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hbound μ hμ).1
    · have hr_eq : ENNReal.ofReal r = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        congr 1
        exact ((Complex.norm_real r).trans (Real.norm_of_nonneg hr.le)).symm
      exact le_iSup₂_of_le (r : ℂ) hmem hr_eq.le
  · intro μ hμ hne
    obtain ⟨h, he⟩ := hbound μ hμ
    exact lt_of_le_of_ne h (fun heq => hne (he heq))

omit [DecidableEq ι] in
private theorem complex_pairing_ne_zero {v w : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    (fun i => (w i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ)) ≠ 0 := by
  convert Complex.ofReal_ne_zero.mpr (dot_pos hw hv).ne' using 1
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

/-- The maximal generalized eigenspace of the positive Perron eigenvalue is
exactly its complex eigenline. The positive left eigenvector kills every image
of the shift, but does not kill any nonzero point on this line. -/
theorem perron_generalized_eigenspace {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) :
    Module.End.maxGenEigenspace (A.map Complex.ofReal).toLin' (r : ℂ) =
      Submodule.span ℂ {fun i => (v i : ℂ)} := by
  let B := A.map Complex.ofReal
  let C : Module.End ℂ (ι → ℂ) := B.toLin'
  let g : Module.End ℂ (ι → ℂ) := C - (r : ℂ) • 1
  let u : ι → ℂ := fun i => (v i : ℂ)
  let q : ι → ℂ := fun i => (w i : ℂ)
  have hg (z : ι → ℂ) : g z = B *ᵥ z - (r : ℂ) • z := rfl
  have hkill (z : ι → ℂ) : q ⬝ᵥ g z = 0 := by
    have hq : q ᵥ* B = (r : ℂ) • q := complex_left_pair hwA
    rw [hg, dotProduct_sub, Matrix.dotProduct_mulVec, hq, smul_dotProduct, dotProduct_smul, sub_self]
  have hspan : ∀ (k : ℕ) (z : ι → ℂ), (g ^ k) z = 0 → ∃ c : ℂ, z = c • u := by
    intro k
    induction k with
    | zero =>
      intro z hz
      exact ⟨0, by simpa only [zero_smul] using (show z = 0 from by simpa only [pow_zero] using hz)⟩
    | succ k ih =>
      intro z hz
      rw [pow_succ, Module.End.mul_apply] at hz
      obtain ⟨c, hc⟩ := ih (g z) hz
      have h := hkill z
      rw [hc, dotProduct_smul, smul_eq_mul] at h
      have hc₀ := (mul_eq_zero.mp h).resolve_right (complex_pairing_ne_zero hv hw)
      have hg₀ : g z = 0 := hc.trans (by rw [hc₀, zero_smul])
      by_cases hz₀ : z = 0
      · exact ⟨0, by rw [hz₀, zero_smul]⟩
      · rw [hg, sub_eq_zero] at hg₀
        exact ((perron_complex_peripheral hA hr hv hAv hz₀ hg₀).2
          (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le])).2
  ext z
  rw [Module.End.mem_maxGenEigenspace, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨c, hc⟩ := hspan k z hk
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨1, ?_⟩
    change (g ^ 1) (c • u) = 0
    rw [pow_one, map_smul, hg, complex_right_pair hAv, sub_self, smul_zero]

/-- The real characteristic polynomial has the Perron eigenvalue as a root of
multiplicity one. Scalar extension to `ℂ` preserves this multiplicity. -/
theorem perron_algebraically_simple {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) : A.charpoly.rootMultiplicity r = 1 := by
  have hmap : (A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = A.charpoly.rootMultiplicity r := by
    change (A.map Complex.ofRealHom).charpoly.rootMultiplicity (Complex.ofRealHom r) = _
    rw [Matrix.charpoly_map]
    exact (Polynomial.eq_rootMultiplicity_map (f := Complex.ofRealHom) Complex.ofReal_injective r).symm
  rw [← hmap, ← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq,
    perron_generalized_eigenspace hA hr hv hw hAv hwA]
  exact finrank_span_singleton (complex_pos_vector_ne_zero hv)

/-- The strictly positive eigenvector on either side is unique up to strictly
positive scaling. -/
theorem perron_positive_vectors_unique {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) :
    (∀ x : ι → ℝ, (∀ i, 0 < x i) → A *ᵥ x = r • x → ∃ c : ℝ, 0 < c ∧ x = c • v) ∧
    (∀ x : ι → ℝ, (∀ i, 0 < x i) → x ᵥ* A = r • x → ∃ c : ℝ, 0 < c ∧ x = c • w) := by
  have hright {M : Matrix ι ι ℝ} {y : ι → ℝ} (hM : ∀ i j, 0 < M i j) (hy : ∀ i, 0 < y i)
      (hMy : M *ᵥ y = r • y) (x : ι → ℝ) (hx : ∀ i, 0 < x i) (hMx : M *ᵥ x = r • x) :
      ∃ c : ℝ, 0 < c ∧ x = c • y := by
    obtain ⟨c, hc⟩ := ((perron_complex_peripheral hM hr hy hMy (complex_pos_vector_ne_zero hx)
      (complex_right_pair hMx)).2 (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le])).2
    have he (i : ι) : x i = c.re * y i := by
      simpa only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero] using congrArg Complex.re (congrFun hc i)
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨c.re, pos_of_mul_pos_left ?_ (hy i).le, funext he⟩
    rw [← he]
    exact hx i
  refine ⟨hright hA hv hAv, fun x hx h => ?_⟩
  apply hright (M := Aᵀ) (fun i j => hA j i) hw _ x hx
  · rwa [Matrix.mulVec_transpose]
  · rwa [Matrix.mulVec_transpose]

omit [DecidableEq ι] in
/-- The positive Perron vectors can be chosen to have pairing one. -/
theorem exists_normalized_perron_pair (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v w : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = r • v ∧ w ᵥ* A = r • w ∧ w ⬝ᵥ v = 1 := by
  obtain ⟨r, hr, v, w, hv, hw, hAv, hwA⟩ := exists_positive_perron_pair A hA
  let c := (w ⬝ᵥ v)⁻¹
  have hc : 0 < c := inv_pos.mpr (dot_pos hw hv)
  refine ⟨r, hr, v, c • w, hv, fun i => mul_pos hc (hw i), hAv, ?_, ?_⟩
  · rw [Matrix.smul_vecMul, hwA, smul_comm c r]
  · exact (smul_dotProduct c w v).trans (inv_mul_cancel₀ (dot_pos hw hv).ne')

omit [Nonempty ι] [DecidableEq ι] in
private theorem perron_projection_mul {K : Type*} [Field K]
    {B : Matrix ι ι K} {v w : ι → K} (hv : B *ᵥ v = v) (hw : w ᵥ* B = w) (hpair : w ⬝ᵥ v = 1) :
    let P := Matrix.vecMulVec v w
    P * P = P ∧ B * P = P ∧ P * B = P := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec, hpair, MulOpposite.op_one, one_smul]
  · rw [Matrix.mul_vecMulVec, hv]
  · rw [Matrix.vecMulVec_mul, hw]

omit [Nonempty ι] [DecidableEq ι] in
/-- The exact Perron projection is idempotent. The residual vanishes under its
multiplication on either side. -/
theorem perron_residual_decomposition {A : Matrix ι ι ℝ} {r : ℝ} (hr : r ≠ 0)
    {v w : ι → ℝ} (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1) :
    let P := Matrix.vecMulVec v w
    let Q := r⁻¹ • A - P
    P * P = P ∧ Q * P = 0 ∧ P * Q = 0 := by
  have hv : (r⁻¹ • A) *ᵥ v = v := by
    rw [Matrix.smul_mulVec, hAv, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hw : w ᵥ* (r⁻¹ • A) = w := by
    rw [Matrix.vecMul_smul, hwA, smul_smul, inv_mul_cancel₀ hr, one_smul]
  obtain ⟨hPP, hBP, hPB⟩ := perron_projection_mul hv hw hpair
  dsimp only
  rw [sub_mul, mul_sub, hBP, hPB, hPP, sub_self]
  exact ⟨rfl, rfl, rfl⟩

omit [Nonempty ι] in
/-- At every positive exponent the normalized matrix power is the Perron
projection plus the corresponding power of the residual. -/
theorem perron_power_decomposition {A : Matrix ι ι ℝ} {r : ℝ} (hr : r ≠ 0)
    {v w : ι → ℝ} (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1)
    (k : ℕ) :
    r⁻¹ ^ (k + 1) • A ^ (k + 1) =
      Matrix.vecMulVec v w + (r⁻¹ • A - Matrix.vecMulVec v w) ^ (k + 1) := by
  let P := Matrix.vecMulVec v w
  let Q := r⁻¹ • A - P
  obtain ⟨hPP, hQP, hPQ⟩ := perron_residual_decomposition hr hAv hwA hpair
  have hsum : r⁻¹ • A = P + Q := by simp [Q]
  rw [← smul_pow]
  change (r⁻¹ • A) ^ (k + 1) = P + Q ^ (k + 1)
  rw [hsum]
  induction k with
  | zero => simp
  | succ k ih =>
    change P * P = P at hPP
    change P * Q = 0 at hPQ
    change Q * P = 0 at hQP
    have hQkP : Q ^ (k + 1) * P = 0 := by
      rw [pow_succ Q k, Matrix.mul_assoc, hQP, mul_zero]
    rw [pow_succ _ (k + 1), ih]
    simp only [add_mul, mul_add, hPP, hPQ, hQkP, add_zero, zero_add, pow_succ Q (k + 1)]

/-- Maximum reduced spectral modulus, with value zero for an empty remaining
spectrum. Its codomain accommodates the actual spectral radius. -/
noncomputable def perron_gap_ratio (A : Matrix ι ι ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ μ ∈ {μ ∈ spectrum ℂ (A.map Complex.ofReal) | μ ≠ (r : ℂ)}, ENNReal.ofReal (‖μ‖ / r)

omit [Nonempty ι] in
/-- When there is another spectral value the reduced modulus is a maximum. If
there is none, the reduced modulus is zero. -/
theorem perron_gap_ratio_attained (A : Matrix ι ι ℝ) (r : ℝ) :
    ((∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ = (r : ℂ)) ∧ perron_gap_ratio A r = 0) ∨
      ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) ∧
        perron_gap_ratio A r = ENNReal.ofReal (‖μ‖ / r) := by
  let S := {μ ∈ spectrum ℂ (A.map Complex.ofReal) | μ ≠ (r : ℂ)}
  rcases S.eq_empty_or_nonempty with he | hn
  · left
    refine ⟨fun μ hμ => by_contra fun hne => ?_, ?_⟩
    · have hh : μ ∈ S := ⟨hμ, hne⟩
      rw [he] at hh
      exact hh
    · change (⨆ μ ∈ S, ENNReal.ofReal (‖μ‖ / r)) = 0
      simp [he]
  · right
    have hf : S.Finite := (Matrix.finite_spectrum _).subset fun _ h => h.1
    obtain ⟨μ, hμ, hmax⟩ := S.exists_max_image (fun μ => ENNReal.ofReal (‖μ‖ / r)) hf hn
    refine ⟨μ, hμ.1, hμ.2, ?_⟩
    change (⨆ ν ∈ S, ENNReal.ofReal (‖ν‖ / r)) = ENNReal.ofReal (‖μ‖ / r)
    exact le_antisymm (iSup₂_le hmax) (le_iSup₂_of_le μ hμ le_rfl)

omit [DecidableEq ι] [Nonempty ι] in
private theorem complex_pairing {r : ℝ} {v w : ι → ℝ} (hpair : w ⬝ᵥ v = r) :
    (fun i => (w i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ)) = (r : ℂ) := by
  simpa only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] using congrArg Complex.ofReal hpair

/-- Removing the Perron projection leaves the reduced spectral radius. The
additional zero spectral value does not change the supremum. -/
theorem perron_residual_spectral_radius {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1) :
    spectralRadius ℂ ((r⁻¹ • A - Matrix.vecMulVec v w).map Complex.ofReal) = perron_gap_ratio A r ∧
    perron_gap_ratio A r < 1 := by
  let B := A.map Complex.ofReal
  let u : ι → ℂ := fun i => (v i : ℂ)
  let q : ι → ℂ := fun i => (w i : ℂ)
  let Q := (r⁻¹ • A - Matrix.vecMulVec v w).map Complex.ofReal
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hQ : Q = (r : ℂ)⁻¹ • B - Matrix.vecMulVec u q := by
    ext i j
    simp only [Q, B, u, q, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]
  have hqB : q ᵥ* B = (r : ℂ) • q := complex_left_pair hwA
  have hqu : q ⬝ᵥ u = 1 := (complex_pairing hpair).trans Complex.ofReal_one
  have hqQ : q ᵥ* Q = 0 := by
    rw [hQ, Matrix.vecMul_sub, Matrix.vecMul_smul, hqB, smul_smul, inv_mul_cancel₀ hrc, one_smul,
      Matrix.vecMul_vecMulVec, hqu, one_smul, sub_self]
  have hspec (ν : ℂ) (hν : ν ∈ spectrum ℂ Q) (hν₀ : ν ≠ 0) :
      (r : ℂ) * ν ∈ {μ ∈ spectrum ℂ B | μ ≠ (r : ℂ)} := by
    obtain ⟨z, hz, hνz⟩ := (mem_matrix_spectrum_iff Q ν).mp hν
    have hqz : q ⬝ᵥ z = 0 := by
      have he := Matrix.dotProduct_mulVec q Q z
      rw [hqQ, hνz, dotProduct_smul, zero_dotProduct, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hν₀
    have hzB : B *ᵥ z = ((r : ℂ) * ν) • z := by
      rw [hQ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hqz, MulOpposite.op_zero, zero_smul, sub_zero] at hνz
      rw [SemigroupAction.mul_smul, ← hνz, smul_smul, mul_inv_cancel₀ hrc, one_smul]
    refine ⟨(mem_matrix_spectrum_iff _ _).mpr ⟨z, hz, hzB⟩, ?_⟩
    intro he
    obtain ⟨c, hc⟩ := ((perron_complex_peripheral hA hr hv hAv hz hzB).2
      (by rw [he, Complex.norm_real, Real.norm_of_nonneg hr.le])).2
    have hcz := hqz
    rw [hc, dotProduct_smul, hqu, smul_eq_mul, mul_one] at hcz
    exact hz (by rw [hc, hcz, zero_smul])
  have heq : spectralRadius ℂ Q = perron_gap_ratio A r := by
    unfold spectralRadius perron_gap_ratio
    refine le_antisymm (iSup₂_le fun ν hν => ?_) (iSup₂_le fun μ hμ => ?_)
    · by_cases hν₀ : ν = 0
      · simp [hν₀]
      have hμ := hspec ν hν hν₀
      refine le_iSup₂_of_le ((r : ℂ) * ν) hμ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm r, mul_div_cancel_right₀ _ hr.ne',
        ← ENNReal.ofReal_coe_nnreal]
      exact le_rfl
    · obtain ⟨z, hz, hμz⟩ := (mem_matrix_spectrum_iff B μ).mp hμ.1
      have hqz : q ⬝ᵥ z = 0 := by
        have he := Matrix.dotProduct_mulVec q B z
        rw [hμz, hqB, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at he
        exact (mul_eq_mul_right_iff.mp he).resolve_left hμ.2
      have hzQ : Q *ᵥ z = (μ / (r : ℂ)) • z := by
        rw [hQ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hqz, MulOpposite.op_zero, zero_smul, sub_zero,
          hμz, smul_smul, div_eq_mul_inv, mul_comm]
      refine le_iSup₂_of_le (μ / (r : ℂ)) ((mem_matrix_spectrum_iff _ _).mpr ⟨z, hz, hzQ⟩) ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (‖μ‖ / r) ≤ ENNReal.ofReal ‖μ / (r : ℂ)‖
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact spectrum.spectralRadius_lt_of_forall_lt Q (r := 1) fun ν hν => by
    change ‖ν‖ < 1
    by_cases hν₀ : ν = 0
    · simp [hν₀]
    have hμ := hspec ν hν hν₀
    have hl := (perron_spectrum hA hr hv hAv).2.2 _ hμ.1 hμ.2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hl
    have hlt := (lt_div_iff₀ hr).mpr (show ‖ν‖ * r < r by simpa only [mul_comm ‖ν‖ r] using hl)
    simpa only [div_self hr.ne'] using hlt

omit [Nonempty ι] in
private theorem eventually_norm_pow_le_of_spectral_radius_lt (B : Matrix ι ι ℂ) {θ : ℝ}
    (hθ : spectralRadius ℂ B < ENNReal.ofReal θ) :
    ∀ᶠ k : ℕ in atTop, ‖B ^ k‖ ≤ θ ^ k := by
  have hθpos := ENNReal.ofReal_pos.mp ((zero_le (spectralRadius ℂ B)).trans_lt hθ)
  have h := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B).eventually (gt_mem_nhds hθ)
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with k hk hk₀
  have hk' : (‖B ^ k‖ : ℝ) ^ (1 / (k : ℝ)) < θ := (ENNReal.ofReal_lt_ofReal_iff hθpos).mp hk
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk₀
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hk' hkp
  rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hkp.ne', Real.rpow_one, Real.rpow_natCast] at hpow
  exact hpow.le

omit [Nonempty ι] in
private theorem complex_entry_norm_le (B : Matrix ι ι ℂ) (i j : ι) : ‖B i j‖ ≤ ‖B‖ := by
  change (‖B i j‖₊ : ℝ) ≤ ‖B‖
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (fun k _ => zero_le ‖B i k‖₊) (mem_univ j)).trans
    (Finset.le_sup (f := fun i => ∑ j, ‖B i j‖₊) (mem_univ i))

/-- At every rate larger than the reduced spectral modulus, the entries of the
normalized power error are eventually bounded by that rate to the power `k`. -/
theorem perron_power_entrywise_error_le {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1)
    {θ : ℝ} (hθ : perron_gap_ratio A r < ENNReal.ofReal θ) :
    ∀ᶠ k : ℕ in atTop, ∀ i j,
      ‖(r⁻¹ ^ k • A ^ k - Matrix.vecMulVec v w) i j‖ ≤ θ ^ k := by
  let Q := r⁻¹ • A - Matrix.vecMulVec v w
  let B := Q.map Complex.ofReal
  have hB : spectralRadius ℂ B < ENNReal.ofReal θ :=
    (perron_residual_spectral_radius hA hr hv hAv hwA hpair).1.symm ▸ hθ
  filter_upwards [eventually_norm_pow_le_of_spectral_radius_lt B hB, eventually_gt_atTop (0 : ℕ)]
    with k hk hk₀ i j
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  have hpow : (B ^ (n + 1)) i j = ((Q ^ (n + 1)) i j : ℂ) := by
    change ((Complex.ofRealHom.mapMatrix (m := ι) Q) ^ (n + 1)) i j = _
    rw [← map_pow]
    rfl
  rw [perron_power_decomposition hr.ne' hAv hwA hpair, add_sub_cancel_left]
  exact (by simpa only [hpow, Complex.norm_real] using complex_entry_norm_le (B ^ (n + 1)) i j :
    ‖(Q ^ (n + 1)) i j‖ ≤ ‖B ^ (n + 1)‖).trans hk

/-- The normalized error is `O(θ^k)` under any fixed real matrix seminorm.
This includes every fixed matrix norm. -/
theorem perron_power_seminorm_is_big_o {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1)
    {θ : ℝ} (hθ : perron_gap_ratio A r < ENNReal.ofReal θ) (S : Seminorm ℝ (Matrix ι ι ℝ)) :
    Asymptotics.IsBigO atTop (fun k : ℕ => S (r⁻¹ ^ k • A ^ k - Matrix.vecMulVec v w))
      (fun k => θ ^ k) := by
  classical
  let C := ∑ i : ι, ∑ j : ι, S (Matrix.single i j 1)
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [perron_power_entrywise_error_le hA hr hv hAv hwA hpair hθ] with k hk
  let E := r⁻¹ ^ k • A ^ k - Matrix.vecMulVec v w
  change ‖S E‖ ≤ C * ‖θ ^ k‖
  rw [Real.norm_of_nonneg (apply_nonneg S E)]
  calc
    S E = S (∑ i, ∑ j, Matrix.single i j (E i j)) := congrArg S (Matrix.matrix_eq_sum_single E)
    _ ≤ ∑ i, ∑ j, S (Matrix.single i j (E i j)) :=
      (Finset.le_sum_of_subadditive S (map_zero S).le (map_add_le_add S) _ _).trans
        (sum_le_sum fun i _ => Finset.le_sum_of_subadditive S (map_zero S).le (map_add_le_add S) _ _)
    _ ≤ ∑ i, ∑ j, ‖θ ^ k‖ * S (Matrix.single i j 1) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [show Matrix.single i j (E i j) = (E i j) • Matrix.single i j 1 by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((hk i j).trans (le_abs_self _)) (apply_nonneg S _)
    _ = C * ‖θ ^ k‖ := by simp only [← mul_sum, C]; rw [mul_comm]

/-- The normalized matrix powers converge entrywise to the Perron projection. -/
theorem tendsto_normalized_perron_power {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1) :
    Tendsto (fun k : ℕ => r⁻¹ ^ k • A ^ k) atTop (𝓝 (Matrix.vecMulVec v w)) := by
  have hgap := (perron_residual_spectral_radius hA hr hv hAv hwA hpair).2
  have hfinite : perron_gap_ratio A r ≠ ⊤ := ne_of_lt (hgap.trans ENNReal.one_lt_top)
  let η := (perron_gap_ratio A r).toReal
  have hη : η < 1 := by
    simpa using ENNReal.toReal_lt_toReal hfinite ENNReal.one_ne_top |>.mpr hgap
  obtain ⟨θ, hηθ, hθ₁⟩ := exists_between hη
  have hθ₀ := ENNReal.toReal_nonneg.trans_lt hηθ
  have hθ : perron_gap_ratio A r < ENNReal.ofReal θ := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hθ₀).mpr hηθ
  have herr := perron_power_entrywise_error_le hA hr hv hAv hwA hpair hθ
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' (herr.mono fun k hk => hk i j)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ₁

omit [Nonempty ι] [DecidableEq ι] in
private theorem projection_mul_vec (v w x : ι → ℝ) :
    Matrix.vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

omit [Nonempty ι] [DecidableEq ι] in
/-- A normalized Perron projection has rank exactly one. -/
theorem perron_projection_rank {v w : ι → ℝ} (hpair : w ⬝ᵥ v = 1) :
    (Matrix.vecMulVec v w).rank = 1 := by
  have hv : v ≠ 0 := fun h => by simp [h] at hpair
  rw [Matrix.rank]
  have h : LinearMap.range (Matrix.vecMulVec v w).mulVecLin = Submodule.span ℝ {v} := by
    ext z
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨w ⬝ᵥ x, (projection_mul_vec v w x).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c • v, ?_⟩
      change Matrix.vecMulVec v w *ᵥ (c • v) = c • v
      rw [Matrix.mulVec_smul, projection_mul_vec, hpair, one_smul]
  rw [h, finrank_span_singleton hv]

/-- For a vector with nonzero coordinate sum, this scaling makes the sum one. -/
noncomputable def normalize_coordinates (x : ι → ℝ) : ι → ℝ :=
  (∑ i, x i)⁻¹ • x

omit [Nonempty ι] [DecidableEq ι] in
private theorem normalize_coordinates_smul {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    normalize_coordinates (c • x) = normalize_coordinates x := by
  simp only [normalize_coordinates, Pi.smul_apply, smul_eq_mul, ← mul_sum,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- Every power applied to a strictly positive initial vector stays strictly
positive, so all iteration ratios and coordinate normalizations are defined. -/
theorem mul_vec_pow_pos {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (k : ℕ) : ∀ i, 0 < (A ^ k *ᵥ x) i := by
  induction k with
  | zero => simpa only [pow_zero, Matrix.one_mulVec] using hx
  | succ k ih =>
    rw [pow_succ' A k, ← Matrix.mulVec_mulVec]
    exact mul_vec_pos hA ih

/-- Iteration from a strictly positive vector approaches the normalized Perron
vector. Both actual Collatz–Wielandt ratios tend to the Perron eigenvalue. -/
theorem tendsto_normalized_perron_iteration {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {r : ℝ} (hr : 0 < r) {v w x : ι → ℝ} (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hAv : A *ᵥ v = r • v) (hwA : w ᵥ* A = r • w) (hpair : w ⬝ᵥ v = 1) (hx : ∀ i, 0 < x i) :
    Tendsto (fun k : ℕ => normalize_coordinates (A ^ k *ᵥ x)) atTop (𝓝 (normalize_coordinates v)) ∧
      Tendsto (fun k : ℕ => lower_ratio A (A ^ k *ᵥ x)) atTop (𝓝 r) ∧
      Tendsto (fun k : ℕ => upper_ratio A (A ^ k *ᵥ x)) atTop (𝓝 r) := by
  let y := (w ⬝ᵥ x) • v
  let e : ℕ → ι → ℝ := fun k => (r⁻¹ ^ k • A ^ k) *ᵥ x
  have he : Tendsto e atTop (𝓝 y) := by
    change Tendsto e atTop (𝓝 ((w ⬝ᵥ x) • v))
    rw [← projection_mul_vec v w x]
    have hc : Continuous (fun B : Matrix ι ι ℝ => B *ᵥ x) := by
      change Continuous (fun B : Matrix ι ι ℝ => fun i => ∑ j, B i j * x j)
      fun_prop
    exact hc.continuousAt.tendsto.comp (tendsto_normalized_perron_power hA hr hv hAv hwA hpair)
  have hscaled (k : ℕ) : e k = r⁻¹ ^ k • (A ^ k *ᵥ x) := Matrix.smul_mulVec _ _ _
  have hscale (k : ℕ) : 0 < r⁻¹ ^ k := pow_pos (inv_pos.mpr hr) _
  have hy : ∀ i, 0 < y i := fun i => mul_pos (dot_pos hw hx) (hv i)
  have hsum : (∑ i, y i) ≠ 0 := (sum_pos (fun i _ => hy i) univ_nonempty).ne'
  have hnorm : ContinuousAt normalize_coordinates y := by
    unfold normalize_coordinates
    have hc : Continuous (fun z : ι → ℝ => ∑ i, z i) := by fun_prop
    exact (hc.continuousAt.inv₀ hsum).smul continuousAt_id
  have hrho (j : ι) : ContinuousAt (fun z : ι → ℝ => (A *ᵥ z) j / z j) y := by
    refine ContinuousAt.div ?_ (continuous_apply j).continuousAt (hy j).ne'
    have hc : Continuous (fun z : ι → ℝ => (A *ᵥ z) j) := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact hc.continuousAt
  have hlow : ContinuousAt (lower_ratio A) y := .finset_inf'_apply univ_nonempty fun j _ => hrho j
  have hupp : ContinuousAt (upper_ratio A) y := .finset_sup'_apply univ_nonempty fun j _ => hrho j
  have hA_y : A *ᵥ y = r • y := by simp only [y, Matrix.mulVec_smul, hAv, smul_comm (w ⬝ᵥ x) r]
  obtain ⟨hly, huy⟩ := ratios_eq_of_mul_vec_eq hy hA_y
  have hnorm_eval (k : ℕ) : normalize_coordinates (e k) = normalize_coordinates (A ^ k *ᵥ x) := by
    rw [hscaled, normalize_coordinates_smul (hscale k).ne']
  have hrat_eval (k : ℕ) := ratios_pos_smul A (A ^ k *ᵥ x) (hscale k)
  simp only [← hscaled] at hrat_eval
  refine ⟨?_, ?_, ?_⟩
  · have h := hnorm.tendsto.comp he
    change Tendsto (fun k => normalize_coordinates (e k)) atTop (𝓝 (normalize_coordinates y)) at h
    simpa only [hnorm_eval, y, normalize_coordinates_smul (dot_pos hw hx).ne'] using h
  · have h := hlow.tendsto.comp he
    change Tendsto (fun k => lower_ratio A (e k)) atTop (𝓝 (lower_ratio A y)) at h
    simpa only [(hrat_eval _).1, hly] using h
  · have h := hupp.tendsto.comp he
    change Tendsto (fun k => upper_ratio A (e k)) atTop (𝓝 (upper_ratio A y)) at h
    simpa only [(hrat_eval _).2, huy] using h

/-- A strictly positive row-stochastic matrix converges to the matrix whose
rows equal the given normalized stationary vector. -/
theorem tendsto_positive_stochastic_power {P : Matrix ι ι ℝ} (hP : P ∈ Matrix.rowStochastic ℝ ι)
    (hp : ∀ i j, 0 < P i j) {π : ι → ℝ} (hπP : π ᵥ* P = π)
    (hπsum : ∑ i, π i = 1) :
    Tendsto (fun k : ℕ => P ^ k) atTop (𝓝 (Matrix.of fun _ j => π j)) := by
  have h₁ : P *ᵥ (1 : ι → ℝ) = (1 : ℝ) • (1 : ι → ℝ) := by
    rw [one_smul]
    exact Matrix.one_vecMul_of_mem_rowStochastic hP
  have hpair : π ⬝ᵥ (1 : ι → ℝ) = 1 := by
    simpa only [dotProduct, Pi.one_apply, mul_one] using hπsum
  have h := tendsto_normalized_perron_power hp zero_lt_one (fun i => zero_lt_one) h₁
    (show π ᵥ* P = (1 : ℝ) • π from hπP.trans (one_smul ℝ π).symm) hpair
  have hproj : Matrix.vecMulVec (fun _ : ι => (1 : ℝ)) π = Matrix.of fun (_ : ι) j => π j := by
    ext i j
    exact one_mul (π j)
  simpa only [inv_one, one_pow, one_smul, hproj] using h

end MathLibrary.LinearAlgebra.PerronFrobenius
