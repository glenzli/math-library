import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inner products and orthogonality

Concrete examples in real inner product spaces, and equality in the reverse triangle inequality.
-/

namespace MathLibrary.LinearAlgebra.Orthogonality


open Module Polynomial
open scoped Polynomial

/-- The real coordinate pairing with weight `c` on the second coordinate. -/
noncomputable def weighted_coordinate_form (c : ℝ) : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x.1 * y.1 + c * x.2 * y.2)
    (by intro x y z; simp; ring)
    (by intro a x y; simp; ring)
    (by intro x y z; simp; ring)
    (by intro a x y; simp; ring)

private theorem weighted_coordinate_form_apply (c : ℝ) (x y : ℝ × ℝ) :
    weighted_coordinate_form c x y = x.1 * y.1 + c * x.2 * y.2 := rfl

/-- 同一对向量的两种测量. A positive second weight gives a real inner product. -/
theorem weighted_coordinate_form_is_inner (c : ℝ) (hc : 0 < c) :
    (∀ x y, weighted_coordinate_form c x y = weighted_coordinate_form c y x) ∧
      ∀ x ≠ 0, 0 < weighted_coordinate_form c x x := by
  constructor
  · intro x y
    simp only [weighted_coordinate_form_apply]
    ring
  · intro x hx
    rw [weighted_coordinate_form_apply, show x.1 * x.1 + c * x.2 * x.2 =
      x.1 ^ 2 + c * x.2 ^ 2 by ring]
    by_cases h₁ : x.1 = 0
    · have h₂ : x.2 ≠ 0 := by
        intro h
        exact hx (Prod.ext h₁ h)
      rw [h₁, zero_pow (by decide : 2 ≠ 0), zero_add]
      exact mul_pos hc (sq_pos_of_ne_zero h₂)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (mul_nonneg hc.le (sq_nonneg _))

/-- The two displayed vectors have the same induced length but their pairing depends on `c`. -/
theorem weighted_coordinate_lengths (c : ℝ) :
    let u : ℝ × ℝ := (1, 1)
    let v : ℝ × ℝ := (1, -1)
    √(weighted_coordinate_form c u u) = √(1 + c) ∧
      √(weighted_coordinate_form c v v) = √(1 + c) ∧
      weighted_coordinate_form c u v = 1 - c := by
  intro u v
  simp [weighted_coordinate_form_apply, u, v, sub_eq_add_neg]

/-- 零权重. The pairing becomes degenerate at zero weight, with constant squared error
from the point `(1,0)` to all points on the vertical axis. -/
theorem zero_weight_degeneracy :
    (∀ x y, weighted_coordinate_form 0 x y = weighted_coordinate_form 0 y x) ∧
      (∀ x, 0 ≤ weighted_coordinate_form 0 x x) ∧
      (0, 1) ≠ (0 : ℝ × ℝ) ∧ weighted_coordinate_form 0 (0, 1) (0, 1) = 0 ∧
      ∀ t : ℝ, weighted_coordinate_form 0 ((1, 0) - (0, t)) ((1, 0) - (0, t)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [weighted_coordinate_form_apply, mul_comm]
  · intro x
    simpa [weighted_coordinate_form_apply, pow_two] using sq_nonneg x.1
  · intro h
    exact one_ne_zero (congrArg Prod.snd h)
  · simp [weighted_coordinate_form_apply]
  · intro t
    simp [weighted_coordinate_form_apply]

/-- 开头的最近点. The projection onto the diagonal line is orthogonal to its residual,
and minimizes the squared error uniquely over the full line. -/
theorem weighted_diagonal_projection (c : ℝ) (hc : 0 < c) (t : ℝ) :
    let x : ℝ × ℝ := (1, 0)
    let u : ℝ × ℝ := (1, 1)
    let s := (1 + c)⁻¹
    let p := s • u
    weighted_coordinate_form c (x - p) u = 0 ∧
      weighted_coordinate_form c (x - t • u) (x - t • u) = (1 - t) ^ 2 + c * t ^ 2 ∧
      weighted_coordinate_form c (x - p) (x - p) ≤
        weighted_coordinate_form c (x - t • u) (x - t • u) ∧
      (weighted_coordinate_form c (x - p) (x - p) =
        weighted_coordinate_form c (x - t • u) (x - t • u) ↔ t = s) := by
  intro x u s p
  have hsum : 0 < 1 + c := by positivity
  have orthogonal : weighted_coordinate_form c (x - p) u = 0 := by
    simp [weighted_coordinate_form_apply, x, p, u, s]
    field_simp
    ring
  have expansion (a : ℝ) :
      weighted_coordinate_form c (x - a • u) (x - a • u) = (1 - a) ^ 2 + c * a ^ 2 := by
    simp [weighted_coordinate_form_apply, x, u]
    ring
  have difference : weighted_coordinate_form c (x - t • u) (x - t • u) -
      weighted_coordinate_form c (x - p) (x - p) = (1 + c) * (t - s) ^ 2 := by
    rw [expansion, show p = s • u from rfl, expansion]
    dsimp [s]
    field_simp
    ring
  refine ⟨orthogonal, expansion t, ?_, ?_⟩
  · linarith [mul_nonneg hsum.le (sq_nonneg (t - s))]
  · constructor
    · intro h
      have zero_square : (t - s) ^ 2 = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left hsum.ne'
        rw [← difference, h, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero zero_square)
    · rintro rfl
      rfl

/-- The real pairing with diagonal weights `1, 2` and mixed coefficient `a`. -/
noncomputable def mixed_coordinate_form (a : ℝ) : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ x.1 * y.1 + a * (x.1 * y.2 + x.2 * y.1) + 2 * x.2 * y.2)
    (by intro x y z; simp; ring)
    (by intro c x y; simp; ring)
    (by intro x y z; simp; ring)
    (by intro c x y; simp; ring)

private theorem mixed_coordinate_form_apply (a : ℝ) (x y : ℝ × ℝ) :
    mixed_coordinate_form a x y = x.1 * y.1 + a * (x.1 * y.2 + x.2 * y.1) + 2 * x.2 * y.2 :=
  rfl

private theorem mixed_coordinate_form_square (a : ℝ) (x : ℝ × ℝ) :
    mixed_coordinate_form a x x = (x.1 + a * x.2) ^ 2 + (2 - a ^ 2) * x.2 ^ 2 := by
  rw [mixed_coordinate_form_apply]
  ring

/-- The mixed coefficient form is symmetric for every parameter, and strictly positive
on all nonzero vectors exactly in the open interval of admissible weights. -/
theorem mixed_coordinate_form_is_inner (a : ℝ) :
    (∀ x y, mixed_coordinate_form a x y = mixed_coordinate_form a y x) ∧
      ((∀ x ≠ 0, 0 < mixed_coordinate_form a x x) ↔ |a| < √2) := by
  constructor
  · intro x y
    simp only [mixed_coordinate_form_apply]
    ring
  · rw [← sq_lt_sq₀ (abs_nonneg a) (Real.sqrt_nonneg 2), sq_abs, Real.sq_sqrt (by norm_num)]
    constructor
    · intro h
      have hne : (-a, 1) ≠ (0 : ℝ × ℝ) := fun h ↦ one_ne_zero (congrArg Prod.snd h)
      have hp := h (-a, 1) hne
      rw [mixed_coordinate_form_square] at hp
      simpa using hp
    · intro ha x hx
      rw [mixed_coordinate_form_square]
      by_cases h₂ : x.2 = 0
      · have h₁ : x.1 ≠ 0 := fun h ↦ hx (Prod.ext h h₂)
        simpa [h₂] using sq_pos_of_ne_zero h₁
      · have hcoeff : 0 < 2 - a ^ 2 := sub_pos.mpr ha
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

/-- At either endpoint, the same nonzero vector witnesses the lost positive definiteness. -/
theorem mixed_coordinate_form_endpoint (a : ℝ) (h : |a| = √2) :
    (-a, 1) ≠ (0 : ℝ × ℝ) ∧ mixed_coordinate_form a (-a, 1) (-a, 1) = 0 := by
  have ha := congrArg (fun r : ℝ ↦ r ^ 2) h
  change |a| ^ 2 = (√2 : ℝ) ^ 2 at ha
  rw [sq_abs, Real.sq_sqrt (by norm_num)] at ha
  refine ⟨fun h ↦ one_ne_zero (congrArg Prod.snd h), ?_⟩
  rw [mixed_coordinate_form_square]
  simp [ha]

/-- For mixed coefficient one, the orthogonal complement of the first coordinate line
is generated by `(1,-1)`. -/
theorem mixed_coordinate_form_orthogonal :
    (mixed_coordinate_form 1).orthogonal (Submodule.span ℝ ({(1, 0)} : Set (ℝ × ℝ))) =
      Submodule.span ℝ {(1, -1)} := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hz := hx (1, 0) (Submodule.subset_span (by simp))
    have hs : x.1 + x.2 = 0 := by simpa [LinearMap.BilinForm.isOrtho_def, mixed_coordinate_form_apply] using hz
    refine ⟨x.1, Prod.ext (by simp) ?_⟩
    simp
    linarith
  · rintro ⟨c, rfl⟩ y hy
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨d, rfl⟩
    simp [LinearMap.BilinForm.isOrtho_def, mixed_coordinate_form_apply]

/-- In a real inner product space, equality in the reverse triangle inequality
means that the two vectors are in the same direction, with the zero cases included. -/
theorem abs_norm_sub_norm_eq_norm_sub_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    |‖x‖ - ‖y‖| = ‖x - y‖ ↔ ‖y‖ • x = ‖x‖ • y := by
  rw [← inner_eq_norm_mul_iff_real]
  constructor
  · intro h
    have hs := congrArg (fun r : ℝ ↦ r ^ 2) h
    change |‖x‖ - ‖y‖| ^ 2 = ‖x - y‖ ^ 2 at hs
    rw [sq_abs, norm_sub_sq_real] at hs
    nlinarith
  · intro h
    apply (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, norm_sub_sq_real, h]
    ring

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private theorem inner_pair (a b : Fin 2 → ℝ) :
    inner ℝ (WithLp.toLp 2 a : E₂) (WithLp.toLp 2 b : E₂) = a 0 * b 0 + a 1 * b 1 := by
  change dotProduct b (star a) = _
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private theorem inner_triple (a b : Fin 3 → ℝ) :
    inner ℝ (WithLp.toLp 2 a : E₃) (WithLp.toLp 2 b : E₃) =
      a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  change dotProduct b (star a) = _
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- 只有单位长度还不够. Subtracting the second unit direction brings back a component
in the direction already removed. -/
theorem nonorthogonal_unit_directions :
    let b₁ : E₂ := WithLp.toLp 2 ![1, 0]
    let b₂ : E₂ := (√2 : ℝ)⁻¹ • WithLp.toLp 2 ![1, 1]
    let x : E₂ := WithLp.toLp 2 ![0, 1]
    let r := x - inner ℝ x b₂ • b₂
    ‖b₁‖ = 1 ∧ ‖b₂‖ = 1 ∧ inner ℝ x b₁ = 0 ∧
      r = WithLp.toLp 2 ![-1 / 2, 1 / 2] ∧ inner ℝ r b₁ = -1 / 2 := by
  intro b₁ b₂ x r
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (√2 : ℝ) ≠ 0 := by positivity
  have h₁ : ‖b₁‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    calc
      ‖b₁‖ ^ 2 = inner ℝ b₁ b₁ := (real_inner_self_eq_norm_sq b₁).symm
      _ = 1 ^ 2 := by
        rw [show b₁ = WithLp.toLp 2 ![1, 0] from rfl, inner_pair]
        norm_num
  have h₂ : ‖b₂‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq]
    simp only [b₂, real_inner_smul_left, real_inner_smul_right, inner_pair]
    norm_num
    field_simp
    nlinarith
  have hprojection : inner ℝ x b₂ = (√2 : ℝ)⁻¹ := by
    simp [x, b₂, real_inner_smul_right, inner_pair]
  have hscale : (√2 : ℝ)⁻¹ * (√2 : ℝ)⁻¹ = 1 / 2 := by
    field_simp
    nlinarith
  have hr : r = WithLp.toLp 2 ![-1 / 2, 1 / 2] := by
    dsimp [r]
    rw [hprojection]
    change x - ((√2 : ℝ)⁻¹ • ((√2 : ℝ)⁻¹ • WithLp.toLp 2 ![1, 1])) = _
    rw [smul_smul, hscale]
    ext i
    fin_cases i <;> norm_num [x]
  exact ⟨h₁, h₂, by simp [x, b₁, inner_pair], hr, by rw [hr]; norm_num [b₁, inner_pair]⟩

/-- 平面上的标准正交基. The two displayed normalized vectors are orthonormal and span
the original plane. -/
theorem plane_orthonormal_basis :
    let v : Fin 2 → E₃ := ![WithLp.toLp 2 ![1, 1, 0], WithLp.toLp 2 ![1, 0, 1]]
    let q : Fin 2 → E₃ :=
      ![(√2 : ℝ)⁻¹ • WithLp.toLp 2 ![1, 1, 0], (√6 : ℝ)⁻¹ • WithLp.toLp 2 ![1, -1, 2]]
    Orthonormal ℝ q ∧ Submodule.span ℝ (Set.range q) = Submodule.span ℝ (Set.range v) := by
  intro v q
  have h₂ : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₆ : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have orthonormal : Orthonormal ℝ q := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j
    all_goals
      first
      | change inner ℝ (q 0) (q 0) = 1
      | change inner ℝ (q 0) (q 1) = 0
      | change inner ℝ (q 1) (q 0) = 0
      | change inner ℝ (q 1) (q 1) = 1
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left,
        real_inner_smul_right, inner_triple, Matrix.cons_val_two]
    all_goals norm_num
    all_goals (field_simp; nlinarith)
  have generators_independent : LinearIndependent ℝ v := by
    apply linearIndependent_fin2.mpr
    refine ⟨?_, ?_⟩
    · intro hz
      have h : (1 : ℝ) = 0 := congrArg (fun z : E₃ ↦ z 2) hz
      exact one_ne_zero h
    · intro a h
      have hz : a * 0 = (1 : ℝ) := congrArg (fun z : E₃ ↦ z 1) h
      norm_num at hz
  refine ⟨orthonormal, ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · have hu : (WithLp.toLp 2 ![1, -1, 2] : E₃) = (2 : ℝ) • v 1 - v 0 := by
        ext j
        fin_cases j <;> norm_num [v, Matrix.cons_val_two]
      change (√6 : ℝ)⁻¹ • (WithLp.toLp 2 ![1, -1, 2] : E₃) ∈ _
      rw [hu]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.subset_span ⟨0, rfl⟩))
  · rw [finrank_span_eq_card orthonormal.linearIndependent, finrank_span_eq_card generators_independent]

/-- The prescribed normalized directions for the second concrete Gram–Schmidt calculation,
and the orthogonal decomposition of the specified vector. -/
theorem concrete_gram_schmidt_decomposition :
    let v : Fin 2 → E₃ := ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, 0, 0]]
    let q : Fin 2 → E₃ :=
      ![(√3 : ℝ)⁻¹ • WithLp.toLp 2 ![1, 1, 1], (√6 : ℝ)⁻¹ • WithLp.toLp 2 ![2, -1, -1]]
    let W := Submodule.span ℝ (Set.range v)
    let p : E₃ := WithLp.toLp 2 ![0, 1 / 2, 1 / 2]
    let r : E₃ := WithLp.toLp 2 ![0, 1 / 2, -1 / 2]
    let x : E₃ := WithLp.toLp 2 ![0, 1, 0]
    let v₃ : E₃ := WithLp.toLp 2 ![0, 1, 1]
    (∀ i, InnerProductSpace.gramSchmidtNormed ℝ v i = q i) ∧
      Orthonormal ℝ q ∧ Submodule.span ℝ (Set.range q) = W ∧
      x = p + r ∧ p ∈ W ∧ r ∈ Wᗮ ∧ W.starProjection v₃ = v₃ := by
  intro v q W p r x v₃
  have h₃ : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have first_mem : v 0 ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have second_mem : v 1 ∈ W := Submodule.subset_span ⟨1, rfl⟩
  let raw : E₃ := WithLp.toLp 2 ![2, -1, -1]
  have raw_norm : ‖raw‖ = √6 := by
    rw [norm_eq_sqrt_real_inner, show raw = WithLp.toLp 2 ![2, -1, -1] from rfl, inner_triple]
    norm_num [Matrix.cons_val_two]
  have first_norm : ‖v 0‖ = √3 := by
    rw [norm_eq_sqrt_real_inner, show v 0 = WithLp.toLp 2 ![1, 1, 1] from rfl, inner_triple]
    norm_num [Matrix.cons_val_two]
  have first_step : InnerProductSpace.gramSchmidt ℝ v 0 = v 0 :=
    InnerProductSpace.gramSchmidt_bot ℝ v
  have second_step : InnerProductSpace.gramSchmidt ℝ v 1 = (1 / 3 : ℝ) • raw := by
    have earlier : Finset.Iio (1 : Fin 2) = {0} := by decide
    have hinner : inner ℝ (v 0) (v 1) = 1 := by
      rw [show v 0 = WithLp.toLp 2 ![1, 1, 1] from rfl,
        show v 1 = WithLp.toLp 2 ![1, 0, 0] from rfl, inner_triple]
      norm_num [Matrix.cons_val_two]
    rw [InnerProductSpace.gramSchmidt_def, earlier, Finset.sum_singleton, first_step,
      Submodule.starProjection_singleton, hinner, first_norm, h₃]
    ext i
    fin_cases i <;> norm_num [v, raw, Matrix.cons_val_two]
  have normalized_steps (i : Fin 2) : InnerProductSpace.gramSchmidtNormed ℝ v i = q i := by
    fin_cases i
    · change InnerProductSpace.gramSchmidtNormed ℝ v 0 = q 0
      simp only [InnerProductSpace.gramSchmidtNormed, first_step, first_norm,
        RCLike.ofReal_real_eq_id, id_eq]
      rfl
    · change InnerProductSpace.gramSchmidtNormed ℝ v 1 = (√6 : ℝ)⁻¹ • raw
      simp only [InnerProductSpace.gramSchmidtNormed, second_step, RCLike.ofReal_real_eq_id,
        id_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 3 : ℝ)),
        raw_norm, smul_smul]
      congr 1
      field_simp
  have generators_independent : LinearIndependent ℝ v := by
    apply linearIndependent_fin2.mpr
    refine ⟨?_, ?_⟩
    · intro hz
      have h : (1 : ℝ) = 0 := congrArg (fun z : E₃ ↦ z 0) hz
      exact one_ne_zero h
    · intro a h
      have hz : a * 0 = (1 : ℝ) := congrArg (fun z : E₃ ↦ z 1) h
      norm_num at hz
  have q_eq := funext normalized_steps
  have orthonormal : Orthonormal ℝ q :=
    q_eq ▸ InnerProductSpace.gramSchmidtNormed_orthonormal generators_independent
  have span_eq : Submodule.span ℝ (Set.range q) = W := by
    rw [← q_eq, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
  have v₃_eq : v₃ = v 0 - v 1 := by
    ext i
    fin_cases i <;> norm_num [v₃, v, Matrix.cons_val_two]
  have v₃_mem : v₃ ∈ W := v₃_eq ▸ W.sub_mem first_mem second_mem
  refine ⟨normalized_steps, orthonormal, span_eq, ?_, ?_, ?_,
    Submodule.starProjection_eq_self_iff.mpr v₃_mem⟩
  · ext i
    fin_cases i <;> norm_num [x, p, r, Matrix.cons_val_two]
  · have hp : p = (1 / 2 : ℝ) • v₃ := by
      ext i
      fin_cases i <;> norm_num [p, v₃, Matrix.cons_val_two]
    rw [hp]
    exact W.smul_mem _ v₃_mem
  · apply (Submodule.mem_orthogonal W r).mpr
    intro w hw
    change w ∈ Submodule.span ℝ (Set.range v) at hw
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw with ⟨c, rfl⟩
    rw [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    norm_num [v, r, inner_triple, Matrix.cons_val_two]

/-- The real polynomial pairing obtained by evaluating at zero, one, and two. -/
noncomputable def three_point_form : LinearMap.BilinForm ℝ ℝ[X] :=
  LinearMap.mk₂ ℝ
    (fun p q ↦ p.eval 0 * q.eval 0 + p.eval 1 * q.eval 1 + p.eval 2 * q.eval 2)
    (by intro p q z; simp [eval_add]; ring)
    (by intro c p q; simp [eval_smul]; ring)
    (by intro p q z; simp [eval_add]; ring)
    (by intro c p q; simp [eval_smul]; ring)

private theorem three_point_form_apply (p q : ℝ[X]) :
    three_point_form p q = p.eval 0 * q.eval 0 + p.eval 1 * q.eval 1 + p.eval 2 * q.eval 2 :=
  rfl

private theorem quadratic_eq_zero_of_eval_zero {p : ℝ[X]} (hp : p ∈ degreeLT ℝ 3)
    (h₀ : p.eval 0 = 0) (h₁ : p.eval 1 = 0) (h₂ : p.eval 2 = 0) : p = 0 := by
  let c := degreeLTEquiv ℝ 3 ⟨p, hp⟩
  simp only [eval_eq_sum_degreeLTEquiv hp, Fin.sum_univ_three] at h₀ h₁ h₂
  change c 0 * _ + c 1 * _ + c 2 * _ = 0 at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  have z₀ : c 0 = 0 := by linarith
  have z₁ : c 1 = 0 := by linarith
  have z₂ : c 2 = 0 := by linarith
  apply (degreeLTEquiv_eq_zero_iff_eq_zero hp).1
  change c = 0
  ext i
  fin_cases i <;> assumption

/-- Evaluation at the three distinct points induces an inner product on the actual
degree-at-most-two polynomial subtype. -/
theorem three_point_quadratic_is_inner :
    let B := three_point_form.restrict (degreeLT ℝ 3)
    (∀ x y, B x y = B y x) ∧ ∀ x ≠ 0, 0 < B x x := by
  intro B
  constructor
  · intro x y
    change three_point_form (x : ℝ[X]) (y : ℝ[X]) = three_point_form (y : ℝ[X]) (x : ℝ[X])
    simp only [three_point_form_apply]
    ring
  · intro x hx
    change 0 < three_point_form (x : ℝ[X]) (x : ℝ[X])
    rw [three_point_form_apply]
    by_contra! h
    have h₀ : (x : ℝ[X]).eval 0 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      nlinarith [sq_nonneg ((x : ℝ[X]).eval 1), sq_nonneg ((x : ℝ[X]).eval 2)]
    have h₁ : (x : ℝ[X]).eval 1 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      nlinarith [sq_nonneg ((x : ℝ[X]).eval 0), sq_nonneg ((x : ℝ[X]).eval 2)]
    have h₂ : (x : ℝ[X]).eval 2 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      nlinarith [sq_nonneg ((x : ℝ[X]).eval 0), sq_nonneg ((x : ℝ[X]).eval 1)]
    exact hx (Subtype.ext (quadratic_eq_zero_of_eval_zero x.prop h₀ h₁ h₂))

/-- The orthogonal projection of `X²` onto the span of `1, X` in the three-point
inner product is `2 X - 1/3`, expressed by subspace membership and orthogonal residual. -/
theorem three_point_quadratic_projection :
    let W := Submodule.span ℝ ({1, X} : Set ℝ[X])
    let p : ℝ[X] := C 2 * X - C (1 / 3)
    W ≤ degreeLT ℝ 3 ∧ (X ^ 2 : ℝ[X]) ∈ degreeLT ℝ 3 ∧
      p ∈ W ∧ X ^ 2 - p ∈ three_point_form.orthogonal W := by
  intro W p
  have h₁ : (1 : ℝ[X]) ∈ W := Submodule.subset_span (by simp)
  have hX : (X : ℝ[X]) ∈ W := Submodule.subset_span (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> norm_num [mem_degreeLT]
  · norm_num [mem_degreeLT, degree_X_pow]
  · change C 2 * X - C (1 / 3) ∈ W
    rw [C_mul']
    have constant_mem : C (1 / 3 : ℝ) ∈ W := by
      simpa [smul_eq_C_mul] using W.smul_mem (1 / 3 : ℝ) h₁
    exact W.sub_mem (W.smul_mem _ hX) constant_mem
  · rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro q hq
    change q ∈ Submodule.span ℝ ({1, X} : Set ℝ[X]) at hq
    rcases Submodule.mem_span_pair.mp hq with ⟨a, b, rfl⟩
    simp [LinearMap.BilinForm.isOrtho_def, three_point_form_apply, p]
    ring

/-- On the actual degree-at-most-three subtype, the cubic with roots at the three
evaluation points is a nonzero vector of zero squared length. -/
theorem three_point_cubic_degenerate :
    ∃ p : degreeLT ℝ 4, p ≠ 0 ∧ (three_point_form.restrict (degreeLT ℝ 4)) p p = 0 := by
  let p : ℝ[X] := X * (X - C 1) * (X - C 2)
  have hp : p ∈ degreeLT ℝ 4 := by
    rw [mem_degreeLT]
    change (X * (X - C (1 : ℝ)) * (X - C (2 : ℝ))).degree < 4
    rw [degree_mul, degree_mul, degree_X, degree_X_sub_C, degree_X_sub_C]
    norm_num
  refine ⟨⟨p, hp⟩, ?_, ?_⟩
  · intro h
    have hz : p = 0 := congrArg Subtype.val h
    exact mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) (X_sub_C_ne_zero 2) hz
  · change three_point_form p p = 0
    norm_num [three_point_form_apply, p]

end MathLibrary.LinearAlgebra.Orthogonality
