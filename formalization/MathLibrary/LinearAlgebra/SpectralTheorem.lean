import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rayleigh quotients of real symmetric operators -/

namespace MathLibrary.LinearAlgebra.SpectralTheorem

open Matrix
open scoped BigOperators InnerProductSpace

section Eigenbasis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype ι]

/-- 不变的正交补. The complement of an eigenvector line is invariant, even when that
eigenvalue has other linearly independent eigenvectors. -/
theorem eigenline_orthogonal_restriction [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E)
    (hA : A.IsSymmetric) {u : E} (hu : u ≠ 0) {eigenvalue : ℝ} (he : A u = eigenvalue • u) :
    let W := (ℝ ∙ u)ᗮ
    Module.finrank ℝ W = Module.finrank ℝ E - 1 ∧
      ∃ hW : ∀ x ∈ W, A x ∈ W, (A.restrict hW).IsSymmetric := by
  intro W
  have hW : ∀ x ∈ W, A x ∈ W := by
    intro x hx
    change x ∈ (ℝ ∙ u)ᗮ at hx
    change A x ∈ (ℝ ∙ u)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    rw [← hA u x, he, real_inner_smul_left, hx, mul_zero]
  refine ⟨?_, ⟨hW, hA.restrict_invariant hW⟩⟩
  have hdim := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu] at hdim
  change _ + Module.finrank ℝ W = _ at hdim
  omega

private theorem apply_eq_sum_of_eigenbasis (A : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E)
    (values : ι → ℝ) (he : ∀ i, A (b i) = values i • b i) (x : E) :
    A x = ∑ i, (values i * b.repr x i) • b i := by
  rw [← b.sum_repr x, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hcoord : b.repr (∑ j, b.repr x j • b j) i = b.repr x i := by rw [b.sum_repr]
  rw [hcoord, map_smul, he, smul_smul, mul_comm]

/-- 二次型与端点特征值. The coordinate identities hold for any chosen orthonormal eigenbasis. -/
theorem eigenbasis_quadratic_coordinates (A : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E)
    (values : ι → ℝ) (he : ∀ i, A (b i) = values i • b i) (x : E) :
    ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 ∧
      ⟪x, A x⟫_ℝ = ∑ i, values i * (b.repr x i) ^ 2 := by
  constructor
  · have h := EuclideanSpace.norm_sq_eq (b.repr x)
    simpa only [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs] using h
  · rw [apply_eq_sum_of_eigenbasis A b values he x, inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_right, real_inner_comm (b i) x, ← b.repr_apply_apply]
    ring

private theorem eigenbasis_lower_quadratic (A : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E)
    (values : ι → ℝ) (he : ∀ i, A (b i) = values i • b i) (m : ℝ) (hm : ∀ i, m ≤ values i) (x : E) :
    m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ ∧ (⟪x, A x⟫_ℝ = m * ‖x‖ ^ 2 ↔ A x = m • x) := by
  obtain ⟨hn, hq⟩ := eigenbasis_quadratic_coordinates A b values he x
  have hd : ⟪x, A x⟫_ℝ - m * ‖x‖ ^ 2 = ∑ i, (values i - m) * (b.repr x i) ^ 2 := by
    rw [hn, hq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hnonneg (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ (values i - m) * (b.repr x i) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hm i)) (sq_nonneg _)
  refine ⟨sub_nonneg.mp (hd.symm ▸ Finset.sum_nonneg hnonneg), ?_⟩
  constructor
  · intro hx
    have hzero : ∑ i, (values i - m) * (b.repr x i) ^ 2 = 0 := by rwa [← hd, sub_eq_zero]
    rw [apply_eq_sum_of_eigenbasis A b values he, ← b.sum_repr x, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [b.sum_repr x, smul_smul]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i hi
    rcases mul_eq_zero.mp hz with heigenvalue | hc
    · rw [sub_eq_zero.mp heigenvalue]
    · have hcoord : b.repr x i = 0 := by nlinarith
      simp [hcoord]
  · intro hx
    rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- 二次型与端点特征值. At an extremal eigenvalue, a Rayleigh bound is an equality
precisely on the corresponding eigenspace. Instantiating the bounds with the minimum
and maximum of the finite family gives the two endpoints. -/
theorem eigenbasis_rayleigh_bounds (A : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E)
    (values : ι → ℝ) (he : ∀ i, A (b i) = values i • b i)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ values i) (hhi : ∀ i, values i ≤ hi) {x : E} (hx : x ≠ 0) :
    let r := ⟪x, A x⟫_ℝ / ‖x‖ ^ 2
    lo ≤ r ∧ r ≤ hi ∧ (r = lo ↔ A x = lo • x) ∧ (r = hi ↔ A x = hi • x) := by
  intro r
  have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  obtain ⟨hl, hle⟩ := eigenbasis_lower_quadratic A b values he lo hlo x
  obtain ⟨hu, hue⟩ := eigenbasis_lower_quadratic (-A) b (fun i => -values i)
    (fun i => by simp [he i, neg_smul]) (-hi) (fun i => neg_le_neg (hhi i)) x
  simp only [LinearMap.neg_apply, inner_neg_right, neg_mul, neg_smul, neg_inj] at hu hue
  refine ⟨(le_div_iff₀ hp).mpr hl, (div_le_iff₀ hp).mpr (neg_le_neg_iff.mp hu), ?_, ?_⟩
  · exact (div_eq_iff hp.ne').trans hle
  · exact (div_eq_iff hp.ne').trans hue

end Eigenbasis


section LocalExtrema

open Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Perturbing an eigenvector toward an orthogonal unit eigenvector of larger eigenvalue
strictly increases the quadratic value within every spherical neighborhood. -/
theorem not_local_maximum_of_larger_eigenvalue (T : E →L[ℝ] E)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) {a b : ℝ}
    (htu : T u = a • u) (htv : T v = b • v) (hab : a < b) :
    ¬ IsLocalMaxOn T.reApplyInnerSelf (sphere (0 : E) 1) u := by
  intro hlocal
  let curve (t : ℝ) : E := Real.cos t • u + Real.sin t • v
  have hcurve0 : curve 0 = u := by simp [curve]
  have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hcurveNorm (t : ℝ) : ‖curve t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [curve, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, huv, hvu, huu, hvv]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hcurveSphere (t : ℝ) : curve t ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    calc
      ‖curve t‖ = Real.sqrt (‖curve t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = 1 := by rw [hcurveNorm, Real.sqrt_one]
  have hcont : Continuous curve :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have htend : Tendsto curve (𝓝 (0 : ℝ)) (𝓝[sphere (0 : E) 1] u) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hcurve0 ▸ hcont.continuousAt, Eventually.of_forall hcurveSphere⟩
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), T.reApplyInnerSelf (curve t) ≤ T.reApplyInnerSelf u :=
    htend.eventually hlocal
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  let t := min (ε / 2) (Real.pi / 2)
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htε : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have htπ : t < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hquad : T.reApplyInnerSelf (curve t) =
      a * Real.cos t ^ 2 + b * Real.sin t ^ 2 := by
    change ⟪T (curve t), curve t⟫_ℝ = _
    simp only [curve, map_add, map_smul, htu, htv, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huv, hvu, huu, hvv]
    ring
  have hqa : T.reApplyInnerSelf u = a := by
    change ⟪T u, u⟫_ℝ = a
    rw [htu, real_inner_smul_left, huu, mul_one]
  have hdiff : T.reApplyInnerSelf (curve t) ≤ T.reApplyInnerSelf u := hnear htε
  rw [hquad, hqa] at hdiff
  have hpos : 0 < (b - a) * Real.sin t ^ 2 := mul_pos (sub_pos.mpr hab) (sq_pos_of_pos hs)
  nlinarith [congrArg (fun y : ℝ => a * y) (Real.sin_sq_add_cos_sq t)]

/-- ch07-ex03. A local maximum of the quadratic form of a real self-adjoint operator on
the unit sphere is a global maximum on that sphere. -/
theorem local_maximum_is_global [FiniteDimensional ℝ E] {T : E →L[ℝ] E}
    (hT : IsSelfAdjoint T) {u : E} (hu : ‖u‖ = 1)
    (hlocal : IsLocalMaxOn T.reApplyInnerSelf (sphere (0 : E) 1) u) :
    IsMaxOn T.reApplyInnerSelf (sphere (0 : E) 1) u := by
  letI := FiniteDimensional.complete ℝ E
  have hune : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  letI : Nontrivial E := ⟨⟨u, 0, hune⟩⟩
  have htu : T u = T.reApplyInnerSelf u • u := by
    have he := hT.eq_smul_self_of_isLocalExtrOn
      (x₀ := u) (Or.inr (by simpa only [hu] using hlocal))
    simpa only [ContinuousLinearMap.rayleighQuotient, hu, one_pow, div_one] using he
  let μ := ⨆ x : {x : E // x ≠ 0}, T.rayleighQuotient x
  have hcap : BddAbove (Set.range fun x : {x : E // x ≠ 0} => T.rayleighQuotient x) :=
    ⟨‖T‖, Set.forall_mem_range.mpr fun x => (le_abs_self _).trans (T.rayleighQuotient_le_norm x)⟩
  have hμ : Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) μ :=
    hT.isSymmetric.hasEigenvalue_iSup_of_finiteDimensional
  intro x hx
  by_contra! hbad
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hxne : x ≠ 0 := by intro h; rw [h, norm_zero] at hnx; norm_num at hnx
  have hxμ : T.reApplyInnerSelf x ≤ μ := by
    simpa only [ContinuousLinearMap.rayleighQuotient, hnx, one_pow, div_one] using
      (le_ciSup hcap ⟨x, hxne⟩)
  change ¬ T.reApplyInnerSelf x ≤ T.reApplyInnerSelf u at hbad
  have hlt : T.reApplyInnerSelf u < μ := (lt_of_not_ge hbad).trans_le hxμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hvne : v ≠ 0 := hv.2
  have hev : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    have hvpos := norm_pos_iff.mpr hvne
    simp [w, norm_smul, hvpos.ne']
  have hew : T w = μ • w := by simp only [w, map_smul, hev, smul_smul, mul_comm]
  have hinner : (T.reApplyInnerSelf u - μ) * ⟪u, w⟫_ℝ = 0 := by
    have heq := hT.isSymmetric u w
    change ⟪T u, w⟫_ℝ = ⟪u, T w⟫_ℝ at heq
    have hleft : ⟪T u, w⟫_ℝ = T.reApplyInnerSelf u * ⟪u, w⟫_ℝ := by
      rw [htu, real_inner_smul_left]
    have hright : ⟪u, T w⟫_ℝ = μ * ⟪u, w⟫_ℝ :=
      (congrArg (fun z : E => ⟪u, z⟫_ℝ) hew).trans (real_inner_smul_right u w μ)
    rw [sub_mul, sub_eq_zero]
    exact hleft.symm.trans (heq.trans hright)
  have huw : ⟪u, w⟫_ℝ = 0 :=
    (mul_eq_zero.mp hinner).resolve_left (sub_ne_zero.mpr hlt.ne)
  exact not_local_maximum_of_larger_eigenvalue T hu hw huw htu hew hlt hlocal

end LocalExtrema

section MatrixExamples

/-- ch07-ex04. Passing to the symmetric part preserves the quadratic values and hence
preserves the Rayleigh quotient wherever the coordinate vector is nonzero. -/
theorem quadratic_eq_symmetric_part {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) := by
  have htrans : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htrans]
  simp only [smul_eq_mul]
  ring

private def shiftedQuarterTurn (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, -1; 1, c]

private theorem shifted_quarter_turn_apply (c : ℝ) (x : Fin 2 → ℝ) :
    shiftedQuarterTurn c *ᵥ x = ![c * x 0 - x 1, x 0 + c * x 1] := by
  ext i
  fin_cases i <;> simp [shiftedQuarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- 有最大值，却没有实特征向量. A quarter turn plus a scalar identity has
constant Rayleigh quotient and has no nonzero real eigenvector. -/
theorem shifted_quarter_turn (c : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (shiftedQuarterTurn c *ᵥ x) = c * (x ⬝ᵥ x) ∧
      (x ≠ 0 → ∀ eigenvalue : ℝ, shiftedQuarterTurn c *ᵥ x ≠ eigenvalue • x) := by
  constructor
  · rw [shifted_quarter_turn_apply]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · intro hx eigenvalue h
    have h₀ : c * x 0 - x 1 = eigenvalue * x 0 := by
      simpa [shifted_quarter_turn_apply] using congrFun h (0 : Fin 2)
    have h₁ : x 0 + c * x 1 = eigenvalue * x 1 := by
      simpa [shifted_quarter_turn_apply] using congrFun h (1 : Fin 2)
    have h₀' : ((eigenvalue - c) ^ 2 + 1) * x 0 = 0 := by linear_combination h₁ - (eigenvalue - c) * h₀
    have h₁' : ((eigenvalue - c) ^ 2 + 1) * x 1 = 0 := by linear_combination -h₀ - (eigenvalue - c) * h₁
    have hcoef : (eigenvalue - c) ^ 2 + 1 ≠ 0 := by positivity
    apply hx
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp h₀').resolve_left hcoef
    · exact (mul_eq_zero.mp h₁').resolve_left hcoef


/-- 在单位圆上求最值. The stated orthogonal eigenbasis diagonalizes the matrix;
the upper and lower equality cases are exactly the two antipodal pairs. -/
theorem circle_quadratic_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4; 4, -5]
    let s := Real.sqrt 5
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2 / s, -1 / s; 1 / s, 2 / s]
    Qᵀ * Q = 1 ∧ Qᵀ * A * Q = !![3, 0; 0, -7] ∧
      ∀ x : Fin 2 → ℝ, let q := x ⬝ᵥ (A *ᵥ x)
        let z := Qᵀ *ᵥ x
        q = 3 * (z 0)^2 - 7 * (z 1)^2 ∧
        (x ⬝ᵥ x = 1 → -7 ≤ q ∧ q ≤ 3 ∧
          (q = 3 ↔ x = ![2 / s, 1 / s] ∨ x = -![2 / s, 1 / s]) ∧
          (q = -7 ↔ x = ![-1 / s, 2 / s] ∨ x = -![-1 / s, 2 / s])) := by
  intro A s Q
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hQt : Qᵀ = !![2 / s, 1 / s; -1 / s, 2 / s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hQ : Qᵀ * Q = 1 := by
    rw [hQt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
      field_simp [hs] <;> nlinarith
  have hAQ : A * Q = Q * (!![3, 0; 0, -7] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hQ, by rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQ, one_mul], ?_⟩
  intro x q z
  have hz₀ : z 0 = (2 * x 0 + x 1) / s := by
    dsimp [z]
    rw [hQt]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hz₁ : z 1 = (-x 0 + 2 * x 1) / s := by
    dsimp [z]
    rw [hQt]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hq : q = x 0 ^ 2 + 8 * x 0 * x 1 - 5 * x 1 ^ 2 := by
    simp [q, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨?_, ?_⟩
  · rw [hz₀, hz₁, hq, div_pow, div_pow, hs2]
    ring
  · intro hunit
    have hnorm : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, pow_two] using hunit
    have hhi : 3 - q = 2 * (x 0 - 2 * x 1)^2 := by
      rw [hq]
      linear_combination -3 * hnorm
    have hlo : q + 7 = 2 * (2 * x 0 + x 1)^2 := by
      rw [hq]
      linear_combination -7 * hnorm
    have hpos : (1 / s)^2 = 1 / 5 := by rw [div_pow, hs2]; norm_num
    refine ⟨by nlinarith [sq_nonneg (2 * x 0 + x 1)], by nlinarith [sq_nonneg (x 0 - 2 * x 1)],
      ?_, ?_⟩
    · constructor
      · intro hx
        have hline : x 0 = 2 * x 1 := by
          have hzero : (x 0 - 2 * x 1)^2 = 0 := by nlinarith
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
        have hsigned : (x 1)^2 = (1 / s)^2 := by
          rw [hpos]
          rw [hline] at hnorm
          nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsigned with h | h
        · left
          ext i
          fin_cases i
          · simp [hline, h]
            ring
          · exact h
        · right
          ext i
          fin_cases i
          · simp [hline, h]
            ring
          · exact h
      · rintro (h | h)
        · have hz : x 0 - 2 * x 1 = 0 := by rw [h]; simp; ring
          rw [hz] at hhi
          nlinarith
        · have hz : x 0 - 2 * x 1 = 0 := by rw [h]; simp; ring
          rw [hz] at hhi
          nlinarith
    · constructor
      · intro hx
        have hline : x 1 = -2 * x 0 := by
          have hzero : (2 * x 0 + x 1)^2 = 0 := by nlinarith
          have hz := sq_eq_zero_iff.mp hzero
          linarith
        have hsigned : (x 0)^2 = (1 / s)^2 := by
          rw [hpos]
          rw [hline] at hnorm
          nlinarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsigned with h | h
        · right
          ext i
          fin_cases i <;> simp [hline, h] <;> ring
        · left
          ext i
          fin_cases i <;> simp [hline, h] <;> ring
      · rintro (h | h)
        · have hz : 2 * x 0 + x 1 = 0 := by rw [h]; simp; ring
          rw [hz] at hlo
          nlinarith
        · have hz : 2 * x 0 + x 1 = 0 := by rw [h]; simp; ring
          rw [hz] at hlo
          nlinarith


/-- 能对角化，却不能正交对角化. The two displayed eigenspaces give an invertible
change of basis, and any orthogonal diagonalization would force symmetry. -/
theorem triangular_matrix_diagonalizable :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    IsUnit P ∧ B * P = P * diagonal ![1, 2] ∧
      (∀ x : Fin 2 → ℝ, B *ᵥ x = x ↔ x 1 = 0) ∧
      (∀ x : Fin 2 → ℝ, B *ᵥ x = (2 : ℝ) • x ↔ x 0 = x 1) ∧
      (∀ (r : ℝ) (x : Fin 2 → ℝ), x ≠ 0 → B *ᵥ x = r • x → r = 1 ∨ r = 2) ∧
      ¬ ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        Qᵀ * Q = 1 ∧ Qᵀ * B * Q = diagonal d := by
  intro B P
  have happly (x : Fin 2 → ℝ) : B *ᵥ x = ![x 0 + x 1, 2 * x 1] := by
    ext i
    fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [P, Matrix.det_fin_two_of]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  · intro x
    rw [happly]
    constructor
    · intro h
      have h1 := congrFun h (1 : Fin 2)
      simp at h1
      linarith
    · intro h
      ext i
      fin_cases i <;> simp [h]
  · intro x
    rw [happly]
    constructor
    · intro h
      have h0 := congrFun h (0 : Fin 2)
      simp at h0
      linarith
    · intro h
      ext i
      fin_cases i <;> simp [h, two_mul]
  · intro r x hx h
    rw [happly] at h
    have h0 : x 0 + x 1 = r * x 0 := by
      simpa using congrFun h (0 : Fin 2)
    have h1 : 2 * x 1 = r * x 1 := by simpa using congrFun h (1 : Fin 2)
    by_cases hz : x 1 = 0
    · left
      have hx0 : x 0 ≠ 0 := by
        intro hzero
        apply hx
        ext i
        fin_cases i
        · exact hzero
        · exact hz
      have hprod : (1 : ℝ) * x 0 = r * x 0 := by simpa [hz] using h0
      exact (mul_right_cancel₀ hx0 hprod).symm
    · right
      exact (mul_right_cancel₀ hz h1).symm
  · rintro ⟨Q, d, hQ, hD⟩
    have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    have hB : B = Q * diagonal d * Qᵀ := calc
      B = (Q * Qᵀ) * B * (Q * Qᵀ) := by rw [hQQ, one_mul, mul_one]
      _ = Q * diagonal d * Qᵀ := by rw [← hD]; simp [Matrix.mul_assoc]
    have hsym : Bᵀ = B := by rw [hB]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hsym
    norm_num [B, Matrix.transpose_apply] at hentry

/-- ch07-ex03. The middle standard coordinate is an eigenvector of the indicated diagonal
matrix, with eigenvalue zero, and both signs of quadratic variation occur nearby. -/
theorem middle_eigenvector_is_saddle :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2, 0, -1]
    let T := A.toEuclideanLin.toContinuousLinearMap
    let u := EuclideanSpace.basisFun (Fin 3) ℝ 1
    ‖u‖ = 1 ∧ T u = 0 ∧
      ¬ IsLocalMaxOn T.reApplyInnerSelf (Metric.sphere 0 1) u ∧
      ¬ IsLocalMinOn T.reApplyInnerSelf (Metric.sphere 0 1) u := by
  intro A T u
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hA (i : Fin 3) : T (b i) = (![2, 0, -1] : Fin 3 → ℝ) i • b i := by
    apply WithLp.ofLp_injective
    change A *ᵥ (b i).ofLp = ((![2, 0, -1] : Fin 3 → ℝ) i • b i).ofLp
    simp only [A, b, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Matrix.diagonal_mulVec_single, WithLp.ofLp_smul]
    ext j
    by_cases hji : j = i <;> simp [Pi.single_apply, hji]
  have hu : ‖u‖ = 1 := b.orthonormal.1 1
  have hTu : T u = 0 := by simpa using hA 1
  have hUpper : T (b 0) = (2 : ℝ) • b 0 := by simpa using hA 0
  have hLower : T (b 2) = (-1 : ℝ) • b 2 := by
    simpa [Matrix.cons_val_two] using hA 2
  have h0 : ⟪u, b 0⟫_ℝ = 0 := b.orthonormal.2 (show (1 : Fin 3) ≠ 0 by decide)
  have h2 : ⟪u, b 2⟫_ℝ = 0 := b.orthonormal.2 (show (1 : Fin 3) ≠ 2 by decide)
  refine ⟨hu, hTu, ?_, ?_⟩
  · exact not_local_maximum_of_larger_eigenvalue (a := 0) (b := 2)
      T hu (b.orthonormal.1 0) h0 (by rw [hTu, zero_smul]) hUpper (by norm_num)
  · intro hmin
    apply not_local_maximum_of_larger_eigenvalue (a := 0) (b := 1)
      (-T) hu (b.orthonormal.1 2) h2 (by simp [hTu]) (by simp [hLower]) (by norm_num)
    filter_upwards [hmin] with y hy
    change T.reApplyInnerSelf u ≤ T.reApplyInnerSelf y at hy
    change ⟪(-T) y, y⟫_ℝ ≤ ⟪(-T) u, u⟫_ℝ
    simpa only [ContinuousLinearMap.neg_apply, inner_neg_left, neg_le_neg_iff] using hy

end MatrixExamples

end MathLibrary.LinearAlgebra.SpectralTheorem
