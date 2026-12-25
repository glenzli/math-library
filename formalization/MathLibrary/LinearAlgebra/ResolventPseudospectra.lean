import MathLibrary.LinearAlgebra.LowRankApproximation
import MathLibrary.LinearAlgebra.MatrixSquareRootPerturbation
import MathLibrary.LinearAlgebra.NumericalRange
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonnormal transient growth and resolvent pseudospectra

The models use actual complex matrices with their Euclidean operator norm,
actual matrix exponentials, and the Mathlib resolvent.
-/

open Matrix Module Set Filter Metric NormedSpace
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology
  MathLibrary.LinearAlgebra.MatrixSquareRootPerturbation

namespace MathLibrary.LinearAlgebra.ResolventPseudospectra

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev E := EuclideanSpace ℂ n
private abbrev op := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)

/-- The least singular value, using the last index of the actual descending list. -/
def smallest_singular_value (M : Matrix n n ℂ) : ℝ :=
  M.toEuclideanLin.singularValues (Fintype.card n - 1)

/-- The least singular value on a nonzero Euclidean coordinate space is the
attained minimum image norm of its unit vectors. -/
theorem smallest_singular_value_isLeast [Nonempty n] (M : Matrix n n ℂ) :
    IsLeast {r : ℝ | ∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧ ‖op M x‖ = r}
      (smallest_singular_value M) := by
  let T := M.toEuclideanLin
  let j := Fintype.card n - 1
  have hd : 0 < Fintype.card n := Fintype.card_pos
  have hj : j < finrank ℂ (EuclideanSpace ℂ n) := by
    rw [finrank_euclideanSpace]
    dsimp only [j]
    omega
  obtain ⟨S,hS,hMin⟩ := (LowRankApproximation.singular_value_is_greatest_least_unit_image_length T j hj).1
  have hTop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [hS, finrank_euclideanSpace]
    dsimp only [j]
    omega)
  simpa only [hTop, LowRankApproximation.unit_image_lengths, Submodule.mem_top, true_and] using hMin

theorem smallest_singular_value_nonneg (M : Matrix n n ℂ) : 0 ≤ smallest_singular_value M :=
  M.toEuclideanLin.singularValues_nonneg _

private def unit_scale (x : E (n := n)) : ℂ := (↑(‖x‖⁻¹) : ℂ)

omit [DecidableEq n] in
private theorem norm_unit_scaled {x : E (n := n)} (hx : x ≠ 0) : ‖unit_scale x • x‖ = 1 := by
  rw [norm_smul, unit_scale, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The least singular value gives a homogeneous lower bound on the image norm. -/
theorem smallest_singular_value_mul_le [Nonempty n] (M : Matrix n n ℂ) (x : E (n := n)) :
    smallest_singular_value M * ‖x‖ ≤ ‖op M x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := (smallest_singular_value_isLeast M).2
    ⟨unit_scale x • x, norm_unit_scaled hx, rfl⟩
  change smallest_singular_value M ≤ ‖op M (unit_scale x • x)‖ at h
  rw [map_smul, norm_smul, unit_scale, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (norm_nonneg x)] at h
  apply (le_div_iff₀ (norm_pos_iff.mpr hx)).mp
  simpa only [div_eq_mul_inv, mul_comm] using h

private theorem inverse_right_action {M : Matrix n n ℂ} (hM : IsUnit M) (x : E (n := n)) :
    op M (op M⁻¹ x) = x := by
  have h : op M * op M⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), map_one]
  exact congrArg (fun f : E (n := n) →L[ℂ] E (n := n) => f x) h

private theorem inverse_left_action {M : Matrix n n ℂ} (hM : IsUnit M) (x : E (n := n)) :
    op M⁻¹ (op M x) = x := by
  have h : op M⁻¹ * op M = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), map_one]
  exact congrArg (fun f : E (n := n) →L[ℂ] E (n := n) => f x) h

/-- Invertibility makes the least singular value positive and the norm of the
actual inverse is its reciprocal. -/
theorem norm_inv_eq_one_div_smallest [Nonempty n] {M : Matrix n n ℂ} (hM : IsUnit M) :
    0 < smallest_singular_value M ∧ ‖M⁻¹‖ = 1 / smallest_singular_value M := by
  obtain ⟨x,hx,hMin⟩ := (smallest_singular_value_isLeast M).1
  have hy : op M x ≠ 0 := by
    intro h0
    have h := inverse_left_action hM x
    rw [h0, map_zero] at h
    rw [← h, norm_zero] at hx
    exact zero_ne_one hx
  have hσ : 0 < smallest_singular_value M := hMin ▸ (norm_pos_iff.mpr hy)
  refine ⟨hσ, ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply le_antisymm
  · apply (op M⁻¹).opNorm_le_bound (div_nonneg zero_le_one hσ.le)
    intro y
    have hy := smallest_singular_value_mul_le M (op M⁻¹ y)
    rw [inverse_right_action hM] at hy
    rw [one_div, mul_comm _ ‖y‖, ← div_eq_mul_inv]
    exact (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hy)
  · have h := (op M⁻¹).le_opNorm (op M x)
    rw [inverse_left_action hM, hx, hMin] at h
    exact (div_le_iff₀ hσ).mpr h

/-- The complex spectrum is the set of eigenvalues with a Euclidean unit
eigenvector in finite dimensions. -/
theorem mem_spectrum_iff_unit_eigenvector (A : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ x : E (n := n), ‖x‖ = 1 ∧ op A x = z • x := by
  let φ := Matrix.toLpLinAlgEquiv (R := ℂ) (n := n) 2
  have hSpec : spectrum ℂ A.toEuclideanLin = spectrum ℂ A := AlgEquiv.spectrum_eq φ A
  rw [← hSpec, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    refine ⟨unit_scale x • x, norm_unit_scaled hx.2, ?_⟩
    have hx' : op A x = z • x := hx.apply_eq_smul
    rw [map_smul, hx', smul_comm (unit_scale x) z]
  · rintro ⟨x,hx,h⟩
    have hne : x ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hx
      exact zero_ne_one hx
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.toEuclideanLin z x from
        ⟨Module.End.mem_eigenspace_iff.mpr h, hne⟩)

/-- The actual shifted matrix defining the resolvent equation. -/
def shifted (A : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ := algebraMap ℂ (Matrix n n ℂ) z - A

private theorem shifted_apply (A : Matrix n n ℂ) (z : ℂ) (x : E (n := n)) :
    op (shifted A z) x = z • x - op A x := by
  rw [shifted, map_sub, AlgEquivClass.commutes]
  rfl

private theorem inner_shifted_unit (A : Matrix n n ℂ) (z : ℂ) {x : E (n := n)} (hx : ‖x‖ = 1) :
    ⟪x, op (shifted A z) x⟫_ℂ = z - ⟪x, op A x⟫_ℂ := by
  rw [shifted_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
    RCLike.ofReal_one, one_pow, mul_one]

/-- The standard Mathlib resolvent is the true matrix nonsingular inverse of the shift. -/
private theorem resolvent_eq_nonsing_inv (A : Matrix n n ℂ) (z : ℂ) :
    resolvent A z = (shifted A z)⁻¹ := (Matrix.nonsing_inv_eq_ringInverse _).symm

/-- A positive lower bound on the quadratic residual on the unit sphere bounds
the norm of the actual resolvent. -/
theorem resolvent_norm_le_of_quadratic [Nonempty n] (A : Matrix n n ℂ) (z : ℂ) (hz : z ∉ spectrum ℂ A)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : E (n := n), ‖x‖ = 1 → δ ≤ ‖z - ⟪x, op A x⟫_ℂ‖) :
    ‖resolvent A z‖ ≤ 1/δ := by
  let S := shifted A z
  have hS : IsUnit S := spectrum.notMem_iff.mp hz
  obtain ⟨x,hx,hMin⟩ := (smallest_singular_value_isLeast S).1
  have hC : ‖⟪x, op S x⟫_ℂ‖ ≤ ‖x‖ * ‖op S x‖ := norm_inner_le_norm x (op S x)
  have hInner : ⟪x, op S x⟫_ℂ = z - ⟪x, op A x⟫_ℂ := inner_shifted_unit A z hx
  rw [hx, one_mul, hInner, hMin] at hC
  rw [resolvent_eq_nonsing_inv, (norm_inv_eq_one_div_smallest hS).2]
  exact one_div_le_one_div_of_le hδ ((h x hx).trans hC)

/-- The least spectral perturbation is attained by an actual outer-product matrix
of rank at most one. -/
theorem least_spectral_perturbation [Nonempty n] (A : Matrix n n ℂ) (z : ℂ) :
    IsLeast {r : ℝ | ∃ Δ : Matrix n n ℂ, z ∈ spectrum ℂ (A+Δ) ∧ ‖Δ‖ = r}
      (smallest_singular_value (shifted A z)) ∧
      ∃ Δ : Matrix n n ℂ, Δ.rank ≤ 1 ∧ z ∈ spectrum ℂ (A+Δ) ∧
        ‖Δ‖ = smallest_singular_value (shifted A z) := by
  let S := shifted A z
  obtain ⟨x,hx,hMin⟩ := (smallest_singular_value_isLeast S).1
  let y := op S x
  let Δ := Matrix.vecMulVec (WithLp.ofLp y) (star (WithLp.ofLp x))
  have hΔ : op Δ = InnerProductSpace.rankOne ℂ y x := by
    have h := InnerProductSpace.symm_toEuclideanLin_rankOne y x
    have hLin : Δ.toEuclideanLin = (InnerProductSpace.rankOne ℂ y x).toLinearMap := by
      rw [show Δ = Matrix.toEuclideanLin.symm (InnerProductSpace.rankOne ℂ y x) from h.symm,
        LinearEquiv.apply_symm_apply]
    exact ContinuousLinearMap.ext fun u => DFunLike.congr_fun hLin u
  have hAct : op Δ x = y := by
    rw [hΔ, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, one_smul]
  have hEig : z ∈ spectrum ℂ (A+Δ) := (mem_spectrum_iff_unit_eigenvector _ _).mpr ⟨x,hx,by
    rw [map_add, ContinuousLinearMap.add_apply, hAct]
    change op A x + op (shifted A z) x = _
    rw [shifted_apply, add_sub_cancel]⟩
  have hNorm : ‖Δ‖ = smallest_singular_value S := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, hΔ, InnerProductSpace.norm_rankOne, hx, mul_one]
    exact hMin
  refine ⟨⟨⟨Δ,hEig,hNorm⟩, ?_⟩, ⟨Δ, Matrix.rank_vecMulVec_le _ _, hEig, hNorm⟩⟩
  rintro r ⟨B,hB,rfl⟩
  obtain ⟨w,hw,hEig'⟩ := (mem_spectrum_iff_unit_eigenvector _ _).mp hB
  have hEq : op S w = op B w := by
    change op (shifted A z) w = _
    rw [shifted_apply, ← hEig', map_add, ContinuousLinearMap.add_apply, add_sub_cancel_left]
  have hNorm' := (op B).le_opNorm w
  rw [hw, mul_one, Matrix.l2_opNorm_toEuclideanCLM, ← hEq] at hNorm'
  exact (smallest_singular_value_isLeast S).2 ⟨w,hw,rfl⟩ |>.trans hNorm'

/-- The open `ε`-pseudospectrum defined by the actual smallest singular value. -/
def pseudospectrum (A : Matrix n n ℂ) (ε : ℝ) : Set ℂ :=
  {z | smallest_singular_value (shifted A z) < ε}

/-- The open pseudospectrum agrees with the spectra of perturbations of norm
strictly less than `ε`. -/
theorem mem_pseudospectrum_iff_perturbation [Nonempty n] {A : Matrix n n ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ pseudospectrum A ε ↔ ∃ Δ : Matrix n n ℂ, ‖Δ‖ < ε ∧ z ∈ spectrum ℂ (A+Δ) := by
  have h := least_spectral_perturbation A z
  constructor
  · intro hz
    obtain ⟨Δ,_,hSpec,hNorm⟩ := h.2
    exact ⟨Δ,hNorm.symm ▸ hz,hSpec⟩
  · rintro ⟨Δ,hΔ,hSpec⟩
    exact (h.1.2 ⟨Δ,hSpec,rfl⟩).trans_lt hΔ

/-- Every eigenvalue belongs to every positive open pseudospectrum. -/
theorem spectrum_subset_pseudospectrum [Nonempty n] (A : Matrix n n ℂ) {ε : ℝ} (hε : 0 < ε) :
    spectrum ℂ A ⊆ pseudospectrum A ε := fun _ h =>
  mem_pseudospectrum_iff_perturbation.mpr ⟨0, by simpa, by simpa only [add_zero] using h⟩

/-- Outside the spectrum, the open pseudospectrum is the strict reciprocal
resolvent norm test. -/
theorem mem_pseudospectrum_iff_resolvent [Nonempty n] {A : Matrix n n ℂ} {ε : ℝ} (hε : 0 < ε)
    {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    z ∈ pseudospectrum A ε ↔ 1/ε < ‖resolvent A z‖ := by
  have h := norm_inv_eq_one_div_smallest (M := shifted A z) (spectrum.notMem_iff.mp hz)
  change smallest_singular_value (shifted A z) < ε ↔ _
  rw [resolvent_eq_nonsing_inv, h.2, one_div_lt_one_div hε h.1]

private theorem spectrum_subset_numerical_range (A : Matrix n n ℂ) :
    spectrum ℂ A ⊆ NumericalRange.numerical_range (op A) := by
  let φ := Matrix.toLpLinAlgEquiv (R := ℂ) (n := n) 2
  have hSpec : spectrum ℂ A.toEuclideanLin = spectrum ℂ A := AlgEquiv.spectrum_eq φ A
  rw [← hSpec]
  exact (subset_convexHull ℝ _).trans (NumericalRange.convexHull_spectrum_subset_numerical_range (op A))

/-- Outside the numerical range, the actual resolvent is bounded by the
reciprocal distance to that set. -/
theorem resolvent_norm_le_inv_numerical_range_distance [Nonempty n] (A : Matrix n n ℂ) (z : ℂ)
    (hz : z ∉ NumericalRange.numerical_range (op A)) :
    ‖resolvent A z‖ ≤ 1 / infDist z (NumericalRange.numerical_range (op A)) := by
  let W := NumericalRange.numerical_range (op A)
  have hW : W.Nonempty := NumericalRange.numerical_range_nonempty (op A)
  have hWc : IsClosed W := (NumericalRange.numerical_range_isCompact (op A)).isClosed
  have hpos := (hWc.notMem_iff_infDist_pos hW).mp hz
  apply resolvent_norm_le_of_quadratic A z (fun h => hz (spectrum_subset_numerical_range A h)) hpos
  intro x hx
  have hxW : ⟪x,op A x⟫_ℂ ∈ W := ⟨x,hx,rfl⟩
  simpa only [dist_eq_norm] using infDist_le_dist_of_mem (x := z) hxW

/-- The open pseudospectrum lies inside the corresponding open neighborhood of
the numerical range, including at spectral points. -/
theorem pseudospectrum_subset_numerical_range_thickening [Nonempty n] (A : Matrix n n ℂ) (ε : ℝ) :
    pseudospectrum A ε ⊆ thickening ε (NumericalRange.numerical_range (op A)) := by
  intro z hz
  obtain ⟨x,hx,hMin⟩ := (smallest_singular_value_isLeast (shifted A z)).1
  refine mem_thickening_iff.mpr ⟨⟪x,op A x⟫_ℂ,⟨x,hx,rfl⟩,?_⟩
  have hC : ‖⟪x, op (shifted A z) x⟫_ℂ‖ ≤ ‖x‖ * ‖op (shifted A z) x‖ := norm_inner_le_norm x _
  rw [dist_eq_norm, ← inner_shifted_unit A z hx]
  rw [hx, one_mul, hMin] at hC
  exact hC.trans_lt hz

/-- The strict pseudospectrum is topologically open, including at eigenvalues. -/
theorem pseudospectrum_isOpen [Nonempty n] (A : Matrix n n ℂ) (ε : ℝ) :
    IsOpen (pseudospectrum A ε) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨x,hx,hMin⟩ := (smallest_singular_value_isLeast (shifted A z)).1
  let g (w : ℂ) := ‖w • x - op A x‖
  have hc : Continuous g := ((continuous_id.smul continuous_const).sub continuous_const).norm
  have hgz : g z < ε := by
    change ‖z • x - op A x‖ < ε
    rw [← shifted_apply,hMin]
    exact hz
  have hPreimage : g ⁻¹' Iio ε ∈ 𝓝 z := hc.continuousAt (Iio_mem_nhds hgz)
  apply mem_of_superset hPreimage
  intro w hw
  have hLeast := (smallest_singular_value_isLeast (shifted A w)).2 ⟨x,hx,rfl⟩
  change smallest_singular_value (shifted A w) ≤ ‖op (shifted A w) x‖ at hLeast
  rw [shifted_apply] at hLeast
  exact hLeast.trans_lt hw

omit [Fintype n] [DecidableEq n] in
private theorem real_smul_matrix (r : ℝ) (A : Matrix n n ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j
  exact Complex.real_smul

/-- The Euclidean logarithmic norm is the support value of the numerical range
in the positive real direction. -/
def logarithmic_norm (A : Matrix n n ℂ) : ℝ :=
  NumericalRange.support_value (op A) 1

/-- The real maximum in the definition is attained by a Euclidean unit vector. -/
theorem logarithmic_norm_isGreatest [Nonempty n] (A : Matrix n n ℂ) :
    IsGreatest {r : ℝ | ∃ x : E (n := n), ‖x‖ = 1 ∧ (⟪x, op A x⟫_ℂ).re = r} (logarithmic_norm A) := by
  have hSet : (fun z : ℂ => (star (1 : ℂ)*z).re) '' NumericalRange.numerical_range (op A) =
      {r : ℝ | ∃ x : E (n := n), ‖x‖ = 1 ∧ (⟪x, op A x⟫_ℂ).re = r} := by
    ext r
    constructor
    · rintro ⟨z,⟨x,hx,rfl⟩,hr⟩
      exact ⟨x,hx,by simpa only [star_one,one_mul] using hr⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,by simp only [star_one,one_mul]⟩
  rw [← hSet]
  exact NumericalRange.isGreatest_support_value (op A) 1

private abbrev hermitianPart (A : Matrix n n ℂ) : Matrix n n ℂ := selfAdjointPart ℝ A

omit [Fintype n] [DecidableEq n] in
private theorem hermitian_part_self_adjoint (A : Matrix n n ℂ) : IsSelfAdjoint (hermitianPart A) :=
  (selfAdjointPart ℝ A).property

omit [Fintype n] [DecidableEq n] in
private theorem hermitian_part_formula (A : Matrix n n ℂ) :
    hermitianPart A = (1/2 : ℂ) • (A + star A) := by
  rw [show hermitianPart A = (selfAdjointPart ℝ A : Matrix n n ℂ) from rfl,
    selfAdjointPart_apply_coe, invOf_eq_inv]
  simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat, one_div] using
    real_smul_matrix ((2 : ℝ)⁻¹) (A + star A)

/-- The Euclidean logarithmic norm is the largest real eigenvalue of the
actual Hermitian part. -/
theorem logarithmic_norm_isGreatest_hermitian_spectrum [Nonempty n] (A : Matrix n n ℂ) :
    IsGreatest (spectrum ℝ (selfAdjointPart ℝ A : Matrix n n ℂ)) (logarithmic_norm A) := by
  let H := hermitianPart A
  have hOp : op H = NumericalRange.support_operator (op A) 1 := by
    change op (hermitianPart A) = _
    simp only [hermitian_part_formula, map_smul, map_add, map_star, NumericalRange.support_operator,
      star_one, one_smul, ContinuousLinearMap.star_eq_adjoint]
  let φ := Matrix.toLpLinAlgEquiv (R := ℂ) (n := n) 2
  have hSpec : spectrum ℂ H.toEuclideanLin = spectrum ℂ H := AlgEquiv.spectrum_eq φ H
  have hSet : {r : ℝ | Module.End.HasEigenvalue
      (NumericalRange.support_operator (op A) 1 : E (n := n) →ₗ[ℂ] E (n := n)) (r : ℂ)} = spectrum ℝ H := by
    ext r
    rw [Set.mem_setOf_eq, ← hOp, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Module.End.hasEigenvalue_iff_mem_spectrum, hSpec]
    simpa only [RCLike.algebraMap_eq_ofReal] using
      (spectrum.algebraMap_mem_iff (R := ℝ) (a := H) (r := r) ℂ)
  have h := (NumericalRange.support_value_eq_greatest_eigenvalue_and_face (op A) 1).1
  rw [hSet] at h
  exact h

private theorem logarithmic_norm_quadratic_le [Nonempty n] (A : Matrix n n ℂ) (x : E (n := n)) :
    (⟪x,op A x⟫_ℂ).re ≤ logarithmic_norm A * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  let r : ℝ := ‖x‖⁻¹
  let u : E (n := n) := (r : ℂ) • x
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    dsimp only [u, r]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_cancel₀ hR.ne']
  have h := (logarithmic_norm_isGreatest A).2 ⟨u,hu,rfl⟩
  change (⟪u,op A u⟫_ℂ).re ≤ _ at h
  dsimp only [u, r] at h
  have hConj : (starRingEnd ℂ) (↑‖x‖⁻¹) = (↑‖x‖⁻¹ : ℂ) := Complex.conj_ofReal _
  rw [map_smul, inner_smul_left, inner_smul_right, hConj, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two, inv_pow,
    ← div_eq_inv_mul, div_le_iff₀ (pow_pos hR 2)] at h
  exact h

/-- The evolution by the actual real-time matrix exponential. -/
def evolve (A : Matrix n n ℂ) (t : ℝ) (x : E (n := n)) : E (n := n) := op (exp (t • A)) x

private theorem evolve_zero (A : Matrix n n ℂ) (x : E (n := n)) : evolve A 0 x = x := by
  have hZero : (0 : ℝ) • A = 0 := zero_smul ℝ A
  rw [evolve, hZero, exp_zero, map_one]
  rfl

private theorem evolve_deriv (A : Matrix n n ℂ) (x : E (n := n)) (t : ℝ) :
    HasDerivAt (fun s => evolve A s x) (op A (evolve A t x)) t := by
  let mapLin : Matrix n n ℂ →ₗ[ℂ] (E (n := n) →L[ℂ] E (n := n)) :=
    (op (n := n)).toAlgEquiv.toLinearEquiv.toLinearMap
  let ev := (ContinuousLinearMap.apply ℂ (E (n := n)) x).comp mapLin.toContinuousLinearMap
  have hC : HasDerivAt (fun s : ℂ => op (exp (s • A)) x)
      (op (A * exp ((t : ℂ) • A)) x) (t : ℂ) :=
    ev.hasFDerivAt.comp_hasDerivAt (t : ℂ) (hasDerivAt_exp_smul_const' A (t : ℂ))
  have hR := hC.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im,
    one_smul, zero_smul, smul_zero, add_zero, ← real_smul_matrix, map_mul,
    ContinuousLinearMap.mul_apply, evolve] using hR

private theorem evolve_norm_sq_deriv (A : Matrix n n ℂ) (x : E (n := n)) (t : ℝ) :
    HasDerivAt (fun s => ‖evolve A s x‖^2)
      (2 * (⟪evolve A t x,op A (evolve A t x)⟫_ℂ).re) t := by
  letI := InnerProductSpace.rclikeToReal ℂ (E (n := n))
  exact (evolve_deriv A x t).norm_sq

/-- Every actual matrix exponential obeys the Euclidean logarithmic norm bound. -/
theorem transient_norm_le [Nonempty n] (A : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A)‖ ≤ Real.exp (t * logarithmic_norm A) := by
  let μ := logarithmic_norm A
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply (op (exp (t • A))).opNorm_le_bound (Real.exp_pos _).le
  intro x
  let f (s : ℝ) := ‖evolve A s x‖^2
  let g (s : ℝ) := Real.exp (-2*μ*s) * f s
  have hG (s : ℝ) : HasDerivAt g (Real.exp (-2*μ*s) *
      (2*(⟪evolve A s x,op A (evolve A s x)⟫_ℂ).re - 2*μ*f s)) s := by
    have hE := (((hasDerivAt_id s).const_mul (-2*μ)).exp)
    convert hE.mul (evolve_norm_sq_deriv A x s) using 1
    simp [f]
    ring
  have hAnti : Antitone g := antitone_of_deriv_nonpos
    (fun s => (hG s).differentiableAt) (fun s => by
      rw [(hG s).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      rw [sub_nonpos]
      linarith [logarithmic_norm_quadratic_le A (evolve A s x)])
  have hMon : Real.exp (-2*μ*t) * f t ≤ ‖x‖^2 := by
    simpa only [g, f, mul_zero, Real.exp_zero, one_mul, evolve_zero] using hAnti ht
  have hF : f t ≤ Real.exp (2*μ*t) * ‖x‖^2 := calc
    f t = Real.exp (2*μ*t) * (Real.exp (-2*μ*t) * f t) := by
      rw [← mul_assoc, ← Real.exp_add, show 2*μ*t + -2*μ*t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMon (Real.exp_pos _).le
  change ‖evolve A t x‖ ≤ Real.exp (t*μ)*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow, pow_two (Real.exp (t*μ)), ← Real.exp_add, show t*μ+t*μ = 2*μ*t by ring]
  exact hF

/-- A maximizing Euclidean unit vector has the stated sharp initial rate for its
own actual evolving norm. -/
theorem transient_initial_vector [Nonempty n] (A : Matrix n n ℂ) :
    ∃ x : E (n := n), ‖x‖ = 1 ∧
      HasDerivAt (fun t => ‖evolve A t x‖) (logarithmic_norm A) 0 := by
  obtain ⟨x,hx,hxA⟩ := (logarithmic_norm_isGreatest A).1
  have hSq := evolve_norm_sq_deriv A x 0
  rw [evolve_zero, hxA] at hSq
  have hNonzero : ‖evolve A 0 x‖^2 ≠ 0 := by rw [evolve_zero,hx,one_pow]; exact one_ne_zero
  have h := hSq.sqrt hNonzero
  refine ⟨x,hx,?_⟩
  convert h using 1
  · funext t
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · rw [evolve_zero,hx,one_pow,Real.sqrt_one]
    ring

/-- The operator-norm transient has the exact right initial logarithmic rate. -/
theorem transient_right_initial_rate [Nonempty n] (A : Matrix n n ℂ) :
    Tendsto (fun t : ℝ => (‖exp (t • A)‖ - 1) / t) (𝓝[>] 0) (𝓝 (logarithmic_norm A)) := by
  let μ := logarithmic_norm A
  obtain ⟨x,hx,hd⟩ := transient_initial_vector A
  have hLower : Tendsto (fun t : ℝ => (‖evolve A t x‖-1)/t) (𝓝[>] 0) (𝓝 μ) := by
    simpa only [zero_add, evolve_zero, hx, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hd.tendsto_slope_zero_right
  have hExp : HasDerivAt (fun t : ℝ => Real.exp (t*μ)) μ 0 := by
    simpa only [id_eq, zero_mul, Real.exp_zero, one_mul] using ((hasDerivAt_id 0).mul_const μ).exp
  have hUpper : Tendsto (fun t : ℝ => (Real.exp (t*μ)-1)/t) (𝓝[>] 0) (𝓝 μ) := by
    simpa only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hExp.tendsto_slope_zero_right
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply div_le_div_of_nonneg_right (sub_le_sub_right ?_ 1) (le_of_lt ht)
    simpa only [hx, mul_one, evolve, Matrix.l2_opNorm_toEuclideanCLM] using
      (op (exp (t • A))).le_opNorm x
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_le_div_of_nonneg_right (sub_le_sub_right (transient_norm_le A (le_of_lt ht)) 1) (le_of_lt ht)

/-- A nonpositive logarithmic norm makes the length of each actual trajectory
nonincreasing. -/
theorem transient_nonincreasing [Nonempty n] (A : Matrix n n ℂ) (hμ : logarithmic_norm A ≤ 0)
    (x : E (n := n)) : Antitone fun t : ℝ => ‖evolve A t x‖ := by
  intro t s hts
  let u := s-t
  have hu : 0 ≤ u := sub_nonneg.mpr hts
  have hComm : Commute (u • A) (t • A) := by
    rw [real_smul_matrix u,real_smul_matrix t]
    exact ((Commute.refl A).smul_left (u : ℂ)).smul_right (t : ℂ)
  have hE : evolve A s x = evolve A u (evolve A t x) := by
    have hS : s • A = u • A + t • A := calc
      _ = (u+t) • A := congrArg (fun r : ℝ => r • A) (sub_add_cancel _ _).symm
      _ = _ := add_smul u t A
    rw [evolve,hS,Matrix.exp_add_of_commute _ _ hComm,map_mul,ContinuousLinearMap.mul_apply]
    rfl
  have hs := (op (exp (u • A))).le_opNorm (evolve A t x)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hs
  have hNorm : ‖exp (u • A)‖ ≤ 1 := (transient_norm_le A hu).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hu hμ))
  change ‖evolve A s x‖ ≤ ‖evolve A t x‖
  rw [hE]
  exact hs.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

section Jordan

/-- The actual nonzero nilpotent off-diagonal Jordan matrix. -/
def jordan_nilpotent : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]

/-- The spectrally stable Jordan family, with real shear parameter. -/
def jordan_block (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := -1 + (κ : ℂ) • jordan_nilpotent

private def shear (w : ℂ) (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![w, (q : ℂ); 0, w]

private theorem shifted_jordan_block (κ : ℝ) (z : ℂ) :
    shifted (jordan_block κ) z = shear (z+1) (-κ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shifted, Algebra.algebraMap_eq_smul_one, jordan_block, jordan_nilpotent, shear,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]

private theorem shear_det (w : ℂ) (q : ℝ) : (shear w q).det = w^2 := by
  rw [shear, Matrix.det_fin_two_of]
  ring

/-- This actual family has the sole eigenvalue `-1`, for every real shear. -/
theorem jordan_spectrum (κ : ℝ) : spectrum ℂ (jordan_block κ) = {-1} := by
  ext z
  rw [spectrum.mem_iff]
  change ¬IsUnit (shifted (jordan_block κ) z) ↔ z ∈ ({-1} : Set ℂ)
  rw [shifted_jordan_block, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    shear_det, sq_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩

private theorem jordan_nilpotent_sq : jordan_nilpotent^2 = 0 := by
  rw [pow_two,jordan_nilpotent,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem exp_square_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M^2 = 0) :
    exp M = 1 + M := by
  rw [exp_eq_tsum ℂ]
  change (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • M ^ k) = _
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hk' : 2 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    have hz : M^k = 0 := by rw [← Nat.add_sub_of_le hk',pow_add,hM,zero_mul]
    rw [hz]
    exact smul_zero ((k.factorial : ℂ)⁻¹)

/-- The exact matrix exponential of the stable Jordan family. -/
theorem jordan_exp (κ t : ℝ) :
    exp (t • jordan_block κ) = Real.exp (-t) • (1 + ((κ*t : ℝ) : ℂ) • jordan_nilpotent) := by
  let N := ((κ*t : ℝ) : ℂ) • jordan_nilpotent
  have hN : N^2 = 0 := by
    dsimp only [N]
    rw [smul_pow, jordan_nilpotent_sq, smul_zero]
  have hSplit : t • jordan_block κ = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (-t) + N := by
    rw [real_smul_matrix t, jordan_block, smul_add, smul_neg, smul_smul, Algebra.algebraMap_eq_smul_one,
      real_smul_matrix (-t), Complex.ofReal_neg, neg_smul]
    dsimp only [N]
    rw [Complex.ofReal_mul, mul_comm (t : ℂ) (κ : ℂ)]
  let R := (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (-t)
  have hR : R = Matrix.diagonal (fun _ : Fin 2 => (↑(-t) : ℂ)) := by
    dsimp only [R]
    rw [Algebra.algebraMap_eq_smul_one, real_smul_matrix, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr
    funext i
    exact mul_one _
  have hExpR : exp R = Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hR, Matrix.exp_diagonal, real_smul_matrix, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_one, Real.exp_eq_exp_ℝ, NormedSpace.ofReal_exp_ℝ_ℝ,
      Pi.exp_def]
  have h : exp (R+N) = exp R * exp N := Matrix.exp_add_of_commute R N (Algebra.commutes (-t) N)
  rw [hSplit, h, hExpR, exp_square_zero hN, smul_mul_assoc, one_mul]

private def shear_hi (q r : ℝ) : ℝ := (Real.sqrt (q^2+4*r^2)+q)/2
private def shear_lo (q r : ℝ) : ℝ := (Real.sqrt (q^2+4*r^2)-q)/2

private theorem shear_value_facts {q r : ℝ} (hq : 0 ≤ q) :
    0 ≤ shear_lo q r ∧ shear_lo q r ≤ shear_hi q r ∧
      shear_lo q r * shear_hi q r = r^2 ∧ shear_lo q r ^ 2 + shear_hi q r ^ 2 = q^2+2*r^2 := by
  let s := Real.sqrt (q^2+4*r^2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s^2 = q^2+4*r^2 := Real.sq_sqrt (by positivity)
  have hqs : q ≤ s := (sq_le_sq₀ hq hs).mp (by rw [hsSq]; nlinarith)
  change 0 ≤ (s-q)/2 ∧ (s-q)/2 ≤ (s+q)/2 ∧ _
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · change (s-q)/2*((s+q)/2) = r^2
    nlinarith
  · change ((s-q)/2)^2+((s+q)/2)^2 = q^2+2*r^2
    nlinarith

private theorem shear_gram_trace (w : ℂ) (q : ℝ) :
    ((shear w q)ᴴ * shear w q).trace = (↑(q^2+2*‖w‖^2 : ℝ) : ℂ) := by
  have hAdj : (shear w q)ᴴ = !![(starRingEnd ℂ) w,0;(q:ℂ),(starRingEnd ℂ) w] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear,Matrix.conjTranspose_apply,Complex.conj_ofReal]
  rw [hAdj, shear, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  have hw : (starRingEnd ℂ) w*w = (↑(‖w‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  simp only [zero_mul,add_zero,hw]
  push_cast
  ring

private theorem shear_gram_det (w : ℂ) (q : ℝ) :
    ((shear w q)ᴴ * shear w q).det = (↑(‖w‖^4) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, shear_det, star_pow, ← mul_pow,
    mul_comm (star w) w, Complex.star_def, Complex.mul_conj']
  push_cast
  ring

private theorem shear_gram_spectrum (w : ℂ) (q : ℝ) :
    spectrum ℝ ((shear w q)ᴴ * shear w q) =
      {shear_lo |q| ‖w‖ ^ 2, shear_hi |q| ‖w‖ ^ 2} := by
  let G := (shear w q)ᴴ * shear w q
  let a := shear_lo |q| ‖w‖
  let b := shear_hi |q| ‖w‖
  have hFacts := shear_value_facts (r := ‖w‖) (abs_nonneg q)
  have hProd : a^2*b^2 = ‖w‖^4 := by
    rw [← mul_pow, hFacts.2.2.1]
    ring
  have hSum : a^2+b^2 = q^2+2*‖w‖^2 := by
    simpa only [sq_abs] using hFacts.2.2.2
  have hFactored (z : ℂ) : G.charpoly.eval z = (z-↑(a^2))*(z-↑(b^2)) := by
    rw [Matrix.charpoly_fin_two]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rw [show G.trace = (↑(q^2+2*‖w‖^2 : ℝ) : ℂ) from shear_gram_trace w q,
      show G.det = (↑(‖w‖^4) : ℂ) from shear_gram_det w q, ← hProd, ← hSum]
    push_cast
    ring
  ext r
  change r ∈ spectrum ℝ G ↔ r ∈ ({a^2,b^2} : Set ℝ)
  rw [← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot.def, hFactored, mul_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero, RCLike.algebraMap_eq_ofReal]
  constructor
  · rintro (h | h)
    · apply Or.inl
      simpa only [Complex.ofReal_re] using congrArg Complex.re h
    · apply Or.inr
      simpa only [Complex.ofReal_re] using congrArg Complex.re h
  · rintro (h | h)
    · exact Or.inl (congrArg (fun s : ℝ => (s : ℂ)) h)
    · exact Or.inr (congrArg (fun s : ℝ => (s : ℂ)) h)

private theorem gram_quadratic {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    (x : EuclideanSpace ℂ m) : (⟪x, op (Mᴴ*M) x⟫_ℂ).re = ‖op M x‖^2 := by
  rw [← star_eq_conjTranspose, map_mul, map_star, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (op M x)).symm

private theorem mem_neg_spectrum_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (r : ℝ) :
    r ∈ spectrum ℝ (-M) ↔ -r ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have h : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r - (-M) =
      -(algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (-r) - M) := by
    rw [map_neg]
    abel
  rw [h]
  constructor
  · intro hn hu
    exact hn hu.neg
  · intro hn hu
    exact hn ((congrArg IsUnit (neg_neg _)).mp hu.neg)

private theorem log_norm_of_greatest_spectrum {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsSelfAdjoint M)
    {r : ℝ} (hr : IsGreatest (spectrum ℝ M) r) : logarithmic_norm M = r := by
  have h := logarithmic_norm_isGreatest_hermitian_spectrum M
  rw [hM.coe_selfAdjointPart_apply ℝ] at h
  exact h.unique hr

private theorem shear_gains (w : ℂ) (q : ℝ) :
    smallest_singular_value (shear w q) = shear_lo |q| ‖w‖ ∧
      ‖shear w q‖ = shear_hi |q| ‖w‖ := by
  let A := shear w q
  let G := Aᴴ*A
  let a := shear_lo |q| ‖w‖
  let b := shear_hi |q| ‖w‖
  have hFacts := shear_value_facts (r := ‖w‖) (abs_nonneg q)
  have ha : 0 ≤ a := hFacts.1
  have hab : a ≤ b := hFacts.2.1
  have hb : 0 ≤ b := ha.trans hab
  have hGSet : spectrum ℝ G = {a^2,b^2} := shear_gram_spectrum w q
  have hGsa : IsSelfAdjoint G := IsSelfAdjoint.star_mul_self A
  have hup : logarithmic_norm G = b^2 := by
    apply log_norm_of_greatest_spectrum hGsa
    rw [hGSet]
    refine ⟨by simp,?_⟩
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact (sq_le_sq₀ ha hb).mpr hab
    · exact le_rfl
  have hlo : logarithmic_norm (-G) = -(a^2) := by
    apply log_norm_of_greatest_spectrum hGsa.neg
    refine ⟨(mem_neg_spectrum_iff _).mpr ?_,?_⟩
    · rw [neg_neg,hGSet]
      simp
    · intro r hr
      have hr' := (mem_neg_spectrum_iff r).mp hr
      rw [hGSet] at hr'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr'
      rcases hr' with h | h
      · linarith
      · linarith [(sq_le_sq₀ ha hb).mpr hab]
  have hUp (x : E (n := Fin 2)) : ‖op A x‖ ≤ b * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
    have h := logarithmic_norm_quadratic_le G x
    rw [hup,gram_quadratic] at h
    rwa [mul_pow]
  have hLo (x : E (n := Fin 2)) : a * ‖x‖ ≤ ‖op A x‖ := by
    apply (sq_le_sq₀ (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _)).mp
    have h := logarithmic_norm_quadratic_le (-G) x
    rw [hlo,map_neg,ContinuousLinearMap.neg_apply,inner_neg_right,Complex.neg_re,gram_quadratic] at h
    rw [mul_pow]
    linarith
  have hAt (c : ℝ) (hc : 0 ≤ c) (hmem : c^2 ∈ spectrum ℝ G) :
      ∃ x : E (n := Fin 2), ‖x‖ = 1 ∧ ‖op A x‖ = c := by
    have hSpec : (↑(c^2) : ℂ) ∈ spectrum ℂ G := by
      simpa only [RCLike.algebraMap_eq_ofReal] using (spectrum.algebraMap_mem_iff ℂ).mpr hmem
    obtain ⟨x,hx,hEig⟩ := (mem_spectrum_iff_unit_eigenvector G (↑(c^2) : ℂ)).mp hSpec
    refine ⟨x,hx,(sq_eq_sq₀ (norm_nonneg _) hc).mp ?_⟩
    rw [← gram_quadratic, hEig, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one,one_pow,mul_one,Complex.ofReal_re]
  obtain ⟨x,hx,hAx⟩ := hAt a ha (by rw [hGSet]; simp)
  obtain ⟨y,hy,hAy⟩ := hAt b hb (by rw [hGSet]; simp)
  have hMin := smallest_singular_value_isLeast A
  refine ⟨le_antisymm (hMin.2 ⟨x,hx,hAx⟩) ?_,?_⟩
  · obtain ⟨v,hv,hMv⟩ := hMin.1
    simpa only [hv,mul_one,hMv] using hLo v
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine le_antisymm ((op A).opNorm_le_bound hb hUp) ?_
    simpa only [hy,mul_one,hAy] using (op A).le_opNorm y

/-- The actual Euclidean operator norm of the stable Jordan exponential. -/
theorem jordan_exp_norm {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    ‖exp (t • jordan_block κ)‖ = Real.exp (-t) * ((Real.sqrt (4+κ^2*t^2)+κ*t)/2) := by
  have hShear : 1 + ((κ*t : ℝ) : ℂ) • jordan_nilpotent = shear 1 (κ*t) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan_nilpotent,shear,Matrix.add_apply]
  rw [jordan_exp,hShear,real_smul_matrix,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), (shear_gains 1 (κ*t)).2]
  congr 1
  rw [shear_hi,abs_of_nonneg (mul_nonneg hκ ht),norm_one,one_pow,mul_one,mul_pow,add_comm 4]

/-- For this Jordan family the actual pseudospectrum is the stated open disk. -/
theorem jordan_pseudospectrum_disk {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) :
    pseudospectrum (jordan_block κ) ε = Metric.ball (-1) (Real.sqrt (ε*(κ+ε))) := by
  ext z
  change smallest_singular_value (shifted (jordan_block κ) z) < ε ↔ _
  rw [shifted_jordan_block, (shear_gains _ _).1, shear_lo, abs_neg, abs_of_nonneg hκ,
    Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
  have hSq : 0 ≤ κ^2+4*‖z+1‖^2 := by positivity
  have hR : 0 ≤ ε*(κ+ε) := by positivity
  rw [← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hR]
  have hPos : 0 ≤ κ+2*ε := by positivity
  calc
    (Real.sqrt (κ^2+4*‖z+1‖^2)-κ)/2 < ε ↔ Real.sqrt (κ^2+4*‖z+1‖^2) < κ+2*ε := by
      constructor <;> intro h <;> linarith
    _ ↔ ‖z+1‖^2 < ε*(κ+ε) := by
      rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) hPos, Real.sq_sqrt hSq]
      constructor <;> intro h <;> linarith

end Jordan

section Growth

private theorem ellipse_equal_axes (r : ℝ) (hr : 0 ≤ r) :
    NumericalRange.ellipse_disk r r = closedBall (0 : ℂ) r := by
  ext z
  change (∃ p q : ℝ, p^2+q^2 ≤ 1 ∧ z = ⟨r*p,r*q⟩) ↔ _
  by_cases h0 : r = 0
  · subst r
    rw [closedBall_zero]
    constructor
    · rintro ⟨p,q,_,rfl⟩
      apply Complex.ext <;> simp
    · intro hz
      have hz' : z = 0 := hz
      subst z
      refine ⟨0,0,by norm_num,?_⟩
      apply Complex.ext <;> simp
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    rw [mem_closedBall,dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) hr, ← Complex.normSq_eq_norm_sq]
    constructor
    · rintro ⟨p,q,hpq,rfl⟩
      change (r*p)*(r*p)+(r*q)*(r*q) ≤ r^2
      calc
        _ = r^2*(p^2+q^2) := by ring
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpq (sq_nonneg r)
    · intro hz
      refine ⟨z.re/r,z.im/r, ?_,?_⟩
      · change z.re*z.re+z.im*z.im ≤ r^2 at hz
        rw [div_pow, div_pow, ← add_div, div_le_iff₀ (pow_pos hpos 2), one_mul]
        nlinarith
      · apply Complex.ext
        · change z.re = r * (z.re / r)
          field_simp
        · change z.im = r * (z.im / r)
          field_simp

/-- The numerical range of this actual stable Jordan block is the closed disk
of radius `κ/2` about `-1`. -/
theorem jordan_numerical_range {κ : ℝ} (hκ : 0 ≤ κ) :
    NumericalRange.numerical_range (op (jordan_block κ)) = closedBall (-1) (κ/2) := by
  have hs : (0 : ℝ)^2+(κ/2)^2 = (κ/2)^2 := by ring
  have hroot : √((0 : ℝ)^2+(κ/2)^2) = κ/2 := by rw [hs,Real.sqrt_sq (by positivity)]
  have hCentered := NumericalRange.numerical_range_centered_triangle 0 (κ/2)
  rw [hroot, ellipse_equal_axes (κ/2) (by positivity)] at hCentered
  change NumericalRange.numerical_range
    (op (!![↑(0 : ℝ), ↑(2*(κ/2) : ℝ); 0, -↑(0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℂ)) = _ at hCentered
  have hNum : (κ : ℂ) • jordan_nilpotent =
      (!![↑(0 : ℝ), ↑(2*(κ/2) : ℝ); 0, -↑(0 : ℝ)] : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hMul : 2*(κ/2) = κ := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan_nilpotent, hMul]
  have hW : NumericalRange.numerical_range (op ((κ : ℂ) • jordan_nilpotent)) = closedBall 0 (κ/2) := by
    rwa [hNum]
  have hJ : jordan_block κ = (κ : ℂ) • jordan_nilpotent + (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [jordan_block, neg_one_smul, add_comm]
  rw [hJ, map_add, show op ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (-1 : ℂ) • (1 : E (n := Fin 2) →L[ℂ] E (n := Fin 2)) by
    rw [map_smul, map_one]]
  change NumericalRange.numerical_range (op ((κ : ℂ) • jordan_nilpotent) +
    (-1 : ℂ) • ContinuousLinearMap.id ℂ (E (n := Fin 2))) = _
  rw [NumericalRange.numerical_range_add_scalar,hW]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem_closedBall,dist_eq_norm, add_sub_cancel_right]
    rwa [mem_closedBall,dist_zero_right] at hy
  · intro hz
    refine ⟨z-(-1),?_,sub_add_cancel _ _⟩
    rw [mem_closedBall,dist_zero_right]
    rwa [mem_closedBall,dist_eq_norm] at hz

/-- The right edge of the Jordan numerical disk gives the exact Euclidean
logarithmic norm. -/
theorem jordan_logarithmic_norm {κ : ℝ} (hκ : 0 ≤ κ) :
    logarithmic_norm (jordan_block κ) = -1+κ/2 := by
  have h := NumericalRange.isGreatest_support_value (op (jordan_block κ)) 1
  rw [jordan_numerical_range hκ] at h
  simp only [star_one,one_mul] at h
  have hGreat : IsGreatest (Complex.re '' closedBall (-1 : ℂ) (κ/2)) (-1+κ/2) := by
    refine ⟨⟨(-1 : ℂ)+(↑(κ/2 : ℝ) : ℂ), ?_, ?_⟩, ?_⟩
    · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    · simp [Complex.add_re]
    · rintro r ⟨z,hz,rfl⟩
      rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hz
      have hRe := (Complex.re_le_norm (z+1)).trans hz
      simp only [Complex.add_re,Complex.one_re] at hRe
      linarith
  exact h.unique hGreat

private def growth_factor (κ t : ℝ) : ℝ :=
  Real.exp (-t) * ((Real.sqrt (4+κ^2*t^2)+κ*t)/2)

private theorem growth_factor_positive {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    0 < growth_factor κ t := by
  unfold growth_factor
  positivity

private theorem growth_factor_deriv (κ t : ℝ) : HasDerivAt (growth_factor κ)
    (growth_factor κ t * (-1+κ / Real.sqrt (4+κ^2*t^2))) t := by
  have hArg : HasDerivAt (fun t : ℝ => 4+κ^2*t^2) (2*κ^2*t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (κ^2)).const_add 4 using 1
    simp
    ring
  have hPos : 0 < 4+κ^2*t^2 := by positivity
  have hS := hArg.sqrt hPos.ne'
  have hF := ((hasDerivAt_id t).neg.exp.mul ((hS.add ((hasDerivAt_id t).const_mul κ)).div_const 2))
  convert hF using 1
  simp only [id_eq, growth_factor, Pi.add_apply, Pi.neg_apply]
  field_simp [(Real.sqrt_pos.2 hPos).ne']
  ring

/-- The exact maximizing nonnegative time, including the endpoint regime. -/
def jordan_peak_time (κ : ℝ) : ℝ := if 2 < κ then Real.sqrt (1-4/κ^2) else 0

theorem jordan_peak_time_nonneg (κ : ℝ) : 0 ≤ jordan_peak_time κ := by
  unfold jordan_peak_time
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

private theorem jordan_peak_square {κ : ℝ} (hκ : 2 < κ) :
    4+κ^2*(jordan_peak_time κ)^2 = κ^2 := by
  have hκ2 : 4 < κ^2 := by nlinarith
  have hDen : 0 < κ^2 := by linarith
  have hOne : 0 ≤ 1-4/κ^2 := sub_nonneg.mpr ((div_le_iff₀ hDen).mpr (by linarith))
  rw [jordan_peak_time, if_pos hκ, Real.sq_sqrt hOne]
  field_simp [hDen.ne']
  ring

private theorem growth_factor_strictMono_to_peak {κ : ℝ} (hκ : 2 < κ) :
    StrictMonoOn (growth_factor κ) (Icc 0 (jordan_peak_time κ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun t => (growth_factor_deriv κ t).continuousAt).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have hκ₀ : 0 ≤ κ := by linarith
    have ht2 : t^2 < (jordan_peak_time κ)^2 := (sq_lt_sq₀ ht.1.le (jordan_peak_time_nonneg _)).mpr ht.2
    have hS : Real.sqrt (4+κ^2*t^2) < κ := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hκ₀).mp
      rw [Real.sq_sqrt (by positivity)]
      calc
        _ < 4+κ^2*(jordan_peak_time κ)^2 := add_lt_add_of_le_of_lt le_rfl
          (mul_lt_mul_of_pos_left ht2 (sq_pos_of_pos (by linarith : 0 < κ)))
        _ = _ := jordan_peak_square hκ
    have hPos : 0 < Real.sqrt (4+κ^2*t^2) := Real.sqrt_pos.2 (by positivity)
    rw [(growth_factor_deriv κ t).deriv]
    apply mul_pos (growth_factor_positive hκ₀ ht.1.le)
    have hquot : 1 < κ / Real.sqrt (4+κ^2*t^2) := (lt_div_iff₀ hPos).mpr (by simpa using hS)
    linarith

/-- The time given by the two branches really maximizes the actual matrix
exponential norm on nonnegative times. -/
theorem jordan_peak_attains_norm {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    ‖exp (t • jordan_block κ)‖ ≤ ‖exp (jordan_peak_time κ • jordan_block κ)‖ := by
  rw [jordan_exp_norm hκ ht, jordan_exp_norm hκ (jordan_peak_time_nonneg κ)]
  change growth_factor κ t ≤ growth_factor κ (jordan_peak_time κ)
  have hAnti : AntitoneOn (growth_factor κ) (Ici (jordan_peak_time κ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun t => (growth_factor_deriv κ t).continuousAt).continuousOn
    · intro s _
      exact (growth_factor_deriv κ s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs₀ : 0 ≤ s := (jordan_peak_time_nonneg κ).trans hs.le
      have hS : κ ≤ Real.sqrt (4+κ^2*s^2) := by
        apply (sq_le_sq₀ hκ (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by positivity)]
        by_cases h : 2 < κ
        · calc
            _ = 4+κ^2*(jordan_peak_time κ)^2 := (jordan_peak_square h).symm
            _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (jordan_peak_time_nonneg _) hs₀).mpr hs.le) (sq_nonneg κ))
        · have h₂ : κ ≤ 2 := le_of_not_gt h
          nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg s)]
      have hPos : 0 < Real.sqrt (4+κ^2*s^2) := Real.sqrt_pos.2 (by positivity)
      rw [(growth_factor_deriv κ s).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (growth_factor_positive hκ hs₀).le
      have hquot : κ / Real.sqrt (4+κ^2*s^2) ≤ 1 := (div_le_iff₀ hPos).mpr (by simpa using hS)
      linarith
  by_cases h : jordan_peak_time κ ≤ t
  · exact hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  · have hκ₂ : 2 < κ := by
      by_contra hκ₂
      have h₀ : jordan_peak_time κ = 0 := if_neg hκ₂
      exact h (h₀ ▸ ht)
    exact (growth_factor_strictMono_to_peak hκ₂).monotoneOn ⟨ht,le_of_not_ge h⟩
      ⟨jordan_peak_time_nonneg κ,le_rfl⟩ (le_of_not_ge h)

/-- At `κ=3` the specified positive time and amplification factor are the true
maximum. -/
theorem jordan_three_peak :
    jordan_peak_time 3 = Real.sqrt 5/3 ∧
      ‖exp ((Real.sqrt 5/3) • jordan_block 3)‖ = ((3+Real.sqrt 5)/2)*Real.exp (-(Real.sqrt 5/3)) ∧
      1 < ‖exp ((Real.sqrt 5/3) • jordan_block 3)‖ := by
  have hTime : jordan_peak_time 3 = Real.sqrt 5/3 := by
    unfold jordan_peak_time
    rw [if_pos (by norm_num : (2 : ℝ) < 3)]
    rw [show (1 : ℝ)-4/3^2 = 5/9 by norm_num,Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  have hPeak : 0 < jordan_peak_time 3 := by rw [hTime]; positivity
  have hOrd := (growth_factor_strictMono_to_peak (κ := 3) (by norm_num))
    (show (0 : ℝ) ∈ Icc 0 (jordan_peak_time 3) from ⟨le_rfl,hPeak.le⟩)
    (show jordan_peak_time 3 ∈ Icc 0 (jordan_peak_time 3) from ⟨hPeak.le,le_rfl⟩) hPeak
  have hRad : Real.sqrt (4+3^2*(jordan_peak_time 3)^2) = 3 := by
    rw [jordan_peak_square (κ := 3) (by norm_num),Real.sqrt_sq (by norm_num)]
  refine ⟨hTime,?_ ,?_⟩
  · rw [← hTime, jordan_exp_norm (by norm_num) hPeak.le, hRad]
    rw [hTime]
    ring
  · rw [← hTime, jordan_exp_norm (by norm_num) hPeak.le]
    change 1 < growth_factor 3 (jordan_peak_time 3)
    have h₀ : growth_factor 3 0 = 1 := by
      simp only [growth_factor,neg_zero,Real.exp_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
        add_zero,one_mul]
      rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
      norm_num
    exact h₀ ▸ hOrd

end Growth

section Examples

/-- The characteristic polynomial records the multiplicity of the stable eigenvalue. -/
theorem jordan_charpoly (κ : ℝ) : (jordan_block κ).charpoly = (Polynomial.X + 1)^2 := by
  have hJ : jordan_block κ = (!![-1,(κ : ℂ);0,-1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan_block,jordan_nilpotent]
  rw [hJ, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  norm_num
  rw [Polynomial.C_ofNat 2]
  ring

/-- Both singular gains of the actual shifted Jordan block. -/
theorem jordan_shift_gains {κ : ℝ} (hκ : 0 ≤ κ) (z : ℂ) :
    smallest_singular_value (shifted (jordan_block κ) z) = (Real.sqrt (κ^2+4*‖z+1‖^2)-κ)/2 ∧
    ‖shifted (jordan_block κ) z‖ = (Real.sqrt (κ^2+4*‖z+1‖^2)+κ)/2 := by
  rw [shifted_jordan_block, (shear_gains _ _).1, (shear_gains _ _).2,
    shear_lo, shear_hi, abs_neg, abs_of_nonneg hκ]
  exact ⟨rfl,rfl⟩

/-- The exact radius at zero shear. -/
theorem jordan_zero_pseudospectrum {ε : ℝ} (hε : 0 < ε) :
    pseudospectrum (jordan_block 0) ε = ball (-1) ε := by
  rw [jordan_pseudospectrum_disk le_rfl hε, zero_add, ← pow_two, Real.sqrt_sq hε.le]

/-- The open pseudospectral radius divided by `sqrt ε` converges to `sqrt κ`. -/
theorem jordan_pseudospectrum_radius_scale (κ : ℝ) :
    Tendsto (fun ε : ℝ => Real.sqrt (ε*(κ+ε)) / Real.sqrt ε)
      (𝓝[>] 0) (𝓝 (Real.sqrt κ)) := by
  have h : Tendsto (fun ε : ℝ => Real.sqrt (κ+ε)) (𝓝[>] 0) (𝓝 (Real.sqrt κ)) := by
    have hc : Continuous (fun ε : ℝ => Real.sqrt (κ+ε)) := Real.continuous_sqrt.comp (continuous_const.add continuous_id)
    have hc' : Tendsto (fun ε : ℝ => Real.sqrt (κ+ε)) (𝓝[>] 0) (𝓝 (Real.sqrt (κ+0))) :=
      hc.continuousAt.continuousWithinAt
    simpa only [add_zero] using hc'
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : 0 < ε := hε
  rw [Real.sqrt_mul hpos.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hpos).ne']

/-- A stable Jordan block's actual Euclidean propagator norm ultimately tends to zero. -/
theorem jordan_exp_norm_tends_to_zero {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun t : ℝ => ‖exp (t • jordan_block κ)‖) atTop (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => Real.exp (-t) + κ * (t * Real.exp (-t))) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => κ) atTop (𝓝 κ) := tendsto_const_nhds
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.add <|
      hc.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    simpa only [pow_one,mul_zero,add_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun t => norm_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [jordan_exp_norm hκ ht]
    have h : Real.sqrt (4+κ^2*t^2) ≤ 2+κ*t := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hκ ht]
    calc
      _ ≤ Real.exp (-t) * (1+κ*t) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring

/-- Exercise 32.4 compares both strict pseudospectra and witnesses the possible
perturbation with an actual matrix of rank at most one. -/
theorem jordan_quarter_pseudospectra :
    pseudospectrum (jordan_block 0) (1/4) = ball (-1) (1/4) ∧
    pseudospectrum (jordan_block 2) (1/4) = ball (-1) (3/4) ∧
    smallest_singular_value (shifted (jordan_block 0) (-1+1/2)) = 1/2 ∧
    smallest_singular_value (shifted (jordan_block 2) (-1+1/2)) = (Real.sqrt 5-2)/2 ∧
    (¬ ∃ Δ : Matrix (Fin 2) (Fin 2) ℂ, ‖Δ‖ < 1/4 ∧ -1+1/2 ∈ spectrum ℂ (jordan_block 0+Δ)) ∧
    ∃ Δ : Matrix (Fin 2) (Fin 2) ℂ, Δ.rank ≤ 1 ∧ ‖Δ‖ < 1/4 ∧ -1+1/2 ∈ spectrum ℂ (jordan_block 2+Δ) := by
  have hNorm : ‖(-1+1/2 : ℂ)+1‖ = 1/2 := by
    rw [show (-1+1/2 : ℂ)+1 = (↑(1/2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have h0 : smallest_singular_value (shifted (jordan_block 0) (-1+1/2)) = 1/2 := by
    rw [(jordan_shift_gains le_rfl _).1, hNorm, show (0 : ℝ)^2+4*(1/2)^2 = 1 by norm_num,Real.sqrt_one]
    norm_num
  have h2 : smallest_singular_value (shifted (jordan_block 2) (-1+1/2)) = (Real.sqrt 5-2)/2 := by
    rw [(jordan_shift_gains (by norm_num) _).1, hNorm, show (2 : ℝ)^2+4*(1/2)^2 = 5 by norm_num]
  refine ⟨jordan_zero_pseudospectrum (by norm_num),?_,h0,h2,?_,?_⟩
  · rw [jordan_pseudospectrum_disk (by norm_num) (by norm_num),
      show (1/4 : ℝ)*(2+1/4) = (3/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rintro ⟨Δ,hΔ,hSpec⟩
    have h := (least_spectral_perturbation (jordan_block 0) (-1+1/2)).1.2 ⟨Δ,hSpec,rfl⟩
    rw [h0] at h
    linarith
  · obtain ⟨Δ,hRank,hSpec,hΔ⟩ := (least_spectral_perturbation (jordan_block 2) (-1+1/2)).2
    refine ⟨Δ,hRank,?_,hSpec⟩
    rw [hΔ,h2]
    have hSq : Real.sqrt 5 < 5/2 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    linarith

private theorem norm_diagonal_two (a b : ℂ) :
    ‖Matrix.diagonal (![a,b] : Fin 2 → ℂ)‖ = max ‖a‖ ‖b‖ := by
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg a) (le_max_left _ _))]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm (![a,b] : Fin 2 → ℂ) 0) (norm_le_pi_norm (![a,b] : Fin 2 → ℂ) 1)

/-- The actual diagonal matrix in Exercise 32.1. -/
def separated_diagonal : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1,1]

/-- The numerical range of the separated diagonal is the full real segment. -/
theorem separated_diagonal_numerical_range :
    NumericalRange.numerical_range (op separated_diagonal) = {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} := by
  have h := NumericalRange.numerical_range_centered_triangle (-1) 0
  have hR : Real.sqrt ((-1 : ℝ)^2+0^2) = 1 := by norm_num
  rw [hR] at h
  change NumericalRange.numerical_range (op (!![↑(-1 : ℝ), ↑(2*(0 : ℝ) : ℝ);0,-↑(-1 : ℝ)] : Matrix (Fin 2) (Fin 2) ℂ)) = _ at h
  have hA : separated_diagonal = (!![↑(-1 : ℝ), ↑(2*(0 : ℝ) : ℝ);0,-↑(-1 : ℝ)] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [separated_diagonal]
  rw [hA,h]
  ext z
  change (∃ p q : ℝ, p^2+q^2 ≤ 1 ∧ z = ⟨1*p,0*q⟩) ↔ z.im = 0 ∧ |z.re| ≤ 1
  constructor
  · rintro ⟨p,q,hp,rfl⟩
    refine ⟨zero_mul _,?_⟩
    simp only [one_mul]
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    nlinarith [sq_nonneg q]
  · rintro ⟨hi,hr⟩
    refine ⟨z.re,0,?_,?_⟩
    · have hsq := (sq_le_sq₀ (abs_nonneg z.re) (by norm_num : (0 : ℝ) ≤ 1)).mpr hr
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,sq_abs,one_pow] using hsq
    · apply Complex.ext <;> simp [hi]

/-- Exercise 32.1, with exact separate limits for the true norm and the
numerical-range reciprocal bound. -/
theorem separated_diagonal_imaginary_resolvent :
    (∀ s : ℝ, 0 < s →
      ‖resolvent separated_diagonal ((s : ℂ)*Complex.I)‖ = 1 / Real.sqrt (1+s^2) ∧
      infDist ((s : ℂ)*Complex.I) (NumericalRange.numerical_range (op separated_diagonal)) = s) ∧
    Tendsto (fun s : ℝ => ‖resolvent separated_diagonal ((s : ℂ)*Complex.I)‖) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun s : ℝ => 1 / infDist ((s : ℂ)*Complex.I)
      (NumericalRange.numerical_range (op separated_diagonal))) (𝓝[>] 0) atTop := by
  have hForm (s : ℝ) : ‖resolvent separated_diagonal ((s : ℂ)*Complex.I)‖ = 1 / Real.sqrt (1+s^2) := by
    have hShift : shifted separated_diagonal ((s : ℂ)*Complex.I) =
        Matrix.diagonal ![(s : ℂ)*Complex.I+1,(s : ℂ)*Complex.I-1] := by
      rw [shifted,Matrix.algebraMap_eq_diagonal,separated_diagonal,Matrix.diagonal_sub]
      congr 1
      funext i
      fin_cases i <;> simp [sub_neg_eq_add]
    have hPlus : ‖(s : ℂ)*Complex.I+1‖ = Real.sqrt (1+s^2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [Complex.mul_re,Complex.mul_im]
    have hMinus : ‖(s : ℂ)*Complex.I-1‖ = Real.sqrt (1+s^2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      norm_num [Complex.mul_re,Complex.mul_im]
    have hP : (s : ℂ)*Complex.I+1 ≠ 0 := norm_ne_zero_iff.mp (hPlus.symm ▸ (Real.sqrt_pos.2 (by positivity)).ne')
    have hM : (s : ℂ)*Complex.I-1 ≠ 0 := norm_ne_zero_iff.mp (hMinus.symm ▸ (Real.sqrt_pos.2 (by positivity)).ne')
    have hInv : (shifted separated_diagonal ((s : ℂ)*Complex.I))⁻¹ =
        Matrix.diagonal ![((s : ℂ)*Complex.I+1)⁻¹,((s : ℂ)*Complex.I-1)⁻¹] := by
      apply Matrix.inv_eq_left_inv
      rw [hShift,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i
      · exact inv_mul_cancel₀ hP
      · exact inv_mul_cancel₀ hM
    rw [resolvent_eq_nonsing_inv,hInv]
    rw [norm_diagonal_two,norm_inv,norm_inv,hPlus,hMinus,max_self,one_div]
  have hDist (s : ℝ) (hs : 0 < s) :
      infDist ((s : ℂ)*Complex.I) (NumericalRange.numerical_range (op separated_diagonal)) = s := by
    rw [separated_diagonal_numerical_range]
    have hZero : (0 : ℂ) ∈ {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} := by simp
    apply le_antisymm
    · have h := infDist_le_dist_of_mem (x := (s : ℂ)*Complex.I) hZero
      rwa [dist_zero_right,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.le] at h
    · apply (le_infDist ⟨0,hZero⟩).mpr
      intro z hz
      have hi : z.im = 0 := hz.1
      rw [dist_eq_norm]
      have h := Complex.abs_im_le_norm ((s : ℂ)*Complex.I-z)
      simpa only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
        Complex.I_re,mul_one,zero_mul,add_zero,hi,sub_zero,abs_of_nonneg hs.le] using h
  refine ⟨fun s hs => ⟨hForm s,hDist s hs⟩,?_,?_⟩
  · simp_rw [hForm]
    have hc : Continuous fun s : ℝ => 1+s^2 := continuous_const.add (continuous_id.pow 2)
    have hc' : ContinuousAt (fun s : ℝ => 1/Real.sqrt (1+s^2)) 0 :=
      continuousAt_const.div (Real.continuous_sqrt.comp hc).continuousAt (by norm_num)
    have h : Tendsto (fun s : ℝ => 1 / Real.sqrt (1+s^2)) (𝓝[>] 0)
        (𝓝 (1/Real.sqrt (1+(0 : ℝ)^2))) := hc'.continuousWithinAt
    simpa using h
  · apply tendsto_inv_nhdsGT_zero.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hDist s hs,one_div]

/-- There is positive-time Euclidean growth from a fixed unit initial vector
whenever the logarithmic norm is positive. -/
theorem transient_short_growth [Nonempty n] (A : Matrix n n ℂ) (hμ : 0 < logarithmic_norm A) :
    ∃ x : E (n := n), ‖x‖ = 1 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < ‖evolve A t x‖ := by
  obtain ⟨x,hx,hd⟩ := transient_initial_vector A
  have hLower : Tendsto (fun t : ℝ => (‖evolve A t x‖-1)/t) (𝓝[>] 0) (𝓝 (logarithmic_norm A)) := by
    simpa only [zero_add,evolve_zero,hx,smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero_right
  refine ⟨x,hx,?_⟩
  filter_upwards [hLower.eventually (Ioi_mem_nhds hμ),self_mem_nhdsWithin] with t h ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right ht).mp h)

/-- The actual weighting matrix in Exercise 32.5. -/
def jordan_weight : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,1/4]

private theorem jordan_weight_inv : jordan_weight⁻¹ = Matrix.diagonal ![1,4] := by
  apply Matrix.inv_eq_left_inv
  rw [jordan_weight,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

private theorem jordan_weight_unit : IsUnit jordan_weight := by
  rw [Matrix.isUnit_iff_isUnit_det, jordan_weight,Matrix.det_diagonal,Fin.prod_univ_two]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private theorem jordan_weight_mul_inv : jordan_weight * jordan_weight⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp jordan_weight_unit)

/-- The weighted change of coordinates is an actual similarity to the block with
shear 1 and logarithmic norm `-1/2`. -/
theorem jordan_weighted_similarity :
    jordan_weight⁻¹ * jordan_block 4 * jordan_weight = jordan_block 1 ∧
    logarithmic_norm (jordan_weight⁻¹ * jordan_block 4 * jordan_weight) = -1/2 := by
  have h : jordan_weight⁻¹ * jordan_block 4 * jordan_weight = jordan_block 1 := by
    rw [jordan_weight_inv, jordan_weight]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jordan_block,jordan_nilpotent,Matrix.diagonal_mul,Matrix.mul_diagonal]
  refine ⟨h,?_⟩
  rw [h,jordan_logarithmic_norm (by norm_num)]
  norm_num

private theorem jordan_weighted_exp (t : ℝ) :
    jordan_weight⁻¹ * exp (t • jordan_block 4) = exp (t • jordan_block 1) * jordan_weight⁻¹ := by
  have hT : jordan_weight⁻¹ * (t • jordan_block 4) * jordan_weight = t • jordan_block 1 := by
    rw [real_smul_matrix t (jordan_block 4),mul_smul_comm,smul_mul_assoc,jordan_weighted_similarity.1,
      ← real_smul_matrix]
  calc
    _ = (jordan_weight⁻¹ * exp (t • jordan_block 4) * jordan_weight) * jordan_weight⁻¹ := by
      rw [mul_assoc (_ * _),jordan_weight_mul_inv,mul_one]
    _ = _ := by rw [← Matrix.exp_conj' _ _ jordan_weight_unit,hT]

/-- The exact weighted estimate, with the norm `x ↦ ‖D⁻¹x‖` instantiated on
actual Euclidean vectors. -/
theorem jordan_weighted_decay {t : ℝ} (ht : 0 ≤ t) (x : E (n := Fin 2)) :
    ‖op jordan_weight⁻¹ (evolve (jordan_block 4) t x)‖ ≤
      Real.exp (-t/2) * ‖op jordan_weight⁻¹ x‖ := by
  have h := (op (exp (t • jordan_block 1))).le_opNorm (op jordan_weight⁻¹ x)
  have hE : op jordan_weight⁻¹ (evolve (jordan_block 4) t x) =
      op (exp (t • jordan_block 1)) (op jordan_weight⁻¹ x) := by
    change (op jordan_weight⁻¹ * op (exp (t • jordan_block 4))) x = _
    rw [← map_mul,jordan_weighted_exp,map_mul,ContinuousLinearMap.mul_apply]
  rw [hE]
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hNorm := transient_norm_le (jordan_block 1) ht
  rw [jordan_logarithmic_norm (by norm_num), show t*(-1+1/2) = -t/2 by ring] at hNorm
  exact hNorm

/-- The Euclidean bound includes the exact condition-number factor 4, while the
same original block has positive short-time Euclidean growth. -/
theorem jordan_weighted_and_euclidean_decay :
    (∀ t : ℝ, 0 ≤ t → ‖exp (t • jordan_block 4)‖ ≤ 4*Real.exp (-t/2)) ∧
    logarithmic_norm (jordan_block 4) = 1 ∧
    ∃ x : E (n := Fin 2), ‖x‖ = 1 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < ‖evolve (jordan_block 4) t x‖ := by
  have hμ : logarithmic_norm (jordan_block 4) = 1 := by
    rw [jordan_logarithmic_norm (by norm_num)]
    norm_num
  refine ⟨?_,hμ,transient_short_growth _ (by rw [hμ]; norm_num)⟩
  intro t ht
  have hD : ‖jordan_weight‖ = 1 := by
    rw [jordan_weight,norm_diagonal_two,norm_one,norm_div]
    norm_num
  have hDi : ‖jordan_weight⁻¹‖ = 4 := by
    rw [jordan_weight_inv,norm_diagonal_two,norm_one]
    norm_num
  have hExp : exp (t • jordan_block 4) = jordan_weight * exp (t • jordan_block 1) * jordan_weight⁻¹ := by
    rw [mul_assoc, ← jordan_weighted_exp, ← mul_assoc, jordan_weight_mul_inv, one_mul]
  have hT : ‖exp (t • jordan_block 1)‖ ≤ Real.exp (-t/2) := by
    have h := transient_norm_le (jordan_block 1) ht
    rw [jordan_logarithmic_norm (by norm_num), show t*(-1+1/2) = -t/2 by ring] at h
    exact h
  rw [hExp]
  calc
    _ ≤ ‖jordan_weight * exp (t • jordan_block 1)‖ * ‖jordan_weight⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖jordan_weight‖ * ‖exp (t • jordan_block 1)‖) * ‖jordan_weight⁻¹‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = 4*‖exp (t • jordan_block 1)‖ := by rw [hD,hDi,one_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (by norm_num)

end Examples

section ForcedEvolution

open MeasureTheory

omit [Fintype n] [DecidableEq n] in
private theorem euclidean_real_smul (r : ℝ) (x : E (n := n)) : r • x = (r : ℂ) • x :=
  PiLp.ext fun i => by
    simp only [PiLp.smul_apply]
    exact Complex.real_smul

private def action_as_real (M : Matrix n n ℂ) : E (n := n) →L[ℝ] E (n := n) := by
  let T : E (n := n) →ₗ[ℝ] E (n := n) :=
    { toFun := op M
      map_add' := (op M).map_add
      map_smul' := fun r x => by
        change op M (r • x) = r • op M x
        rw [euclidean_real_smul r x,map_smul,euclidean_real_smul r (op M x)] }
  exact T.mkContinuous ‖op M‖ (op M).le_opNorm

private def real_action : Matrix n n ℂ →L[ℝ] (E (n := n) →L[ℝ] E (n := n)) := by
  let T : Matrix n n ℂ →ₗ[ℝ] (E (n := n) →L[ℝ] E (n := n)) :=
    { toFun := action_as_real
      map_add' := fun M P => by
        apply ContinuousLinearMap.ext
        intro x
        change op (M+P) x = op M x + op P x
        rw [map_add,ContinuousLinearMap.add_apply]
      map_smul' := fun r M => by
        apply ContinuousLinearMap.ext
        intro x
        change op (r • M) x = r • op M x
        rw [real_smul_matrix, map_smul,ContinuousLinearMap.smul_apply,euclidean_real_smul] }
  exact T.mkContinuous 1 fun M => by
    change ‖action_as_real M‖ ≤ 1*‖M‖
    rw [one_mul,← Matrix.l2_opNorm_toEuclideanCLM]
    exact (action_as_real M).opNorm_le_bound (norm_nonneg _) (op M).le_opNorm

private theorem backwards_propagator_deriv (A : Matrix n n ℂ) (t s : ℝ) :
    HasDerivAt (fun u => real_action (exp ((t-u) • A)))
      (-real_action (exp ((t-s) • A) * A)) s := by
  have hTime : HasDerivAt (fun u : ℝ => t-u) (-1) s := by
    simpa only [zero_sub,id_eq] using (hasDerivAt_const s t).sub (hasDerivAt_id s)
  have h := (hasDerivAt_exp_smul_const A (t-s)).scomp s hTime
  have h' := (real_action (n := n)).hasFDerivAt.comp_hasDerivAt s h
  simpa only [Function.comp_def,neg_one_smul,map_neg] using h'

private theorem transported_solution_deriv (A : Matrix n n ℂ) (x f : ℝ → E (n := n)) (t s : ℝ)
    (hd : HasDerivAt x (op A (x s)+f s) s) :
    HasDerivAt (fun u => evolve A (t-u) (x u)) (evolve A (t-s) (f s)) s := by
  have h := (backwards_propagator_deriv A t s).clm_apply hd
  have hCancel : (-real_action (exp ((t-s) • A) * A)) (x s) +
      real_action (exp ((t-s) • A)) (op A (x s)+f s) = evolve A (t-s) (f s) := by
    change -(op (exp ((t-s) • A) * A) (x s)) +
      op (exp ((t-s) • A)) (op A (x s)+f s) = op (exp ((t-s) • A)) (f s)
    rw [map_mul,ContinuousLinearMap.mul_apply,map_add]
    abel
  exact hCancel ▸ h

/-- Variation of constants for an actual classical solution. The integrability
hypothesis concerns the stated Bochner integral. -/
theorem variation_of_constants (A : Matrix n n ℂ) (x f : ℝ → E (n := n)) {t : ℝ}
    (ht : 0 ≤ t) (hx : ContinuousOn x (Icc 0 t))
    (hODE : ∀ s ∈ Ioo 0 t, HasDerivAt x (op A (x s)+f s) s)
    (hint : IntervalIntegrable (fun s => evolve A (t-s) (f s)) volume 0 t) :
    x t = evolve A t (x 0) + ∫ s in 0..t, evolve A (t-s) (f s) := by
  have hP : Continuous (fun s => real_action (exp ((t-s) • A))) :=
    continuous_iff_continuousAt.mpr fun s => (backwards_propagator_deriv A t s).continuousAt
  have hCont : ContinuousOn (fun s => evolve A (t-s) (x s)) (Icc 0 t) := hP.continuousOn.clm_apply hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hCont
    (fun s hs => transported_solution_deriv A x f t s (hODE s hs)) hint
  rw [sub_self,evolve_zero,sub_zero] at h
  rw [h,add_sub_cancel]

private theorem norm_evolve_of_logarithmic_bound [Nonempty n] (A : Matrix n n ℂ) {α t : ℝ}
    (hA : logarithmic_norm A ≤ -α) (ht : 0 ≤ t) (x : E (n := n)) :
    ‖evolve A t x‖ ≤ Real.exp (-α*t)*‖x‖ := by
  have h := (op (exp (t • A))).le_opNorm x
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right ((transient_norm_le A ht).trans _) (norm_nonneg _)
  rw [Real.exp_le_exp, mul_comm (-α) t]
  exact mul_le_mul_of_nonneg_left hA ht

/-- Exercise 32.2, including the integrated input bound with its exact coefficient. -/
theorem forced_evolution_norm_le [Nonempty n] (A : Matrix n n ℂ) (x f : ℝ → E (n := n))
    {α F t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hA : logarithmic_norm A ≤ -α)
    (hx : ContinuousOn x (Icc 0 t)) (hODE : ∀ s ∈ Ioo 0 t, HasDerivAt x (op A (x s)+f s) s)
    (hF : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ F) :
    ‖x t‖ ≤ Real.exp (-α*t)*‖x 0‖ + F/α * (1-Real.exp (-α*t)) := by
  have hint : IntervalIntegrable (fun s => evolve A (t-s) (f s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    have hDeriv : deriv (fun s => evolve A (t-s) (x s)) =ᵐ[volume.restrict (Ioo 0 t)]
        (fun s => evolve A (t-s) (f s)) := by
      exact (ae_restrict_iff' measurableSet_Ioo).mpr <|
        Eventually.of_forall fun s hs => (transported_solution_deriv A x f t s (hODE s hs)).deriv
    have hMeas := (aestronglyMeasurable_deriv _ _).congr hDeriv
    refine IntegrableOn.of_bound measure_Ioo_lt_top hMeas F ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun s hs => by
      have hPos : 0 ≤ t-s := sub_nonneg.mpr hs.2.le
      have hExp : Real.exp (-α*(t-s)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) hPos)
      exact (norm_evolve_of_logarithmic_bound A hA hPos _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) hExp).trans (hF s (Ioo_subset_Icc_self hs))
  let g (s : ℝ) := Real.exp (-α*(t-s))*F
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub continuous_id))).mul continuous_const
  have hG (s : ℝ) : HasDerivAt (fun u : ℝ => (F/α)*Real.exp (-α*(t-u))) (g s) s := by
    have hArg : HasDerivAt (fun u : ℝ => -α*(t-u)) α s := by
      simpa only [zero_sub,id_eq,neg_mul, mul_neg, mul_one,neg_neg] using
        ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
    convert hArg.exp.const_mul (F/α) using 1
    dsimp only [g]
    field_simp [hα.ne']
  have hInt : (∫ s in 0..t, g s) = F/α * (1-Real.exp (-α*t)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s)
      (hg.intervalIntegrable _ _)]
    rw [sub_self,mul_zero,Real.exp_zero,mul_one,sub_zero]
    ring
  have hConv : ‖∫ s in 0..t, evolve A (t-s) (f s)‖ ≤ F/α * (1-Real.exp (-α*t)) := by
    calc
      _ ≤ ∫ s in 0..t, ‖evolve A (t-s) (f s)‖ := intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in 0..t, g s := by
        apply intervalIntegral.integral_mono_on ht hint.norm (hg.intervalIntegrable _ _)
        intro s hs
        exact (norm_evolve_of_logarithmic_bound A hA (sub_nonneg.mpr hs.2) _).trans
          (mul_le_mul_of_nonneg_left (hF s hs) (Real.exp_pos _).le)
      _ = _ := hInt
  rw [variation_of_constants A x f ht hx hODE hint]
  exact (norm_add_le _ _).trans (add_le_add (norm_evolve_of_logarithmic_bound A hA ht _) hConv)

/-- The stated forced bound converges to `F/α` for positive decay rate. -/
theorem forced_bound_tends_to_input_ratio {α F b : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => Real.exp (-α*t)*b + F/α*(1-Real.exp (-α*t))) atTop (𝓝 (F/α)) := by
  have hScale : Tendsto (fun t : ℝ => α*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hα).2 tendsto_id
  have he : Tendsto (fun t : ℝ => Real.exp (-α*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
  have hb : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
  have hF : Tendsto (fun _ : ℝ => F/α) atTop (𝓝 (F/α)) := tendsto_const_nhds
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [zero_mul,sub_zero,mul_one,zero_add] using (he.mul hb).add (hF.mul (h1.sub he))

end ForcedEvolution

end
end MathLibrary.LinearAlgebra.ResolventPseudospectra
