import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Circulant
import MathLibrary.LinearAlgebra.ChordalCompletion
import MathLibrary.LinearAlgebra.SchurHorn

/-!
# Maximum-determinant completion and inverse zeros

The real symmetric partial matrix has a fixed diagonal and a symmetric pattern of specified
entries. The maximizing domain includes all positive semidefinite completions, while the
inverse and logarithmic direction formulas are evaluated at positive definite matrices.
-/

open BigOperators Matrix Polynomial Set Filter Function
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

namespace MathLibrary.LinearAlgebra.MaximumDeterminantCompletion

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_one_add_smul_hasDerivAt_trace (A : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  let p : ℝ[X] := Matrix.det (1 + (X : ℝ[X]) • A.map C)
  have h_eval (t : ℝ) : p.eval t = (1 + t • A).det := by
    change (evalRingHom t) (Matrix.det (1 + (X : ℝ[X]) • A.map C)) = _
    rw [RingHom.map_det]
    change ((1 + (X : ℝ[X]) • A.map C).map (evalRingHom t)).det = _
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.smul_apply] <;> ring
  have hp := p.hasDerivAt 0
  change HasDerivAt (fun t : ℝ => p.eval t) (p.derivative.eval 0) 0 at hp
  simpa only [h_eval, p, Matrix.derivative_det_one_add_X_smul] using hp

/-- The determinant's derivative along a line through any nonsingular real matrix. -/
theorem det_direction_hasDerivAt {X : Matrix ι ι ℝ} (hX : IsUnit X.det) (H : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (X + t • H).det) (X.det * (X⁻¹ * H).trace) 0 := by
  let Z := X⁻¹ * H
  have hf (t : ℝ) : (X + t • H).det = X.det * (1 + t • Z).det := by
    rw [← Matrix.det_mul, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hX, one_mul]
  have h := (det_one_add_smul_hasDerivAt_trace Z).const_mul X.det
  simpa only [← hf, Z] using h

/-- The first logarithmic direction derivative in Theorem 30.1. -/
theorem logdet_direction_hasDerivAt {X : Matrix ι ι ℝ} (hX : X.PosDef) (H : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (X + t • H).det) (Matrix.trace (X⁻¹ * H)) 0 := by
  have hdet : IsUnit X.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  have hx : (X + (0 : ℝ) • H).det ≠ 0 := by simpa using hX.det_pos.ne'
  have h := (Real.hasDerivAt_log hx).comp (0 : ℝ) (det_direction_hasDerivAt hdet H)
  simpa [Function.comp_def, ← mul_assoc, hX.det_pos.ne'] using h

/-- A symmetric perturbation in two reciprocal off-diagonal slots. -/
def symmetricSlot (i j : ι) : Matrix ι ι ℝ := Matrix.single i j 1 + Matrix.single j i 1

omit [Fintype ι] in
private theorem symmetricSlot_hermitian (i j : ι) : (symmetricSlot i j).IsHermitian := by
  simp [symmetricSlot, Matrix.IsHermitian, add_comm]

/-- The actual logarithmic derivative at one free off-diagonal coordinate. -/
theorem logdet_off_diagonal_hasDerivAt {X : Matrix ι ι ℝ} (hX : X.PosDef) (i j : ι) :
    HasDerivAt (fun t : ℝ => Real.log (X + t • symmetricSlot i j).det) (2 * X⁻¹ i j) 0 := by
  have he : (X⁻¹ : Matrix ι ι ℝ) j i = X⁻¹ i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX.isHermitian.inv i) j
  have ht : Matrix.trace (X⁻¹ * symmetricSlot i j) = 2 * X⁻¹ i j := by
    rw [symmetricSlot, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_single,
      Matrix.trace_mul_single, he, two_mul]
    simp
  rw [← ht]
  exact logdet_direction_hasDerivAt hX _

/-- The mask of specified entries consists of all diagonals and the graph edges. -/
abbrev agrees (G : SimpleGraph ι) (A X : Matrix ι ι ℝ) : Prop :=
  MathLibrary.LinearAlgebra.ChordalCompletion.Completes G A X

/-- The domain used in Theorem 30.1 contains the singular feasible boundary. -/
def feasible (G : SimpleGraph ι) (A : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {X | X.PosSemidef ∧ agrees G A X}

/-- Inverse entries on free off-diagonal positions vanish. -/
def inverseZeros (G : SimpleGraph ι) (X : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → X⁻¹ i j = 0

omit [Fintype ι] [DecidableEq ι] in
private theorem hermitian_transpose {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.conjTranspose] using hA

omit [Fintype ι] [DecidableEq ι] in
/-- The second-order principal minor bounds each entry of a positive semidefinite matrix. -/
theorem abs_entry_le_sqrt_diagonal {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (i j : ι) :
    |X i j| ≤ Real.sqrt (X i i * X j j) := by
  let e : Fin 2 → ι := ![i, j]
  have hm := (hX.submatrix e).det_nonneg
  rw [Matrix.det_fin_two] at hm
  change 0 ≤ X i i * X j j - X i j * X j i at hm
  have hs : X j i = X i j := congr_fun (congr_fun (hermitian_transpose hX.isHermitian) i) j
  rw [hs] at hm
  apply Real.abs_le_sqrt
  simpa only [pow_two] using sub_nonneg.mp hm

omit [Fintype ι] [DecidableEq ι] in
private theorem isClosed_hermitian : IsClosed {X : Matrix ι ι ℝ | X.IsHermitian} := by
  have he : {X : Matrix ι ι ℝ | X.IsHermitian} =
      ⋂ i : ι, ⋂ j : ι, {X : Matrix ι ι ℝ | X j i = X i j} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · exact fun h i j => congr_fun (congr_fun (hermitian_transpose h) i) j
    · intro h
      change Xᴴ = X
      ext i j
      simpa [Matrix.conjTranspose_apply] using h i j
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

omit [DecidableEq ι] in
private theorem isClosed_posSemidefinite : IsClosed {X : Matrix ι ι ℝ | X.PosSemidef} := by
  have he : {X : Matrix ι ι ℝ | X.PosSemidef} =
      {X | X.IsHermitian} ∩ ⋂ x : ι → ℝ, {X : Matrix ι ι ℝ | 0 ≤ x ⬝ᵥ (X *ᵥ x)} := by
    ext X
    simp [Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [he]
  apply isClosed_hermitian.inter (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  change Continuous fun X : Matrix ι ι ℝ => ∑ i, x i * ∑ j, X i j * x j
  fun_prop

omit [DecidableEq ι] in
/-- The positive-semidefinite completion domain is compact because every diagonal is fixed. -/
theorem feasible_isCompact (G : SimpleGraph ι) (A : Matrix ι ι ℝ) : IsCompact (feasible G A) := by
  have hmask : IsClosed {X : Matrix ι ι ℝ | agrees G A X} := by
    have hm : {X : Matrix ι ι ℝ | agrees G A X} =
        ⋂ i : ι, ⋂ j : ι, ⋂ (_ : i = j ∨ G.Adj i j), {X : Matrix ι ι ℝ | X i j = A i j} := by
      ext X
      simp [agrees, MathLibrary.LinearAlgebra.ChordalCompletion.Completes]
    rw [hm]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  have hclosed : IsClosed (feasible G A) := isClosed_posSemidefinite.inter hmask
  let r (i j : ι) := Real.sqrt (A i i * A j j)
  let K : Set (Matrix ι ι ℝ) := Set.pi univ fun i => Set.pi univ fun j => Icc (-r i j) (r i j)
  have hc : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset hclosed ?_
  rintro X ⟨hX, ha⟩
  intro i _ j _
  apply abs_le.mp
  simpa only [r, ha i i (Or.inl rfl), ha j j (Or.inl rfl)] using abs_entry_le_sqrt_diagonal hX i j

/-- A positive definite feasible sample forces every determinant maximizer to be positive definite. -/
theorem exists_posDef_determinant_maximizer (G : SimpleGraph ι) (A : Matrix ι ι ℝ)
    (hne : ∃ X, X.PosDef ∧ agrees G A X) :
    ∃ X ∈ feasible G A, X.PosDef ∧ IsMaxOn Matrix.det (feasible G A) X := by
  obtain ⟨Y, hy, hyA⟩ := hne
  have hY : Y ∈ feasible G A := ⟨hy.posSemidef, hyA⟩
  have hd : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := by
    change Continuous fun M : Matrix ι ι ℝ => M.det
    simp only [Matrix.det_apply]
    fun_prop
  obtain ⟨X, hx, hmax⟩ := (feasible_isCompact G A).exists_isMaxOn ⟨Y, hY⟩ hd.continuousOn
  have hdet : 0 < X.det := hy.det_pos.trans_le (hmax hY)
  exact ⟨X, hx, hx.1.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hdet.ne')), hmax⟩


/-- Relative symmetric change of coordinates by the inverse positive square root. -/
def relativeDirection (X H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt X)⁻¹ * H * (CFC.sqrt X)⁻¹

private theorem root_posDef {X : Matrix ι ι ℝ} (hX : X.PosDef) : (CFC.sqrt X).PosDef :=
  hX.isStrictlyPositive.sqrt.posDef

private theorem root_sq {X : Matrix ι ι ℝ} (hX : X.PosDef) : CFC.sqrt X * CFC.sqrt X = X :=
  CFC.sqrt_mul_sqrt_self _ hX.posSemidef.nonneg

private theorem sqrt_inv_cancel_of_posDef {X : Matrix ι ι ℝ} (hX : X.PosDef) :
    CFC.sqrt X * (CFC.sqrt X)⁻¹ = 1 ∧ (CFC.sqrt X)⁻¹ * CFC.sqrt X = 1 := by
  have hU := isUnit_iff_ne_zero.mpr (root_posDef hX).det_pos.ne'
  exact ⟨Matrix.mul_nonsing_inv _ hU, Matrix.nonsing_inv_mul _ hU⟩

private theorem relative_hermitian {X H : Matrix ι ι ℝ} (hX : X.PosDef) (hH : H.IsHermitian) :
    (relativeDirection X H).IsHermitian := by
  rw [Matrix.IsHermitian, relativeDirection, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hH.eq, (root_posDef hX).isHermitian.inv.eq, mul_assoc]

private theorem undo_relative_direction {X : Matrix ι ι ℝ} (hX : X.PosDef) (H : Matrix ι ι ℝ) :
    CFC.sqrt X * relativeDirection X H * CFC.sqrt X = H := by
  let S := CFC.sqrt X
  obtain ⟨hS, hS'⟩ := sqrt_inv_cancel_of_posDef hX
  change S * (S⁻¹ * H * S⁻¹) * S = H
  calc
    _ = (S * S⁻¹) * H * (S⁻¹ * S) := by noncomm_ring
    _ = _ := by rw [show S * S⁻¹ = 1 from hS, show S⁻¹ * S = 1 from hS', one_mul, mul_one]

private theorem line_eq_congruence {X : Matrix ι ι ℝ} (hX : X.PosDef) (H : Matrix ι ι ℝ) (t : ℝ) :
    X + t • H = CFC.sqrt X * (1 + t • relativeDirection X H) * CFC.sqrt X := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    root_sq hX, undo_relative_direction hX]

private theorem affine_spectrum {Z : Matrix ι ι ℝ} (hZ : Z.IsHermitian) :
    ∃ (Q : Matrix ι ι ℝ), Q ∈ Matrix.orthogonalGroup ι ℝ ∧
      ∀ t : ℝ, (1 : Matrix ι ι ℝ) + t • Z =
        Q * Matrix.diagonal (fun i => 1 + t * hZ.eigenvalues i) * Qᵀ := by
  obtain ⟨Q, hQ, hdiag⟩ := SchurHorn.exists_orthogonal_diagonalization hZ
  refine ⟨Q, hQ, fun t => ?_⟩
  have he : Matrix.diagonal (fun i => 1 + t * hZ.eigenvalues i) =
      1 + t • Matrix.diagonal hZ.eigenvalues := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [he, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, ← hdiag]

private theorem isUnit_of_orthogonal {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) :
    IsUnit Q := ⟨⟨Q, Qᵀ, (Matrix.mem_orthogonalGroup_iff _ _).mp hQ,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ⟩, rfl⟩

/-- The exact local feasibility condition on a symmetric affine line. -/
theorem line_posDef_iff {X H : Matrix ι ι ℝ} (hX : X.PosDef) (hH : H.IsHermitian) (t : ℝ) :
    (X + t • H).PosDef ↔ ∀ i, 0 < 1 + t * (relative_hermitian hX hH).eigenvalues i := by
  rw [line_eq_congruence hX H t]
  have hS := root_posDef hX
  have ht : (CFC.sqrt X * (1 + t • relativeDirection X H) * CFC.sqrt X).PosDef ↔
      ((1 : Matrix ι ι ℝ) + t • relativeDirection X H).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, hS.isHermitian.eq] using
      hS.isUnit.posDef_star_right_conjugate_iff (x := 1 + t • relativeDirection X H)
  rw [ht]
  obtain ⟨Q, hQ, hd⟩ := affine_spectrum (relative_hermitian hX hH)
  rw [hd t, ← show star Q = Qᵀ by ext i j; simp]
  rw [(isUnit_of_orthogonal hQ).posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]

/-- Both signs of a sufficiently small symmetric perturbation preserve positive definiteness. -/
theorem eventually_posDef_line {X H : Matrix ι ι ℝ} (hX : X.PosDef) (hH : H.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (X + t • H).PosDef := by
  let f := (relative_hermitian hX hH).eigenvalues
  have hf (i : ι) : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * f i := by
    have h : ContinuousAt (fun t : ℝ => 1 + t * f i) 0 := by fun_prop
    exact h.eventually (lt_mem_nhds (show 0 < 1 + 0 * f i by simp))
  exact (Filter.eventually_all.mpr hf).mono fun t ht => (line_posDef_iff hX hH t).mpr ht

/-- Along a symmetric direction the determinant factors into affine scalar spectral terms. -/
theorem det_line_eq_prod {X H : Matrix ι ι ℝ} (hX : X.PosDef) (hH : H.IsHermitian) (t : ℝ) :
    (X + t • H).det = X.det * ∏ i, (1 + t * (relative_hermitian hX hH).eigenvalues i) := by
  obtain ⟨Q, hQ, hd⟩ := affine_spectrum (relative_hermitian hX hH)
  let S := CFC.sqrt X
  have hS : S.det * S.det = X.det := by rw [← Matrix.det_mul]; exact congr_arg Matrix.det (root_sq hX)
  have hQdet : Q.det * Qᵀ.det = 1 := by
    rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, Matrix.det_one]
  have hDdet : ((1 : Matrix ι ι ℝ) + t • relativeDirection X H).det =
      ∏ i, (1 + t * (relative_hermitian hX hH).eigenvalues i) := by
    rw [hd t, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, hQdet, one_mul]
  rw [line_eq_congruence hX H t, Matrix.det_mul, Matrix.det_mul, hDdet]
  change S.det * _ * S.det = _
  rw [mul_right_comm, hS]


private theorem logdet_line_eq_sum {X H : Matrix ι ι ℝ} (hX : X.PosDef) (hH : H.IsHermitian)
    (t : ℝ) (ht : ∀ i, 0 < 1 + t * (relative_hermitian hX hH).eigenvalues i) :
    Real.log (X + t • H).det = Real.log X.det +
      ∑ i, Real.log (1 + t * (relative_hermitian hX hH).eigenvalues i) := by
  rw [det_line_eq_prod hX hH t, Real.log_mul hX.det_pos.ne', Real.log_prod]
  · exact fun i _ => (ht i).ne'
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => (ht i).ne')

private theorem trace_relative_direction {X : Matrix ι ι ℝ} (hX : X.PosDef) (H : Matrix ι ι ℝ) :
    (relativeDirection X H).trace = (X⁻¹ * H).trace := by
  rw [relativeDirection, Matrix.trace_mul_cycle, ← Matrix.mul_inv_rev, root_sq hX]

/-- The strict supporting-plane inequality for the logarithmic determinant. -/
theorem logdet_lt_tangent {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) (hne : X ≠ Y) :
    Real.log Y.det < Real.log X.det + (X⁻¹ * (Y - X)).trace := by
  let H := Y - X
  have hH : H.IsHermitian := hY.isHermitian.sub hX.isHermitian
  let Z := relativeDirection X H
  let hZ := relative_hermitian hX hH
  have hYX : X + (1 : ℝ) • H = Y := by rw [one_smul]; dsimp [H]; abel
  have hpos (i : ι) : 0 < 1 + hZ.eigenvalues i := by
    have ht := (line_posDef_iff hX hH 1).mp (hYX.symm ▸ hY) i
    simpa [hZ] using ht
  have hneq : Z ≠ 0 := by
    intro hz
    have hz' := undo_relative_direction hX H
    change CFC.sqrt X * Z * CFC.sqrt X = H at hz'
    rw [hz, mul_zero, zero_mul] at hz'
    exact hne (sub_eq_zero.mp hz'.symm).symm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (mt hZ.eigenvalues_eq_zero_iff.mp hneq)
  have hsum : (∑ i, Real.log (1 + hZ.eigenvalues i)) < ∑ i, hZ.eigenvalues i := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · linarith only [Real.log_le_sub_one_of_pos (hpos i)]
    · have hj' : 1 + hZ.eigenvalues j ≠ 1 := fun he => hj (by simpa using add_left_cancel (he.trans (add_zero (1 : ℝ)).symm))
      linarith only [Real.log_lt_sub_one_of_pos (hpos j) hj']
  have htrace : (∑ i, hZ.eigenvalues i) = (X⁻¹ * H).trace := by
    simpa [trace_relative_direction hX H] using hZ.trace_eq_sum_eigenvalues.symm
  have hf := logdet_line_eq_sum hX hH 1 (fun i => by simpa using hpos i)
  rw [hYX] at hf
  rw [hf, ← htrace]
  simpa [hZ] using add_lt_add_left hsum (Real.log X.det)


/-- The logarithm of the determinant is strictly concave on the positive definite cone. -/
theorem logdet_strictConcaveOn :
    StrictConcaveOn ℝ {X : Matrix ι ι ℝ | X.PosDef} (fun X => Real.log X.det) := by
  have hconv : Convex ℝ {X : Matrix ι ι ℝ | X.PosDef} := by
    intro X hx Y hy a b ha hb hab
    rcases lt_or_eq_of_le ha with hap | rfl
    · exact (hx.smul hap).add_posSemidef (hy.posSemidef.smul hb)
    · have hb' : b = 1 := by linarith only [hab]
      simpa [hb'] using hy
  refine ⟨hconv, ?_⟩
  intro X hx Y hy hne a b ha hb hab
  let Z := a • X + b • Y
  have hz : Z.PosDef := hconv hx hy ha.le hb.le hab
  have hZX : Z - X = b • (Y - X) := by
    calc
      _ = Z - (a + b) • X := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub]; dsimp [Z]; abel
  have hZY : Z - Y = a • (X - Y) := by
    calc
      _ = Z - (a + b) • Y := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub]; dsimp [Z]; abel
  have hNX : Z ≠ X := by
    intro h
    have hz0 : b • (Y - X) = 0 := hZX.symm.trans (sub_eq_zero.mpr h)
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hz0).resolve_left hb.ne')).symm
  have hNY : Z ≠ Y := by
    intro h
    have hz0 : a • (X - Y) = 0 := hZY.symm.trans (sub_eq_zero.mpr h)
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hz0).resolve_left ha.ne'))
  have hX := mul_lt_mul_of_pos_left (logdet_lt_tangent hz hx hNX) ha
  have hY := mul_lt_mul_of_pos_left (logdet_lt_tangent hz hy hNY) hb
  have hzero : a • (X - Z) + b • (Y - Z) = 0 := by
    calc
      _ = Z - (a + b) • Z := by rw [smul_sub, smul_sub, add_smul]; dsimp [Z]; abel
      _ = _ := by rw [hab, one_smul, sub_self]
  have htrace : a * (Z⁻¹ * (X - Z)).trace + b * (Z⁻¹ * (Y - Z)).trace = 0 := by
    calc
      _ = (Z⁻¹ * (a • (X - Z) + b • (Y - Z))).trace := by
        simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      _ = _ := by rw [hzero, mul_zero, Matrix.trace_zero]
  have hcoeff : a*Real.log Z.det + b*Real.log Z.det = Real.log Z.det := by rw [← add_mul, hab, one_mul]
  change a * Real.log X.det + b * Real.log Y.det < Real.log Z.det
  linarith only [hX, hY, htrace, hcoeff]

omit [Fintype ι] in
private theorem symmetricSlot_agrees_zero {G : SimpleGraph ι} {i j : ι}
    (hij : i ≠ j) (hn : ¬ G.Adj i j) : agrees G 0 (symmetricSlot i j) := by
  intro k l hl
  have h₁ : ¬ (i = k ∧ j = l) := by rintro ⟨rfl, rfl⟩; exact hl.elim hij hn
  have h₂ : ¬ (j = k ∧ i = l) := by
    rintro ⟨rfl, rfl⟩
    exact hl.elim (Ne.symm hij) (fun ha => hn ha.symm)
  simp [symmetricSlot, h₁, h₂]

/-- An interior determinant maximum makes every free inverse entry vanish. -/
theorem inverseZeros_of_isMaxOn {G : SimpleGraph ι} {A X : Matrix ι ι ℝ}
    (hX : X.PosDef) (ha : agrees G A X) (hmax : IsMaxOn Matrix.det (feasible G A) X) :
    inverseZeros G X := by
  intro i j hij hn
  let H := symmetricSlot i j
  have h0 : agrees G 0 H := symmetricSlot_agrees_zero hij hn
  have hloc : IsLocalMax (fun t : ℝ => Real.log (X + t • H).det) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, Real.log (X + t • H).det ≤ Real.log (X + (0 : ℝ) • H).det
    filter_upwards [eventually_posDef_line hX (symmetricSlot_hermitian i j)] with t ht
    have hagree : agrees G A (X + t • H) := by
      intro k l hk
      have hh : H k l = 0 := h0 k l hk
      simp [Matrix.smul_apply, ha k l hk, hh]
    have hle : (X + t • H).det ≤ X.det := hmax (show X + t • H ∈ feasible G A from
      ⟨ht.posSemidef, hagree⟩)
    simpa using Real.log_le_log ht.det_pos hle
  have hz := hloc.hasDerivAt_eq_zero (logdet_off_diagonal_hasDerivAt hX i j)
  linarith

private theorem trace_free_direction_eq_zero {G : SimpleGraph ι} {A X Y : Matrix ι ι ℝ}
    (hx : agrees G A X) (hy : agrees G A Y) (hz : inverseZeros G X) :
    (X⁻¹ * (Y - X)).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i ∨ G.Adj j i
  · rw [hx j i hj, hy j i hj, sub_self, mul_zero]
  · have hn : i ≠ j := fun h => hj (Or.inl h.symm)
    have ha : ¬ G.Adj i j := fun h => hj (Or.inr h.symm)
    rw [hz i j hn ha, zero_mul]

/-- Inverse zeros imply strict improvement over every other positive-semidefinite completion. -/
theorem det_lt_of_inverseZeros {G : SimpleGraph ι} {A X Y : Matrix ι ι ℝ}
    (hX : X.PosDef) (hx : agrees G A X) (hz : inverseZeros G X)
    (hY : Y ∈ feasible G A) (hne : X ≠ Y) : Y.det < X.det := by
  by_cases hp : Y.PosDef
  · have ht := logdet_lt_tangent hX hp hne
    rw [trace_free_direction_eq_zero hx hY.2 hz, add_zero] at ht
    exact (Real.log_lt_log_iff hp.det_pos hX.det_pos).mp ht
  · have h0 : Y.det = 0 := by
      by_contra hh
      exact hp (hY.1.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hh)))
    rw [h0]
    exact hX.det_pos

/-- The inverse-zero optimality equivalence for a positive definite completion in Theorem 30.1. -/
theorem isMaxOn_det_iff_inverseZeros {G : SimpleGraph ι} {A X : Matrix ι ι ℝ}
    (hX : X.PosDef) (hx : agrees G A X) :
    IsMaxOn Matrix.det (feasible G A) X ↔ inverseZeros G X := by
  constructor
  · exact inverseZeros_of_isMaxOn hX hx
  · intro hz Y hy
    rcases eq_or_ne X Y with rfl | hne
    · change X.det ≤ X.det
      exact le_rfl
    · exact (det_lt_of_inverseZeros hX hx hz hy hne).le

/-- Theorem 30.1. If a positive definite completion exists, the determinant has a unique
maximizer on the whole positive-semidefinite feasible set, and that maximizer is positive definite. -/
theorem existsUnique_maximum_determinant_completion (G : SimpleGraph ι) (A : Matrix ι ι ℝ)
    (hne : ∃ X, X.PosDef ∧ agrees G A X) :
    (∃! X, X ∈ feasible G A ∧ IsMaxOn Matrix.det (feasible G A) X) ∧
      ∀ X ∈ feasible G A, IsMaxOn Matrix.det (feasible G A) X → X.PosDef := by
  obtain ⟨X, hx, hp, hm⟩ := exists_posDef_determinant_maximizer G A hne
  have hz := inverseZeros_of_isMaxOn hp hx.2 hm
  have huniq (Y : Matrix ι ι ℝ) (hy : Y ∈ feasible G A)
      (hmy : IsMaxOn Matrix.det (feasible G A) Y) : Y = X := by
    by_contra! h
    exact not_le_of_gt (det_lt_of_inverseZeros hp hx.2 hz hy h.symm) (hmy hx)
  exact ⟨⟨X, ⟨hx, hm⟩, fun Y hY => huniq Y hY.1 hY.2⟩,
    fun Y hy hmy => huniq Y hy hmy ▸ hp⟩


private theorem trace_pow_two_eq_sum_eigenvalues_sq {Z : Matrix ι ι ℝ} (hZ : Z.IsHermitian) :
    (Z ^ 2).trace = ∑ i, hZ.eigenvalues i ^ 2 := by
  obtain ⟨Q, hQ, hdiag⟩ := SchurHorn.exists_orthogonal_diagonalization hZ
  let D := Matrix.diagonal hZ.eigenvalues
  have hleft := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hdiag' : Z = Q * D * Qᵀ := hdiag
  have hsq : Z ^ 2 = Q * (D * D) * Qᵀ := by
    calc
      Z ^ 2 = (Q * D * (Qᵀ * Q)) * D * Qᵀ := by rw [pow_two, hdiag']; noncomm_ring
      _ = _ := by rw [hleft, mul_one, mul_assoc Q D D]
  rw [hsq, Matrix.trace_mul_cycle, ← mul_assoc, hleft, one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]

private theorem hasDerivAt_one_add_mul (x t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + s*x) x t := by
  simpa using ((hasDerivAt_id t).mul_const x).const_add 1

omit [DecidableEq ι] in
private theorem eventually_positive_spectral_line (μ : ι → ℝ) (t : ℝ)
    (ht : ∀ i, 0 < 1 + t * μ i) : ∀ᶠ s : ℝ in 𝓝 t, ∀ i, 0 < 1 + s * μ i := by
  apply Filter.eventually_all.mpr
  intro i
  have h : ContinuousAt (fun s : ℝ => 1 + s * μ i) t := by fun_prop
  exact h.eventually (lt_mem_nhds (ht i))

/-- The exact second logarithmic direction derivative in Theorem 30.1. -/
theorem logdet_direction_second_hasDerivAt {X H : Matrix ι ι ℝ} (hX : X.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (deriv fun t : ℝ => Real.log (X + t • H).det)
      (-(relativeDirection X H ^ 2).trace) 0 := by
  let μ := (relative_hermitian hX hH).eigenvalues
  let f (t : ℝ) := Real.log (X + t • H).det
  let g (t : ℝ) := ∑ i, (1 + t * μ i)⁻¹ * μ i
  have hlocal (t : ℝ) (ht : ∀ i, 0 < 1 + t * μ i) : HasDerivAt f (g t) t := by
    have hh (i : ι) : HasDerivAt (fun s : ℝ => Real.log (1 + s * μ i)) ((1 + t*μ i)⁻¹ * μ i) t := by
      exact (Real.hasDerivAt_log (ht i).ne').comp t (hasDerivAt_one_add_mul (μ i) t)
    have hs : HasDerivAt (fun s : ℝ => Real.log X.det + ∑ i, Real.log (1 + s * μ i)) (g t) t :=
      (HasDerivAt.fun_sum (fun i _ => hh i)).const_add _
    apply hs.congr_of_eventuallyEq
    exact (eventually_positive_spectral_line μ t ht).mono fun s hs => logdet_line_eq_sum hX hH s hs
  have he : deriv f =ᶠ[𝓝 0] g :=
    (eventually_positive_spectral_line μ 0 (by simp)).mono fun t ht => (hlocal t ht).deriv
  have hg (i : ι) :
      HasDerivAt (fun s : ℝ => (1 + s * μ i)⁻¹ * μ i) (-(μ i ^ 2)) 0 := by
    have hh := ((hasDerivAt_one_add_mul (μ i) 0).inv (by simp)).mul_const (μ i)
    simpa [pow_two, neg_mul] using hh
  have hsum : HasDerivAt g (∑ i, -(μ i ^ 2)) 0 := HasDerivAt.fun_sum fun i _ => hg i
  have hres := hsum.congr_of_eventuallyEq he
  rw [Finset.sum_neg_distrib] at hres
  simpa only [f, ← trace_pow_two_eq_sum_eigenvalues_sq (relative_hermitian hX hH), μ] using hres

/-- In a nonzero symmetric direction the second logarithmic derivative is strictly negative. -/
theorem logdet_direction_second_neg {X H : Matrix ι ι ℝ} (hX : X.PosDef) (hH : H.IsHermitian)
    (hn : H ≠ 0) : -(relativeDirection X H ^ 2).trace < 0 := by
  let Z := relativeDirection X H
  let hZ := relative_hermitian hX hH
  have hne : Z ≠ 0 := by
    intro hz
    have hh := undo_relative_direction hX H
    change CFC.sqrt X * Z * CFC.sqrt X = H at hh
    rw [hz, mul_zero, zero_mul] at hh
    exact hn hh.symm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (mt hZ.eigenvalues_eq_zero_iff.mp hne)
  have hj' : 0 < hZ.eigenvalues j ^ 2 := sq_pos_of_ne_zero hj
  have hs : hZ.eigenvalues j ^ 2 ≤ ∑ i, hZ.eigenvalues i ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (hZ.eigenvalues i)) (Finset.mem_univ j)
  rw [trace_pow_two_eq_sum_eigenvalues_sq hZ]
  linarith only [hj', hs]


/-- Add one vertex with prescribed diagonal `d` and column `z` to the lower right block `Y`. -/
def border (Y : Matrix ι ι ℝ) (d : ℝ) (z : ι → ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => d) (Matrix.replicateRow Unit z) (Matrix.replicateCol Unit z) Y

/-- The quadratic form that appears in a one-vertex Schur complement. -/
def inverseQuadratic (Y : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := z ⬝ᵥ (Y⁻¹ *ᵥ z)

private theorem border_schur_block (Y : Matrix ι ι ℝ) (d : ℝ) (z : ι → ℝ) :
    (Matrix.of (fun _ _ : Unit => d)) - Matrix.replicateRow Unit z * Y⁻¹ * Matrix.replicateCol Unit z =
      Matrix.diagonal (fun _ : Unit => d - inverseQuadratic Y z) := by
  have hc : Y⁻¹ * Matrix.replicateCol Unit z = Matrix.replicateCol Unit (Y⁻¹ *ᵥ z) := rfl
  rw [Matrix.mul_assoc, hc]
  ext i j
  cases i; cases j
  simp [Matrix.replicateRow_mul_replicateCol_apply, inverseQuadratic]

/-- Apply the standard block determinant identity to the actual one-vertex matrix. -/
theorem border_det {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (d : ℝ) (z : ι → ℝ) :
    (border Y d z).det = Y.det * (d - inverseQuadratic Y z) := by
  letI := hY.isUnit.invertible
  have he : (Matrix.diagonal fun _ : Unit => d - inverseQuadratic Y z).det =
      d - inverseQuadratic Y z := by rw [Matrix.det_unique, Matrix.diagonal_apply_eq]
  rw [border, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, border_schur_block, he]

/-- Strictly positive Schur slack is precisely positive-definite feasibility of the new vertex. -/
theorem border_posDef_iff {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (d : ℝ) (z : ι → ℝ) :
    (border Y d z).PosDef ↔ 0 < d - inverseQuadratic Y z := by
  letI := hY.isUnit.invertible
  have hpsd : (border Y d z).PosSemidef ↔ 0 ≤ d - inverseQuadratic Y z := by
    rw [border, ← show (Matrix.replicateRow Unit z)ᴴ = Matrix.replicateCol Unit z by
      rw [Matrix.conjTranspose_replicateRow]; rfl]
    rw [Matrix.PosDef.fromBlocks₂₂ _ _ hY]
    have he : (Matrix.replicateRow Unit z)ᴴ = Matrix.replicateCol Unit z := by
      rw [Matrix.conjTranspose_replicateRow]; rfl
    rw [he, border_schur_block, Matrix.posSemidef_diagonal_iff]
    simp
  constructor
  · intro h
    have hd := h.det_pos
    rw [border_det hY] at hd
    exact pos_of_mul_pos_right hd hY.det_pos.le
  · intro h
    have hd : (border Y d z).det ≠ 0 := by
      rw [border_det hY]
      exact (mul_pos hY.det_pos h).ne'
    exact (hpsd.mpr h.le).posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))

/-- The principal block on the specified neighbors. -/
def neighborBlock (Y : Matrix ι ι ℝ) (N : Finset ι) : Matrix N N ℝ :=
  Y.submatrix Subtype.val Subtype.val

/-- The extension of a column on the specified coordinates by zero. -/
def extendZero (N : Finset ι) (b : N → ℝ) (i : ι) : ℝ :=
  if hi : i ∈ N then b ⟨i, hi⟩ else 0

private theorem dotProduct_extendZero (N : Finset ι) (u : ι → ℝ) (b : N → ℝ) :
    u ⬝ᵥ extendZero N b = (fun i : N => u i) ⬝ᵥ b := by
  change (∑ i, u i * extendZero N b i) = ∑ i : N, u i * b i
  calc
    _ = ∑ i ∈ N, u i * extendZero N b i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ N) fun i _ hi => by simp [extendZero, hi]
    _ = ∑ i : N, u i * extendZero N b i := Finset.sum_subtype N (fun _ => Iff.rfl) _
    _ = _ := Finset.sum_congr rfl fun i _ => by simp [extendZero, i.property]

private theorem mulVec_extendZero_subtype (Y : Matrix ι ι ℝ) (N : Finset ι) (b : N → ℝ) (i : N) :
    (Y *ᵥ extendZero N b) i = (neighborBlock Y N *ᵥ b) i := dotProduct_extendZero N (Y i) b

private theorem neighborBlock_posDef {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (N : Finset ι) :
    (neighborBlock Y N).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hY.isHermitian.submatrix _)
  intro x hx
  have hx' : extendZero N x ≠ 0 := by
    intro he
    apply hx
    funext i
    simpa [extendZero, i.property] using congr_fun he i.val
  have he := hY.re_dotProduct_pos hx'
  change 0 < extendZero N x ⬝ᵥ (Y *ᵥ extendZero N x) at he
  change 0 < x ⬝ᵥ (neighborBlock Y N *ᵥ x)
  rw [dotProduct_comm, dotProduct_extendZero] at he
  simpa only [mulVec_extendZero_subtype, dotProduct_comm] using he

/-- The optimal new column `Y[:,N] B⁻¹ b`, using the zero extension of the neighbor coefficients. -/
def optimalColumn (Y : Matrix ι ι ℝ) (N : Finset ι) (b : N → ℝ) : ι → ℝ :=
  Y *ᵥ extendZero N ((neighborBlock Y N)⁻¹ *ᵥ b)

/-- The constructed column has the prescribed entries. -/
theorem optimalColumn_neighbors {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (N : Finset ι) (b : N → ℝ)
    (i : N) : optimalColumn Y N b i = b i := by
  have hB := neighborBlock_posDef hY N
  rw [optimalColumn, mulVec_extendZero_subtype, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.one_mulVec]

private theorem symmetric_inverse_pairing {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (v w : ι → ℝ) :
    v ⬝ᵥ (Y⁻¹ *ᵥ w) = w ⬝ᵥ (Y⁻¹ *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hermitian_transpose hY.isHermitian.inv, dotProduct_comm]

/-- The exact quadratic decomposition in the proof of Theorem 30.2. -/
theorem optimalColumn_quadratic_decomposition {Y : Matrix ι ι ℝ} (hY : Y.PosDef)
    (N : Finset ι) (b : N → ℝ) (z : ι → ℝ) (hz : ∀ i : N, z i = b i) :
    inverseQuadratic Y z = inverseQuadratic (neighborBlock Y N) b +
      inverseQuadratic Y (z - optimalColumn Y N b) := by
  let q := (neighborBlock Y N)⁻¹ *ᵥ b
  let z₀ := optimalColumn Y N b
  let w := z - z₀
  have hInv : Y⁻¹ *ᵥ z₀ = extendZero N q := by
    change Y⁻¹ *ᵥ (Y *ᵥ extendZero N q) = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hY.det_pos.ne'),
      Matrix.one_mulVec]
  have horth : w ⬝ᵥ (Y⁻¹ *ᵥ z₀) = 0 := by
    rw [hInv, dotProduct_extendZero]
    refine Finset.sum_eq_zero fun i _ => ?_
    change (z i - z₀ i) * q i = 0
    rw [hz i, show z₀ i = b i from optimalColumn_neighbors hY N b i, sub_self, zero_mul]
  have hval : z₀ ⬝ᵥ (Y⁻¹ *ᵥ z₀) = inverseQuadratic (neighborBlock Y N) b := by
    rw [hInv, dotProduct_extendZero]
    change (fun i : N => z₀ i) ⬝ᵥ q = b ⬝ᵥ q
    rw [show (fun i : N => z₀ i) = b from funext (optimalColumn_neighbors hY N b)]
  have hsum : z = z₀ + w := by dsimp [w]; abel
  conv_lhs => rw [hsum, inverseQuadratic, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
  rw [hval, ← symmetric_inverse_pairing hY w z₀, horth, add_zero, zero_add]
  rfl

private theorem inverseQuadratic_pos {Y : Matrix ι ι ℝ} (hY : Y.PosDef) {z : ι → ℝ}
    (hz : z ≠ 0) : 0 < inverseQuadratic Y z := hY.inv.re_dotProduct_pos hz

/-- Theorem 30.2. If the specified block has positive Schur slack, the best added column is
feasible and its determinant is the lower block determinant times the fixed neighbor slack. -/
theorem optimalColumn_spec {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (N : Finset ι) (b : N → ℝ) (d : ℝ)
    (hd : 0 < d - inverseQuadratic (neighborBlock Y N) b) :
    (border Y d (optimalColumn Y N b)).PosDef ∧
      (border Y d (optimalColumn Y N b)).det = Y.det * (d - inverseQuadratic (neighborBlock Y N) b) ∧
      ∀ z : ι → ℝ, (∀ i : N, z i = b i) → z ≠ optimalColumn Y N b →
        (border Y d z).det < (border Y d (optimalColumn Y N b)).det := by
  let z₀ := optimalColumn Y N b
  have hval : inverseQuadratic Y z₀ = inverseQuadratic (neighborBlock Y N) b := by
    have hh := optimalColumn_quadratic_decomposition hY N b z₀ (optimalColumn_neighbors hY N b)
    have hzero : inverseQuadratic Y (0 : ι → ℝ) = 0 := by simp [inverseQuadratic]
    simpa only [z₀, sub_self, hzero, add_zero] using hh
  have hd₀ : (border Y d z₀).det = Y.det * (d - inverseQuadratic (neighborBlock Y N) b) := by
    rw [border_det hY, hval]
  refine ⟨(border_posDef_iff hY d z₀).mpr (hval.symm ▸ hd), hd₀, fun z hz hne => ?_⟩
  rw [border_det hY, hd₀, optimalColumn_quadratic_decomposition hY N b z hz]
  exact mul_lt_mul_of_pos_left (by linarith only [inverseQuadratic_pos hY (sub_ne_zero.mpr hne)]) hY.det_pos

/-- With no neighbors, the optimal new column is zero and the new determinant factor is `d`. -/
theorem optimalColumn_empty {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (b : (∅ : Finset ι) → ℝ) (d : ℝ) :
    optimalColumn Y ∅ b = 0 ∧ (border Y d (optimalColumn Y ∅ b)).det = Y.det * d := by
  have h0 : optimalColumn Y ∅ b = 0 := by
    rw [optimalColumn]
    have he : extendZero ∅ ((neighborBlock Y ∅)⁻¹ *ᵥ b) = 0 := by ext i; simp [extendZero]
    rw [he, Matrix.mulVec_zero]
  exact ⟨h0, by simp [h0, border_det hY, inverseQuadratic]⟩

/-- The optimal bordering determinant separates from the remainder of the optimization when the
neighbor principal block is fixed. -/
theorem optimalBorder_det_le_iff {Y Z : Matrix ι ι ℝ} (hY : Y.PosDef) (hZ : Z.PosDef)
    (N : Finset ι) (b : N → ℝ) (d : ℝ) (hblock : neighborBlock Y N = neighborBlock Z N)
    (hd : 0 < d - inverseQuadratic (neighborBlock Y N) b) :
    (border Y d (optimalColumn Y N b)).det ≤ (border Z d (optimalColumn Z N b)).det ↔
      Y.det ≤ Z.det := by
  rw [(optimalColumn_spec hY N b d hd).2.1,
    (optimalColumn_spec hZ N b d (hblock ▸ hd)).2.1, ← hblock]
  exact ⟨fun h => le_of_mul_le_mul_right h hd, fun h => mul_le_mul_of_nonneg_right h hd.le⟩


private theorem covariance_factor {L T : Matrix ι ι ℝ} (hTL : T * L = 1)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    (L * Matrix.diagonal d * Lᵀ).PosDef ∧
    (L * Matrix.diagonal d * Lᵀ)⁻¹ = Tᵀ * Matrix.diagonal (fun i => (d i)⁻¹) * T := by
  have hLT := mul_eq_one_comm.mp hTL
  have hL : IsUnit L := ⟨⟨L, T, hLT, hTL⟩, rfl⟩
  have hinv : L⁻¹ = T := Matrix.inv_eq_left_inv hTL
  constructor
  · have hh : Matrix.PosDef (L * Matrix.diagonal d * star L) :=
      hL.posDef_star_right_conjugate_iff.mpr (Matrix.posDef_diagonal_iff.mpr hd)
    have hs : star L = Lᵀ := by ext i j; simp
    rwa [hs] at hh
  · have hdiag : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst j
        simp [(hd i).ne']
      · simp [h]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, hinv,
      hdiag, mul_assoc]

private theorem covariance_factor_det {L : Matrix ι ι ℝ} (hL : L.det = 1) (d : ι → ℝ) :
    (L * Matrix.diagonal d * Lᵀ).det = ∏ i, d i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL, one_mul, mul_one,
    Matrix.det_diagonal]

/-- The unit-diagonal three-vertex covariance having the two specified edge entries. -/
def pathThree (r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, r, r*s; r, 1, s; r*s, s, 1]

attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.cons_val_two
  Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

private theorem one_sub_sq_pos_of_abs_lt_one {r : ℝ} (h : |r| < 1) : 0 < 1 - r ^ 2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  have hh : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- The three-point path example has missing entry `r*s`; its inverse vanishes off the path. -/
theorem pathThree_maximum {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) :
    (pathThree r s).PosDef ∧ (pathThree r s).det = (1 - r ^ 2) * (1 - s ^ 2) ∧
      (pathThree r s)⁻¹ 0 2 = 0 ∧
      IsMaxOn Matrix.det (feasible (SimpleGraph.pathGraph 3) (pathThree r s)) (pathThree r s) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; r, 1, 0; r*s, s, 1]
  let T : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -r, 1, 0; 0, -s, 1]
  let d : Fin 3 → ℝ := ![1, 1-r^2, 1-s^2]
  have hTL : T * L = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [T, L, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> norm_num
    all_goals ring
  have hd (i : Fin 3) : 0 < d i := by
    fin_cases i
    · norm_num [d]
    · exact one_sub_sq_pos_of_abs_lt_one hr
    · exact one_sub_sq_pos_of_abs_lt_one hs
  have hL : L.det = 1 := by norm_num [L, Matrix.det_fin_three]
  have hfactor : L * Matrix.diagonal d * Lᵀ = pathThree r s := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [L, d, pathThree, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> norm_num
    all_goals ring
  obtain ⟨hP, hinv⟩ := covariance_factor hTL d hd
  rw [hfactor] at hP hinv
  have hdet := covariance_factor_det hL d
  rw [hfactor] at hdet
  have hz₂ : (pathThree r s)⁻¹ 0 2 = 0 := by
    rw [hinv, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, T, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hz₁ : (pathThree r s)⁻¹ 2 0 = 0 := by
    exact (congr_fun (congr_fun (hermitian_transpose hP.isHermitian.inv) 0) 2).trans hz₂
  refine ⟨hP, by simpa [d, Fin.prod_univ_three] using hdet, hz₂, ?_⟩
  apply (isMaxOn_det_iff_inverseZeros hP (fun _ _ _ => rfl)).mpr
  intro i j hn hna
  fin_cases i <;> fin_cases j <;> norm_num [SimpleGraph.pathGraph_adj] at *
  · exact hz₂
  · exact hz₁

/-- Exercise 30.1. The missing entry, determinant, and actual inverse cofactor for the supplied
three-point path. -/
theorem exercise01_path_three :
    let X := pathThree (3/5) (4/5)
    IsMaxOn Matrix.det (feasible (SimpleGraph.pathGraph 3) X) X ∧ X 0 2 = 12/25 ∧ X.det = 144/625 ∧
      (X.submatrix (Fin.succAbove 2) (Fin.succAbove 0)).det = 0 ∧ X⁻¹ 0 2 = 0 := by
  let X := pathThree (3/5) (4/5)
  obtain ⟨hP, hdet, _, hmax⟩ := pathThree_maximum (r := 3/5) (s := 4/5) (by norm_num) (by norm_num)
  have hminor : (X.submatrix (Fin.succAbove 2) (Fin.succAbove 0)).det = 0 := by
    have he : X.submatrix (Fin.succAbove 2) (Fin.succAbove 0) = !![3/5, 12/25; 1, 4/5] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [X, pathThree, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
    rw [he, Matrix.det_fin_two]
    norm_num
  have hInv : X⁻¹ 0 2 = 0 := by
    rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), Matrix.smul_apply,
      Matrix.adjugate_fin_succ_eq_det_submatrix, hminor, mul_zero, smul_zero]
  exact ⟨hmax, by norm_num [X, pathThree], by norm_num at hdet ⊢; exact hdet, hminor, hInv⟩


private theorem det_four_lower (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : L.BlockTriangular OrderDual.toDual) (hdiag : ∀ i, L i i = 1) : L.det = 1 := by
  rw [Matrix.det_of_lowerTriangular L hL]
  simp [hdiag]

/-- Exercise 30.2. The four-point path with the three stated edge entries. -/
theorem exercise02_path_four :
    let X : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 1/2, -1/6, -1/15; 1/2, 1, -1/3, -2/15;
         -1/6, -1/3, 1, 2/5; -1/15, -2/15, 2/5, 1]
    X.PosDef ∧ IsMaxOn Matrix.det (feasible (SimpleGraph.pathGraph 4) X) X ∧
      X 0 3 = -1/15 ∧ X.det = 14/25 ∧ X⁻¹ 1 1 = 35/24 ∧ X⁻¹ 1 2 = 3/8 := by
  let X : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 1/2, -1/6, -1/15; 1/2, 1, -1/3, -2/15;
       -1/6, -1/3, 1, 2/5; -1/15, -2/15, 2/5, 1]
  let L : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 1/2, 1, 0, 0; -1/6, -1/3, 1, 0; -1/15, -2/15, 2/5, 1]
  let T : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; -1/2, 1, 0, 0; 0, 1/3, 1, 0; 0, 0, -2/5, 1]
  let d : Fin 4 → ℝ := ![1, 3/4, 8/9, 21/25]
  have hTL : T * L = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [T, L, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;> norm_num
  have hd (i : Fin 4) : 0 < d i := by fin_cases i <;> norm_num [d]
  have hL : L.det = 1 := by
    apply det_four_lower L
    · intro i j hij
      change i.val < j.val at hij
      fin_cases i <;> fin_cases j <;> first | rfl | (dsimp at hij; exact False.elim (by omega))
    · intro i; fin_cases i <;> rfl
  have hfactor : L * Matrix.diagonal d * Lᵀ = X := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [L, d, X, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num
  obtain ⟨hP, hinv⟩ := covariance_factor hTL d hd
  rw [hfactor] at hP hinv
  have hdet := covariance_factor_det hL d
  rw [hfactor] at hdet
  let J : Matrix (Fin 4) (Fin 4) ℝ :=
    !![4/3, -2/3, 0, 0; -2/3, 35/24, 3/8, 0; 0, 3/8, 221/168, -10/21; 0, 0, -10/21, 25/21]
  have hj : X⁻¹ = J := by
    rw [hinv]
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [J, T, d, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num
  have hmax : IsMaxOn Matrix.det (feasible (SimpleGraph.pathGraph 4) X) X := by
    apply (isMaxOn_det_iff_inverseZeros hP (fun _ _ _ => rfl)).mpr
    intro i j hne hna
    rw [hj]
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact False.elim (hne rfl) | exact False.elim (hna (by rw [SimpleGraph.pathGraph_adj]; decide))
  change X.PosDef ∧ IsMaxOn Matrix.det (feasible (SimpleGraph.pathGraph 4) X) X ∧ _
  refine ⟨hP, hmax, rfl, ?_, ?_, ?_⟩
  · norm_num [d, Fin.prod_univ_four] at hdet
    exact hdet
  · rw [hj]; rfl
  · rw [hj]; rfl

/-- The constraint graph for two triangles sharing their first two vertices. -/
def diamondGraph : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => i.val < 2 ∨ j.val < 2

set_option maxHeartbeats 600000 in
/-- Exercise 30.3. The shared-block example, with the exact optimal entry and determinant. -/
theorem exercise03_shared_triangles :
    let X : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 1/2, 1/2, 0; 1/2, 1, 0, 1/2; 1/2, 0, 1, -1/6; 0, 1/2, -1/6, 1]
    X.PosDef ∧ IsMaxOn Matrix.det (feasible diamondGraph X) X ∧ X 2 3 = -1/6 ∧ X.det = 1/3 := by
  let X : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 1/2, 1/2, 0; 1/2, 1, 0, 1/2; 1/2, 0, 1, -1/6; 0, 1/2, -1/6, 1]
  let L : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 1/2, 1, 0, 0; 1/2, -1/3, 1, 0; 0, 2/3, 0, 1]
  let T : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; -1/2, 1, 0, 0; -2/3, 1/3, 1, 0; 1/3, -2/3, 0, 1]
  let d : Fin 4 → ℝ := ![1, 3/4, 2/3, 2/3]
  have hTL : T * L = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [T, L, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;> norm_num
  have hd (i : Fin 4) : 0 < d i := by fin_cases i <;> norm_num [d]
  have hL : L.det = 1 := by
    apply det_four_lower L
    · intro i j hij
      change i.val < j.val at hij
      fin_cases i <;> fin_cases j <;> first | rfl | (dsimp at hij; exact False.elim (by omega))
    · intro i; fin_cases i <;> rfl
  have hfactor : L * Matrix.diagonal d * Lᵀ = X := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [L, d, X, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num
  obtain ⟨hP, hinv⟩ := covariance_factor hTL d hd
  rw [hfactor] at hP hinv
  have hdet := covariance_factor_det hL d
  rw [hfactor] at hdet
  have hz₂ : X⁻¹ 2 3 = 0 := by
    rw [hinv, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, T, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hz₃ : X⁻¹ 3 2 = 0 := by
    exact (congr_fun (congr_fun (hermitian_transpose hP.isHermitian.inv) 2) 3).trans hz₂
  change X.PosDef ∧ IsMaxOn Matrix.det (feasible diamondGraph X) X ∧ _
  refine ⟨hP, (isMaxOn_det_iff_inverseZeros hP (fun _ _ _ => rfl)).mpr ?_, rfl, ?_⟩
  · intro i j hne hna
    fin_cases i <;> fin_cases j <;>
      first | exact hz₂ | exact hz₃ | exact False.elim (hne rfl) |
        exact False.elim (hna (by rw [diamondGraph, SimpleGraph.fromRel_adj]; decide))
  · norm_num [d, Fin.prod_univ_four] at hdet
    exact hdet


/-- Exercise 30.4. For the disjoint sum of the two constraint graphs, the optimal matrix is the
block diagonal combination of the separate optima, and its determinant is the product. -/
theorem exercise04_disconnected {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph ι) (K : SimpleGraph κ) (A X : Matrix ι ι ℝ) (B Y : Matrix κ κ ℝ)
    (hX : X.PosDef) (hY : Y.PosDef) (hAx : agrees G A X) (hBy : agrees K B Y)
    (hx : IsMaxOn Matrix.det (feasible G A) X) (hy : IsMaxOn Matrix.det (feasible K B) Y) :
    let D := Matrix.fromBlocks X 0 0 Y
    let E := Matrix.fromBlocks A 0 0 B
    D.PosDef ∧ D ∈ feasible (G.sum K) E ∧ IsMaxOn Matrix.det (feasible (G.sum K) E) D ∧
      (∀ (i : ι) (j : κ), D (Sum.inl i) (Sum.inr j) = 0 ∧ D (Sum.inr j) (Sum.inl i) = 0) ∧
      D.det = X.det * Y.det := by
  let D := Matrix.fromBlocks X 0 0 Y
  let E := Matrix.fromBlocks A 0 0 B
  letI := hY.isUnit.invertible
  have hDs : D.PosSemidef := by
    simpa [D] using (Matrix.PosDef.fromBlocks₂₂ X (0 : Matrix ι κ ℝ) hY).mpr (by simpa using hX.posSemidef)
  have hDdet : D.det = X.det * Y.det := Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hD : D.PosDef := hDs.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [hDdet]; exact (mul_pos hX.det_pos hY.det_pos).ne')))
  have hDE : agrees (G.sum K) E D := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hAx i j (hij.imp Sum.inl.inj id)
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => exact hBy i j (hij.imp Sum.inr.inj id)
  have hXi := (isMaxOn_det_iff_inverseZeros hX hAx).mp hx
  have hYi := (isMaxOn_det_iff_inverseZeros hY hBy).mp hy
  have hi : D⁻¹ = Matrix.fromBlocks X⁻¹ 0 0 Y⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [D, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX.det_pos.ne'),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hY.det_pos.ne')]
  have hDi : inverseZeros (G.sum K) D := by
    intro i j hne hna
    rw [hi]
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hXi i j (fun h => hne (congr_arg Sum.inl h)) hna
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j => exact hYi i j (fun h => hne (congr_arg Sum.inr h)) hna
  exact ⟨hD, ⟨hDs, hDE⟩, (isMaxOn_det_iff_inverseZeros hD hDE).mpr hDi, fun _ _ => ⟨rfl, rfl⟩, hDdet⟩


/-- The symmetric four-cycle matrix with edge entry `r` and common chord value `x`. -/
def fourCycleMatrix (r x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, r, x, r; r, 1, r, x; x, r, 1, r; r, x, r, 1]

private def fourCycleBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, -1/2;
     1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, 1/2]

private theorem fourCycleBasis_gram : fourCycleBasisᵀ * fourCycleBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fourCycleBasis, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num

private def fourCycleEigenvalues (r x : ℝ) : Fin 4 → ℝ :=
  ![1 + 2*r + x, 1 - 2*r + x, 1-x, 1-x]

private theorem fourCycleMatrix_factor (r x : ℝ) :
    fourCycleBasis * Matrix.diagonal (fourCycleEigenvalues r x) * fourCycleBasisᵀ =
      fourCycleMatrix r x := by
  have hw : fourCycleBasis * fourCycleBasisᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp ((Matrix.mem_orthogonalGroup_iff' _ _).mpr fourCycleBasis_gram)
  have hmul : fourCycleMatrix r x * fourCycleBasis =
      fourCycleBasis * Matrix.diagonal (fourCycleEigenvalues r x) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp only [fourCycleBasis, fourCycleEigenvalues, fourCycleMatrix, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num <;> ring
  rw [← hmul, mul_assoc, hw, mul_one]

/-- The exact feasibility interval for a common chord in Exercise 30.5. -/
theorem fourCycle_posDef_iff (x : ℝ) : (fourCycleMatrix (1/4) x).PosDef ↔ -1/2 < x ∧ x < 1 := by
  let Q := fourCycleBasis
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr fourCycleBasis_gram
  have hs : star Q = Qᵀ := by ext i j; simp
  rw [← fourCycleMatrix_factor, ← show star fourCycleBasis = fourCycleBasisᵀ from hs,
    (isUnit_of_orthogonal hQ).posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    norm_num [fourCycleEigenvalues] at h1 h2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  · rintro ⟨hlo, hhi⟩ i
    fin_cases i <;> norm_num [fourCycleEigenvalues] <;> linarith

/-- The exact factored determinant for the two equal chords in Exercise 30.5. -/
theorem fourCycle_det (r x : ℝ) : (fourCycleMatrix r x).det = (1-x)^2 * ((1+x)^2 - 4*r^2) := by
  have hQdet := congr_arg Matrix.det fourCycleBasis_gram
  rw [Matrix.det_mul, Matrix.det_one] at hQdet
  rw [← fourCycleMatrix_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    show fourCycleBasis.det * (∏ i, fourCycleEigenvalues r x i) * fourCycleBasisᵀ.det =
        (fourCycleBasisᵀ.det * fourCycleBasis.det) * ∏ i, fourCycleEigenvalues r x i by ring,
    hQdet, one_mul, Fin.prod_univ_four]
  simp only [fourCycleEigenvalues, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem fourCycle_inv_chords (x : ℝ) (hx : -1/2 < x ∧ x < 1) :
    let z := ((1 + 2*(1/4 : ℝ)+x)⁻¹ + (1 - 2*(1/4 : ℝ)+x)⁻¹ - 2*(1-x)⁻¹) / 4
    (fourCycleMatrix (1/4) x)⁻¹ 0 2 = z ∧ (fourCycleMatrix (1/4) x)⁻¹ 1 3 = z := by
  have hd (i : Fin 4) : 0 < fourCycleEigenvalues (1/4) x i := by
    fin_cases i <;> norm_num [fourCycleEigenvalues] <;> linarith [hx.1, hx.2]
  obtain ⟨_, hi⟩ := covariance_factor fourCycleBasis_gram _ hd
  rw [fourCycleMatrix_factor] at hi
  rw [hi, Matrix.transpose_transpose, Matrix.mul_apply, Matrix.mul_apply]
  constructor <;> simp only [Matrix.mul_diagonal, Matrix.transpose_apply, fourCycleBasis,
    fourCycleEigenvalues, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

private theorem fourCycle_agrees (r x : ℝ) :
    agrees (SimpleGraph.cycleGraph 4) (fourCycleMatrix r 0) (fourCycleMatrix r x) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [fourCycleMatrix, Matrix.of_apply] <;> try rfl
  all_goals
    exfalso
    rcases hij with hij | hadj
    · have hh := congr_arg Fin.val hij
      dsimp at hh
      omega
    · rw [SimpleGraph.cycleGraph_adj'] at hadj
      rcases hadj with hh | hh <;> change (2 : ℕ) = 1 at hh <;> omega

/-- Four-cycle rotation fixes the specified matrix, so uniqueness forces equal missing chords. -/
theorem fourCycle_maximum_equal_chords {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ feasible (SimpleGraph.cycleGraph 4) (fourCycleMatrix (1/4) 0))
    (hmax : IsMaxOn Matrix.det (feasible (SimpleGraph.cycleGraph 4) (fourCycleMatrix (1/4) 0)) X) :
    X 0 2 = X 1 3 := by
  let G := SimpleGraph.cycleGraph 4
  let A := fourCycleMatrix (1/4) 0
  let e : Equiv.Perm (Fin 4) := Equiv.addRight 1
  let Y := X.submatrix e e
  have hadj (i j : Fin 4) : G.Adj (e i) (e j) ↔ G.Adj i j := by
    change (SimpleGraph.cycleGraph 4).Adj (i + 1) (j + 1) ↔ (SimpleGraph.cycleGraph 4).Adj i j
    simp only [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]
  have hA : A.submatrix e e = A := by
    ext i j
    change A (e i) (e j) = A i j
    fin_cases i <;> fin_cases j <;> rfl
  have hY : Y ∈ feasible G A := by
    refine ⟨hX.1.submatrix e, fun i j hij => ?_⟩
    have he : e i = e j ∨ G.Adj (e i) (e j) := hij.imp (congr_arg e) ((hadj i j).mpr)
    exact (hX.2 (e i) (e j) he).trans (congr_fun (congr_fun hA i) j)
  have hdet : Y.det = X.det := Matrix.det_submatrix_equiv_self e X
  have hYM : IsMaxOn Matrix.det (feasible G A) Y := by
    intro U hU
    change U.det ≤ Y.det
    rw [hdet]
    exact hmax hU
  have hApos : A.PosDef := (fourCycle_posDef_iff 0).mpr (by norm_num)
  obtain ⟨Z, _, huniq⟩ := (existsUnique_maximum_determinant_completion G A
    ⟨A, hApos, fun _ _ _ => rfl⟩).1
  have hXY : X = Y := (huniq X ⟨hX, hmax⟩).trans (huniq Y ⟨hY, hYM⟩).symm
  exact congr_fun (congr_fun hXY 0) 2

private theorem fourCycle_free_indices (i j : Fin 4) (hn : i ≠ j)
    (hna : ¬ (SimpleGraph.cycleGraph 4).Adj i j) :
    (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) |
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)) |
      exact False.elim (hn rfl) |
      exact False.elim (hna (by rw [SimpleGraph.cycleGraph_adj']; first | left; rfl | right; rfl))

/-- Exercise 30.5. The explicit positive-definite maximizer on the chordless four-cycle,
the coincident optimal chord values, and a positive definite completion with both chords zero. -/
theorem exercise05_four_cycle :
    let x := (Real.sqrt (3/2) - 1) / 2
    let X := fourCycleMatrix (1/4) x
    let A := fourCycleMatrix (1/4) 0
    let G := SimpleGraph.cycleGraph 4
    A.PosDef ∧ X.PosDef ∧ X ∈ feasible G A ∧ IsMaxOn Matrix.det (feasible G A) X ∧
      X 0 2 = x ∧ X 1 3 = x ∧ x ^ 2 + x = 1/8 ∧ ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 3 := by
  let δ := Real.sqrt (3/2)
  let x := (δ - 1) / 2
  have hδsq : δ ^ 2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by norm_num)
  have hthree : δ < 3 := by
    by_contra! h
    have hmul : 0 ≤ (δ - 3) * (δ + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hmul, hδsq]
  have hx : -1/2 < x ∧ x < 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hroot : x ^ 2 + x = 1/8 := by
    rw [show x ^ 2 + x = (δ ^ 2 - 1) / 4 by dsimp [x]; ring, hδsq]
    norm_num
  let X := fourCycleMatrix (1/4) x
  let A := fourCycleMatrix (1/4) 0
  let G := SimpleGraph.cycleGraph 4
  have hX : X.PosDef := (fourCycle_posDef_iff x).mpr hx
  have ha : 0 < 1+2*(1/4 : ℝ)+x := by linarith [hx.1]
  have hb : 0 < 1-2*(1/4 : ℝ)+x := by linarith [hx.1]
  have hc : 0 < 1-x := by linarith [hx.2]
  have hratio : ((1 + 2*(1/4 : ℝ)+x)⁻¹ + (1 - 2*(1/4 : ℝ)+x)⁻¹ - 2*(1-x)⁻¹) / 4 = 0 := by
    let a := 1 + 2*(1/4 : ℝ) + x
    let b := 1 - 2*(1/4 : ℝ) + x
    let c := 1 - x
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hp : (a+b)*c = 2*(a*b) := by
      dsimp only [a, b, c]
      nlinarith only [hroot]
    have hh : a⁻¹+b⁻¹ = 2*c⁻¹ := by
      calc
        _ = (a+b)/(a*b) := by
          field_simp [ha0,hb0]
          exact add_comm b a
        _ = _ := by rw [← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero ha0 hb0) hc0]; exact hp
    change (a⁻¹+b⁻¹ - 2*c⁻¹) / 4 = 0
    rw [hh, sub_self, zero_div]
  have hh := fourCycle_inv_chords x hx
  change X⁻¹ 0 2 = _ ∧ X⁻¹ 1 3 = _ at hh
  rw [hratio] at hh
  have hi₀ : X⁻¹ 2 0 = 0 := (congr_fun (congr_fun (hermitian_transpose hX.isHermitian.inv) 0) 2).trans hh.1
  have hi₁ : X⁻¹ 3 1 = 0 := (congr_fun (congr_fun (hermitian_transpose hX.isHermitian.inv) 1) 3).trans hh.2
  have hz : inverseZeros G X := by
    intro i j hn hna
    rcases fourCycle_free_indices i j hn hna with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hh.1
    · exact hh.2
    · exact hi₀
    · exact hi₁
  have hag : agrees G A X := fourCycle_agrees (1/4) x
  refine ⟨(fourCycle_posDef_iff 0).mpr (by norm_num), hX, ⟨hX.posSemidef, hag⟩,
    (isMaxOn_det_iff_inverseZeros hX hag).mpr hz, rfl, rfl, hroot, ?_, ?_⟩
  · change ¬ (SimpleGraph.cycleGraph 4).Adj 0 2
    rw [SimpleGraph.cycleGraph_adj']
    rintro (h | h) <;> change (2 : ℕ) = 1 at h <;> omega
  · change ¬ (SimpleGraph.cycleGraph 4).Adj 1 3
    rw [SimpleGraph.cycleGraph_adj']
    rintro (h | h) <;> change (2 : ℕ) = 1 at h <;> omega


private theorem inverse_leaf_column {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (u : ι) (r : ℝ) :
    Y⁻¹ *ᵥ (fun j => r * Y u j) = Pi.single u r := by
  have he : (fun j => r * Y u j) = r • Y.col u := by
    funext j
    have h : Y j u = Y u j := congr_fun (congr_fun (hermitian_transpose hY.isHermitian) u) j
    change r * Y u j = r * Y j u
    rw [h]
  rw [he, Matrix.mulVec_smul, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hY.det_pos.ne'), Matrix.one_mulVec]
  ext i
  by_cases h : i = u <;> simp [Pi.single_apply, h]

private theorem inverseQuadratic_leaf {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (u : ι) (r : ℝ)
    (hD : Y u u = 1) : inverseQuadratic Y (fun j => r * Y u j) = r ^ 2 := by
  rw [inverseQuadratic, inverse_leaf_column hY, dotProduct_single]
  rw [hD, mul_one, pow_two]

/-- The one-leaf matrix is positive definite and contributes the factor `1-r²`. -/
theorem border_leaf_spec {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (u : ι) (hD : Y u u = 1)
    {r : ℝ} (hr : |r| < 1) :
    let X := border Y 1 (fun j => r * Y u j)
    X.PosDef ∧ X.det = Y.det * (1-r^2) := by
  let z : ι → ℝ := fun j => r * Y u j
  have hq : inverseQuadratic Y z = r^2 := inverseQuadratic_leaf hY u r hD
  exact ⟨(border_posDef_iff hY 1 z).mpr (by rw [hq]; exact one_sub_sq_pos_of_abs_lt_one hr),
    (border_det hY 1 z).trans (by rw [hq])⟩

/-- Inverse update when one leaf is joined to the existing vertex `u`. -/
theorem border_leaf_inverse_entries {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (u : ι) (hD : Y u u = 1)
    {r : ℝ} (hr : |r| < 1) :
    let X := border Y 1 (fun j => r * Y u j)
    let α := (1 - r^2)⁻¹
    X⁻¹ (Sum.inl ()) (Sum.inl ()) = α ∧
      (∀ j, X⁻¹ (Sum.inl ()) (Sum.inr j) = if j = u then -α*r else 0) ∧
      (∀ i, X⁻¹ (Sum.inr i) (Sum.inl ()) = if i = u then -α*r else 0) ∧
      (∀ i j, X⁻¹ (Sum.inr i) (Sum.inr j) = Y⁻¹ i j + if i = u ∧ j = u then α*r^2 else 0) := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
  let z (j : ι) := r * Y u j
  let P := Matrix.replicateRow Unit z
  let Q := Matrix.replicateCol Unit z
  let v : ι → ℝ := Pi.single u r
  let R := Matrix.replicateRow Unit v
  let C := Matrix.replicateCol Unit v
  let X := border Y 1 z
  let α := (1 - r^2)⁻¹
  letI := hY.isUnit.invertible
  let S := A - P * ⅟Y * Q
  have hS : S = Matrix.diagonal (fun _ : Unit => 1-r^2) := by
    change A - P * ⅟Y * Q = _
    rw [Matrix.invOf_eq_nonsing_inv]
    change (Matrix.of (fun _ _ : Unit => 1)) - Matrix.replicateRow Unit z * Y⁻¹ * Matrix.replicateCol Unit z = _
    rw [border_schur_block, inverseQuadratic_leaf hY u r hD]
  have hSU : IsUnit S := by
    have hd : S.det ≠ 0 := by
      rw [hS, Matrix.det_unique, Matrix.diagonal_apply_eq]
      exact (one_sub_sq_pos_of_abs_lt_one hr).ne'
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  letI := hSU.invertible
  have hX : X.PosDef := (border_leaf_spec hY u hD hr).1
  letI : Invertible (Matrix.fromBlocks A P Q Y) := hX.isUnit.invertible
  have hinvS : S⁻¹ = α • (1 : Matrix Unit Unit ℝ) := by
    rw [hS]
    apply Matrix.inv_eq_left_inv
    ext i j
    cases i; cases j
    simp [α, Matrix.mul_apply, (one_sub_sq_pos_of_abs_lt_one hr).ne']
  have hcol : Y⁻¹ * Q = C := by
    ext i j
    exact congr_fun (inverse_leaf_column hY u r) i
  have hrow : P * Y⁻¹ = R := by
    have hh := congr_arg Matrix.transpose hcol
    rw [Matrix.transpose_mul, hermitian_transpose hY.isHermitian.inv] at hh
    exact hh
  have hb := Matrix.invOf_fromBlocks₂₂_eq A P Q Y
  simp only [Matrix.invOf_eq_nonsing_inv] at hb
  change X⁻¹ = Matrix.fromBlocks (A - P * Y⁻¹ * Q)⁻¹
    (-((A - P * Y⁻¹ * Q)⁻¹ * P * Y⁻¹)) (-(Y⁻¹ * Q * (A - P * Y⁻¹ * Q)⁻¹))
    (Y⁻¹ + Y⁻¹ * Q * (A - P * Y⁻¹ * Q)⁻¹ * P * Y⁻¹) at hb
  have hS' : A - P * Y⁻¹ * Q = S := by dsimp only [S]; rw [Matrix.invOf_eq_nonsing_inv]
  rw [hS', hinvS, Matrix.mul_assoc (α • (1 : Matrix Unit Unit ℝ)) P Y⁻¹, hrow, hcol,
    Matrix.mul_assoc (C * (α • (1 : Matrix Unit Unit ℝ))) P Y⁻¹] at hb
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at hb
  rw [hrow] at hb
  change X⁻¹ (Sum.inl ()) (Sum.inl ()) = α ∧ _
  rw [hb]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = u <;> simp [R, v, hj, α, smul_eq_mul]
  · intro i
    by_cases hi : i = u <;> simp [C, v, hi, α, smul_eq_mul]
  · intro i j
    by_cases hi : i = u <;> by_cases hj : j = u <;>
      simp [R, C, v, hi, hj, α, Matrix.mul_apply, smul_eq_mul, pow_two]


/-- The positive definite specified clique guarantees feasibility of the optimal added column. -/
theorem optimalColumn_of_clique_posDef {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (N : Finset ι)
    (b : N → ℝ) (d : ℝ) (hClique : (border (neighborBlock Y N) d b).PosDef) :
    (border Y d (optimalColumn Y N b)).PosDef ∧
      (border Y d (optimalColumn Y N b)).det = Y.det * (d - inverseQuadratic (neighborBlock Y N) b) := by
  have h := (border_posDef_iff (neighborBlock_posDef hY N) d b).mp hClique
  exact ⟨(optimalColumn_spec hY N b d h).1, (optimalColumn_spec hY N b d h).2.1⟩

/-- The common inverse and Schur residuals in the solution to Exercise 30.3. -/
theorem exercise03_shared_block_arithmetic :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]
    let b : Fin 2 → ℝ := ![1/2, 0]
    let c : Fin 2 → ℝ := ![0, 1/2]
    B⁻¹ = !![4/3, -2/3; -2/3, 4/3] ∧ 1 - inverseQuadratic B b = 2/3 ∧
      1 - inverseQuadratic B c = 2/3 ∧ b ⬝ᵥ (B⁻¹ *ᵥ c) = -1/6 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![4/3, -2/3; -2/3, 4/3]
  let b : Fin 2 → ℝ := ![1/2, 0]
  let c : Fin 2 → ℝ := ![0, 1/2]
  have hi : B⁻¹ = T := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, T, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  change B⁻¹ = T ∧ 1 - inverseQuadratic B b = 2/3 ∧
    1 - inverseQuadratic B c = 2/3 ∧ b ⬝ᵥ (B⁻¹ *ᵥ c) = -1/6
  rw [hi]
  simp only [inverseQuadratic, hi, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    T, b, c, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num


end

section TreePathNotation
open SimpleGraph

noncomputable section

variable {ι κ : Type*} {G : SimpleGraph ι} {K : SimpleGraph κ}

/-- Multiply the undirected edge coefficients along a walk. -/
def walkCorrelation (ρ : Sym2 ι → ℝ) : {u v : ι} → G.Walk u v → ℝ
  | _, _, .nil => 1
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ _ w => ρ s(u, v) * walkCorrelation ρ w

private theorem walkCorrelation_append (ρ : Sym2 ι → ℝ) {i j k : ι} (p : G.Walk i j) (q : G.Walk j k) :
    walkCorrelation ρ (p.append q) = walkCorrelation ρ p * walkCorrelation ρ q := by
  induction p with
  | nil => simp [walkCorrelation]
  | cons h p ih => simp [walkCorrelation, ih, mul_assoc]

private theorem walkCorrelation_reverse (ρ : Sym2 ι → ℝ) {i j : ι} (p : G.Walk i j) :
    walkCorrelation ρ p.reverse = walkCorrelation ρ p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkCorrelation_append, ih]
    simp [walkCorrelation, Sym2.eq_swap, mul_comm]

private theorem walkCorrelation_map (ρ : Sym2 κ → ℝ) (f : G →g K) {i j : ι} (p : G.Walk i j) :
    walkCorrelation ρ (p.map f) = walkCorrelation (ρ ∘ Sym2.map f) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkCorrelation, ih, Function.comp_def]

private def treeWalk (hG : G.IsTree) (i j : ι) : G.Walk i j :=
  Classical.choose (hG.connected.exists_isPath i j)

private theorem treeWalk_path (hG : G.IsTree) (i j : ι) : (treeWalk hG i j).IsPath :=
  Classical.choose_spec (hG.connected.exists_isPath i j)

private theorem treeWalk_eq_of_isPath (hG : G.IsTree) {i j : ι} {p : G.Walk i j}
    (hp : p.IsPath) : treeWalk hG i j = p :=
  (hG.existsUnique_path i j).unique (treeWalk_path hG i j) hp

/-- The covariance whose entries are the products on the actual simple paths of a tree. -/
def treeCovariance (hG : G.IsTree) (ρ : Sym2 ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => walkCorrelation ρ (treeWalk hG i j)

@[simp] theorem treeCovariance_diag (hG : G.IsTree) (ρ : Sym2 ι → ℝ) (i : ι) :
    treeCovariance hG ρ i i = 1 := by
  change walkCorrelation ρ (treeWalk hG i i) = 1
  rw [treeWalk_eq_of_isPath hG (show (SimpleGraph.Walk.nil : G.Walk i i).IsPath by simp)]
  rfl

private theorem treeCovariance_comm (hG : G.IsTree) (ρ : Sym2 ι → ℝ) (i j : ι) :
    treeCovariance hG ρ i j = treeCovariance hG ρ j i := by
  change walkCorrelation ρ (treeWalk hG i j) = walkCorrelation ρ (treeWalk hG j i)
  rw [treeWalk_eq_of_isPath hG (treeWalk_path hG j i).reverse, walkCorrelation_reverse]

@[simp] theorem treeCovariance_of_adj (hG : G.IsTree) (ρ : Sym2 ι → ℝ) {i j} (h : G.Adj i j) :
    treeCovariance hG ρ i j = ρ s(i,j) := by
  change walkCorrelation ρ (treeWalk hG i j) = _
  rw [treeWalk_eq_of_isPath hG (SimpleGraph.Walk.IsPath.of_adj h)]
  simp [walkCorrelation]

private def subtypeGraphHom (s : Set ι) : G.induce s →g G where
  toFun := Subtype.val
  map_rel' := fun h => h

private theorem treeCovariance_induce (hG : G.IsTree) {s : Set ι} (hs : (G.induce s).IsTree)
    (ρ : Sym2 ι → ℝ) (i j : s) :
    treeCovariance hG ρ i j = treeCovariance hs (ρ ∘ Sym2.map Subtype.val) i j := by
  let f : G.induce s →g G := subtypeGraphHom s
  let p := treeWalk hs i j
  have hp : (p.map f).IsPath := SimpleGraph.Walk.map_isPath_of_injective (f := f) Subtype.val_injective (treeWalk_path hs i j)
  change walkCorrelation ρ (treeWalk hG (f i) (f j)) = _
  rw [treeWalk_eq_of_isPath hG hp, walkCorrelation_map]
  rfl

private theorem treeCovariance_added_leaf (hG : G.IsTree) {l : ι} (hs : (G.induce {l}ᶜ).IsTree)
    (ρ : Sym2 ι → ℝ) (u v : ({l}ᶜ : Set ι)) (hl : G.Adj l u.val) :
    treeCovariance hG ρ l v.val = ρ s(l,u.val) * treeCovariance hs (ρ ∘ Sym2.map Subtype.val) u v := by
  let f : G.induce {l}ᶜ →g G := subtypeGraphHom {l}ᶜ
  let p := (treeWalk hs u v).map f
  have hp : p.IsPath := SimpleGraph.Walk.map_isPath_of_injective (f := f) Subtype.val_injective (treeWalk_path hs u v)
  have hn : l ∉ p.support := by
    change l ∉ ((treeWalk hs u v).map f).support
    rw [SimpleGraph.Walk.support_map]
    rintro hz
    obtain ⟨z, _, hz'⟩ := List.mem_map.mp hz
    exact z.property (show z.val ∈ ({l} : Set ι) from hz')
  have hw : (SimpleGraph.Walk.cons hl p).IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp, hn⟩
  change walkCorrelation ρ (treeWalk hG l (f v)) = _
  rw [treeWalk_eq_of_isPath hG hw]
  change ρ s(l,u.val) * walkCorrelation ρ ((treeWalk hs u v).map f) = _
  rw [walkCorrelation_map]
  rfl

private def leafSplit [DecidableEq ι] (l : ι) : Unit ⊕ ({l}ᶜ : Set ι) ≃ ι where
  toFun
    | Sum.inl _ => l
    | Sum.inr i => i.val
  invFun i := if h : i = l then Sum.inl () else Sum.inr ⟨i, h⟩
  left_inv := by
    rintro (_ | i)
    · simp
    · exact dif_neg (show i.val ≠ l from i.property)
  right_inv i := by
    by_cases hi : i = l
    · subst i; simp
    · simp [hi]

private theorem covariance_prune_matrix [DecidableEq ι] (hG : G.IsTree) {l : ι}
    (hs : (G.induce {l}ᶜ).IsTree) (ρ : Sym2 ι → ℝ) (u : ({l}ᶜ : Set ι))
    (hl : G.Adj l u.val) :
    (treeCovariance hG ρ).submatrix (leafSplit l) (leafSplit l) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit => (1 : ℝ))
        (Matrix.replicateRow Unit (fun j => ρ s(l,u.val) * treeCovariance hs (ρ ∘ Sym2.map Subtype.val) u j))
        (Matrix.replicateCol Unit (fun j => ρ s(l,u.val) * treeCovariance hs (ρ ∘ Sym2.map Subtype.val) u j))
        (treeCovariance hs (ρ ∘ Sym2.map Subtype.val)) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact treeCovariance_diag hG ρ l
    | inr j => exact treeCovariance_added_leaf hG hs ρ u j hl
  | inr i =>
    cases j with
    | inl j => exact (treeCovariance_comm hG ρ i.val l).trans (treeCovariance_added_leaf hG hs ρ u i hl)
    | inr j => exact treeCovariance_induce hG hs ρ i j

/-- Product of the factors `1-ρ²` over the undirected edges. -/
def treeEdgeProduct [Fintype ι] (G : SimpleGraph ι) (ρ : Sym2 ι → ℝ) : ℝ := by
  classical
  exact ∏ e ∈ G.edgeFinset, (1 - (ρ e)^2)

private theorem treeEdgeProduct_prune [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι}
    (ρ : Sym2 ι → ℝ) {l u : ι} (hl : G.Adj l u) (hu : ∀ j, G.Adj l j → j = u) :
    treeEdgeProduct G ρ = (1 - ρ s(l,u)^2) *
      treeEdgeProduct (G.induce {l}ᶜ) (ρ ∘ Sym2.map Subtype.val) := by
  classical
  let s : Set ι := {l}ᶜ
  let T := G.induce s
  let f := (Function.Embedding.subtype (· ∈ s)).sym2Map
  have hf : T.edgeFinset.map f = G.edgeFinset ∩ s.toFinset.sym2 := map_edgeFinset_induce
  have hset : G.edgeFinset = insert s(l,u) (T.edgeFinset.map f) := by
    rw [hf]
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mk_mem_sym2_iff, Set.mem_toFinset, s, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        by_cases hi : i = l
        · subst i; exact Or.inl (congr_arg (fun z => s(l,z)) (hu j h))
        by_cases hj : j = l
        · subst j; exact Or.inl (Sym2.eq_swap.trans (congr_arg (fun z => s(l,z)) (hu i h.symm)))
        exact Or.inr ⟨h, hi, hj⟩
      · rintro (he | ⟨he, _, _⟩)
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hl
          · exact hl.symm
        · exact he
  have hn : s(l,u) ∉ T.edgeFinset.map f := by
    rw [hf]
    simp [s]
  change (∏ e ∈ G.edgeFinset, (1 - (ρ e)^2)) = (1 - (ρ s(l,u))^2) *
    ∏ e ∈ T.edgeFinset, (1 - (ρ (Sym2.map Subtype.val e))^2)
  rw [hset, Finset.prod_insert hn, Finset.prod_map]
  rfl

/-- The sum of edge corrections that supplements a vertex's unit precision diagonal. -/
def neighborCorrection [Fintype ι] (G : SimpleGraph ι) (ρ : Sym2 ι → ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ j, if G.Adj i j then ρ s(i,j)^2 / (1 - ρ s(i,j)^2) else 0

private theorem neighborCorrection_leaf [Fintype ι] {G : SimpleGraph ι} (ρ : Sym2 ι → ℝ)
    {l u : ι} (hl : G.Adj l u) (hu : ∀ j, G.Adj l j → j = u) :
    neighborCorrection G ρ l = ρ s(l,u)^2 / (1 - ρ s(l,u)^2) := by
  classical
  change (∑ j, if G.Adj l j then ρ s(l,j)^2 / (1 - ρ s(l,j)^2) else 0) = _
  rw [Finset.sum_eq_single u, if_pos hl]
  · intro j _ hne
    rw [if_neg (fun h => hne (hu j h))]
  · intro h
    exact (h (Finset.mem_univ u)).elim

private theorem neighborCorrection_prune [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι}
    (ρ : Sym2 ι → ℝ) {l : ι} (i : ({l}ᶜ : Set ι)) :
    letI : Decidable (G.Adj i.val l) := Classical.propDecidable _
    neighborCorrection G ρ i.val = neighborCorrection (G.induce {l}ᶜ)
      (ρ ∘ Sym2.map Subtype.val) i +
      (if G.Adj i.val l then ρ s(i.val,l)^2 / (1 - ρ s(i.val,l)^2) else 0) := by
  classical
  let f (j : ι) : ℝ := if G.Adj i.val j then ρ s(i.val,j)^2 / (1 - ρ s(i.val,j)^2) else 0
  change (∑ j, f j) = _
  rw [← (leafSplit l).sum_comp f, Fintype.sum_sum_type]
  simp [leafSplit, f, neighborCorrection, add_comm]

private structure TreeCompletionFacts [Fintype ι] [DecidableEq ι]
    (hG : G.IsTree) (ρ : Sym2 ι → ℝ) : Prop where
  positive : (treeCovariance hG ρ).PosDef
  determinant : (treeCovariance hG ρ).det = treeEdgeProduct G ρ
  inverse_diag : ∀ i, (treeCovariance hG ρ)⁻¹ i i = 1 + neighborCorrection G ρ i
  inverse_adj : ∀ i j, G.Adj i j →
    (treeCovariance hG ρ)⁻¹ i j = -ρ s(i,j) / (1 - ρ s(i,j)^2)
  inverse_nonadj : ∀ i j, i ≠ j → ¬G.Adj i j → (treeCovariance hG ρ)⁻¹ i j = 0

private theorem treeCompletionFacts_subsingleton [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (hG : G.IsTree) (ρ : Sym2 ι → ℝ) : TreeCompletionFacts hG ρ := by
  classical
  have he : treeCovariance hG ρ = 1 := by
    ext i j
    have h : j = i := Subsingleton.elim j i
    subst j
    simp
  have hEdges : G.edgeFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij := Subsingleton.elim i j
      subst j
      simp
  have hAdj (i j : ι) : ¬G.Adj i j := (Subsingleton.elim i j) ▸ SimpleGraph.irrefl _
  refine ⟨he.symm ▸ Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · rw [he, Matrix.det_one, treeEdgeProduct, hEdges, Finset.prod_empty]
  · intro i
    simp [he, neighborCorrection, hAdj]
  · exact fun i j h => (hAdj i j h).elim
  · exact fun i j h _ => (h (Subsingleton.elim i j)).elim

private theorem treeCompletionFacts_from_leaf [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι}
    (hG : G.IsTree) (ρ : Sym2 ι → ℝ) {l w : ι} (hlw : G.Adj l w)
    (huniq : ∀ j, G.Adj l j → j = w) (hsmall : |ρ s(l,w)| < 1)
    (hs : (G.induce {l}ᶜ).IsTree) (hyp : TreeCompletionFacts hs (ρ ∘ Sym2.map Subtype.val)) :
    TreeCompletionFacts hG ρ := by
  classical
  let s : Set ι := {l}ᶜ
  let u : s := ⟨w, hlw.ne.symm⟩
  let Y := treeCovariance hs (ρ ∘ Sym2.map Subtype.val)
  let X := treeCovariance hG ρ
  let e := leafSplit l
  let r := ρ s(l,w)
  let α := (1-r^2)⁻¹
  let Z := border Y 1 (fun j => r * Y u j)
  have hcov : X.submatrix e e = Z := covariance_prune_matrix hG hs ρ u hlw
  have hu : Y u u = 1 := treeCovariance_diag hs _ _
  have hZ := border_leaf_spec hyp.positive u hu hsmall
  have hXs : (X.submatrix e e).PosDef := hcov.symm ▸ hZ.1
  have hPSD : X.PosSemidef := (Matrix.posSemidef_submatrix_equiv e).mp hXs.posSemidef
  have hX : X.PosDef := hPSD.posDef_iff_isUnit.mpr ((Matrix.isUnit_submatrix_equiv e e).mp hXs.isUnit)
  have hdet : X.det = treeEdgeProduct G ρ := by
    rw [← Matrix.det_submatrix_equiv_self e X, hcov, hZ.2, hyp.determinant,
      treeEdgeProduct_prune ρ hlw huniq]
    exact mul_comm _ _
  have hI : X⁻¹.submatrix e e = Z⁻¹ := by rw [← Matrix.inv_submatrix_equiv, hcov]
  obtain ⟨h00, h01, h10, h11⟩ := border_leaf_inverse_entries hyp.positive u hu hsmall
  have h00' : X⁻¹ l l = α := (congr_fun (congr_fun hI (Sum.inl ())) (Sum.inl ())).trans h00
  have h01' (j : s) : X⁻¹ l j.val = if j = u then -α*r else 0 :=
    (congr_fun (congr_fun hI (Sum.inl ())) (Sum.inr j)).trans (h01 j)
  have h10' (i : s) : X⁻¹ i.val l = if i = u then -α*r else 0 :=
    (congr_fun (congr_fun hI (Sum.inr i)) (Sum.inl ())).trans (h10 i)
  have h11' (i j : s) : X⁻¹ i.val j.val = Y⁻¹ i j + if i = u ∧ j = u then α*r^2 else 0 :=
    (congr_fun (congr_fun hI (Sum.inr i)) (Sum.inr j)).trans (h11 i j)
  have hpos : 0 < 1-r^2 := one_sub_sq_pos_of_abs_lt_one hsmall
  have hα : α = 1 + r^2/(1-r^2) := by dsimp [α]; field_simp [hpos.ne']; ring
  have hsparse (i : s) : G.Adj l i.val ↔ i = u :=
    ⟨fun hi => Subtype.ext (huniq i.val hi), fun hi => hi.symm ▸ hlw⟩
  refine ⟨hX, hdet, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = l
    · subst i
      rw [h00', neighborCorrection_leaf ρ hlw huniq]
      exact hα
    · let j : s := ⟨i, hi⟩
      have hprune := neighborCorrection_prune (G := G) ρ j
      change X⁻¹ j.val j.val = 1 + neighborCorrection G ρ j.val
      rw [h11' j j, hyp.inverse_diag j, hprune]
      by_cases hj : j = u
      · have hAdj : G.Adj j.val l := ((hsparse j).mpr hj).symm
        rw [if_pos ⟨hj, hj⟩, if_pos hAdj]
        have he : ρ s(j.val,l) = r := by rw [hj]; exact congr_arg ρ Sym2.eq_swap
        rw [he]
        rw [div_eq_mul_inv]
        ring
      · have hn : ¬G.Adj j.val l := fun he => hj ((hsparse j).mp he.symm)
        rw [if_neg (fun h => hj h.1), if_neg hn]
        simp
  · intro i j hadj
    change X⁻¹ i j = -ρ s(i,j) / (1 - ρ s(i,j)^2)
    by_cases hi : i = l
    · subst i
      have hj : j = w := huniq j hadj
      subst j
      change X⁻¹ l u.val = _
      rw [h01' u, if_pos rfl]
      dsimp only [α, r]
      rw [div_eq_mul_inv]
      ring
    by_cases hj : j = l
    · subst j
      have hs' : i = w := huniq i hadj.symm
      subst i
      change X⁻¹ u.val l = _
      rw [h10' u, if_pos rfl]
      have he : ρ s(u.val,l) = r := congr_arg ρ Sym2.eq_swap
      rw [he, div_eq_mul_inv]
      dsimp only [α]
      ring
    let i' : s := ⟨i,hi⟩
    let j' : s := ⟨j,hj⟩
    have hij : ¬ (i' = u ∧ j' = u) := fun ⟨a,b⟩ => hadj.ne (congr_arg Subtype.val (a.trans b.symm))
    change X⁻¹ i'.val j'.val = _
    rw [h11' i' j', if_neg hij, add_zero, hyp.inverse_adj i' j' hadj]
    rfl
  · intro i j hne hna
    change X⁻¹ i j = 0
    by_cases hi : i = l
    · subst i
      let j' : s := ⟨j, hne.symm⟩
      change X⁻¹ l j'.val = 0
      rw [h01' j', if_neg (fun h => hna ((hsparse j').mpr h))]
    by_cases hj : j = l
    · subst j
      let i' : s := ⟨i, hi⟩
      change X⁻¹ i'.val l = 0
      rw [h10' i', if_neg (fun h => hna ((hsparse i').mpr h).symm)]
    let i' : s := ⟨i,hi⟩
    let j' : s := ⟨j,hj⟩
    have hij : i' ≠ j' := fun h => hne (congr_arg Subtype.val h)
    change X⁻¹ i'.val j'.val = 0
    rw [h11' i' j', if_neg (fun ⟨a,b⟩ => hij (a.trans b.symm)), add_zero]
    exact hyp.inverse_nonadj i' j' hij hna

universe u

private theorem treeCompletionFacts_by_card (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : G.IsTree)
      (ρ : Sym2 V → ℝ), Fintype.card V = n →
      (∀ i j, G.Adj i j → |ρ s(i,j)| < 1) → TreeCompletionFacts hG ρ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G hG ρ hn hr
    classical
    by_cases hv : Subsingleton V
    · letI := hv
      exact treeCompletionFacts_subsingleton hG ρ
    · letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hv
      obtain ⟨l, hl⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
      let s : Set V := {l}ᶜ
      let T := G.induce s
      have hT : T.IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hl, hG.isAcyclic.induce s⟩
      have hcard : Fintype.card s < n := by
        have hsone : Fintype.card ({l} : Set V) = 1 := Fintype.card_unique
        rw [show Fintype.card s = Fintype.card V - Fintype.card ({l} : Set V) from Fintype.card_compl_set {l},
          hsone, hn]
        have : n ≠ 0 := by rw [← hn]; exact Fintype.card_ne_zero
        omega
      let ρ' := ρ ∘ Sym2.map (Subtype.val : s → V)
      have hsmall (i j : s) (ha : T.Adj i j) : |ρ' s(i,j)| < 1 := hr i j ha
      have hInd := ih _ hcard s T hT ρ' rfl hsmall
      exact treeCompletionFacts_from_leaf hG ρ hw huniq (hr l w hw) hT hInd

/-- Corollary 30.3. For any finite tree the path-product matrix is the unique maximum-determinant
completion. The determinant is the product of its edge slack factors, and the inverse entries
are the exact edge coefficients, neighbor corrections on the diagonal, and zeros elsewhere. -/
theorem tree_maximum_determinant_completion [Fintype ι] [DecidableEq ι]
    (hG : G.IsTree) (ρ : Sym2 ι → ℝ) (hρ : ∀ i j, G.Adj i j → |ρ s(i,j)| < 1) :
    let X := treeCovariance hG ρ
    let A : Matrix ι ι ℝ := Matrix.of fun i j => if i = j then 1 else ρ s(i,j)
    X.PosDef ∧ X ∈ feasible G A ∧ IsMaxOn Matrix.det (feasible G A) X ∧
      X.det = treeEdgeProduct G ρ ∧ (∀ i, X⁻¹ i i = 1 + neighborCorrection G ρ i) ∧
      (∀ i j, G.Adj i j → X⁻¹ i j = -ρ s(i,j) / (1 - ρ s(i,j)^2)) ∧ inverseZeros G X := by
  let X := treeCovariance hG ρ
  let A : Matrix ι ι ℝ := Matrix.of fun i j => if i = j then 1 else ρ s(i,j)
  have h := treeCompletionFacts_by_card (Fintype.card ι) ι G hG ρ rfl hρ
  have ha : agrees G A X := by
    intro i j hj
    rcases eq_or_ne i j with rfl | hne
    · simp [X, A]
    · exact (treeCovariance_of_adj hG ρ (hj.resolve_left hne)).trans (if_neg hne).symm
  exact ⟨h.positive, ⟨h.positive.posSemidef, ha⟩,
    (isMaxOn_det_iff_inverseZeros h.positive ha).mpr h.inverse_nonadj,
    h.determinant, h.inverse_diag, h.inverse_adj, h.inverse_nonadj⟩


end
end TreePathNotation
end MathLibrary.LinearAlgebra.MaximumDeterminantCompletion
