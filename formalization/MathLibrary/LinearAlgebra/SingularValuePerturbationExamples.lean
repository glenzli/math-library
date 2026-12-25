import MathLibrary.LinearAlgebra.SingularValuePerturbation
import MathLibrary.LinearAlgebra.TensorProducts
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

namespace MathLibrary.LinearAlgebra.SingularValuePerturbationExamples

open Matrix Module
open scoped InnerProductSpace
open MathLibrary.LinearAlgebra.LowRankApproximation (operator_norm_eq_first_singular_value)
open MathLibrary.LinearAlgebra.SingularValuePerturbation
open MathLibrary.LinearAlgebra.TensorProducts (domainSingularValues domainSingularValues_of_gram_basis)

private theorem singular_values_of_ordered_gram_spectrum {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (v ordered : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (ho : Antitone ordered)
    (hp : List.Perm (List.ofFn v) (List.ofFn ordered))
    (he : ∀ i, (T.adjoint ∘ₗ T) (b i) = (↑(v i ^ 2) : 𝕜) • b i) (i : Fin n) :
    T.singularValues i = ordered i := by
  have hDim : finrank 𝕜 E = n := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hm := domainSingularValues_of_gram_basis T b v hv he
  let actual : Fin n → ℝ := fun j => T.singularValues j
  have hl : (List.ofFn actual : Multiset ℝ) = (List.ofFn v : Multiset ℝ) := by
    simpa only [domainSingularValues, hDim, Fin.univ_val_map, actual] using hm
  have ha : Antitone actual := fun _ _ h => T.singularValues_antitone h
  have hperm : List.Perm (List.ofFn actual) (List.ofFn ordered) := (Quotient.exact hl).trans hp
  exact congrFun (List.ofFn_injective
    (hperm.eq_of_pairwise' ha.sortedGE_ofFn.pairwise ho.sortedGE_ofFn.pairwise)) i

private theorem singular_values_of_diagonal {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v ordered : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (ho : Antitone ordered)
    (hp : List.Perm (List.ofFn v) (List.ofFn ordered)) (i : Fin n) :
    (diagonal (fun j => (v j : 𝕜))).toEuclideanLin.singularValues i = ordered i := by
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let T := (diagonal (fun j => (v j : 𝕜))).toEuclideanLin
  have hg : T.adjoint ∘ₗ T =
      toLin b.toBasis b.toBasis (diagonal (fun j => (↑(v j ^ 2) : 𝕜))) := by
    dsimp only [T]
    rw [toEuclideanLin_eq_toLin_orthonormal, ← toLin_conjTranspose, ← toLin_mul]
    congr 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr
    funext j
    simp [RCLike.star_def, pow_two]
  apply singular_values_of_ordered_gram_spectrum T b v ordered hv ho hp _ i
  intro j
  rw [hg]
  exact (hasEigenvector_toLin_diagonal (fun j => (↑(v j ^ 2) : 𝕜)) j b.toBasis).apply_eq_smul

private theorem diagonal_four_threshold_spectrum {𝕜 : Type*} [RCLike 𝕜] (j : Fin 4) :
    (diagonal (fun i => (↑((![5, 2, 3 / 10, 1 / 10] : Fin 4 → ℝ) i) : 𝕜))).toEuclideanLin.singularValues j =
      (![5, 2, 3 / 10, 1 / 10] : Fin 4 → ℝ) j := by
  refine singular_values_of_diagonal _ _ ?_ ?_ (List.Perm.refl _) j
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ']
  · rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;>
      norm_num [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, Matrix.cons_val_succ']

private theorem diagonal_four_raised_spectrum {𝕜 : Type*} [RCLike 𝕜] (j : Fin 4) :
    (diagonal (fun i => (↑((![5, 2, 1 / 2, 1 / 10] : Fin 4 → ℝ) i) : 𝕜))).toEuclideanLin.singularValues j =
      (![5, 2, 1 / 2, 1 / 10] : Fin 4 → ℝ) j := by
  refine singular_values_of_diagonal _ _ ?_ ?_ (List.Perm.refl _) j
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ']
  · rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;>
      norm_num [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, Matrix.cons_val_succ']

private theorem diagonal_four_raise_opNorm {𝕜 : Type*} [RCLike 𝕜] :
    ‖(diagonal (fun i => (↑((![0, 0, 1 / 5, 0] : Fin 4 → ℝ) i) : 𝕜))).toEuclideanLin.toContinuousLinearMap‖ =
      1 / 5 := by
  rw [operator_norm_eq_first_singular_value]
  have hs := singular_values_of_diagonal (𝕜 := 𝕜) (![0, 0, 1 / 5, 0] : Fin 4 → ℝ)
    (![1 / 5, 0, 0, 0] : Fin 4 → ℝ) (i := 0)
  apply hs
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ']
  · rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;>
      norm_num [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, Matrix.cons_val_succ']
  · simpa [List.ofFn_succ, Fin.succ, Matrix.cons_val_succ'] using
      List.perm_append_comm (l₁ := ([0, 0] : List ℝ)) (l₂ := [1 / 5, 0])

private theorem strict_count_four {f : ℕ → ℝ} (τ : ℝ) (k : ℕ)
    (hk : k ≤ 4) (hs : ∀ i < 4, τ < f i ↔ i < k) :
    ((Finset.range 4).filter (fun i => τ < f i)).card = k := by
  have heq : (Finset.range 4).filter (fun i => τ < f i) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < 4
    · simp [hi, hs i hi]
    · have hn : ¬i < k := fun h => hi (h.trans_le hk)
      simp [hi, hn]
  rw [heq, Finset.card_range]

/-- The first numerical-rank exercise, using the strict threshold at both specified values. -/
theorem diagonal_numerical_rank_perturbation (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 4) (Fin 4) 𝕜 :=
      diagonal (fun i => (↑((![5, 2, 3 / 10, 1 / 10] : Fin 4 → ℝ) i) : 𝕜))
    let E : Matrix (Fin 4) (Fin 4) 𝕜 :=
      diagonal (fun i => (↑((![0, 0, 1 / 5, 0] : Fin 4 → ℝ) i) : 𝕜))
    (∀ B : Matrix (Fin 4) (Fin 4) 𝕜,
      ‖(B - A).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 5 →
        ((Finset.range 4).filter (fun i => 1 < B.toEuclideanLin.singularValues i)).card = 2) ∧
      ‖E.toEuclideanLin.toContinuousLinearMap‖ = 1 / 5 ∧
      ((Finset.range 4).filter (fun i => 3 / 10 < A.toEuclideanLin.singularValues i)).card = 2 ∧
      ((Finset.range 4).filter (fun i => 3 / 10 < (A + E).toEuclideanLin.singularValues i)).card = 3 := by
  intro A E
  have h0 : A.toEuclideanLin.singularValues 0 = 5 := diagonal_four_threshold_spectrum (0 : Fin 4)
  have h1 : A.toEuclideanLin.singularValues 1 = 2 := diagonal_four_threshold_spectrum (1 : Fin 4)
  have h2 : A.toEuclideanLin.singularValues 2 = 3 / 10 := diagonal_four_threshold_spectrum (2 : Fin 4)
  have h3 : A.toEuclideanLin.singularValues 3 = 1 / 10 := diagonal_four_threshold_spectrum (3 : Fin 4)
  refine ⟨?_, diagonal_four_raise_opNorm, ?_, ?_⟩
  · intro B hB
    have hg : ∀ j < min (finrank 𝕜 (EuclideanSpace 𝕜 (Fin 4)))
        (finrank 𝕜 (EuclideanSpace 𝕜 (Fin 4))),
        ‖(B.toEuclideanLin - A.toEuclideanLin).toContinuousLinearMap‖ <
          |A.toEuclideanLin.singularValues j - 1| := by
      simp only [finrank_euclideanSpace_fin, min_self, ← map_sub]
      intro j hj
      apply hB.trans_lt
      interval_cases j <;> norm_num [h0, h1, h2, h3]
    rw [show ((Finset.range 4).filter (fun i => 1 < B.toEuclideanLin.singularValues i)).card =
        ((Finset.range 4).filter (fun i => 1 < A.toEuclideanLin.singularValues i)).card by
      simpa only [finrank_euclideanSpace_fin, min_self] using
        numerical_rank_eq_of_threshold_gap A.toEuclideanLin B.toEuclideanLin 1 hg]
    apply strict_count_four _ _ (by decide)
    intro i hi
    interval_cases i <;> norm_num [h0, h1, h2, h3]
  · apply strict_count_four _ _ (by decide)
    intro i hi
    interval_cases i <;> norm_num [h0, h1, h2, h3]
  · have hAE : A + E =
        diagonal (fun i => (↑((![5, 2, 1 / 2, 1 / 10] : Fin 4 → ℝ) i) : 𝕜)) := by
      change diagonal _ + diagonal _ = diagonal _
      rw [diagonal_add]
      congr
      funext i
      rw [← RCLike.ofReal_add]
      apply congrArg (fun x : ℝ => (x : 𝕜))
      fin_cases i <;> norm_num [Matrix.cons_val_succ']
    rw [hAE]
    apply strict_count_four _ _ (by decide)
    let T := (diagonal (fun i => (↑((![5, 2, 1 / 2, 1 / 10] : Fin 4 → ℝ) i) : 𝕜))).toEuclideanLin
    have g0 : T.singularValues 0 = 5 := diagonal_four_raised_spectrum (0 : Fin 4)
    have g1 : T.singularValues 1 = 2 := diagonal_four_raised_spectrum (1 : Fin 4)
    have g2 : T.singularValues 2 = 1 / 2 := diagonal_four_raised_spectrum (2 : Fin 4)
    have g3 : T.singularValues 3 = 1 / 10 := diagonal_four_raised_spectrum (3 : Fin 4)
    intro i hi
    change 3 / 10 < T.singularValues i ↔ i < 3
    interval_cases i <;> norm_num [g0, g1, g2, g3]

/-- The rectangular example gives all five orthonormal eigenvectors as the columns of Q. -/
theorem rectangular_dilation_signed_spectrum :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![3, 0, 0; 0, 1, 0]
    let H : Matrix (Fin 5) (Fin 5) ℝ :=
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 A Aᴴ 0)
    let c : ℝ := (Real.sqrt 2)⁻¹
    let Q : Matrix (Fin 5) (Fin 5) ℝ :=
      !![c, c, 0, 0, 0; 0, 0, c, c, 0; c, -c, 0, 0, 0; 0, 0, c, -c, 0; 0, 0, 0, 0, 1]
    let eigenvalues : Fin 5 → ℝ := ![3, -3, 1, -1, 0]
    Qᵀ * Q = 1 ∧ H * Q = Q * diagonal eigenvalues ∧ H *ᵥ ![0, 0, 0, 0, 1] = 0 := by
  intro A H c Q eigenvalues
  have hc : c ^ 2 = 1 / 2 := by
    change (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hH : H = !![0, 0, 3, 0, 0; 0, 0, 0, 1, 0; 3, 0, 0, 0, 0;
      0, 1, 0, 0, 0; 0, 0, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
      nlinarith only [hc]
  · rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, eigenvalues, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
      ring
  · rw [hH]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

open scoped Matrix.Norms.L2Operator in
private theorem diagonal_two_opNorm (a b : ℝ) :
    ‖(diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap‖ =
      max |a| |b| := by
  change ‖(diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = _
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def, Finset.univ_fin2]
  simp [NNReal.coe_max]

/-- Arbitrarily small diagonal perturbations can interchange the two top directions. -/
theorem diagonal_swap_perturbation (δ : ℝ) (hδ : 0 < δ) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := (diagonal ![1 + δ, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    let B := (diagonal ![1, 1 + δ] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    (∀ i : Fin 2, A.singularValues i = (![1 + δ, 1] : Fin 2 → ℝ) i ∧
      B.singularValues i = A.singularValues i) ∧
      ‖(B - A).toContinuousLinearMap‖ = δ ∧ A.singularValues 0 - A.singularValues 1 = δ ∧
      A (e 0) = (1 + δ) • e 0 ∧ A.adjoint (e 0) = (1 + δ) • e 0 ∧
      B (e 1) = (1 + δ) • e 1 ∧ B.adjoint (e 1) = (1 + δ) • e 1 ∧
      InnerProductGeometry.angle (e 0) (e 1) = Real.pi / 2 := by
  intro e A B
  have horder : Antitone (![1 + δ, 1] : Fin 2 → ℝ) := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i
    change 1 ≤ 1 + δ
    linarith
  have hA (i : Fin 2) : A.singularValues i = (![1 + δ, 1] : Fin 2 → ℝ) i := by
    refine singular_values_of_diagonal (𝕜 := ℝ) ![1 + δ, 1] ![1 + δ, 1]
      ?_ horder (List.Perm.refl _) i
    intro j
    fin_cases j
    · exact add_nonneg zero_le_one hδ.le
    · norm_num
  have hB (i : Fin 2) : B.singularValues i = (![1 + δ, 1] : Fin 2 → ℝ) i := by
    refine singular_values_of_diagonal (𝕜 := ℝ) ![1, 1 + δ] ![1 + δ, 1] ?_ horder ?_ i
    · intro j
      fin_cases j
      · norm_num
      · exact add_nonneg zero_le_one hδ.le
    · simpa [List.ofFn_succ, Fin.succ, Matrix.cons_val_succ'] using
        List.Perm.swap (1 + δ) (1 : ℝ) []
  have hNorm : ‖(B - A).toContinuousLinearMap‖ = δ := by
    have hab : B - A = (diagonal ![-δ, δ] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin := by
      change toEuclideanLin (diagonal ![1, 1 + δ]) -
        toEuclideanLin (diagonal ![1 + δ, 1]) = _
      rw [← map_sub, diagonal_sub]
      congr
      funext i
      fin_cases i <;> simp
    rw [hab, diagonal_two_opNorm, abs_neg, abs_of_pos hδ, max_self]
  have hA0 : A.singularValues 0 = 1 + δ := hA 0
  have hA1 : A.singularValues 1 = 1 := hA 1
  have hDiag (d : Fin 2 → ℝ) (i : Fin 2) :
      (diagonal d).toEuclideanLin (e i) = d i • e i := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact (hasEigenvector_toLin_diagonal d i e.toBasis).apply_eq_smul
  have hAdj (d : Fin 2 → ℝ) : (diagonal d).toEuclideanLin.adjoint = (diagonal d).toEuclideanLin := by
    change (toLin e.toBasis e.toBasis (diagonal d)).adjoint = toLin e.toBasis e.toBasis (diagonal d)
    calc
      _ = toLin e.toBasis e.toBasis (diagonal d)ᴴ := (toLin_conjTranspose e e _).symm
      _ = _ := by rw [diagonal_conjTranspose]; rfl
  refine ⟨fun i => ⟨hA i, (hB i).trans (hA i).symm⟩, hNorm, ?_, hDiag _ 0, ?_, hDiag _ 1, ?_, ?_⟩
  · rw [hA0, hA1]
    ring
  · rw [show A.adjoint = A from hAdj _]
    exact hDiag _ 0
  · rw [show B.adjoint = B from hAdj _]
    exact hDiag _ 1
  · apply (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
    exact e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

private theorem euclidean_two_inner (a b c d : ℝ) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ⟪a • e 0 + b • e 1, c • e 0 + d • e 1⟫_ℝ = a * c + b * d := by
  intro e
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  have h00 : ⟪e 0, e 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow]
  have h11 : ⟪e 1, e 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h00, h01, h10, h11, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- The real two-by-two example gives the stated exact angle and both comparisons to the
spectral-gap bound. -/
theorem symmetric_half_perturbation_angle :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := (diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    let B := (!![4, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    let s := Real.sqrt 10
    let c := 3 + s
    let m := Real.sqrt (c ^ 2 + 1)
    let u := (c / m) • e 0 + (1 / m) • e 1
    let θ := InnerProductGeometry.angle (e 0) u
    A.singularValues 0 = 4 ∧ A.singularValues 1 = 1 ∧ A (e 0) = (4 : ℝ) • e 0 ∧
      B.singularValues 0 = (5 + s) / 2 ∧ B.singularValues 1 = (5 - s) / 2 ∧
      ‖u‖ = 1 ∧ B u = ((5 + s) / 2) • u ∧ B.adjoint u = ((5 + s) / 2) • u ∧
      ‖(B - A).toContinuousLinearMap‖ = 1 / 2 ∧
      A.singularValues 0 - A.singularValues 1 = 3 ∧
      Real.sin θ = Real.sqrt ((1 - 3 / s) / 2) ∧
      16015 / 100000 < Real.sin θ ∧ Real.sin θ < 16025 / 100000 ∧
      Real.sin θ < 1 / 5 ∧ Real.sin θ < Real.sqrt 2 / 5 := by
  intro e A B s c m u θ
  let l : ℝ := (5 + s) / 2
  let d : ℝ := (5 - s) / 2
  let v : EuclideanSpace ℝ (Fin 2) := (-1 / m) • e 0 + (c / m) • e 1
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsSq : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hc : 0 < c := by change 0 < 3 + s; linarith
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmSq : m ^ 2 = c ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs5 : s < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hl : 0 ≤ l := by dsimp [l]; linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hld : d ≤ l := by dsimp [l, d]; linarith
  have hdiagA (i : Fin 2) : A.singularValues i = (![4, 1] : Fin 2 → ℝ) i := by
    refine singular_values_of_diagonal (𝕜 := ℝ) ![4, 1] ![4, 1] ?_ ?_ (List.Perm.refl _) i
    · intro j
      fin_cases j <;> norm_num
    · rw [Fin.antitone_iff_succ_le]
      intro j
      fin_cases j
      norm_num
  have ha0 : A.singularValues 0 = 4 := hdiagA 0
  have ha1 : A.singularValues 1 = 1 := hdiagA 1
  have hA0 : A (e 0) = (4 : ℝ) • e 0 := by
    change (diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (e 0) = _
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact (hasEigenvector_toLin_diagonal _ 0 e.toBasis).apply_eq_smul
  have hB0 : B (e 0) = (4 : ℝ) • e 0 + (1 / 2 : ℝ) • e 1 := by
    change (toLin e.toBasis e.toBasis !![4, 1 / 2; 1 / 2, 1]) (e.toBasis 0) = _
    rw [toLin_self e.toBasis e.toBasis, Fin.sum_univ_two]
    rfl
  have hB1 : B (e 1) = (1 / 2 : ℝ) • e 0 + (1 : ℝ) • e 1 := by
    change (toLin e.toBasis e.toBasis !![4, 1 / 2; 1 / 2, 1]) (e.toBasis 1) = _
    rw [toLin_self e.toBasis e.toBasis, Fin.sum_univ_two]
    rfl
  have hBAdj : B.adjoint = B := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![4, 1 / 2; 1 / 2, 1]
    have hM : Mᴴ = M := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    change (toLin e.toBasis e.toBasis M).adjoint = toLin e.toBasis e.toBasis M
    calc
      _ = toLin e.toBasis e.toBasis Mᴴ := (toLin_conjTranspose e e M).symm
      _ = _ := by rw [hM]
  have hApply (x y : ℝ) :
      B (x • e 0 + y • e 1) = (4 * x + y / 2) • e 0 + (x / 2 + y) • e 1 := by
    rw [map_add, map_smul, map_smul, hB0, hB1]
    module
  have hCoeffs : 4 * c + 1 / 2 = l * c ∧ c / 2 + 1 = l ∧
      -4 + c / 2 = -d ∧ -(1 / 2) + c = d * c := by
    dsimp [c, l, d]
    exact ⟨by nlinarith only [hsSq], by ring, by ring, by nlinarith only [hsSq]⟩
  obtain ⟨hcu, hsv, hcv, hdv⟩ := hCoeffs
  have hu : B u = l • u := by
    change B ((c / m) • e 0 + (1 / m) • e 1) = _
    rw [hApply, smul_add, smul_smul, smul_smul]
    have hz₀ : 4 * (c / m) + (1 / m) / 2 = l * (c / m) := by
      field_simp [hm.ne']
      linarith only [hcu]
    have hz₁ : (c / m) / 2 + 1 / m = l * (1 / m) := by
      field_simp [hm.ne']
      linarith only [hsv]
    rw [hz₀, hz₁]
  have hv : B v = d • v := by
    change B ((-1 / m) • e 0 + (c / m) • e 1) = _
    rw [hApply, smul_add, smul_smul, smul_smul]
    have hz₀ : 4 * (-1 / m) + (c / m) / 2 = d * (-1 / m) := by
      field_simp [hm.ne']
      linarith only [hcv]
    have hz₁ : (-1 / m) / 2 + c / m = d * (c / m) := by
      field_simp [hm.ne']
      linarith only [hdv]
    rw [hz₀, hz₁]
  have huu : ⟪u, u⟫_ℝ = 1 := by
    change ⟪(c / m) • e 0 + (1 / m) • e 1, (c / m) • e 0 + (1 / m) • e 1⟫_ℝ = _
    rw [euclidean_two_inner]
    field_simp [hm.ne']
    nlinarith only [hmSq]
  have hvv : ⟪v, v⟫_ℝ = 1 := by
    change ⟪(-1 / m) • e 0 + (c / m) • e 1, (-1 / m) • e 0 + (c / m) • e 1⟫_ℝ = _
    rw [euclidean_two_inner]
    field_simp [hm.ne']
    nlinarith only [hmSq]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    change ⟪(c / m) • e 0 + (1 / m) • e 1, (-1 / m) • e 0 + (c / m) • e 1⟫_ℝ = _
    rw [euclidean_two_inner]
    ring
  have hON : Orthonormal ℝ (![u, v] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
    rw [orthonormal_iff_ite]
    have hvu := (real_inner_comm u v).trans huv
    intro i j
    fin_cases i <;> fin_cases j
    · exact huu
    · exact huv
    · exact hvu
    · exact hvv
  let f := OrthonormalBasis.mk hON
    (hON.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).ge
  have hB (i : Fin 2) : B.singularValues i = (![l, d] : Fin 2 → ℝ) i := by
    apply singular_values_of_ordered_gram_spectrum B f ![l, d] ![l, d] _ _ (List.Perm.refl _) _ i
    · intro j
      fin_cases j
      · exact hl
      · exact hd
    · rw [Fin.antitone_iff_succ_le]
      intro j
      fin_cases j
      exact hld
    · intro j
      rw [LinearMap.comp_apply, hBAdj]
      fin_cases j
      · change B (B (f 0)) = l ^ 2 • f 0
        have hfu : f 0 = u := by simp [f]
        rw [hfu, hu, map_smul, hu, smul_smul, pow_two]
      · change B (B (f 1)) = d ^ 2 • f 1
        have hfv : f 1 = v := by simp [f]
        rw [hfv, hv, map_smul, hv, smul_smul, pow_two]
  have hnU : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [real_inner_self_eq_norm_sq] at huu
    simpa using huu
  have hDot : ⟪e 0, u⟫_ℝ = c / m := by
    change ⟪e 0, (c / m) • e 0 + (1 / m) • e 1⟫_ℝ = _
    simpa only [one_smul, zero_smul, add_zero, one_mul, zero_mul] using
      euclidean_two_inner 1 0 (c / m) (1 / m)
  have hCos : Real.cos θ = c / m := by
    rw [show θ = InnerProductGeometry.angle (e 0) u from rfl, InnerProductGeometry.cos_angle, hDot,
      e.orthonormal.1, hnU, mul_one, div_one]
  have hSinSq : (Real.sin θ) ^ 2 = (1 - 3 / s) / 2 := by
    calc
      _ = 1 - (c / m) ^ 2 := by
        have htrig := Real.sin_sq_add_cos_sq θ
        rw [hCos] at htrig
        linarith only [htrig]
      _ = 1 / (c ^ 2 + 1) := by
        rw [div_pow, hmSq]
        field_simp [show c ^ 2 + 1 ≠ 0 by positivity]
        ring
      _ = _ := by
        dsimp [c]
        field_simp [hs.ne', show (3 + s) ^ 2 + 1 ≠ 0 by positivity]
        nlinarith only [hsSq, congrArg (fun x : ℝ => s * x) hsSq]
  have hSin : Real.sin θ = Real.sqrt ((1 - 3 / s) / 2) := by
    rw [← hSinSq, Real.sqrt_sq (InnerProductGeometry.sin_angle_nonneg _ _)]
  let Δ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
  have hΔ : B - A = Δ.toEuclideanLin := by
    change toEuclideanLin !![4, 1 / 2; 1 / 2, 1] - toEuclideanLin (diagonal ![4, 1]) = _
    rw [← map_sub]
    congr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Δ, diagonal_apply]
  have hΔGram : Δᴴ * Δ = diagonal ![1 / 4, 1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Δ, mul_apply, Fin.sum_univ_two, diagonal_apply]
  have hΔσ : Δ.toEuclideanLin.singularValues 0 = 1 / 2 := by
    change Δ.toEuclideanLin.singularValues (0 : Fin 2) = (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0
    refine singular_values_of_ordered_gram_spectrum Δ.toEuclideanLin e ![1 / 2, 1 / 2]
      ![1 / 2, 1 / 2] ?_ ?_ (List.Perm.refl _) ?_ 0
    · intro j
      fin_cases j <;> norm_num
    · rw [Fin.antitone_iff_succ_le]
      intro j
      fin_cases j
      norm_num
    · intro j
      change ((toLin e.toBasis e.toBasis Δ).adjoint ∘ₗ toLin e.toBasis e.toBasis Δ) (e j) = _
      have hG : (toLin e.toBasis e.toBasis Δ).adjoint ∘ₗ toLin e.toBasis e.toBasis Δ =
          toLin e.toBasis e.toBasis (diagonal ![1 / 4, 1 / 4]) := by
        calc
          _ = toLin e.toBasis e.toBasis Δᴴ ∘ₗ toLin e.toBasis e.toBasis Δ :=
            congrArg (fun L => L ∘ₗ toLin e.toBasis e.toBasis Δ) (toLin_conjTranspose e e Δ).symm
          _ = toLin e.toBasis e.toBasis (Δᴴ * Δ) := (toLin_mul e.toBasis e.toBasis e.toBasis _ _).symm
          _ = _ := congrArg (toLin e.toBasis e.toBasis) hΔGram
      rw [hG]
      have hd : (fun j : Fin 2 => (![1 / 2, 1 / 2] : Fin 2 → ℝ) j ^ 2) = ![1 / 4, 1 / 4] := by
        funext i
        fin_cases i <;> norm_num
      have he : toLin e.toBasis e.toBasis (diagonal ![1 / 4, 1 / 4]) (e j) =
          (![1 / 4, 1 / 4] : Fin 2 → ℝ) j • e j :=
        (hasEigenvector_toLin_diagonal (![1 / 4, 1 / 4] : Fin 2 → ℝ) j e.toBasis).apply_eq_smul
      rw [he, ← hd]
      rfl
  have hΔNorm : ‖(B - A).toContinuousLinearMap‖ = 1 / 2 := by
    rw [hΔ, operator_norm_eq_first_singular_value, hΔσ]
  have hsLo : (31622776 : ℝ) / 10000000 < s :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsHi : s < (31622777 : ℝ) / 10000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsLoAngle : 16015 / 100000 < Real.sin θ := by
    rw [hSin]
    apply (Real.lt_sqrt (by norm_num)).mpr
    field_simp [hs.ne']
    nlinarith only [hsLo]
  have hsHiAngle : Real.sin θ < 16025 / 100000 := by
    rw [hSin]
    apply (Real.sqrt_lt' (by norm_num)).mpr
    field_simp [hs.ne']
    nlinarith only [hsHi]
  have hsmall : Real.sin θ < 1 / 5 := hsHiAngle.trans (by norm_num)
  have hroot : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨ha0, ha1, hA0, hB 0, hB 1, hnU, hu, hBAdj.symm ▸ hu, hΔNorm,
    by rw [ha0, ha1]; norm_num, hSin, hsLoAngle, hsHiAngle, hsmall,
    hsmall.trans_le (by linarith only [hroot])⟩

/-- The residual bound attains equality for the specified balanced two-axis example. -/
theorem diagonal_residual_equality :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := (diagonal ![5, 2] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
    let H := hermitian_dilation A
    let P := spectral_upper_space H (hermitian_dilation_is_symmetric A) 2
    let w₁ := balanced_vector (𝕜 := ℝ) (e 0) (e 0)
    let w₂ := balanced_vector (𝕜 := ℝ) (e 1) (e 1)
    let w := (Real.sqrt 3 / 2) • w₁ + (1 / 2 : ℝ) • w₂
    P = ℝ ∙ w₁ ∧ ‖w‖ = 1 ∧ ‖Pᗮ.starProjection w‖ = 1 / 2 ∧
      ‖H w - (5 : ℝ) • w‖ = 3 / 2 ∧
      ‖Pᗮ.starProjection w‖ = ‖H w - (5 : ℝ) • w‖ / (5 - 2) := by
  intro e A H P w₁ w₂ w
  have hSorted : Antitone (![5, 2] : Fin 2 → ℝ) := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i
    norm_num
  have hσ (i : Fin 2) : A.singularValues i = (![5, 2] : Fin 2 → ℝ) i := by
    refine singular_values_of_diagonal (𝕜 := ℝ) ![5, 2] ![5, 2] ?_ hSorted (List.Perm.refl _) i
    intro j
    fin_cases j <;> norm_num
  have h0 : A.singularValues 0 = 5 := hσ 0
  have h1 : A.singularValues 1 = 2 := hσ 1
  have hA (i : Fin 2) : A (e i) = (![5, 2] : Fin 2 → ℝ) i • e i := by
    change (diagonal ![5, 2] : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (e i) = _
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact (hasEigenvector_toLin_diagonal _ i e.toBasis).apply_eq_smul
  have hAdj : A.adjoint = A := by
    change (toLin e.toBasis e.toBasis (diagonal ![5, 2])).adjoint =
      toLin e.toBasis e.toBasis (diagonal ![5, 2])
    calc
      _ = toLin e.toBasis e.toBasis (diagonal ![5, 2])ᴴ := (toLin_conjTranspose e e _).symm
      _ = _ := by rw [diagonal_conjTranspose]; rfl
  have hH1 : H w₁ = (5 : ℝ) • w₁ :=
    hermitian_dilation_apply_balanced_vector A (hA 0) (by rw [hAdj]; exact hA 0)
  have hH2 : H w₂ = (2 : ℝ) • w₂ :=
    hermitian_dilation_apply_balanced_vector A (hA 1) (by rw [hAdj]; exact hA 1)
  have hrank := A.singularValues_pos_iff_lt_finrank_range.mp
    (show 0 < A.singularValues 1 by rw [h1]; norm_num)
  let p : LeadingSingularFrame A 1 := by
    have hon : Orthonormal ℝ (fun _ : Fin 1 => e 0) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [if_pos (Subsingleton.elim i j), inner_self_eq_norm_sq_to_K, e.orthonormal.1]
      norm_num
    refine ⟨fun _ => e 0, fun _ => e 0, hon, hon, ?_, ?_⟩
    · intro i
      fin_cases i
      change A (e 0) = A.singularValues 0 • e 0
      rw [h0]
      exact hA 0
    · intro i
      fin_cases i
      change A.adjoint (e 0) = A.singularValues 0 • e 0
      rw [h0, hAdj]
      exact hA 0
  have hP : P = ℝ ∙ w₁ := by
    have hg : A.singularValues 1 < A.singularValues (1 - 1) := by norm_num [h0, h1]
    have hp := spectral_upper_space_dilation_eq_span A (k := 1) (by norm_num) hg p
    change spectral_upper_space H (hermitian_dilation_is_symmetric A) (A.singularValues 1) =
      Submodule.span ℝ (Set.range fun _ : Fin 1 => w₁) at hp
    rwa [h1, Set.range_const] at hp
  have hn (i : Fin 2) : ‖balanced_vector (𝕜 := ℝ) (e i) (e i)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [← real_inner_self_eq_norm_sq, inner_balanced_vector, real_inner_self_eq_norm_sq,
      e.orthonormal.1]
    norm_num
  have hn₁ : ‖w₁‖ = 1 := hn 0
  have hn₂ : ‖w₂‖ = 1 := hn 1
  have h12 : ⟪w₁, w₂⟫_ℝ = 0 := by
    change ⟪balanced_vector (𝕜 := ℝ) (e 0) (e 0), balanced_vector (𝕜 := ℝ) (e 1) (e 1)⟫_ℝ = _
    rw [inner_balanced_vector]
    have hE : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
    simpa using congrArg (fun t : ℝ => (2 : ℝ)⁻¹ * (t + t)) hE
  have hW : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [show w = (Real.sqrt 3 / 2) • w₁ + (1 / 2 : ℝ) • w₂ from rfl,
      norm_add_pow_two_real, real_inner_smul_left, real_inner_smul_right, h12, norm_smul,
      norm_smul, hn₁, hn₂, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2), abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    norm_num [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hQ1 : Pᗮ.starProjection w₁ = 0 :=
    Pᗮ.starProjection_apply_eq_zero_iff.mpr
      (P.le_orthogonal_orthogonal (hP.symm ▸ Submodule.mem_span_singleton_self w₁))
  have hQ2 : Pᗮ.starProjection w₂ = w₂ := by
    apply Pᗮ.starProjection_eq_self_iff.mpr
    rw [hP, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact h12
  have hescape : ‖Pᗮ.starProjection w‖ = 1 / 2 := by
    rw [show w = (Real.sqrt 3 / 2) • w₁ + (1 / 2 : ℝ) • w₂ from rfl,
      map_add, map_smul, map_smul, hQ1, hQ2, smul_zero, zero_add, norm_smul, hn₂]
    norm_num
  have hRes : H w - (5 : ℝ) • w = (-3 / 2 : ℝ) • w₂ := by
    rw [show w = (Real.sqrt 3 / 2) • w₁ + (1 / 2 : ℝ) • w₂ from rfl,
      map_add, map_smul, map_smul, hH1, hH2]
    module
  have hnorm : ‖H w - (5 : ℝ) • w‖ = 3 / 2 := by rw [hRes, norm_smul, hn₂]; norm_num
  exact ⟨hP, hW, hescape, hnorm, by rw [hescape, hnorm]; norm_num⟩

end MathLibrary.LinearAlgebra.SingularValuePerturbationExamples
