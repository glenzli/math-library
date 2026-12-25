import MathLibrary.LinearAlgebra.LeastSquares
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.NoncommRing

/-!
# Block elimination and generalized Schur complements

The strictly invertible block formulas are provided by Mathlib. The change of
variables here also gives a solution equivalence when the reduced block is
singular. For a Hermitian principal block, the generalized elimination uses
its spectral Moore–Penrose inverse and an actual range inclusion.
-/

namespace MathLibrary.LinearAlgebra.GeneralizedSchurComplements

open Matrix Module
open scoped Matrix ComplexOrder

noncomputable section

section BlockAlgebra

variable {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [Fintype κ]
variable {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜} {C : Matrix κ ι 𝕜} {D : Matrix κ κ 𝕜}

/-- Rank is additive on the two actual diagonal blocks. -/
theorem block_diagonal_rank (A : Matrix ι ι 𝕜) (D : Matrix κ κ 𝕜) :
    (fromBlocks A (0 : Matrix ι κ 𝕜) 0 D).rank = A.rank + D.rank := by
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 := fromBlocks A 0 0 D
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ 𝕜 𝕜
  let f := A.mulVecLin.prodMap D.mulVecLin
  have hcomp : e.toLinearMap.comp T.mulVecLin = f.comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext i
      simp [T, e, f, Matrix.fromBlocks_mulVec, LinearEquiv.sumArrowLequivProdArrow_apply_fst]
      rfl
    · funext i
      simp [T, e, f, Matrix.fromBlocks_mulVec, LinearEquiv.sumArrowLequivProdArrow_apply_snd]
      rfl
  have hfin : finrank 𝕜 T.mulVecLin.range = finrank 𝕜 f.range := by
    rw [← LinearEquiv.finrank_map_eq e, ← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ e.range]
  change T.rank = _
  rw [Matrix.rank, hfin]
  change finrank 𝕜 (A.mulVecLin.prodMap D.mulVecLin).range = _
  rw [LinearMap.range_prodMap]
  let p := A.mulVecLin.range
  let q := D.mulVecLin.range
  let E : p.prod q ≃ₗ[𝕜] p × q :=
    { toFun := fun x => (⟨x.val.1, x.prop.1⟩, ⟨x.val.2, x.prop.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.prop, x.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact E.finrank_eq.trans Module.finrank_prod

variable [DecidableEq ι] [DecidableEq κ]

/-- Given exact left and right elimination factors, multiplication yields the diagonal
blocks. The factors have ones on their diagonal, even when `A` is singular. -/
theorem eliminate_blocks {X : Matrix ι κ 𝕜} {Y : Matrix κ ι 𝕜} (hX : A * X = B) (hY : Y * A = C) :
    fromBlocks 1 0 (-Y) 1 * fromBlocks A B C D * fromBlocks 1 (-X) 0 1 =
      fromBlocks A 0 0 (D - C * X) := by
  have hYB : Y * B = C * X := by rw [← hX, ← Matrix.mul_assoc, hY]
  simp [Matrix.fromBlocks_multiply, hX, hY, hYB, sub_eq_add_neg, add_comm]

/-- Rank of the block matrix after exact elimination, without an invertibility condition on A. -/
theorem rank_after_block_elimination {X : Matrix ι κ 𝕜} {Y : Matrix κ ι 𝕜}
    (hX : A * X = B) (hY : Y * A = C) : (fromBlocks A B C D).rank = A.rank + (D - C * X).rank := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 := fromBlocks 1 0 (-Y) 1
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 := fromBlocks 1 (-X) 0 1
  have hL : IsUnit L := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have hU : IsUnit U := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩
  have he : L * fromBlocks A B C D * U = fromBlocks A 0 0 (D - C * X) := eliminate_blocks hX hY
  rw [← block_diagonal_rank A, ← he, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (U.isUnit_iff_isUnit_det.mp hU),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (L.isUnit_iff_isUnit_det.mp hL)]

/-- The missing rank statement in Proposition 37.1. The determinant and invertibility
statements are `Matrix.det_fromBlocks₁₁` and `Matrix.isUnit_fromBlocks_iff_of_invertible₁₁`. -/
theorem rank_schur_complement (hA : IsUnit A) :
    (fromBlocks A B C D).rank = Fintype.card ι + (D - C * A⁻¹ * B).rank := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  simpa only [Matrix.rank_of_isUnit A hA, ← Matrix.mul_assoc] using
    rank_after_block_elimination (A := A) (D := D) (X := A⁻¹ * B) (Y := C * A⁻¹)
      (by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul])
      (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one])

omit [DecidableEq κ] in
/-- Block equations are equivalent to the small Schur system together with the exact
recovery formula for its other coordinate (Equation 37.2). -/
theorem block_solve_iff (hA : IsUnit A) (x u : ι → 𝕜) (y v : κ → 𝕜) :
    fromBlocks A B C D *ᵥ (x ⊕ᵥ y) = u ⊕ᵥ v ↔
      x = A⁻¹ *ᵥ (u - B *ᵥ y) ∧ (D - C * A⁻¹ * B) *ᵥ y = v - (C * A⁻¹) *ᵥ u := by
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsum : ((A *ᵥ x + B *ᵥ y) ⊕ᵥ (C *ᵥ x + D *ᵥ y)) = u ⊕ᵥ v ↔
      (A *ᵥ x + B *ᵥ y = u ∧ C *ᵥ x + D *ᵥ y = v) := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i), funext fun j => congrFun h (.inr j)⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
  rw [hsum]
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  have hrec : A *ᵥ x + B *ᵥ y = u ↔ x = A⁻¹ *ᵥ (u - B *ᵥ y) := by
    constructor
    · intro h
      have h' : A *ᵥ x = u - B *ᵥ y := by rw [← h, add_sub_cancel_right]
      rw [← h', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_add_cancel]
  rw [hrec]
  have hrow : C *ᵥ (A⁻¹ *ᵥ (u - B *ᵥ y)) + D *ᵥ y =
      (D - C * A⁻¹ * B) *ᵥ y + (C * A⁻¹) *ᵥ u := by
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mul_assoc]
    abel
  constructor
  · rintro ⟨hx, hv⟩
    refine ⟨hx, ?_⟩
    rw [hx, hrow] at hv
    rw [← hv, add_sub_cancel_right]
  · rintro ⟨hx, hv⟩
    refine ⟨hx, ?_⟩
    rw [hx, hrow, hv, sub_add_cancel]

omit [DecidableEq κ] in
/-- The full and reduced sets of solutions are in bijection, with the second coordinate as
forward map and the explicit substituted first coordinate as inverse. -/
def block_solution_equiv (hA : IsUnit A) (u : ι → 𝕜) (v : κ → 𝕜) :
    {z : (ι → 𝕜) × (κ → 𝕜) // fromBlocks A B C D *ᵥ (z.1 ⊕ᵥ z.2) = u ⊕ᵥ v} ≃
      {y : κ → 𝕜 // (D - C * A⁻¹ * B) *ᵥ y = v - (C * A⁻¹) *ᵥ u} where
  toFun z := ⟨z.val.2, ((block_solve_iff hA z.val.1 u z.val.2 v).mp z.property).2⟩
  invFun y := ⟨(A⁻¹ *ᵥ (u - B *ᵥ y.val), y.val),
    (block_solve_iff hA _ u y.val v).mpr ⟨rfl, y.property⟩⟩
  left_inv z := Subtype.ext (Prod.ext
    (((block_solve_iff hA z.val.1 u z.val.2 v).mp z.property).1.symm) rfl)
  right_inv _ := rfl

end BlockAlgebra

end

end MathLibrary.LinearAlgebra.GeneralizedSchurComplements

namespace MathLibrary.LinearAlgebra.GeneralizedSchurComplements

open Matrix WithLp RCLike Unitary
open scoped Matrix ComplexOrder InnerProductSpace

noncomputable section

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Spectral Moore–Penrose inverse of a Hermitian matrix. Real scalar inversion fixes zero,
so the formula gives zero on the kernel and reciprocals on the nonzero eigenvalues. -/
def hermitianPinv (hA : A.IsHermitian) : Matrix n n 𝕜 := hA.cfc Inv.inv

private theorem isHermitian_conj_of_real_diag (U : Matrix.unitaryGroup n 𝕜) (d : n → ℝ) :
    IsHermitian (conjStarAlgAut 𝕜 _ U (diagonal (RCLike.ofReal ∘ d))) := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star]
  congr 1
  simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

/-- The spectral inverse is Hermitian, including for a singular principal block. -/
theorem hermitianPinv_isHermitian (hA : A.IsHermitian) : (hermitianPinv hA).IsHermitian :=
  isHermitian_conj_of_real_diag _ _

/-- The two inverse equations and commutativity are the spectral versions of the Penrose laws. -/
theorem hermitianPinv_algebra (hA : A.IsHermitian) :
    A * hermitianPinv hA * A = A ∧
    hermitianPinv hA * A * hermitianPinv hA = hermitianPinv hA ∧
    A * hermitianPinv hA = hermitianPinv hA * A := by
  let T := conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
  let d : n → 𝕜 := RCLike.ofReal ∘ hA.eigenvalues
  have hA' : A = T (diagonal d) := hA.spectral_theorem
  have hP : hermitianPinv hA = T (diagonal fun i => (d i)⁻¹) := by
    change T (diagonal (RCLike.ofReal ∘ Inv.inv ∘ hA.eigenvalues)) = T (diagonal fun i => (d i)⁻¹)
    exact congrArg (fun w => T (diagonal w)) (funext fun i => RCLike.ofReal_inv (K := 𝕜) (hA.eigenvalues i))
  rw [hP, hA']
  simp only [← map_mul, Matrix.diagonal_mul_diagonal]
  constructor
  · apply congrArg (fun x => T (diagonal x))
    funext i
    by_cases h : d i = 0 <;> simp [h]
  · constructor
    · apply congrArg (fun x => T (diagonal x))
      funext i
      by_cases h : d i = 0 <;> simp [h]
    · apply congrArg (fun x => T (diagonal x))
      funext i
      exact mul_comm _ _

/-- The two self-adjointness equations complete the Penrose identities. -/
theorem hermitianPinv_penrose (hA : A.IsHermitian) :
    A * hermitianPinv hA * A = A ∧ hermitianPinv hA * A * hermitianPinv hA = hermitianPinv hA ∧
    (A * hermitianPinv hA).IsHermitian ∧ (hermitianPinv hA * A).IsHermitian := by
  obtain ⟨hAPA, hPAP, hcomm⟩ := hermitianPinv_algebra hA
  have hprod : (A * hermitianPinv hA).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hermitianPinv_isHermitian hA).eq, hA.eq, hcomm]
  exact ⟨hAPA, hPAP, hprod, hcomm ▸ hprod⟩

/-- The spectral inverse is the unique commuting inverse satisfying both inverse equations. -/
theorem hermitianPinv_eq_of_inverse_laws (hA : A.IsHermitian) {G : Matrix n n 𝕜}
    (hAGA : A * G * A = A) (hGAG : G * A * G = G) (hAG : A * G = G * A) :
    hermitianPinv hA = G := by
  let P := hermitianPinv hA
  obtain ⟨hAPA, hPAP, hAP⟩ := hermitianPinv_algebra hA
  have hPA : P * A = A * G := calc
    _ = P * (A * G * A) := by rw [hAGA]
    _ = P * (A * (G * A)) := by rw [Matrix.mul_assoc A G A]
    _ = (P * A * A) * G := by rw [← hAG, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = _ := by rw [← hAP, hAPA]
  calc
    P = P * A * P := hPAP.symm
    _ = A * G * P := by rw [hPA]
    _ = G * (A * P) := by rw [hAG, Matrix.mul_assoc]
    _ = G * (A * G) := by rw [hAP, hPA]
    _ = G := by rwa [← Matrix.mul_assoc]

/-- Spectral inversion on an explicitly real diagonal needs no eigensolver or indexing choice. -/
theorem hermitianPinv_diagonal (d : n → ℝ) (h : (diagonal (RCLike.ofReal ∘ d) : Matrix n n 𝕜).IsHermitian) :
    hermitianPinv h = diagonal (RCLike.ofReal ∘ fun i => (d i)⁻¹) := by
  apply hermitianPinv_eq_of_inverse_laws h
  all_goals
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply, RCLike.ofReal_inv]
  · by_cases hi : (RCLike.ofReal (d i) : 𝕜) = 0 <;> simp [hi]
  · by_cases hi : (RCLike.ofReal (d i) : 𝕜) = 0 <;> simp [hi]
  · exact mul_comm _ _

/-- A Hermitian matrix has range the orthogonal complement of its kernel. The Euclidean
realization records the actual Hilbert space used by the projection. -/
theorem hermitian_range_eq_ker_orthogonal (hA : A.IsHermitian) :
    A.toEuclideanLin.range = A.toEuclideanLin.kerᗮ := by
  rw [LinearMap.orthogonal_ker, (Matrix.isHermitian_iff_isSymmetric.mp hA).adjoint_eq]

/-- The product with the spectral inverse is the orthogonal projection onto the actual range. -/
theorem hermitianPinv_range_projection (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 n) :
    (A * hermitianPinv hA).toEuclideanLin x = A.toEuclideanLin.range.starProjection x := by
  let G := hermitianPinv hA
  have hp : (A * G).toEuclideanLin x = A.toEuclideanLin (G.toEuclideanLin x) := by
    exact LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A G) x
  have hm : (A * G).toEuclideanLin x ∈ A.toEuclideanLin.range := ⟨G.toEuclideanLin x, hp.symm⟩
  refine (Submodule.eq_starProjection_of_mem_orthogonal hm ?_).symm
  rw [LinearMap.orthogonal_range, (Matrix.isHermitian_iff_isSymmetric.mp hA).adjoint_eq, LinearMap.mem_ker,
    map_sub, sub_eq_zero]
  obtain ⟨hAGA, _, hAG⟩ := hermitianPinv_algebra hA
  have hAAG : A * (A * G) = A := by rw [hAG, ← Matrix.mul_assoc, hAGA]
  calc
    _ = (A * (A * G)).toEuclideanLin x := by rw [hAAG]
    _ = _ := LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A (A * G)) x

/-- The range inclusion in Theorem 37.5 is equivalent to the exact matrix equation
`A * A† * B = B` used by the elimination. -/
theorem range_le_iff_hermitianPinv_fixes {m : Type*} [Fintype m]
    (hA : A.IsHermitian) (B : Matrix n m 𝕜) :
    B.mulVecLin.range ≤ A.mulVecLin.range ↔ A * hermitianPinv hA * B = B := by
  let G := hermitianPinv hA
  constructor
  · intro h
    apply Matrix.mulVec_injective
    funext y
    obtain ⟨x, hx⟩ := h (show B.mulVecLin y ∈ B.mulVecLin.range from ⟨y, rfl⟩)
    have hprod : A * G * A = A := (hermitianPinv_algebra hA).1
    change A *ᵥ x = B *ᵥ y at hx
    rw [← Matrix.mulVec_mulVec, ← hx, Matrix.mulVec_mulVec, hprod]
  · rintro h z ⟨y, rfl⟩
    refine ⟨(G * B) *ᵥ y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, G, h]

/-- In real coordinates the Hermitian spectral inverse agrees with the canonical
Moore–Penrose inverse already used for least squares. -/
theorem hermitianPinv_eq_moorePenroseMatrix {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hermitianPinv hA = MathLibrary.LinearAlgebra.LeastSquares.moorePenroseMatrix A := by
  let F := A.toEuclideanLin
  let G := hermitianPinv hA
  let P := G.toEuclideanLin
  have hfit (x : EuclideanSpace ℝ n) : F (P x) = F.range.starProjection x :=
    (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A G) x).symm.trans (hermitianPinv_range_projection hA x)
  have horth (x : EuclideanSpace ℝ n) : P x ∈ F.kerᗮ := by
    change P x ∈ A.toEuclideanLin.kerᗮ
    have hR : A.toEuclideanLin.range = A.toEuclideanLin.kerᗮ := hermitian_range_eq_ker_orthogonal hA
    apply hR.le
    obtain ⟨_, hGAG, hAG⟩ := hermitianPinv_algebra hA
    have hAGG : A * (G * G) = G := by rw [← Matrix.mul_assoc, hAG, hGAG]
    exact ⟨(G * G).toEuclideanLin x, (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A (G * G)) x).symm.trans
      (by rw [hAGG])⟩
  apply Matrix.toEuclideanLin.injective
  rw [MathLibrary.LinearAlgebra.LeastSquares.moorePenroseMatrix, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  apply MathLibrary.LinearAlgebra.LeastSquares.eq_moorePenrose_of_leastSquares_of_orthogonal F x
  · exact (MathLibrary.LinearAlgebra.LeastSquares.isLeastSquares_iff_fit F x (P x)).mpr (hfit x)
  · exact horth x

end

end MathLibrary.LinearAlgebra.GeneralizedSchurComplements

namespace MathLibrary.LinearAlgebra.GeneralizedSchurComplements

open Matrix RCLike Module Finset Unitary
open scoped Matrix ComplexOrder

noncomputable section

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The real value of the usual Hermitian quadratic expression. -/
def quadraticValue (A : Matrix n n 𝕜) (x : n → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ (A *ᵥ x))

omit [DecidableEq n] [DecidableEq m] in
theorem quadraticValue_congruence (A : Matrix n n 𝕜) (U : Matrix n m 𝕜) (x : m → 𝕜) :
    quadraticValue (Uᴴ * A * U) x = quadraticValue A (U *ᵥ x) := by
  unfold quadraticValue
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem quadraticValue_real_diagonal (w : n → ℝ) (x : n → 𝕜) :
    quadraticValue (diagonal (RCLike.ofReal ∘ w)) x = ∑ i, w i * ‖x i‖ ^ 2 := by
  unfold quadraticValue
  change RCLike.re (∑ i, star (x i) * ((diagonal (RCLike.ofReal ∘ w)) *ᵥ x) i) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  change RCLike.re (star (x i) * ((w i : 𝕜) * x i)) = _
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

private def signedPositive (A : Matrix n n 𝕜) (s : ℝ) (W : Submodule 𝕜 (n → 𝕜)) : Prop :=
  ∀ x : W, (x : n → 𝕜) ≠ 0 → 0 < s * quadraticValue A x

private def extendSignSupport (w : n → ℝ) (s : ℝ) : ({i // 0 < s * w i} → 𝕜) →ₗ[𝕜] (n → 𝕜) where
  toFun x i := if h : 0 < s * w i then x ⟨i, h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : 0 < s * w i <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h : 0 < s * w i <;> simp [h]

/-- For a real diagonal, the directions of the selected sign form a maximal
positive-dimensional subspace for the signed quadratic value. -/
private theorem diagonal_signed_dimension (w : n → ℝ) (s : ℝ) :
    (∃ W : Submodule 𝕜 (n → 𝕜), signedPositive (diagonal (RCLike.ofReal ∘ w)) s W ∧
      finrank 𝕜 W = Fintype.card {i // 0 < s * w i}) ∧
    (∀ W : Submodule 𝕜 (n → 𝕜), signedPositive (diagonal (RCLike.ofReal ∘ w)) s W →
      finrank 𝕜 W ≤ Fintype.card {i // 0 < s * w i}) := by
  let I := {i // 0 < s * w i}
  let E : (I → 𝕜) →ₗ[𝕜] (n → 𝕜) := extendSignSupport w s
  have hE (z : I → 𝕜) (i : I) : E z i = z i := by simp [E, extendSignSupport, i.property]
  have hn (z : I → 𝕜) (i : n) (hi : ¬ 0 < s * w i) : E z i = 0 := by simp [E, extendSignSupport, hi]
  have hform (x : n → 𝕜) : s * quadraticValue (diagonal (RCLike.ofReal ∘ w)) x =
      ∑ i, (s * w i) * ‖x i‖ ^ 2 := by rw [quadraticValue_real_diagonal, mul_sum]; simp only [mul_assoc]
  constructor
  · refine ⟨E.range, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz⟩ := x.property
      have hz0 : z ≠ 0 := fun h => hx (hz.symm.trans (by rw [h, map_zero]))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
      change z i ≠ 0 at hi
      rw [← hz, hform]
      refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
      · by_cases hj : 0 < s * w j
        · exact mul_nonneg hj.le (sq_nonneg _)
        · simp [hn z j hj]
      · simpa only [hE z i] using mul_pos i.property (pow_pos (norm_pos_iff.mpr hi) 2)
    · have hinj : Function.Injective E := fun a b h => funext fun i => (hE a i).symm.trans
        ((congrFun h i).trans (hE b i))
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  · intro W hW
    let P : W →ₗ[𝕜] I → 𝕜 := (LinearMap.funLeft 𝕜 𝕜 (Subtype.val : I → n)).comp W.subtype
    have hinj : Function.Injective P := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      by_contra hne
      have hpos := hW x (fun h => hne (Subtype.ext h))
      rw [hform] at hpos
      refine (not_lt_of_ge (sum_nonpos fun i _ => ?_)) hpos
      by_cases hi : 0 < s * w i
      · have hi0 : (x : n → 𝕜) i = 0 := congrFun hx ⟨i, hi⟩
        simp [hi0]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_fintype_fun_eq_card 𝕜)

private theorem signed_dimension_congr {A D : Matrix n n 𝕜} (U : Matrix n n 𝕜) (hU : IsUnit U)
    (hD : D = Uᴴ * A * U) (s : ℝ) (W : Submodule 𝕜 (n → 𝕜))
    (hW : signedPositive D s W) :
    ∃ V : Submodule 𝕜 (n → 𝕜), signedPositive A s V ∧ finrank 𝕜 V = finrank 𝕜 W := by
  let e := U.toLinearEquiv' hU.nonempty_invertible.some
  let V := W.map e.toLinearMap
  refine ⟨V, ?_, LinearEquiv.finrank_map_eq e W⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
  have hx0 : x ≠ 0 := fun h => hy (hxy.symm.trans (by rw [h, map_zero]))
  have hp := hW ⟨x, hx⟩ hx0
  rw [hD, quadraticValue_congruence] at hp
  change U *ᵥ x = (y : n → 𝕜) at hxy
  rwa [hxy] at hp

private theorem conj_inverse_eq {A D : Matrix n n 𝕜} {U : Matrix n n 𝕜} (hU : IsUnit U)
    (h : D = Uᴴ * A * U) : A = U⁻¹ᴴ * D * U⁻¹ := by
  have hd := U.isUnit_iff_isUnit_det.mp hU
  have hh : U⁻¹ᴴ * Uᴴ = 1 := by rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv U hd, Matrix.conjTranspose_one]
  rw [h]
  calc
    _ = (U⁻¹ᴴ * Uᴴ) * A * (U * U⁻¹) := by rw [hh, U.mul_nonsing_inv hd, Matrix.one_mul, Matrix.mul_one]
    _ = U⁻¹ᴴ * (Uᴴ * A * U) * U⁻¹ := by noncomm_ring

private theorem signed_dimension_classify {A D : Matrix n n 𝕜} {U : Matrix n n 𝕜}
    (hU : IsUnit U) (hD : D = Uᴴ * A * U) (s : ℝ) (k : ℕ)
    (h : (∃ W : Submodule 𝕜 (n → 𝕜), signedPositive D s W ∧ finrank 𝕜 W = k) ∧
      (∀ W : Submodule 𝕜 (n → 𝕜), signedPositive D s W → finrank 𝕜 W ≤ k)) :
    (∃ V : Submodule 𝕜 (n → 𝕜), signedPositive A s V ∧ finrank 𝕜 V = k) ∧
      (∀ V : Submodule 𝕜 (n → 𝕜), signedPositive A s V → finrank 𝕜 V ≤ k) := by
  constructor
  · obtain ⟨W, hW, hdim⟩ := h.1
    obtain ⟨V, hV, hVW⟩ := signed_dimension_congr U hU hD s W hW
    exact ⟨V, hV, hVW.trans hdim⟩
  · intro V hV
    have hUi : IsUnit U⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hU
    obtain ⟨W, hW, hWV⟩ := signed_dimension_congr U⁻¹ hUi (conj_inverse_eq hU hD) s V hV
    exact hWV.symm.le.trans (h.2 W hW)

private theorem signed_dimension {A : Matrix n n 𝕜} (hA : A.IsHermitian) (s : ℝ) :
    (∃ W : Submodule 𝕜 (n → 𝕜), signedPositive A s W ∧
      finrank 𝕜 W = Fintype.card {i // 0 < s * hA.eigenvalues i}) ∧
    (∀ W : Submodule 𝕜 (n → 𝕜), signedPositive A s W →
      finrank 𝕜 W ≤ Fintype.card {i // 0 < s * hA.eigenvalues i}) := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hD : diagonal (RCLike.ofReal ∘ hA.eigenvalues) = Uᴴ * A * U := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Unitary.coe_star, star_star, Matrix.conjTranspose_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary.symm
  exact signed_dimension_classify hU hD s _ (diagonal_signed_dimension _ s)

/-- The actual algebraic multiplicity counts of strictly positive, strictly negative,
and zero eigenvalues of a Hermitian matrix. -/
def hermitianInertia {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ℕ × ℕ × ℕ :=
  (Fintype.card {i // 0 < hA.eigenvalues i}, Fintype.card {i // hA.eigenvalues i < 0},
    Fintype.card {i // hA.eigenvalues i = 0})

private theorem zero_count_eq_card_sub_rank {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Fintype.card {i // hA.eigenvalues i = 0} = Fintype.card n - A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs]
  have hcomp := Fintype.card_subtype_compl (fun i => hA.eigenvalues i ≠ 0)
  simpa only [not_not] using hcomp

private theorem hermitian_rank_congruence (A U : Matrix n n 𝕜) (hU : IsUnit U) :
    (Uᴴ * A * U).rank = A.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (U.isUnit_iff_isUnit_det.mp hU),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Uᴴ).isUnit_iff_isUnit_det.mp hU.star)]

/-- Sylvester's inertia law for Hermitian congruence over both ℝ and ℂ, counting
actual eigenvalues and including singular matrices. -/
theorem hermitianInertia_congr {A D : Matrix n n 𝕜} (hA : A.IsHermitian) (hD : D.IsHermitian)
    {U : Matrix n n 𝕜} (hU : IsUnit U) (he : D = Uᴴ * A * U) :
    hermitianInertia hA = hermitianInertia hD := by
  have hcount (s : ℝ) : Fintype.card {i // 0 < s * hA.eigenvalues i} =
      Fintype.card {i // 0 < s * hD.eigenvalues i} := by
    have ha := signed_dimension hA s
    have hd := signed_dimension_classify hU he s _ (signed_dimension hD s)
    obtain ⟨wa, hwa, hda⟩ := ha.1
    obtain ⟨wd, hwd, hdd⟩ := hd.1
    exact le_antisymm (hda ▸ hd.2 wa hwa) (hdd ▸ ha.2 wd hwd)
  have hp := hcount 1
  have hn := hcount (-1)
  simp only [one_mul] at hp
  simp only [neg_one_mul, neg_pos] at hn
  simp only [hermitianInertia, hp, hn, zero_count_eq_card_sub_rank, he, hermitian_rank_congruence _ _ hU]

/-- A real diagonal has the inertia obtained by counting its three sign fibres. -/
theorem hermitianInertia_diagonal (w : n → ℝ)
    (hd : (diagonal (RCLike.ofReal ∘ w) : Matrix n n 𝕜).IsHermitian) :
    hermitianInertia hd = (Fintype.card {i // 0 < w i}, Fintype.card {i // w i < 0}, Fintype.card {i // w i = 0}) := by
  have hcounts (s : ℝ) : Fintype.card {i // 0 < s * hd.eigenvalues i} = Fintype.card {i // 0 < s * w i} := by
    obtain ⟨⟨U, hu, hU⟩, hf⟩ := diagonal_signed_dimension (𝕜 := 𝕜) w s
    obtain ⟨⟨V, hv, hV⟩, hg⟩ := signed_dimension hd s
    exact le_antisymm (hV ▸ hf V hv) (hU ▸ hg U hu)
  have hp := hcounts 1
  have hn := hcounts (-1)
  simp only [one_mul] at hp
  simp only [neg_one_mul, neg_pos] at hn
  have hc : Fintype.card {i // (w i : 𝕜) ≠ 0} = Fintype.card {i // w i ≠ 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => not_congr RCLike.ofReal_eq_zero))
  simp only [hermitianInertia, hp, hn, zero_count_eq_card_sub_rank, Matrix.rank_diagonal, Function.comp_apply]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (congrArg (fun k => Fintype.card n - k) hc).trans
    (by simpa only [not_not] using (Fintype.card_subtype_compl (fun i => w i ≠ 0)).symm)

end

end MathLibrary.LinearAlgebra.GeneralizedSchurComplements

namespace MathLibrary.LinearAlgebra.GeneralizedSchurComplements

open Matrix WithLp RCLike Unitary
open scoped Matrix ComplexOrder InnerProductSpace

noncomputable section

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {D : Matrix m m 𝕜}

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem hermitian_block_diagonal (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (fromBlocks A (0 : Matrix n m 𝕜) 0 D).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.eq, hD.eq]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem hermitian_block (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (fromBlocks A B Bᴴ D).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.eq, hD.eq]

omit [DecidableEq n] [DecidableEq m] in
private theorem card_sum_predicate {p : n ⊕ m → Prop} [DecidablePred p] :
    Fintype.card {i // p i} = Fintype.card {i // p (.inl i)} + Fintype.card {j // p (.inr j)} := by
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]

/-- The inertia of a block diagonal Hermitian matrix is the componentwise sum of block inertias. -/
theorem hermitianInertia_block_diagonal (hA : A.IsHermitian) (hD : D.IsHermitian) :
    hermitianInertia (hermitian_block_diagonal hA hD) =
      ((hermitianInertia hA).1 + (hermitianInertia hD).1,
       (hermitianInertia hA).2.1 + (hermitianInertia hD).2.1,
       (hermitianInertia hA).2.2 + (hermitianInertia hD).2.2) := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  let V : Matrix m m 𝕜 := hD.eigenvectorUnitary
  let W : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fromBlocks U 0 0 V
  let w : n ⊕ m → ℝ := hA.eigenvalues ⊕ᵥ hD.eigenvalues
  have hW : IsUnit W := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨Unitary.isUnit_coe, Unitary.isUnit_coe⟩
  have hu : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Unitary.coe_star, star_star, Matrix.conjTranspose_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hv : Vᴴ * D * V = diagonal (RCLike.ofReal ∘ hD.eigenvalues) := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Unitary.coe_star, star_star, Matrix.conjTranspose_conjTranspose] using
      hD.conjStarAlgAut_star_eigenvectorUnitary
  have hd : (diagonal (RCLike.ofReal ∘ w) : Matrix (n ⊕ m) (n ⊕ m) 𝕜).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp [RCLike.star_def])
  have hdiag : diagonal (RCLike.ofReal ∘ w) = Wᴴ * fromBlocks A 0 0 D * W := by
    have he : (RCLike.ofReal ∘ w : n ⊕ m → 𝕜) =
        (RCLike.ofReal ∘ hA.eigenvalues) ⊕ᵥ (RCLike.ofReal ∘ hD.eigenvalues) := by
      funext i
      cases i <;> rfl
    rw [he, ← Matrix.fromBlocks_diagonal]
    simp [W, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose, hu, hv]
  rw [hermitianInertia_congr (hermitian_block_diagonal hA hD) hd hW hdiag, hermitianInertia_diagonal]
  simp only [hermitianInertia, w, card_sum_predicate, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The positive-definiteness criterion in Proposition 37.4, using the native PSD and
invertibility criteria. -/
theorem posDef_schur_iff (hA : IsUnit A) :
    (fromBlocks A B Bᴴ D).PosDef ↔ A.PosDef ∧ (D - Bᴴ * A⁻¹ * B).PosDef := by
  letI : Invertible A := hA.nonempty_invertible.some
  have hS : IsUnit (fromBlocks A B Bᴴ D) ↔ IsUnit (D - Bᴴ * A⁻¹ * B) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := Bᴴ) (D := D))
  constructor
  · intro h
    have ha : A.PosDef := by
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa using h.1.submatrix Sum.inl, ?_⟩
      intro x hx
      have he : (x ⊕ᵥ (0 : m → 𝕜)) ≠ 0 := fun h0 => hx (funext fun i => congrFun h0 (.inl i))
      simpa [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec] using h.dotProduct_mulVec_pos he
    have hs := (Matrix.PosDef.fromBlocks₁₁ B D ha).mp h.posSemidef
    exact ⟨ha, hs.posDef_iff_isUnit.mpr (hS.mp h.isUnit)⟩
  · rintro ⟨ha, hs⟩
    have h := (Matrix.PosDef.fromBlocks₁₁ B D ha).mpr hs.posSemidef
    exact h.posDef_iff_isUnit.mpr (hS.mpr hs.isUnit)

/-- Schur remainder formed with the spectral Moore–Penrose inverse. -/
def generalizedSchur (hA : A.IsHermitian) (B : Matrix n m 𝕜) (D : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  D - Bᴴ * hermitianPinv hA * B

/-- The unit-upper elimination matrix is invertible with or without an invertible principal block. -/
def schurChange (X : Matrix n m 𝕜) : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fromBlocks 1 (-X) 0 1

theorem schurChange_isUnit (X : Matrix n m 𝕜) : IsUnit (schurChange X) :=
  Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩

omit [Fintype m] [DecidableEq m] in
theorem generalizedSchur_hermitian (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (generalizedSchur hA B D).IsHermitian := by
  apply hD.sub
  simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hermitianPinv_isHermitian hA).eq, Matrix.mul_assoc]

private theorem hermitian_block_eliminate (hA : A.IsHermitian) {X : Matrix n m 𝕜} (hX : A * X = B) :
    (schurChange X)ᴴ * fromBlocks A B Bᴴ D * schurChange X = fromBlocks A 0 0 (D - Bᴴ * X) := by
  have hY : Xᴴ * A = Bᴴ := by simpa only [Matrix.conjTranspose_mul, hA.eq] using congrArg Matrix.conjTranspose hX
  simpa [schurChange, Matrix.fromBlocks_conjTranspose] using (eliminate_blocks (D := D) hX hY)

/-- The exact generalized block congruence, even when the first block is singular. -/
theorem generalized_schur_congruence (hA : A.IsHermitian) (hR : B.mulVecLin.range ≤ A.mulVecLin.range) :
    let U := schurChange (hermitianPinv hA * B)
    Uᴴ * fromBlocks A B Bᴴ D * U = fromBlocks A 0 0 (generalizedSchur hA B D) := by
  have hX : A * (hermitianPinv hA * B) = B := by
    rw [← Matrix.mul_assoc, (range_le_iff_hermitianPinv_fixes hA B).mp hR]
  simpa only [generalizedSchur, Matrix.mul_assoc] using hermitian_block_eliminate (D := D) hA hX

/-- The rank and inertia formulas in Theorem 37.5 do not require the complement to be PSD. -/
theorem generalized_schur_rank_inertia (hA : A.IsHermitian) (hD : D.IsHermitian)
    (hR : B.mulVecLin.range ≤ A.mulVecLin.range) :
    (fromBlocks A B Bᴴ D).rank = A.rank + (generalizedSchur hA B D).rank ∧
    hermitianInertia (hermitian_block hA hD (B := B)) =
      ((hermitianInertia hA).1 + (hermitianInertia (generalizedSchur_hermitian hA hD (B := B))).1,
       (hermitianInertia hA).2.1 + (hermitianInertia (generalizedSchur_hermitian hA hD (B := B))).2.1,
       (hermitianInertia hA).2.2 + (hermitianInertia (generalizedSchur_hermitian hA hD (B := B))).2.2) := by
  let U := schurChange (hermitianPinv hA * B)
  let S := generalizedSchur hA B D
  have hU : IsUnit U := schurChange_isUnit _
  have hcong := generalized_schur_congruence (D := D) hA hR
  let hS := generalizedSchur_hermitian hA hD (B := B)
  refine ⟨?_, ?_⟩
  · rw [← block_diagonal_rank A S, ← hcong, hermitian_rank_congruence _ _ hU]
  · rw [hermitianInertia_congr (hermitian_block hA hD) (hermitian_block_diagonal hA hS) hU hcong.symm,
      hermitianInertia_block_diagonal hA hS]

/-- In the ordinary invertible case the inertia formula uses the ordinary inverse. -/
theorem schur_complement_inertia (hA : A.IsHermitian) (hD : D.IsHermitian) (hAu : IsUnit A) :
    let S := D - Bᴴ * A⁻¹ * B
    let hS : S.IsHermitian := hD.sub (by
      simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hA.eq,
        Matrix.mul_assoc])
    hermitianInertia (hermitian_block hA hD (B := B)) =
      ((hermitianInertia hA).1 + (hermitianInertia hS).1,
       (hermitianInertia hA).2.1 + (hermitianInertia hS).2.1,
       (hermitianInertia hA).2.2 + (hermitianInertia hS).2.2) := by
  intro S hS
  have hdet := A.isUnit_iff_isUnit_det.mp hAu
  have hX : A * (A⁻¹ * B) = B := by rw [← Matrix.mul_assoc, A.mul_nonsing_inv hdet, Matrix.one_mul]
  have he := hermitian_block_eliminate (D := D) hA hX
  exact (hermitianInertia_congr (hermitian_block hA hD) (hermitian_block_diagonal hA hS)
    (schurChange_isUnit (A⁻¹ * B)) (by simpa only [S, Matrix.mul_assoc] using he.symm)).trans
    (hermitianInertia_block_diagonal hA hS)

omit [DecidableEq n] [DecidableEq m] in
private theorem posSemidef_block_diagonal_iff :
    (fromBlocks A (0 : Matrix n m 𝕜) 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef := by
  constructor
  · intro h
    exact ⟨by simpa using h.submatrix Sum.inl, by simpa using h.submatrix Sum.inr⟩
  · rintro ⟨ha, hd⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hermitian_block_diagonal ha.1 hd.1) fun x => ?_
    have hx := ha.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have hy := hd.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_def] using add_nonneg hx hy

omit [DecidableEq n] [DecidableEq m] in
/-- The kernel of a PSD principal block is killed by the adjoint cross block. -/
theorem cross_adjoint_annihilates_kernel (h : (fromBlocks A B Bᴴ D).PosSemidef)
    {x : n → 𝕜} (hx : A *ᵥ x = 0) : Bᴴ *ᵥ x = 0 := by
  let y : n ⊕ m → 𝕜 := x ⊕ᵥ 0
  have hmul : fromBlocks A B Bᴴ D *ᵥ y = (0 : n → 𝕜) ⊕ᵥ (Bᴴ *ᵥ x) := by
    simp [y, Matrix.fromBlocks_mulVec, hx]
  have hq : star y ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ y) = 0 := by
    simp [hmul, y, dotProduct, Fintype.sum_sum_type]
  have hzero := (h.dotProduct_mulVec_zero_iff y).mp hq
  funext j
  simpa only [hmul, Sum.elim_inr, Pi.zero_apply] using congrFun hzero (.inr j)

omit [DecidableEq m] in
/-- The PSD hypothesis forces the actual range inclusion, even at a singular principal block. -/
theorem cross_range_le_of_posSemidef (h : (fromBlocks A B Bᴴ D).PosSemidef) :
    B.mulVecLin.range ≤ A.mulVecLin.range := by
  let hA : A.IsHermitian := by simpa using h.1.submatrix Sum.inl
  rintro b ⟨y, rfl⟩
  have hb : toLp 2 (B *ᵥ y) ∈ A.toEuclideanLin.kerᗮ := by
    intro x hx
    have hx' : A *ᵥ x.ofLp = 0 := by
      have hh := LinearMap.mem_ker.mp hx
      simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hh
    have hker := cross_adjoint_annihilates_kernel h hx'
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm,
      Matrix.dotProduct_mulVec, show (star x.ofLp) ᵥ* B = star (Bᴴ *ᵥ x.ofLp) by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose], hker, star_zero, zero_dotProduct]
  rw [← hermitian_range_eq_ker_orthogonal hA] at hb
  obtain ⟨z, hz⟩ := hb
  refine ⟨z.ofLp, ?_⟩
  simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_toLp] using congrArg WithLp.ofLp hz

/-- The complete generalized Schur complement criterion (Theorem 37.5), including its
necessary range inclusion. -/
theorem generalized_schur_posSemidef_iff (hA : A.IsHermitian) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ A.PosSemidef ∧ B.mulVecLin.range ≤ A.mulVecLin.range ∧
      (generalizedSchur hA B D).PosSemidef := by
  let H := fromBlocks A B Bᴴ D
  have hc (hR : B.mulVecLin.range ≤ A.mulVecLin.range) :
      H.PosSemidef ↔ A.PosSemidef ∧ (generalizedSchur hA B D).PosSemidef := by
    let U := schurChange (hermitianPinv hA * B)
    have hU : IsUnit U := schurChange_isUnit _
    have he : Uᴴ * H * U = fromBlocks A 0 0 (generalizedSchur hA B D) := generalized_schur_congruence hA hR
    rw [← hU.posSemidef_star_left_conjugate_iff, Matrix.star_eq_conjTranspose, he, posSemidef_block_diagonal_iff]
  constructor
  · intro h
    have hR := cross_range_le_of_posSemidef h
    exact ⟨((hc hR).mp h).1, hR, ((hc hR).mp h).2⟩
  · rintro ⟨ha, hr, hs⟩
    exact (hc hr).mpr ⟨ha, hs⟩

omit [DecidableEq n] [DecidableEq m] in
private theorem quadraticValue_block_diagonal (x : n → 𝕜) (y : m → 𝕜) :
    quadraticValue (fromBlocks A (0 : Matrix n m 𝕜) 0 D) (x ⊕ᵥ y) =
      quadraticValue A x + quadraticValue D y := by
  simp [quadraticValue, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

/-- Completing the square continues to hold with a singular principal block whenever the
cross block has range in the range of the principal block. -/
theorem generalized_schur_quadraticValue (hA : A.IsHermitian) (hR : B.mulVecLin.range ≤ A.mulVecLin.range)
    (x : n → 𝕜) (y : m → 𝕜) : quadraticValue (fromBlocks A B Bᴴ D) (x ⊕ᵥ y) =
      quadraticValue A (x + (hermitianPinv hA * B) *ᵥ y) + quadraticValue (generalizedSchur hA B D) y := by
  let X := hermitianPinv hA * B
  let U := schurChange X
  let z := (x + X *ᵥ y) ⊕ᵥ y
  have hz : U *ᵥ z = x ⊕ᵥ y := by
    simp [U, schurChange, z, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, add_assoc]
  have hq := quadraticValue_congruence (fromBlocks A B Bᴴ D) U z
  rw [generalized_schur_congruence (D := D) hA hR, hz, quadraticValue_block_diagonal] at hq
  exact hq.symm

/-- For each fixed remaining coordinate, the minimum is the Schur value and its entire
minimizer set is the displayed translate of the kernel. -/
theorem generalized_schur_minimizers (hA : A.PosSemidef) (hR : B.mulVecLin.range ≤ A.mulVecLin.range)
    (y : m → 𝕜) :
    let shift := (hermitianPinv hA.1 * B) *ᵥ y
    let H := fromBlocks A B Bᴴ D
    let S := generalizedSchur hA.1 B D
    (∀ x : n → 𝕜, quadraticValue S y ≤ quadraticValue H (x ⊕ᵥ y)) ∧
    {x : n → 𝕜 | quadraticValue H (x ⊕ᵥ y) = quadraticValue S y} =
      (fun z => -shift + z) '' (A.mulVecLin.ker : Set (n → 𝕜)) := by
  intro shift H S
  have hq (x : n → 𝕜) : quadraticValue H (x ⊕ᵥ y) = quadraticValue A (x + shift) + quadraticValue S y :=
    generalized_schur_quadraticValue hA.1 hR x y
  have hz (z : n → 𝕜) : quadraticValue A z = 0 ↔ z ∈ A.mulVecLin.ker := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hA.dotProduct_mulVec_zero_iff]
    constructor
    · intro hr
      exact RCLike.ext (by simpa only [RCLike.zero_re] using hr)
        (by rw [hA.1.im_star_dotProduct_mulVec_self, RCLike.zero_im])
    · intro h
      simp [quadraticValue, h]
  refine ⟨fun x => by rw [hq]; exact le_add_of_nonneg_left (hA.re_dotProduct_nonneg _), ?_⟩
  ext x
  change quadraticValue H (x ⊕ᵥ y) = quadraticValue S y ↔ ∃ z ∈ A.mulVecLin.ker, -shift + z = x
  have he : (quadraticValue A (x + shift) + quadraticValue S y = quadraticValue S y) ↔
      quadraticValue A (x + shift) = 0 := by constructor <;> intro h <;> linarith
  rw [hq, he, hz]
  constructor
  · intro hx
    exact ⟨x + shift, hx, by abel⟩
  · rintro ⟨z, hz, rfl⟩
    simpa only [show -shift + z + shift = z by abel] using hz

end

end MathLibrary.LinearAlgebra.GeneralizedSchurComplements

namespace MathLibrary.LinearAlgebra.GeneralizedSchurComplements

open Matrix RCLike
open scoped Matrix ComplexOrder

noncomputable section

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
variable {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {D : Matrix m m 𝕜}

/-- A positive definite first block gives an attained minimum with the unique recovering
first coordinate, for every fixed second coordinate. -/
theorem schur_complement_minimizer (hA : A.PosDef) (y : m → 𝕜) :
    let S := D - Bᴴ * A⁻¹ * B
    let H := fromBlocks A B Bᴴ D
    (∀ x : n → 𝕜, quadraticValue S y ≤ quadraticValue H (x ⊕ᵥ y)) ∧
      ∀ x : n → 𝕜, quadraticValue H (x ⊕ᵥ y) = quadraticValue S y ↔ x = -((A⁻¹ * B) *ᵥ y) := by
  intro S H
  letI : Invertible A := hA.isUnit.nonempty_invertible.some
  let z := (A⁻¹ * B) *ᵥ y
  have hq (x : n → 𝕜) : quadraticValue H (x ⊕ᵥ y) = quadraticValue A (x + z) + quadraticValue S y := by
    simpa only [H, S, z, quadraticValue, Matrix.dotProduct_mulVec, map_add] using
      congrArg RCLike.re (Matrix.schur_complement_eq₁₁ B D x y hA.1)
  refine ⟨fun x => by rw [hq]; exact le_add_of_nonneg_left (hA.posSemidef.re_dotProduct_nonneg _), ?_⟩
  intro x
  constructor
  · intro h
    by_contra hx
    have hz : x + z ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
    have hpos := (RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hz)).1
    change 0 < quadraticValue A (x + z) at hpos
    rw [hq] at h
    linarith
  · rintro rfl
    rw [hq, neg_add_cancel]
    simp [quadraticValue]

end

end MathLibrary.LinearAlgebra.GeneralizedSchurComplements

namespace MathLibrary.LinearAlgebra.GeneralizedSchurComplements

open Matrix Finset
open scoped Matrix ComplexOrder

noncomputable section

private def scalarBlock (r : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := !![r]

private theorem scalarBlock_inv {r : ℝ} (hr : r ≠ 0) : (scalarBlock r)⁻¹ = scalarBlock r⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [scalarBlock, Matrix.mul_apply, hr]

private theorem scalarBlock_one : scalarBlock 1 = 1 := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rfl

private theorem scalarBlock_isUnit {r : ℝ} (hr : r ≠ 0) : IsUnit (scalarBlock r) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simpa only [scalarBlock, Matrix.det_fin_one_of, isUnit_iff_ne_zero] using hr

private theorem scalarBlock_inertia (r : ℝ) (h : (scalarBlock r).IsHermitian) :
    hermitianInertia h = (if 0 < r then 1 else 0, if r < 0 then 1 else 0, if r = 0 then 1 else 0) := by
  have he : scalarBlock r = diagonal (RCLike.ofReal ∘ fun _ : Fin 1 => r) := by
    ext i j
    simp only [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  revert h
  rw [he]
  intro h
  rw [hermitianInertia_diagonal]
  by_cases hp : 0 < r <;> by_cases hn : r < 0 <;> by_cases hz : r = 0 <;>
    simp [hp, hn, hz, Fintype.card_subtype_true]

/-- The scalar pivot in Example 37.2 is 5/2 and the exact determinant is 5. -/
theorem example37_2 :
    scalarBlock 4 - scalarBlock 3 * (scalarBlock 2)⁻¹ * scalarBlock 1 = scalarBlock (5/2) ∧
      (fromBlocks (scalarBlock 2) (scalarBlock 1) (scalarBlock 3) (scalarBlock 4)).det = 5 ∧
      (Matrix.det !![2, 1; 3, 4] : ℝ) = 5 := by
  have hs : scalarBlock 4 - scalarBlock 3 * (scalarBlock 2)⁻¹ * scalarBlock 1 = scalarBlock (5/2) := by
    rw [scalarBlock_inv (by norm_num : (2 : ℝ) ≠ 0)]
    ext i j
    simp only [Subsingleton.elim i 0, Subsingleton.elim j 0]
    norm_num [scalarBlock, Matrix.mul_apply]
  letI : Invertible (scalarBlock 2) := (scalarBlock_isUnit (by norm_num : (2 : ℝ) ≠ 0)).nonempty_invertible.some
  refine ⟨hs, ?_, by norm_num [Matrix.det_fin_two]⟩
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hs]
  norm_num [scalarBlock, Matrix.det_fin_one_of]

/-- The first worked exercise uses the actual `2+1` blocks in the stated matrix. -/
theorem exercise01_three_by_three :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 2]
    let C := Bᵀ
    let D := scalarBlock 4
    A.det = 5 ∧ A⁻¹ * B = !![-2/5; 4/5] ∧ D - C * A⁻¹ * B = scalarBlock (12/5) ∧
      (fromBlocks A B C D).det = 12 ∧ (fromBlocks A B C D).rank = 3 := by
  intro A B C D
  have ha : A.det = 5 := by norm_num [A, Matrix.det_fin_two]
  have hau : IsUnit A := A.isUnit_iff_isUnit_det.mpr (ha ▸ isUnit_iff_ne_zero.mpr (by norm_num : (5 : ℝ) ≠ 0))
  have hainv : A⁻¹ = !![3/5, -1/5; -1/5, 2/5] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hB : A⁻¹ * B = !![-2/5; 4/5] := by
    rw [hainv]
    ext i j
    rw [Subsingleton.elim j 0]
    fin_cases i <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hs : D - C * A⁻¹ * B = scalarBlock (12/5) := by
    rw [Matrix.mul_assoc, hB]
    ext i j
    simp only [Subsingleton.elim i 0, Subsingleton.elim j 0]
    norm_num [B, C, D, Matrix.mul_apply, Fin.sum_univ_two, scalarBlock]
  refine ⟨ha, hB, hs, ?_, ?_⟩
  · letI : Invertible A := hau.nonempty_invertible.some
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, ha, hs]
    norm_num [scalarBlock, Matrix.det_fin_one_of]
  · rw [rank_schur_complement hau, hs, Matrix.rank_of_isUnit _ (scalarBlock_isUnit (by norm_num))]
    norm_num

/-- The requested elimination order in the second exercise, and direct verification of the
unique solution of the original equations. -/
theorem exercise02_schur_recovery :
    let A := scalarBlock 2
    let B := scalarBlock 1
    let C := scalarBlock 3
    let D := scalarBlock 4
    let u : Fin 1 → ℝ := ![5]
    let v : Fin 1 → ℝ := ![10]
    (D - C * A⁻¹ * B) = scalarBlock (5/2) ∧ v - (C * A⁻¹) *ᵥ u = ![5/2] ∧
      (∀ y : Fin 1 → ℝ, (D - C * A⁻¹ * B) *ᵥ y = v - (C * A⁻¹) *ᵥ u ↔ y = ![1]) ∧
      A⁻¹ *ᵥ (u - B *ᵥ ![1]) = ![2] ∧
      fromBlocks A B C D *ᵥ ((![2] : Fin 1 → ℝ) ⊕ᵥ ![1]) = u ⊕ᵥ v ∧
      (∀ x y, fromBlocks A B C D *ᵥ (x ⊕ᵥ y) = u ⊕ᵥ v ↔ x = ![2] ∧ y = ![1]) := by
  intro A B C D u v
  have hs : D - C * A⁻¹ * B = scalarBlock (5/2) := example37_2.1
  have hAinv : A⁻¹ = scalarBlock (1/2) := by
    change (scalarBlock 2)⁻¹ = _
    simpa only [one_div] using (scalarBlock_inv (by norm_num : (2 : ℝ) ≠ 0))
  have hv : v - (C * A⁻¹) *ᵥ u = ![5/2] := by
    rw [hAinv]
    funext i
    rw [Subsingleton.elim i 0]
    norm_num [u, v, C, scalarBlock, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have hy (y : Fin 1 → ℝ) : (D - C * A⁻¹ * B) *ᵥ y = v - (C * A⁻¹) *ᵥ u ↔ y = ![1] := by
    rw [hs, hv]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      have hh := congrFun h 0
      norm_num [scalarBlock, Matrix.mulVec, dotProduct] at hh ⊢
      linarith
    · rintro rfl
      funext i
      rw [Subsingleton.elim i 0]
      norm_num [scalarBlock, Matrix.mulVec, dotProduct]
  have hx : A⁻¹ *ᵥ (u - B *ᵥ ![1]) = ![2] := by
    rw [hAinv]
    funext i
    rw [Subsingleton.elim i 0]
    norm_num [u, B, scalarBlock, Matrix.mulVec, dotProduct]
  refine ⟨hs, hv, hy, hx, ?_, ?_⟩
  · funext i
    rcases i with i | i
    all_goals
      fin_cases i
      norm_num [Matrix.fromBlocks_mulVec, A, B, C, D, u, v, scalarBlock, Matrix.mulVec, dotProduct]
  · intro x y
    have hau : IsUnit A := scalarBlock_isUnit (by norm_num : (2 : ℝ) ≠ 0)
    rw [block_solve_iff hau, hy y]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.trans hx, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hx.symm, rfl⟩

private def indefinitePivot : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks (scalarBlock (-2)) (scalarBlock 1) (scalarBlock 1) (scalarBlock 3)

private theorem scalarBlock_hermitian (r : ℝ) : (scalarBlock r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Subsingleton.elim i 0, Subsingleton.elim j 0]

private theorem indefinitePivot_hermitian : indefinitePivot.IsHermitian := by
  change _ᴴ = _
  rw [indefinitePivot, Matrix.fromBlocks_conjTranspose, (scalarBlock_hermitian (-2)).eq,
    (scalarBlock_hermitian 1).eq, (scalarBlock_hermitian 3).eq]

/-- The indefinite principal pivot has a well-defined complement and inertia. Its critical
point in the first variable is a maximum and its quadratic expression has no lower bound. -/
theorem exercise03_indefinite_pivot :
    scalarBlock 3 - scalarBlock 1 * (scalarBlock (-2))⁻¹ * scalarBlock 1 = scalarBlock (7/2) ∧
    hermitianInertia indefinitePivot_hermitian = (1, 1, 0) ∧
    (∀ x y : ℝ, quadraticValue indefinitePivot ((![x] : Fin 1 → ℝ) ⊕ᵥ ![y]) =
      -2 * (x - y / 2)^2 + (7/2) * y ^ 2) ∧
    (∀ y : ℝ, (∀ x : ℝ, quadraticValue indefinitePivot ((![x] : Fin 1 → ℝ) ⊕ᵥ ![y]) ≤ (7/2) * y ^ 2) ∧
      quadraticValue indefinitePivot ((![y/2] : Fin 1 → ℝ) ⊕ᵥ ![y]) = (7/2) * y ^ 2 ∧
      ∀ t : ℝ, ∃ x : ℝ, quadraticValue indefinitePivot ((![x] : Fin 1 → ℝ) ⊕ᵥ ![y]) < t) := by
  have hs : scalarBlock 3 - scalarBlock 1 * (scalarBlock (-2))⁻¹ * scalarBlock 1 = scalarBlock (7/2) := by
    rw [scalarBlock_inv (by norm_num : (-2 : ℝ) ≠ 0)]
    ext i j
    simp only [Subsingleton.elim i 0, Subsingleton.elim j 0]
    norm_num [scalarBlock, Matrix.mul_apply]
  have hq (x y : ℝ) : quadraticValue indefinitePivot ((![x] : Fin 1 → ℝ) ⊕ᵥ ![y]) =
      -2 * (x - y / 2)^2 + (7/2) * y ^ 2 := by
    norm_num [quadraticValue, indefinitePivot, Matrix.fromBlocks_mulVec, dotProduct, scalarBlock,
      Fintype.sum_sum_type, Matrix.mulVec, RCLike.re_to_real]
    ring
  refine ⟨hs, ?_, hq, ?_⟩
  · have hI := schur_complement_inertia (B := scalarBlock 1) (scalarBlock_hermitian (-2))
      (scalarBlock_hermitian 3) (scalarBlock_isUnit (by norm_num : (-2 : ℝ) ≠ 0))
    have hBc : (scalarBlock 1)ᴴ = scalarBlock 1 := (scalarBlock_hermitian 1).eq
    dsimp only at hI
    have hS : scalarBlock 3 - (scalarBlock 1)ᴴ * (scalarBlock (-2))⁻¹ * scalarBlock 1 = scalarBlock (7/2) := by
      rw [hBc, hs]
    have hsI : ∀ T : Matrix (Fin 1) (Fin 1) ℝ, T = scalarBlock (7/2) →
        ∀ h : T.IsHermitian, hermitianInertia h = (1, 0, 0) := by
      rintro _ rfl h
      norm_num [scalarBlock_inertia]
    rw [scalarBlock_inertia] at hI
    simp only [hsI _ hS] at hI
    let H := fromBlocks (scalarBlock (-2)) (scalarBlock 1) (scalarBlock 1)ᴴ (scalarBlock 3)
    suffices ∀ T : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, T = H →
        ∀ h : T.IsHermitian, hermitianInertia h = (1, 1, 0) by
      apply this indefinitePivot _ indefinitePivot_hermitian
      simp only [H, hBc, indefinitePivot]
    rintro T rfl h
    norm_num at hI
    exact hI
  · intro y
    refine ⟨fun x => by rw [hq]; nlinarith [sq_nonneg (x - y / 2)], by rw [hq]; ring, ?_⟩
    intro t
    let a : ℝ := (7/2) * y ^ 2 + |t| + 1
    have ha : 1 ≤ a := by dsimp [a]; nlinarith [abs_nonneg t, sq_nonneg y]
    refine ⟨y / 2 + a, ?_⟩
    rw [hq, add_sub_cancel_left]
    have haeq : a = (7/2) * y ^ 2 + |t| + 1 := rfl
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ a), neg_abs_le t, sq_nonneg y]

private def singularPrincipal : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]

private theorem singularPrincipal_posSemidef : singularPrincipal.PosSemidef := by
  rw [singularPrincipal, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem singularPrincipal_pinv :
    hermitianPinv singularPrincipal_posSemidef.1 = diagonal ![1/2, 0] := by
  have he : singularPrincipal = diagonal (RCLike.ofReal ∘ (![2, 0] : Fin 2 → ℝ)) := rfl
  suffices ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), A = diagonal (RCLike.ofReal ∘ (![2, 0] : Fin 2 → ℝ)) →
      ∀ h : A.IsHermitian, hermitianPinv h = diagonal ![1/2, 0] from this _ he _
  rintro A rfl h
  rw [hermitianPinv_diagonal]
  congr 1
  funext i
  fin_cases i <;> norm_num [RCLike.ofReal_real_eq_id]

private def goodCross : Matrix (Fin 2) (Fin 1) ℝ := !![2; 0]
private def badCross : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
private def goodBorder : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks singularPrincipal goodCross goodCrossᴴ (scalarBlock 3)
private def badBorder : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks singularPrincipal badCross badCrossᴴ (scalarBlock 3)

private theorem goodCross_range : goodCross.mulVecLin.range ≤ singularPrincipal.mulVecLin.range := by
  rintro b ⟨y, rfl⟩
  refine ⟨![y 0, 0], ?_⟩
  funext i
  fin_cases i <;> norm_num [singularPrincipal, goodCross, Matrix.mulVecLin_apply,
    Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]

private theorem goodCross_pinv : hermitianPinv singularPrincipal_posSemidef.1 * goodCross = !![1; 0] := by
  rw [singularPrincipal_pinv]
  ext i j
  rw [Subsingleton.elim j 0]
  fin_cases i <;> norm_num [goodCross, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem good_schur : generalizedSchur singularPrincipal_posSemidef.1 goodCross (scalarBlock 3) = scalarBlock 1 := by
  rw [generalizedSchur, Matrix.mul_assoc, goodCross_pinv]
  ext i j
  simp only [Subsingleton.elim i 0, Subsingleton.elim j 0]
  norm_num [goodCross, Matrix.mul_apply, Fin.sum_univ_two, scalarBlock, Matrix.conjTranspose_apply]

private theorem goodBorder_kernel (x : Fin 2 ⊕ Fin 1 → ℝ) : goodBorder *ᵥ x = 0 ↔
    x (Sum.inl 0) = 0 ∧ x (Sum.inr 0) = 0 := by
  have hh : goodBorder *ᵥ x =
      (![2 * x (Sum.inl 0) + 2 * x (Sum.inr 0), 0] ⊕ᵥ ![2 * x (Sum.inl 0) + 3 * x (Sum.inr 0)]) := by
    funext i
    rcases i with i | j
    · fin_cases i <;> norm_num [goodBorder, singularPrincipal, Matrix.fromBlocks_mulVec, goodCross,
        Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Subsingleton.elim j 0]
      norm_num [goodBorder, scalarBlock, Matrix.fromBlocks_mulVec, goodCross, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
  rw [hh]
  constructor
  · intro h
    have hl := congrFun h (Sum.inl 0)
    have hr := congrFun h (Sum.inr 0)
    change 2 * x (Sum.inl 0) + 2 * x (Sum.inr 0) = 0 at hl
    change 2 * x (Sum.inl 0) + 3 * x (Sum.inr 0) = 0 at hr
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    funext i
    rcases i with i | j
    · fin_cases i
      all_goals norm_num [hl, hr]
    · rw [Subsingleton.elim j 0]
      norm_num [hl, hr]

/-- The compatible singular exercise has rank two and the kernel supported on the second
original coordinate. Its elimination factor is a unit. -/
theorem exercise04_singular_compatible :
    hermitianPinv singularPrincipal_posSemidef.1 = diagonal ![1/2, 0] ∧
    hermitianPinv singularPrincipal_posSemidef.1 * goodCross = !![1; 0] ∧
    goodCross.mulVecLin.range ≤ singularPrincipal.mulVecLin.range ∧
    generalizedSchur singularPrincipal_posSemidef.1 goodCross (scalarBlock 3) = scalarBlock 1 ∧
    goodBorder.PosSemidef ∧ goodBorder.rank = 2 ∧
    goodBorder.mulVecLin.ker = Submodule.span ℝ {Pi.single (Sum.inl (1 : Fin 2)) 1} ∧
    IsUnit (schurChange (hermitianPinv singularPrincipal_posSemidef.1 * goodCross)) := by
  have hs : (scalarBlock 1).PosSemidef := by
    rw [scalarBlock_one]
    exact Matrix.PosSemidef.one
  have hR : singularPrincipal.rank = 1 := by
    rw [singularPrincipal, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter]
    norm_num [Fin.sum_univ_two]
  have hD := scalarBlock_hermitian 3
  refine ⟨singularPrincipal_pinv, goodCross_pinv, goodCross_range, good_schur, ?_, ?_, ?_, schurChange_isUnit _⟩
  · apply (generalized_schur_posSemidef_iff singularPrincipal_posSemidef.1).mpr
    exact ⟨singularPrincipal_posSemidef, goodCross_range, good_schur.symm ▸ hs⟩
  · have h := (generalized_schur_rank_inertia singularPrincipal_posSemidef.1 hD goodCross_range).1
    change goodBorder.rank = _ at h
    rw [h, hR, good_schur, Matrix.rank_of_isUnit _ (scalarBlock_isUnit one_ne_zero)]
    norm_num
  · ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, goodBorder_kernel, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h0, h2⟩
      refine ⟨x (.inl 1), funext fun i => ?_⟩
      rcases i with i | j
      · fin_cases i <;> norm_num [Pi.single_apply, h0]
      · rw [Subsingleton.elim j 0]
        simp [h2]
    · rintro ⟨c, rfl⟩
      constructor
      · norm_num [Pi.single_apply]
      · simp

private theorem badCross_pinv : hermitianPinv singularPrincipal_posSemidef.1 * badCross = 0 := by
  rw [singularPrincipal_pinv]
  ext i j
  rw [Subsingleton.elim j 0]
  fin_cases i <;> norm_num [badCross, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem badBorder_value (t : ℝ) :
    quadraticValue badBorder ((![0, t] : Fin 2 → ℝ) ⊕ᵥ ![1]) = 2 * t + 3 := by
  norm_num [badBorder, singularPrincipal, badCross, scalarBlock, Matrix.fromBlocks_mulVec, quadraticValue,
    Fintype.sum_sum_type, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, RCLike.re_to_real]
  ring

/-- The incompatible example has positive formal remainder but the stated fixed-slice
quadratic expression is unbounded below. -/
theorem exercise05_singular_incompatible :
    hermitianPinv singularPrincipal_posSemidef.1 * badCross = 0 ∧
    generalizedSchur singularPrincipal_posSemidef.1 badCross (scalarBlock 3) = scalarBlock 3 ∧
    ¬ badCross.mulVecLin.range ≤ singularPrincipal.mulVecLin.range ∧ ¬ badBorder.PosSemidef ∧
    (∀ t : ℝ, quadraticValue badBorder ((![0, t] : Fin 2 → ℝ) ⊕ᵥ ![1]) = 2 * t + 3) ∧
    (∀ c : ℝ, ∃ t : ℝ, quadraticValue badBorder ((![0, t] : Fin 2 → ℝ) ⊕ᵥ ![1]) < c) := by
  have hs : generalizedSchur singularPrincipal_posSemidef.1 badCross (scalarBlock 3) = scalarBlock 3 := by
    rw [generalizedSchur, Matrix.mul_assoc, badCross_pinv, Matrix.mul_zero, sub_zero]
  have hR : ¬ badCross.mulVecLin.range ≤ singularPrincipal.mulVecLin.range := by
    intro h
    obtain ⟨z, hz⟩ := h (show badCross.mulVecLin ![1] ∈ badCross.mulVecLin.range from ⟨_, rfl⟩)
    have he := congrFun hz 1
    norm_num [singularPrincipal, badCross, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal,
      Matrix.mulVec, dotProduct] at he
  refine ⟨badCross_pinv, hs, hR, fun h => hR (cross_range_le_of_posSemidef h), badBorder_value, ?_⟩
  intro c
  refine ⟨(c - 4) / 2, ?_⟩
  rw [badBorder_value]
  linarith

/-- The scalar zero-pivot example shows why a positive formal complement cannot replace
the range hypothesis. -/
theorem zero_pivot_counterexample :
    let A := scalarBlock 0
    let B := scalarBlock 1
    let D := scalarBlock 1
    let H := fromBlocks A B Bᴴ D
    let hA : A.IsHermitian := scalarBlock_hermitian 0
    hermitianPinv hA = 0 ∧ generalizedSchur hA B D = scalarBlock 1 ∧
    ¬ B.mulVecLin.range ≤ A.mulVecLin.range ∧ ¬ H.PosSemidef ∧ H.det = -1 := by
  intro A B D H hA
  have he : A = 0 := by ext i j; simp [A, scalarBlock, Subsingleton.elim i j]
  have hp : hermitianPinv hA = 0 := by
    apply hermitianPinv_eq_of_inverse_laws hA
    simp [he]
    simp [he]
    simp [he]
  have hB : B = 1 := scalarBlock_one
  have hD : D = 1 := scalarBlock_one
  have hr : ¬ B.mulVecLin.range ≤ A.mulVecLin.range := by
    rw [he, hB, Matrix.mulVecLin_zero, LinearMap.range_zero, Matrix.mulVecLin_one, LinearMap.range_id]
    exact not_le_of_gt bot_lt_top
  refine ⟨hp, by simp [generalizedSchur, hp, D], hr, fun h => hr (cross_range_le_of_posSemidef h), ?_⟩
  letI : Invertible D := hD.symm ▸ invertibleOne
  change (fromBlocks A B Bᴴ D).det = -1
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, he, hB, hD]
  norm_num

end

end MathLibrary.LinearAlgebra.GeneralizedSchurComplements

namespace MathLibrary.LinearAlgebra.GeneralizedSchurComplements

open Matrix Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

/-- The actual zero-pivot counterexample has one strictly positive and one strictly
negative eigenvalue. -/
theorem zero_pivot_counterexample_inertia :
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 0 1 1 1
    let hH : H.IsHermitian := by simp [H, Matrix.IsHermitian, Matrix.fromBlocks_transpose]
    hermitianInertia hH = (1, 1, 0) := by
  intro H hH
  let U : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 1 0 (-1) 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := -1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  have ha : A.IsHermitian := Matrix.isHermitian_one.neg
  have hd : D.IsHermitian := Matrix.isHermitian_one
  have hU : IsUnit U := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  have he : fromBlocks A 0 0 D = Uᴴ * H * U := by
    simp [U, H, A, D, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]
  rw [hermitianInertia_congr hH (hermitian_block_diagonal ha hd) hU he, hermitianInertia_block_diagonal ha hd]
  have heq (T : Matrix (Fin 1) (Fin 1) ℝ) (r : ℝ) (h : T = scalarBlock r) (hT : T.IsHermitian) :
      hermitianInertia hT = (if 0 < r then 1 else 0, if r < 0 then 1 else 0, if r = 0 then 1 else 0) := by
    subst T
    exact scalarBlock_inertia r hT
  have hA' : A = scalarBlock (-1) := by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  have hD' : D = scalarBlock 1 := scalarBlock_one.symm
  rw [heq A (-1) hA' ha, heq D 1 hD' hd]
  norm_num

/-- The fixed-slice expression tends to negative infinity along the free singular variable. -/
theorem exercise05_singular_slice_tendsto :
    Tendsto (fun t : ℝ => quadraticValue badBorder ((![0, t] : Fin 2 → ℝ) ⊕ᵥ ![1])) atBot atBot := by
  refine tendsto_atBot.mpr (fun b => ?_)
  filter_upwards [eventually_le_atBot ((b - 3) / 2)] with t ht
  rw [badBorder_value]
  linarith

/-- The indefinite slice tends to negative infinity for large absolute first coordinate. -/
theorem exercise03_indefinite_large_abs (y b : ℝ) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, K ≤ |x| →
      quadraticValue indefinitePivot ((![x] : Fin 1 → ℝ) ⊕ᵥ ![y]) < b := by
  let a : ℝ := (7/2) * y ^ 2 + |b| + 1
  have haeq : a = (7/2) * y ^ 2 + |b| + 1 := rfl
  have ha : 1 ≤ a := by dsimp [a]; nlinarith [abs_nonneg b, sq_nonneg y]
  refine ⟨a + |y / 2|, by linarith [abs_nonneg (y / 2)], fun x hx => ?_⟩
  have htri : |x| ≤ |x - y / 2| + |y / 2| := by simpa only [sub_add_cancel] using abs_add_le (x - y / 2) (y / 2)
  have hrel : a ≤ |x - y / 2| := by linarith
  have hsquare : a ^ 2 ≤ (x - y / 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (show 0 ≤ a by linarith) hrel 2
  rw [exercise03_indefinite_pivot.2.2.1 x y]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ a), neg_abs_le b, sq_nonneg y]

end

end MathLibrary.LinearAlgebra.GeneralizedSchurComplements
