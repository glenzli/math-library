import MathLibrary.LinearAlgebra.VariationalEigenvalues
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Data.Fin.Embedding
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-!
# Characteristic polynomial for a diagonal orthogonal compression
-/

open Matrix Module Polynomial Submodule
open scoped BigOperators Matrix

namespace MathLibrary.LinearAlgebra.InverseCompressionSpectra

noncomputable section

private abbrev omitted_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ) (i : ι) : ℝ[X] :=
  Lagrange.nodal (Finset.univ.erase i) lam

private theorem adjugate_orthogonal_conjugate {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (Q D : Matrix ι ι R) (hQ : Qᵀ * Q = 1) :
    (Qᵀ*D*Q).adjugate = Qᵀ*D.adjugate*Q := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hDet : (Qᵀ).det * Q.det = 1 := by rw [← Matrix.det_mul,hQ,Matrix.det_one]
  have hAdj : Q.adjugate = Q.det • Qᵀ := calc
    _ = (Qᵀ*Q)*Q.adjugate := by rw [hQ,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  have hAdjT : (Qᵀ).adjugate = (Qᵀ).det • Q := calc
    _ = (Q*Qᵀ)*(Qᵀ).adjugate := by rw [hQ',Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,hAdj,hAdjT]
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hDet,one_smul,Matrix.mul_assoc]

/-- A diagonal operator compressed to the first columns of an actual
orthogonal matrix has the polynomial weighted by its final column squares. -/
theorem orthogonal_principal_charpoly {n : ℕ} (lam : Fin (n+1) → ℝ)
    (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hQ : Qᵀ * Q = 1) :
    ((Qᵀ * Matrix.diagonal lam * Q).submatrix Fin.castSucc Fin.castSucc).charpoly =
      ∑ i, C (Q i (Fin.last n))^2 * omitted_factor lam i := by
  apply Polynomial.funext
  intro t
  let B := Qᵀ * Matrix.diagonal lam * Q
  let S := (Matrix.scalar (Fin (n+1))) t - B
  let last := Fin.last n
  have hShift : S = Qᵀ * Matrix.diagonal (fun i => t-lam i) * Q := by
    change (Matrix.scalar (Fin (n+1))) t - B = _
    rw [← Matrix.diagonal_sub,Matrix.mul_sub,Matrix.sub_mul]
    congr 1
    have hS : Matrix.diagonal (fun _ : Fin (n+1) => t) = t • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) := by
      rw [← Matrix.diagonal_one,← Matrix.diagonal_smul]
      congr 1
      funext i
      simp
    rw [hS,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hQ]
    exact hS
  have hPrincipal : S.submatrix Fin.castSucc Fin.castSucc =
      Matrix.scalar (Fin n) t - B.submatrix Fin.castSucc Fin.castSucc := by
    dsimp only [S]
    rw [Matrix.submatrix_sub]
    change ((Matrix.scalar (Fin (n+1))) t).submatrix Fin.castSucc Fin.castSucc -
      B.submatrix Fin.castSucc Fin.castSucc = _
    rw [Matrix.scalar_apply,Matrix.submatrix_diagonal _ _ (Fin.castSucc_injective n)]
    rfl
  have hAdj : S.adjugate last last = (S.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    dsimp only [last]
    rw [Fin.succAbove_last]
    rw [← two_mul, pow_mul, show (-1 : ℝ)^2 = 1 by ring, one_pow,one_mul]
  change Polynomial.eval t (B.submatrix Fin.castSucc Fin.castSucc).charpoly = _
  rw [Matrix.eval_charpoly, ← hPrincipal, ← hAdj, hShift, adjugate_orthogonal_conjugate Q _ hQ,
    Matrix.adjugate_diagonal, Matrix.mul_apply]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Lagrange.eval_nodal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  ring

/-- The coordinate-square weight from interpolating the target polynomial at the
corresponding original spectral value. -/
def cofactor_weight {n : ℕ} (lam : Fin (n+1) → ℝ) (mu : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  (Lagrange.nodal Finset.univ mu).eval (lam i) / (omitted_factor lam i).eval (lam i)

/-- Interpolation of a degree-`n` polynomial at the `n+1` original nodes gives
the formula with the unnormalized cofactor polynomials. -/
theorem cofactor_weight_interpolation {n : ℕ} {lam : Fin (n+1) → ℝ} (hLam : Function.Injective lam)
    (mu : Fin n → ℝ) :
    (∑ i, C (cofactor_weight lam mu i) * omitted_factor lam i) = Lagrange.nodal Finset.univ mu := by
  let q := Lagrange.nodal Finset.univ mu
  have hDegree : q.degree < (Finset.univ : Finset (Fin (n+1))).card := by
    dsimp only [q]
    rw [Lagrange.degree_nodal,Finset.card_univ,Fintype.card_fin,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self n
  symm
  calc
    q = Lagrange.interpolate Finset.univ lam (fun i => q.eval (lam i)) :=
      Lagrange.eq_interpolate hLam.injOn hDegree
    _ = _ := by
      rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ i)]
      rw [cofactor_weight,div_eq_mul_inv,Polynomial.C_mul]
      ring

/-- The cofactor weights sum to one, from the coefficient of the leading term
in the interpolation identity. -/
theorem cofactor_weights_sum {n : ℕ} {lam : Fin (n+1) → ℝ} (hLam : Function.Injective lam)
    (mu : Fin n → ℝ) : ∑ i, cofactor_weight lam mu i = 1 := by
  have hL (i : Fin (n+1)) : (omitted_factor lam i).natDegree = n := by
    rw [Lagrange.natDegree_nodal,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  have hC (i : Fin (n+1)) : (omitted_factor lam i).coeff n = 1 := by
    simpa only [hL i] using (Lagrange.nodal_monic (s := Finset.univ.erase i) (v := lam)).coeff_natDegree
  have hR : (Lagrange.nodal Finset.univ mu).coeff n = 1 := by
    have h := (Lagrange.nodal_monic (s := Finset.univ) (v := mu)).coeff_natDegree
    simpa only [Lagrange.natDegree_nodal,Finset.card_univ,Fintype.card_fin] using h
  have h := congrArg (fun p : ℝ[X] => p.coeff n) (cofactor_weight_interpolation hLam mu)
  simpa only [Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,hC,mul_one,hR] using h

private theorem cofactor_weight_paired_product {n : ℕ} (lam : Fin (n+1) → ℝ) (mu : Fin n → ℝ)
    (i : Fin (n+1)) :
    cofactor_weight lam mu i = ∏ j : Fin n, (lam i-mu j)/(lam i-lam (i.succAbove j)) := by
  have hImage : (Finset.univ : Finset (Fin n)).map i.succAboveEmb = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Fin.coe_succAboveEmb,Finset.mem_erase,and_true]
    exact Fin.exists_succAbove_eq_iff
  rw [cofactor_weight,Lagrange.eval_nodal,Lagrange.eval_nodal, ← hImage,Finset.prod_map,Finset.prod_div_distrib]
  rfl

/-- The sign comparison for strict interlacing pairs every target factor with
the original factor on the same side of the node. -/
theorem cofactor_weights_pos {n : ℕ} {lam : Fin (n+1) → ℝ} {mu : Fin n → ℝ}
    (hLam : StrictMono lam) (hSep : ∀ j, lam j.castSucc < mu j ∧ mu j < lam j.succ)
    (i : Fin (n+1)) : 0 < cofactor_weight lam mu i := by
  rw [cofactor_weight_paired_product]
  apply Finset.prod_pos
  intro j _
  by_cases hJi : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hJi]
    have hUp : mu j < lam i := (hSep j).2.trans_le
      (hLam.monotone (Fin.castSucc_lt_iff_succ_le.mp hJi))
    exact div_pos (sub_pos.mpr hUp) (sub_pos.mpr (hLam hJi))
  · have hIj : i ≤ j.castSucc := le_of_not_gt hJi
    rw [Fin.succAbove_of_le_castSucc _ _ hIj]
    have hDown : lam i < mu j := (hLam.monotone hIj).trans_lt (hSep j).1
    exact div_pos_of_neg_of_neg (sub_neg.mpr hDown)
      (sub_neg.mpr (hLam (hIj.trans_lt Fin.castSucc_lt_succ)))

/-- Weak separation with distinct original nodes still gives nonnegative
weights, including at a target node equal to an original node. -/
theorem cofactor_weights_nonneg {n : ℕ} {lam : Fin (n+1) → ℝ} {mu : Fin n → ℝ}
    (hLam : StrictMono lam) (hSep : ∀ j, lam j.castSucc ≤ mu j ∧ mu j ≤ lam j.succ)
    (i : Fin (n+1)) : 0 ≤ cofactor_weight lam mu i := by
  rw [cofactor_weight_paired_product]
  apply Finset.prod_nonneg
  intro j _
  by_cases hJi : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hJi]
    have hUp : mu j ≤ lam i := (hSep j).2.trans
      (hLam.monotone (Fin.castSucc_lt_iff_succ_le.mp hJi))
    exact div_nonneg (sub_nonneg.mpr hUp) (sub_nonneg.mpr (hLam hJi).le)
  · have hIj : i ≤ j.castSucc := le_of_not_gt hJi
    rw [Fin.succAbove_of_le_castSucc _ _ hIj]
    have hDown : lam i ≤ mu j := (hLam.monotone hIj).trans (hSep j).1
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hDown)
      (sub_nonpos.mpr (hLam (hIj.trans_lt Fin.castSucc_lt_succ)).le)



section Hyperplane

open VariationalEigenvalues
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem matrix_in_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] (A : E →ₗ[ℝ] E)
    (e : OrthonormalBasis ι ℝ E) (lam : ι → ℝ) (hEig : ∀ i, A (e i) = lam i • e i) :
    A.toMatrix e.toBasis e.toBasis = Matrix.diagonal lam := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change e.toBasis.repr (A (e j)) i = Matrix.diagonal lam i j
  rw [hEig, e.coe_toBasis_repr_apply,e.repr_apply_apply,inner_smul_right,e.inner_eq_ite]
  by_cases hij : i = j <;> simp [hij]

/-- Deleting one actual unit direction in a real orthonormal eigenbasis gives
the cofactor polynomial with squared eigenbasis coordinates as weights. -/
theorem hyperplane_compression_charpoly {n : ℕ} (hn : finrank ℝ E = n+1) (A : E →ₗ[ℝ] E)
    (e : OrthonormalBasis (Fin (n+1)) ℝ E) (lam : Fin (n+1) → ℝ)
    (hEig : ∀ i, A (e i) = lam i • e i) (v : E) (hv : ‖v‖ = 1) :
    (compression A ((ℝ ∙ v)ᗮ)).charpoly =
      ∑ i, C (e.repr v i)^2 * omitted_factor lam i := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  let U := (ℝ ∙ v)ᗮ
  letI : Fact (finrank ℝ E = n+1) := ⟨hn⟩
  let b : OrthonormalBasis (Fin n) ℝ U := OrthonormalBasis.fromOrthogonalSpanSingleton n hv0
  let a : Fin (n+1) → E := Fin.snoc (fun i => (b i : E)) v
  have hO : Orthonormal ℝ a := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [a,hv]
      · have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).property
        simpa [a,Fin.ne_of_gt (Fin.castSucc_lt_last j)] using h
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).property
        simpa [a,Fin.ne_of_lt (Fin.castSucc_lt_last i)] using h
      · simpa only [a,Fin.snoc_castSucc,Fin.castSucc_inj] using orthonormal_iff_ite.mp b.orthonormal i j
  have hRank : finrank ℝ (Submodule.span ℝ (Set.range a)) = finrank ℝ E := by
    rw [finrank_span_eq_card hO.linearIndependent,Fintype.card_fin,hn]
  have hSpan : ⊤ ≤ Submodule.span ℝ (Set.range a) := (Submodule.eq_top_of_finrank_eq hRank).ge
  let c := OrthonormalBasis.mk hO hSpan
  have hc : ⇑c = a := OrthonormalBasis.coe_mk _ _
  let Q := e.toBasis.toMatrix c.toBasis
  have hQ : Qᵀ*Q = 1 := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      e.toMatrix_orthonormalBasis_conjTranspose_mul_self c
  have hMat := matrix_in_eigenbasis A e lam hEig
  have hRect : U.subtype.toMatrix b.toBasis e.toBasis = Q.submatrix id Fin.castSucc := by
    ext i j
    simp only [Q,LinearMap.toMatrix_apply,Basis.toMatrix_apply,Matrix.submatrix_apply,id_eq]
    change e.toBasis.repr ((b j : E)) i = e.toBasis.repr (c j.castSucc) i
    rw [show c j.castSucc = (b j : E) by rw [hc]; exact Fin.snoc_castSucc _ _ _]
  have hSub : ((Qᵀ*Matrix.diagonal lam*Q).submatrix Fin.castSucc Fin.castSucc) =
      (Q.submatrix id Fin.castSucc)ᵀ * Matrix.diagonal lam * Q.submatrix id Fin.castSucc := by
    ext i j
    rfl
  have hComp := compression_to_matrix A U e b
  dsimp only at hComp
  rw [hRect,hMat,← hSub] at hComp
  rw [← LinearMap.charpoly_toMatrix (compression A U) b.toBasis, hComp,
    orthogonal_principal_charpoly lam Q hQ]
  have hColumn (i : Fin (n+1)) : Q i (Fin.last n) = e.repr v i := by
    change e.toBasis.toMatrix c.toBasis i (Fin.last n) = _
    rw [Basis.toMatrix_apply]
    change e.toBasis.repr (c (Fin.last n)) i = _
    rw [show c (Fin.last n) = v by rw [hc]; exact Fin.snoc_last _ _,e.coe_toBasis_repr_apply]
  simp_rw [hColumn]

end Hyperplane


section WeakInterlacing

open Metric Filter
open scoped Topology

private def normal_from_weights {n : ℕ} (w : Fin (n+1) → ℝ) : EuclideanSpace ℝ (Fin (n+1)) :=
  WithLp.toLp 2 (fun i => Real.sqrt (w i))

private theorem normal_from_weights_sq {n : ℕ} {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : Fin (n+1)) : (normal_from_weights w i)^2 = w i :=
  Real.sq_sqrt (hw i)

private theorem normal_from_weights_unit {n : ℕ} {w : Fin (n+1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) : ‖normal_from_weights w‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq,one_pow]
  simpa only [normal_from_weights_sq hw] using hs

/-- Strict consecutive interlacing gives the actual unit normal with the stated
nonnegative coordinates and exactly the target polynomial. -/
theorem strict_interlacing_normal {n : ℕ} {lam : Fin (n+1) → ℝ} {mu : Fin n → ℝ}
    (hLam : StrictMono lam) (hSep : ∀ j, lam j.castSucc < mu j ∧ mu j < lam j.succ) :
    ∃ y : EuclideanSpace ℝ (Fin (n+1)), ‖y‖ = 1 ∧
      (∀ i, y i = Real.sqrt (cofactor_weight lam mu i)) ∧
      (∑ i, C ((y i)^2) * omitted_factor lam i) = Lagrange.nodal Finset.univ mu := by
  have hw (i) : 0 ≤ cofactor_weight lam mu i := (cofactor_weights_pos hLam hSep i).le
  refine ⟨normal_from_weights (cofactor_weight lam mu),
    normal_from_weights_unit hw (cofactor_weights_sum hLam.injective mu), fun _ => rfl, ?_⟩
  simpa only [normal_from_weights_sq hw] using cofactor_weight_interpolation hLam.injective mu

/-- Consecutive weak interlacing allows repeated original or target values.
Small alternating displacements give strict interlacing, then a convergent
subsequence of actual unit normals gives the required polynomial. -/
theorem weak_interlacing_normal {n : ℕ} {lam : Fin (n+1) → ℝ} {mu : Fin n → ℝ}
    (hLam : Monotone lam) (hSep : ∀ j, lam j.castSucc ≤ mu j ∧ mu j ≤ lam j.succ) :
    ∃ y : EuclideanSpace ℝ (Fin (n+1)), ‖y‖ = 1 ∧
      (∑ i, C ((y i)^2) * omitted_factor lam i) = Lagrange.nodal Finset.univ mu := by
  let δ (k : ℕ) : ℝ := 1/((k : ℝ)+1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let l (k : ℕ) (i : Fin (n+1)) := lam i + (2*(i.val : ℝ))*δ k
  let m (k : ℕ) (j : Fin n) := mu j + (2*(j.val : ℝ)+1)*δ k
  have hl (k : ℕ) : StrictMono (l k) := by
    intro i j hij
    have hN : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact add_lt_add_of_le_of_lt (hLam hij.le) (mul_lt_mul_of_pos_right (by linarith) (hδ k))
  have hm (k : ℕ) (j : Fin n) : l k j.castSucc < m k j ∧ m k j < l k j.succ := by
    dsimp only [l,m,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    constructor
    · refine add_lt_add_of_le_of_lt (hSep j).1 (mul_lt_mul_of_pos_right ?_ (hδ k))
      linarith
    · refine add_lt_add_of_le_of_lt (hSep j).2 (mul_lt_mul_of_pos_right ?_ (hδ k))
      push_cast
      linarith
  choose y hy hCoord hp using fun k => strict_interlacing_normal (hl k) (hm k)
  have hyMem (k : ℕ) : y k ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
    rw [mem_sphere,dist_zero_right,hy]
  obtain ⟨v,hv,s,hs,hyLim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1).isSeqCompact hyMem
  refine ⟨v, by simpa only [mem_sphere,dist_zero_right] using hv, ?_⟩
  apply Polynomial.funext
  intro t
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Lagrange.eval_nodal]
  have hδs : Tendsto (fun k => δ (s k)) atTop (𝓝 0) := hδ₀.comp hs.tendsto_atTop
  have hlLim (i : Fin (n+1)) : Tendsto (fun k => l (s k) i) atTop (𝓝 (lam i)) := by
    have ha : Tendsto (fun _ : ℕ => lam i) atTop (𝓝 (lam i)) := tendsto_const_nhds
    have hb : Tendsto (fun _ : ℕ => (2*(i.val : ℝ))) atTop (𝓝 (2*(i.val : ℝ))) := tendsto_const_nhds
    simpa only [l,mul_zero,add_zero] using ha.add (hb.mul hδs)
  have hmLim (i : Fin n) : Tendsto (fun k => m (s k) i) atTop (𝓝 (mu i)) := by
    have ha : Tendsto (fun _ : ℕ => mu i) atTop (𝓝 (mu i)) := tendsto_const_nhds
    have hb : Tendsto (fun _ : ℕ => (2*(i.val : ℝ)+1)) atTop (𝓝 (2*(i.val : ℝ)+1)) := tendsto_const_nhds
    simpa only [m,mul_zero,add_zero] using ha.add (hb.mul hδs)
  have hyCoordinate (i : Fin (n+1)) : Tendsto (fun k => y (s k) i) atTop (𝓝 (v i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) i).continuousAt.tendsto.comp hyLim
  have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hLeft : Tendsto (fun k => ∑ i, (y (s k) i)^2 *
      ∏ j ∈ Finset.univ.erase i, (t-l (s k) j)) atTop
      (𝓝 (∑ i, (v i)^2 * ∏ j ∈ Finset.univ.erase i, (t-lam j))) := by
    apply tendsto_finset_sum
    intro i _
    exact ((hyCoordinate i).pow 2).mul (tendsto_finset_prod _ fun j _ => ht.sub (hlLim j))
  have hRight : Tendsto (fun k => ∏ i, (t-m (s k) i)) atTop (𝓝 (∏ i, (t-mu i))) :=
    tendsto_finset_prod _ fun i _ => ht.sub (hmLim i)
  have hEq : (fun k => ∑ i, (y (s k) i)^2 * ∏ j ∈ Finset.univ.erase i, (t-l (s k) j)) =
      fun k => ∏ i, (t-m (s k) i) := by
    funext k
    have h := congrArg (Polynomial.eval t) (hp (s k))
    simpa only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Lagrange.eval_nodal] using h
  rw [hEq] at hLeft
  exact tendsto_nhds_unique hLeft hRight

end WeakInterlacing


section SpectralRealization

open VariationalEigenvalues
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem nodal_eq_implies_sorted_eq {n : ℕ} (a b : Fin n → ℝ)
    (ha : Monotone a) (hb : Monotone b)
    (h : Lagrange.nodal Finset.univ a = Lagrange.nodal Finset.univ b) : a = b := by
  induction n with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      have root (x y : Fin (n+1) → ℝ) (heq : Lagrange.nodal Finset.univ x = Lagrange.nodal Finset.univ y) :
          ∃ j, x 0 = y j := by
        have hz : (Lagrange.nodal Finset.univ y).eval (x 0) = 0 := by
          rw [← heq]
          exact Lagrange.eval_nodal_at_node (Finset.mem_univ 0)
        rw [Lagrange.eval_nodal] at hz
        obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hz
        exact ⟨j,sub_eq_zero.mp hj⟩
      obtain ⟨i,hi⟩ := root a b h
      obtain ⟨j,hj⟩ := root b a h.symm
      have hHead : a 0 = b 0 := le_antisymm (by rw [hj]; exact ha (Fin.zero_le _))
        (by rw [hi]; exact hb (Fin.zero_le _))
      have hTailPoly : Lagrange.nodal Finset.univ (a ∘ Fin.succ) =
          Lagrange.nodal Finset.univ (b ∘ Fin.succ) := by
        simp only [Lagrange.nodal_eq,Fin.prod_univ_succ,hHead] at h
        exact mul_left_cancel₀ (X_sub_C_ne_zero _) h
      have hSucc : Monotone (@Fin.succ n) := fun _ _ hlt => Fin.succ_le_succ_iff.mpr hlt
      have hTail := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (ha.comp hSucc) (hb.comp hSucc) hTailPoly
      funext i
      exact Fin.cases hHead (fun j => congrFun hTail j) i

/-- The characteristic polynomial records the complete ordered real spectrum
of a real symmetric operator, with multiplicities. -/
theorem charpoly_ascending_eigenvalues {n : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) : A.charpoly = Lagrange.nodal Finset.univ (ascending_eigenvalue hA hn) := by
  let e := ascending_eigenbasis hA hn
  rw [← LinearMap.charpoly_toMatrix A e.toBasis,
    matrix_in_eigenbasis A e (ascending_eigenvalue hA hn) (ascending_eigenbasis_apply hA hn),
    Matrix.charpoly_diagonal,Lagrange.nodal_eq]

/-- Exact equality of the characteristic polynomial and the ordered spectral
list are equivalent for a nondecreasing target list. -/
theorem charpoly_eq_nodal_iff_ascending {n : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (mu : Fin n → ℝ) (hMu : Monotone mu) :
    A.charpoly = Lagrange.nodal Finset.univ mu ↔ ascending_eigenvalue hA hn = mu := by
  rw [charpoly_ascending_eigenvalues hA hn]
  exact ⟨nodal_eq_implies_sorted_eq _ _ (ascending_eigenvalue_mono hA hn) hMu, fun h => by rw [h]⟩

/-- The explicit normal for a distinct interlacing spectrum gives the actual
compression, with its full characteristic polynomial. -/
theorem strict_interlacing_hyperplane {n : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n+1) (mu : Fin n → ℝ)
    (hLam : StrictMono (ascending_eigenvalue hA hn))
    (hSep : ∀ j, ascending_eigenvalue hA hn j.castSucc < mu j ∧ mu j < ascending_eigenvalue hA hn j.succ) :
    ∃ v : E, ‖v‖ = 1 ∧
      (∀ i, (ascending_eigenbasis hA hn).repr v i = Real.sqrt (cofactor_weight (ascending_eigenvalue hA hn) mu i)) ∧
      (compression A ((ℝ ∙ v)ᗮ)).charpoly = Lagrange.nodal Finset.univ mu := by
  obtain ⟨y,hy,hY,hPoly⟩ := strict_interlacing_normal hLam hSep
  let e := ascending_eigenbasis hA hn
  let v := e.repr.symm y
  have hv : ‖v‖ = 1 := by simp [v,hy]
  refine ⟨v,hv,?_,?_⟩
  · intro i
    change e.repr (e.repr.symm y) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hY i
  · rw [hyperplane_compression_charpoly hn A e _ (ascending_eigenbasis_apply hA hn) v hv]
    simpa only [v,LinearIsometryEquiv.apply_symm_apply,Polynomial.C_pow] using hPoly

/-- Every sorted, weakly interlacing short spectrum is the actual spectrum of
an orthogonal hyperplane compression. -/
theorem weak_interlacing_hyperplane {n : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n+1) (mu : Fin n → ℝ) (hMu : Monotone mu)
    (hSep : ∀ j, ascending_eigenvalue hA hn j.castSucc ≤ mu j ∧ mu j ≤ ascending_eigenvalue hA hn j.succ) :
    ∃ v : E, ‖v‖ = 1 ∧ ∃ hU : finrank ℝ ((ℝ ∙ v)ᗮ) = n,
      ascending_eigenvalue (compression_is_symmetric hA ((ℝ ∙ v)ᗮ)) hU = mu := by
  obtain ⟨y,hy,hPoly⟩ := weak_interlacing_normal (ascending_eigenvalue_mono hA hn) hSep
  let e := ascending_eigenbasis hA hn
  let v := e.repr.symm y
  have hv : ‖v‖ = 1 := by simp [v,hy]
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  letI : Fact (finrank ℝ E = n+1) := ⟨hn⟩
  have hU : finrank ℝ ((ℝ ∙ v)ᗮ) = n := Submodule.finrank_orthogonal_span_singleton hv0
  refine ⟨v,hv,hU,(charpoly_eq_nodal_iff_ascending (compression_is_symmetric hA _) hU mu hMu).mp ?_⟩
  rw [hyperplane_compression_charpoly hn A e _ (ascending_eigenbasis_apply hA hn) v hv]
  simpa only [v,LinearIsometryEquiv.apply_symm_apply,Polynomial.C_pow] using hPoly

end SpectralRealization


section NestedCompression

open VariationalEigenvalues
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A subspace of a subspace is isometric to its actual image in the original
ambient space. -/
def nested_identification (U : Submodule ℝ E) (V : Submodule ℝ U) :
    V ≃ₗᵢ[ℝ] (V.map U.subtype) :=
  { toLinearEquiv := Submodule.equivMapOfInjective U.subtype Subtype.val_injective V
    norm_map' := fun _ => rfl }

private theorem compression_inner (A : E →ₗ[ℝ] E) (U : Submodule ℝ E) (x y : U) :
    ⟪x, compression A U y⟫_ℝ = ⟪(x : E), A y⟫_ℝ :=
  Submodule.inner_orthogonalProjection_eq_of_mem_left x _

/-- Compressing through an intermediate subspace is the same actual map as
compressing to the image of the smaller subspace in the original space. -/
theorem nested_compression (A : E →ₗ[ℝ] E) (U : Submodule ℝ E) (V : Submodule ℝ U) :
    (nested_identification U V).toLinearEquiv.conj (compression (compression A U) V) =
      compression A (V.map U.subtype) := by
  let e := nested_identification U V
  change e.toLinearEquiv.conj (compression (compression A U) V) = _
  ext z : 1
  obtain ⟨z,rfl⟩ := e.surjective z
  rw [LinearEquiv.conj_apply_apply]
  change e (compression (compression A U) V (e.symm (e z))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply ext_inner_left ℝ
  intro w
  obtain ⟨w,rfl⟩ := e.surjective w
  have hInner : ⟪e w, e (compression (compression A U) V z)⟫_ℝ =
      ⟪w, compression (compression A U) V z⟫_ℝ := rfl
  rw [hInner]
  simp only [compression_inner]
  rfl

private theorem nested_compression_charpoly (A : E →ₗ[ℝ] E) (U : Submodule ℝ E) (V : Submodule ℝ U) :
    (compression A (V.map U.subtype)).charpoly = (compression (compression A U) V).charpoly := by
  rw [← nested_compression,LinearEquiv.charpoly_conj]

end NestedCompression

section InterlacingChains

open VariationalEigenvalues
open scoped InnerProductSpace

/-- The coordinate inequalities between an original ordered list and a target
ordered list with an arbitrary dimension gap. -/
def wide_interlaces {n m : ℕ} (hmn : m ≤ n) (lam : Fin n → ℝ) (mu : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, lam (Fin.castLE hmn i) ≤ mu i ∧ mu i ≤ lam ⟨i.val+(n-m),by omega⟩

/-- The intermediate list from the maximum formula for deleting one dimension.
The switch uses zero-based indices. -/
def intermediate_spectrum {n m : ℕ} (hmn : m ≤ n) (lam : Fin (n+1) → ℝ) (mu : Fin m → ℝ)
    (i : Fin n) : ℝ :=
  if h : n-m ≤ i.val then max (lam i.castSucc) (mu ⟨i.val-(n-m),by omega⟩) else lam i.castSucc

/-- The intermediate list is ordered, narrowly interlaces the original list,
and widely interlaces the given target list. -/
theorem intermediate_spectrum_interlaces {n m : ℕ} (hmn : m ≤ n)
    {lam : Fin (n+1) → ℝ} {mu : Fin m → ℝ} (hLam : Monotone lam) (hMu : Monotone mu)
    (hWide : wide_interlaces (hmn.trans (Nat.le_succ n)) lam mu) :
    Monotone (intermediate_spectrum hmn lam mu) ∧
    (∀ i, lam i.castSucc ≤ intermediate_spectrum hmn lam mu i ∧
      intermediate_spectrum hmn lam mu i ≤ lam i.succ) ∧
    wide_interlaces hmn (intermediate_spectrum hmn lam mu) mu := by
  let nu := intermediate_spectrum hmn lam mu
  have hLower (i : Fin n) : lam i.castSucc ≤ nu i := by
    dsimp only [nu,intermediate_spectrum]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  refine ⟨?_,fun i => ⟨hLower i,?_⟩,?_⟩
  · intro i j hij
    have hij' : i.val ≤ j.val := hij
    have hOrig : lam i.castSucc ≤ lam j.castSucc := hLam hij'
    by_cases hi : n-m ≤ i.val
    · have hj := hi.trans hij'
      change intermediate_spectrum hmn lam mu i ≤ intermediate_spectrum hmn lam mu j
      unfold intermediate_spectrum
      rw [dif_pos hi,dif_pos hj]
      exact max_le_max hOrig (hMu (by change i.val-(n-m) ≤ j.val-(n-m); omega))
    · change intermediate_spectrum hmn lam mu i ≤ nu j
      rw [intermediate_spectrum,dif_neg hi]
      exact hOrig.trans (hLower j)
  · have hStep : lam i.castSucc ≤ lam i.succ := hLam Fin.castSucc_lt_succ.le
    dsimp only [nu,intermediate_spectrum]
    split_ifs with hi
    · apply max_le hStep
      let j : Fin m := ⟨i.val-(n-m),by omega⟩
      have hj : (⟨j.val+(n+1-m),by have := j.isLt; omega⟩ : Fin (n+1)) = i.succ := by
        apply Fin.ext
        change (i.val-(n-m))+(n+1-m) = i.val+1
        omega
      have h := (hWide j).2
      rwa [hj] at h
    · exact hStep
  · intro i
    let j := Fin.castLE hmn i
    have hOrig : lam j.castSucc ≤ mu i := (hWide i).1
    refine ⟨?_,?_⟩
    · change nu j ≤ mu i
      dsimp only [nu,intermediate_spectrum]
      split_ifs with hi
      · refine max_le hOrig (hMu ?_)
        change i.val-(n-m) ≤ i.val
        omega
      · exact hOrig
    · let k : Fin n := ⟨i.val+(n-m),by have := i.isLt; omega⟩
      change mu i ≤ nu k
      have hk : n-m ≤ k.val := by dsimp only [k]; omega
      change mu i ≤ intermediate_spectrum hmn lam mu k
      rw [intermediate_spectrum,dif_pos hk]
      have heq : (⟨k.val-(n-m),by have := k.isLt; omega⟩ : Fin m) = i := by
        apply Fin.ext
        change (i.val+(n-m))-(n-m) = i.val
        omega
      rw [heq]
      exact le_max_right _ _

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem full_dimensional_compression {n : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (mu : Fin n → ℝ)
    (h : wide_interlaces le_rfl (ascending_eigenvalue hA hn) mu) :
    ∃ U : Submodule ℝ E, ∃ hU : finrank ℝ U = n,
      ascending_eigenvalue (compression_is_symmetric hA U) hU = mu := by
  have hTop : finrank ℝ (⊤ : Submodule ℝ E) = n := by rw [finrank_top,hn]
  refine ⟨⊤,hTop,?_⟩
  funext i
  have hTarget := h i
  simp only [Nat.sub_self,Nat.add_zero] at hTarget
  have hC := compression_interlacing hA hn ⊤ hTop i
  simp only [Nat.sub_self,Nat.add_zero] at hC
  exact (le_antisymm hC.2 hC.1).trans (le_antisymm hTarget.1 hTarget.2)

private theorem fan_pall_exists (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      {m : ℕ} {A : F →ₗ[ℝ] F} (hA : A.IsSymmetric) (hn : finrank ℝ F = n)
      (mu : Fin m → ℝ), Monotone mu → ∀ (hmn : m ≤ n),
      wide_interlaces hmn (ascending_eigenvalue hA hn) mu →
      ∃ U : Submodule ℝ F, ∃ hU : finrank ℝ U = m,
        ascending_eigenvalue (compression_is_symmetric hA U) hU = mu := by
  induction n with
  | zero =>
      intro F _ _ _ m A hA hn mu _hMu hmn h
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst m
      exact full_dimensional_compression hA hn mu h
  | succ n ih =>
      intro F _ _ _ m A hA hn mu hMu hmn h
      by_cases hm : m = n+1
      · subst m
        exact full_dimensional_compression hA hn mu h
      have hmn' : m ≤ n := by omega
      let lam := ascending_eigenvalue hA hn
      let nu := intermediate_spectrum hmn' lam mu
      have hNu := intermediate_spectrum_interlaces hmn' (ascending_eigenvalue_mono hA hn) hMu h
      obtain ⟨v,_,hU,hSpec⟩ := weak_interlacing_hyperplane hA hn nu hNu.1 hNu.2.1
      let U := (ℝ ∙ v)ᗮ
      have hInd : wide_interlaces hmn' (ascending_eigenvalue (compression_is_symmetric hA U) hU) mu := by
        change wide_interlaces hmn' (ascending_eigenvalue (compression_is_symmetric hA ((ℝ ∙ v)ᗮ)) hU) mu
        rw [hSpec]
        exact hNu.2.2
      obtain ⟨V,hV,hFinal⟩ := ih (compression_is_symmetric hA U) hU mu hMu hmn' hInd
      let W := V.map U.subtype
      have hW : finrank ℝ W = m := (Submodule.finrank_map_subtype_eq U V).trans hV
      refine ⟨W,hW,(charpoly_eq_nodal_iff_ascending (compression_is_symmetric hA W) hW mu hMu).mp ?_⟩
      rw [nested_compression_charpoly A U V]
      exact (charpoly_eq_nodal_iff_ascending (compression_is_symmetric (compression_is_symmetric hA U) V)
        hV mu hMu).mpr hFinal

/-- Fan–Pall inverse compression for real symmetric operators. The actual
compressed spectrum exists exactly under the stated coordinate inequalities. -/
theorem fan_pall_inverse_compression {n m : ℕ} {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hn : finrank ℝ E = n) (mu : Fin m → ℝ) (hMu : Monotone mu) (hmn : m ≤ n) :
    (∃ U : Submodule ℝ E, ∃ hU : finrank ℝ U = m,
      ascending_eigenvalue (compression_is_symmetric hA U) hU = mu) ↔
    wide_interlaces hmn (ascending_eigenvalue hA hn) mu := by
  constructor
  · rintro ⟨U,hU,hSpec⟩ i
    have h := compression_interlacing hA hn U hU i
    dsimp only at h
    rw [hSpec] at h
    exact h
  · exact fan_pall_exists n hA hn mu hMu hmn

end InterlacingChains


end
end MathLibrary.LinearAlgebra.InverseCompressionSpectra
