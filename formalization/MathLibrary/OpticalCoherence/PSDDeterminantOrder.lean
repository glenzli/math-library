import MathLibrary.OpticalCoherence.GramBlockCompletion
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem positive_definite_principal (A : Matrix ι ι ℂ) (h:A.PosDef) (f:κ→ι)
    (hf:Function.Injective f) : (A.submatrix f f).PosDef := by
  refine ⟨h.isHermitian.submatrix _,fun x hx=>?_⟩
  have hne : x.mapDomain f ≠ 0 := by
    intro hz
    apply hx
    apply Finsupp.mapDomain_injective hf
    simpa using hz
  simpa [Finsupp.sum_mapDomain_index,add_mul,mul_add] using h.2 hne

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem psd_nonzero_det_posdef (A:Matrix ι ι ℂ) (h:A.PosSemidef) (hd:A.det≠0) :
    A.PosDef := by
  classical
  rw [h.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hi : 0≤h.isHermitian.eigenvalues i := h.eigenvalues_nonneg i
  by_contra hn
  have he : h.isHermitian.eigenvalues i=0 := le_antisymm (le_of_not_gt hn) hi
  apply hd
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he];simp)

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem psd_det_representation (A:Matrix ι ι ℂ) (h:A.PosSemidef) :
    A.det=(((∏ i, h.isHermitian.eigenvalues i):ℝ):ℂ) := by
  classical
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  push_cast
  rfl

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem psd_one_minus_eigenvalue_bound (N:Matrix ι ι ℂ) (hN:N.PosSemidef)
    (hsub:(1-N).PosSemidef) (i:ι) : hN.isHermitian.eigenvalues i≤1 := by
  classical
  let U := (hN.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hu : Uᴴ * U=1 := by
    exact Unitary.coe_star_mul_self hN.isHermitian.eigenvectorUnitary
  have hdiag : Uᴴ*N*U=Matrix.diagonal (fun i=>(hN.isHermitian.eigenvalues i:ℂ)) := by
    have h := hN.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [U,Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose,Function.comp_apply] using h
  have hp := hsub.conjTranspose_mul_mul_same U
  have he : Uᴴ*(1-N)*U =
      Matrix.diagonal (fun i=>(1-hN.isHermitian.eigenvalues i:ℂ)) := by
    rw [mul_sub,sub_mul,mul_one,hu,hdiag]
    ext j k
    by_cases h : j=k
    · subst k;simp
    · simp [h]
  rw [he,Matrix.posSemidef_diagonal_iff] at hp
  have hi:=hp i
  rw [Complex.nonneg_iff] at hi
  exact sub_nonneg.mp (by simpa [Complex.sub_re] using hi.1)

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem psd_one_det_bound (N:Matrix ι ι ℂ) (hN:N.PosSemidef) (hsub:(1-N).PosSemidef) :
    N.det.re≤1 ∧ (N.det.re=1 ↔ N=1) := by
  classical
  let l:=hN.isHermitian.eigenvalues
  have h0 (i:ι) : 0≤l i := hN.eigenvalues_nonneg i
  have h1 (i:ι) : l i≤1 := psd_one_minus_eigenvalue_bound N hN hsub i
  have hdet : N.det.re=∏ i,l i := by rw [psd_det_representation N hN,Complex.ofReal_re]
  refine ⟨by rw [hdet];exact Finset.prod_le_one (fun i _=>h0 i) (fun i _=>h1 i),?_⟩
  constructor
  · intro h
    have hprod : ∏ i,l i=1 := by rwa [hdet] at h
    have hl : ∀ i,l i=1 := by
      intro i
      by_contra hi
      have hlt : l i<1 := lt_of_le_of_ne (h1 i) hi
      have hp : (∏ j∈Finset.univ.erase i,l j)≤1 :=
        Finset.prod_le_one (fun j _=>h0 j) (fun j _=>h1 j)
      have he : l i * (∏ j∈Finset.univ.erase i,l j)=1 := by
        rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i),hprod]
      have hle : l i*(∏ j∈Finset.univ.erase i,l j)≤l i := by
        simpa using mul_le_mul_of_nonneg_left hp (h0 i)
      linarith
    have hh : Matrix.diagonal (RCLike.ofReal ∘ hN.isHermitian.eigenvalues : ι→ℂ)=1 := by
      ext i j
      by_cases hij:i=j
      · subst j
        simp [show hN.isHermitian.eigenvalues i=1 from hl i]
      · simp [hij]
    rw [hN.isHermitian.spectral_theorem,hh,map_one]
  · rintro rfl
    simp

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem matrix_psd_det_order (Q T:Matrix ι ι ℂ) (hQ:Q.PosDef) (hT:T.PosSemidef)
    (hsub:(Q-T).PosSemidef) :
    T.det.re≤Q.det.re ∧ (T.det.re=Q.det.re ↔ T=Q) := by
  classical
  obtain ⟨B,hB⟩ := positive_factor Q hQ.posSemidef
  have hBdet : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hb
    have hd : Q.det=0 := by rw [hB,det_mul,hb,zero_mul]
    exact (ne_of_gt hQ.det_pos) hd
  have hBinv : B*B⁻¹=1 := Matrix.mul_nonsing_inv B hBdet
  have hInvB : B⁻¹*B=1 := Matrix.nonsing_inv_mul B hBdet
  have hBstarInv : Bᴴ*(B⁻¹)ᴴ=1 := by rw [←Matrix.conjTranspose_mul,hInvB,Matrix.conjTranspose_one]
  have hInvBstar : (B⁻¹)ᴴ*Bᴴ=1 := by rw [←Matrix.conjTranspose_mul,hBinv,Matrix.conjTranspose_one]
  let N := B⁻¹*T*(B⁻¹)ᴴ
  have hN : N.PosSemidef := hT.mul_mul_conjTranspose_same _
  have hnormQ : B⁻¹*Q*(B⁻¹)ᴴ=1 := by
    rw [hB]
    calc
      _ = (B⁻¹*B)*(Bᴴ*(B⁻¹)ᴴ) := by noncomm_ring
      _ = _ := by rw [hInvB,hBstarInv,one_mul]
  have hnormSub : 1-N=B⁻¹*(Q-T)*(B⁻¹)ᴴ := by
    unfold N
    rw [mul_sub,sub_mul,hnormQ]
  have hnsub : (1-N).PosSemidef := hnormSub ▸ hsub.mul_mul_conjTranspose_same B⁻¹
  have hnormT : B*N*Bᴴ=T := by
    unfold N
    calc
      _ = (B*B⁻¹)*T*((B⁻¹)ᴴ*Bᴴ) := by noncomm_ring
      _ = _ := by rw [hBinv,hInvBstar,one_mul,mul_one]
  have hdet : T.det=Q.det*N.det := by
    calc
      T.det=(B*N*Bᴴ).det:=congrArg Matrix.det hnormT.symm
      _=B.det*N.det*Bᴴ.det:=by rw [Matrix.det_mul,Matrix.det_mul]
      _=Q.det*N.det:=by
        have hQdet : Q.det=B.det*Bᴴ.det := by rw [hB,Matrix.det_mul]
        rw [hQdet]
        ring
  have hQim : Q.det.im=0 := (Complex.pos_iff.mp hQ.det_pos).2.symm
  have hQre : 0<Q.det.re := (Complex.pos_iff.mp hQ.det_pos).1
  have hNim : N.det.im=0 := (Complex.nonneg_iff.mp hN.det_nonneg).2.symm
  have hreal : T.det.re=Q.det.re*N.det.re := by rw [hdet,Complex.mul_re,hQim,hNim,zero_mul,sub_zero]
  have hBound := psd_one_det_bound N hN hnsub
  refine ⟨by rw [hreal]; simpa using mul_le_mul_of_nonneg_left hBound.1 hQre.le,?_⟩
  constructor
  · intro ht
    have he : N.det.re=1 := by
      have he0 : Q.det.re*N.det.re=Q.det.re*1 := by rw [←hreal,ht,mul_one]
      exact mul_left_cancel₀ hQre.ne' he0
    have hN1 := hBound.2.mp he
    rw [hN1,mul_one] at hnormT
    exact hnormT.symm.trans hB.symm
  · rintro rfl
    rfl

omit [Fintype κ] in
/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem positive_definite_quadratic_zero_matrix (P:Matrix ι ι ℂ) (B:Matrix ι κ ℂ)
    (hP:P.PosDef) (h:Bᴴ*P*B=0) : B=0 := by
  classical
  ext i j
  let c := B.col j
  have hq := congrFun (congrFun h j) j
  have hc : star c ⬝ᵥ (P*ᵥ c)=0 := by
    change star (B.col j) ⬝ᵥ P *ᵥ B.col j=0
    rw [dotProduct_mulVec]
    simpa [Matrix.mul_apply,Matrix.vecMul,Matrix.col,Matrix.conjTranspose_apply,dotProduct,Pi.star_apply] using hq
  have hcz : c=0 := by
    by_contra hn
    exact (ne_of_gt (hP.dotProduct_mulVec_pos hn)) hc
  exact congrFun hcz i

end MathLibrary.OpticalCoherence
