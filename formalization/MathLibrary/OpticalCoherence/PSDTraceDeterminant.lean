import MathLibrary.OpticalCoherence.PSDDeterminantOrder
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {ι:Type*} [Fintype ι]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem positive_spectrum_sum_card_prod (l:ι→ℝ) (hpos:∀ i,0<l i)
    (hs:∑ i,l i=Fintype.card ι) : (∏ i,l i)≤1 ∧ ((∏ i,l i)=1 ↔ ∀ i,l i=1) := by
  have hl (i:ι):Real.log (l i)≤l i-1:=Real.log_le_sub_one_of_pos (hpos i)
  have hlogprod:Real.log (∏ i,l i)=∑ i,Real.log (l i):=Real.log_prod (fun i _=>(hpos i).ne')
  have hsum:∑ i,Real.log (l i)≤0:=by
    have hh:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>hl i)
    rw [Finset.sum_sub_distrib,hs] at hh
    simpa using hh
  have hp:0<∏ i,l i:=Finset.prod_pos (fun i _=>hpos i)
  have hbound:(∏ i,l i)≤1:=by
    apply (Real.log_le_log_iff hp zero_lt_one).mp
    rwa [hlogprod,Real.log_one]
  refine ⟨hbound,?_⟩
  constructor
  · intro h
    have hz:∑ i,Real.log (l i)=0:=by rw [←hlogprod,h,Real.log_one]
    have hs0:∑ i,(l i-1-Real.log (l i))=0:=by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hs,hz]
      simp
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈Finset.univ)=>sub_nonneg.mpr (hl i))).mp hs0
    intro i
    by_contra hne
    have hh:=Real.log_lt_sub_one_of_pos (hpos i) hne
    linarith [hall i (Finset.mem_univ i)]
  · intro h
    simp [h]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem psd_unit_trace_det (N:Matrix ι ι ℂ) (hN:N.PosSemidef) (ht:N.trace=Fintype.card ι) :
    N.det.re≤1 ∧ (N.det.re=1 ↔ N=1) := by
  classical
  by_cases hz:N.det=0
  · refine ⟨by simp [hz],?_⟩
    constructor
    · intro h
      simp [hz] at h
    · intro he
      rw [he] at hz
      simp at hz
  · have hpd:=psd_nonzero_det_posdef N hN hz
    let l:=hN.isHermitian.eigenvalues
    have hl(i:ι):0<l i:=(hpd.isHermitian.posDef_iff_eigenvalues_pos.mp hpd) i
    have hs:∑ i,l i=Fintype.card ι := by
      have hh:=hN.isHermitian.trace_eq_sum_eigenvalues
      rw [ht] at hh
      change (↑(Fintype.card ι):ℂ)=∑ i,((l i:ℝ):ℂ) at hh
      rw [←Complex.ofReal_sum] at hh
      exact_mod_cast hh.symm
    have hd: N.det.re=∏ i,l i := by rw [psd_det_representation N hN,Complex.ofReal_re]
    have hprod:=positive_spectrum_sum_card_prod l hl hs
    refine ⟨hd ▸ hprod.1,?_⟩
    constructor
    · intro he
      have hall:=hprod.2.mp (hd.symm.trans he)
      have hdiag:Matrix.diagonal (RCLike.ofReal ∘ hN.isHermitian.eigenvalues :ι→ℂ)=1 := by
        ext i j
        by_cases hij:i=j
        · subst j;simp [show hN.isHermitian.eigenvalues i=1 from hall i]
        · simp [hij]
      rw [hN.isHermitian.spectral_theorem,hdiag,map_one]
    · rintro rfl
      simp

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem matrix_det_trace_bound (Q T:Matrix ι ι ℂ) (hQ:Q.PosDef) (hT:T.PosSemidef)
    (ht:(Q⁻¹*T).trace=Fintype.card ι) :
    T.det.re≤Q.det.re ∧ (T.det.re=Q.det.re ↔ T=Q) := by
  classical
  obtain ⟨B,hB⟩:=positive_factor Q hQ.posSemidef
  have hbdet:IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hb
    have hzero: Q.det=0:=by rw [hB,det_mul,hb,zero_mul]
    exact (ne_of_gt hQ.det_pos) hzero
  have hBinv:B*B⁻¹=1:=Matrix.mul_nonsing_inv B hbdet
  have hInvB:B⁻¹*B=1:=Matrix.nonsing_inv_mul B hbdet
  have hBstarInv:Bᴴ*(B⁻¹)ᴴ=1:=by rw [←Matrix.conjTranspose_mul,hInvB,Matrix.conjTranspose_one]
  have hInvBstar:(B⁻¹)ᴴ*Bᴴ=1:=by rw [←Matrix.conjTranspose_mul,hBinv,Matrix.conjTranspose_one]
  let N:=B⁻¹*T*(B⁻¹)ᴴ
  have hN:N.PosSemidef:=hT.mul_mul_conjTranspose_same _
  have hQinv:Q⁻¹=(B⁻¹)ᴴ*B⁻¹:=by
    apply Matrix.inv_eq_right_inv
    rw [hB]
    calc
      _ = B*(Bᴴ*(B⁻¹)ᴴ)*B⁻¹ := by noncomm_ring
      _ = _ := by rw [hBstarInv,mul_one,hBinv]
  have htrace:N.trace=(Q⁻¹*T).trace:=by
    unfold N
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hQinv]
  have htraceN:N.trace=Fintype.card ι:=htrace.trans ht
  have hn:=psd_unit_trace_det N hN htraceN
  have hnormT:B*N*Bᴴ=T:=by
    unfold N
    calc
      _=(B*B⁻¹)*T*((B⁻¹)ᴴ*Bᴴ):=by noncomm_ring
      _=_:=by rw [hBinv,hInvBstar,one_mul,mul_one]
  have hdet:T.det=Q.det*N.det := by
    calc
      _=(B*N*Bᴴ).det:=congrArg Matrix.det hnormT.symm
      _=B.det*N.det*Bᴴ.det:=by rw [Matrix.det_mul,Matrix.det_mul]
      _=Q.det*N.det:=by
        have hqd:Q.det=B.det*Bᴴ.det:=by rw [hB,Matrix.det_mul]
        rw [hqd]
        ring
  have hQim:Q.det.im=0:=(Complex.pos_iff.mp hQ.det_pos).2.symm
  have hQre:0<Q.det.re:=(Complex.pos_iff.mp hQ.det_pos).1
  have hNim:N.det.im=0:=(Complex.nonneg_iff.mp hN.det_nonneg).2.symm
  have hreal:T.det.re=Q.det.re*N.det.re:=by rw [hdet,Complex.mul_re,hQim,hNim,zero_mul,sub_zero]
  refine ⟨by rw [hreal]; simpa using mul_le_mul_of_nonneg_left hn.1 hQre.le,?_⟩
  constructor
  · intro he
    have hh : Q.det.re*N.det.re=Q.det.re*1 := by rw [←hreal,he,mul_one]
    have hN1:=hn.2.mp (mul_left_cancel₀ hQre.ne' hh)
    rw [hN1,mul_one] at hnormT
    exact hnormT.symm.trans hB.symm
  · rintro rfl
    rfl

end MathLibrary.OpticalCoherence
