import MathLibrary.ApproximationTheory.FastCBCCyclicCorrelation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.RCLike.Basic

namespace MathLibrary.ApproximationTheory.FastCBCDFT
open MathLibrary.ApproximationTheory.FastCBCCyclicCorrelation
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCFourierPhase (L a k : ℕ) : ℂ :=
  Complex.exp ((2:ℂ)*(Real.pi:ℂ)*Complex.I*((a:ℂ)*(k:ℂ))/(L:ℂ))

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCFourierNegPhase (L a k : ℕ) : ℂ :=
  Complex.exp (-((2:ℂ)*(Real.pi:ℂ)*Complex.I*((a:ℂ)*(k:ℂ))/(L:ℂ)))

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_character_pos {L : ℕ} [NeZero L] (a k : ℕ) :
    ZMod.stdAddChar ((a:ZMod L)*(k:ZMod L))=lCBCFourierPhase L a k := by
  have h : (a:ZMod L)*(k:ZMod L)=(((a:ℤ)*(k:ℤ):ℤ):ZMod L) := by
    simp only [Int.cast_mul,Int.cast_natCast]
  rw [h,ZMod.stdAddChar_coe]
  unfold lCBCFourierPhase
  simp only [Int.cast_mul,Int.cast_natCast]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_character_neg {L : ℕ} [NeZero L] (a k : ℕ) :
    ZMod.stdAddChar (-((a:ZMod L)*(k:ZMod L)))=lCBCFourierNegPhase L a k := by
  have h : -((a:ZMod L)*(k:ZMod L))=((-(a:ℤ)*(k:ℤ):ℤ):ZMod L) := by
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,neg_mul]
  rw [h,ZMod.stdAddChar_coe]
  unfold lCBCFourierNegPhase
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCDFT {L : ℕ} [NeZero L] (V : ZMod L → ℂ) : ZMod L → ℂ :=
  ZMod.dft V

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCIDFT {L : ℕ} [NeZero L] (W : ZMod L → ℂ) : ZMod L → ℂ :=
  ZMod.dft.symm W

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCDFTArray (L : ℕ) (V : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ a∈Finset.range L,V a*lCBCFourierNegPhase L a k

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCIDFTArray (L : ℕ) (W : ℕ → ℂ) (a : ℕ) : ℂ :=
  (L:ℂ)⁻¹*(∑ k∈Finset.range L,W k*lCBCFourierPhase L k a)

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCZModFin (L : ℕ) [NeZero L] : Fin L ≃ ZMod L where
  toFun a := (a.val:ZMod L)
  invFun x := ⟨x.val,ZMod.val_lt x⟩
  left_inv a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
  right_inv x := ZMod.natCast_zmod_val x

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_dft_array_eq {L : ℕ} [NeZero L] (V : ℕ → ℂ) (k : ℕ) :
    lCBCDFT (fun x : ZMod L=>V x.val) (k:ZMod L)=lCBCDFTArray L V k := by
  unfold lCBCDFT lCBCDFTArray
  rw [ZMod.dft_apply,←Fin.sum_univ_eq_sum_range
      (fun a : ℕ=>V a*lCBCFourierNegPhase L a k) L]
  symm
  apply Fintype.sum_equiv (lCBCZModFin L)
  intro a
  change V a.val*lCBCFourierNegPhase L a.val k=
    ZMod.stdAddChar (-((a.val:ZMod L)*(k:ZMod L))) • V ((a.val:ZMod L).val)
  rw [ZMod.val_natCast_of_lt a.isLt,l_cbc_character_neg,smul_eq_mul,mul_comm]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_idft_array_eq {L : ℕ} [NeZero L] (W : ZMod L → ℂ) (a : ℕ) :
    lCBCIDFT W (a:ZMod L)=lCBCIDFTArray L (fun k : ℕ=>W (k:ZMod L)) a := by
  unfold lCBCIDFT lCBCIDFTArray
  rw [ZMod.invDFT_apply,smul_eq_mul,←Fin.sum_univ_eq_sum_range
    (fun k : ℕ=>W (k:ZMod L)*lCBCFourierPhase L k a) L]
  congr 1
  symm
  apply Fintype.sum_equiv (lCBCZModFin L)
  intro k
  change W (k.val:ZMod L)*lCBCFourierPhase L k.val a=
    ZMod.stdAddChar ((k.val:ZMod L)*(a:ZMod L)) • W (k.val:ZMod L)
  rw [l_cbc_character_pos,smul_eq_mul,mul_comm]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_dft_inversion {L : ℕ} [NeZero L] (V : ZMod L → ℂ) :
    lCBCIDFT (lCBCDFT V)=V :=
  ZMod.dft.symm_apply_apply V

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_dft_array_inversion {L : ℕ} [NeZero L] (V : ℕ → ℂ) (a : ℕ) (ha : a<L) :
    lCBCIDFTArray L (lCBCDFTArray L V) a=V a := by
  have hfun : (fun k : ℕ=>lCBCDFT (fun x : ZMod L=>V x.val) (k:ZMod L))=
      lCBCDFTArray L V := funext (l_cbc_dft_array_eq V)
  rw [←hfun,←l_cbc_idft_array_eq,l_cbc_dft_inversion,ZMod.val_natCast_of_lt ha]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_dft_inversion_expanded {L : ℕ} [NeZero L] (V : ℕ → ℂ) (a : ℕ) (ha : a<L) :
    V a=(L:ℂ)⁻¹*(∑ k∈Finset.range L,
      (∑ j∈Finset.range L,V j*lCBCFourierNegPhase L j k)*lCBCFourierPhase L k a) :=
  (l_cbc_dft_array_inversion V a ha).symm

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCZModCorr {L : ℕ} [NeZero L] (V U : ZMod L → ℂ) (b : ZMod L) : ℂ :=
  ∑ a : ZMod L,V a*U (a+b)

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_corr_real_bridge {L : ℕ} [NeZero L] (V U : ℕ → ℝ) (b : ℕ) :
    Complex.ofReal (lCBCCyclicCorr L V U b)=
      lCBCZModCorr (fun a : ZMod L=>Complex.ofReal (V a.val))
        (fun a : ZMod L=>Complex.ofReal (U a.val)) (b:ZMod L) := by
  unfold lCBCCyclicCorr lCBCZModCorr
  change Complex.ofRealHom (∑ a∈Finset.range L,V a*U ((a+b)%L))=_
  rw [map_sum,←Fin.sum_univ_eq_sum_range
    (fun a : ℕ=>Complex.ofRealHom (V a*U ((a+b)%L))) L]
  apply Fintype.sum_equiv (lCBCZModFin L)
  intro a
  change Complex.ofReal (V a.val*U ((a.val+b)%L))=
    Complex.ofReal (V ((a.val:ZMod L).val))*
      Complex.ofReal (U (((a.val:ZMod L)+(b:ZMod L)).val))
  rw [Complex.ofReal_mul,ZMod.val_natCast_of_lt a.isLt,←Nat.cast_add,ZMod.val_natCast]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_corr_dft {L : ℕ} [NeZero L] (V U : ZMod L → ℂ) (k : ZMod L) :
    lCBCDFT (lCBCZModCorr V U) k=lCBCDFT U k*lCBCDFT V (-k) := by
  unfold lCBCDFT lCBCZModCorr
  simp only [ZMod.dft_apply,smul_eq_mul]
  calc
    _ = ∑ a : ZMod L,∑ b : ZMod L,V a*(ZMod.stdAddChar (-(b*k))*U (a+b)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a : ZMod L,∑ u : ZMod L,
        V a*(ZMod.stdAddChar (a*k)*(ZMod.stdAddChar (-(u*k))*U u)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Fintype.sum_equiv (Equiv.addLeft a)
      intro b
      change V a*(ZMod.stdAddChar (-(b*k))*U (a+b))=
        V a*(ZMod.stdAddChar (a*k)*(ZMod.stdAddChar (-((a+b)*k))*U (a+b)))
      have h : -(b*k)=a*k+-((a+b)*k) := by ring
      rw [h,AddChar.map_add_eq_mul]
      ring
    _ = ∑ a : ZMod L,
        (V a*ZMod.stdAddChar (a*k))*(∑ u : ZMod L,ZMod.stdAddChar (-(u*k))*U u) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = (∑ a : ZMod L,V a*ZMod.stdAddChar (a*k))*
        (∑ u : ZMod L,ZMod.stdAddChar (-(u*k))*U u) := by rw [Finset.sum_mul]
    _ = _ := by
      rw [mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_neg,neg_neg]
      ring

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
def lCBCNegIndex (L : ℕ) (k : ℕ) : ℕ := (-(k:ZMod L)).val

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_neg_index_emod {L : ℕ} [NeZero L] (k : ℕ) :
    (lCBCNegIndex L k:ℤ)=(-(k:ℤ))%(L:ℤ) := by
  unfold lCBCNegIndex
  simpa only [Int.cast_neg,Int.cast_natCast] using (ZMod.val_intCast (n:=L) (-(k:ℤ)))

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_corr_array_dft {L : ℕ} [NeZero L] (V U : ℕ → ℝ) (k : ℕ) :
    lCBCDFTArray L (fun b=>Complex.ofReal (lCBCCyclicCorr L V U b)) k=
      lCBCDFTArray L (fun a=>Complex.ofReal (U a)) k*
        lCBCDFTArray L (fun a=>Complex.ofReal (V a)) (lCBCNegIndex L k) := by
  have hfun : (fun b : ZMod L=>Complex.ofReal (lCBCCyclicCorr L V U b.val))=
      lCBCZModCorr (fun a : ZMod L=>Complex.ofReal (V a.val))
        (fun a : ZMod L=>Complex.ofReal (U a.val)) := by
    funext b
    rw [l_cbc_corr_real_bridge V U b.val,ZMod.natCast_zmod_val]
  rw [←l_cbc_dft_array_eq, hfun,l_cbc_corr_dft]
  calc
    _ = lCBCDFTArray L (fun a=>Complex.ofReal (U a)) k*
        lCBCDFT (fun a : ZMod L=>Complex.ofReal (V a.val)) (-((k:ℕ):ZMod L)) := by
      rw [l_cbc_dft_array_eq (fun a=>Complex.ofReal (U a))]
    _ = _ := by
      rw [←l_cbc_dft_array_eq (fun a=>Complex.ofReal (V a)) (lCBCNegIndex L k)]
      unfold lCBCNegIndex
      rw [ZMod.natCast_zmod_val]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_real_dft_conj {L : ℕ} [NeZero L] (V : ZMod L → ℝ) (k : ZMod L) :
    lCBCDFT (fun a=>Complex.ofReal (V a)) (-k)=
      conj (lCBCDFT (fun a=>Complex.ofReal (V a)) k) := by
  simp only [lCBCDFT,ZMod.dft_apply,smul_eq_mul,map_sum,map_mul,Complex.conj_ofReal,mul_neg,neg_neg]
  apply Finset.sum_congr rfl
  intro a _
  rw [←AddChar.map_neg_eq_conj,neg_neg]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_corr_dft_reconstruction {L : ℕ} [NeZero L] (V U : ZMod L → ℂ) :
    lCBCIDFT (fun k=>lCBCDFT U k*lCBCDFT V (-k))=lCBCZModCorr V U := by
  have h : (fun k=>lCBCDFT U k*lCBCDFT V (-k))=lCBCDFT (lCBCZModCorr V U) :=
    funext (fun k=>(l_cbc_corr_dft V U k).symm)
  rw [h,l_cbc_dft_inversion]

/-- Math Workspace anchor: h-a985df80b1f0e6a6 -/
theorem l_cbc_real_corr_dft_reconstruction {L : ℕ} [NeZero L] (V U : ZMod L → ℝ) :
    lCBCIDFT (fun k=>lCBCDFT (fun a=>Complex.ofReal (U a)) k*
      conj (lCBCDFT (fun a=>Complex.ofReal (V a)) k))=
        lCBCZModCorr (fun a=>Complex.ofReal (V a)) (fun a=>Complex.ofReal (U a)) := by
  simpa only [l_cbc_real_dft_conj] using
    (l_cbc_corr_dft_reconstruction (fun a=>Complex.ofReal (V a)) (fun a=>Complex.ofReal (U a)))

end
end MathLibrary.ApproximationTheory.FastCBCDFT
