import MathLibrary.ApproximationTheory.FastCBCDFT

namespace MathLibrary.ApproximationTheory.FastCBCConvolutionFold
open MathLibrary.ApproximationTheory.FastCBCCyclicCorrelation
open MathLibrary.ApproximationTheory.FastCBCDFT
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCZModConv {L : ℕ} [NeZero L] (A B : ZMod L → ℂ) (b : ZMod L) : ℂ :=
  ∑ a : ZMod L,A a*B (b-a)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_corr_reverse_conv {L : ℕ} [NeZero L] (V U : ZMod L → ℂ) (b : ZMod L) :
    lCBCZModCorr V U b=lCBCZModConv (fun a=>V (-a)) U b := by
  unfold lCBCZModCorr lCBCZModConv
  apply Fintype.sum_equiv (Equiv.neg (ZMod L))
  intro a
  change V a*U (a+b)=V (-(-a))*U (b-(-a))
  rw [neg_neg,sub_neg_eq_add,add_comm b a]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_conv_reverse_corr {L : ℕ} [NeZero L] (A B : ZMod L → ℂ) :
    lCBCZModConv A B=lCBCZModCorr (fun a=>A (-a)) B := by
  funext b
  have h := l_cbc_corr_reverse_conv (fun a=>A (-a)) B b
  simpa only [neg_neg] using h.symm

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_conv_dft {L : ℕ} [NeZero L] (A B : ZMod L → ℂ) (k : ZMod L) :
    lCBCDFT (lCBCZModConv A B) k=lCBCDFT A k*lCBCDFT B k := by
  rw [l_cbc_conv_reverse_corr,l_cbc_corr_dft]
  unfold lCBCDFT
  rw [ZMod.dft_comp_neg]
  simp only [neg_neg,mul_comm]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_conv_dft_reconstruction {L : ℕ} [NeZero L] (A B : ZMod L → ℂ) :
    lCBCIDFT (fun k=>lCBCDFT A k*lCBCDFT B k)=lCBCZModConv A B := by
  have h : (fun k=>lCBCDFT A k*lCBCDFT B k)=lCBCDFT (lCBCZModConv A B) :=
    funext (fun k=>(l_cbc_conv_dft A B k).symm)
  rw [h,l_cbc_dft_inversion]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_conv_zmod_pairs {L : ℕ} [NeZero L] (A B : ZMod L → ℂ) (b : ZMod L) :
    lCBCZModConv A B b=
      ∑ a : ZMod L,∑ c : ZMod L,if a+c=b then A a*B c else 0 := by
  unfold lCBCZModConv
  apply Finset.sum_congr rfl
  intro a _
  symm
  rw [Finset.sum_eq_single (b-a)]
  · simp [show a+(b-a)=b by abel]
  · intro c _ hne
    rw [if_neg]
    intro h
    apply hne
    calc
      c = (a+c)-a := by abel
      _ = b-a := by rw [h]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCCircPairs (L : ℕ) (A B : ℕ → ℂ) (b : ℕ) : ℂ :=
  ∑ a∈Finset.range L,∑ c∈Finset.range L,
    if (a+c)%L=b%L then A a*B c else 0

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_conv_pair_bridge {L : ℕ} [NeZero L] (A B : ℕ → ℂ) (b : ℕ) :
    lCBCZModConv (fun a : ZMod L=>A a.val) (fun c : ZMod L=>B c.val) (b:ZMod L)=
      lCBCCircPairs L A B b := by
  rw [l_cbc_conv_zmod_pairs]
  unfold lCBCCircPairs
  rw [←Fin.sum_univ_eq_sum_range (fun a : ℕ=>∑ c∈Finset.range L,
    if (a+c)%L=b%L then A a*B c else 0) L]
  symm
  apply Fintype.sum_equiv (lCBCZModFin L)
  intro a
  change (∑ c∈Finset.range L,if (a.val+c)%L=b%L then A a.val*B c else 0)=
    ∑ c : ZMod L,if (a.val:ZMod L)+c=(b:ZMod L) then A ((a.val:ZMod L).val)*B c.val else 0
  rw [ZMod.val_natCast_of_lt a.isLt,←Fin.sum_univ_eq_sum_range
    (fun c : ℕ=>if (a.val+c)%L=b%L then A a.val*B c else 0) L]
  apply Fintype.sum_equiv (lCBCZModFin L)
  intro c
  change (if (a.val+c.val)%L=b%L then A a.val*B c.val else 0)=
    (if (a.val:ZMod L)+(c.val:ZMod L)=(b:ZMod L) then A a.val*B ((c.val:ZMod L).val) else 0)
  rw [ZMod.val_natCast_of_lt c.isLt,←Nat.cast_add]
  have h : ((a.val+c.val:ℕ):ZMod L)=(b:ZMod L) ↔ (a.val+c.val)%L=b%L := by
    rw [←(ZMod.val_injective L).eq_iff,ZMod.val_natCast,ZMod.val_natCast]
  simp only [h]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCLinearConv (L : ℕ) (A B : ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ a∈Finset.range L,∑ c∈Finset.range L,
    if a+c=t then A a*B c else 0

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fold_mod_condition {L a c b : ℕ}
    (ha : a<L) (hc : c<L) (hb : b<L) :
    (a+c)%L=b ↔ a+c=b ∨ a+c=b+L := by
  by_cases h : a+c<L
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hge : L≤a+c := by omega
    have hsub : a+c-L<L := by omega
    rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hsub]
    omega

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_linear_fold {L : ℕ} (A B : ℕ → ℂ) (b : ℕ) (hb : b<L) :
    lCBCCircPairs L A B b=lCBCLinearConv L A B b+lCBCLinearConv L A B (b+L) := by
  unfold lCBCCircPairs lCBCLinearConv
  rw [Nat.mod_eq_of_lt hb,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have hm := l_cbc_fold_mod_condition (Finset.mem_range.mp ha) (Finset.mem_range.mp hc) hb
  by_cases h1 : a+c=b
  · have h2 : a+c≠b+L := by omega
    simp only [if_pos (hm.mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
  · by_cases h2 : a+c=b+L
    · simp only [if_pos (hm.mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
    · have h3 : (a+c)%L≠b := fun hh => (hm.mp hh).elim h1 h2
      simp only [if_neg h3, if_neg h1, if_neg h2, add_zero]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_linear_support {L : ℕ} (A B : ℕ → ℂ) (t : ℕ) (ht : 2*L-1≤t) :
    lCBCLinearConv L A B t=0 := by
  unfold lCBCLinearConv
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro c hc
  have ha' := Finset.mem_range.mp ha
  have hc' := Finset.mem_range.mp hc
  have hne : a+c≠t := by omega
  rw [if_neg hne]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCZeroPad (L : ℕ) (A : ℕ → ℂ) (a : ℕ) : ℂ :=
  if a<L then A a else 0

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_pad_circ_restrict {L M : ℕ} (hLM : L≤M) (A B : ℕ → ℂ) (b : ℕ) :
    lCBCCircPairs M (lCBCZeroPad L A) (lCBCZeroPad L B) b=
      ∑ a∈Finset.range L,∑ c∈Finset.range L,
        if (a+c)%M=b%M then A a*B c else 0 := by
  unfold lCBCCircPairs
  calc
    _ = ∑ a∈Finset.range L,∑ c∈Finset.range M,
          if (a+c)%M=b%M then lCBCZeroPad L A a*lCBCZeroPad L B c else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hLM)
      intro a _ ha
      have ha' : ¬a<L := fun h=>ha (Finset.mem_range.mpr h)
      simp [lCBCZeroPad,ha']
    _ = ∑ a∈Finset.range L,∑ c∈Finset.range L,
          if (a+c)%M=b%M then lCBCZeroPad L A a*lCBCZeroPad L B c else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      apply Finset.sum_subset (Finset.range_mono hLM)
      intro c _ hc
      have hc' : ¬c<L := fun h=>hc (Finset.mem_range.mpr h)
      simp [lCBCZeroPad,hc']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro c hc
      simp [lCBCZeroPad,Finset.mem_range.mp ha,Finset.mem_range.mp hc]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_padded_no_wrap {L M : ℕ} (hL : 0<L) (hM : 2*L-1≤M)
    (A B : ℕ → ℂ) (t : ℕ) (ht : t<M) :
    lCBCCircPairs M (lCBCZeroPad L A) (lCBCZeroPad L B) t=lCBCLinearConv L A B t := by
  have hLM : L≤M := by omega
  rw [l_cbc_pad_circ_restrict hLM]
  unfold lCBCLinearConv
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  have ha' := Finset.mem_range.mp ha
  have hc' := Finset.mem_range.mp hc
  have hab : a+c<M := by omega
  rw [Nat.mod_eq_of_lt hab,Nat.mod_eq_of_lt ht]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCFoldPadded (L M : ℕ) (W : ℕ → ℂ) (b : ℕ) : ℂ :=
  W b+(if b+L<M then W (b+L) else 0)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_fold_padded_conv {L M : ℕ} (hL : 0<L) (hM : 2*L-1≤M)
    (A B : ℕ → ℂ) (b : ℕ) (hb : b<L) :
    lCBCCircPairs L A B b=
      lCBCFoldPadded L M (lCBCCircPairs M (lCBCZeroPad L A) (lCBCZeroPad L B)) b := by
  rw [l_cbc_linear_fold A B b hb]
  unfold lCBCFoldPadded
  have hbM : b<M := by omega
  rw [l_cbc_padded_no_wrap hL hM A B b hbM]
  by_cases h : b+L<M
  · rw [if_pos h,l_cbc_padded_no_wrap hL hM A B (b+L) h]
  · rw [if_neg h,l_cbc_linear_support A B (b+L) (by omega)]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
def lCBCReverseArray (L : ℕ) (V : ℕ → ℂ) (a : ℕ) : ℂ :=
  V (lCBCNegIndex L a)

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_real_corr_as_conv_pairs {L : ℕ} [NeZero L] (V U : ℕ → ℝ) (b : ℕ) :
    Complex.ofReal (lCBCCyclicCorr L V U b)=
      lCBCCircPairs L (lCBCReverseArray L (fun a=>Complex.ofReal (V a)))
        (fun a=>Complex.ofReal (U a)) b := by
  rw [l_cbc_corr_real_bridge,l_cbc_corr_reverse_conv]
  rw [←l_cbc_conv_pair_bridge]
  have hfun : (fun a : ZMod L=>Complex.ofReal (V (-a).val))=
      (fun a : ZMod L=>lCBCReverseArray L (fun j=>Complex.ofReal (V j)) a.val) := by
    funext a
    unfold lCBCReverseArray lCBCNegIndex
    rw [ZMod.natCast_zmod_val]
  rw [hfun]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_padded_conv_from_dft {L M : ℕ} [NeZero M] (A B : ℕ → ℂ) (b : ℕ) :
    lCBCCircPairs M (lCBCZeroPad L A) (lCBCZeroPad L B) b=
      lCBCIDFTArray M (fun k=>
        lCBCDFTArray M (lCBCZeroPad L A) k*lCBCDFTArray M (lCBCZeroPad L B) k) b := by
  rw [←l_cbc_conv_pair_bridge,←l_cbc_conv_dft_reconstruction]
  rw [l_cbc_idft_array_eq]
  have hfun : (fun k : ℕ=>
      lCBCDFT (fun a : ZMod M=>lCBCZeroPad L A a.val) (k:ZMod M)*
      lCBCDFT (fun a : ZMod M=>lCBCZeroPad L B a.val) (k:ZMod M))=
      (fun k : ℕ=>lCBCDFTArray M (lCBCZeroPad L A) k*lCBCDFTArray M (lCBCZeroPad L B) k) := by
    funext k
    rw [l_cbc_dft_array_eq,l_cbc_dft_array_eq]
  rw [hfun]

/-- Math Workspace anchor: h-cf3b2cb4ae978e29 -/
theorem l_cbc_real_corr_folded_dft {L M : ℕ} [NeZero L] [NeZero M] (hM : 2*L-1≤M)
    (V U : ℕ → ℝ) (b : ℕ) (hb : b<L) :
    Complex.ofReal (lCBCCyclicCorr L V U b)=
      lCBCFoldPadded L M (lCBCIDFTArray M (fun k=>
        lCBCDFTArray M (lCBCZeroPad L (lCBCReverseArray L (fun a=>Complex.ofReal (V a)))) k*
        lCBCDFTArray M (lCBCZeroPad L (fun a=>Complex.ofReal (U a))) k)) b := by
  rw [l_cbc_real_corr_as_conv_pairs,
    l_cbc_fold_padded_conv (NeZero.pos L) hM _ _ b hb]
  have hfun : lCBCCircPairs M
      (lCBCZeroPad L (lCBCReverseArray L (fun a=>Complex.ofReal (V a))))
      (lCBCZeroPad L (fun a=>Complex.ofReal (U a)))=
      lCBCIDFTArray M (fun k=>
        lCBCDFTArray M (lCBCZeroPad L (lCBCReverseArray L (fun a=>Complex.ofReal (V a)))) k*
        lCBCDFTArray M (lCBCZeroPad L (fun a=>Complex.ofReal (U a))) k) :=
    funext (l_cbc_padded_conv_from_dft _ _)
  rw [hfun]

end
end MathLibrary.ApproximationTheory.FastCBCConvolutionFold
