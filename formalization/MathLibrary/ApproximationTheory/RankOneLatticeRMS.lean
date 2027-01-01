import MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
import MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lemmas

namespace MathLibrary.ApproximationTheory.RankOneLatticeRMS
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_coordinate_weight_le {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,0 ≤ s i)
    (k : lFrequency d) (i : Fin d) : lFactor (s i) (k i) ≤ lWeight s k := by
  unfold lWeight
  calc
    lFactor (s i) (k i) = ∏ j ∈ ({i} : Finset (Fin d)),lFactor (s j) (k j) := by
      rw [Finset.prod_singleton]
    _ ≤ ∏ j : Fin d,lFactor (s j) (k j) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        (fun j _ => l_factor_nonneg (s j) (k j)) (fun j _ _ => l_factor_ge_one (hs j) (k j))

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_weight_sublevel_finite {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,0 < s i) (B : ℝ) :
    {k : lFrequency d | lWeight s k ≤ B}.Finite := by
  by_cases hb : B < 1
  · have he : {k : lFrequency d | lWeight s k ≤ B} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      change lWeight s k ≤ B at hk
      exact (not_lt_of_ge ((l_weight_ge_one (fun i => (hs i).le) k).trans hk)) hb
    rw [he]
    exact Set.finite_empty
  · have hB : 0 ≤ B := by linarith
    choose m hm using (fun i : Fin d => exists_int_ge (B^((2*s i)⁻¹)))
    have HF : {k : lFrequency d | ∀ i, k i∈Set.Icc (-(m i)) (m i)}.Finite :=
      Set.Finite.pi' (fun i => Set.finite_Icc (-(m i)) (m i))
    apply HF.subset
    intro k hk i
    change lWeight s k≤B at hk
    have hfac := (l_coordinate_weight_le (fun i => (hs i).le) k i).trans hk
    have hexp : 0 < 2*s i := by linarith [hs i]
    have hpow : |(k i : ℝ)|^(2*s i) ≤ B := by
      apply le_trans (Real.rpow_le_rpow (abs_nonneg _) (le_max_right 1 _) hexp.le)
      exact hfac
    have hbound : |(k i : ℝ)| ≤ (m i : ℝ) :=
      ((Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hB hexp).mpr hpow).trans (hm i)
    rw [abs_le] at hbound
    exact ⟨by exact_mod_cast hbound.1,by exact_mod_cast hbound.2⟩

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_dual_weight_minimum {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,0 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) :
    ∃ k∈lDualNonzero N z, ∀ j∈lDualNonzero N z,lWeight s k≤lWeight s j := by
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨k0,hk0⟩ : (lDualNonzero N z).Nonempty := ⟨_,l_det_axis_mem hN z i⟩
  let S := (lDualNonzero N z) ∩ {k | lWeight s k≤lWeight s k0}
  have hfin : S.Finite := (l_weight_sublevel_finite hs (lWeight s k0)).inter_of_right _
  have hne : S.Nonempty := ⟨k0,hk0,show lWeight s k0≤lWeight s k0 from le_rfl⟩
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image (lWeight s) hfin hne
  refine ⟨k,hk.1,?_⟩
  intro j hj
  by_cases hj0 : lWeight s j≤lWeight s k0
  · exact hmin j ⟨hj,hj0⟩
  · exact hk.2.trans (le_of_not_ge hj0)

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_dual_inv_maximum {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,0 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) :
    ∃ k∈lDualNonzero N z, ∀ j∈lDualNonzero N z,(lWeight s j)⁻¹≤(lWeight s k)⁻¹ := by
  obtain ⟨k,hk,hmin⟩ := l_dual_weight_minimum hd hs hN z
  exact ⟨k,hk,fun j hj => inv_anti₀ (l_weight_pos s k) (hmin j hj)⟩

/-- Math Workspace anchor: h-06bc71759c3539be -/
def lShiftRisk {d : ℕ} (N : ℕ) (z : lFrequency d) (f : C(lTorus d,ℂ)) : ℝ :=
  ∫ θ : lTorus d, ‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖^2 ∂lMeasure d

/-- Math Workspace anchor: h-06bc71759c3539be -/
def lRMSErrors {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) : Set ℝ :=
  {r | ∃ f : C(lTorus d,ℂ), Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2) ∧
    lNormSq s (mFourierCoeff f)≤1 ∧ r=Real.sqrt (lShiftRisk N z f)}

/-- Math Workspace anchor: h-06bc71759c3539be -/
def lRMSRealErrors {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) : Set ℝ :=
  {r | ∃ f : C(lTorus d,ℂ), (∀ x,(f x).im=0) ∧
    Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2) ∧
    lNormSq s (mFourierCoeff f)≤1 ∧ r=Real.sqrt (lShiftRisk N z f)}

/-- Math Workspace anchor: h-06bc71759c3539be -/
def lERms {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) : ℝ := sSup (lRMSErrors s N z)

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_shift_risk_upper {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2))
    {M : ℝ} (hM : 0 ≤ M) (hmax : ∀ k∈lDualNonzero N z,(lWeight s k)⁻¹≤M) :
    lShiftRisk N z f≤M*lNormSq s (mFourierCoeff f) := by
  unfold lShiftRisk lNormSq
  rw [l_shift_mse hs hN z f hc,tsum_subtype (lDualNonzero N z) (fun k => ‖mFourierCoeff f k‖^2),←tsum_mul_left]
  let c := mFourierCoeff f
  have hsq : Summable (fun k => ‖c k‖^2) := l_unweighted_square (fun i => (show (0 : ℝ) ≤ s i by linarith [hs i])) hc
  have hmask : Summable ((lDualNonzero N z).indicator (fun k => ‖c k‖^2)) := by
    apply hsq.of_nonneg_of_le
    · intro k; by_cases hk : k∈lDualNonzero N z <;> simp [Set.indicator,hk]
    · intro k; by_cases hk : k∈lDualNonzero N z <;> simp [Set.indicator,hk]
  apply hmask.tsum_le_tsum _ (hc.mul_left M)
  intro k
  by_cases hk : k∈lDualNonzero N z
  · rw [Set.indicator_of_mem hk]
    have H := mul_le_mul_of_nonneg_right (hmax k hk) (mul_nonneg (l_weight_pos s k).le (sq_nonneg ‖c k‖))
    rw [←mul_assoc,inv_mul_cancel₀ (l_weight_pos s k).ne',one_mul] at H
    exact H
  · rw [Set.indicator_of_notMem hk]
    exact mul_nonneg hM (mul_nonneg (l_weight_pos s k).le (sq_nonneg _))

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_no_opposite_eq {d : ℕ} {k : lFrequency d} (hk : k≠0) : k≠-k := by
  intro H
  apply hk
  funext i
  have he := congrFun H i
  change k i=-(k i) at he
  change k i=0
  omega

/-- Math Workspace anchor: h-06bc71759c3539be -/
def lRmsPairCoeff {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) (j : lFrequency d) : ℂ :=
  if j=k ∨ j=-k then (((Real.sqrt (2*lWeight s k))⁻¹ : ℝ) : ℂ) else 0

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_pair_amplitude_sq {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) :
    ‖(((Real.sqrt (2*lWeight s k))⁻¹ : ℝ) : ℂ)‖^2=(2*lWeight s k)⁻¹ := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity [l_weight_pos s k])]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_pair_coeff_moments {d : ℕ} (s : Fin d → ℝ) {k : lFrequency d} (hk : k≠0) :
    HasSum (fun j => lWeight s j*‖lRmsPairCoeff s k j‖^2) 1 ∧
    HasSum (fun j => ‖lRmsPairCoeff s k j‖^2) (lWeight s k)⁻¹ := by
  have hne := l_no_opposite_eq hk
  have hneg : -k≠k := Ne.symm hne
  let A := (2*lWeight s k)⁻¹
  have hA : lWeight s k*A=(1/2:ℝ) := by
    dsimp [A]
    field_simp [(l_weight_pos s k).ne']
  have h2A : A+A=(lWeight s k)⁻¹ := by
    dsimp [A]
    field_simp [(l_weight_pos s k).ne']
    norm_num
  constructor
  · have H := (hasSum_ite_eq k (1/2:ℝ)).add (hasSum_ite_eq (-k) (1/2:ℝ))
    rw [show (1/2:ℝ)+1/2=1 by norm_num] at H
    apply H.congr_fun
    intro j
    by_cases hj : j=k
    · subst j
      rw [lRmsPairCoeff,if_pos (Or.inl rfl),l_pair_amplitude_sq,if_pos rfl,if_neg hne,add_zero]
      exact hA
    · by_cases hn : j=-k
      · subst j
        rw [lRmsPairCoeff,if_pos (Or.inr rfl),l_pair_amplitude_sq,l_weight_even s k,if_neg hneg,if_pos rfl,zero_add]
        exact hA
      · simp [lRmsPairCoeff,hj,hn]
  · have H := (hasSum_ite_eq k A).add (hasSum_ite_eq (-k) A)
    rw [h2A] at H
    apply H.congr_fun
    intro j
    by_cases hj : j=k
    · subst j
      rw [lRmsPairCoeff,if_pos (Or.inl rfl),l_pair_amplitude_sq,if_pos rfl,if_neg hne,add_zero]
    · by_cases hn : j=-k
      · subst j
        rw [lRmsPairCoeff,if_pos (Or.inr rfl),l_pair_amplitude_sq,if_neg hneg,if_pos rfl,zero_add]
      · simp [lRmsPairCoeff,hj,hn]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_pair_coeff_symm {d : ℕ} (s : Fin d → ℝ) (k j : lFrequency d) :
    lRmsPairCoeff s k (-j)=conj (lRmsPairCoeff s k j) := by
  by_cases hj : j=k ∨ j=-k
  · have hn : -j=k ∨ -j=-k := by
      rcases hj with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg k)
    rw [lRmsPairCoeff,if_pos hn,lRmsPairCoeff,if_pos hj,Complex.conj_ofReal]
  · have hn : ¬(-j=k ∨ -j=-k) := by
      rintro (h|h)
      · exact hj (Or.inr (by simpa only [neg_neg] using congrArg Neg.neg h))
      · exact hj (Or.inl (neg_injective h))
    rw [lRmsPairCoeff,if_neg hn,lRmsPairCoeff,if_neg hj,map_zero]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_pair_mask {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (k : ↥(lDualNonzero N z)) :
    lShiftCoeff N z (lRmsPairCoeff s k.val)=lRmsPairCoeff s k.val := by
  funext j
  by_cases hj : j=k.val ∨ j=-k.val
  · have hm : j∈lDualNonzero N z := by
      rcases hj with h|h
      · simpa only [h] using k.property
      · rw [h,l_det_dual_nonzero_neg]
        exact k.property
    simp [lShiftCoeff,hm]
  · simp [lShiftCoeff,lRmsPairCoeff,hj]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_rms_real_witness {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (k : ↥(lDualNonzero N z)) :
    Real.sqrt ((lWeight s k.val)⁻¹)∈lRMSRealErrors s N z := by
  let c := lRmsPairCoeff s k.val
  obtain ⟨hw,hu⟩ := l_pair_coeff_moments s k.property.2
  have hcoeff : mFourierCoeff (lSeries c)=c := funext (l_series_fourier hs hw.summable)
  refine ⟨lSeries c,l_real_series_of_symm (l_absolute_coeff hs hw.summable).1 (l_pair_coeff_symm s k.val),?_,?_,?_⟩
  · rw [hcoeff]
    exact hw.summable
  · rw [hcoeff,lNormSq]
    exact le_of_eq hw.tsum_eq
  · congr 1
    unfold lShiftRisk
    have H : ∀ θ, lRule N z θ (lSeries c)-(∫ x : lTorus d,lSeries c x ∂lMeasure d)=lSeries c θ := by
      intro θ
      rw [l_shift_series_pointwise hs hN z (lSeries c) (by rw [hcoeff]; exact hw.summable),hcoeff,l_pair_mask]
    simp_rw [H]
    rw [l_series_parseval hs hw.summable,hu.tsum_eq]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_pair_series_cosine {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {k : lFrequency d} (hk : k≠0) (x : lTorus d) :
    lSeries (lRmsPairCoeff s k) x =
      ((2*((Real.sqrt (2*lWeight s k))⁻¹)*((mFourier k x).re) : ℝ) : ℂ) := by
  let A : ℂ := (((Real.sqrt (2*lWeight s k))⁻¹ : ℝ) : ℂ)
  have hne := l_no_opposite_eq hk
  have H := (hasSum_ite_eq k (A*mFourier k x)).add (hasSum_ite_eq (-k) (A*mFourier (-k) x))
  have H' : HasSum (fun j => lRmsPairCoeff s k j*mFourier j x) (A*mFourier k x+A*mFourier (-k) x) := by
    apply H.congr_fun
    intro j
    by_cases hj : j=k
    · subst j
      simp [lRmsPairCoeff,A,hne]
    · by_cases hn : j=-k
      · subst j
        simp [lRmsPairCoeff,A,Ne.symm hne]
      · simp [lRmsPairCoeff,hj,hn]
  have hpoint := l_series_pointwise (l_absolute_coeff hs (l_pair_coeff_moments s hk).1.summable).1 x
  rw [hpoint.unique H',←mul_add,mFourier_neg,Complex.add_conj]
  dsimp only [A]
  rw [←Complex.ofReal_mul]
  congr 1
  ring

/-- Math Workspace anchor: h-06bc71759c3539be -/
def lRmsSingleCoeff {d : ℕ} (s : Fin d → ℝ) (k j : lFrequency d) : ℂ :=
  if j=k then (((Real.sqrt (lWeight s k))⁻¹ : ℝ) : ℂ) else 0

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_single_coeff_moments {d : ℕ} (s : Fin d → ℝ) (k : lFrequency d) :
    HasSum (fun j => lWeight s j*‖lRmsSingleCoeff s k j‖^2) 1 ∧
    HasSum (fun j => ‖lRmsSingleCoeff s k j‖^2) (lWeight s k)⁻¹ := by
  have ha : ‖(((Real.sqrt (lWeight s k))⁻¹ : ℝ) : ℂ)‖^2=(lWeight s k)⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (l_weight_pos s k).le]
  constructor
  · apply (hasSum_ite_eq k (1:ℝ)).congr_fun
    intro j
    by_cases hj : j=k
    · subst j
      rw [lRmsSingleCoeff,if_pos rfl,ha,mul_inv_cancel₀ (l_weight_pos s k).ne',if_pos rfl]
    · simp [lRmsSingleCoeff,hj]
  · apply (hasSum_ite_eq k (lWeight s k)⁻¹).congr_fun
    intro j
    by_cases hj : j=k
    · subst j
      rw [lRmsSingleCoeff,if_pos rfl,ha,if_pos rfl]
    · simp [lRmsSingleCoeff,hj]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_single_series_mode {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    (k : lFrequency d) (x : lTorus d) :
    lSeries (lRmsSingleCoeff s k) x = (((Real.sqrt (lWeight s k))⁻¹ : ℝ) : ℂ)*mFourier k x := by
  rw [←(l_series_pointwise (l_absolute_coeff hs (l_single_coeff_moments s k).1.summable).1 x).tsum_eq,tsum_eq_single k]
  · simp [lRmsSingleCoeff]
  · intro j hj
    simp [lRmsSingleCoeff,hj]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_rms_single_witness {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (k : ↥(lDualNonzero N z)) :
    Real.sqrt ((lWeight s k.val)⁻¹)∈lRMSErrors s N z := by
  let c := lRmsSingleCoeff s k.val
  obtain ⟨hw,hu⟩:=l_single_coeff_moments s k.val
  have hcoeff : mFourierCoeff (lSeries c)=c := funext (l_series_fourier hs hw.summable)
  have hmask : lShiftCoeff N z c=c := by
    funext j
    by_cases hj : j=k.val
    · subst j
      simp [lShiftCoeff,k.property]
    · simp [lShiftCoeff,c,lRmsSingleCoeff,hj]
  refine ⟨lSeries c,?_,?_,?_⟩
  · rw [hcoeff]
    exact hw.summable
  · rw [hcoeff,lNormSq]
    exact le_of_eq hw.tsum_eq
  · congr 1
    unfold lShiftRisk
    have H : ∀ θ, lRule N z θ (lSeries c)-(∫ x : lTorus d,lSeries c x ∂lMeasure d)=lSeries c θ := by
      intro θ
      rw [l_shift_series_pointwise hs hN z (lSeries c) (by rw [hcoeff]; exact hw.summable),hcoeff,hmask]
    simp_rw [H]
    rw [l_series_parseval hs hw.summable,hu.tsum_eq]

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_rms_real_subset {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) :
    lRMSRealErrors s N z⊆lRMSErrors s N z := by
  rintro r ⟨f,_,hc,hu,hr⟩
  exact ⟨f,hc,hu,hr⟩

/-- Math Workspace anchor: h-06bc71759c3539be -/
theorem l_rms_exact {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) :
    ∃ k∈lDualNonzero N z, IsGreatest ((fun j => (lWeight s j)⁻¹) '' lDualNonzero N z) ((lWeight s k)⁻¹) ∧
      lERms s N z ^ 2=(lWeight s k)⁻¹ ∧ sSup (lRMSRealErrors s N z)=lERms s N z := by
  obtain ⟨k,hk,hm⟩:=l_dual_inv_maximum hd (fun i => by linarith [hs i]) hN z
  let M := (lWeight s k)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (l_weight_pos s k).le
  have hr := l_rms_real_witness hs hN z ⟨k,hk⟩
  have hsub := l_rms_real_subset s N z
  have hbound : ∀ x∈lRMSErrors s N z,x≤Real.sqrt M := by
    rintro x ⟨f,hc,hu,rfl⟩
    apply Real.sqrt_le_sqrt
    exact (l_shift_risk_upper hs hN z f hc hM hm).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hM)
  have H : IsGreatest (lRMSErrors s N z) (Real.sqrt M) := ⟨l_rms_single_witness hs hN z ⟨k,hk⟩,hbound⟩
  have Hr : IsGreatest (lRMSRealErrors s N z) (Real.sqrt M) := ⟨hr,fun x hx => hbound x (hsub hx)⟩
  have he : lERms s N z=Real.sqrt M := H.csSup_eq
  refine ⟨k,hk,⟨⟨k,hk,rfl⟩,?_⟩,?_,Hr.csSup_eq.trans he.symm⟩
  · rintro x ⟨j,hj,rfl⟩
    exact hm j hj
  · rw [he,Real.sq_sqrt hM]

end
end MathLibrary.ApproximationTheory.RankOneLatticeRMS
