import MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
import MathLibrary.ApproximationTheory.RankOneLatticeDeterministic

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-27a97f431ec34623 -/
def lWeightedDetMass {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (z : lFrequency d) : ℝ :=
  ∑' k : ↥(lDualNonzero N z),lWeightedInvWeight s γ k

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_mass_summable {d : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (N : ℕ) (z : lFrequency d) :
    Summable (fun k : ↥(lDualNonzero N z)=>lWeightedInvWeight s γ k) :=
  (l_weighted_product_sum hs hg).1.subtype _

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_mass_pos {d : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {N : ℕ} (hN : 0<N) (z : lFrequency d) :
    0<lWeightedDetMass s γ N z := by
  let i : Fin d := ⟨0,hd⟩
  let k : ↥(lDualNonzero N z) := ⟨Pi.single i (N:ℤ),l_det_axis_mem hN z i⟩
  exact (l_weighted_det_mass_summable hs hg N z).tsum_pos
    (fun j=>(l_weighted_product_pos s hg j).le) k (l_weighted_product_pos s hg k)

/-- Math Workspace anchor: h-27a97f431ec34623 -/
def lWeightedDetErrors {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (z : lFrequency d)
    (θ : lTorus d) : Set ℝ :=
  {r | ∃ f : C(lTorus d,ℂ),
    Summable (fun k=>‖mFourierCoeff f k‖^2/lWeightedInvWeight s γ k) ∧
    lWeightedNormSq s γ (mFourierCoeff f)≤1 ∧
    r=‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖}

/-- Math Workspace anchor: h-27a97f431ec34623 -/
def lWeightedDetRealErrors {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (z : lFrequency d)
    (θ : lTorus d) : Set ℝ :=
  {r | ∃ f : C(lTorus d,ℂ), (∀ x,(f x).im=0) ∧
    Summable (fun k=>‖mFourierCoeff f k‖^2/lWeightedInvWeight s γ k) ∧
    lWeightedNormSq s γ (mFourierCoeff f)≤1 ∧
    r=‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖}

/-- Math Workspace anchor: h-27a97f431ec34623 -/
def lWeightedEDet {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (θ : lTorus d) : ℝ :=
  sSup (lWeightedDetErrors s γ N z θ)

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_series_unique {d : ℕ} {s γ : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hg : ∀ i,0<γ i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k=>‖c k‖^2/lWeightedInvWeight s γ k))
    (f : C(lTorus d,ℂ)) (hf : ∀ k,mFourierCoeff f k=c k) : f=lSeries c := by
  have ha : Summable c := (l_weighted_absolute_coeff hs hg hc).1.of_norm
  have hf' : Summable (mFourierCoeff f) := ha.congr (fun k=>(hf k).symm)
  have H := hasSum_mFourier_series_of_summable hf'
  simp_rw [hf] at H
  exact H.unique (l_weighted_series_hasSum hs hg hc).2

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_integral_coeff_zero {d : ℕ} {s γ : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (hg : ∀ i,0<γ i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k=>‖c k‖^2/lWeightedInvWeight s γ k)) :
    (∫ x : lTorus d,lSeries c x ∂lMeasure d)=c 0 := by
  simpa only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
    using l_weighted_series_fourier hs hg hc 0

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_error_series {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) {c : lFrequency d → ℂ}
    (hc : Summable (fun k=>‖c k‖^2/lWeightedInvWeight s γ k)) :
    lRule N z θ (lSeries c)-(∫ x : lTorus d,lSeries c x ∂lMeasure d)=
      ∑' k : ↥(lDualNonzero N z),c k*mFourier k θ := by
  have H := l_rule_series hN z θ (l_weighted_absolute_coeff hs hg hc).1
  have Hsplit := H.summable.tsum_eq_add_tsum_ite (0 : lFrequency d)
  calc
    _ = ∑' k : lFrequency d,if k=0 then 0 else lDualMask N z θ c k := by
      rw [←H.tsum_eq,l_weighted_integral_coeff_zero hs hg hc,Hsplit,l_dual_mask_zero]
      abel
    _ = ∑' k : lFrequency d,(lDualNonzero N z).indicator (fun j=>c j*mFourier j θ) k :=
      tsum_congr (l_mask_remove_zero N z θ c)
    _ = _ := (tsum_subtype _ _).symm

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_rule_exact_error {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>‖mFourierCoeff f k‖^2/lWeightedInvWeight s γ k)) :
    lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)=
      ∑' k : ↥(lDualNonzero N z),mFourierCoeff f k*mFourier k θ := by
  have hf : f=lSeries (mFourierCoeff f) := l_weighted_series_unique hs hg hc f (fun _=>rfl)
  calc
    _ = lRule N z θ (lSeries (mFourierCoeff f))-
        (∫ x : lTorus d,lSeries (mFourierCoeff f) x ∂lMeasure d) :=
      congrArg (fun g : C(lTorus d,ℂ)=>lRule N z θ g-(∫ x : lTorus d,g x ∂lMeasure d)) hf
    _ = _ := l_weighted_error_series hs hg hN z θ hc

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_error_upper {d N : ℕ} {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k=>‖mFourierCoeff f k‖^2/lWeightedInvWeight s γ k))
    (hunit : lWeightedNormSq s γ (mFourierCoeff f)≤1) :
    ‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖≤Real.sqrt (lWeightedDetMass s γ N z) := by
  let c := mFourierCoeff f
  let D := lDualNonzero N z
  have ha (k : lFrequency d) : 0≤‖c k‖^2/lWeightedInvWeight s γ k :=
    div_nonneg (sq_nonneg _) (l_weighted_product_pos s hg k).le
  have hb (k : lFrequency d) : 0≤lWeightedInvWeight s γ k := (l_weighted_product_pos s hg k).le
  have hw : Summable (fun k : ↥D=>‖c k‖^2/lWeightedInvWeight s γ k) := hc.subtype _
  have hsum : (∑' k : ↥D,‖c k‖^2/lWeightedInvWeight s γ k)≤1 :=
    (Summable.tsum_subtype_le (fun k : lFrequency d=>‖c k‖^2/lWeightedInvWeight s γ k) D ha hc).trans hunit
  have hi := l_weighted_det_mass_summable hs hg N z
  have habs := l_dual_absolute N z θ (l_weighted_absolute_coeff hs hg hc).1
  have hbound (J : Finset ↥D) : ∑ k∈J,‖c k*mFourier k θ‖≤Real.sqrt (lWeightedDetMass s γ N z) := by
    calc
      _ = ∑ k∈J,Real.sqrt (‖c k‖^2/lWeightedInvWeight s γ k)*Real.sqrt (lWeightedInvWeight s γ k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_mul,l_mode_point_norm,mul_one,l_weighted_cauchy_term s hg c]
      _ ≤ Real.sqrt (∑ k∈J,‖c k‖^2/lWeightedInvWeight s γ k)*
          Real.sqrt (∑ k∈J,lWeightedInvWeight s γ k) :=
        Real.sum_sqrt_mul_sqrt_le J (fun k=>ha k) (fun k=>hb k)
      _ ≤ Real.sqrt 1*Real.sqrt (lWeightedDetMass s γ N z) :=
        mul_le_mul (Real.sqrt_le_sqrt ((hw.sum_le_tsum J (fun k _=>ha k)).trans hsum))
          (Real.sqrt_le_sqrt (hi.sum_le_tsum J (fun k _=>hb k))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_one,one_mul]
  rw [l_weighted_rule_exact_error hs hg hN z θ f hc]
  exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_of_sum_le hbound)

/-- Math Workspace anchor: h-27a97f431ec34623 -/
def lWeightedDetWitness {d : ℕ} (s γ : Fin d → ℝ) (N : ℕ) (z : lFrequency d)
    (θ : lTorus d) (k : lFrequency d) : ℂ :=
  if k∈lDualNonzero N z then
    (((Real.sqrt (lWeightedDetMass s γ N z))⁻¹*lWeightedInvWeight s γ k:ℝ):ℂ)*mFourier (-k) θ else 0

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_witness_squared {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) (k : lFrequency d) :
    ‖lWeightedDetWitness s γ N z θ k‖^2/lWeightedInvWeight s γ k =
      (lDualNonzero N z).indicator (fun j=>(lWeightedDetMass s γ N z)⁻¹*lWeightedInvWeight s γ j) k := by
  let A := lWeightedDetMass s γ N z
  have hA : 0<A := l_weighted_det_mass_pos hd hs hg hN z
  have hw := l_weighted_product_pos s hg k
  by_cases hk : k∈lDualNonzero N z
  · rw [lWeightedDetWitness,if_pos hk,Set.indicator_of_mem hk,norm_mul,l_mode_point_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hw.le)]
    change ((Real.sqrt A)⁻¹*lWeightedInvWeight s γ k)^2/lWeightedInvWeight s γ k =
      A⁻¹*lWeightedInvWeight s γ k
    rw [mul_pow,inv_pow (Real.sqrt A),Real.sq_sqrt hA.le,mul_div_assoc,pow_two,mul_div_cancel_right₀ _ hw.ne']
  · rw [lWeightedDetWitness,if_neg hk,Set.indicator_of_notMem hk,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div]

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_witness_summable {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) :
    Summable (fun k=>‖lWeightedDetWitness s γ N z θ k‖^2/lWeightedInvWeight s γ k) := by
  have hA := l_weighted_det_mass_pos hd hs hg hN z
  have H := (l_weighted_product_sum hs hg).1.mul_left (lWeightedDetMass s γ N z)⁻¹
  apply H.of_nonneg_of_le (fun k=>div_nonneg (sq_nonneg _) (l_weighted_product_pos s hg k).le) _
  intro k
  rw [l_weighted_witness_squared hd hs hg hN z θ k]
  by_cases hk : k∈lDualNonzero N z
  · rw [Set.indicator_of_mem hk]
  · rw [Set.indicator_of_notMem hk]
    exact mul_nonneg (inv_nonneg.mpr hA.le) (l_weighted_product_pos s hg k).le

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_witness_norm {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) :
    lWeightedNormSq s γ (lWeightedDetWitness s γ N z θ)=1 := by
  have hA := l_weighted_det_mass_pos hd hs hg hN z
  unfold lWeightedNormSq
  calc
    _ = ∑' k,(lDualNonzero N z).indicator (fun j=>(lWeightedDetMass s γ N z)⁻¹*lWeightedInvWeight s γ j) k :=
      tsum_congr (l_weighted_witness_squared hd hs hg hN z θ)
    _ = ∑' k : ↥(lDualNonzero N z),(lWeightedDetMass s γ N z)⁻¹*lWeightedInvWeight s γ k :=
      (tsum_subtype _ _).symm
    _ = (lWeightedDetMass s γ N z)⁻¹*lWeightedDetMass s γ N z := by rw [tsum_mul_left,lWeightedDetMass]
    _ = 1 := inv_mul_cancel₀ hA.ne'

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_witness_error_value {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) :
    lRule N z θ (lSeries (lWeightedDetWitness s γ N z θ))-
      (∫ x : lTorus d,lSeries (lWeightedDetWitness s γ N z θ) x ∂lMeasure d)=
      (Real.sqrt (lWeightedDetMass s γ N z):ℂ) := by
  let A := lWeightedDetMass s γ N z
  have hA : 0<A := l_weighted_det_mass_pos hd hs hg hN z
  have hsq : (Real.sqrt A)^2=A := Real.sq_sqrt hA.le
  have hn := (Real.sqrt_pos.2 hA).ne'
  rw [l_weighted_error_series hs hg hN z θ (l_weighted_witness_summable hd hs hg hN z θ)]
  calc
    _ = ∑' k : ↥(lDualNonzero N z),(((Real.sqrt A)⁻¹*lWeightedInvWeight s γ k:ℝ):ℂ) := by
      apply tsum_congr
      intro k
      rw [lWeightedDetWitness,if_pos k.property,mul_assoc,l_det_character_pair,mul_one]
    _ = Complex.ofReal (∑' k : ↥(lDualNonzero N z),(Real.sqrt A)⁻¹*lWeightedInvWeight s γ k) :=
      (Complex.ofReal_tsum _).symm
    _ = Complex.ofReal ((Real.sqrt A)⁻¹*A) := by rw [tsum_mul_left]; rfl
    _ = _ := by
      congr 1
      calc
        _ = (Real.sqrt A)⁻¹*(Real.sqrt A)^2 := congrArg (fun r : ℝ=>(Real.sqrt A)⁻¹*r) hsq.symm
        _ = (Real.sqrt A)⁻¹*Real.sqrt A*Real.sqrt A := by ring
        _ = _ := by rw [inv_mul_cancel₀ hn,one_mul]

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_factor_even (s γ : ℝ) (k : ℤ) :
    lWeightedInvFactor s γ (-k)=lWeightedInvFactor s γ k := by
  simp [lWeightedInvFactor,Int.cast_neg,abs_neg]

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_product_even {d : ℕ} (s γ : Fin d → ℝ) (k : lFrequency d) :
    lWeightedInvWeight s γ (-k)=lWeightedInvWeight s γ k := by
  simp only [lWeightedInvWeight,Pi.neg_apply,l_weighted_factor_even]

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_witness_conj_symm {d N : ℕ} (s γ : Fin d → ℝ)
    (z : lFrequency d) (θ : lTorus d) (k : lFrequency d) :
    lWeightedDetWitness s γ N z θ (-k)=conj (lWeightedDetWitness s γ N z θ k) := by
  by_cases hk : k∈lDualNonzero N z
  · have hn := (l_det_dual_nonzero_neg N z k).mpr hk
    simp only [lWeightedDetWitness,if_pos hn,if_pos hk,l_weighted_product_even s γ k,map_mul,
      Complex.conj_ofReal,←mFourier_neg,neg_neg]
  · have hn : (-k)∉lDualNonzero N z := fun h=>hk ((l_det_dual_nonzero_neg N z k).mp h)
    simp only [lWeightedDetWitness,if_neg hk,if_neg hn,map_zero]

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_witness_real {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ x : lTorus d) :
    (lSeries (lWeightedDetWitness s γ N z θ) x).im=0 :=
  l_real_series_of_symm (l_weighted_absolute_coeff hs hg (l_weighted_witness_summable hd hs hg hN z θ)).1
    (l_weighted_witness_conj_symm s γ z θ) x

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_witness_in_real_set {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) :
    Real.sqrt (lWeightedDetMass s γ N z)∈lWeightedDetRealErrors s γ N z θ := by
  let c := lWeightedDetWitness s γ N z θ
  let f := lSeries c
  have hc := l_weighted_witness_summable hd hs hg hN z θ
  have hf : mFourierCoeff f=c := funext (l_weighted_series_fourier hs hg hc)
  refine ⟨f,l_weighted_det_witness_real hd hs hg hN z θ,?_,?_,?_⟩
  · rw [hf]
    exact hc
  · rw [hf,l_weighted_witness_norm hd hs hg hN z θ]
  · change Real.sqrt (lWeightedDetMass s γ N z)=‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖
    unfold f c
    rw [l_weighted_witness_error_value hd hs hg hN z θ,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_real_subset {d N : ℕ} (s γ : Fin d → ℝ) (z : lFrequency d) (θ : lTorus d) :
    lWeightedDetRealErrors s γ N z θ⊆lWeightedDetErrors s γ N z θ := by
  rintro r ⟨f,_,hc,hu,he⟩
  exact ⟨f,hc,hu,he⟩

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_greatest {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) :
    IsGreatest (lWeightedDetErrors s γ N z θ) (Real.sqrt (lWeightedDetMass s γ N z)) ∧
      IsGreatest (lWeightedDetRealErrors s γ N z θ) (Real.sqrt (lWeightedDetMass s γ N z)) := by
  have hr := l_weighted_det_witness_in_real_set hd hs hg hN z θ
  have hsub := l_weighted_real_subset (N:=N) s γ z θ
  have H : ∀ r∈lWeightedDetErrors s γ N z θ,r≤Real.sqrt (lWeightedDetMass s γ N z) := by
    rintro r ⟨f,hc,hu,rfl⟩
    exact l_weighted_det_error_upper hs hg hN z θ f hc hu
  exact ⟨⟨hsub hr,H⟩,⟨hr,fun r h=>H r (hsub h)⟩⟩

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_exact_square {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ : lTorus d) :
    lWeightedEDet s γ N z θ=Real.sqrt (lWeightedDetMass s γ N z) ∧
      lWeightedEDet s γ N z θ^2=∑' k : ↥(lDualNonzero N z),lWeightedInvWeight s γ k ∧
      sSup (lWeightedDetRealErrors s γ N z θ)=lWeightedEDet s γ N z θ := by
  obtain ⟨H,Hr⟩:=l_weighted_det_greatest hd hs hg hN z θ
  have h : lWeightedEDet s γ N z θ=Real.sqrt (lWeightedDetMass s γ N z) := H.csSup_eq
  refine ⟨h,?_,Hr.csSup_eq.trans h.symm⟩
  rw [h,Real.sq_sqrt (l_weighted_det_mass_pos hd hs hg hN z).le,lWeightedDetMass]

/-- Math Workspace anchor: h-27a97f431ec34623 -/
theorem l_weighted_det_shift_independent {d N : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N)
    (z : lFrequency d) (θ θ' : lTorus d) :
    lWeightedEDet s γ N z θ=lWeightedEDet s γ N z θ' :=
  (l_weighted_det_exact_square hd hs hg hN z θ).1.trans (l_weighted_det_exact_square hd hs hg hN z θ').1.symm

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
