import MathLibrary.ApproximationTheory.RankOneLatticeRMSOneDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.ApproximationTheory.RankOneLatticeAxisTwoDimensional
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministicOneDimensional
open MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MathLibrary.ApproximationTheory.RankOneLatticeRMS
open MathLibrary.ApproximationTheory.RankOneLatticeRMSOneDimensional
open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_generator_coords :
    lAxisGenerator 1 0=1 ∧ lAxisGenerator 1 1=0 := by
  simp [lAxisGenerator]

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_dual_iff (N : ℕ) (k : lFrequency 2) :
    k∈lDual N (lAxisGenerator 1) ↔ (N:ℤ)∣k 0 := by
  rw [l_dual_iff,lDot,Fin.sum_univ_two,l_axis2_generator_coords.1,l_axis2_generator_coords.2]
  simp

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
def lAxis2Param (N : ℕ) (p : ℤ × ℤ) : ↥(lDual N (lAxisGenerator 1)) :=
  ⟨fun i => if i=0 then (N:ℤ)*p.1 else p.2,
    (l_axis2_dual_iff N _).mpr ⟨p.1,by simp⟩⟩

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_param_bijective {N : ℕ} (hN : 0<N) :
    Function.Bijective (lAxis2Param N) := by
  have hn : (N:ℤ)≠0 := by exact_mod_cast hN.ne'
  constructor
  · intro a b H
    apply Prod.ext
    · apply mul_left_cancel₀ hn
      simpa [lAxis2Param] using congrArg (fun k : ↥(lDual N (lAxisGenerator 1)) => k.val 0) H
    · simpa [lAxis2Param] using congrArg (fun k : ↥(lDual N (lAxisGenerator 1)) => k.val 1) H
  · intro k
    obtain ⟨m,hm⟩ := (l_axis2_dual_iff N k.val).mp k.property
    refine ⟨(m,k.val 1),Subtype.ext ?_⟩
    funext i
    fin_cases i
    · simpa [lAxis2Param] using hm.symm
    · simp [lAxis2Param]

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
def lAxis2Equiv {N : ℕ} (hN : 0<N) : ℤ × ℤ ≃ ↥(lDual N (lAxisGenerator 1)) :=
  Equiv.ofBijective (lAxis2Param N) (l_axis2_param_bijective hN)

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_inv_product (s : Fin 2 → ℝ) (N : ℕ) (p : ℤ × ℤ) :
    (lWeight s (lAxis2Param N p).val)⁻¹=lFactorInv (s 0) ((N:ℤ)*p.1)*lFactorInv (s 1) p.2 := by
  rw [l_inv_product,Fin.prod_univ_two]
  simp [lAxis2Param]

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_first_scale (s : ℝ) {N : ℕ} (hN : 0<N) {m : ℤ} (hm : m≠0) :
    lFactorInv s ((N:ℤ)*m)=(N:ℝ)^(-(2*s))*lFactorInv s m := by
  have hn : (N:ℤ)≠0 := by exact_mod_cast hN.ne'
  rw [l_factorInv_nonzero s (mul_ne_zero hn hm),l_factorInv_nonzero s hm]
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (show (0:ℝ)≤(N:ℝ) from Nat.cast_nonneg N)]
  exact Real.mul_rpow (show (0:ℝ)≤(N:ℝ) from Nat.cast_nonneg N) (abs_nonneg _)

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_first_summable {s : ℝ} (hs : 1/2<s) {N : ℕ} (hN : 0<N) :
    Summable (fun m : ℤ => lFactorInv s ((N:ℤ)*m)) := by
  have hn : (N:ℤ)≠0 := by exact_mod_cast hN.ne'
  exact (l_factorInv_summable hs).comp_injective (fun _ _ H => mul_left_cancel₀ hn H)

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_first_sum {s : ℝ} (hs : 1/2<s) {N : ℕ} (hN : 0<N) :
    (∑' m : ℤ,lFactorInv s ((N:ℤ)*m))=1+2*(N:ℝ)^(-(2*s))*(riemannZeta ((2*s:ℝ):ℂ)).re := by
  have H := (l_axis2_first_summable hs hN).tsum_eq_add_tsum_ite (0:ℤ)
  rw [mul_zero,l_factorInv_zero] at H
  calc
    _ = 1+∑' m : {m : ℤ // m≠0},lFactorInv s ((N:ℤ)*m.val) := by
      rw [H]
      congr 1
      calc
        _ = ∑' m : ℤ,({m : ℤ | m≠0} : Set ℤ).indicator (fun m => lFactorInv s ((N:ℤ)*m)) m := by
          apply tsum_congr
          intro m
          by_cases hm : m=0 <;> simp [hm,Set.indicator]
        _ = _ := (tsum_subtype {m : ℤ | m≠0} (fun m => lFactorInv s ((N:ℤ)*m))).symm
    _ = 1+∑' m : {m : ℤ // m≠0},(N:ℝ)^(-(2*s))*lFactorInv s m.val := by
      congr 1
      apply tsum_congr
      intro m
      exact l_axis2_first_scale s hN m.property
    _ = _ := by rw [tsum_mul_left,l_factorInv_punctured hs]; ring

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_full_mass {s : Fin 2 → ℝ} (hs : ∀ i,1/2<s i) {N : ℕ} (hN : 0<N) :
    (∑' k : ↥(lDual N (lAxisGenerator 1)),(lWeight s k.val)⁻¹)=
      (1+2*(N:ℝ)^(-(2*s 0))*(riemannZeta ((2*s 0:ℝ):ℂ)).re)*
      (1+2*(riemannZeta ((2*s 1:ℝ):ℂ)).re) := by
  let e := lAxis2Equiv hN
  let F : ℤ → ℝ := fun m => lFactorInv (s 0) ((N:ℤ)*m)
  let G : ℤ → ℝ := lFactorInv (s 1)
  have hf : Summable F := l_axis2_first_summable (hs 0) hN
  have hg : Summable G := l_factorInv_summable (hs 1)
  have hfg : Summable (fun p : ℤ × ℤ => F p.1*G p.2) :=
    Summable.mul_of_nonneg hf hg
      (fun m => inv_nonneg.mpr (l_factor_nonneg _ _)) (fun m => inv_nonneg.mpr (l_factor_nonneg _ _))
  calc
    _ = ∑' p : ℤ × ℤ,(lWeight s (e p).val)⁻¹ := (e.tsum_eq _).symm
    _ = ∑' p : ℤ × ℤ,F p.1*G p.2 := tsum_congr (l_axis2_inv_product s N)
    _ = (∑' m,F m)*(∑' m,G m) := (hf.tsum_mul_tsum hg hfg).symm
    _ = _ := by
      have HF : (∑' m,F m)=1+2*(N:ℝ)^(-(2*s 0))*(riemannZeta ((2*s 0:ℝ):ℂ)).re :=
        l_axis2_first_sum (hs 0) hN
      have HG : (∑' m,G m)=1+2*(riemannZeta ((2*s 1:ℝ):ℂ)).re := l_factorInv_tsum (hs 1)
      rw [HF,HG]

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_det_square {s : Fin 2 → ℝ} (hs : ∀ i,1/2<s i) {N : ℕ} (hN : 0<N)
    (θ : lTorus 2) :
    lEDet s N (lAxisGenerator 1) θ ^ 2 =
      (1+2*(N:ℝ)^(-(2*s 0))*(riemannZeta ((2*s 0:ℝ):ℂ)).re)*
      (1+2*(riemannZeta ((2*s 1:ℝ):ℂ)).re)-1 := by
  let D := lDual N (lAxisGenerator 1)
  let G : lFrequency 2 → ℝ := D.indicator (fun k => (lWeight s k)⁻¹)
  have hG : Summable G := by
    apply (l_inv_weight_sum s hs).1.of_nonneg_of_le
    · intro k
      change 0≤D.indicator (fun k => (lWeight s k)⁻¹) k
      by_cases hk : k∈D
      · rw [Set.indicator_of_mem hk]
        exact inv_nonneg.mpr (l_weight_pos s k).le
      · rw [Set.indicator_of_notMem hk]
    · intro k
      change D.indicator (fun k => (lWeight s k)⁻¹) k≤(lWeight s k)⁻¹
      by_cases hk : k∈D
      · rw [Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hk]
        exact inv_nonneg.mpr (l_weight_pos s k).le
  have h0 : G 0=1 := by
    change (lDual N (lAxisGenerator 1)).indicator (fun k => (lWeight s k)⁻¹) 0=1
    rw [Set.indicator_of_mem (l_dual_zero N (lAxisGenerator 1)),l_weight_zero,inv_one]
  have hmask (k : lFrequency 2) :
      (if k=0 then 0 else G k)=(lDualNonzero N (lAxisGenerator 1)).indicator (fun k => (lWeight s k)⁻¹) k := by
    by_cases hk : k=0
    · simp [hk,lDualNonzero]
    · by_cases hD : k∈lDual N (lAxisGenerator 1) <;> simp [hk,hD,D,G,lDualNonzero,Set.indicator]
  have H := hG.tsum_eq_add_tsum_ite (0:lFrequency 2)
  rw [h0] at H
  rw [(l_det_exact_square (by decide : 0 < 2) hs hN (lAxisGenerator 1) θ).2.1]
  calc
    _ = ∑' k : lFrequency 2,(lDualNonzero N (lAxisGenerator 1)).indicator (fun k => (lWeight s k)⁻¹) k :=
      tsum_subtype (lDualNonzero N (lAxisGenerator 1)) (fun k => (lWeight s k)⁻¹)
    _ = ∑' k : lFrequency 2,if k=0 then 0 else G k := tsum_congr (fun k => (hmask k).symm)
    _ = (∑' k : lFrequency 2,G k)-1 := by linarith
    _ = (∑' k : ↥D,(lWeight s k.val)⁻¹)-1 := congrArg (fun x : ℝ => x-1) ((tsum_subtype D (fun k => (lWeight s k)⁻¹)).symm)
    _ = _ := congrArg (fun x : ℝ => x-1) (l_axis2_full_mass hs hN)

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_rms {s : Fin 2 → ℝ} (hs : ∀ i,1/2<s i) {N : ℕ} (hN : 0<N) :
    lERms s N (lAxisGenerator 1)=1 :=
  l_axis_rms_one (by decide : 0<1) hs hN

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_zeta_tail_pos {s : ℝ} (hs : 1/2<s) :
    0<2*(riemannZeta ((2*s:ℝ):ℂ)).re := by
  rw [←l_factorInv_punctured hs]
  exact ((l_factorInv_summable hs).subtype {m : ℤ | m≠0}).tsum_pos
    (fun m => inv_nonneg.mpr (l_factor_nonneg _ _)) ⟨1,by decide⟩
    (inv_pos.mpr (l_factor_pos _ _))

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_det_square_limit {s : Fin 2 → ℝ} (hs : ∀ i,1/2<s i) (θ : lTorus 2) :
    Tendsto (fun N : ℕ => lEDet s N (lAxisGenerator 1) θ ^ 2) atTop
      (𝓝 (2*(riemannZeta ((2*s 1:ℝ):ℂ)).re)) := by
  let a := (riemannZeta ((2*s 0:ℝ):ℂ)).re
  let b := (riemannZeta ((2*s 1:ℝ):ℂ)).re
  have hp : Tendsto (fun N : ℕ => (N:ℝ)^(-(2*s 0))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y:=2*s 0) (by linarith [hs 0])).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun N : ℕ => 1+2*(N:ℝ)^(-(2*s 0))*a) atTop (𝓝 1) := by
    have H : Tendsto (fun N : ℕ => 1+2*(N:ℝ)^(-(2*s 0))*a) atTop (𝓝 (1+2*0*a)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul hp).mul tendsto_const_nhds)
    simpa only [mul_zero,zero_mul,add_zero] using H
  have H : Tendsto (fun N : ℕ => (1+2*(N:ℝ)^(-(2*s 0))*a)*(1+2*b)-1)
      atTop (𝓝 (1*(1+2*b)-1)) := (hf.mul tendsto_const_nhds).sub tendsto_const_nhds
  have H' : Tendsto (fun N : ℕ => (1+2*(N:ℝ)^(-(2*s 0))*a)*(1+2*b)-1) atTop (𝓝 (2*b)) := by
    simpa only [one_mul,add_sub_cancel_left] using H
  apply H'.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact (l_axis2_det_square hs (by omega : 0<N) θ).symm

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_missed_mode {s : Fin 2 → ℝ} (hs : ∀ i,1/2<s i) {N : ℕ} (hN : 0<N) (θ : lTorus 2) :
    lRule N (lAxisGenerator 1) θ (mFourier (Pi.single (1:Fin 2) 1))=fourier 1 (θ 1) ∧
      (∫ x : lTorus 2,mFourier (Pi.single (1:Fin 2) 1) x ∂lMeasure 2)=0 ∧
      ‖lRule N (lAxisGenerator 1) θ (mFourier (Pi.single (1:Fin 2) 1))-
        (∫ x : lTorus 2,mFourier (Pi.single (1:Fin 2) 1) x ∂lMeasure 2)‖=1 := by
  let k : lFrequency 2 := Pi.single 1 1
  have hk : k∈lDualNonzero N (lAxisGenerator 1) := l_axis_missing_frequency N (0:Fin 1)
  have hQ : lRule N (lAxisGenerator 1) θ (mFourier k)=mFourier k θ := by
    rw [l_rule_mode hN,if_pos hk.1]
  have hI : (∫ x : lTorus 2,mFourier k x ∂lMeasure 2)=0 := l_single_mode_mean_zero hs hk.2
  refine ⟨hQ.trans (mFourier_single θ 1),hI,?_⟩
  change ‖lRule N (lAxisGenerator 1) θ (mFourier k)-(∫ x : lTorus 2,mFourier k x ∂lMeasure 2)‖=1
  rw [hQ,hI,sub_zero,l_mode_point_norm]

/-- Math Workspace anchor: h-9175bd2e1d966ed1 -/
theorem l_axis2_missed_mode_unit_norm {s : Fin 2 → ℝ} (hs : ∀ i,1/2<s i) :
    Summable (fun k => lWeight s k*‖mFourierCoeff (mFourier (Pi.single (1:Fin 2) 1)) k‖^2) ∧
      lNormSq s (mFourierCoeff (mFourier (Pi.single (1:Fin 2) 1)))=1 := by
  let k : lFrequency 2 := Pi.single 1 1
  let c := lRmsSingleCoeff s k
  have hw : lWeight s k=1 := l_unit_axis_weight s 1
  obtain ⟨hws,_⟩ := l_single_coeff_moments s k
  have hf : lSeries c=mFourier k := by
    ext x
    rw [l_single_series_mode hs k x,hw]
    simp
  have hc : mFourierCoeff (mFourier k)=c := hf ▸ funext (l_series_fourier hs hws.summable)
  change Summable (fun j => lWeight s j*‖mFourierCoeff (mFourier k) j‖^2) ∧ lNormSq s (mFourierCoeff (mFourier k))=1
  rw [hc,lNormSq]
  exact ⟨hws.summable,hws.tsum_eq⟩

end
end MathLibrary.ApproximationTheory.RankOneLatticeAxisTwoDimensional
