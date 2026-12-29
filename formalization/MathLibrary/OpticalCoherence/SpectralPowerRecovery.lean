import MathLibrary.OpticalCoherence.GeneralModeCumulants
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set Polynomial
open scoped ENNReal NNReal Topology ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

theorem positive_spectrum_polynomial_summable {ι : Type*} (w : ι→ℝ)
    (hw : ∀ i,0 < w i) (hws : Summable w) (L : ℝ) (hL : 0 < L)
    (hb : ∀ i,w i ≤ L) (p : ℝ[X]) :
    Summable (fun i => p.eval (w i)*w i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add,add_mul] using hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial,mul_assoc,← pow_succ]
    exact (positive_spectrum_power_summable w hw hws L hL hb n).mul_left a

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectra_polynomial_moments {ι κ : Type*} (w : ι→ℝ) (z : κ→ℝ)
    (hw : ∀ i,0 < w i) (hz : ∀ i,0 < z i)
    (hws : Summable w) (hzs : Summable z) (L : ℝ) (hL : 0 < L)
    (hwb : ∀ i,w i ≤ L) (hzb : ∀ i,z i ≤ L)
    (hm : ∀ m:ℕ,0<m → (∑' i,w i^m) = ∑' j,z j^m) (p : ℝ[X]) :
    (∑' i,p.eval (w i)*w i) = ∑' j,p.eval (z j)*z j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,add_mul]
    rw [Summable.tsum_add (positive_spectrum_polynomial_summable w hw hws L hL hwb p)
      (positive_spectrum_polynomial_summable w hw hws L hL hwb q),
      Summable.tsum_add (positive_spectrum_polynomial_summable z hz hzs L hL hzb p)
      (positive_spectrum_polynomial_summable z hz hzs L hL hzb q),hp,hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,mul_assoc,← pow_succ,tsum_mul_left]
    rw [hm (n+1) (by omega)]

def spectrumPointTest (a L x : ℝ) : ℝ := 1-(x-a)^2/(L+a)^2

theorem spectrum_point_test_nonneg (a L x : ℝ) (ha : 0 < a) (hL : 0 < L)
    (hx : 0 < x) (hxb : x ≤ L) :
    0 ≤ spectrumPointTest a L x := by
  unfold spectrumPointTest
  have hp : 0 < (L+a)^2 := by positivity
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hp).mpr
  nlinarith

theorem spectrum_point_test_le_one (a L x : ℝ) :
    spectrumPointTest a L x ≤ 1 := by
  unfold spectrumPointTest
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem spectrum_point_test_eq_one (a L x : ℝ) (ha : 0 < a) (hL : 0 < L) :
    spectrumPointTest a L x = 1 ↔ x=a := by
  unfold spectrumPointTest
  have hn : (L+a)^2 ≠ 0 := by positivity
  constructor
  · intro h
    have hz : (x-a)^2 / (L+a)^2=0 := by linarith
    rcases div_eq_zero_iff.mp hz with h | h
    · have hh : x-a=0 := eq_zero_of_pow_eq_zero h
      linarith
    · exact (hn h).elim
  · intro h
    simp [h]

theorem spectrum_point_test_limit (a L x : ℝ) (ha : 0 < a) (hL : 0 < L)
    (hx : 0 < x) (hxb : x ≤ L) :
    Tendsto (fun n:ℕ => spectrumPointTest a L x ^ n * x) atTop
      (𝓝 (if x=a then x else 0)) := by
  by_cases he : x=a
  · rw [if_pos he,(spectrum_point_test_eq_one a L x ha hL).mpr he]
    simp
  · rw [if_neg he]
    have hlt : spectrumPointTest a L x < 1 :=
      lt_of_le_of_ne (spectrum_point_test_le_one _ _ _) (fun h =>
        he ((spectrum_point_test_eq_one _ _ _ ha hL).mp h))
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (spectrum_point_test_nonneg _ _ _ ha hL hx hxb) hlt).mul_const x
    simpa only [zero_mul] using h

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem spectrum_weighted_point_limit {ι : Type*} (w : ι→ℝ)
    (hw : ∀ i,0 < w i) (hws : Summable w) (a L : ℝ) (ha : 0 < a) (hL : 0 < L)
    (hb : ∀ i,w i ≤ L) :
    Tendsto (fun n:ℕ => ∑' i,spectrumPointTest a L (w i)^n*w i) atTop
      (𝓝 (∑' i,if w i=a then w i else 0)) := by
  apply tendsto_tsum_of_dominated_convergence hws
  · intro i
    exact spectrum_point_test_limit a L (w i) ha hL (hw _) (hb _)
  · exact Eventually.of_forall fun n i => by
      have hn := spectrum_point_test_nonneg a L (w i) ha hL (hw _) (hb _)
      have hl := spectrum_point_test_le_one a L (w i)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hn _) (hw _).le)]
      exact mul_le_of_le_one_left (hw _).le (pow_le_one₀ hn hl)

theorem positive_spectrum_point_finite {ι : Type*} (w : ι→ℝ) (hws : Summable w)
    (a : ℝ) (ha : 0 < a) : Finite {i // w i = a} := by
  apply Finite.of_summable_const ha
  have h : Summable (fun i:{i // w i=a} => w i) := hws.subtype {i | w i=a}
  exact h.congr fun i => i.property

theorem spectrum_weighted_point_eq_card {ι : Type*} (w : ι→ℝ)
    (hws : Summable w) (a : ℝ) (ha : 0 < a) :
    (∑' i, if w i=a then w i else 0) = a*Nat.card {i // w i=a} := by
  haveI : Finite {i // w i=a} := positive_spectrum_point_finite w hws a ha
  letI : Fintype {i // w i=a} := Fintype.ofFinite _
  have he : (fun i => if w i=a then w i else 0) = ({i|w i=a}:Set ι).indicator w := by
    funext i
    rw [Set.indicator_apply]
    rfl
  rw [he]
  calc
    _ = ∑' i:{i // w i=a},w i := (tsum_subtype {i|w i=a} w).symm
    _ = _ := by
      rw [tsum_fintype,Nat.card_eq_fintype_card]
      have h (i : {i // w i=a}) : w i=a := i.property
      simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectra_same_powers_same_multiplicity {ι κ : Type*} (w : ι→ℝ) (z : κ→ℝ)
    (hw : ∀ i,0 < w i) (hz : ∀ i,0 < z i)
    (hws : Summable w) (hzs : Summable z)
    (hm : ∀ m:ℕ,0<m → (∑' i,w i^m) = ∑' j,z j^m) (a : ℝ) (ha : 0<a) :
    Nat.card {i // w i=a} = Nat.card {j // z j=a} := by
  let L := (∑' i,w i)+(∑' j,z j)+1
  have hw0 : 0 ≤ ∑' i,w i := tsum_nonneg fun i => (hw i).le
  have hz0 : 0 ≤ ∑' i,z i := tsum_nonneg fun i => (hz i).le
  have hL : 0 < L := by dsimp [L];linarith
  have hwb (i:ι) : w i ≤ L := by
    have h := hws.le_tsum i (fun j _ => (hw j).le)
    dsimp [L]
    linarith
  have hzb (j:κ) : z j ≤ L := by
    have h := hzs.le_tsum j (fun i _ => (hz i).le)
    dsimp [L]
    linarith
  let P : ℕ → ℝ[X] := fun n => (1 - (Polynomial.X-Polynomial.C a)^2 *
    Polynomial.C ((L+a)^2)⁻¹)^n
  have hP (n:ℕ) (x:ℝ) : (P n).eval x = spectrumPointTest a L x ^ n := by
    simp [P,spectrumPointTest,div_eq_mul_inv]
  have he (n:ℕ) : (∑' i,spectrumPointTest a L (w i)^n*w i) =
      ∑' j,spectrumPointTest a L (z j)^n*z j := by
    have hh := positive_spectra_polynomial_moments w z hw hz hws hzs L hL hwb hzb hm (P n)
    simpa only [hP] using hh
  have hwlim := spectrum_weighted_point_limit w hw hws a L ha hL hwb
  have hzlim := spectrum_weighted_point_limit z hz hzs a L ha hL hzb
  have eq : (∑' i,if w i=a then w i else 0) = ∑' j,if z j=a then z j else 0 :=
    tendsto_nhds_unique hwlim (hzlim.congr (fun n => (he n).symm))
  rw [spectrum_weighted_point_eq_card w hws a ha,spectrum_weighted_point_eq_card z hzs a ha] at eq
  exact_mod_cast (mul_left_cancel₀ ha.ne' eq)



/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_finite_above {ι : Type*} (w : ι→ℝ) (hws : Summable w)
    (a : ℝ) (ha : 0<a) : Finite {i // a≤w i} := by
  have h : Summable (fun i:{i // a≤w i} => w i) := hws.subtype {i|a≤w i}
  exact Finite.of_summable_const ha
    (Summable.of_nonneg_of_le (fun _ => ha.le) (fun i => i.property) h)

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_maximum_exists {ι : Type*} [Nonempty ι]
    (w : ι→ℝ) (hw : ∀ i,0<w i) (hws : Summable w) :
    ∃ i,∀ j,w j ≤ w i := by
  let i₀ : ι := Classical.choice inferInstance
  let S : Set ι := {i|w i₀≤w i}
  haveI : Finite ↑S := positive_spectrum_finite_above w hws (w i₀) (hw i₀)
  have hs : S.Finite := S.toFinite
  have h0 : i₀∈hs.toFinset := by simp [S]
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image hs.toFinset w ⟨i₀,h0⟩
  refine ⟨i,fun j => ?_⟩
  by_cases hj : j∈hs.toFinset
  · exact hmax j hj
  · have h : ¬w i₀≤w j := by simpa [S] using hj
    exact (le_of_lt (lt_of_not_ge h)).trans (hmax i₀ h0)

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_max_power_bounds {ι : Type*} (w : ι→ℝ)
    (hw : ∀ i,0<w i) (hws : Summable w) (i : ι) (hi : ∀ j,w j≤w i)
    (k : ℕ) :
    w i^(k+1) ≤ (∑' j,w j^(k+1)) ∧
      (∑' j,w j^(k+1)) ≤ w i^k*(∑' j,w j) := by
  have hs := positive_spectrum_power_summable w hw hws (w i) (hw i) hi k
  refine ⟨hs.le_tsum i (fun j _=>pow_nonneg (hw j).le _),?_⟩
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hs (hws.mul_left _)
  intro j
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw j).le (hi j) _) (hw j).le

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_max_root_limit {ι : Type*} (w : ι→ℝ)
    (hw : ∀ i,0<w i) (hws : Summable w) (i : ι) (hi : ∀ j,w j≤w i) :
    Tendsto (fun k:ℕ => (∑' j,w j^(k+1)) ^ (1/((k:ℝ)+1))) atTop (𝓝 (w i)) := by
  let L := w i
  let T := (∑' j,w j)/L
  have hL : 0<L := hw i
  have hT : 0<T := by
    exact div_pos ((hw i).trans_le (hws.le_tsum i (fun j _ => (hw j).le))) hL
  have hpow (k:ℕ) : (L^(k+1))^(1/((k:ℝ)+1)) = L := by
    rw [← Real.rpow_natCast_mul hL.le]
    have h : ((↑(k+1):ℝ)*(1/((k:ℝ)+1)))=1 := by push_cast; field_simp
    rw [h,Real.rpow_one]
  have hlim : Tendsto (fun k:ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def,Nat.cast_add] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
      (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun k:ℕ => L*T^(1/((k:ℝ)+1))) atTop (𝓝 L) := by
    have hh := ((Real.continuous_const_rpow hT.ne').tendsto 0).comp hlim
    simpa only [Real.rpow_zero,mul_one] using hh.const_mul L
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro k
    rw [← hpow k]
    exact Real.rpow_le_rpow (pow_nonneg hL.le _) (positive_spectrum_max_power_bounds w hw hws i hi k).1 (by positivity)
  · intro k
    have hbound : (∑' j,w j^(k+1)) ≤ L^(k+1)*T := by
      have h := (positive_spectrum_max_power_bounds w hw hws i hi k).2
      change (∑' j,w j^(k+1)) ≤ L^k*(∑' j,w j) at h
      rw [show L^(k+1)*T=L^k*(∑' j,w j) by dsimp [T];rw [pow_succ];field_simp [hL.ne']]
      exact h
    calc
      _ ≤ (L^(k+1)*T)^(1/((k:ℝ)+1)) :=
        Real.rpow_le_rpow (tsum_nonneg fun j => pow_nonneg (hw j).le _) hbound (by positivity)
      _ = _ := by rw [Real.mul_rpow (pow_nonneg hL.le _) hT.le,hpow k]

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_max_multiplicity_limit {ι : Type*} (w : ι→ℝ)
    (hw : ∀ i,0<w i) (hws : Summable w) (i : ι) (hi : ∀ j,w j≤w i) :
    Tendsto (fun k:ℕ => (∑' j,w j^(k+1))/(w i^(k+1))) atTop
      (𝓝 (Nat.card {j // w j=w i}:ℝ)) := by
  let L := w i
  have hL : 0<L := hw i
  haveI : Finite {j // w j=L} := positive_spectrum_point_finite w hws L hL
  letI : Fintype {j // w j=L} := Fintype.ofFinite _
  have hsum (k:ℕ) : (∑' j,w j^(k+1))/L^(k+1) = ∑' j,(w j/L)^(k+1) := by
    simp_rw [div_pow,div_eq_mul_inv]
    exact (tsum_mul_right).symm
  have hcard : (∑' j,if w j=L then (1:ℝ) else 0) = (Nat.card {j // w j=L}:ℝ) := by
    have he : (fun j=>if w j=L then (1:ℝ) else 0) = ({j|w j=L}:Set ι).indicator (fun _=>1) := by
      funext j
      rw [Set.indicator_apply]
      rfl
    rw [he]
    calc
      _ = ∑' j:{j // w j=L},(1:ℝ) := (tsum_subtype {j|w j=L} (fun _=>1)).symm
      _ = _ := by rw [tsum_fintype,Nat.card_eq_fintype_card];simp
  change Tendsto (fun k:ℕ => (∑' j,w j^(k+1))/L^(k+1)) atTop (𝓝 (Nat.card {j // w j=L}:ℝ))
  simp_rw [hsum,← hcard]
  apply tendsto_tsum_of_dominated_convergence (hws.div_const L)
  · intro j
    have hr : 0 ≤ w j/L := div_nonneg (hw j).le hL.le
    have hle : w j/L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa [L] using hi j)
    by_cases h : w j=L
    · simp [h,hL.ne']
    · rw [if_neg h]
      have hlt : w j/L < 1 := lt_of_le_of_ne hle (fun he => h ((div_eq_iff hL.ne').mp he |>.trans (one_mul _)))
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt).comp (tendsto_add_atTop_nat 1)
  · exact Eventually.of_forall fun k j => by
      have hr : 0 ≤ w j/L := div_nonneg (hw j).le hL.le
      have hle : w j/L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa [L] using hi j)
      rw [Real.norm_of_nonneg (pow_nonneg hr _),pow_succ]
      exact mul_le_of_le_one_left hr (pow_le_one₀ hr hle)



/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_zero_total_empty {ι : Type*} (w : ι→ℝ)
    (hw : ∀ i,0<w i) (hws : Summable w) (hz : (∑' i,w i)=0) : IsEmpty ι := by
  refine ⟨fun i=>?_⟩
  have h := hws.le_tsum i (fun j _ => (hw j).le)
  rw [hz] at h
  exact (not_lt_of_ge h) (hw i)

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_spectrum_remove_level {ι : Type*} (w : ι→ℝ)
    (hw : ∀ i,0<w i) (hws : Summable w) (a : ℝ) (ha : 0<a) (L : ℝ)
    (hL : 0<L) (hbound : ∀ i,w i≤L) (m : ℕ) (hm : 0<m) :
    (∑' i:{i // w i≠a}, (w i)^m) =
      (∑' i, (w i)^m) - a^m*(Nat.card {i // w i=a}:ℝ) := by
  haveI : Finite {i // w i=a} := positive_spectrum_point_finite w hws a ha
  letI : Fintype {i // w i=a} := Fintype.ofFinite _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hs := positive_spectrum_power_summable w hw hws L hL hbound k
  have hsplit := hs.tsum_subtype_add_tsum_subtype_compl {i|w i=a}
  have hsum : (∑' i:{i // w i=a},(w i)^(k+1)) =
      a^(k+1)*(Nat.card {i // w i=a}:ℝ) := by
    rw [tsum_fintype,Nat.card_eq_fintype_card]
    have h (i:{i // w i=a}) : w i=a := i.property
    simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  change (∑' i:{i // w i=a},(w i)^(k+1)) + (∑' i:{i // w i≠a},(w i)^(k+1)) = _ at hsplit
  rw [hsum] at hsplit
  change (∑' i:{i // w i≠a},(w i)^(k+1)) = (∑' i,(w i)^(k+1))-a^(k+1)*(Nat.card {i // w i=a}:ℝ)
  linarith


universe u v u' v'
variable {Ω : Type u} [MeasurableSpace Ω] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_eigenspace_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (a : ℝ) (ha : 0<a) [Countable ι] :
    Nonempty (Module.Basis {i // lam i=a} ℂ
      (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) (a:ℂ))) := by
  let E := Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) (a:ℂ)
  haveI : Finite {i // lam i=a} :=
    positive_spectrum_point_finite lam (covariance_eigen_trace b hA lam he).2.1 a ha
  letI : Fintype {i // lam i=a} := Fintype.ofFinite _
  let f : {i // lam i=a} → E := fun i => ⟨b i,Module.End.mem_eigenspace_iff.mpr (by
    change covariance μ A (b i) = (a:ℂ) • b i
    rw [he,i.property])⟩
  have hli : LinearIndependent ℂ f :=
    LinearIndependent.of_comp E.subtype (b.orthonormal.linearIndependent.comp
      (fun i:{i // lam i=a} => (i:ι)) Subtype.val_injective)
  refine ⟨Module.Basis.mk hli ?_⟩
  intro x _
  have hx : covariance μ A (x:H) = (a:ℂ) • (x:H) := Module.End.mem_eigenspace_iff.mp x.property
  have hzero (i:ι) (hi:lam i≠a) : inner ℂ (b i) (x:H)=0 := by
    have h := covariance_symmetric hA (b i) (x:H)
    change inner ℂ (covariance μ A (b i)) (x:H) = inner ℂ (b i) (covariance μ A (x:H)) at h
    rw [he,hx,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
    have hz : ((lam i:ℂ)-(a:ℂ))*inner ℂ (b i) (x:H)=0 := by rw [sub_mul,h,sub_self]
    have hne : ((lam i:ℂ)-(a:ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub,Complex.ofReal_ne_zero]
      exact sub_ne_zero.mpr hi
    exact (mul_eq_zero.mp hz).resolve_left hne
  let g := fun i:ι => (b.repr (x:H) i) • b i
  have hs : HasSum g (x:H) := b.hasSum_repr (x:H)
  have hsplit := hs.summable.tsum_subtype_add_tsum_subtype_compl {i|lam i=a}
  have hz : (∑' i:↑({i:ι|lam i=a}ᶜ), g i)=0 := by
    have hh (i:↑({i:ι|lam i=a}ᶜ)) : g i=0 := by
      unfold g
      rw [HilbertBasis.repr_apply_apply,hzero i i.property,zero_smul]
    simp_rw [hh,tsum_zero]
  rw [hz,add_zero,hs.tsum_eq] at hsplit
  have hfin : (∑' i:{i // lam i=a},g i) = (x:H) := hsplit
  rw [tsum_fintype] at hfin
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun i=>b.repr (x:H) i,?_⟩
  apply Subtype.ext
  simpa only [Submodule.coe_sum,Submodule.coe_smul,f,g] using hfin

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_eigenspace_multiplicity {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (a : ℝ) (ha : 0<a) [Countable ι] :
    Module.finrank ℂ (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) (a:ℂ)) =
      Nat.card {i:PositiveMode lam // lam i=a} := by
  obtain ⟨basis⟩ := positive_eigenspace_basis b hA lam he a ha
  rw [Module.finrank_eq_nat_card_basis basis]
  let e : {i // lam i=a} ≃ {i:PositiveMode lam // lam i=a} :=
    { toFun := fun i => ⟨⟨i,by simpa [i.property] using ha⟩,i.property⟩
      invFun := fun i => ⟨i.1,i.property⟩
      left_inv := fun i => rfl
      right_inv := fun i => rfl }
  exact Nat.card_congr e

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem positive_eigenspace_finite {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (a : ℝ) (ha : 0<a) [Countable ι] :
    Module.Finite ℂ (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) (a:ℂ)) := by
  obtain ⟨basis⟩ := positive_eigenspace_basis b hA lam he a ha
  haveI : Finite {i // lam i=a} :=
    positive_spectrum_point_finite lam (covariance_eigen_trace b hA lam he).2.1 a ha
  letI : Fintype {i // lam i=a} := Fintype.ofFinite _
  exact Module.Finite.of_basis basis

variable {Ω' : Type u'} [MeasurableSpace Ω'] {G : Type v'}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {ν : Measure Ω'} [IsProbabilityMeasure ν]

omit [InnerProductSpace ℂ H] [CompleteSpace H] [IsProbabilityMeasure μ]
  [InnerProductSpace ℂ G] [CompleteSpace G] [IsProbabilityMeasure ν] in
/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem equal_energy_distributions_cgf {A : Ω→H} {B : Ω'→G}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 ν)
    (hd : Measure.map (fun p=>‖A p‖^2) μ=Measure.map (fun p=>‖B p‖^2) ν) :
    cgf (fun p=>‖A p‖^2) μ = cgf (fun p=>‖B p‖^2) ν := by
  funext t
  unfold cgf mgf
  congr 1
  have hmA : AEMeasurable (fun p=>‖A p‖^2) μ :=
    hA.aestronglyMeasurable.norm.aemeasurable.pow_const _
  have hmB : AEMeasurable (fun p=>‖B p‖^2) ν :=
    hB.aestronglyMeasurable.norm.aemeasurable.pow_const _
  calc
    _ = ∫ x:ℝ,Real.exp (t*x) ∂Measure.map (fun p=>‖A p‖^2) μ :=
      (integral_map hmA (by fun_prop)).symm
    _ = ∫ x:ℝ,Real.exp (t*x) ∂Measure.map (fun p=>‖B p‖^2) ν := by rw [hd]
    _ = _ := integral_map hmB (by fun_prop)

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem equal_energy_distributions_power_sums {ι κ : Type*} [Countable ι] [Countable κ]
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ G)
    {A : Ω→H} {B : Ω'→G} (hA : ProperHilbertGaussian μ A) (hB : ProperHilbertGaussian ν B)
    (lam : ι→ℝ) (eta : κ→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i)
    (hf : ∀ j,covariance ν B (c j)=(eta j:ℂ) • c j)
    (hd : Measure.map (fun p=>‖A p‖^2) μ=Measure.map (fun p=>‖B p‖^2) ν)
    (m : ℕ) (hm : 0<m) :
    (∑' i:PositiveMode lam,(lam i)^m) = ∑' j:PositiveMode eta,(eta j)^m := by
  have h1 := eigen_actual_cumulants b hA lam he m hm
  have h2 := eigen_actual_cumulants c hB eta hf m hm
  rw [equal_energy_distributions_cgf hA.memLp hB.memLp hd,h2] at h1
  exact (mul_left_cancel₀ (by positivity : (((m-1).factorial:ℝ))≠0) h1).symm

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem equal_energy_distributions_eigen_multiplicities [TopologicalSpace.SeparableSpace H]
    [TopologicalSpace.SeparableSpace G]
    {A : Ω→H} {B : Ω'→G} (hA : ProperHilbertGaussian μ A) (hB : ProperHilbertGaussian ν B)
    (hd : Measure.map (fun p=>‖A p‖^2) μ=Measure.map (fun p=>‖B p‖^2) ν)
    (a : ℝ) (ha : 0<a) :
    Module.Finite ℂ (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) (a:ℂ)) ∧
    Module.Finite ℂ (Module.End.eigenspace (covariance ν B : G →ₗ[ℂ] G) (a:ℂ)) ∧
    Module.finrank ℂ (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) (a:ℂ)) =
      Module.finrank ℂ (Module.End.eigenspace (covariance ν B : G →ₗ[ℂ] G) (a:ℂ)) := by
  obtain ⟨ι,hcount,b,lam,_,he⟩ := covariance_complete_eigenbasis hA.memLp
  obtain ⟨κ,hcount',c,eta,_,hf⟩ := covariance_complete_eigenbasis hB.memLp
  letI : Countable ι := hcount
  letI : Countable κ := hcount'
  refine ⟨positive_eigenspace_finite b hA.memLp lam he a ha,
    positive_eigenspace_finite c hB.memLp eta hf a ha,?_⟩
  rw [positive_eigenspace_multiplicity b hA.memLp lam he a ha,
    positive_eigenspace_multiplicity c hB.memLp eta hf a ha]
  apply positive_spectra_same_powers_same_multiplicity
    (fun i:PositiveMode lam=>lam i) (fun j:PositiveMode eta=>eta j)
    (fun i=>i.property) (fun j=>j.property)
    (eigen_positive_mode_trace b hA lam he).1 (eigen_positive_mode_trace c hB eta hf).1
    (equal_energy_distributions_power_sums b c hA hB lam eta he hf hd) a ha


/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem equal_energy_distributions_positive_eigenvalue_iff [TopologicalSpace.SeparableSpace H]
    [TopologicalSpace.SeparableSpace G]
    {A : Ω→H} {B : Ω'→G} (hA : ProperHilbertGaussian μ A) (hB : ProperHilbertGaussian ν B)
    (hd : Measure.map (fun p=>‖A p‖^2) μ=Measure.map (fun p=>‖B p‖^2) ν)
    (a : ℝ) (ha : 0<a) :
    Module.End.HasEigenvalue (covariance μ A : H →ₗ[ℂ] H) (a:ℂ) ↔
    Module.End.HasEigenvalue (covariance ν B : G →ₗ[ℂ] G) (a:ℂ) := by
  obtain ⟨hfinA,hfinB,he⟩ := equal_energy_distributions_eigen_multiplicities hA hB hd a ha
  letI := hfinA
  letI := hfinB
  have hA0 := (Submodule.finrank_eq_zero (S:=Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) (a:ℂ))).symm
  have hB0 := (Submodule.finrank_eq_zero (S:=Module.End.eigenspace (covariance ν B : G →ₗ[ℂ] G) (a:ℂ))).symm
  simp only [Module.End.hasEigenvalue_iff,ne_eq,hA0,hB0,he]

def radiusScalarLinear (c : ℂ) (s : Fin 2) : ℝ×ℝ →L[ℝ] ℝ :=
  if s=0 then c.re • ContinuousLinearMap.fst ℝ ℝ ℝ - c.im • ContinuousLinearMap.snd ℝ ℝ ℝ
  else c.im • ContinuousLinearMap.fst ℝ ℝ ℝ + c.re • ContinuousLinearMap.snd ℝ ℝ ℝ

omit [CompleteSpace H] in
theorem radius_scalar_linear_exact (ψ u : H) (s : Fin 2) (p : ℝ×ℝ) :
    fieldScalarCoord (gaussianRadiusField ψ) u s p = radiusScalarLinear (inner ℂ u ψ) s p := by
  unfold fieldScalarCoord gaussianRadiusField gaussianRadiusAmplitude radiusScalarLinear
  rw [inner_smul_right]
  by_cases hs : s=0
  · simp [hs,Complex.mul_re,Complex.mul_im]
    ring
  · simp [hs,Complex.mul_re,Complex.mul_im]
    ring

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem rank_one_proper_gaussian (a : ℝ) (ha : 0<a) (ψ : H) (hψ : ‖ψ‖=1) :
    ProperHilbertGaussian (modeGaussianPair a) (gaussianRadiusField ψ) := by
  refine ⟨gaussian_radius_field_memLp a ψ hψ,?_,?_,?_⟩
  · unfold gaussianRadiusField
    rw [integral_smul_const]
    exact (congrArg (fun z:ℂ=>z • ψ) (gaussian_radius_regular a ha).1).trans (zero_smul _ _)
  · constructor
    intro S
    have hG : HasGaussianLaw (id : ℝ×ℝ→ℝ×ℝ) (modeGaussianPair a) := by
      constructor
      rw [Measure.map_id]
      infer_instance
    let L : ℝ×ℝ →L[ℝ] (S→ℝ) :=
      ContinuousLinearMap.pi fun i:S => radiusScalarLinear (inner ℂ i.1.1 ψ) i.1.2
    have hG' := hG.map L
    convert hG' using 1
    funext p i
    exact radius_scalar_linear_exact ψ i.1.1 i.1.2 p
  · intro u v
    have hh (p:ℝ×ℝ) :
        inner ℂ u (gaussianRadiusField ψ p)*inner ℂ v (gaussianRadiusField ψ p) =
          (inner ℂ u ψ*inner ℂ v ψ)*(gaussianRadiusAmplitude p)^2 := by
      unfold gaussianRadiusField
      rw [inner_smul_right,inner_smul_right]
      ring
    simp_rw [hh]
    calc
      _ = (inner ℂ u ψ*inner ℂ v ψ)*(∫ p:ℝ×ℝ, gaussianRadiusAmplitude p ^ 2 ∂modeGaussianPair a) :=
        integral_const_mul _ _
      _ = _ := by rw [(gaussian_radius_regular a ha).2,mul_zero]

theorem rank_one_gaussian_covariance (a : ℝ) (ha : 0<a) (ψ : H) :
    covariance (modeGaussianPair a) (gaussianRadiusField ψ) = (a:ℂ) • rankOne ℂ ψ ψ := by
  unfold gaussianRadiusField
  rw [mode_radius_covariance]
  simp_rw [gaussian_radius_amplitude_norm_sq]
  rw [mode_energy_mean a ha]

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem rank_one_mode_shape_not_determined (a : ℝ) (ha : 0<a) (ψ φ : H)
    (hψ : ‖ψ‖=1) (hφ : ‖φ‖=1) (horth : inner ℂ φ ψ = 0) :
    ProperHilbertGaussian (modeGaussianPair a) (gaussianRadiusField ψ) ∧
    ProperHilbertGaussian (modeGaussianPair a) (gaussianRadiusField φ) ∧
    Measure.map (fun p => ‖gaussianRadiusField ψ p‖^2) (modeGaussianPair a) =
      Measure.map (fun p => ‖gaussianRadiusField φ p‖^2) (modeGaussianPair a) ∧
    Module.End.eigenspace (covariance (modeGaussianPair a) (gaussianRadiusField ψ) : H →ₗ[ℂ] H) (a:ℂ) ≠
      Module.End.eigenspace (covariance (modeGaussianPair a) (gaussianRadiusField φ) : H →ₗ[ℂ] H) (a:ℂ) := by
  refine ⟨rank_one_proper_gaussian a ha ψ hψ,rank_one_proper_gaussian a ha φ hφ,?_,?_⟩
  · rw [gaussian_radius_actual_law a ha ψ hψ,gaussian_radius_actual_law a ha φ hφ]
  · intro he
    have hmem : ψ ∈ Module.End.eigenspace
        (covariance (modeGaussianPair a) (gaussianRadiusField ψ) : H →ₗ[ℂ] H) (a:ℂ) := by
      apply Module.End.mem_eigenspace_iff.mpr
      change covariance (modeGaussianPair a) (gaussianRadiusField ψ) ψ=(a:ℂ) • ψ
      rw [rank_one_gaussian_covariance a ha ψ,ContinuousLinearMap.smul_apply,rankOne_apply,
        inner_self_eq_norm_sq_to_K,hψ]
      simp
    rw [he] at hmem
    have h := Module.End.mem_eigenspace_iff.mp hmem
    change covariance (modeGaussianPair a) (gaussianRadiusField φ) ψ=(a:ℂ) • ψ at h
    rw [rank_one_gaussian_covariance a ha φ,ContinuousLinearMap.smul_apply,rankOne_apply,horth,
      zero_smul,smul_zero] at h
    have hn : ψ≠0 := by intro hz; simp [hz] at hψ
    exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hn) h.symm


omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem actual_positive_spectrum_max_recovery {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω→H} (hA : ProperHilbertGaussian μ A) (lam : ι→ℝ)
    (he : ∀ i,covariance μ A (b i)=(lam i:ℂ) • b i) (hnz : covariance μ A ≠ 0) :
    ∃ i:PositiveMode lam,
      (∀ j:PositiveMode lam,lam j≤lam i) ∧
      Tendsto (fun k:ℕ => (∑' j:PositiveMode lam,lam j^(k+1))^(1/((k:ℝ)+1)))
        atTop (𝓝 (lam i)) ∧
      Tendsto (fun k:ℕ => (∑' j:PositiveMode lam,lam j^(k+1))/lam i^(k+1)) atTop
        (𝓝 (Module.finrank ℂ (Module.End.eigenspace
          (covariance μ A : H →ₗ[ℂ] H) (lam i:ℂ)):ℝ)) := by
  have hn := (covariance_eigen_trace b hA.memLp lam he).1
  obtain ⟨i,hi⟩ := nonzero_covariance_has_positive_mode b lam hn he hnz
  letI : Nonempty (PositiveMode lam) := ⟨⟨i,hi⟩⟩
  let w := fun i:PositiveMode lam=>lam i
  have hws := (eigen_positive_mode_trace b hA lam he).1
  obtain ⟨imax,hm⟩ := positive_spectrum_maximum_exists w (fun j=>j.property) hws
  refine ⟨imax,hm,positive_spectrum_max_root_limit w (fun j=>j.property) hws imax hm,?_⟩
  rw [positive_eigenspace_multiplicity b hA.memLp lam he (lam imax) imax.property]
  exact positive_spectrum_max_multiplicity_limit w (fun j=>j.property) hws imax hm

/-- Math Workspace anchor: h-8f0036abc555844e。源定理13.2的实际累积量与正谱识别结论。 -/
theorem concrete_distinct_gaussian_modes_same_energy (a : ℝ) (ha : 0<a) :
    let E := EuclideanSpace ℂ (Fin 2)
    ∃ A B : ℝ×ℝ → E,
      ProperHilbertGaussian (modeGaussianPair a) A ∧ ProperHilbertGaussian (modeGaussianPair a) B ∧
      Measure.map (fun p=>‖A p‖^2) (modeGaussianPair a) =
        Measure.map (fun p=>‖B p‖^2) (modeGaussianPair a) ∧
      Module.End.eigenspace (covariance (modeGaussianPair a) A : E →ₗ[ℂ] E) (a:ℂ) ≠
        Module.End.eigenspace (covariance (modeGaussianPair a) B : E →ₗ[ℂ] E) (a:ℂ) := by
  dsimp only
  let ψ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let φ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hψ : ‖ψ‖=1 := by simp [ψ]
  have hφ : ‖φ‖=1 := by simp [φ]
  have horth : inner ℂ φ ψ=0 := by simp [ψ,φ,EuclideanSpace.inner_single_left]
  exact ⟨gaussianRadiusField ψ,gaussianRadiusField φ,rank_one_mode_shape_not_determined a ha ψ φ hψ hφ horth⟩

end MathLibrary.OpticalCoherence
