import MathLibrary.AnalyticCombinatorics.DyckAreaUniformThirdMoment
import MathLibrary.AnalyticCombinatorics.DyckAreaStandardNormalObstructionExercise
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal NNReal
noncomputable section

/-- Empirical probability law of the actual normalized A/n^(3/2), keeping an atom for
each actual finite Dyck path. Math Workspace anchor: h-25ad3987ad864aca -/
def dyckAreaScaledMeasure (n:ℕ) : Measure ℝ :=
  ((Fintype.card (DyckAreaSized n):ℝ≥0∞)⁻¹) •
  (∑ p:DyckAreaSized n,Measure.dirac (dyckAreaScaledVariable n p))

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledMeasure_univ (n:ℕ) : dyckAreaScaledMeasure n Set.univ=1 := by
  classical
  have hN:0<Fintype.card (DyckAreaSized n):=by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact dyckAreaCatalan_pos n
  unfold dyckAreaScaledMeasure
  rw [Measure.smul_apply,Measure.finset_sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

/-- Math Workspace anchor: h-25ad3987ad864aca -/
def dyckAreaScaledLaw (n:ℕ) : ProbabilityMeasure ℝ :=
  ⟨dyckAreaScaledMeasure n,⟨dyckAreaScaledMeasure_univ n⟩⟩

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_Iio_zero (n:ℕ) :
    (dyckAreaScaledLaw n : Measure ℝ) (Iio 0)=0 := by
  classical
  change dyckAreaScaledMeasure n (Iio 0)=0
  unfold dyckAreaScaledMeasure
  rw [Measure.smul_apply,Measure.finset_sum_apply]
  have hz:(∑ p:DyckAreaSized n,Measure.dirac (dyckAreaScaledVariable n p) (Iio 0))=0:=by
    apply Finset.sum_eq_zero
    intro p _
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [not_lt_of_ge (dyckAreaScaledVariable_nonneg n p)]
  rw [hz,smul_zero]

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_integrable (n:ℕ) (f:ℝ→ℝ) :
    Integrable f (dyckAreaScaledLaw n : Measure ℝ) := by
  change Integrable f (dyckAreaScaledMeasure n)
  unfold dyckAreaScaledMeasure
  apply Integrable.smul_measure (integrable_finset_sum_measure.2 ?_)
  · apply ENNReal.inv_ne_top.mpr
    have hN:0<Fintype.card (DyckAreaSized n):=by
      rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
      exact dyckAreaCatalan_pos n
    exact_mod_cast hN.ne'
  · intro p _
    exact integrable_dirac (by simp)

/-- Actual integration against the finite law equals the literal finite sample average. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_integral (n:ℕ) (f:ℝ→ℝ) :
    (∫ x,f x ∂(dyckAreaScaledLaw n : Measure ℝ))=
      (∑ p:DyckAreaSized n,f (dyckAreaScaledVariable n p))/(Fintype.card (DyckAreaSized n):ℝ) := by
  classical
  change (∫ x,f x ∂dyckAreaScaledMeasure n)=_
  unfold dyckAreaScaledMeasure
  rw [integral_smul_measure,integral_finset_sum_measure (fun _ _=>integrable_dirac (by simp))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm]

local notation "g" => (fun x:ℝ=>max x 0)

/-- Positive-part power expectations are exactly the actual ordinary normalized moments. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_first (n:ℕ) (hn:0<n) :
    (∫ x,g x ∂(dyckAreaScaledLaw n : Measure ℝ))=(dyckAreaMean n:ℝ)/((n:ℝ)*Real.sqrt (n:ℝ)) := by
  rw [dyckAreaScaledLaw_integral]
  have h (p:DyckAreaSized n):g (dyckAreaScaledVariable n p)=dyckAreaScaledVariable n p:=max_eq_left (dyckAreaScaledVariable_nonneg n p)
  simp_rw [h,dyckAreaScaledVariable]
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hp:(n:ℝ)^(3/2:ℝ)=(n:ℝ)*Real.sqrt (n:ℝ):=by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hnR,Real.rpow_one,←Real.sqrt_eq_rpow]
  rw [hp,←Finset.sum_div,←dyckUniformMean_area]
  unfold dyckUniformMean
  push_cast
  ring

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_second (n:ℕ) (hn:0<n) :
    (∫ x,(g x)^2 ∂(dyckAreaScaledLaw n : Measure ℝ))=
      (dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2):ℝ)/(n:ℝ)^3 := by
  rw [dyckAreaScaledLaw_integral]
  have h (p:DyckAreaSized n):g (dyckAreaScaledVariable n p)=dyckAreaScaledVariable n p:=max_eq_left (dyckAreaScaledVariable_nonneg n p)
  simp_rw [h,dyckAreaScaledVariable,div_pow]
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hp:((n:ℝ)^(3/2:ℝ))^2=(n:ℝ)^3:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hnR.le]
    norm_num
  rw [hp,←Finset.sum_div]
  unfold dyckUniformMean
  push_cast
  ring

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_third (n:ℕ) :
    (∫ x,(g x)^3 ∂(dyckAreaScaledLaw n : Measure ℝ))=dyckAreaScaledCubeMean n := by
  rw [dyckAreaScaledLaw_integral]
  unfold dyckAreaScaledCubeMean
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  change (max (dyckAreaScaledVariable n p) 0)^3=_
  rw [max_eq_left (dyckAreaScaledVariable_nonneg n p)]

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_first_tendsto :
    Tendsto (fun n:ℕ=>∫ x,g x ∂(dyckAreaScaledLaw n : Measure ℝ)) atTop (𝓝 (Real.sqrt Real.pi)) := by
  refine dyckAreaMean_scaled_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (dyckAreaScaledLaw_first n hn).symm

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_second_tendsto :
    Tendsto (fun n:ℕ=>∫ x,(g x)^2 ∂(dyckAreaScaledLaw n : Measure ℝ)) atTop (𝓝 (10/3:ℝ)) := by
  refine dyckAreaSquareMean_scaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (dyckAreaScaledLaw_second n hn).symm

/-- Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_third_tendsto :
    Tendsto (fun n:ℕ=>∫ x,(g x)^3 ∂(dyckAreaScaledLaw n : Measure ℝ)) atTop (𝓝 (15*Real.sqrt Real.pi/4)) :=
  dyckAreaScaledCubeMean_tendsto.congr (fun n=>(dyckAreaScaledLaw_third n).symm)

/-- The actual finite laws are tight. Use the bounded first moment, true nonnegative support,
and Mathlib's measure-theoretic Markov inequality. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaScaledLaw_tight :
    IsTightMeasureSet (Set.range fun n:ℕ=>(dyckAreaScaledLaw n : Measure ℝ)) := by
  obtain ⟨B,hB⟩:=dyckAreaScaledLaw_first_tendsto.bddAbove_range
  let K:ℝ:=max B 0
  have hK:0≤K:=le_max_right _ _
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop:ε=∞
  · refine ⟨Icc (0:ℝ) 0,isCompact_Icc,?_⟩
    intro μ hμ
    rw [htop]
    exact le_top
  · have he:0<ε.toReal:=ENNReal.toReal_pos (ne_of_gt hε) htop
    let t:ℝ:=(K+1)/ε.toReal
    have ht:0<t:=by unfold t; positivity
    refine ⟨Icc (0:ℝ) t,isCompact_Icc,?_⟩
    rintro _ ⟨n,rfl⟩
    let μ := (dyckAreaScaledLaw n : Measure ℝ)
    have hn:∀ᵐ x∂μ,0≤x:=by
      rw [ae_iff]
      simpa only [not_le] using dyckAreaScaledLaw_Iio_zero n
    have hsub: (Icc (0:ℝ) t)ᶜ ≤ᵐ[μ] {x | ENNReal.ofReal t≤ENNReal.ofReal (g x)}:=by
      filter_upwards [hn] with x hx
      intro hxc
      have hxt:t<x:=by
        by_contra! hh
        exact hxc ⟨hx,hh⟩
      exact ENNReal.ofReal_le_ofReal (hxt.le.trans (le_max_left _ _))
    have hi:(∫⁻ x,ENNReal.ofReal (g x) ∂μ)=ENNReal.ofReal (∫ x,g x ∂μ):=
      (ofReal_integral_eq_lintegral_ofReal (dyckAreaScaledLaw_integrable n g) (ae_of_all _ fun x=>le_max_right _ _)).symm
    have hmean:(∫ x,g x ∂μ)≤K:=(hB ⟨n,rfl⟩).trans (le_max_left _ _)
    calc
      μ (Icc 0 t)ᶜ ≤ μ {x | ENNReal.ofReal t≤ENNReal.ofReal (g x)}:=measure_mono_ae hsub
      _ ≤ (∫⁻ x,ENNReal.ofReal (g x) ∂μ)/ENNReal.ofReal t :=
        meas_ge_le_lintegral_div (by fun_prop) (by simp [ht]) (by simp)
      _ ≤ ENNReal.ofReal K/ENNReal.ofReal t:=by rw [hi]; gcongr
      _ = ENNReal.ofReal (K/t):=(ENNReal.ofReal_div_of_pos ht).symm
      _ ≤ ε:=by
        rw [←ENNReal.ofReal_toReal htop]
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ ht).2
        unfold t
        field_simp [he.ne']
        linarith

/-- Nonnegative continuous integrands obey the Portmanteau lower bound, in actual
Bochner integral form when the sequence of finite-law integrals converges. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaWeakNonnegIntegral_le (u:ℕ→ℕ) (μ:ProbabilityMeasure ℝ)
    (hweak:Tendsto (fun i=>dyckAreaScaledLaw (u i)) atTop (𝓝 μ))
    (f:ℝ→ℝ) (hf:Continuous f) (h0:∀ x,0≤f x)
    (a:ℝ) (hseq:Tendsto (fun i:ℕ=>∫ x,f x ∂(dyckAreaScaledLaw (u i) : Measure ℝ)) atTop (𝓝 a)) :
    Integrable f (μ:Measure ℝ) ∧ (∫ x,f x ∂(μ:Measure ℝ))≤a := by
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μ:=(μ:Measure ℝ))
    (μs:=fun i=> (dyckAreaScaledLaw (u i):Measure ℝ)) hf h0
    (fun _ hG=>ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)
  have hseq' : Tendsto (fun i:ℕ=>∫⁻ x,ENNReal.ofReal (f x) ∂(dyckAreaScaledLaw (u i):Measure ℝ))
    atTop (𝓝 (ENNReal.ofReal a)):=by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hseq).congr ?_
    intro i
    exact ofReal_integral_eq_lintegral_ofReal (dyckAreaScaledLaw_integrable (u i) f) (ae_of_all _ h0)
  rw [hseq'.liminf_eq] at h
  have hi:Integrable f (μ:Measure ℝ):=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ h0)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have ha:0≤a:=ge_of_tendsto hseq (Eventually.of_forall fun i=>integral_nonneg h0)
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff ha).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  exact h

/-- Nonnegative positive-part powers of orders 1 and 2 are controlled also from below
by the third moment, using epsilon times the cube plus a finite constant and Portmanteau. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaWeakPower_eq (u:ℕ→ℕ) (hu:Tendsto u atTop atTop) (μ:ProbabilityMeasure ℝ)
    (hweak:Tendsto (fun i=>dyckAreaScaledLaw (u i)) atTop (𝓝 μ)) (k:ℕ) (hk:k=1∨k=2)
    (a:ℝ) (hlim:Tendsto (fun n:ℕ=>∫ x,(g x)^k ∂(dyckAreaScaledLaw n : Measure ℝ)) atTop (𝓝 a)) :
    Integrable (fun x=>(g x)^k) (μ:Measure ℝ) ∧ (∫ x,(g x)^k ∂(μ:Measure ℝ))=a := by
  have hcont:Continuous (fun x=>(g x)^k):=by fun_prop
  have h0:∀ x:ℝ,0≤(g x)^k:=fun x=>pow_nonneg (le_max_right _ _) _
  have h3cont:Continuous (fun x=>(g x)^3):=by fun_prop
  have h30:∀ x:ℝ,0≤(g x)^3:=fun x=>pow_nonneg (le_max_right _ _) _
  obtain ⟨hi,hupper⟩:=dyckAreaWeakNonnegIntegral_le u μ hweak _ hcont h0 a (hlim.comp hu)
  obtain ⟨hi3,h3upper⟩:=dyckAreaWeakNonnegIntegral_le u μ hweak _ h3cont h30
    (15*Real.sqrt Real.pi/4) (dyckAreaScaledLaw_third_tendsto.comp hu)
  let L:ℝ:=∫ x,(g x)^k ∂(μ:Measure ℝ)
  let M:ℝ:=∫ x,(g x)^3 ∂(μ:Measure ℝ)
  let c:ℝ:=15*Real.sqrt Real.pi/4
  have hc:0<c:=by unfold c; positivity
  have hM:0≤M:=integral_nonneg h30
  refine ⟨hi,le_antisymm hupper ?_⟩
  by_contra! hbad
  have hbad':L<a:=hbad
  let e:ℝ:=(a-L)/(2*c)
  have he:0<e:=div_pos (sub_pos.mpr hbad') (mul_pos (by norm_num) hc)
  let t:ℝ:=1+e⁻¹
  have ht:1≤t:=by unfold t; linarith [inv_nonneg.mpr he.le]
  have ht0:0<t:=lt_of_lt_of_le zero_lt_one ht
  have het:1≤e*t:=by unfold t; field_simp [he.ne']; linarith
  let D:ℝ:=t^2
  let F:ℝ→ℝ:=fun x=>e*(g x)^3+D-(g x)^k
  have hF:Continuous F:=by unfold F; fun_prop
  have hF0:∀ x,0≤F x:=by
    intro x
    have hy:0≤g x:=le_max_right _ _
    by_cases h:g x≤t
    · have hpow:(g x)^k≤D:=by
        rcases hk with rfl|rfl
        · simp only [pow_one]
          unfold D
          nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
        · exact pow_le_pow_left₀ hy h 2
      unfold F
      nlinarith [mul_nonneg he.le (pow_nonneg hy 3)]
    · have hyt:t<g x:=lt_of_not_ge h
      have hy1:1≤g x:=ht.trans hyt.le
      have hey:1≤e*g x:=het.trans (mul_le_mul_of_nonneg_left hyt.le he.le)
      have h2:(g x)^2≤e*(g x)^3:=by
        calc
          _ = 1*(g x)^2:=by ring
          _ ≤ (e*g x)*(g x)^2:=mul_le_mul_of_nonneg_right hey (sq_nonneg _)
          _ = _:=by ring
      have hk2:(g x)^k≤(g x)^2:=by
        rcases hk with rfl|rfl
        · simp only [pow_one]
          nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
        · exact le_rfl
      unfold F D
      linarith [sq_nonneg t]
  have hInt (ν:ProbabilityMeasure ℝ)
      (hki:Integrable (fun x=>(g x)^k) (ν:Measure ℝ))
      (h3i:Integrable (fun x=>(g x)^3) (ν:Measure ℝ)) :
      (∫ x,F x ∂(ν:Measure ℝ))=e*(∫ x,(g x)^3 ∂(ν:Measure ℝ))+D-(∫ x,(g x)^k ∂(ν:Measure ℝ)) := by
    unfold F
    have hsub:(∫ x,e*(g x)^3+D-(g x)^k ∂(ν:Measure ℝ))=
        (∫ x,e*(g x)^3+D ∂(ν:Measure ℝ))-(∫ x,(g x)^k ∂(ν:Measure ℝ)):=
      integral_sub ((h3i.const_mul e).add (integrable_const D)) hki
    have hadd:(∫ x,e*(g x)^3+D ∂(ν:Measure ℝ))=
        (∫ x,e*(g x)^3 ∂(ν:Measure ℝ))+(∫ _x:ℝ,D ∂(ν:Measure ℝ)):=
      integral_add (h3i.const_mul e) (integrable_const D)
    rw [hsub,hadd,integral_const_mul,integral_const]
    simp
  have hseq:Tendsto (fun i:ℕ=>∫ x,F x ∂(dyckAreaScaledLaw (u i):Measure ℝ)) atTop (𝓝 (e*c+D-a)):=by
    refine ((((dyckAreaScaledLaw_third_tendsto.comp hu).const_mul e).add (tendsto_const_nhds (x:=D))).sub (hlim.comp hu)).congr ?_
    intro i
    symm
    exact hInt _ (dyckAreaScaledLaw_integrable _ _) (dyckAreaScaledLaw_integrable _ _)
  have hFle:=(dyckAreaWeakNonnegIntegral_le u μ hweak F hF hF0 (e*c+D-a) hseq).2
  rw [hInt μ hi hi3] at hFle
  change e*M+D-L≤e*c+D-a at hFle
  have hec:e*c=(a-L)/2:=by unfold e; field_simp [hc.ne']
  nlinarith [mul_nonneg he.le hM]

/-- Every actual weak subsequential limit has nonnegative support, by the open-set
Portmanteau inequality. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaWeakLimit_support (u:ℕ→ℕ) (μ:ProbabilityMeasure ℝ)
    (hweak:Tendsto (fun i=>dyckAreaScaledLaw (u i)) atTop (𝓝 μ)) :
    (μ:Measure ℝ) (Iio 0)=0 := by
  have h:=ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak (isOpen_Iio (a:=(0:ℝ)))
  simp only [dyckAreaScaledLaw_Iio_zero,liminf_const] at h
  exact le_antisymm h bot_le

/-- Weak subsequential limits inherit the actual first and second moments and positive
variance. Positive parts agree almost everywhere with x under the proven support.
No uniqueness of the limit is asserted. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaWeakLimit_moments (u:ℕ→ℕ) (hu:Tendsto u atTop atTop)
    (μ:ProbabilityMeasure ℝ) (hweak:Tendsto (fun i=>dyckAreaScaledLaw (u i)) atTop (𝓝 μ)) :
    Integrable (fun x:ℝ=>x) (μ:Measure ℝ) ∧ Integrable (fun x:ℝ=>x^2) (μ:Measure ℝ) ∧
    (∫ x:ℝ,x ∂(μ:Measure ℝ))=Real.sqrt Real.pi ∧ (∫ x:ℝ,x^2 ∂(μ:Measure ℝ))=10/3 ∧
    (∫ x:ℝ,(x-Real.sqrt Real.pi)^2 ∂(μ:Measure ℝ))=10/3-Real.pi := by
  have h1lim:Tendsto (fun n:ℕ=>∫ x,(g x)^1 ∂(dyckAreaScaledLaw n : Measure ℝ)) atTop
      (𝓝 (Real.sqrt Real.pi)):=by simpa using dyckAreaScaledLaw_first_tendsto
  obtain ⟨h1i,h1⟩:=dyckAreaWeakPower_eq u hu μ hweak 1 (Or.inl rfl) _ h1lim
  obtain ⟨h2i,h2⟩:=dyckAreaWeakPower_eq u hu μ hweak 2 (Or.inr rfl) _ dyckAreaScaledLaw_second_tendsto
  have hs:∀ᵐ x∂(μ:Measure ℝ),0≤x:=by
    rw [ae_iff]
    simpa only [not_le] using dyckAreaWeakLimit_support u μ hweak
  have he: (fun x:ℝ=>x)=ᵐ[(μ:Measure ℝ)] (fun x:ℝ=>(g x)^1):=hs.mono fun x hx=>by simp [max_eq_left hx]
  have he2: (fun x:ℝ=>x^2)=ᵐ[(μ:Measure ℝ)] (fun x:ℝ=>(g x)^2):=hs.mono fun x hx=>by simp [max_eq_left hx]
  have hi1:=h1i.congr he.symm
  have hi2:=h2i.congr he2.symm
  have hm1: (∫ x:ℝ,x ∂(μ:Measure ℝ))=Real.sqrt Real.pi:=(integral_congr_ae he).trans h1
  have hm2: (∫ x:ℝ,x^2 ∂(μ:Measure ℝ))=10/3:=(integral_congr_ae he2).trans h2
  refine ⟨hi1,hi2,hm1,hm2,?_⟩
  have heq:(fun x:ℝ=>(x-Real.sqrt Real.pi)^2)=fun x=>x^2-2*Real.sqrt Real.pi*x+Real.pi:=by
    funext x
    nlinarith [Real.sq_sqrt Real.pi_nonneg]
  have hadd:(∫ x:ℝ,x^2-2*Real.sqrt Real.pi*x+Real.pi ∂(μ:Measure ℝ))=
      (∫ x:ℝ,x^2-2*Real.sqrt Real.pi*x ∂(μ:Measure ℝ))+(∫ _x:ℝ,Real.pi ∂(μ:Measure ℝ)):=
    integral_add (hi2.sub (hi1.const_mul _)) (integrable_const _)
  have hsub:(∫ x:ℝ,x^2-2*Real.sqrt Real.pi*x ∂(μ:Measure ℝ))=
      (∫ x:ℝ,x^2 ∂(μ:Measure ℝ))-(∫ x:ℝ,2*Real.sqrt Real.pi*x ∂(μ:Measure ℝ)):=
    integral_sub hi2 (hi1.const_mul _)
  rw [heq,hadd,hsub,integral_const_mul,integral_const,hm1,hm2]
  simp
  nlinarith [Real.sq_sqrt Real.pi_nonneg]

/-- Neither a weak limit nor its centered law can be a nondegenerate Gaussian:
their support has a finite lower bound, whereas every nondegenerate Gaussian has
positive mass in every lower open half-line. Math Workspace anchor: h-25ad3987ad864aca -/
theorem dyckAreaWeakLimit_not_gaussian (u:ℕ→ℕ) (μ:ProbabilityMeasure ℝ)
    (hweak:Tendsto (fun i=>dyckAreaScaledLaw (u i)) atTop (𝓝 μ))
    (m c:ℝ) (v:ℝ≥0) (hv:v≠0) :
    (Measure.map (fun x:ℝ=>x-c) (μ:Measure ℝ))≠gaussianReal m v := by
  intro he
  have hz:Measure.map (fun x:ℝ=>x-c) (μ:Measure ℝ) (Iio (-c))=0:=by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hs:(fun x:ℝ=>x-c) ⁻¹' Set.Iio (-c)=Set.Iio 0:=by
      ext x
      simp only [Set.mem_preimage,Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hs,dyckAreaWeakLimit_support u μ hweak]
  rw [he] at hz
  have hvz:(volume:Measure ℝ) (Iio (-c))=0:=(gaussianReal_absolutelyContinuous' m hv) hz
  simp at hvz

end
end MathLibrary.AnalyticCombinatorics
