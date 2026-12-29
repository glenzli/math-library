import MathLibrary.ApproximationTheory.NonuniformSampling
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues

namespace MathLibrary.ApproximationTheory.SamplingLeastSquares
open HigherJackson DyadicInverse NonuniformSampling Set MeasureTheory Topology
open scoped BigOperators
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev QFreq (n : ℕ) := ↥(hFreqs n)
abbrev QCoef (n : ℕ) := EuclideanSpace ℂ (QFreq n)
abbrev QData (ι : Type*) := EuclideanSpace ℂ ι

theorem q_card (n : ℕ) : (hFreqs n).card=2*n+1 := by
  unfold hFreqs
  rw [Int.card_Icc]
  omega

theorem q_freq_card (n : ℕ) : Fintype.card (QFreq n)=2*n+1 := by
  rw [Fintype.card_coe,q_card]

theorem q_fourier_abs (k : ℤ) (x : HCircle) : ‖hFourier k x‖=1 := by
  rw [fourier_apply,Circle.norm_coe]

def qEnergy (n : ℕ) (f : HFun) : ℝ := ∑ k∈hFreqs n, ‖fourierCoeff f k‖^2
def qNorm (n : ℕ) (f : HFun) : ℝ := Real.sqrt (qEnergy n f)

theorem q_energy_nonneg (n : ℕ) (f : HFun) : 0≤qEnergy n f :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem q_norm_sq (n : ℕ) (f : HFun) : qNorm n f^2=qEnergy n f :=
  Real.sq_sqrt (q_energy_nonneg n f)

theorem q_norm_continuous (G : SGrid) (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    qNorm n f=sNorm G (sLift f) := by
  unfold qNorm sNorm qEnergy
  rw [s_energy_parseval G n f hf]

theorem q_eval_bound_sq (n : ℕ) (f : HFun) (hf : f∈hTrig n) (x : HCircle) :
    ‖f x‖^2 ≤ (2*n+1:ℝ)*qEnergy n f := by
  have he : f x=∑ k∈hFreqs n,fourierCoeff f k*hFourier k x := by
    nth_rw 1 [d_trig_sum n f hf]
    simp [ContinuousMap.coe_sum,Finset.sum_apply,smul_eq_mul]
  have htri : ‖f x‖≤∑ k∈hFreqs n,‖fourierCoeff f k‖ := by
    rw [he]
    simpa only [norm_mul,q_fourier_abs,mul_one] using norm_sum_le (hFreqs n) (fun k=>fourierCoeff f k*hFourier k x)
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (hFreqs n) (fun _=> (1:ℝ)) (fun k=>‖fourierCoeff f k‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,q_card] at hcs
  push_cast at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

theorem q_eval_bound (n : ℕ) (f : HFun) (hf : f∈hTrig n) (x : HCircle) :
    ‖f x‖ ≤ Real.sqrt (2*n+1:ℝ)*qNorm n f := by
  have h:=q_eval_bound_sq n f hf x
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ)≤2*n+1),Real.sq_sqrt (q_energy_nonneg n f)]
  exact h

theorem q_sup_bound (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    ‖f‖≤Real.sqrt (2*n+1:ℝ)*qNorm n f :=
  (ContinuousMap.norm_le _ (by unfold qNorm; positivity)).2 (q_eval_bound n f hf)

def qSynthesize (n : ℕ) (c : QCoef n) : HFun :=
  ∑ k : QFreq n,c k • hFourier k.val

theorem q_synth_mem (n : ℕ) (c : QCoef n) : qSynthesize n c∈hTrig n :=
  (hTrig n).sum_mem fun k _=>(hTrig n).smul_mem _ (h_fourier_mem n k.val ((h_freqs_mem n k.val).mp k.property))

theorem q_synth_eval (n : ℕ) (c : QCoef n) (x : HCircle) :
    qSynthesize n c x = ∑ k : QFreq n,c k*hFourier k.val x := by
  simp [qSynthesize,ContinuousMap.coe_sum,Finset.sum_apply,smul_eq_mul]

theorem q_synth_coeff (n : ℕ) (c : QCoef n) (k : QFreq n) :
    fourierCoeff (qSynthesize n c) k.val=c k := by
  unfold qSynthesize
  rw [ContinuousMap.coe_sum,fourierCoeff.sum _ _ (fun j _=>((c j • hFourier j.val).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  simp only [Finset.sum_apply,ContinuousMap.coe_smul,fourierCoeff.const_smul,fourierCoeff_fourier,Pi.single_apply,smul_eq_mul]
  rw [Finset.sum_eq_single k (fun j _ hj=>by rw [if_neg (fun he=>hj (Subtype.ext he).symm),mul_zero]) (by simp)]
  simp

theorem q_synth_energy (n : ℕ) (c : QCoef n) : qEnergy n (qSynthesize n c)=‖c‖^2 := by
  rw [qEnergy,EuclideanSpace.norm_sq_eq,← Finset.sum_attach]
  exact Finset.sum_congr rfl fun k _=>by rw [q_synth_coeff]

theorem q_synth_norm (n : ℕ) (c : QCoef n) : qNorm n (qSynthesize n c)=‖c‖ := by
  rw [qNorm,q_synth_energy,Real.sqrt_sq (norm_nonneg _)]

def qCoefficients (n : ℕ) (f : HFun) : QCoef n :=
  WithLp.toLp 2 (fun k:QFreq n=>fourierCoeff f k.val)

theorem q_synth_recover (n : ℕ) (f : HFun) (hf : f∈hTrig n) :
    qSynthesize n (qCoefficients n f)=f := by
  rw [qSynthesize]
  have hs:=d_trig_sum n f hf
  rw [← Finset.sum_attach] at hs
  exact hs.symm

theorem q_synth_sub (n : ℕ) (a b : QCoef n) :
    qSynthesize n (a-b)=qSynthesize n a-qSynthesize n b := by
  simp only [qSynthesize,PiLp.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem q_synth_injective (n : ℕ) : Function.Injective (qSynthesize n) := by
  intro a b hab
  ext k
  rw [← q_synth_coeff n a k,← q_synth_coeff n b k,hab]

def qDirichlet (n : ℕ) (x : HCircle) : HFun :=
  qSynthesize n (WithLp.toLp 2 (fun k:QFreq n=>star (hFourier k.val x)))

theorem q_dirichlet_mem (n : ℕ) (x : HCircle) : qDirichlet n x∈hTrig n :=
  q_synth_mem _ _

theorem q_dirichlet_eval (n : ℕ) (x : HCircle) : qDirichlet n x x=(2*n+1:ℂ) := by
  rw [qDirichlet,q_synth_eval]
  have he (k : QFreq n) : star (hFourier k.val x)*hFourier k.val x=1 := by
    rw [mul_comm]
    change hFourier k.val x*(starRingEnd ℂ) (hFourier k.val x)=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,q_fourier_abs]
    norm_num
  simp only [he,Finset.sum_const,Finset.card_univ,q_freq_card,nsmul_eq_mul,mul_one]
  push_cast
  ring

theorem q_dirichlet_energy (n : ℕ) (x : HCircle) : qEnergy n (qDirichlet n x)=(2*n+1:ℝ) := by
  rw [qDirichlet,q_synth_energy,EuclideanSpace.norm_sq_eq]
  simp [q_card]

theorem q_dirichlet_nonzero (n : ℕ) (x : HCircle) : qDirichlet n x≠0 := by
  intro h
  have hh:=q_dirichlet_eval n x
  rw [h,ContinuousMap.zero_apply] at hh
  have hreal:=congrArg Complex.re hh
  simp at hreal
  have hp : 0<(2*(n:ℝ)+1) := by positivity
  linarith

theorem q_dirichlet_sharp (n : ℕ) (x : HCircle) :
    ‖qDirichlet n x‖=Real.sqrt (2*n+1:ℝ)*qNorm n (qDirichlet n x) := by
  apply le_antisymm (q_sup_bound n _ (q_dirichlet_mem n x))
  have h:= (qDirichlet n x).norm_coe_le_norm x
  rw [q_dirichlet_eval] at h
  have he : ‖(2*(n:ℂ)+1)‖=(2*n+1:ℝ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [he] at h
  rwa [qNorm,q_dirichlet_energy,← sq,Real.sq_sqrt (by positivity)]

def qNode (M j : ℕ) : HCircle := ((2*Real.pi*(j:ℝ)/(M:ℝ)):ℝ)

theorem q_full_parseval (M n : ℕ) (hM : 2*n<M) (f : HFun) (hf : f∈hTrig n) :
    (∑ j∈Finset.range M,‖f (qNode M j)‖^2)/(M:ℝ)=qEnergy n f := by
  by_cases h2:2≤M
  · have hh:=s_equal_sample_energy M n h2 hM f hf
    unfold sSampleEnergy at hh
    change (∑ j∈Finset.range M,sWeight (sEqual M h2) j*‖f (qNode M j)‖^2)=_ at hh
    simp_rw [s_equal_weights,← Finset.mul_sum] at hh
    simpa [div_eq_inv_mul,one_div,qEnergy] using hh
  · have hm : M=1 := by omega
    have hn : n=0 := by omega
    subst M
    subst n
    obtain ⟨c, rfl⟩ := d_zero_degree_const f hf
    have hfreq : hFreqs 0={0} := by decide
    simp only [qEnergy,hfreq,Finset.sum_singleton,qNode,Finset.range_one,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,smul_eq_mul,mul_one,Nat.cast_one,div_one]
    have hconst : (fun _ : HCircle=>c)=(c • (1:HFun):HCircle→ℂ) := by ext y; simp
    change ‖c‖^2=‖fourierCoeff (c • (1:HFun):HCircle→ℂ) 0‖^2
    rw [show (c • (1:HFun):HCircle→ℂ)=c • (hFourier 0 : HCircle→ℂ) by ext y;simp [hFourier],
      fourierCoeff.const_smul,fourierCoeff_fourier,Pi.single_eq_same,smul_eq_mul,mul_one]

def qDeletedEnergy (M j : ℕ) (f : HFun) : ℝ :=
  (∑ i∈(Finset.range M).erase j,‖f (qNode M i)‖^2)/(M:ℝ)

theorem q_deleted_identity (M n j : ℕ) (hM : 2*n<M) (hj:j<M)
    (f : HFun) (hf : f∈hTrig n) :
    qDeletedEnergy M j f=qEnergy n f-‖f (qNode M j)‖^2/(M:ℝ) := by
  have hs:=Finset.sum_erase_add (Finset.range M) (fun i=>‖f (qNode M i)‖^2) (Finset.mem_range.mpr hj)
  have he:=q_full_parseval M n hM f hf
  unfold qDeletedEnergy
  rw [← sub_eq_of_eq_add hs.symm,sub_div,he]

theorem q_deleted_lower (M n j : ℕ) (hM : 2*n<M) (hj:j<M)
    (f : HFun) (hf : f∈hTrig n) :
    (1-(2*n+1:ℝ)/(M:ℝ))*qEnergy n f≤qDeletedEnergy M j f := by
  rw [q_deleted_identity M n j hM hj f hf]
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hb:=div_le_div_of_nonneg_right (q_eval_bound_sq n f hf (qNode M j)) hm.le
  rw [show (2*n+1:ℝ)*qEnergy n f/(M:ℝ)=((2*n+1:ℝ)/(M:ℝ))*qEnergy n f by ring] at hb
  linarith

theorem q_deleted_attains (M n j : ℕ) (hM : 2*n<M) (hj:j<M) :
    ∃ f:HFun, f∈hTrig n ∧ f≠0 ∧
       qDeletedEnergy M j f=(1-(2*n+1:ℝ)/(M:ℝ))*qEnergy n f := by
  refine ⟨qDirichlet n (qNode M j),q_dirichlet_mem _ _,q_dirichlet_nonzero _ _,?_⟩
  rw [q_deleted_identity M n j hM hj _ (q_dirichlet_mem _ _),q_dirichlet_eval,q_dirichlet_energy]
  have he : ‖(2*(n:ℂ)+1)‖=(2*n+1:ℝ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [he]
  ring

theorem q_energy_pos (n : ℕ) (f : HFun) (hf : f∈hTrig n) (hz:f≠0) :
    0<qEnergy n f := by
  have h:=s_trig_norm_pos (sEqual 2 (by decide)) n f hf hz
  rw [← q_norm_continuous _ n f hf] at h
  rw [←q_norm_sq]
  positivity

/-- Math Workspace anchor: h-e9437ab99972b2e4
对任意 M≥D=2n+1、合法删点，保留原权重时精确最小能量比 1−D/M；该下界由真实平移 Dirichlet 核达到；M=D 时失去单射，M>D 时单射，重新归一权重的比例恰 M/(M−1)。 -/
theorem q_deleted_min_ratio (M n j : ℕ) (hM : 2*n<M) (hj:j<M) :
    IsLeast {r:ℝ | ∃ f:HFun, f∈hTrig n ∧ f≠0 ∧ r=qDeletedEnergy M j f/qEnergy n f}
      (1-(2*n+1:ℝ)/(M:ℝ)) := by
  constructor
  · obtain ⟨f,hf,hz,he⟩:=q_deleted_attains M n j hM hj
    exact ⟨f,hf,hz,by rw[he,mul_div_cancel_right₀ _ (q_energy_pos n f hf hz).ne']⟩
  · rintro r ⟨f,hf,hz,rfl⟩
    exact (le_div_iff₀ (q_energy_pos n f hf hz)).2 (q_deleted_lower _ _ _ hM hj f hf)

theorem q_deleted_renormalized (M j : ℕ) (hM : 1<M) (f:HFun) :
    (∑ i∈(Finset.range M).erase j,‖f (qNode M i)‖^2)/((M:ℝ)-1)=
      ((M:ℝ)/((M:ℝ)-1))*qDeletedEnergy M j f := by
  unfold qDeletedEnergy
  have hm : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  have hm1 : (M:ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (show M≠1 by omega))
  field_simp


section Fit
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem q_injective_of_lower (J : E→ₗ[ℂ] F) {a:ℝ} (ha:0<a)
    (h : ∀ x, a*‖x‖≤‖J x‖) : Function.Injective J := by
  intro u v huv
  have hh:=h (u-v)
  rw [map_sub,huv,sub_self,norm_zero] at hh
  have hh' : ‖u-v‖=0 := le_antisymm ((le_of_mul_le_mul_left (by simpa using hh) ha)) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hh')

def qFit (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (y:F) : E :=
  (LinearEquiv.ofInjective J hJ).symm (J.range.orthogonalProjection y)

theorem q_fit_apply (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (y:F) :
    J (qFit J hJ y)=J.range.starProjection y := by
  have h:= (LinearEquiv.ofInjective J hJ).apply_symm_apply (J.range.orthogonalProjection y)
  exact congrArg Subtype.val h

theorem q_fit_min (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (y:F) (c:E) :
    ‖J (qFit J hJ y)-y‖≤‖J c-y‖ := by
  rw [norm_sub_rev (J (qFit J hJ y)) y,q_fit_apply,J.range.starProjection_minimal,norm_sub_rev (J c) y]
  exact ciInf_le (show BddBelow (Set.range (fun x:J.range=>‖y-(x:F)‖)) from
    ⟨0,by rintro _ ⟨x,rfl⟩; positivity⟩) ⟨J c,LinearMap.mem_range_self _ _⟩

theorem q_fit_unique (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (y:F) (c:E)
    (hc : ∀ z, ‖J c-y‖≤‖J z-y‖) : c=qFit J hJ y := by
  apply hJ
  have hmin:=le_antisymm (hc (qFit J hJ y)) (q_fit_min J hJ y c)
  rw [norm_sub_rev (J c),norm_sub_rev (J (qFit J hJ y)),q_fit_apply,J.range.starProjection_minimal] at hmin
  have hor := (J.range.norm_eq_iInf_iff_inner_eq_zero (LinearMap.mem_range_self J c)).1 hmin
  rw [q_fit_apply]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self J c) hor).symm

theorem q_fit_exact (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (c:E) :
    qFit J hJ (J c)=c := by
  symm
  apply q_fit_unique
  intro z
  simp

theorem q_fit_difference (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (y:F) (c:E) :
    J (qFit J hJ y-c)=J.range.starProjection (y-J c) := by
  rw [map_sub,q_fit_apply,map_sub,(Submodule.starProjection_eq_self_iff (K := J.range)).2 (LinearMap.mem_range_self J c)]

theorem q_fit_error (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (y:F) (c:E)
    (a:ℝ) (ha:0<a) (h : ∀ x, a*‖x‖≤‖J x‖) :
    ‖qFit J hJ y-c‖≤‖y-J c‖/a := by
  apply (le_div_iff₀ ha).2
  rw [mul_comm]
  exact (h _).trans (by rw[q_fit_difference];exact J.range.norm_starProjection_apply_le _)

variable [FiniteDimensional ℂ E] [Nontrivial E]

omit [FiniteDimensional ℂ F] in
theorem q_optimal_lower_attains (J : E→ₗ[ℂ] F) (a:ℝ)
    (ha : IsGreatest {t:ℝ | ∀ x, t*‖x‖≤‖J x‖} a) :
    ∃ x:E, ‖x‖=1 ∧ ‖J x‖=a := by
  have hcont : Continuous (fun x:E=>‖J x‖) := (J.continuous_of_finiteDimensional).norm
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hcont.continuousOn
  have hv' : ‖v‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hv
  have hbound : ∀ x:E, ‖J v‖*‖x‖≤‖J x‖ := by
    intro x
    by_cases hx:x=0
    · simp [hx]
    · have hnx:0<‖x‖:=norm_pos_iff.mpr hx
      let u : E := ((‖x‖⁻¹:ℝ):ℂ) • x
      have hu : ‖u‖=1 := by
        unfold u
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnx),inv_mul_cancel₀ hnx.ne']
      have hus : u∈Metric.sphere (0:E) 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hu
      have h:=hmin hus
      change ‖J v‖≤‖J u‖ at h
      unfold u at h
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnx)] at h
      apply (le_div_iff₀ hnx).1
      simpa only [div_eq_mul_inv,mul_comm] using h
  refine ⟨v,hv',le_antisymm (ha.2 hbound) ?_⟩
  simpa [hv'] using ha.1 v

theorem q_worst_noise (J : E→ₗ[ℂ] F) (hJ : Function.Injective J) (c:E)
    (a r:ℝ) (ha:0<a) (hr:0≤r) (hopt:IsGreatest {t:ℝ|∀ x, t*‖x‖≤‖J x‖} a) :
    IsGreatest {s:ℝ | ∃ e:F, ‖e‖≤r ∧ s=‖qFit J hJ (J c+e)-c‖} (r/a) := by
  obtain ⟨v,hv,hvJ⟩:=q_optimal_lower_attains J a hopt
  let e:=J (((r/a:ℝ):ℂ) • v)
  have he : ‖e‖=r := by
    unfold e
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr ha.le),hvJ,div_mul_cancel₀ _ ha.ne']
  constructor
  · refine ⟨e,he.le,?_⟩
    rw [show J c+e=J (c+((r/a:ℝ):ℂ) • v) by simp [e],q_fit_exact,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr ha.le),hv,mul_one]
  · rintro x ⟨e',he',rfl⟩
    have hh:=q_fit_error J hJ (J c+e') c a ha hopt.1
    rw [add_sub_cancel_left] at hh
    exact hh.trans (div_le_div_of_nonneg_right he' ha.le)
end Fit

section Weighted
variable {ι : Type*} [Fintype ι]

def qSample (w:ι→ℝ) (θ:ι→HCircle) (f:HFun) : QData ι :=
  WithLp.toLp 2 (fun j=>((Real.sqrt (w j):ℝ):ℂ)*f (θ j))

theorem q_sample_norm_sq (w:ι→ℝ) (hw:∀j,0≤w j) (θ:ι→HCircle) (f:HFun) :
    ‖qSample w θ f‖^2=∑ j, w j*‖f (θ j)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change ‖((Real.sqrt (w j):ℝ):ℂ)*f (θ j)‖^2=_
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw j)]

theorem q_sample_sub (w:ι→ℝ) (θ:ι→HCircle) (f g:HFun) :
    qSample w θ (f-g)=qSample w θ f-qSample w θ g := by
  ext j
  change ((Real.sqrt (w j):ℝ):ℂ)*(f (θ j)-g (θ j))=_
  exact mul_sub _ _ _

theorem q_sample_sup (w : ι→ℝ) (hw : ∀j,0≤w j) (hsum : ∑ j,w j=1) (θ : ι→HCircle) (f : HFun) :
    ‖qSample w θ f‖≤‖f‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _)
  rw [q_sample_norm_sq w hw,← one_mul (‖f‖^2),← hsum,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm (θ j)) 2) (hw j)

def qJ (n:ℕ) (w:ι→ℝ) (θ:ι→HCircle) : QCoef n→ₗ[ℂ] QData ι where
  toFun c:=qSample w θ (qSynthesize n c)
  map_add' c d := by
    ext j
    change ((Real.sqrt (w j):ℝ):ℂ)*qSynthesize n (c+d) (θ j)=
      ((Real.sqrt (w j):ℝ):ℂ)*qSynthesize n c (θ j)+((Real.sqrt (w j):ℝ):ℂ)*qSynthesize n d (θ j)
    simp only [q_synth_eval,PiLp.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' k c := by
    ext j
    change ((Real.sqrt (w j):ℝ):ℂ)*qSynthesize n (k • c) (θ j)=k*(((Real.sqrt (w j):ℝ):ℂ)*qSynthesize n c (θ j))
    simp only [q_synth_eval,PiLp.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring

theorem q_J_apply (n:ℕ) (w:ι→ℝ) (θ:ι→HCircle) (c:QCoef n) :
    qJ n w θ c=qSample w θ (qSynthesize n c) := rfl

/-- Math Workspace anchor: h-d83b4bdb6c0ff9c0
真正的有限 Fourier 三角多项式、归一化连续能量和任意有限正权采样，在 α>0 的能量下界下，对任意数据有唯一最小二乘解；若 y=Jf+e，对任意 p₀，连续 L² 重建误差至多 (‖f−p₀‖∞+‖e‖w)/α。 -/
theorem q_weighted_ls (n:ℕ) (w:ι→ℝ) (θ:ι→HCircle) (hw:∀j,0≤w j) (hsum:∑ j,w j=1)
    (a:ℝ) (ha:0<a) (hL:∀ c, a*‖c‖≤‖qJ n w θ c‖) (f:HFun) (e:QData ι) :
    ∃! p:HFun, p∈hTrig n ∧
       (∀ q:HFun,q∈hTrig n→‖qSample w θ p-(qSample w θ f+e)‖≤‖qSample w θ q-(qSample w θ f+e)‖) ∧
       (∀ p₀:HFun,p₀∈hTrig n→qNorm n (p-p₀)≤(‖f-p₀‖+‖e‖)/a) := by
  let J := qJ n w θ
  let hJ:=q_injective_of_lower J ha hL
  let y := qSample w θ f+e
  let c := qFit J hJ y
  refine ⟨qSynthesize n c,⟨q_synth_mem n c,?_,?_⟩,?_⟩
  · intro q hq
    have hh:=q_fit_min J hJ y (qCoefficients n q)
    change ‖qSample w θ (qSynthesize n c)-y‖≤‖qSample w θ (qSynthesize n (qCoefficients n q))-y‖ at hh
    rwa [q_synth_recover n q hq] at hh
  · intro p₀ hp₀
    let c₀ := qCoefficients n p₀
    have he : qSynthesize n c₀=p₀ := q_synth_recover n p₀ hp₀
    rw [← he,←q_synth_sub,q_synth_norm,he]
    have hh:=q_fit_error J hJ y c₀ a ha hL
    change ‖c-c₀‖≤‖qSample w θ f+e-qSample w θ (qSynthesize n c₀)‖/a at hh
    rw [he] at hh
    apply hh.trans
    apply div_le_div_of_nonneg_right _ ha.le
    rw [add_sub_right_comm,←q_sample_sub]
    exact (norm_add_le _ _).trans (add_le_add_left (q_sample_sup w hw hsum θ (f-p₀)) _)
  · intro p hp
    obtain ⟨hpm,hmin,_⟩:=hp
    have h:=q_fit_unique J hJ y (qCoefficients n p) (fun z=>by
      change ‖qSample w θ (qSynthesize n (qCoefficients n p))-y‖≤‖qSample w θ (qSynthesize n z)-y‖
      rw [q_synth_recover n p hpm]
      exact hmin (qSynthesize n z) (q_synth_mem n z))
    rw [←q_synth_recover n p hpm,h]

/-- Math Workspace anchor: h-3a49563123ed9ff7
若存在 p₀ 且 ‖f−p₀‖∞≤E，则真实最小二乘解的一致误差 ≤ E+√(2n+1)/α·(E+‖e‖w)，真实 Dirichlet 核在 L² 到 sup 点值界取等号。 -/
theorem q_weighted_sup_error (n:ℕ) (w:ι→ℝ) (θ:ι→HCircle) (hw:∀j,0≤w j) (hsum:∑ j,w j=1)
    (a E:ℝ) (ha:0<a) (hL:∀ c,a*‖c‖≤‖qJ n w θ c‖) (f p₀:HFun)
    (hp₀:p₀∈hTrig n) (hE:‖f-p₀‖≤E) (e:QData ι)
    (p:HFun) (hp:p∈hTrig n)
    (hmin : ∀ q:HFun,q∈hTrig n→‖qSample w θ p-(qSample w θ f+e)‖≤‖qSample w θ q-(qSample w θ f+e)‖) :
    ‖p-f‖≤E+Real.sqrt (2*n+1:ℝ)/a*(E+‖e‖) := by
  obtain ⟨p',⟨hp',hm',her'⟩,_⟩:=q_weighted_ls n w θ hw hsum a ha hL f e
  let J:=qJ n w θ
  let hJ:=q_injective_of_lower J ha hL
  let y:=qSample w θ f+e
  have heq (q:HFun) (hq:q∈hTrig n)
      (hm : ∀ r:HFun,r∈hTrig n→‖qSample w θ q-y‖≤‖qSample w θ r-y‖) :
      q=qSynthesize n (qFit J hJ y) := by
    have h:=q_fit_unique J hJ y (qCoefficients n q) (fun z=>by
      change ‖qSample w θ (qSynthesize n (qCoefficients n q))-y‖≤‖qSample w θ (qSynthesize n z)-y‖
      rw [q_synth_recover n q hq]
      exact hm (qSynthesize n z) (q_synth_mem n z))
    rw [←q_synth_recover n q hq,h]
  have hpp : p=p' := (heq p hp hmin).trans (heq p' hp' hm').symm
  have hnorm:=her' p₀ hp₀
  rw [←hpp] at hnorm
  calc
    ‖p-f‖ ≤ ‖p-p₀‖+‖p₀-f‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (p-p₀) (p₀-f)
    _ ≤ Real.sqrt (2*n+1:ℝ)*qNorm n (p-p₀)+E := add_le_add
      (q_sup_bound n _ ((hTrig n).sub_mem hp hp₀)) (by rwa [norm_sub_rev])
    _ ≤ Real.sqrt (2*n+1:ℝ)*((E+‖e‖)/a)+E := add_le_add_left
      (mul_le_mul_of_nonneg_left (hnorm.trans (div_le_div_of_nonneg_right (add_le_add_left hE _) ha.le)) (Real.sqrt_nonneg _)) _
    _ = _ := by ring

end Weighted


theorem q_freq_nonempty (n:ℕ) : Nonempty (QFreq n) :=
  ⟨⟨0,(h_freqs_mem n 0).2 (by simp)⟩⟩

section Raw
variable {ι : Type*} [Fintype ι]

def qWeightData (w:ι→ℝ) (y:ι→ℂ) : QData ι :=
  WithLp.toLp 2 (fun j=>((Real.sqrt (w j):ℝ):ℂ)*y j)

def qUnweightData (w:ι→ℝ) (y:QData ι) : ι→ℂ :=
  fun j=>y j/((Real.sqrt (w j):ℝ):ℂ)

theorem q_weight_norm_sq (w:ι→ℝ) (hw:∀ j,0≤w j) (y:ι→ℂ) :
    ‖qWeightData w y‖^2=∑ j,w j*‖y j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change ‖((Real.sqrt (w j):ℝ):ℂ)*y j‖^2=_
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hw j)]

omit [Fintype ι] in
theorem q_weight_unweight (w:ι→ℝ) (hw:∀ j,0<w j) (y:QData ι) :
    qWeightData w (qUnweightData w y)=y := by
  ext j
  change (Real.sqrt (w j):ℂ)*(y j/(Real.sqrt (w j):ℂ))=y j
  have h : (Real.sqrt (w j):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (hw j)).ne'
  field_simp

theorem q_weight_add (w:ι→ℝ) (y z:ι→ℂ) :
    qWeightData w (y+z)=qWeightData w y+qWeightData w z := by
  ext j
  change _* (y j+z j)=_ *_+_ *_
  ring

omit [Fintype ι] in
theorem q_sample_raw (w:ι→ℝ) (θ:ι→HCircle) (f:HFun) :
    qSample w θ f=qWeightData w (fun j=>f (θ j)) := rfl

/-- Math Workspace anchor: h-5b178acee2ba55b3
对最优 α>0，任意精确多项式和噪声半径 r≥0，真实最小二乘重建的最坏 L² 误差恰为 r/α。 -/
theorem q_weighted_fit_optimal_noise (n:ℕ) (w:ι→ℝ) (θ:ι→HCircle) (hw:∀j,0<w j)
    (a r:ℝ) (ha:0<a) (hr:0≤r)
    (hopt:IsGreatest {t:ℝ|∀ c:QCoef n,t*‖c‖≤‖qJ n w θ c‖} a)
    (p₀:HFun) (hp₀:p₀∈hTrig n) :
    let J:=qJ n w θ
    let hJ:=q_injective_of_lower J ha hopt.1
    IsGreatest {s:ℝ | ∃ e:ι→ℂ, Real.sqrt (∑ j,w j*‖e j‖^2)≤r ∧
      s=qNorm n (qSynthesize n (qFit J hJ (qSample w θ p₀+qWeightData w e))-p₀)} (r/a) := by
  letI := q_freq_nonempty n
  let J:=qJ n w θ
  let hJ:=q_injective_of_lower J ha hopt.1
  let c₀:=qCoefficients n p₀
  have he : qSynthesize n c₀=p₀ := q_synth_recover n p₀ hp₀
  have h:=q_worst_noise J hJ c₀ a r ha hr hopt
  have hset : {s:ℝ | ∃ e:ι→ℂ, Real.sqrt (∑ j,w j*‖e j‖^2)≤r ∧
      s=qNorm n (qSynthesize n (qFit J hJ (qSample w θ p₀+qWeightData w e))-p₀)} =
      {s:ℝ | ∃ e:QData ι, ‖e‖≤r ∧ s=‖qFit J hJ (J c₀+e)-c₀‖} := by
    ext s
    have hw' : ∀j,0≤w j:=fun j=>(hw j).le
    have hnorm (e:ι→ℂ) : Real.sqrt (∑ j,w j*‖e j‖^2)=‖qWeightData w e‖ := by
      rw [←q_weight_norm_sq w hw',Real.sqrt_sq (norm_nonneg _)]
    have hJ₀ : J c₀=qSample w θ p₀ := by rw [q_J_apply,he]
    constructor
    · rintro ⟨e,he',rfl⟩
      refine ⟨qWeightData w e,by rwa[←hnorm],?_⟩
      rw [hJ₀,← he,← q_synth_sub,q_synth_norm,he]
    · rintro ⟨e,he',rfl⟩
      refine ⟨qUnweightData w e,by rwa[hnorm,q_weight_unweight w hw],?_⟩
      rw [q_weight_unweight w hw,hJ₀,←he,←q_synth_sub,q_synth_norm,he]
  change IsGreatest _ (r/a)
  rwa [hset]
end Raw

abbrev QRemaining (M j:ℕ) := ↥((Finset.range M).erase j)

def qDeletedJ (M n j:ℕ) : QCoef n→ₗ[ℂ] QData (QRemaining M j) :=
  qJ n (fun _=>1/(M:ℝ)) (fun i=>qNode M i.val)

theorem q_deletedJ_energy (M n j:ℕ) (c:QCoef n) :
    ‖qDeletedJ M n j c‖^2=qDeletedEnergy M j (qSynthesize n c) := by
  unfold qDeletedJ
  rw [q_J_apply,q_sample_norm_sq _ (fun _=>by positivity)]
  unfold qDeletedEnergy
  conv_rhs => rw [div_eq_inv_mul,Finset.mul_sum,← Finset.sum_attach]
  simp [one_div]

theorem q_deletedJ_lower (M n j:ℕ) (hM:2*n<M) (hj:j<M) (c:QCoef n) :
    Real.sqrt (1-(2*n+1:ℝ)/(M:ℝ))*‖c‖≤‖qDeletedJ M n j c‖ := by
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hratio : 0≤1-(2*n+1:ℝ)/(M:ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hm).2
    simp only [one_mul]
    exact_mod_cast (show 2*n+1≤M by omega)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt hratio,q_deletedJ_energy,←q_synth_energy]
  exact q_deleted_lower M n j hM hj _ (q_synth_mem n c)

theorem q_deletedJ_attains (M n j:ℕ) (hM:2*n<M) (hj:j<M) :
    ∃ c:QCoef n,c≠0 ∧ ‖qDeletedJ M n j c‖=Real.sqrt (1-(2*n+1:ℝ)/(M:ℝ))*‖c‖ := by
  obtain ⟨f,hf,hz,he⟩:=q_deleted_attains M n j hM hj
  let c := qCoefficients n f
  have hc : qSynthesize n c=f:=q_synth_recover n f hf
  refine ⟨c,?_,?_⟩
  · intro hc'
    apply hz
    rw [←hc,hc']
    simp [qSynthesize]
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hratio : 0≤1-(2*n+1:ℝ)/(M:ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hm).2
    simp only [one_mul]
    exact_mod_cast (show 2*n+1≤M by omega)
  apply le_antisymm _ (q_deletedJ_lower M n j hM hj c)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow,Real.sq_sqrt hratio,q_deletedJ_energy,←q_synth_energy,hc,he]

theorem q_deletedJ_optimal (M n j:ℕ) (hM:2*n<M) (hj:j<M) :
    IsGreatest {r:ℝ | ∀ c:QCoef n,r*‖c‖≤‖qDeletedJ M n j c‖}
      (Real.sqrt (1-(2*n+1:ℝ)/(M:ℝ))) := by
  constructor
  · exact q_deletedJ_lower M n j hM hj
  · intro r hr
    obtain ⟨c,hc,he⟩:=q_deletedJ_attains M n j hM hj
    have hh:=hr c
    rw [he] at hh
    exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hc)

theorem q_deleted_seven_eight (j:ℕ) (hj:j<8) :
    IsGreatest {r:ℝ | ∀ c:QCoef 3,r*‖c‖≤‖qDeletedJ 8 3 j c‖} (1/Real.sqrt 8) := by
  have h:=q_deletedJ_optimal 8 3 j (by decide) hj
  convert h using 1
  norm_num

theorem q_deleted_seven_singular (j:ℕ) (hj:j<7) : ¬ Function.Injective (qDeletedJ 7 3 j) := by
  obtain ⟨c,hc,h⟩:=q_deletedJ_attains 7 3 j (by decide) hj
  norm_num at h
  intro hi
  exact hc (hi (by rw[map_zero];exact h))

/-- Math Workspace anchor: h-9f195d3afed7e4a1
n=3 时，从8个等距节点删任意一点的最小增益恰为 1/√8，最小能量比1/8、噪声最坏放大√8；从7个删一点则不单射。 -/
theorem q_deleted_eight_noise (j:ℕ) (hj:j<8) (c:QCoef 3) (r:ℝ) (hr:0≤r) :
    let J:=qDeletedJ 8 3 j
    let hJ:=q_injective_of_lower J (by positivity : 0<1/Real.sqrt 8) (q_deleted_seven_eight j hj).1
    IsGreatest {s:ℝ | ∃ e:QData (QRemaining 8 j),‖e‖≤r ∧ s=‖qFit J hJ (J c+e)-c‖}
      (r*Real.sqrt 8) := by
  letI:=q_freq_nonempty 3
  have h:=q_worst_noise (qDeletedJ 8 3 j) (q_injective_of_lower _ (by positivity : 0<1/Real.sqrt 8) (q_deleted_seven_eight j hj).1)
    c (1/Real.sqrt 8) r (by positivity) hr (q_deleted_seven_eight j hj)
  simpa [div_div_eq_mul_div] using h


section GeneralSample
variable {ι : Type*} [Fintype ι]

theorem q_weighted_unique_anydata (n:ℕ) (w:ι→ℝ) (θ:ι→HCircle) (a:ℝ) (ha:0<a)
    (hL:∀ c,a*‖c‖≤‖qJ n w θ c‖) (y:ι→ℂ) :
    ∃! p:HFun,p∈hTrig n ∧ ∀ q:HFun,q∈hTrig n→
      ‖qWeightData w (fun j=>p (θ j)-y j)‖≤‖qWeightData w (fun j=>q (θ j)-y j)‖ := by
  let J:=qJ n w θ
  let hJ:=q_injective_of_lower J ha hL
  let z:=qWeightData w y
  let c:=qFit J hJ z
  have hres (p:HFun) : qWeightData w (fun j=>p (θ j)-y j)=qSample w θ p-z := by
    ext j
    change (Real.sqrt (w j):ℂ)*(p (θ j)-y j)=_
    exact mul_sub _ _ _
  refine ⟨qSynthesize n c,⟨q_synth_mem n c,?_⟩,?_⟩
  · intro q hq
    rw [hres,hres]
    have h:=q_fit_min J hJ z (qCoefficients n q)
    change ‖qSample w θ (qSynthesize n c)-z‖≤‖qSample w θ (qSynthesize n (qCoefficients n q))-z‖ at h
    rwa [q_synth_recover n q hq] at h
  · intro p hp
    obtain ⟨hp,hmin⟩:=hp
    have h:=q_fit_unique J hJ z (qCoefficients n p) (fun d=>by
      change ‖qSample w θ (qSynthesize n (qCoefficients n p))-z‖≤‖qSample w θ (qSynthesize n d)-z‖
      rw [q_synth_recover n p hp,←hres,←hres]
      exact hmin (qSynthesize n d) (q_synth_mem n d))
    exact (q_synth_recover n p hp).symm.trans (congrArg (qSynthesize n) h)
end GeneralSample


theorem q_interval_cs (f:HFun) (a b:ℝ) (hab:a≤b) :
    ‖∫ t in a..b,sLift f t‖^2≤(b-a)*(∫ t in a..b,‖sLift f t‖^2) := by
  let μ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ := by dsimp[μ];infer_instance
  have hL : MemLp (sLift f) 2 μ := by
    simpa [μ,uIoc_of_le hab] using s_lift_memLp a b f
  have h₁ : MemLp (fun _ : ℝ=> (1:ℝ)) 2 μ := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun t=>norm_nonneg (sLift f t))
    (ae_of_all _ fun _ : ℝ => (zero_le_one:0≤(1:ℝ)))
    (by simpa using hL.norm) (by simpa using h₁)
  simp only [mul_one,Real.rpow_two,one_pow,←Real.sqrt_eq_rpow] at hh
  change (∫ t in Ioc a b,‖sLift f t‖)≤
    Real.sqrt (∫ t in Ioc a b,‖sLift f t‖^2)*Real.sqrt (∫ _ in Ioc a b,(1:ℝ)) at hh
  simp only [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hh
  have hnorm:= (intervalIntegral.norm_integral_le_integral_norm (f:=sLift f) hab).trans hh
  have hnon := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hab (fun t=>sq_nonneg ‖sLift f t‖)
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [mul_pow,Real.sq_sqrt hnon,Real.sq_sqrt (sub_nonneg.mpr hab),mul_comm] at hs

theorem q_jitter_local (n:ℕ) (f:HFun) (hf:f∈hTrig n) (x d a b:ℝ)
    (ha:a≤min x (x+d)) (hb:max x (x+d)≤b) (η:ℝ) (hd:|d|≤η) :
    ‖sLift f (x+d)-sLift f x‖^2 ≤ η*(∫ t in a..b,‖sLift (sDeriv n f) t‖^2) := by
  let u:=min x (x+d)
  let v:=max x (x+d)
  have huv:u≤v:=min_le_max
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _=>s_deriv_eval n f hf t) ((s_lift_cont (sDeriv n f)).intervalIntegrable (μ:=volume) u v)
  have hdiff : ‖sLift f (x+d)-sLift f x‖=‖sLift f v-sLift f u‖ := by
    by_cases hx:x≤x+d
    · simp [u,v,min_eq_left hx,max_eq_right hx]
    · simp [u,v,min_eq_right (le_of_not_ge hx),max_eq_left (le_of_not_ge hx),norm_sub_rev]
  rw [hdiff,←hFTC]
  have hcs:=q_interval_cs (sDeriv n f) u v huv
  have hlen : v-u=|d| := by
    by_cases h:0≤d
    · simp [v,u,max_eq_right (by linarith : x≤x+d),min_eq_left (by linarith : x≤x+d),abs_of_nonneg h]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      dsimp[v,u]
      rw [max_eq_left (by linarith : x+d≤x),min_eq_right (by linarith : x+d≤x)]
      ring
  have hmono:=intervalIntegral.integral_mono_interval ha huv hb
    (ae_of_all _ fun t=>sq_nonneg ‖sLift (sDeriv n f) t‖)
    (((s_lift_cont (sDeriv n f)).norm.pow 2).intervalIntegrable (μ:=volume) a b)
  exact hcs.trans (mul_le_mul (by rwa[hlen]) hmono
    (intervalIntegral.integral_nonneg_of_forall huv (fun t=>sq_nonneg ‖sLift (sDeriv n f) t‖)) ((abs_nonneg d).trans hd))

def qCenter (M j:ℕ) : ℝ := 2*Real.pi*(j:ℝ)/(M:ℝ)
def qLeft (M j:ℕ) : ℝ := qCenter M j-Real.pi/(M:ℝ)

theorem q_left_succ (M j:ℕ) (_hM:0<M) : qLeft M (j+1)=qCenter M j+Real.pi/(M:ℝ) := by
  unfold qLeft qCenter
  push_cast
  ring

def qShiftGrid (M:ℕ) (hM:2≤M) : SGrid where
  M:=M
  size:=hM
  theta:=qLeft M
  ordered j _ := by
    rw [q_left_succ M j (by omega)]
    unfold qLeft
    have h : 0<Real.pi/(M:ℝ) := div_pos Real.pi_pos (by exact_mod_cast (show 0<M by omega))
    linarith
  wrap:=by
    unfold qLeft qCenter
    have hm : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
    simp
    field_simp
    ring

theorem q_jitter_sq (M n:ℕ) (hM:2*n<M) (η:ℝ) (hη:0≤η) (hηM:η≤Real.pi/(M:ℝ))
    (δ:ℕ→ℝ) (hδ:∀j<M,|δ j|≤η) (f:HFun) (hf:f∈hTrig n) :
    (∑ j∈Finset.range M,‖sLift f (qCenter M j+δ j)-sLift f (qCenter M j)‖^2)/(M:ℝ)≤
      (n:ℝ)^2*(2*Real.pi*η/(M:ℝ))*qEnergy n f := by
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  by_cases h2:2≤M
  · let G:=qShiftGrid M h2
    let g:=fun t:ℝ=>‖sLift (sDeriv n f) t‖^2
    have hg : Continuous g := (s_lift_cont (sDeriv n f)).norm.pow 2
    have hloc (j:ℕ) (hj:j<M) :
        ‖sLift f (qCenter M j+δ j)-sLift f (qCenter M j)‖^2≤η*(∫ t in G.theta j..G.theta (j+1),g t) := by
      refine q_jitter_local n f hf _ _ _ _ ?_ ?_ η (hδ j hj)
      · change qLeft M j≤min (qCenter M j) (qCenter M j+δ j)
        simp only [qLeft,le_min_iff]
        have hδ' := (abs_le.mp (hδ j hj)).1
        constructor <;> linarith
      · change max (qCenter M j) (qCenter M j+δ j)≤qLeft M (j+1)
        rw [q_left_succ M j (by omega),max_le_iff]
        have hδ' := (abs_le.mp (hδ j hj)).2
        constructor <;> linarith
    have hs := Finset.sum_le_sum (fun j hj=>hloc j (Finset.mem_range.mp hj))
    rw [←Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals (a:=G.theta) (fun j _=>hg.intervalIntegrable (μ:=volume) _ _)] at hs
    have he : (∫ t in G.theta 0..G.theta G.M,g t)=2*Real.pi*sEnergy G (deriv (sLift f)) := by
      unfold sEnergy
      rw [show deriv (sLift f)=sLift (sDeriv n f) from funext fun t=>(s_deriv_eval n f hf t).deriv]
      change _=2*Real.pi*((2*Real.pi)⁻¹*_)
      rw [←mul_assoc,mul_inv_cancel₀ (by positivity : 2*Real.pi≠0),one_mul]
    change (∑ j∈Finset.range M,_)≤η*(∫ t in G.theta 0..G.theta G.M,g t) at hs
    rw [he] at hs
    have hd:=s_deriv_energy G n f hf
    rw [s_energy_parseval G n f hf] at hd
    have hd' := mul_le_mul_of_nonneg_left hd (show 0≤η*(2*Real.pi) by positivity)
    have hsum := div_le_div_of_nonneg_right hs hm.le
    calc
      _ ≤ η*(2*Real.pi*sEnergy G (deriv (sLift f)))/(M:ℝ) := hsum
      _ ≤ η*(2*Real.pi*((n:ℝ)^2*qEnergy n f))/(M:ℝ) := by
        apply div_le_div_of_nonneg_right _ hm.le
        unfold qEnergy
        calc
          _ = (η*(2*Real.pi))*sEnergy G (deriv (sLift f)) := by ring
          _ ≤ (η*(2*Real.pi))*((n:ℝ)^2*∑ k∈hFreqs n,‖fourierCoeff f k‖^2) := hd'
          _ = _ := by ring
      _ = _ := by ring
  · have h0:n=0:=by omega
    subst n
    obtain ⟨c,rfl⟩ := d_zero_degree_const f hf
    simp [sLift]

def qJitterEps (M n:ℕ) (η:ℝ) : ℝ := (n:ℝ)*Real.sqrt (2*Real.pi*η/(M:ℝ))

def qUniform (M n:ℕ) : QCoef n→ₗ[ℂ] QData (Fin M) :=
  qJ n (fun _=>1/(M:ℝ)) (fun j=>qNode M j.val)

def qJitter (M n:ℕ) (δ:ℕ→ℝ) : QCoef n→ₗ[ℂ] QData (Fin M) :=
  qJ n (fun _=>1/(M:ℝ)) (fun j=>((qCenter M j.val+δ j.val):ℝ))

theorem q_uniform_norm (M n:ℕ) (hM:2*n<M) (c:QCoef n) :
    ‖qUniform M n c‖=‖c‖ := by
  have hh:=q_full_parseval M n hM (qSynthesize n c) (q_synth_mem n c)
  rw[q_synth_energy] at hh
  have he : ‖qUniform M n c‖^2=‖c‖^2 := by
    rw [qUniform,q_J_apply,q_sample_norm_sq _ (fun _=>by positivity),Fin.sum_univ_eq_sum_range (fun j:ℕ=>(1/(M:ℝ))*‖qSynthesize n c (qNode M j)‖^2)]
    simp only [←Finset.mul_sum,one_div]
    simpa only [div_eq_inv_mul] using hh
  exact le_antisymm
    (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _) he.le)
    (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _) he.symm.le)

/-- Math Workspace anchor: h-7742bbf3bb52f9ec
M>2n 等距节点抖动 |δ_j|≤η≤π/M、保留旧权重 1/M，真实采样差范数 ≤ n√(2πη/M) 连续 L² 范数，扰动后两侧界 1±ε。 -/
theorem q_jitter_perturbation (M n:ℕ) (hM:2*n<M) (η:ℝ) (hη:0≤η) (hηM:η≤Real.pi/(M:ℝ))
    (δ:ℕ→ℝ) (hδ:∀j<M,|δ j|≤η) (c:QCoef n) :
    ‖qJitter M n δ c-qUniform M n c‖≤qJitterEps M n η*‖c‖ := by
  have hs:=q_jitter_sq M n hM η hη hηM δ hδ _ (q_synth_mem n c)
  rw [q_synth_energy] at hs
  have he : ‖qJitter M n δ c-qUniform M n c‖^2 =
      (∑ j∈Finset.range M,‖sLift (qSynthesize n c) (qCenter M j+δ j)-sLift (qSynthesize n c) (qCenter M j)‖^2)/(M:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold qJitter qUniform
    simp only [q_J_apply]
    have hpoint (j:Fin M) :
        ‖(qSample (fun _=>1/(M:ℝ)) (fun i:Fin M=>((qCenter M i.val+δ i.val):ℝ)) (qSynthesize n c) -
            qSample (fun _=>1/(M:ℝ)) (fun i:Fin M=>qNode M i.val) (qSynthesize n c)) j‖^2 =
          (1/(M:ℝ))*‖sLift (qSynthesize n c) (qCenter M j.val+δ j.val)-sLift (qSynthesize n c) (qCenter M j.val)‖^2 := by
      change ‖(Real.sqrt (1/(M:ℝ)):ℂ)*sLift (qSynthesize n c) (qCenter M j.val+δ j.val) -
        (Real.sqrt (1/(M:ℝ)):ℂ)*sLift (qSynthesize n c) (qCenter M j.val)‖^2=_
      rw [←mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
    simp_rw [hpoint]
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>(1/(M:ℝ))*‖sLift (qSynthesize n c) (qCenter M j+δ j)-sLift (qSynthesize n c) (qCenter M j)‖^2),←Finset.mul_sum]
    ring
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by unfold qJitterEps;positivity)
  rw [he,qJitterEps,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact hs

theorem q_jitter_frame (M n:ℕ) (hM:2*n<M) (η:ℝ) (hη:0≤η) (hηM:η≤Real.pi/(M:ℝ))
    (δ:ℕ→ℝ) (hδ:∀j<M,|δ j|≤η) (c:QCoef n) :
    (1-qJitterEps M n η)*‖c‖≤‖qJitter M n δ c‖ ∧
      ‖qJitter M n δ c‖≤(1+qJitterEps M n η)*‖c‖ := by
  have h:=q_jitter_perturbation M n hM η hη hηM δ hδ c
  have hl:=norm_le_insert' (qUniform M n c) (qJitter M n δ c)
  have hu:=norm_le_insert' (qJitter M n δ c) (qUniform M n c)
  rw [norm_sub_rev (qUniform M n c),q_uniform_norm M n hM c] at hl
  rw [q_uniform_norm M n hM c] at hu
  constructor <;> nlinarith

theorem q_jitter_example :
    (1/(32*Real.pi))<Real.pi/16 ∧ qJitterEps 16 4 (1/(32*Real.pi))=1/4 := by
  constructor
  · apply (div_lt_iff₀ (by positivity : 0<32*Real.pi)).2
    nlinarith [Real.pi_gt_three]
  · change (4:ℝ)*Real.sqrt (2*Real.pi*(1/(32*Real.pi))/16)=1/4
    rw [show 2*Real.pi*(1/(32*Real.pi))/16=(1/16:ℝ)^2 by field_simp [Real.pi_ne_zero];ring,Real.sqrt_sq (by norm_num : (0:ℝ)≤1/16)]
    norm_num

/-- Math Workspace anchor: h-372ed5d982c89bc5
n=4、M=16、η=1/(32π) 满足严格短弧条件，ε=1/4，保证下界3/4、上界5/4，读数噪声放大≤4/3；真实正规方程 Gram 条件数≤(5/3)²。 -/
theorem q_jitter_example_bounds (δ:ℕ→ℝ) (hδ:∀j<16,|δ j|≤1/(32*Real.pi)) (c:QCoef 4) :
    (3/4:ℝ)*‖c‖≤‖qJitter 16 4 δ c‖ ∧ ‖qJitter 16 4 δ c‖≤(5/4:ℝ)*‖c‖ := by
  have h:=q_jitter_frame 16 4 (by decide) (1/(32*Real.pi)) (by positivity)
    (by exact_mod_cast q_jitter_example.1.le) δ hδ c
  rw [q_jitter_example.2] at h
  norm_num at h ⊢
  exact h

theorem q_jitter_example_noise (δ:ℕ→ℝ) (hδ:∀j<16,|δ j|≤1/(32*Real.pi))
    (p:QCoef 4) (e:QData (Fin 16)) :
    let J:=qJitter 16 4 δ
    let hJ:=q_injective_of_lower J (by norm_num : 0<(3/4:ℝ)) (fun c=>(q_jitter_example_bounds δ hδ c).1)
    ‖qFit J hJ (J p+e)-p‖≤(4/3:ℝ)*‖e‖ := by
  let J:=qJitter 16 4 δ
  let hJ:=q_injective_of_lower J (by norm_num : 0<(3/4:ℝ)) (fun c=>(q_jitter_example_bounds δ hδ c).1)
  have h:=q_fit_error J hJ (J p+e) p (3/4) (by norm_num) (fun c=>(q_jitter_example_bounds δ hδ c).1)
  rw [add_sub_cancel_left] at h
  convert h using 1
  ring


section Spectrum
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem q_gram_eigen_bounds (J:E→ₗ[ℂ] F) (a b:ℝ) (ha:0<a)
    (hL:∀x,a*‖x‖≤‖J x‖) (hU:∀x,‖J x‖≤b*‖x‖)
    (i:Fin (Module.finrank ℂ E)) :
    a^2≤J.isSymmetric_adjoint_comp_self.eigenvalues rfl i ∧
      J.isSymmetric_adjoint_comp_self.eigenvalues rfl i≤b^2 := by
  let S:=J.isSymmetric_adjoint_comp_self
  let v:=S.eigenvectorBasis rfl i
  let lam:=S.eigenvalues rfl i
  have hv : ‖v‖=1 := (S.eigenvectorBasis rfl).norm_eq_one i
  have he : J.adjoint (J v)=(lam:ℂ) • v := S.apply_eigenvectorBasis rfl i
  have hh:=LinearMap.adjoint_inner_right J v (J v)
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hv] at hh
  have hr:=congrArg Complex.re hh
  simp [←Complex.ofReal_pow] at hr
  have h₁:=hL v
  have h₂:=hU v
  rw [hv,mul_one] at h₁ h₂
  constructor
  · exact (pow_le_pow_left₀ ha.le h₁ 2).trans_eq hr.symm
  · exact hr.trans_le (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)

theorem q_singular_bounds (J:E→ₗ[ℂ] F) (a b:ℝ) (ha:0<a)
    (hL:∀x,a*‖x‖≤‖J x‖) (hU:∀x,‖J x‖≤b*‖x‖)
    (i:Fin (Module.finrank ℂ E)) :
    a≤J.singularValues i ∧ J.singularValues i≤b := by
  have hh:=q_gram_eigen_bounds J a b ha hL hU i
  rw [←J.sq_singularValues_fin rfl i] at hh
  refine ⟨le_of_pow_le_pow_left₀ two_ne_zero (J.singularValues_nonneg i) hh.1,?_⟩
  have hb : 0≤b := by
    let v:=J.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i
    have hv : ‖v‖=1 := (J.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).norm_eq_one i
    have h:=hU v
    rw [hv,mul_one] at h
    exact (norm_nonneg _).trans h
  exact le_of_pow_le_pow_left₀ two_ne_zero hb hh.2

/-- Math Workspace anchor: h-2fd656aa75d4aed2
带权行变换后的真实 Fourier 样本映射，全部正奇异值在 [α,β]；真实 Gram 自伴算子的特征值在 [α²,β²]；Gram 条件数是样本映射条件数的平方。 -/
theorem q_condition_ratios (J:E→ₗ[ℂ] F) (a b:ℝ) (ha:0<a)
    (hL:∀x,a*‖x‖≤‖J x‖) (hU:∀x,‖J x‖≤b*‖x‖)
    (i j:Fin (Module.finrank ℂ E)) :
    J.isSymmetric_adjoint_comp_self.eigenvalues rfl i/J.isSymmetric_adjoint_comp_self.eigenvalues rfl j=
      (J.singularValues i/J.singularValues j)^2 ∧
    J.singularValues i/J.singularValues j≤b/a ∧
    J.isSymmetric_adjoint_comp_self.eigenvalues rfl i/J.isSymmetric_adjoint_comp_self.eigenvalues rfl j≤(b/a)^2 := by
  have hi:=q_singular_bounds J a b ha hL hU i
  have hj:=q_singular_bounds J a b ha hL hU j
  have hjp:=ha.trans_le hj.1
  rw [←J.sq_singularValues_fin rfl i,←J.sq_singularValues_fin rfl j,←div_pow]
  refine ⟨rfl,?_,?_⟩
  · exact div_le_div_of_nonneg_left (J.singularValues_nonneg i) ha hj.1 |>.trans (div_le_div_of_nonneg_right hi.2 ha.le)
  · apply pow_le_pow_left₀ (div_nonneg (J.singularValues_nonneg i) hjp.le) _ 2
    exact div_le_div_of_nonneg_left (J.singularValues_nonneg i) ha hj.1 |>.trans (div_le_div_of_nonneg_right hi.2 ha.le)
end Spectrum

theorem q_jitter_example_condition (δ:ℕ→ℝ) (hδ:∀j<16,|δ j|≤1/(32*Real.pi))
    (i j:Fin (Module.finrank ℂ (QCoef 4))) :
    let J:=qJitter 16 4 δ
    J.isSymmetric_adjoint_comp_self.eigenvalues rfl i/J.isSymmetric_adjoint_comp_self.eigenvalues rfl j≤(5/3:ℝ)^2 := by
  have h:=q_condition_ratios (qJitter 16 4 δ) (3/4) (5/4) (by norm_num)
    (fun c=>(q_jitter_example_bounds δ hδ c).1) (fun c=>(q_jitter_example_bounds δ hδ c).2) i j
  norm_num at h ⊢
  exact h.2.2


theorem q_source_lower_iff {ι:Type*} [Fintype ι] (n:ℕ) (w:ι→ℝ) (θ:ι→HCircle) (a:ℝ) :
    (∀ c:QCoef n,a*‖c‖≤‖qJ n w θ c‖) ↔
      ∀ p:HFun,p∈hTrig n→a*qNorm n p≤‖qSample w θ p‖ := by
  constructor
  · intro h p hp
    have hh:=h (qCoefficients n p)
    rw [q_J_apply,q_synth_recover n p hp] at hh
    rw [←q_synth_norm n (qCoefficients n p),q_synth_recover n p hp] at hh
    exact hh
  · intro h c
    rw [←q_synth_norm n c,q_J_apply]
    exact h _ (q_synth_mem n c)

open scoped InnerProductSpace

def qRow (n:ℕ) (x:HCircle) : QCoef n :=
  WithLp.toLp 2 (fun k:QFreq n=>star (hFourier k.val x))

def qKernel (n:ℕ) (x:HCircle) : ℂ := ∑ k∈hFreqs n,hFourier k x

theorem q_row_inner (n:ℕ) (x:HCircle) (c:QCoef n) :
    inner ℂ (qRow n x) c=qSynthesize n c x := by
  rw [q_synth_eval,EuclideanSpace.inner_eq_star_dotProduct]
  simp [qRow,dotProduct]

theorem q_row_norm (n:ℕ) (x:HCircle) : ‖qRow n x‖^2=(2*n+1:ℝ) := by
  have h:=q_dirichlet_energy n x
  rwa [qDirichlet,q_synth_energy] at h

theorem q_row_inner_self (n:ℕ) (x:HCircle) : inner ℂ (qRow n x) (qRow n x)=(2*n+1:ℂ) := by
  rw [q_row_inner]
  exact q_dirichlet_eval n x

theorem q_row_cross (n:ℕ) (x y:HCircle) :
    inner ℂ (qRow n x) (qRow n y)=qKernel n (x-y) := by
  rw [q_row_inner,q_synth_eval,qKernel]
  conv_rhs => rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro k _
  change star (hFourier k.val y)*hFourier k.val x=hFourier k.val (x-y)
  rw [mul_comm,sub_eq_add_neg,h_fourier_arg_add]
  congr 1
  simp only [fourier_apply,zsmul_neg]
  simpa only [fourier_apply] using (fourier_neg' (n:=k.val) (x:=y)).symm

theorem q_row_cross_swap (n:ℕ) (x y:HCircle) :
    inner ℂ (qRow n y) (qRow n x)=star (qKernel n (x-y)) := by
  rw [←q_row_cross]
  exact (inner_conj_symm _ _).symm

def qPairCombo (n:ℕ) (x y:HCircle) (a b:ℂ) : QCoef n :=
  a • qRow n x+b • qRow n y

theorem q_pair_combo_inner (n:ℕ) (x y:HCircle) (a b:ℂ) :
    ‖qPairCombo n x y a b‖^2=
      (2*n+1:ℝ)*(‖a‖^2+‖b‖^2)+2*(star a*b*qKernel n (x-y)).re := by
  let z:=star a*b*qKernel n (x-y)
  have h : inner ℂ (qPairCombo n x y a b) (qPairCombo n x y a b)=
      ((2*n+1:ℝ)*(‖a‖^2+‖b‖^2):ℝ)+(z+star z) := by
    unfold qPairCombo
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      q_row_inner_self,q_row_cross n x y,q_row_cross_swap n x y]
    have ha : a*star a=(‖a‖^2:ℝ) := by
      change a*(starRingEnd ℂ) a=_
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have hb : b*star b=(‖b‖^2:ℝ) := by
      change b*(starRingEnd ℂ) b=_
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    unfold z
    simp only [star_mul,star_star,starRingEnd_apply]
    push_cast at ha hb ⊢
    linear_combination (2*(n:ℂ)+1)*ha+(2*(n:ℂ)+1)*hb
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),h]
  change (2*n+1:ℝ)*(‖a‖^2+‖b‖^2)+(z.re+z.re)=_
  unfold z
  ring

theorem q_pair_combo_bound (n:ℕ) (x y:HCircle) (a b:ℂ) :
    ‖qPairCombo n x y a b‖^2≤
      ((2*n+1:ℝ)+‖qKernel n (x-y)‖)*(‖a‖^2+‖b‖^2) := by
  rw [q_pair_combo_inner]
  have h:=Complex.re_le_norm (star a*b*qKernel n (x-y))
  rw [norm_mul,norm_mul,norm_star] at h
  have hab:2*‖a‖*‖b‖≤‖a‖^2+‖b‖^2 := by nlinarith [sq_nonneg (‖a‖-‖b‖)]
  have hh:=mul_le_mul_of_nonneg_right hab (norm_nonneg (qKernel n (x-y)))
  nlinarith

theorem q_two_eval_upper (n:ℕ) (x y:HCircle) (c:QCoef n) :
    ‖qSynthesize n c x‖^2+‖qSynthesize n c y‖^2≤
      ((2*n+1:ℝ)+‖qKernel n (x-y)‖)*‖c‖^2 := by
  let a:=qSynthesize n c x
  let b:=qSynthesize n c y
  let S:=‖a‖^2+‖b‖^2
  let K:ℝ:=(2*n+1:ℝ)+‖qKernel n (x-y)‖
  have hI : inner ℂ (qPairCombo n x y a b) c=(S:ℂ) := by
    unfold qPairCombo
    rw [inner_add_left,inner_smul_left,inner_smul_left,q_row_inner,q_row_inner]
    change star a*a+star b*b=(S:ℂ)
    have he (z:ℂ) : star z*z=(‖z‖^2:ℝ) := by
      rw [mul_comm]
      change z*(starRingEnd ℂ) z=_
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [he,he]
    exact (Complex.ofReal_add _ _).symm
  have h:=norm_inner_le_norm (𝕜:=ℂ) (qPairCombo n x y a b) c
  rw [hI,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold S; positivity)] at h
  have hsq:=pow_le_pow_left₀ (by unfold S;positivity) h 2
  rw [mul_pow] at hsq
  have hB := mul_le_mul_of_nonneg_right (q_pair_combo_bound n x y a b) (sq_nonneg ‖c‖)
  change S≤K*‖c‖^2
  by_cases h0:S=0
  · rw [h0]
    unfold K
    positivity
  · have hp:0<S:=lt_of_le_of_ne (by unfold S; positivity) (Ne.symm h0)
    have hh : S^2≤K*S*‖c‖^2 := hsq.trans hB
    have hh' : S*S≤(K*‖c‖^2)*S := by nlinarith only [hh]
    exact le_of_mul_le_mul_right hh' hp

def qPhase (z:ℂ) : ℂ := if z=0 then 1 else star z/(‖z‖:ℂ)

theorem q_phase_norm (z:ℂ) : ‖qPhase z‖=1 := by
  by_cases hz:z=0
  · simp [qPhase,hz]
  · rw [qPhase,if_neg hz,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_pos_iff.mpr hz).ne']

theorem q_phase_times_norm (z:ℂ) : qPhase z*(‖z‖:ℂ)=star z := by
  by_cases hz:z=0
  · simp [qPhase,hz]
  · rw [qPhase,if_neg hz]
    exact div_mul_cancel₀ _ (by exact_mod_cast (norm_pos_iff.mpr hz).ne')

theorem q_phase_mul (z:ℂ) : qPhase z*z=(‖z‖:ℂ) := by
  by_cases hz:z=0
  · simp [qPhase,hz]
  · rw [qPhase,if_neg hz,div_mul_eq_mul_div,mul_comm (star z) z]
    change z*(starRingEnd ℂ) z/(‖z‖:ℂ)=(‖z‖:ℂ)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    exact pow_two (‖z‖:ℂ) ▸ mul_div_cancel_right₀ _ (by exact_mod_cast (norm_pos_iff.mpr hz).ne')

theorem q_two_eval_attains (n:ℕ) (x y:HCircle) :
    ∃ c:QCoef n,c≠0 ∧ ‖qSynthesize n c x‖^2+‖qSynthesize n c y‖^2=
      ((2*n+1:ℝ)+‖qKernel n (x-y)‖)*‖c‖^2 := by
  let z:=qKernel n (x-y)
  let b:=qPhase z
  let c:=qPairCombo n x y 1 b
  let K:ℝ:=(2*n+1:ℝ)+‖z‖
  have hK : 0<K := by unfold K; positivity
  have hcx : qSynthesize n c x=(K:ℂ) := by
    rw [←q_row_inner]
    unfold c qPairCombo
    rw [inner_add_right,inner_smul_right,inner_smul_right,q_row_inner_self,q_row_cross,one_mul]
    change (2*n+1:ℂ)+b*z=_
    rw [q_phase_mul]
    simp [K]
  have hcy : qSynthesize n c y=b*(K:ℂ) := by
    rw [←q_row_inner]
    unfold c qPairCombo
    rw [inner_add_right,inner_smul_right,inner_smul_right,q_row_cross_swap,q_row_inner_self,one_mul]
    change star z+b*(2*n+1:ℂ)=_
    rw [←q_phase_times_norm z]
    simp only [K,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one]
    ring
  have hcn : ‖c‖^2=2*K := by
    unfold c
    rw [q_pair_combo_inner]
    change (2*n+1:ℝ)*(‖(1:ℂ)‖^2+‖b‖^2)+2*(star (1:ℂ)*b*z).re=_
    rw [star_one,one_mul,q_phase_mul,q_phase_norm,Complex.ofReal_re]
    simp [K]
    ring
  refine ⟨c,?_,?_⟩
  · intro hc
    rw [hc,norm_zero,zero_pow (by decide)] at hcn
    linarith
  · rw [hcx,hcy,hcn,norm_mul,q_phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
    ring

def qDeletedTwoEnergy (M j k:ℕ) (f:HFun) : ℝ :=
  (∑ i∈((Finset.range M).erase j).erase k,‖f (qNode M i)‖^2)/(M:ℝ)

theorem q_deleted_two_identity (M n j k:ℕ) (hM:2*n<M) (hj:j<M) (hk:k<M) (hjk:j≠k)
    (f:HFun) (hf:f∈hTrig n) :
    qDeletedTwoEnergy M j k f=qEnergy n f-
      (‖f (qNode M j)‖^2+‖f (qNode M k)‖^2)/(M:ℝ) := by
  have hmem : k∈(Finset.range M).erase j:=Finset.mem_erase.mpr ⟨hjk.symm,Finset.mem_range.mpr hk⟩
  have hs:=Finset.sum_erase_add ((Finset.range M).erase j) (fun i=>‖f (qNode M i)‖^2) hmem
  have hs' : (∑ i∈((Finset.range M).erase j).erase k,‖f (qNode M i)‖^2)=
      (∑ i∈(Finset.range M).erase j,‖f (qNode M i)‖^2)-‖f (qNode M k)‖^2 := by linarith
  unfold qDeletedTwoEnergy
  rw [hs',sub_div]
  change qDeletedEnergy M j f-‖f (qNode M k)‖^2/(M:ℝ)=_
  rw [q_deleted_identity M n j hM hj f hf,add_div]
  ring

theorem q_deleted_two_lower (M n j k:ℕ) (hM:2*n<M) (hj:j<M) (hk:k<M) (hjk:j≠k)
    (f:HFun) (hf:f∈hTrig n) :
    (1-((2*n+1:ℝ)+‖qKernel n (qNode M j-qNode M k)‖)/(M:ℝ))*qEnergy n f≤
      qDeletedTwoEnergy M j k f := by
  rw [q_deleted_two_identity M n j k hM hj hk hjk f hf]
  let c:=qCoefficients n f
  have h:=q_two_eval_upper n (qNode M j) (qNode M k) c
  rw [q_synth_recover n f hf,←q_synth_energy n c,q_synth_recover n f hf] at h
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hh:=div_le_div_of_nonneg_right h hm.le
  linarith [show ((2*n+1:ℝ)+‖qKernel n (qNode M j-qNode M k)‖)/M*qEnergy n f=
    ((2*n+1:ℝ)+‖qKernel n (qNode M j-qNode M k)‖)*qEnergy n f/M by ring]

/-- Math Workspace anchor: h-630d986035b4456c
两点不同且合法、保留原权重的精确最小剩余能量比 1−(D+|Dₙ(θ_j−θ_k)|)/M；n=1,M=6 的对置节点与相邻节点分别给出1/3与1/6。 -/
theorem q_deleted_two_min (M n j k:ℕ) (hM:2*n<M) (hj:j<M) (hk:k<M) (hjk:j≠k) :
    IsLeast {r:ℝ|∃ f:HFun,f∈hTrig n ∧ f≠0 ∧ r=qDeletedTwoEnergy M j k f/qEnergy n f}
      (1-((2*n+1:ℝ)+‖qKernel n (qNode M j-qNode M k)‖)/(M:ℝ)) := by
  constructor
  · obtain ⟨c,hc,he⟩:=q_two_eval_attains n (qNode M j) (qNode M k)
    let f:=qSynthesize n c
    have hf:=q_synth_mem n c
    have hz : f≠0 := by
      intro h
      apply hc
      apply q_synth_injective n
      simpa [qSynthesize] using h
    refine ⟨f,hf,hz,?_⟩
    rw [q_deleted_two_identity M n j k hM hj hk hjk f hf]
    change _=(qEnergy n f-(‖qSynthesize n c (qNode M j)‖^2+‖qSynthesize n c (qNode M k)‖^2)/(M:ℝ))/qEnergy n f
    rw [he,q_synth_energy]
    field_simp [show (M:ℝ)≠0 by exact_mod_cast (show M≠0 by omega),show ‖c‖≠0 by exact norm_ne_zero_iff.mpr hc]
  · rintro r ⟨f,hf,hz,rfl⟩
    exact (le_div_iff₀ (q_energy_pos n f hf hz)).2 (q_deleted_two_lower M n j k hM hj hk hjk f hf)

theorem q_kernel_one (t:ℝ) : qKernel 1 (t:HCircle)=(1+2*Real.cos t:ℝ) := by
  have hfreq : hFreqs 1={-1,0,1} := by decide
  unfold qKernel
  rw [hfreq]
  simp only [Int.reduceNeg,
    Finset.sum_insert (by decide : (-1:ℤ)∉({0,1}:Finset ℤ)),
    Finset.sum_insert (by decide : (0:ℤ)∉({1}:Finset ℤ)),Finset.sum_singleton,h_fourier_lift]
  rw [show Complex.I*((-1:ℤ):ℂ)*(t:ℂ)= -(t:ℂ)*Complex.I by norm_num;ring,
      show Complex.I*((0:ℤ):ℂ)*(t:ℂ)=0 by simp,
      show Complex.I*((1:ℤ):ℂ)*(t:ℂ)=(t:ℂ)*Complex.I by simp;ring,Complex.exp_zero]
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp
  ring

theorem q_deleted_two_six (j k:ℕ) (hj:j<6) (hk:k<6) (hjk:j≠k) :
    (qNode 6 j-qNode 6 k=(Real.pi:HCircle)→
      IsLeast {r:ℝ|∃ f:HFun,f∈hTrig 1 ∧ f≠0 ∧ r=qDeletedTwoEnergy 6 j k f/qEnergy 1 f} (1/3)) ∧
    (qNode 6 j-qNode 6 k=((Real.pi/3:ℝ):HCircle)→
      IsLeast {r:ℝ|∃ f:HFun,f∈hTrig 1 ∧ f≠0 ∧ r=qDeletedTwoEnergy 6 j k f/qEnergy 1 f} (1/6)) := by
  have h:=q_deleted_two_min 6 1 j k (by decide) hj hk hjk
  constructor
  · intro hxy
    rw [hxy,q_kernel_one,Real.cos_pi] at h
    norm_num [Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  · intro hxy
    rw [hxy,q_kernel_one,Real.cos_pi_div_three] at h
    norm_num [Complex.norm_real,Real.norm_eq_abs] at h
    exact h


theorem q_deleted_two_six_examples :
    IsLeast {r:ℝ|∃ f:HFun,f∈hTrig 1 ∧ f≠0 ∧ r=qDeletedTwoEnergy 6 3 0 f/qEnergy 1 f} (1/3) ∧
    IsLeast {r:ℝ|∃ f:HFun,f∈hTrig 1 ∧ f≠0 ∧ r=qDeletedTwoEnergy 6 1 0 f/qEnergy 1 f} (1/6) := by
  constructor
  · apply (q_deleted_two_six 3 0 (by decide) (by decide) (by decide)).1
    unfold qNode
    norm_num
    rw [show 2*Real.pi*3/6=Real.pi by ring]
  · apply (q_deleted_two_six 1 0 (by decide) (by decide) (by decide)).2
    unfold qNode
    norm_num
    rw [show 2*Real.pi/6=Real.pi/3 by ring]


theorem q_deleted_boundary (n j:ℕ) (hj:j<2*n+1) : ¬Function.Injective (qDeletedJ (2*n+1) n j) := by
  obtain ⟨c,hc,h⟩:=q_deletedJ_attains (2*n+1) n j (by omega) hj
  have hd : (2*n+1:ℝ)≠0 := by positivity
  push_cast at h
  rw [div_self hd,sub_self,Real.sqrt_zero,zero_mul] at h
  intro hi
  apply hc
  apply hi
  rw [map_zero]
  exact norm_eq_zero.mp h

theorem q_deleted_injective (M n j:ℕ) (hM:2*n+1<M) (hj:j<M) :
    Function.Injective (qDeletedJ M n j) := by
  have hm:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hp : 0<1-(2*n+1:ℝ)/(M:ℝ) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hm).2
    simp only [one_mul]
    exact_mod_cast hM
  exact q_injective_of_lower _ (Real.sqrt_pos.mpr hp) (q_deletedJ_lower M n j (by omega) hj)

end
end MathLibrary.ApproximationTheory.SamplingLeastSquares
