import MathLibrary.ApproximationTheory.CircleTaylorAlias
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.CircleTaylorNoise
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.CircleTaylorAlias
open scoped BigOperators Topology NNReal
noncomputable section

def vNoisy (f:ℂ→ℂ)(N:ℕ)(r:ℝ)(η:ℕ→ℂ)(k:ℕ):ℂ:=
  uEstimate N r (fun j=>f (uNode N r j)+η j) k
def vWorst (N k:ℕ)(ε:ℝ)(j:ℕ):ℂ:=(ε:ℂ)*(uRoot N)^(j*k)
def vWorstNorm (f:ℂ→ℂ)(N:ℕ)(r ε:ℝ)(k:ℕ):ℝ:=
  sSup {t | ∃ η:ℕ→ℂ,(∀ j<N,‖η j‖≤ε) ∧ ‖vNoisy f N r η k-uExact f N r k‖=t}

theorem v_estimate_add (N:ℕ)(r:ℝ)(d η:ℕ→ℂ)(k:ℕ):
    uEstimate N r (fun j=>d j+η j) k=uEstimate N r d k+uEstimate N r η k:=by
  simp only [uEstimate,add_div,Finset.sum_add_distrib,mul_add]

theorem v_noise_difference (f:ℂ→ℂ)(N:ℕ)(r:ℝ)(η:ℕ→ℂ)(k:ℕ):
    vNoisy f N r η k-uExact f N r k=uEstimate N r η k:=by
  unfold vNoisy uExact
  rw [v_estimate_add]
  ring

theorem v_phase_norm {N:ℕ}(hN:0<N)(j k:ℕ):‖uRoot N^(j*k)‖=1:=by
  rw [norm_pow,u_root_norm hN,one_pow]

theorem v_noise_bound {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(η:ℕ→ℂ)(ε:ℝ)
    (hη:∀ j<N,‖η j‖≤ε)(k:ℕ):
    ‖uEstimate N r η k‖≤ε*(r⁻¹)^k:=by
  have hNr:(0:ℝ)<N:=by exact_mod_cast hN
  have H:‖∑ j∈Finset.range N,η j/uRoot N^(j*k)‖≤(N:ℝ)*ε:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ j∈Finset.range N,ε:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_div,v_phase_norm hN,div_one]
        exact hη j (Finset.mem_range.mp hj)
      _=_:=by simp
  unfold uEstimate
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (mul_nonneg hNr.le (pow_nonneg hr.le _)))).trans_eq ?_
  rw [inv_pow]
  field_simp [hNr.ne',hr.ne']

theorem v_noisy_bound {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(f:ℂ→ℂ)(η:ℕ→ℂ)(ε:ℝ)
    (hη:∀ j<N,‖η j‖≤ε)(k:ℕ):
    ‖vNoisy f N r η k-uExact f N r k‖≤ε*(r⁻¹)^k:=by
  rw [v_noise_difference]
  exact v_noise_bound hN hr η ε hη k

theorem v_worst_admissible {N:ℕ}(hN:0<N)(k:ℕ){ε:ℝ}(he:0≤ε)(j:ℕ):
    ‖vWorst N k ε j‖=ε:=by
  rw [vWorst,norm_mul,v_phase_norm hN,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,mul_one]

theorem v_worst_exact {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(k:ℕ)(ε:ℝ):
    uEstimate N r (vWorst N k ε) k=(ε:ℂ)/(r:ℂ)^k:=by
  have hNC:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  have hRC:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  have H:(∑ j∈Finset.range N,vWorst N k ε j/uRoot N^(j*k))=(N:ℂ)*(ε:ℂ):=by
    calc
      _=∑ j∈Finset.range N,(ε:ℂ):=by
        apply Finset.sum_congr rfl
        intro j hj
        rw [vWorst,mul_div_cancel_right₀ _ (pow_ne_zero _ (u_root_ne hN))]
      _=_:=by simp [nsmul_eq_mul]
  rw [uEstimate,H]
  field_simp [hNC,hRC]

theorem v_worst_norm {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(f:ℂ→ℂ)(k:ℕ){ε:ℝ}(he:0≤ε):
    ‖vNoisy f N r (vWorst N k ε) k-uExact f N r k‖=ε*(r⁻¹)^k:=by
  rw [v_noise_difference,v_worst_exact hN hr,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he,abs_of_pos hr,inv_pow,div_eq_mul_inv]

theorem v_other_mode_zero {N k l:ℕ}(hN:0<N)(hk:k<N)(hl:l<N)(hkl:k≠l)(r ε:ℝ):
    uEstimate N r (vWorst N k ε) l=0:=by
  have hNC:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  have H: (N:ℂ)⁻¹*(∑ j∈Finset.range N,(uRoot N)^(j*k)/(uRoot N)^(j*l))=0:=by
    rw [u_orth hN hl k,Nat.mod_eq_of_lt hk,if_neg hkl]
  have Hsum:(∑ j∈Finset.range N,(uRoot N)^(j*k)/(uRoot N)^(j*l))=0:=by
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero hNC)
  unfold uEstimate vWorst
  have hh:(∑ j∈Finset.range N,(ε:ℂ)*uRoot N^(j*k)/uRoot N^(j*l))=
    (ε:ℂ)*∑ j∈Finset.range N,uRoot N^(j*k)/uRoot N^(j*l):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hh,Hsum,mul_zero,mul_zero]

/-- Math Workspace anchor: h-0ff8945f9e0afed1
实际带噪圆周 DFT 估计与精确无噪数据之差；确定性逐点复噪声单系数最坏 supremum 精确等于 εr⁻ᵏ，与 N 无关；加上真实混叠误差所得总界、r<1 严格增长（ε>0）和目标半径比。 -/
theorem v_worst_sup {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(f:ℂ→ℂ)(k:ℕ){ε:ℝ}(he:0≤ε):
    vWorstNorm f N r ε k=ε*(r⁻¹)^k:=by
  have hex:(ε*(r⁻¹)^k)∈{t:ℝ | ∃ η:ℕ→ℂ,(∀ j<N,‖η j‖≤ε) ∧ ‖vNoisy f N r η k-uExact f N r k‖=t}:=
    ⟨vWorst N k ε,fun j _=>(v_worst_admissible hN k he j).le,v_worst_norm hN hr f k he⟩
  have hB:BddAbove {t:ℝ | ∃ η:ℕ→ℂ,(∀ j<N,‖η j‖≤ε) ∧ ‖vNoisy f N r η k-uExact f N r k‖=t}:=
    ⟨_,by rintro t ⟨η,hη,rfl⟩;exact v_noisy_bound hN hr f η ε hη k⟩
  exact le_antisymm (csSup_le ⟨_,hex⟩ (by rintro t ⟨η,hη,rfl⟩;exact v_noisy_bound hN hr f η ε hη k))
    (le_csSup hB hex)

theorem v_worst_independent {N L:ℕ}(hN:0<N)(hL:0<L){r:ℝ}(hr:0<r)(f:ℂ→ℂ)(k:ℕ)
    {ε:ℝ}(he:0≤ε):vWorstNorm f N r ε k=vWorstNorm f L r ε k:=by
  rw [v_worst_sup hN hr f k he,v_worst_sup hL hr f k he]

theorem v_noise_strict_growth {r ε:ℝ}(hr:0<r)(hr':r<1)(he:0<ε):
    StrictMono (fun k:ℕ=>ε*(r⁻¹)^k):=by
  intro k l hkl
  have H:1<r⁻¹:=one_lt_inv_iff₀.mpr ⟨hr,hr'⟩
  exact mul_lt_mul_of_pos_left ((pow_lt_pow_right₀ H) hkl) he

theorem v_noise_target_term {N:ℕ}(hN:0<N){r:ℝ}(hr:0<r)(f:ℂ→ℂ)(η:ℕ→ℂ)(ε:ℝ)
    (hη:∀ j<N,‖η j‖≤ε)(k:ℕ){s:ℝ}(_hs:0≤s)(z:ℂ)(hz:‖z‖≤s):
    ‖(vNoisy f N r η k-uExact f N r k)*z^k‖≤ε*(s/r)^k:=by
  have he:0≤ε:=(norm_nonneg (η 0)).trans (hη 0 hN)
  rw [norm_mul,norm_pow]
  calc
    _≤(ε*(r⁻¹)^k)*s^k:=mul_le_mul (v_noisy_bound hN hr f η ε hη k)
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg (norm_nonneg _) _) (by positivity)
    _=_:=by rw [div_eq_mul_inv,mul_pow];ring

theorem v_combined {N k:ℕ}(hN:0<N)(hk:k<N){r:ℝ}(hr:0<r)
    (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hrR:r<(R:ℝ))(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M)(η:ℕ→ℂ)(ε:ℝ)(hη:∀ j<N,‖η j‖≤ε):
    ‖vNoisy f N r η k-uCoeff f R k‖≤
      M*((R:ℝ)⁻¹)^k*((r/(R:ℝ))^N/(1-(r/(R:ℝ))^N))+ε*(r⁻¹)^k:=by
  calc
    _=‖(uExact f N r k-uCoeff f R k)+(vNoisy f N r η k-uExact f N r k)‖:=by congr 1;ring
    _≤_ := (norm_add_le _ _).trans (add_le_add (u_alias_error hN hk hr f hR hrR hf M hM)
      (v_noisy_bound hN hr f η ε hη k))

/-- Math Workspace anchor: h-f53c99e81adbf12d
实际混叠界（复用65.1实际 Cauchy 高阶系数尾界）和独立噪声界；针对 k 的真实相位噪声 εω^{jk} 逐点满足 ε 界且差恰为 ε/r^k。另证明其他不同低频 l<N 精确为零。 -/
theorem v_paired_bounds {N k:ℕ}(hN:0<N)(hk:k<N){r:ℝ}(hr:0<r)
    (f:ℂ→ℂ){R:ℝ≥0}(hR:0<R)(hrR:r<(R:ℝ))(hf:DifferentiableOn ℂ f (closedBall 0 R))
    (M:ℝ)(hM:∀ z∈closedBall (0:ℂ) R,‖f z‖≤M)(η:ℕ→ℂ)(ε:ℝ)(hη:∀ j<N,‖η j‖≤ε):
    ‖uExact f N r k-uCoeff f R k‖≤ M*((R:ℝ)⁻¹)^k*((r/(R:ℝ))^N/(1-(r/(R:ℝ))^N)) ∧
      ‖vNoisy f N r η k-uExact f N r k‖≤ε*(r⁻¹)^k ∧
      (∀ j<N,‖vWorst N k ε j‖≤ε) ∧
      vNoisy f N r (vWorst N k ε) k-uExact f N r k=(ε:ℂ)/(r:ℂ)^k ∧
      ‖vNoisy f N r (vWorst N k ε) k-uExact f N r k‖=ε*(r⁻¹)^k:=by
  have he:0≤ε:=(norm_nonneg (η 0)).trans (hη 0 hN)
  refine ⟨u_alias_error hN hk hr f hR hrR hf M hM,
    v_noisy_bound hN hr f η ε hη k,fun j _=>(v_worst_admissible hN k he j).le,?_,
    v_worst_norm hN hr f k he⟩
  rw [v_noise_difference,v_worst_exact hN hr]

end
end MathLibrary.ApproximationTheory.CircleTaylorNoise
