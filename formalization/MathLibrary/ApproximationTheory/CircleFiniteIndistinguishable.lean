import MathLibrary.ApproximationTheory.CircleTaylorAlias
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.CircleFiniteIndistinguishable
open Set Filter Polynomial Complex Metric MeasureTheory
open MathLibrary.ApproximationTheory.CircleTaylorAlias
open scoped BigOperators Topology NNReal ENNReal
noncomputable section

def tClass (M R:ℝ)(f:ℂ→ℂ):Prop:=
  (∃ U:Set ℂ, IsOpen U ∧ closedBall (0:ℂ) R⊆U ∧ DifferentiableOn ℂ f U) ∧
  ∀ z∈closedBall (0:ℂ) R,‖f z‖≤M

def tH (M r R:ℝ)(N:ℕ)(z:ℂ):ℂ:=
  (M:ℂ)*(z^N-(r:ℂ)^N)/((R:ℂ)^N+(r:ℂ)^N)
def tBound (M r s R:ℝ)(N:ℕ):ℝ:=M*(s^N+r^N)/(R^N+r^N)
def tWitness (N:ℕ)(s:ℝ):ℂ:=(s:ℂ)*Complex.exp (((Real.pi/(N:ℝ):ℝ):ℂ)*Complex.I)
def tSamples (N:ℕ)(r:ℝ)(f:ℂ→ℂ)(j:Fin N):ℂ:=f (uNode N r j)

/-- Extended nonnegative sup error includes totally arbitrary reconstruction outputs, even
unbounded ones; the exact witness norm itself is finite. -/
def tErr (f g:ℂ→ℂ)(s:ℝ):ℝ≥0∞:=
  ⨆ z:{z:ℂ // z∈closedBall (0:ℂ) s}, ENNReal.ofReal ‖f z.val-g z.val‖

theorem t_bound_nonneg {M r s R:ℝ}(hM:0≤M)(hr:0<r)(hs:0≤s)(hR:0<R)(N:ℕ):
    0≤tBound M r s R N:=by
  unfold tBound
  positivity

theorem t_den_norm {r R:ℝ}(hr:0<r)(hR:0<R)(N:ℕ):
    ‖(R:ℂ)^N+(r:ℂ)^N‖=R^N+r^N:=by
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem t_entire (M r R:ℝ)(N:ℕ):Differentiable ℂ (tH M r R N):=by
  unfold tH
  exact ((differentiable_const (M:ℂ)).mul ((differentiable_id.pow N).sub (differentiable_const _))).div_const _

theorem t_point_bound {M r s R:ℝ}(hM:0≤M)(hr:0<r)(_hs:0≤s)(hR:0<R)(N:ℕ)
    (z:ℂ)(hz:z∈closedBall (0:ℂ) s):
    ‖tH M r R N z‖≤tBound M r s R N:=by
  have hZ:‖z‖≤s:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have H:‖z^N-(r:ℂ)^N‖≤s^N+r^N:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hZ _) le_rfl
  unfold tH tBound
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM,t_den_norm hr hR]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H hM) (by positivity)

theorem t_class_both {M r R:ℝ}(hM:0≤M)(hr:0<r)(hR:0<R)(N:ℕ):
    tClass M R (tH M r R N) ∧ tClass M R (fun z=>-tH M r R N z):=by
  have h:=t_entire M r R N
  have H:∀ z∈closedBall (0:ℂ) R,‖tH M r R N z‖≤M:=by
    intro z hz
    have hh:=t_point_bound hM hr hR.le hR N z hz
    have he:tBound M r R R N=M:=by
      unfold tBound
      have hd:0<R^N+r^N:=by positivity
      field_simp [hd.ne']
    simpa only [he] using hh
  refine ⟨⟨⟨univ,isOpen_univ,subset_univ _,h.differentiableOn⟩,H⟩,
          ⟨⟨univ,isOpen_univ,subset_univ _,h.neg.differentiableOn⟩,?_⟩⟩
  intro z hz
  rw [norm_neg]
  exact H z hz

theorem t_node_zero {N:ℕ}(hN:0<N)(M r R:ℝ)(j:ℕ):
    tH M r R N (uNode N r j)=0:=by
  have he:(uNode N r j)^N=(r:ℂ)^N:=by
    rw [uNode,mul_pow,←pow_mul,Nat.mul_comm j N,pow_mul,(u_root_primitive hN).pow_eq_one,one_pow,mul_one]
  rw [tH,he,sub_self,mul_zero,zero_div]

theorem t_data_zero {N:ℕ}(hN:0<N)(M r R:ℝ):
    tSamples N r (tH M r R N)=0 ∧ tSamples N r (fun z=>-tH M r R N z)=0:=by
  constructor
  · funext j
    exact t_node_zero hN M r R j
  · funext j
    simp [tSamples,t_node_zero hN M r R]

theorem t_witness_norm {N:ℕ}{s:ℝ}(hs:0≤s):‖tWitness N s‖=s:=by
  rw [tWitness,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    Complex.norm_exp_ofReal_mul_I,mul_one]

theorem t_witness_power {N:ℕ}(hN:0<N)(s:ℝ):
    (tWitness N s)^N=-(s:ℂ)^N:=by
  have hNC:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  rw [tWitness,mul_pow,←Complex.exp_nat_mul]
  have he:(N:ℂ)*(((Real.pi/(N:ℝ):ℝ):ℂ)*Complex.I)=(Real.pi:ℂ)*Complex.I:=by
    push_cast
    field_simp [hNC]
  rw [he,Complex.exp_pi_mul_I,mul_neg_one]

theorem t_witness_mem {N:ℕ}{s:ℝ}(hs:0≤s):tWitness N s∈closedBall (0:ℂ) s:=by
  rw [Metric.mem_closedBall,dist_zero_right,t_witness_norm hs]

theorem t_attained {N:ℕ}(hN:0<N){M r s R:ℝ}(hM:0≤M)(hr:0<r)(hs:0≤s)(hR:0<R):
    ‖tH M r R N (tWitness N s)‖=tBound M r s R N:=by
  unfold tH tBound
  rw [t_witness_power hN,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hM,t_den_norm hr hR]
  have he:-(s:ℂ)^N-(r:ℂ)^N=-((s:ℂ)^N+(r:ℂ)^N):=by ring
  rw [he,norm_neg]
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem t_err_at (f g:ℂ→ℂ)(s:ℝ)(z:ℂ)(hz:z∈closedBall (0:ℂ) s):
    ENNReal.ofReal ‖f z-g z‖≤tErr f g s:=by
  unfold tErr
  exact le_iSup (fun w:{w:ℂ // w∈closedBall (0:ℂ) s}=>ENNReal.ofReal ‖f w.val-g w.val‖) ⟨z,hz⟩

theorem t_exact_norm {N:ℕ}(hN:0<N){M r s R:ℝ}(hM:0≤M)(hr:0<r)(hs:0≤s)(hR:0<R):
    tErr (tH M r R N) (fun _=>0) s=ENNReal.ofReal (tBound M r s R N):=by
  apply le_antisymm
  · unfold tErr
    apply iSup_le
    intro z
    simp only [sub_zero]
    exact ENNReal.ofReal_le_ofReal (t_point_bound hM hr hs hR N z.val z.property)
  · have h:=t_err_at (tH M r R N) (fun _=>0) s (tWitness N s) (t_witness_mem hs)
    simpa only [sub_zero,t_attained hN hM hr hs hR] using h

theorem t_two_sum {N:ℕ}(hN:0<N){M r s R:ℝ}(hM:0≤M)(hr:0<r)(hs:0≤s)(hR:0<R)(g:ℂ→ℂ):
    ENNReal.ofReal (2*tBound M r s R N)≤
      tErr (tH M r R N) g s+tErr (fun z=>-tH M r R N z) g s:=by
  let z:=tWitness N s
  have hz:z∈closedBall (0:ℂ) s:=t_witness_mem hs
  have h:=t_attained hN hM hr hs hR
  have H:2*tBound M r s R N≤‖tH M r R N z-g z‖+‖-tH M r R N z-g z‖:=by
    have he:(tH M r R N z-g z)-(-tH M r R N z-g z)=2*tH M r R N z:=by ring
    have hh:=norm_sub_le (tH M r R N z-g z) (-tH M r R N z-g z)
    rw [he,norm_mul] at hh
    norm_num at hh
    change ‖tH M r R N z‖=tBound M r s R N at h
    rwa [h] at hh
  calc
    _≤ENNReal.ofReal (‖tH M r R N z-g z‖+‖-tH M r R N z-g z‖):=ENNReal.ofReal_le_ofReal H
    _=ENNReal.ofReal ‖tH M r R N z-g z‖+ENNReal.ofReal ‖-tH M r R N z-g z‖:=
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _≤_:=add_le_add (t_err_at _ _ _ _ hz) (t_err_at (fun z=>-tH M r R N z) g _ _ hz)

theorem t_max_of_sum {B:ℝ}(hB:0≤B){a b:ℝ≥0∞}(h:ENNReal.ofReal (2*B)≤a+b):
    ENNReal.ofReal B≤max a b:=by
  by_contra! H
  have ha:a<ENNReal.ofReal B:=(le_max_left a b).trans_lt H
  have hb:b<ENNReal.ofReal B:=(le_max_right a b).trans_lt H
  have hlt:=ENNReal.add_lt_add ha hb
  rw [←ENNReal.ofReal_add hB hB,show B+B=2*B by ring] at hlt
  exact (not_lt_of_ge h) hlt

theorem t_two_max {N:ℕ}(hN:0<N){M r s R:ℝ}(hM:0≤M)(hr:0<r)(hs:0≤s)(hR:0<R)(g:ℂ→ℂ):
    ENNReal.ofReal (tBound M r s R N)≤
      max (tErr (tH M r R N) g s) (tErr (fun z=>-tH M r R N z) g s):=
  t_max_of_sum (t_bound_nonneg hM hr hs hR N) (t_two_sum hN hM hr hs hR g)

/-- Math Workspace anchor: h-65cdeb5356b00676
真实有限节点上 ±h 的相同零数据、真实全纯有界先验类及目标闭圆盘精确范数 M(sᴺ+rᴺ)/(Rᴺ+rᴺ)，每一任意确定性恢复规则的必要最坏误差下界；有噪模型同样包括零噪声。 -/
theorem t_finite_lower {N:ℕ}(hN:0<N){M r s R:ℝ}(hM:0≤M)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (A:(Fin N→ℂ)→ℂ→ℂ):
    tClass M R (tH M r R N) ∧ tClass M R (fun z=>-tH M r R N z) ∧
      tSamples N r (tH M r R N)=0 ∧ tSamples N r (fun z=>-tH M r R N z)=0 ∧
      ENNReal.ofReal (tBound M r s R N)≤
        max (tErr (tH M r R N) (A (tSamples N r (tH M r R N))) s)
          (tErr (fun z=>-tH M r R N z) (A (tSamples N r (fun z=>-tH M r R N z))) s):=by
  obtain ⟨h1,h2⟩:=t_class_both hM hr (hr.trans (hrs.trans hsR)) N
  obtain ⟨hp,hm⟩:=t_data_zero hN M r R
  refine ⟨h1,h2,hp,hm,?_⟩
  rw [hp,hm]
  exact t_two_max hN hM hr (hr.trans hrs).le (hr.trans (hrs.trans hsR)) (A 0)

/-- Math Workspace anchor: h-c30dc4dfc61c17b9
对任何相同数据输出，包括任意非解析甚至无界恢复函数，真实两误差和≥2B、最坏误差≥B；随机规则的两种真实期望误差最大值也≥B，B=M(sᴺ+rᴺ)/(Rᴺ+rᴺ)。 -/
theorem t_randomized_lower {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    {N:ℕ}(hN:0<N){M r s R:ℝ}(hM:0≤M)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (A:Ω→(Fin N→ℂ)→ℂ→ℂ)
    (hMeas:Measurable (fun ω=>tErr (tH M r R N) (A ω 0) s)):
    ENNReal.ofReal (tBound M r s R N)≤
      max (∫⁻ ω,tErr (tH M r R N) (A ω (tSamples N r (tH M r R N))) s ∂μ)
        (∫⁻ ω,tErr (fun z=>-tH M r R N z) (A ω (tSamples N r (fun z=>-tH M r R N z))) s ∂μ):=by
  obtain ⟨hp,hm⟩:=t_data_zero hN M r R
  rw [hp,hm]
  apply t_max_of_sum (t_bound_nonneg hM hr (hr.trans hrs).le (hr.trans (hrs.trans hsR)) N)
  have H:(∫⁻ _ : Ω, ENNReal.ofReal (2*tBound M r s R N) ∂μ)≤
    ∫⁻ ω,tErr (tH M r R N) (A ω 0) s+tErr (fun z=>-tH M r R N z) (A ω 0) s ∂μ:=
    lintegral_mono (fun ω=>t_two_sum hN hM hr (hr.trans hrs).le (hr.trans (hrs.trans hsR)) (A ω 0))
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_left hMeas] at H
  exact H

theorem t_noise_includes_exact {N:ℕ}(hN:0<N){M r s R:ℝ}(hM:0≤M)(hr:0<r)(hrs:r<s)(hsR:s<R)
    (A:(Fin N→ℂ)→ℂ→ℂ){ε:ℝ}(he:0≤ε):
    ∃ f g:ℂ→ℂ, tClass M R f ∧ tClass M R g ∧
      (∀ j:Fin N,‖(0:ℂ)-tSamples N r f j‖≤ε ∧ ‖(0:ℂ)-tSamples N r g j‖≤ε) ∧
      ENNReal.ofReal (tBound M r s R N)≤max (tErr f (A 0) s) (tErr g (A 0) s):=by
  obtain ⟨h1,h2⟩:=t_class_both hM hr (hr.trans (hrs.trans hsR)) N
  obtain ⟨hp,hm⟩:=t_data_zero hN M r R
  refine ⟨tH M r R N,fun z=>-tH M r R N z,h1,h2,?_,t_two_max hN hM hr
    (hr.trans hrs).le (hr.trans (hrs.trans hsR)) (A 0)⟩
  intro j
  rw [hp,hm]
  simp [he]

end
end MathLibrary.ApproximationTheory.CircleFiniteIndistinguishable
