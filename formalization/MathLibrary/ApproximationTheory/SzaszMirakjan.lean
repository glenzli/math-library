import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace MathLibrary.ApproximationTheory.SzaszMirakjan
open MeasureTheory ProbabilityTheory NNReal Set Filter Metric
open scoped BigOperators Topology Interval ENNReal
noncomputable section

def sN (n:ℕ):ℝ:=(n:ℝ)+1
def sRate (n:ℕ) (x:ℝ≥0):ℝ≥0:=(n+1:ℕ)*x
def sY (n k:ℕ):ℝ:=(k:ℝ)/sN n
def sE (μ:ℝ≥0) (g:ℕ→ℝ):ℝ:=∫ k,g k ∂poissonMeasure μ
def sEval (n:ℕ) (f:ℝ→ℝ) (x:ℝ≥0):ℝ:=sE (sRate n x) (f ∘ sY n)

theorem s_N_pos (n:ℕ):0<sN n:=by unfold sN;positivity
theorem s_N_one (n:ℕ):1≤sN n:=by unfold sN;linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem s_rate_eq (n:ℕ) (x:ℝ≥0):((sRate n x):ℝ)=sN n*(x:ℝ):=by
  unfold sRate sN
  push_cast
  rfl
theorem s_Y_nonneg (n k:ℕ):0≤sY n k:=div_nonneg (Nat.cast_nonneg _) (s_N_pos n).le
theorem s_Y_le (n k:ℕ):sY n k≤k:=(div_le_self (Nat.cast_nonneg _) (s_N_one n))

theorem s_pmf_real (μ:ℝ≥0) (k:ℕ):(poissonPMF μ k).toReal=poissonPMFReal μ k:=by
  rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]

theorem s_measure_dirac (μ:ℝ≥0):
    poissonMeasure μ=Measure.sum (fun k:ℕ=>poissonPMF μ k • Measure.dirac k):=by
  conv_lhs => rw [←Measure.sum_smul_dirac (poissonMeasure μ)]
  congr 1
  funext k
  rw [poissonMeasure,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]

theorem s_integrable_iff (μ:ℝ≥0) (g:ℕ→ℝ):
    Integrable g (poissonMeasure μ) ↔ Summable (fun k=>poissonPMFReal μ k*|g k|):=by
  rw [s_measure_dirac,integrable_sum_dirac_iff (fun k=>(poissonPMF μ).apply_ne_top k)]
  simp only [s_pmf_real,Real.norm_eq_abs]

theorem s_integral_series (μ:ℝ≥0) (g:ℕ→ℝ) (hg:Integrable g (poissonMeasure μ)):
    sE μ g=∑' k,poissonPMFReal μ k*g k:=by
  unfold sE poissonMeasure at *
  rw [PMF.integral_eq_tsum _ _ hg]
  simp only [s_pmf_real,smul_eq_mul]

theorem s_df_shift (μ:ℝ≥0) (k r:ℕ):
    poissonPMFReal μ (k+r)*((k+r).descFactorial r:ℝ)=((μ:ℝ)^r)*poissonPMFReal μ k:=by
  have hf:=Nat.factorial_mul_descFactorial (n:=k+r) (k:=r) (by omega)
  rw [Nat.add_sub_cancel_right] at hf
  have hr:((k.factorial:ℝ)*((k+r).descFactorial r:ℝ))=((k+r).factorial:ℝ):=by exact_mod_cast hf
  unfold poissonPMFReal
  rw [pow_add,←hr]
  have hne:((k.factorial:ℝ))≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  have hdf:((k+r).descFactorial r:ℝ)≠0:=by exact_mod_cast (show (k+r).descFactorial r≠0 from fun h=>by rw [h,mul_zero] at hf;exact Nat.factorial_ne_zero _ hf.symm)
  field_simp [hne,hdf]

theorem s_df_hasSum (μ:ℝ≥0) (r:ℕ):
    HasSum (fun k=>poissonPMFReal μ k*(k.descFactorial r:ℝ)) ((μ:ℝ)^r):=by
  have h:HasSum (fun k=>poissonPMFReal μ (k+r)*((k+r).descFactorial r:ℝ)) ((μ:ℝ)^r):=by
    simp_rw [s_df_shift]
    simpa using (poissonPMFRealSum μ).mul_left ((μ:ℝ)^r)
  have hz:∑ k∈Finset.range r,poissonPMFReal μ k*(k.descFactorial r:ℝ)=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk),Nat.cast_zero,mul_zero]
  apply (hasSum_nat_add_iff' r).mp
  simpa only [hz,sub_zero] using h

theorem s_df_integrable (μ:ℝ≥0) (r:ℕ):Integrable (fun k=> (k.descFactorial r:ℝ)) (poissonMeasure μ):=by
  apply (s_integrable_iff _ _).mpr
  simpa only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] using (s_df_hasSum μ r).summable

theorem s_df_expectation (μ:ℝ≥0) (r:ℕ):
    sE μ (fun k=>(k.descFactorial r:ℝ))=(μ:ℝ)^r:=by
  rw [s_integral_series μ _ (s_df_integrable μ r)]
  exact (s_df_hasSum μ r).tsum_eq

theorem s_df_lower (k r:ℕ) (h:2*r≤k):
    ((k:ℝ)/2)^r≤(k.descFactorial r:ℝ):=by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : r≤k)]
    have h' : ((k:ℝ)/2)≤(k:ℝ)-r:=by
      have hh:((2*(r+1):ℕ):ℝ)≤k:=by exact_mod_cast h
      push_cast at hh
      linarith
    calc _≤(k.descFactorial r:ℝ)*((k:ℝ)-r):=mul_le_mul (ih (by omega)) h' (by positivity) (Nat.cast_nonneg _)
         _=_:=by ring

theorem s_growth_summable (μ:ℝ≥0) (r:ℕ):
    Summable (fun k=>poissonPMFReal μ k*((k:ℝ)+1)^r):=by
  let m:=2*r+1
  apply (_root_.summable_nat_add_iff m).mp
  have h:=((_root_.summable_nat_add_iff m).mpr (s_df_hasSum μ r).summable).mul_left ((4:ℝ)^r)
  apply h.of_nonneg_of_le (fun _=>mul_nonneg poissonPMFReal_nonneg (pow_nonneg (by positivity) _))
  intro k
  change poissonPMFReal μ (k+m)*(((k+m:ℕ):ℝ)+1)^r≤(4:ℝ)^r*(poissonPMFReal μ (k+m)*((k+m).descFactorial r:ℝ))
  have hkm:(1:ℝ)≤(k+m:ℕ):=by exact_mod_cast (show 1≤k+m by unfold m;omega)
  have hb:(((k+m:ℕ):ℝ)+1)^r≤(4:ℝ)^r*((k+m).descFactorial r:ℝ):=by
    calc _≤(4*((k+m:ℕ):ℝ)/2)^r:=pow_le_pow_left₀ (by positivity) (by linarith) _
         _=4^r*((((k+m:ℕ):ℝ)/2)^r):=by rw [show 4*((k+m:ℕ):ℝ)/2=4*(((k+m:ℕ):ℝ)/2) by ring,mul_pow]
         _≤_:=mul_le_mul_of_nonneg_left (s_df_lower _ _ (by unfold m;omega)) (by positivity)
  convert mul_le_mul_of_nonneg_left hb (poissonPMFReal_nonneg (r:=μ) (n:=k+m)) using 1
  ring

def sGrowth (f:ℝ→ℝ):Prop:=∃ C≥0,∃ r:ℕ,∀ t≥0,|f t|≤C*(1+t)^r

theorem s_growth_integrable (n:ℕ) (f:ℝ→ℝ) (hf:sGrowth f) (x:ℝ≥0):
    Integrable (f ∘ sY n) (poissonMeasure (sRate n x)):=by
  obtain ⟨C,hC,r,h⟩:=hf
  apply (s_integrable_iff _ _).mpr
  have hh:Summable (fun k=>C*(poissonPMFReal (sRate n x) k*((k:ℝ)+1)^r)):=(s_growth_summable _ r).mul_left C
  apply hh.of_nonneg_of_le (fun _=>mul_nonneg poissonPMFReal_nonneg (abs_nonneg _))
  intro k
  have hk:=h (sY n k) (s_Y_nonneg n k)
  have hp:(1+sY n k)^r≤((k:ℝ)+1)^r:=pow_le_pow_left₀ (by linarith [s_Y_nonneg n k]) (by linarith [s_Y_le n k]) _
  have hbb:=hk.trans (mul_le_mul_of_nonneg_left hp hC)
  convert mul_le_mul_of_nonneg_left hbb (poissonPMFReal_nonneg (r:=sRate n x) (n:=k)) using 1
  ring

/-- Math Workspace anchor: h-c58454e89fac771c
真实正整数 N=n+1、非负 x 的 Szász–Mirakjan 算子为 Mathlib 实际参数 Nx 的 Poisson 概率期望，所有至多多项式增长的实数据绝对可积级数，零点退化、正线性、常数/一次再现，任意阶真实下降阶乘矩及二、四次距离矩。 -/
theorem s_growth_series (n:ℕ) (f:ℝ→ℝ) (hf:sGrowth f) (x:ℝ≥0):
    Summable (fun k=>Real.exp (-(sN n*(x:ℝ)))*(sN n*(x:ℝ))^k/k.factorial*|f (sY n k)|) ∧
    sEval n f x=∑' k,Real.exp (-(sN n*(x:ℝ)))*(sN n*(x:ℝ))^k/k.factorial*f (sY n k):=by
  have hi:=s_growth_integrable n f hf x
  constructor
  · simpa only [Function.comp_apply,poissonPMFReal,s_rate_eq] using (s_integrable_iff _ _).mp hi
  · simpa only [sEval,Function.comp_apply,poissonPMFReal,s_rate_eq] using s_integral_series _ _ hi

theorem s_zero_measure:poissonMeasure 0=Measure.dirac (0:ℕ):=by
  rw [s_measure_dirac]
  ext S hS
  rw [Measure.sum_apply _ hS,tsum_eq_single 0]
  · simp [←poissonPMFReal_ofReal_eq_poissonPMF,poissonPMFReal ]
  · intro b hb
    simp [←poissonPMFReal_ofReal_eq_poissonPMF,poissonPMFReal,zero_pow (show b≠0 by simpa using hb) ]

theorem s_eval_zero (n:ℕ) (f:ℝ→ℝ):sEval n f 0=f 0:=by
  unfold sEval sE sRate
  rw [mul_zero,s_zero_measure,integral_dirac]
  simp [sY]

theorem s_const (n:ℕ) (c:ℝ) (x:ℝ≥0):sEval n (fun _=>c) x=c:=by
  simp [sEval,sE]

theorem s_positive (n:ℕ) (f:ℝ→ℝ) (h:∀ t≥0,0≤f t) (x:ℝ≥0):0≤sEval n f x:=by
  exact integral_nonneg (fun k=>h _ (s_Y_nonneg n k))

theorem s_linear (n:ℕ) (f g:ℝ→ℝ) (hf:sGrowth f) (hg:sGrowth g) (a b:ℝ) (x:ℝ≥0):
    sEval n (fun t=>a*f t+b*g t) x=a*sEval n f x+b*sEval n g x:=by
  unfold sEval sE
  simp only [Function.comp_apply]
  erw [integral_add ((s_growth_integrable n f hf x).const_mul a) ((s_growth_integrable n g hg x).const_mul b),integral_const_mul,integral_const_mul]
  rfl

theorem s_power_integrable (μ:ℝ≥0) (r:ℕ): Integrable (fun k:ℕ=>(k:ℝ)^r) (poissonMeasure μ):=by
  apply (s_integrable_iff _ _).mpr
  apply (s_growth_summable μ r).of_nonneg_of_le (fun _=>mul_nonneg poissonPMFReal_nonneg (abs_nonneg _))
  intro k
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) poissonPMFReal_nonneg

theorem s_df_one (k:ℕ):(k.descFactorial 1:ℝ)=(k:ℝ):=by simp

theorem s_df2 (k:ℕ):(k:ℝ)^2=(k.descFactorial 2:ℝ)+(k.descFactorial 1:ℝ):=by
  rcases lt_or_ge k 1 with h|h
  · have hk:k=0:=by omega
    subst k;norm_num [Nat.descFactorial_succ]
  · rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h,s_df_one]
    ring

theorem s_df3 (k:ℕ):(k:ℝ)^3=(k.descFactorial 3:ℝ)+3*(k.descFactorial 2:ℝ)+(k.descFactorial 1:ℝ):=by
  by_cases hk:2≤k
  · rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega:1≤k),s_df_one];ring
  · interval_cases k <;> norm_num [Nat.descFactorial_succ]

theorem s_df4 (k:ℕ):(k:ℝ)^4=(k.descFactorial 4:ℝ)+6*(k.descFactorial 3:ℝ)+7*(k.descFactorial 2:ℝ)+(k.descFactorial 1:ℝ):=by
  by_cases hk:3≤k
  · rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega:2≤k),
      Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega:1≤k),s_df_one];ring
  · interval_cases k <;> norm_num [Nat.descFactorial_succ]

theorem s_raw1 (μ:ℝ≥0):sE μ (fun k=>(k:ℝ))=μ:=by
  simpa only [s_df_one,pow_one] using s_df_expectation μ 1

theorem s_raw2 (μ:ℝ≥0):sE μ (fun k=>(k:ℝ)^2)=(μ:ℝ)^2+μ:=by
  unfold sE
  simp_rw [s_df2]
  rw [integral_add (s_df_integrable μ 2) (s_df_integrable μ 1)]
  change sE μ _+sE μ _=_
  rw [s_df_expectation,s_df_expectation,pow_one]

theorem s_raw3 (μ:ℝ≥0):sE μ (fun k=>(k:ℝ)^3)=(μ:ℝ)^3+3*μ^2+μ:=by
  unfold sE
  simp_rw [s_df3]
  erw [integral_add ((s_df_integrable μ 3).add ((s_df_integrable μ 2).const_mul (3:ℝ))) (s_df_integrable μ 1),
    integral_add (s_df_integrable μ 3) ((s_df_integrable μ 2).const_mul (3:ℝ)),integral_const_mul]
  change sE μ _+3*sE μ _+sE μ _=_
  rw [s_df_expectation,s_df_expectation,s_df_expectation,pow_one]

theorem s_raw4 (μ:ℝ≥0):sE μ (fun k=>(k:ℝ)^4)=(μ:ℝ)^4+6*μ^3+7*μ^2+μ:=by
  unfold sE
  simp_rw [s_df4]
  erw [integral_add (((s_df_integrable μ 4).add ((s_df_integrable μ 3).const_mul (6:ℝ))).add ((s_df_integrable μ 2).const_mul (7:ℝ))) (s_df_integrable μ 1),
    integral_add ((s_df_integrable μ 4).add ((s_df_integrable μ 3).const_mul (6:ℝ))) ((s_df_integrable μ 2).const_mul (7:ℝ)),
    integral_add (s_df_integrable μ 4) ((s_df_integrable μ 3).const_mul (6:ℝ)),integral_const_mul,integral_const_mul]
  change sE μ _+6*sE μ _+7*sE μ _+sE μ _=_
  rw [s_df_expectation,s_df_expectation,s_df_expectation,s_df_expectation,pow_one]

theorem s_Y_pow_integrable (n:ℕ) (x:ℝ≥0) (r:ℕ):
    Integrable (fun k=>(sY n k)^r) (poissonMeasure (sRate n x)):=by
  simp_rw [sY,div_pow,div_eq_mul_inv]
  exact (s_power_integrable _ r).mul_const _

theorem s_Y_mean (n:ℕ) (x:ℝ≥0):sE (sRate n x) (sY n)=x:=by
  unfold sE sY
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  change sE (sRate n x) _ * _=_
  rw [s_raw1,s_rate_eq]
  field_simp [(s_N_pos n).ne']

theorem s_linear_reproduction (n:ℕ) (x:ℝ≥0):sEval n id x=x:=s_Y_mean n x

theorem s_quad_exact (n:ℕ) (x:ℝ≥0):
    sEval n (fun t=>t^2) x=(x:ℝ)^2+x/sN n:=by
  unfold sEval sE sY
  simp only [Function.comp_apply]
  simp_rw [div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  change sE (sRate n x) _ * _=_
  rw [s_raw2,s_rate_eq]
  field_simp [(s_N_pos n).ne']

/-- Math Workspace anchor: h-dc12708861ab72ac
真实二次及三次 Poisson 插值分别为 x²+x/N、x³+3x²/N+x/N²，首阶缩放偏差分别为 x、3x²（后者固定紧区间一致）。 -/
theorem s_cubic_exact (n:ℕ) (x:ℝ≥0):
    sEval n (fun t=>t^3) x=(x:ℝ)^3+3*x^2/sN n+x/(sN n)^2:=by
  unfold sEval sE sY
  simp only [Function.comp_apply]
  simp_rw [div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  change sE (sRate n x) _ * _=_
  rw [s_raw3,s_rate_eq]
  field_simp [(s_N_pos n).ne']

theorem s_center2_integrable (n:ℕ) (x:ℝ≥0):
    Integrable (fun k=>(sY n k-(x:ℝ))^2) (poissonMeasure (sRate n x)):=by
  have h (k:ℕ):(sY n k-(x:ℝ))^2=(sY n k)^2-2*x*sY n k+(x:ℝ)^2:=by ring
  simp_rw [h]
  exact ((s_Y_pow_integrable n x 2).sub ((by simpa using s_Y_pow_integrable n x 1 : Integrable (sY n) (poissonMeasure (sRate n x))).const_mul _)).add (integrable_const _)

theorem s_second_moment (n:ℕ) (x:ℝ≥0):
    sE (sRate n x) (fun k=>(sY n k-(x:ℝ))^2)=(x:ℝ)/sN n:=by
  unfold sE
  have he(k:ℕ):(sY n k-(x:ℝ))^2=(sY n k)^2-2*x*sY n k+(x:ℝ)^2:=by ring
  simp_rw [he]
  have hi:Integrable (sY n) (poissonMeasure (sRate n x)):=by simpa using s_Y_pow_integrable n x 1
  erw [integral_add ((s_Y_pow_integrable n x 2).sub (hi.const_mul (2*(x:ℝ)))) (integrable_const ((x:ℝ)^2)),
    integral_sub (s_Y_pow_integrable n x 2) (hi.const_mul (2*(x:ℝ))),integral_const_mul,integral_const]
  change sEval n (fun t=>t^2) x-2*x*sE (sRate n x) (sY n)+_ =_
  rw [s_quad_exact,s_Y_mean]
  simp
  ring

/-- Math Workspace anchor: h-2e8eb503f7eabc72
真实 Poisson 参数 μ 的四次中心矩为3μ²+μ，采样点缩放后为3x²/N²+x/N³。 -/
theorem s_center4 (μ:ℝ≥0):
    sE μ (fun k:ℕ=>((k:ℝ)-μ)^4)=3*(μ:ℝ)^2+μ:=by
  unfold sE
  have he(k:ℕ):((k:ℝ)-μ)^4=(k:ℝ)^4-4*μ*(k:ℝ)^3+6*μ^2*(k:ℝ)^2-4*μ^3*k+(μ:ℝ)^4:=by ring
  simp_rw [he]
  have hi:Integrable (fun k:ℕ=>(k:ℝ)) (poissonMeasure μ):=by simpa using s_power_integrable μ 1
  erw [integral_add ((((s_power_integrable μ 4).sub ((s_power_integrable μ 3).const_mul (4*(μ:ℝ)))).add ((s_power_integrable μ 2).const_mul (6*(μ:ℝ)^2))).sub (hi.const_mul (4*(μ:ℝ)^3))) (integrable_const ((μ:ℝ)^4)),
    integral_sub (((s_power_integrable μ 4).sub ((s_power_integrable μ 3).const_mul (4*(μ:ℝ)))).add ((s_power_integrable μ 2).const_mul (6*(μ:ℝ)^2))) (hi.const_mul (4*(μ:ℝ)^3)),
    integral_add ((s_power_integrable μ 4).sub ((s_power_integrable μ 3).const_mul (4*(μ:ℝ)))) ((s_power_integrable μ 2).const_mul (6*(μ:ℝ)^2)),
    integral_sub (s_power_integrable μ 4) ((s_power_integrable μ 3).const_mul (4*(μ:ℝ)))]
  simp_rw [integral_const_mul,integral_const]
  change sE μ _-4*μ*sE μ _+6*μ^2*sE μ _-4*μ^3*sE μ _+_ =_
  rw [s_raw4,s_raw3,s_raw2,s_raw1]
  simp
  ring

theorem s_center4_integrable (μ:ℝ≥0):Integrable (fun k:ℕ=>((k:ℝ)-μ)^4) (poissonMeasure μ):=by
  let a:ℝ:=μ
  have he(k:ℕ):((k:ℝ)-a)^4=(k:ℝ)^4-4*a*(k:ℝ)^3+6*a^2*(k:ℝ)^2-4*a^3*k+a^4:=by ring
  change Integrable (fun k:ℕ=>((k:ℝ)-a)^4) _
  simp_rw [he]
  have hi:Integrable (fun k:ℕ=>(k:ℝ)) (poissonMeasure μ):=by simpa using s_power_integrable μ 1
  exact ((((s_power_integrable μ 4).sub ((s_power_integrable μ 3).const_mul (4*(μ:ℝ)))).add ((s_power_integrable μ 2).const_mul (6*(μ:ℝ)^2))).sub (hi.const_mul (4*(μ:ℝ)^3))).add (integrable_const ((μ:ℝ)^4))

theorem s_fourth_integrable (n:ℕ) (x:ℝ≥0):
    Integrable (fun k=>(sY n k-(x:ℝ))^4) (poissonMeasure (sRate n x)):=by
  have he(k:ℕ):(sY n k-(x:ℝ))^4=(((k:ℝ)-(sRate n x:ℝ))/(sN n))^4:=by
    rw [s_rate_eq,sY];field_simp [(s_N_pos n).ne']
  simp_rw [he,div_pow,div_eq_mul_inv]
  exact (s_center4_integrable _).mul_const _

theorem s_fourth_moment (n:ℕ) (x:ℝ≥0):
    sE (sRate n x) (fun k=>(sY n k-(x:ℝ))^4)=3*(x:ℝ)^2/(sN n)^2+x/(sN n)^3:=by
  have he(k:ℕ):(sY n k-(x:ℝ))^4=(((k:ℝ)-(sRate n x:ℝ))/(sN n))^4:=by
    rw [s_rate_eq,sY];field_simp [(s_N_pos n).ne']
  unfold sE
  simp_rw [he,div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  change sE (sRate n x) _ * _=_
  rw [s_center4,s_rate_eq]
  field_simp [(s_N_pos n).ne']

section LocalApproximation

theorem s_integrable_dom (μ:ℝ≥0) (g G:ℕ→ℝ) (hG:Integrable G (poissonMeasure μ))
    (h:∀ k,|g k|≤G k):Integrable g (poissonMeasure μ):=
  hG.mono' (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ (fun k=>by simpa [Real.norm_eq_abs] using h k))

theorem s_bound_growth (f:ℝ→ℝ) (M:ℝ) (hM:0≤M) (h:∀ t≥0,|f t|≤M):sGrowth f:=by
  exact ⟨M,hM,0,fun t ht=>by simpa using h t ht⟩

theorem s_error_integral (n:ℕ) (f:ℝ→ℝ) (hf:sGrowth f) (x:ℝ≥0):
    sEval n f x-f x=∫ k,f (sY n k)-f x ∂poissonMeasure (sRate n x):=by
  unfold sEval sE
  erw [integral_sub (s_growth_integrable n f hf x) (integrable_const (f x))]
  simp [Function.comp_apply]

theorem s_error_abs (n:ℕ) (f:ℝ→ℝ) (hf:sGrowth f) (x:ℝ≥0):
    |sEval n f x-f x|≤∫ k,|f (sY n k)-f x| ∂poissonMeasure (sRate n x):=by
  rw [s_error_integral n f hf x]
  exact abs_integral_le_integral_abs

def sTailSet (n:ℕ) (x:ℝ≥0) (d:ℝ):Set ℕ:={k|d≤ |sY n k-(x:ℝ)|}

theorem s_tail_bound (n:ℕ) (x:ℝ≥0) (d:ℝ) (hd:0<d):
    (poissonMeasure (sRate n x)).real (sTailSet n x d)≤(x:ℝ)/(sN n*d^2):=by
  let μ:=poissonMeasure (sRate n x)
  let A:=sTailSet n x d
  have hA:MeasurableSet A:=MeasurableSet.of_discrete
  have hi:Integrable (A.indicator (fun _=>1:ℕ→ℝ)) μ:=(integrable_const 1).indicator hA
  have h2:=s_center2_integrable n x
  have he:∀ k,A.indicator (fun _=>1:ℕ→ℝ) k≤(sY n k-(x:ℝ))^2/d^2:=by
    intro k
    by_cases hk:k∈A
    · rw [Set.indicator_of_mem hk]
      apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
      have hh:d≤ |sY n k-(x:ℝ)|:=hk
      nlinarith [sq_abs (sY n k-(x:ℝ)),abs_nonneg (sY n k-(x:ℝ))]
    · rw [Set.indicator_of_notMem hk]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh:=integral_mono hi (h2.div_const (d^2)) he
  rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one,integral_div] at hh
  change μ.real A≤sE (sRate n x) _ /d^2 at hh
  rw [s_second_moment] at hh
  simpa [A,μ,div_div] using hh

def sMod (f:ℝ→ℝ) (R d:ℝ):ℝ:=
  sSup {v:ℝ|∃ a∈Icc 0 R,∃ b∈Icc 0 R, |a-b|≤d ∧ v=|f a-f b|}

theorem s_mod_bdd (f:ℝ→ℝ) (R d M:ℝ) (h:∀ t≥0,|f t|≤M):
    BddAbove {v:ℝ|∃ a∈Icc 0 R,∃ b∈Icc 0 R, |a-b|≤d ∧ v=|f a-f b|}:=by
  refine ⟨2*M,?_⟩
  rintro _ ⟨a,ha,b,hb,_,rfl⟩
  exact (abs_sub _ _).trans (by linarith [h a ha.1,h b hb.1])

theorem s_mod_bound (f:ℝ→ℝ) {R d M:ℝ} (h:∀ t≥0,|f t|≤M)
    {a b:ℝ}(ha:a∈Icc 0 R ) (hb:b∈Icc 0 R ) (hd:|a-b|≤d):
    |f a-f b|≤sMod f R d:=
  le_csSup (s_mod_bdd f R d M h) ⟨a,ha,b,hb,hd,rfl⟩

theorem s_mod_nonneg (f:ℝ→ℝ) {R d M:ℝ} (hR:0≤R ) (hd:0≤d ) (h:∀ t≥0,|f t|≤M):
    0≤sMod f R d:=by
  have he:=s_mod_bound f h (a:=0) (b:=0) ⟨le_rfl,hR⟩ ⟨le_rfl,hR⟩ (by simpa using hd)
  simpa using he

theorem s_mod_small (f:ℝ→ℝ) {R M:ℝ} (hR:0≤R) (hf:ContinuousOn f (Ici 0)) (_hb:∀ t≥0,|f t|≤M)
    (ε:ℝ ) (hε:0<ε):∃ d>0,d≤1 ∧ sMod f R d≤ε:=by
  have hu:UniformContinuousOn f (Icc 0 R):=isCompact_Icc.uniformContinuousOn_of_continuous (hf.mono Icc_subset_Ici_self)
  obtain ⟨δ,hδ,h⟩:=Metric.uniformContinuousOn_iff.mp hu ε hε
  let d:=min (δ/2) 1
  have hd:0<d:=lt_min (by positivity) (by norm_num)
  refine ⟨d,hd,min_le_right _ _,?_⟩
  apply csSup_le
  · exact ⟨0,0,⟨le_rfl,hR⟩,0,⟨le_rfl,hR⟩,by simpa using hd.le,by simp⟩
  · rintro _ ⟨a,ha,b,hb,hAB,rfl⟩
    have ht:dist a b<δ:=by rw [Real.dist_eq];exact hAB.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    exact (by simpa only [Real.dist_eq] using h a ha b hb ht : |f a-f b|<ε).le

theorem s_local_bound (n:ℕ) (f:ℝ→ℝ) (R M d:ℝ) (hR:0≤R ) (hM:0≤M ) (hd:0<d ) (hd1:d≤1)
    (hb:∀ t≥0,|f t|≤M) (x:ℝ≥0) (hx:(x:ℝ)≤R):
    |sEval n f x-f x|≤sMod f (R+1) d+2*M*R/(sN n*d^2):=by
  have hf:=s_bound_growth f M hM hb
  let μ:=poissonMeasure (sRate n x)
  let A:=sMod f (R+1) d
  have hA:0≤A:=s_mod_nonneg f (by linarith) hd.le hb
  have h2:=s_center2_integrable n x
  have hi:Integrable (fun k=>|f (sY n k)-f x|) μ:=((s_growth_integrable n f hf x).sub (integrable_const _)).abs
  have hh:∀ k,|f (sY n k)-f x|≤A+(2*M/d^2)*(sY n k-(x:ℝ))^2:=by
    intro k
    by_cases hk:|sY n k-(x:ℝ)|≤d
    · have hm:sY n k≤R+1:=by have h:=abs_le.mp hk;linarith [h.2,hx,hd1]
      exact (s_mod_bound f hb ⟨s_Y_nonneg n k,hm⟩ ⟨x.property,hx.trans (le_add_of_nonneg_right (by norm_num))⟩ hk).trans
        (le_add_of_nonneg_right (by positivity))
    · have hD:d≤ |sY n k-(x:ℝ)|:=le_of_lt (lt_of_not_ge hk)
      have hs:d^2≤(sY n k-(x:ℝ))^2:=by nlinarith [sq_abs (sY n k-(x:ℝ)),abs_nonneg (sY n k-(x:ℝ))]
      have hL:2*M≤(2*M/d^2)*(sY n k-(x:ℝ))^2:=by
        calc _=(2*M/d^2)*d^2:=by field_simp [hd.ne']
             _≤_:=mul_le_mul_of_nonneg_left hs (by positivity)
      exact (abs_sub _ _).trans ((add_le_add (hb _ (s_Y_nonneg n k)) (hb _ x.property)).trans ((show M+M≤(2*M/d^2)*(sY n k-(x:ℝ))^2 by linarith only [hL]).trans (le_add_of_nonneg_left hA)))
  refine (s_error_abs n f hf x).trans ((integral_mono hi ((integrable_const _).add (h2.const_mul _)) hh).trans ?_)
  change (∫ k,A+(2*M/d^2)*(sY n k-(x:ℝ))^2 ∂poissonMeasure (sRate n x))≤_
  rw [integral_add (integrable_const A) (h2.const_mul (2*M/d^2)),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  change A+(2*M/d^2)*sE (sRate n x) _≤_
  rw [s_second_moment]
  have he:(2*M/d^2)*((x:ℝ)/sN n)=2*M*(x:ℝ)/(sN n*d^2):=by ring
  rw [he]
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (mul_nonneg (s_N_pos n).le (sq_nonneg d))) A

/-- Math Workspace anchor: h-532b28beb27caa5f
对全半轴连续有界数据与任意非负 R，真实远尾概率≤x/(Nδ²)，紧区间连续模误差≤ω_{R+1}(δ)+2MR/(Nδ²)，任意固定紧区间一致收敛；全半轴 Lipschitz 数据误差≤L√(x/N)。 -/
theorem s_local_uniform (f:ℝ→ℝ)(R M:ℝ ) (hR:0≤R ) (hM:0≤M)
    (hf:ContinuousOn f (Ici 0) ) (hb:∀ t≥0,|f t|≤M):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→|sEval n f x-f x|<ε:=by
  intro ε hε
  obtain ⟨d,hd,hd1,hmod⟩:=s_mod_small f (by linarith : 0≤R+1) hf hb (ε/2) (by positivity)
  obtain ⟨N,hN⟩:=exists_nat_gt (4*M*R/(ε*d^2))
  refine ⟨N,fun n hn x hx=>?_⟩
  have hbnd:=s_local_bound n f R M d hR hM hd hd1 hb x hx
  have hlt:2*M*R/(sN n*d^2)<ε/2:=by
    apply (div_lt_iff₀ (mul_pos (s_N_pos n) (sq_pos_of_pos hd))).mpr
    have hN':4*M*R/(ε*d^2)<sN n:=by
      have h:(N:ℝ)≤n:=by exact_mod_cast hn
      unfold sN
      linarith
    have hh:4*M*R<sN n*(ε*d^2):=(div_lt_iff₀ (by positivity)).mp hN'
    nlinarith
  linarith

theorem s_abs_rpow_bound (a β:ℝ) (hβ:0<β ) (hβ':β≤1):
    |a|^β≤1+a^2:=by
  by_cases h:|a|≤1
  · exact (Real.rpow_le_one (abs_nonneg _) h hβ.le).trans (by nlinarith [sq_nonneg a])
  · have hz:1≤ |a|:=le_of_lt (lt_of_not_ge h)
    have hr:=Real.rpow_le_rpow_of_exponent_le hz (show β≤(2:ℝ) by linarith)
    rw [Real.rpow_two,sq_abs] at hr
    linarith

theorem s_holder_growth (f:ℝ→ℝ) (L β:ℝ ) (hL:0≤L ) (hβ:0<β ) (hβ':β≤1)
    (h:∀ t≥0,∀ u≥0, |f t-f u|≤L*|t-u|^β):sGrowth f:=by
  refine ⟨|f 0|+L,by positivity,2,fun t ht=>?_⟩
  have hh:=h t ht 0 (by norm_num)
  have he: f t=f t-f 0+f 0:=by ring
  calc |f t|=|f t-f 0+f 0|:=congrArg abs he
       _≤ |f t-f 0|+|f 0|:=abs_add_le _ _
       _≤L*|t-0|^β+|f 0|:=by linarith
       _≤L*(1+t^2)+|f 0|:=by rw [sub_zero]; exact add_le_add_left (mul_le_mul_of_nonneg_left (s_abs_rpow_bound t β hβ hβ') hL) _
       _≤_:=by nlinarith [sq_nonneg t,abs_nonneg (f 0),mul_nonneg hL ht,mul_nonneg (abs_nonneg (f 0)) ht,mul_nonneg (abs_nonneg (f 0)) (sq_nonneg t)]

/-- Math Workspace anchor: h-bcb1ff3191292818
真实半轴 Hölder 条件0<β≤1给误差≤L(x/N)^{β/2}，固定 R 时一致趋零，而 x 与 N 同阶时此估计不趋零。 -/
theorem s_holder (n:ℕ) (f:ℝ→ℝ) (L β:ℝ ) (hL:0≤L ) (hβ:0<β ) (hβ':β≤1)
    (h:∀ t≥0,∀ u≥0, |f t-f u|≤L*|t-u|^β) (x:ℝ≥0):
    |sEval n f x-f x|≤L*((x:ℝ)/sN n)^(β/2):=by
  have hf:=s_holder_growth f L β hL hβ hβ' h
  let μ:=poissonMeasure (sRate n x)
  let D:ℕ→ℝ:=fun k=>sY n k-x
  have hi:Integrable (fun k=>|f (sY n k)-f x|) μ:=((s_growth_integrable n f hf x).sub (integrable_const _)).abs
  have hD:Integrable (fun k=>|D k|^β) μ:=s_integrable_dom _ _ _ ((integrable_const _).add (s_center2_integrable n x))
    (fun k=>by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)];exact s_abs_rpow_bound _ _ hβ hβ')
  have hJ:= (Real.concaveOn_rpow (by positivity:0≤β/2) (by linarith:β/2≤1)).le_map_integral
    (μ:=μ) (f:=fun k=>D k^2) ((Real.continuous_rpow_const (by positivity:0≤β/2)).continuousOn) isClosed_Ici
    (ae_of_all _ (fun k=>show 0≤D k^2 from sq_nonneg _)) (s_center2_integrable n x)
    (by
      have he (k:ℕ):(D k^2)^(β/2)=|D k|^β:=by
        rw [←sq_abs,←Real.rpow_natCast_mul (abs_nonneg _),show ((2:ℕ):ℝ)*(β/2)=β by ring]
      simpa only [Function.comp_def,he] using hD)
  have he (k:ℕ):(D k^2)^(β/2)=|D k|^β:=by
    rw [←sq_abs,←Real.rpow_natCast_mul (abs_nonneg _),show ((2:ℕ):ℝ)*(β/2)=β by ring]
  simp_rw [he] at hJ
  change (∫ k,|D k|^β ∂μ)≤(sE (sRate n x) (fun k=>(sY n k-(x:ℝ))^2))^(β/2) at hJ
  rw [s_second_moment] at hJ
  refine (s_error_abs n f hf x).trans ((integral_mono hi (hD.const_mul L) (fun k=>h _ (s_Y_nonneg n k) _ x.property)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hJ hL

theorem s_lipschitz (n:ℕ) (f:ℝ→ℝ) (L:ℝ ) (hL:0≤L)
    (h:∀ t≥0,∀ u≥0, |f t-f u|≤L*|t-u|) (x:ℝ≥0):
    |sEval n f x-f x|≤L*Real.sqrt ((x:ℝ)/sN n):=by
  simpa [Real.sqrt_eq_rpow] using s_holder n f L 1 hL (by norm_num) le_rfl (by simpa using h) x

end LocalApproximation

section SmoothBias

structure sSmooth where
  f:ℝ→ℝ
  f₁:ℝ→ℝ
  f₂:ℝ→ℝ
  h0:ContinuousOn f (Ici 0)
  h1:ContinuousOn f₁ (Ici 0)
  h2:ContinuousOn f₂ (Ici 0)
  d0:∀ x≥0,HasDerivWithinAt f (f₁ x) (Ici 0) x
  d1:∀ x≥0,HasDerivWithinAt f₁ (f₂ x) (Ici 0) x
  M:ℝ
  hM:0≤M
  bound:∀ t≥0,|f₂ t|≤M
  uniform:UniformContinuousOn f₂ (Ici 0)

def sSeg (x t u:ℝ):ℝ:=x+u*(t-x)

theorem s_seg_nonneg {x t u:ℝ} (hx:0≤x)(ht:0≤t)(hu:u∈Icc 0 1):
    0≤sSeg x t u:=by
  unfold sSeg
  nlinarith [mul_nonneg hu.1 ht,mul_nonneg (sub_nonneg.mpr hu.2) hx]

theorem s_seg_deriv (x t u:ℝ):HasDerivAt (sSeg x t) (t-x) u:=by
  unfold sSeg
  convert ((hasDerivAt_id u).mul_const (t-x)).const_add x using 1
  ring

theorem s_seg_comp_deriv {f g:ℝ→ℝ} (hd:∀ y≥0,HasDerivWithinAt f (g y) (Ici 0) y)
    {x t u:ℝ}(hx:0≤x)(ht:0≤t)(hu:u∈Icc 0 1):
    HasDerivWithinAt (fun s=>f (sSeg x t s)) (g (sSeg x t u)*(t-x)) (Icc 0 1) u:=
  (hd _ (s_seg_nonneg hx ht hu)).comp u (s_seg_deriv x t u).hasDerivWithinAt (fun _ hs=>s_seg_nonneg hx ht hs)

theorem s_seg_cont {f:ℝ→ℝ} (hf:ContinuousOn f (Ici 0)) {x t:ℝ}(hx:0≤x)(ht:0≤t):
    ContinuousOn (fun u=>f (sSeg x t u)) (Icc 0 1):=
  hf.comp (by unfold sSeg;fun_prop) (fun _ hs=>s_seg_nonneg hx ht hs)

theorem s_path_ftc {f g:ℝ→ℝ} (hf:ContinuousOn f (Ici 0)) (hg:ContinuousOn g (Ici 0))
    (hd:∀ y≥0,HasDerivWithinAt f (g y) (Ici 0) y) {x t:ℝ}(hx:0≤x)(ht:0≤t):
    (t-x)*(∫ u in (0:ℝ)..1,g (sSeg x t u))=f t-f x:=by
  have hc:=s_seg_cont hf hx ht
  have hi:=s_seg_cont hg hx ht
  have hd':∀ u∈Ioo (0:ℝ) 1,HasDerivAt (fun r=>f (sSeg x t r)) (g (sSeg x t u)*(t-x)) u:=
    fun u hu=>(s_seg_comp_deriv hd hx ht ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num: (0:ℝ)≤1) hc hd'
    ((hi.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
  rw [intervalIntegral.integral_mul_const] at he
  simpa [sSeg,sub_eq_add_neg,mul_comm] using he

def sR (F:sSmooth) (x t:ℝ):ℝ:=∫ u in (0:ℝ)..1,(1-u)*F.f₂ (sSeg x t u)

def sRho (F:sSmooth) (x t:ℝ):ℝ:=∫ u in (0:ℝ)..1,(1-u)*(F.f₂ (sSeg x t u)-F.f₂ x)

theorem s_R_taylor (F:sSmooth) {x t:ℝ} (hx:0≤x)(ht:0≤t):
    F.f t=F.f x+F.f₁ x*(t-x)+(t-x)^2*sR F x t:=by
  have hc:=s_seg_cont F.h1 hx ht
  have hd:=s_seg_cont F.h2 hx ht
  have hh:=s_path_ftc F.h0 F.h1 F.d0 hx ht
  have hder (u:ℝ)(hu:u∈uIcc (0:ℝ) 1):
      HasDerivWithinAt (fun r=>F.f₁ (sSeg x t r)) (F.f₂ (sSeg x t u)*(t-x)) (uIcc 0 1) u:=by
    rw [uIcc_of_le (by norm_num: (0:ℝ)≤1)] at hu ⊢
    exact s_seg_comp_deriv F.d1 hx ht hu
  have hu (u:ℝ)(_:u∈uIcc (0:ℝ) 1):
      HasDerivWithinAt (fun r:ℝ=>1-r) (-1) (uIcc 0 1) u:=by
    exact ((hasDerivAt_id u).const_sub 1).hasDerivWithinAt
  have he:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hder
    (intervalIntegrable_const) ((hd.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
  have ha: (∫ u in (0:ℝ)..1,(1-u)*(F.f₂ (sSeg x t u)*(t-x)))=(t-x)*sR F x t:=by
    unfold sR
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [ha] at he
  simp only [sub_self,zero_mul,sub_zero,sub_neg_eq_add,one_mul,sSeg,zero_mul,add_zero,
    neg_one_mul,intervalIntegral.integral_neg] at he
  change (t-x)*sR F x t=0-F.f₁ x+(∫ u in (0:ℝ)..1,F.f₁ (sSeg x t u)) at he
  nlinarith [congrArg (fun r:ℝ=>(t-x)*r) he]

theorem s_one_minus_integral (a:ℝ):(∫ u in (0:ℝ)..1,(1-u)*a)=a/2:=by
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f:=fun _=>1) (g:=fun t:ℝ=>t) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
  norm_num
  ring

theorem s_weighted_abs_integral (g:ℝ→ℝ) (hg:ContinuousOn g (Icc 0 1)) (M:ℝ)
    (hb:∀ u∈Icc (0:ℝ) 1,|g u|≤M):
    |∫ u in (0:ℝ)..1,(1-u)*g u|≤M/2:=by
  have hI:IntervalIntegrable (fun u:ℝ=>(1-u)*g u) volume 0 1:=
    ((continuousOn_const.sub continuous_id.continuousOn).mul hg).intervalIntegrable_of_Icc (by norm_num)
  have hI':IntervalIntegrable (fun u:ℝ=>(1-u)*M) volume 0 1:=(by fun_prop : Continuous (fun u:ℝ=>(1-u)*M)).intervalIntegrable _ _
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  have hh:=intervalIntegral.integral_mono_on (by norm_num) hI.abs hI' (fun u hu=>by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact mul_le_mul_of_nonneg_left (hb u hu) (sub_nonneg.mpr hu.2))
  exact hh.trans_eq (s_one_minus_integral M)

theorem s_R_bound (F:sSmooth) {x t:ℝ}(hx:0≤x)(ht:0≤t):|sR F x t|≤F.M/2:=
  s_weighted_abs_integral _ (s_seg_cont F.h2 hx ht) _ (fun _ hu=>F.bound _ (s_seg_nonneg hx ht hu))

theorem s_Rho_taylor (F:sSmooth) {x t:ℝ}(hx:0≤x)(ht:0≤t):
    F.f t=F.f x+F.f₁ x*(t-x)+(F.f₂ x/2)*(t-x)^2+sRho F x t*(t-x)^2:=by
  have hc:ContinuousOn (fun u:ℝ=>(1-u)*F.f₂ (sSeg x t u)) (Icc 0 1):=
    (continuousOn_const.sub continuous_id.continuousOn).mul (s_seg_cont F.h2 hx ht)
  have hc':Continuous (fun u:ℝ=>(1-u)*F.f₂ x):=by fun_prop
  have he:sRho F x t=sR F x t-F.f₂ x/2:=by
    unfold sRho sR
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc (by norm_num)) (hc'.intervalIntegrable _ _),s_one_minus_integral]
  rw [he]
  have hh:=s_R_taylor F hx ht
  nlinarith [hh]

theorem s_smooth_growth (F:sSmooth):sGrowth F.f:=by
  let C:=|F.f 0|+|F.f₁ 0|+F.M/2
  refine ⟨C,by have hM:=F.hM;unfold C;positivity,2,fun t ht=>?_⟩
  have hh:=s_R_taylor F (by norm_num : (0:ℝ)≤0) ht
  simp only [sub_zero] at hh
  rw [hh]
  have hb:=s_R_bound F (by norm_num : (0:ℝ)≤0) ht
  calc _≤(|F.f 0|+|F.f₁ 0*t|)+|t^2*sR F 0 t|:=(abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
       _=|F.f 0|+|F.f₁ 0| *t+t^2*|sR F 0 t|:=by rw [abs_mul (F.f₁ 0) t,abs_mul (t^2) (sR F 0 t),abs_of_nonneg ht,abs_of_nonneg (sq_nonneg t)]
       _≤ |F.f 0|+|F.f₁ 0| *t+t^2*(F.M/2):=add_le_add_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) _
       _≤_:=by
          unfold C
          nlinarith [sq_nonneg t,abs_nonneg (F.f 0),abs_nonneg (F.f₁ 0),F.hM,
            mul_nonneg (abs_nonneg (F.f 0)) ht,mul_nonneg (abs_nonneg (F.f 0)) (sq_nonneg t),
            mul_nonneg (abs_nonneg (F.f₁ 0)) ht,mul_nonneg (abs_nonneg (F.f₁ 0)) (sq_nonneg t),mul_nonneg F.hM ht]

def sGlobalMod (F:sSmooth) (d:ℝ):ℝ:=
  sSup {v:ℝ|∃ a≥0,∃ b≥0,|a-b|≤d ∧ v=|F.f₂ a-F.f₂ b|}

theorem s_globalMod_bdd (F:sSmooth) (d:ℝ):
    BddAbove {v:ℝ|∃ a≥0,∃ b≥0,|a-b|≤d ∧ v=|F.f₂ a-F.f₂ b|}:=by
  refine ⟨2*F.M,?_⟩
  rintro _ ⟨a,ha,b,hb,_,rfl⟩
  exact (abs_sub _ _).trans (by linarith [F.bound a ha,F.bound b hb])

theorem s_globalMod_bound (F:sSmooth) {d a b:ℝ} (ha:0≤a)(hb:0≤b)(h:|a-b|≤d):
    |F.f₂ a-F.f₂ b|≤sGlobalMod F d:=le_csSup (s_globalMod_bdd F d) ⟨a,ha,b,hb,h,rfl⟩

theorem s_globalMod_nonneg (F:sSmooth) {d:ℝ}(hd:0≤d):0≤sGlobalMod F d:=by
  simpa using s_globalMod_bound F (a:=0) (b:=0) le_rfl le_rfl (by simpa using hd)

theorem s_globalMod_small (F:sSmooth) (ε:ℝ)(hε:0<ε):∃ d>0,sGlobalMod F d≤ε:=by
  obtain ⟨δ,hδ,h⟩:=Metric.uniformContinuousOn_iff.mp F.uniform ε hε
  refine ⟨δ/2,by positivity,?_⟩
  apply csSup_le
  · exact ⟨0,0,le_rfl,0,le_rfl,by simpa using (half_pos hδ).le,by simp⟩
  · rintro _ ⟨a,ha,b,hb,hab,rfl⟩
    have ht:dist a b<δ:=by rw [Real.dist_eq];exact hab.trans_lt (by linarith)
    exact (by simpa only [Real.dist_eq] using h a ha b hb ht : |F.f₂ a-F.f₂ b|<ε).le

theorem s_Rho_global (F:sSmooth) {x t:ℝ}(hx:0≤x)(ht:0≤t):|sRho F x t|≤F.M:=by
  have h:=s_weighted_abs_integral (fun u=>F.f₂ (sSeg x t u)-F.f₂ x)
    ((s_seg_cont F.h2 hx ht).sub continuousOn_const) (2*F.M)
    (fun u hu=>(abs_sub _ _).trans (by linarith [F.bound _ (s_seg_nonneg hx ht hu),F.bound x hx]))
  simpa [sRho] using h

theorem s_Rho_near (F:sSmooth) {x t d:ℝ}(hx:0≤x)(ht:0≤t)(h:|t-x|≤d):
    |sRho F x t|≤sGlobalMod F d/2:=by
  apply s_weighted_abs_integral _ ((s_seg_cont F.h2 hx ht).sub continuousOn_const)
  intro u hu
  apply s_globalMod_bound F (s_seg_nonneg hx ht hu) hx
  unfold sSeg
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans h

theorem s_Rho_product_integrable (F:sSmooth) (n:ℕ) (x:ℝ≥0):
    Integrable (fun k=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2) (poissonMeasure (sRate n x)):=by
  apply s_integrable_dom _ _ _ ((s_center2_integrable n x).const_mul F.M)
  intro k
  rw [abs_mul,abs_of_nonneg (sq_nonneg (sY n k-(x:ℝ)))]
  exact mul_le_mul_of_nonneg_right (s_Rho_global F x.property (s_Y_nonneg n k)) (sq_nonneg _)

theorem s_scaled_bias_exact (F:sSmooth) (n:ℕ) (x:ℝ≥0):
    sN n*(sEval n F.f x-F.f x)-((x:ℝ)*F.f₂ x/2)=
       sN n*sE (sRate n x) (fun k=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2):=by
  have he(k:ℕ):F.f (sY n k)=F.f x+F.f₁ x*(sY n k-(x:ℝ))+F.f₂ x/2*(sY n k-(x:ℝ))^2+sRho F x (sY n k)*(sY n k-(x:ℝ))^2:=
    s_Rho_taylor F x.property (s_Y_nonneg n k)
  have h1:Integrable (sY n) (poissonMeasure (sRate n x)):=by simpa using s_Y_pow_integrable n x 1
  have hD:=h1.sub (integrable_const (x:ℝ))
  unfold sEval sE
  simp only [Function.comp_apply]
  simp_rw [he]
  erw [integral_add (((integrable_const (F.f x)).add (hD.const_mul (F.f₁ x))).add ((s_center2_integrable n x).const_mul (F.f₂ x/2))) (s_Rho_product_integrable F n x),
    integral_add ((integrable_const (F.f x)).add (hD.const_mul (F.f₁ x))) ((s_center2_integrable n x).const_mul (F.f₂ x/2)),
    integral_add (integrable_const (F.f x)) (hD.const_mul (F.f₁ x)),integral_const_mul,integral_const_mul,
    integral_sub h1 (integrable_const (x:ℝ)),integral_const]
  rw [integral_const]
  simp only [probReal_univ,smul_eq_mul,one_mul]
  change sN n*(F.f x+F.f₁ x*(sE (sRate n x) (sY n)-(x:ℝ))+F.f₂ x/2*sE (sRate n x) _+sE (sRate n x) _-F.f x)-_ =_
  rw [s_Y_mean,s_second_moment]
  field_simp [(s_N_pos n).ne']
  unfold sE
  ring

theorem s_scaled_absolute_remainder_bound (F:sSmooth) (n:ℕ) (x:ℝ≥0) (d:ℝ)(hd:0<d):
    sN n*sE (sRate n x) (fun k=>|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2)≤
      (x:ℝ)*sGlobalMod F d/2+F.M/d^2*(3*(x:ℝ)^2/sN n+x/(sN n)^2):=by
  let μ:=poissonMeasure (sRate n x)
  let D:ℕ→ℝ:=fun k=>sY n k-x
  let ρ:ℕ→ℝ:=fun k=>sRho F x (sY n k)
  have hA:0≤sGlobalMod F d:=s_globalMod_nonneg F hd.le
  have hI:=s_Rho_product_integrable F n x
  have h₂:=s_center2_integrable n x
  have h₄:=s_fourth_integrable n x
  have hh:∀ k, |ρ k*D k^2|≤sGlobalMod F d/2*D k^2+F.M/d^2*D k^4:=by
    intro k
    rw [abs_mul,abs_of_nonneg (sq_nonneg (D k))]
    by_cases hk:|D k|≤d
    · exact (mul_le_mul_of_nonneg_right (s_Rho_near F x.property (s_Y_nonneg n k) hk) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg F.hM (sq_nonneg _)) (by positivity)))
    · have hD:d≤ |D k|:=le_of_lt (lt_of_not_ge hk)
      have hsq:d^2≤D k^2:=by nlinarith [abs_nonneg (D k),sq_abs (D k)]
      have habs:=s_Rho_global F x.property (s_Y_nonneg n k)
      have he:F.M*D k^2≤F.M/d^2*D k^4:=by
        calc _=F.M/d^2*(d^2*D k^2):=by field_simp [hd.ne']
             _≤F.M/d^2*(D k^2*D k^2):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (div_nonneg F.hM (sq_nonneg _))
             _=_:=by ring
      exact ((mul_le_mul_of_nonneg_right habs (sq_nonneg _)).trans he).trans
        (le_add_of_nonneg_left (mul_nonneg (div_nonneg hA (by norm_num)) (sq_nonneg _)))
  have hb:sE (sRate n x) (fun k=>|ρ k*D k^2|)≤
      sGlobalMod F d/2*sE (sRate n x) (fun k=>D k^2)+F.M/d^2*sE (sRate n x) (fun k=>D k^4):=by
    unfold sE
    refine (integral_mono hI.abs ((h₂.const_mul _).add (h₄.const_mul _)) hh).trans_eq ?_
    erw [integral_add (h₂.const_mul (sGlobalMod F d/2)) (h₄.const_mul (F.M/d^2)),integral_const_mul,integral_const_mul]
  have hh:=mul_le_mul_of_nonneg_left hb (s_N_pos n).le
  change sN n*sE (sRate n x) (fun k=>|ρ k*D k^2|)≤sN n*(sGlobalMod F d/2*sE (sRate n x) _+F.M/d^2*sE (sRate n x) _) at hh
  rw [s_second_moment,s_fourth_moment] at hh
  have he:(fun k:ℕ=>|ρ k*D k^2|)=(fun k=>|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2):=by
    funext k
    rw [abs_mul,abs_of_nonneg (sq_nonneg (D k))]
  rw [he] at hh
  convert hh using 1
  field_simp [(s_N_pos n).ne',hd.ne']


theorem s_scaled_remainder_bound (F:sSmooth) (n:ℕ) (x:ℝ≥0) (d:ℝ)(hd:0<d):
    |sN n*(sEval n F.f x-F.f x)-(x:ℝ)*F.f₂ x/2|≤
      (x:ℝ)*sGlobalMod F d/2+F.M/d^2*(3*(x:ℝ)^2/sN n+x/(sN n)^2):=by
  rw [s_scaled_bias_exact,abs_mul,abs_of_pos (s_N_pos n)]
  have he:|sE (sRate n x) (fun k=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2)|≤
      sE (sRate n x) (fun k=>|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2):=by
    unfold sE
    have hb:=abs_integral_le_integral_abs (f:=fun k:ℕ=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2) (μ:=poissonMeasure (sRate n x))
    have he' (k:ℕ):|sRho F x (sY n k)*(sY n k-(x:ℝ))^2|=|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2:=by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (sY n k-(x:ℝ)))]
    simpa only [he'] using hb
  exact (mul_le_mul_of_nonneg_left he (s_N_pos n).le).trans (s_scaled_absolute_remainder_bound F n x d hd)

/-- Math Workspace anchor: h-e3fdc7ba6238741e
真实半轴 C² 数据（零处单侧导数），二阶导数有界且一致连续，至多二次增长；实际 Taylor 积分余项近处≤ω_{f″}(δ)/2、全局≤M，真实缩放误差余项界及任意有界评价区间的一致 Voronovskaya 极限 N(S_Nf−f)→xf″/2。 -/
theorem s_voronovskaya (F:sSmooth) (R:ℝ)(hR:0≤R):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→
      |sN n*(sEval n F.f x-F.f x)-(x:ℝ)*F.f₂ x/2|<ε:=by
  intro ε hε
  obtain ⟨d,hd,hmod⟩:=s_globalMod_small F (ε/(R+1)) (by positivity)
  obtain ⟨N,hlarge⟩:=exists_nat_gt (2*(F.M/d^2*(3*R^2+R))/ε)
  refine ⟨N,fun n hn x hx=>?_⟩
  have hNpos:=s_N_pos n
  have hmod0:=s_globalMod_nonneg F hd.le
  have h₁:(x:ℝ)*sGlobalMod F d/2≤ε/2:=by
    have he:=mul_le_mul hx hmod hmod0 hR
    apply (div_le_div_iff_of_pos_right (by norm_num: (0:ℝ)<2)).mpr
    refine he.trans ?_
    apply (le_of_lt ?_)
    have hh:R*(ε/(R+1))=ε*R/(R+1):=by ring
    rw [hh]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have h₂:F.M/d^2*(3*(x:ℝ)^2/sN n+x/(sN n)^2)<ε/2:=by
    have hs:1≤sN n:=s_N_one n
    have hx2:(x:ℝ)^2≤R^2:=pow_le_pow_left₀ x.property hx 2
    have hsmall: (x:ℝ)/(sN n)^2≤R/sN n:=by
      refine (div_le_div_of_nonneg_right hx (sq_nonneg _)).trans ?_
      exact div_le_div_of_nonneg_left hR hNpos (by nlinarith [mul_nonneg hNpos.le (sub_nonneg.mpr hs)])
    have he:3*(x:ℝ)^2/sN n+x/(sN n)^2≤(3*R^2+R)/sN n:=by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (by norm_num)) hNpos.le) hsmall
    refine (mul_le_mul_of_nonneg_left he (div_nonneg F.hM (sq_nonneg _))).trans_lt ?_
    have hlarge':2*(F.M/d^2*(3*R^2+R))/ε<sN n:=by
      have h:(N:ℝ)≤n:=by exact_mod_cast hn
      unfold sN
      linarith
    have HH:= (div_lt_iff₀ hε).mp hlarge'
    have heq:F.M/d^2*((3*R^2+R)/sN n)=F.M/d^2*(3*R^2+R)/sN n:=by ring
    rw [heq]
    exact (div_lt_iff₀ hNpos).mpr (by nlinarith)
  exact (s_scaled_remainder_bound F n x d hd).trans_lt (by linarith)

theorem s_affine_exact (n:ℕ) (a b:ℝ) (x:ℝ≥0):
    sEval n (fun t=>a*t+b) x=a*(x:ℝ)+b:=by
  have hi:Integrable (sY n) (poissonMeasure (sRate n x)):=by simpa using s_Y_pow_integrable n x 1
  unfold sEval sE
  simp only [Function.comp_apply]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const]
  change a*sE (sRate n x) (sY n)+_=_
  rw [s_Y_mean]
  simp

/-- Math Workspace anchor: h-f9554768f479af10
若真实半轴 C² 数据对每个紧区间的缩放误差一致趋于0，则为仿射函数；反之仿射函数精确再现。 -/
theorem s_affine_saturation (F:sSmooth)
    (hs:∀ R>0,∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→|sN n*(sEval n F.f x-F.f x)|<ε):
    ∀ t≥0,F.f t=F.f₁ 0*t+F.f 0:=by
  have hz:∀ t>0,F.f₂ t=0:=by
    intro t ht
    let x:ℝ≥0:=⟨t,ht.le⟩
    by_contra hne
    let ε:=|t*F.f₂ t/2|/3
    have hε:0<ε:=div_pos (abs_pos.mpr (div_ne_zero (mul_ne_zero ht.ne' hne) (by norm_num))) (by norm_num)
    obtain ⟨N,hN⟩:=hs (t+1) (by linarith) ε hε
    obtain ⟨M,hM⟩:=s_voronovskaya F (t+1) (by linarith) ε hε
    let n:=max N M
    have h1:=hN n (le_max_left _ _) x (by change t≤t+1;linarith)
    have h2:=hM n (le_max_right _ _) x (by change t≤t+1;linarith)
    have hh:=abs_sub_le (t*F.f₂ t/2) (sN n*(sEval n F.f x-F.f x)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (t*F.f₂ t/2)] at hh
    change |sN n*(sEval n F.f x-F.f x)-t*F.f₂ t/2|<ε at h2
    unfold ε at h1 h2 hε
    linarith only [h1,h2,hh,hε]
  have h1:∀ t≥0,F.f₁ t=F.f₁ 0:=by
    intro t ht
    have hcont:=F.h1.mono (show Icc (0:ℝ) t⊆Ici 0 from Icc_subset_Ici_self)
    have hder:∀ v∈Ioo (0:ℝ) t,HasDerivAt F.f₁ 0 v:=by
      intro v hv
      have h:=(F.d1 v hv.1.le).hasDerivAt (Ici_mem_nhds hv.1)
      rwa [hz v hv.1] at h
    have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hder (intervalIntegrable_const (c:=(0:ℝ)))
    exact sub_eq_zero.mp (by simpa using hh.symm)
  intro t ht
  have hcont:=F.h0.mono (show Icc (0:ℝ) t⊆Ici 0 from Icc_subset_Ici_self)
  have hder:∀ v∈Ioo (0:ℝ) t,HasDerivAt F.f (F.f₁ 0) v:=by
    intro v hv
    have h:=(F.d0 v hv.1.le).hasDerivAt (Ici_mem_nhds hv.1)
    rwa [h1 v hv.1.le] at h
  have hh:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hder (intervalIntegrable_const (c:=F.f₁ 0))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
  linarith

end SmoothBias

section GeneratingAndCounterexample

theorem s_pgf_hasSum (μ:ℝ≥0) (z:ℂ):
    HasSum (fun k:ℕ=>(poissonPMFReal μ k:ℂ)*z^k) (Complex.exp ((μ:ℝ)* (z-1))):=by
  have h:HasSum (fun k:ℕ=>(((μ:ℝ):ℂ)*z)^k/(k.factorial:ℂ)) (Complex.exp ((μ:ℝ)*z)):=by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hh:=h.mul_left (Complex.exp (-(μ:ℝ)))
  rw [←Complex.exp_add,show -(↑(μ:ℝ):ℂ)+(μ:ℝ)*z=(μ:ℝ)*(z-1) by ring] at hh
  apply hh.congr_fun
  intro k
  unfold poissonPMFReal
  push_cast
  rw [mul_pow]
  ring

theorem s_cos_exact (n:ℕ) (x:ℝ≥0):
    sEval n Real.cos x=(Complex.exp ((sN n*(x:ℝ):ℝ)* (Complex.exp (Complex.I/(sN n:ℂ))-1))).re:=by
  have hg:sGrowth Real.cos:=s_bound_growth Real.cos 1 (by norm_num) (fun t _=>Real.abs_cos_le_one t)
  rw [sEval,s_integral_series _ _ (s_growth_integrable n Real.cos hg x)]
  have h:=Complex.hasSum_re (s_pgf_hasSum (sRate n x) (Complex.exp (Complex.I/(sN n:ℂ))))
  rw [←s_rate_eq,←h.tsum_eq]
  apply tsum_congr
  intro k
  rw [←Complex.exp_nat_mul]
  have he:(k:ℂ)*(Complex.I/(sN n:ℂ))=((sY n k:ℝ):ℂ)*Complex.I:=by unfold sY;push_cast;ring
  rw [he]
  simp [Function.comp_apply,Complex.mul_re,Complex.mul_im,Complex.exp_re]

def sFarX (n c:ℕ):ℝ≥0:=⟨2*Real.pi*(c:ℝ)*sN n,by have hp:=Real.pi_pos;have hN:=s_N_pos n;positivity⟩

def sCenteredExp (n c:ℕ):ℂ:=
  ((2*Real.pi*(c:ℝ)*(sN n)^2:ℝ):ℂ)*
    (Complex.exp (Complex.I/(sN n:ℂ))-1-Complex.I/(sN n:ℂ))

theorem s_exp_second_remainder (z:ℂ):
    ‖Complex.exp z-1-z-z^2/2‖≤‖z‖^3*Real.exp ‖z‖:=by
  have h:=Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  convert h using 1
  simp [Finset.sum_range_succ]
  ring

theorem s_inv_N_tendsto:Tendsto (fun n:ℕ=>(sN n)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (by unfold sN;exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem s_centered_bound (n c:ℕ):
    ‖sCenteredExp n c-(-(Real.pi*(c:ℝ):ℝ):ℂ)‖≤2*Real.pi*c*Real.exp 1/(sN n):=by
  let N:=sN n
  let z:=Complex.I/(N:ℂ)
  let a:ℂ:=(2*Real.pi*(c:ℝ)*N^2:ℝ)
  have hN0:0<N:=s_N_pos n
  have hNz:(N:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hN0.ne'
  have ha:a*z^2/2=-(Real.pi*(c:ℝ):ℂ):=by
    unfold a z
    push_cast
    rw [div_pow,Complex.I_sq]
    field_simp [hNz]
  have he:sCenteredExp n c-(-(Real.pi*(c:ℝ):ℝ):ℂ)=a*(Complex.exp z-1-z-z^2/2):=by
    change a*(Complex.exp z-1-z)-(-(Real.pi*(c:ℝ):ℝ):ℂ)=_
    have ha' : a*z^2/2=-((Real.pi*(c:ℝ):ℝ):ℂ):=by simpa only [Complex.ofReal_mul] using ha
    rw [←ha']
    ring
  rw [he,norm_mul]
  have hz:‖z‖=N⁻¹:=by
    unfold z;rw [norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN0,one_div]
  have hExp:Real.exp ‖z‖≤Real.exp 1:=by
    rw [hz]
    exact Real.exp_le_exp.mpr (inv_le_one₀ hN0 |>.mpr (s_N_one n))
  have haN:‖a‖=2*Real.pi*c*N^2:=by
    unfold a;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc _≤‖a‖*(‖z‖^3*Real.exp ‖z‖):=mul_le_mul_of_nonneg_left (s_exp_second_remainder z) (norm_nonneg _)
       _≤‖a‖*(‖z‖^3*Real.exp 1):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by positivity)) (norm_nonneg _)
       _=_:=by rw [haN,hz];unfold N;field_simp [(s_N_pos n).ne']

theorem s_centered_tendsto (c:ℕ):Tendsto (fun n=>sCenteredExp n c) atTop (𝓝 (-(Real.pi*(c:ℝ):ℝ):ℂ)):=by
  have h:Tendsto (fun n:ℕ=>2*Real.pi*c*Real.exp 1/sN n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using s_inv_N_tendsto.const_mul (2*Real.pi*(c:ℝ)*Real.exp 1)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h ε hε
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_eq_norm]
  exact (s_centered_bound n c).trans_lt (by simpa [Real.dist_eq,abs_of_pos Real.pi_pos,abs_of_pos (s_N_pos n)] using hN n hn)

theorem s_far_exp (n c:ℕ):
    Complex.exp ((sN n*(sFarX n c:ℝ):ℝ)* (Complex.exp (Complex.I/(sN n:ℂ))-1))=Complex.exp (sCenteredExp n c):=by
  have he:((sN n*(sFarX n c:ℝ):ℝ):ℂ)*(Complex.exp (Complex.I/(sN n:ℂ))-1)=
      sCenteredExp n c+((c*(n+1):ℕ):ℂ)*(2*Real.pi*Complex.I):=by
    unfold sFarX sCenteredExp sN
    push_cast
    have hne:((n:ℂ)+1)≠0:=by exact_mod_cast (show ((n:ℝ)+1)≠0 by positivity)
    field_simp [hne]
    ring
  rw [he,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]

theorem s_far_cos (n c:ℕ):Real.cos (sFarX n c:ℝ)=1:=by
  have he:(sFarX n c:ℝ)=((c*(n+1):ℕ):ℝ)*(2*Real.pi):=by unfold sFarX sN;push_cast;ring
  rw [he,Real.cos_nat_mul_two_pi]

theorem s_far_cos_limit (c:ℕ):
    Tendsto (fun n=>sEval n Real.cos (sFarX n c)) atTop (𝓝 (Real.exp (-Real.pi*(c:ℝ)))):=by
  have h: Tendsto (fun n=>Complex.exp (sCenteredExp n c)) atTop
      (𝓝 (Complex.exp (-(Real.pi*(c:ℝ):ℝ):ℂ))) :=(Complex.continuous_exp.tendsto _).comp (s_centered_tendsto c)
  have hh: Tendsto (fun n=>(Complex.exp (sCenteredExp n c)).re) atTop
      (𝓝 ((Complex.exp (-(Real.pi*(c:ℝ):ℝ):ℂ)).re)):=(Complex.continuous_re.tendsto _).comp h
  have he:(Complex.exp (-(Real.pi*(c:ℝ):ℝ):ℂ)).re=Real.exp (-Real.pi*(c:ℝ)):=by rw [←Complex.ofReal_neg,←Complex.ofReal_exp,Complex.ofReal_re];ring_nf
  rw [he] at hh
  apply hh.congr
  intro n
  rw [s_cos_exact,s_far_exp]

theorem s_far_error_limit (c:ℕ):
    Tendsto (fun n=>|sEval n Real.cos (sFarX n c)-Real.cos (sFarX n c:ℝ)|) atTop
      (𝓝 (1-Real.exp (-Real.pi*(c:ℝ)))):=by
  have h:=((s_far_cos_limit c).sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
  have he:|Real.exp (-Real.pi*(c:ℝ))-1|=1-Real.exp (-Real.pi*(c:ℝ)):=by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos,Nat.cast_nonneg (α:=ℝ) c]))),neg_sub]
  rw [he] at h
  simpa only [s_far_cos] using h

theorem s_cos_range (n:ℕ)(x:ℝ≥0):|sEval n Real.cos x|≤1:=by
  unfold sEval sE
  refine abs_integral_le_integral_abs.trans ?_
  have hi:Integrable (fun k=>|Real.cos (sY n k)|) (poissonMeasure (sRate n x)):=
    (s_growth_integrable n Real.cos (s_bound_growth _ 1 (by norm_num) (fun _ _=>Real.abs_cos_le_one _)) x).abs
  have h:=integral_mono hi (integrable_const (1:ℝ)) (fun k=>Real.abs_cos_le_one (sY n k))
  simpa using h

def sGlobalError (n:ℕ):ℝ:=sSup {e:ℝ|∃ x:ℝ≥0,e=|sEval n Real.cos x-Real.cos (x:ℝ)|}

theorem s_global_error_bound (n:ℕ) (x:ℝ≥0):
    |sEval n Real.cos x-Real.cos (x:ℝ)|≤sGlobalError n:=by
  apply le_csSup
  · refine ⟨2,?_⟩
    rintro _ ⟨y,rfl⟩
    exact (abs_sub _ _).trans (by linarith [s_cos_range n y,Real.abs_cos_le_one (y:ℝ)])
  · exact ⟨x,rfl⟩

/-- Math Workspace anchor: h-7e9b5822e84db0b1
对于每个正整数 c，真实评价点 x_N=2πcN，误差绝对值趋1−e^{-πc}，全半轴一致误差真实下极限≥1。 -/
theorem s_global_error_liminf:
    ∀ ε>0,∃ N:ℕ,∀ n≥N,1-ε≤sGlobalError n:=by
  intro ε hε
  have hc:Tendsto (fun c:ℕ=>Real.exp (-Real.pi*(c:ℝ))) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith [Real.pi_pos]:-Real.pi<0))
  obtain ⟨C,hC⟩:=Metric.tendsto_atTop.mp hc (ε/2) (by positivity)
  let c:=C+1
  have hc':Real.exp (-Real.pi*(c:ℝ))<ε/2:=by
    have h:=hC c (by unfold c;omega)
    simpa [Real.dist_eq,abs_of_pos (Real.exp_pos _)] using h
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (s_far_error_limit c) (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have he:= hN n hn
  rw [Real.dist_eq] at he
  have hb:= (abs_lt.mp he).1
  exact (show 1-ε≤ |sEval n Real.cos (sFarX n c)-Real.cos (sFarX n c:ℝ)| by linarith).trans (s_global_error_bound n (sFarX n c))

/-- Math Workspace anchor: h-1d7b9b068de6286d
真实余弦输入的 Poisson 复指数生成式；取评价点 2πN 时输入恒为1，算子值趋 e^{-π}，不可能全半轴一致收敛。 -/
theorem s_not_global_uniform:
    ¬(∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,|sEval n Real.cos x-Real.cos (x:ℝ)|<ε):=by
  intro h
  have hp:0<1-Real.exp (-Real.pi):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos Real.pi_pos))
  obtain ⟨N,hN⟩:=h ((1-Real.exp (-Real.pi))/2) (by positivity)
  obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp (s_far_error_limit 1) ((1-Real.exp (-Real.pi))/2) (by positivity)
  let n:=max N M
  have h1:=hN n (le_max_left _ _) (sFarX n 1)
  have h2:=hM n (le_max_right _ _)
  rw [Real.dist_eq] at h2
  simp only [Nat.cast_one,mul_one] at h2
  linarith [(abs_lt.mp h2).1]

end GeneratingAndCounterexample

section PairedExamples

theorem s_quad_scaled (n:ℕ) (x:ℝ≥0):
    sN n*(sEval n (fun t=>t^2) x-(x:ℝ)^2)=x:=by
  rw [s_quad_exact]
  field_simp [(s_N_pos n).ne']
  ring

theorem s_cubic_scaled (n:ℕ) (x:ℝ≥0):
    sN n*(sEval n (fun t=>t^3) x-(x:ℝ)^3)=3*(x:ℝ)^2+x/sN n:=by
  rw [s_cubic_exact]
  field_simp [(s_N_pos n).ne']
  ring

theorem s_cubic_scaled_uniform (R:ℝ)(_hR:0≤R):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→
      |sN n*(sEval n (fun t=>t^3) x-(x:ℝ)^3)-3*(x:ℝ)^2|<ε:=by
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_gt (R/ε)
  refine ⟨N,fun n hn x hx=>?_⟩
  rw [s_cubic_scaled,add_sub_cancel_left]
  have hnonneg:0≤(x:ℝ)/sN n:=div_nonneg x.property (s_N_pos n).le
  rw [abs_of_nonneg hnonneg]
  have hbig:R/ε<sN n:=by
    have h:(N:ℝ)≤n:=by exact_mod_cast hn
    unfold sN
    linarith
  exact (div_le_div_of_nonneg_right hx (s_N_pos n).le).trans_lt ((div_lt_iff₀ (s_N_pos n)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hbig]))

theorem s_holder_local (n:ℕ) (f:ℝ→ℝ) (L β R:ℝ) (hL:0≤L) (hβ:0<β) (hβ':β≤1)
    (h:∀ t≥0,∀ u≥0,|f t-f u|≤L*|t-u|^β)(x:ℝ≥0)(hx:(x:ℝ)≤R):
    |sEval n f x-f x|≤L*(R/sN n)^(β/2):=
  (s_holder n f L β hL hβ hβ' h x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg x.property (s_N_pos n).le)
      (div_le_div_of_nonneg_right hx (s_N_pos n).le) (by positivity)) hL)

theorem s_holder_uniform (f:ℝ→ℝ) (L β R:ℝ) (hL:0≤L) (hβ:0<β) (hβ':β≤1) (hR:0≤R)
    (h:∀ t≥0,∀ u≥0,|f t-f u|≤L*|t-u|^β):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→|sEval n f x-f x|<ε:=by
  have hd:Tendsto (fun n:ℕ=>R/sN n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using s_inv_N_tendsto.const_mul R
  have hpow:=hd.rpow_const (p:=β/2) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity:β/2≠0)] at hpow
  have hlim:Tendsto (fun n:ℕ=>L*(R/sN n)^(β/2)) atTop (𝓝 0):=by
    simpa only [mul_zero] using hpow.const_mul L
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N,fun n hn x hx=>(s_holder_local n f L β R hL hβ hβ' h x hx).trans_lt ?_⟩
  have hh:=hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hL (Real.rpow_nonneg (div_nonneg hR (s_N_pos n).le) _))] at hh
  exact hh

theorem s_holder_scale_not_vanish (β:ℝ)(_hβ:0<β) (n:ℕ):
    (((sN n:ℝ)/sN n)^(β/2):ℝ)=1:=by
  rw [div_self (s_N_pos n).ne',Real.one_rpow]

end PairedExamples

end
end MathLibrary.ApproximationTheory.SzaszMirakjan
