import MathLibrary.ApproximationTheory.SzaszMirakjan
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Choose.Basic

namespace MathLibrary.ApproximationTheory.BaskakovWeighted
open MeasureTheory ProbabilityTheory Set Filter Metric
open MathLibrary.ApproximationTheory.SzaszMirakjan
open scoped BigOperators Topology ENNReal NNReal Interval
noncomputable section

-- n is the predecessor of the positive number of geometric variables.
def bP (x:ℝ):ℝ:=1/(1+x)
def bQ (x:ℝ):ℝ:=x/(1+x)
def bWeight (n:ℕ)(x:ℝ)(k:ℕ):ℝ:=( (k+n).choose n:ℝ)*bQ x^k*bP x^(n+1)
theorem b_p_pos {x:ℝ}(hx:0≤x):0<bP x:=by unfold bP;positivity
theorem b_p_le {x:ℝ}(hx:0≤x):bP x≤1:=by unfold bP;exact div_le_one (by positivity) |>.mpr (by linarith)
theorem b_q_nonneg {x:ℝ}(hx:0≤x):0≤bQ x:=div_nonneg hx (by positivity)
theorem b_q_lt_one {x:ℝ}(hx:0≤x):bQ x<1:=by unfold bQ;exact (div_lt_one (by positivity)).mpr (by linarith)
theorem b_pq {x:ℝ}(hx:0≤x):1-bQ x=bP x:=by unfold bP bQ;field_simp;ring
theorem b_ratio {x:ℝ}(_hx:0≤x):bQ x=bP x*x:=by unfold bQ bP;ring
theorem b_nonneg (n:ℕ)(x:ℝ≥0)(k:ℕ):0≤bWeight n x k:=by
  unfold bWeight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (b_q_nonneg x.property) _))
    (pow_nonneg (b_p_pos x.property).le _)
theorem b_textbook_weight (n:ℕ)(x:ℝ≥0)(k:ℕ):
    bWeight n x k=((n+k).choose k:ℝ)*(x:ℝ)^k/(1+(x:ℝ))^(n+1+k):=by
  have hc:(k+n).choose n=(n+k).choose k:=by
    simpa [Nat.add_sub_cancel_right,Nat.add_comm k n] using (Nat.choose_symm (by omega : n≤k+n)).symm
  unfold bWeight bP bQ
  rw [hc,div_pow,div_pow,one_pow,pow_add]
  have hne:(1+(x:ℝ))≠0:=by positivity
  field_simp [hne]
  rw [pow_add, pow_succ (1+(x:ℝ)) n]
  ring

theorem b_weight_sum (n:ℕ)(x:ℝ≥0):HasSum (bWeight n x) 1:=by
  have h:=hasSum_choose_mul_geometric_of_norm_lt_one n (r:=bQ x)
    (by rw [Real.norm_eq_abs];exact (abs_of_nonneg (show 0≤bQ (x:ℝ) from b_q_nonneg x.property)).symm ▸ b_q_lt_one x.property)
  have hh:=h.mul_right (bP x^(n+1))
  have he:1-bQ (x:ℝ)=bP x:=b_pq x.property
  have hp:(bP (x:ℝ))^(n+1)≠0:=pow_ne_zero _ (b_p_pos x.property).ne'
  rw [he,div_mul_cancel₀ _ hp] at hh
  exact hh

def bPMF (n:ℕ)(x:ℝ≥0):PMF ℕ:=⟨fun k=>ENNReal.ofReal (bWeight n x k),by
  apply ENNReal.hasSum_coe.mpr
  rw [← Real.toNNReal_one]
  exact (b_weight_sum n x).toNNReal (b_nonneg n x)⟩
def bMeasure (n:ℕ)(x:ℝ≥0):Measure ℕ:=(bPMF n x).toMeasure
instance (n:ℕ)(x:ℝ≥0):IsProbabilityMeasure (bMeasure n x):=PMF.toMeasure.isProbabilityMeasure _
def bE (n:ℕ)(x:ℝ≥0)(g:ℕ→ℝ):ℝ:=∫ k,g k ∂bMeasure n x
def bEval (n:ℕ)(f:ℝ→ℝ)(x:ℝ≥0):ℝ:=bE n x (f ∘ sY n)

theorem b_real (n:ℕ)(x:ℝ≥0)(k:ℕ):((bPMF n x) k).toReal=bWeight n x k:=
  ENNReal.toReal_ofReal (b_nonneg n x k)

theorem b_dirac_sum (n:ℕ)(x:ℝ≥0):
    bMeasure n x=Measure.sum (fun k:ℕ=>bPMF n x k • Measure.dirac k):=by
  conv_lhs => rw [←Measure.sum_smul_dirac (bMeasure n x)]
  congr 1
  funext k
  rw [bMeasure,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]

theorem b_integrable_iff (n:ℕ)(x:ℝ≥0)(g:ℕ→ℝ):
    Integrable g (bMeasure n x) ↔ Summable (fun k=>bWeight n x k*|g k|):=by
  rw [b_dirac_sum,integrable_sum_dirac_iff (fun k=>(bPMF n x).apply_ne_top k)]
  simp only [b_real,Real.norm_eq_abs]

theorem b_series (n:ℕ)(x:ℝ≥0)(g:ℕ→ℝ)(hg:Integrable g (bMeasure n x)):
    bE n x g=∑' k,bWeight n x k*g k:=by
  unfold bE bMeasure at *
  rw [PMF.integral_eq_tsum _ _ hg]
  simp only [b_real,smul_eq_mul]

theorem b_coeff_shift (n k r:ℕ):
    (k+r+n).choose n*(k+r).descFactorial r=(n+1).ascFactorial r*(k+(n+r)).choose (n+r):=by
  have hsym₁:(k+r+n).choose n=(k+r+n).choose (k+r):=by
    simpa only [Nat.add_sub_cancel_right] using (Nat.choose_symm (by omega : n≤k+r+n)).symm
  have hsym₂:(k+r).choose r=(k+r).choose k:=by
    simpa only [Nat.add_sub_cancel_right] using (Nat.choose_symm (by omega : r≤k+r)).symm
  have hsym₃:(k+(n+r)).choose (n+r)=(k+(n+r)).choose k:=by
    simpa only [Nat.add_sub_cancel_right] using (Nat.choose_symm (by omega : n+r≤k+(n+r))).symm
  rw [hsym₁,Nat.descFactorial_eq_factorial_mul_choose,hsym₂,Nat.ascFactorial_eq_factorial_mul_choose,hsym₃]
  have h:=Nat.choose_mul (n:=k+r+n) (k:=k+r) (s:=k) (by omega)
  rw [show k+r+n-k=r+n by omega,show k+r-k=r by omega] at h
  calc _=r.factorial*((k+r+n).choose (k+r)*(k+r).choose k):=by ring
       _=r.factorial*((k+r+n).choose k*(r+n).choose r):=by rw [h]
       _=_:=by rw [Nat.add_comm r n,show k+r+n=k+(n+r) by omega];ring

theorem b_df_shift (n:ℕ)(x:ℝ≥0)(k r:ℕ):
    bWeight n x (k+r)*((k+r).descFactorial r:ℝ)=((n+1).ascFactorial r:ℝ)*(x:ℝ)^r*bWeight (n+r) x k:=by
  have h:=b_coeff_shift n k r
  have hc:(((k+r+n).choose n:ℕ):ℝ)*((k+r).descFactorial r:ℝ)=
    ((n+1).ascFactorial r:ℝ)*((k+(n+r)).choose (n+r):ℝ):=by exact_mod_cast h
  unfold bWeight
  rw [pow_add (bQ x) k r,show bQ (x:ℝ)^r=bP x^r*(x:ℝ)^r by have he:bQ (x:ℝ)=bP x*x:=b_ratio x.property;rw [he,mul_pow],show n+r+1=n+1+r by omega,pow_add (bP x) (n+1) r]
  -- Do not divide by x, so x=0 is included.
  calc _=(((k+r+n).choose n:ℝ)*((k+r).descFactorial r:ℝ))*(bQ x^k*bP x^r*(x:ℝ)^r*bP x^(n+1)):=by ring
       _=_:=by rw [hc];ring

theorem b_df_sum (n:ℕ)(x:ℝ≥0)(r:ℕ):
    HasSum (fun k=>bWeight n x k*(k.descFactorial r:ℝ)) (((n+1).ascFactorial r:ℝ)*(x:ℝ)^r):=by
  have h:HasSum (fun k=>bWeight n x (k+r)*((k+r).descFactorial r:ℝ)) (((n+1).ascFactorial r:ℝ)*(x:ℝ)^r):=by
    simp_rw [b_df_shift]
    simpa using (b_weight_sum (n+r) x).mul_left (((n+1).ascFactorial r:ℝ)*(x:ℝ)^r)
  have hz:∑ k∈Finset.range r,bWeight n x k*(k.descFactorial r:ℝ)=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hk),Nat.cast_zero,mul_zero]
  apply (hasSum_nat_add_iff' r).mp
  simpa only [hz,sub_zero] using h

theorem b_df_int (n:ℕ)(x:ℝ≥0)(r:ℕ):
    Integrable (fun k=>(k.descFactorial r:ℝ)) (bMeasure n x):=by
  apply (b_integrable_iff _ _ _).mpr
  simpa only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] using (b_df_sum n x r).summable

theorem b_df_expect (n:ℕ)(x:ℝ≥0)(r:ℕ):
    bE n x (fun k=>(k.descFactorial r:ℝ))=((n+1).ascFactorial r:ℝ)*(x:ℝ)^r:=by
  rw [b_series n x _ (b_df_int n x r)]
  exact (b_df_sum n x r).tsum_eq

theorem b_growth_summable (n:ℕ)(x:ℝ≥0)(r:ℕ):
    Summable (fun k=>bWeight n x k*((k:ℝ)+1)^r):=by
  let m:=2*r+1
  apply (_root_.summable_nat_add_iff m).mp
  have h:=((_root_.summable_nat_add_iff m).mpr (b_df_sum n x r).summable).mul_left ((4:ℝ)^r)
  apply h.of_nonneg_of_le (fun k=>mul_nonneg (b_nonneg n x _) (pow_nonneg (by positivity) _))
  intro k
  change bWeight n x (k+m)*(((k+m:ℕ):ℝ)+1)^r≤(4:ℝ)^r*(bWeight n x (k+m)*((k+m).descFactorial r:ℝ))
  have hkm:(1:ℝ)≤(k+m:ℕ):=by exact_mod_cast (show 1≤k+m by unfold m;omega)
  have hb:(((k+m:ℕ):ℝ)+1)^r≤(4:ℝ)^r*((k+m).descFactorial r:ℝ):=by
    calc _≤(4*((k+m:ℕ):ℝ)/2)^r:=pow_le_pow_left₀ (by positivity) (by linarith) _
         _=4^r*((((k+m:ℕ):ℝ)/2)^r):=by rw [show 4*((k+m:ℕ):ℝ)/2=4*(((k+m:ℕ):ℝ)/2) by ring,mul_pow]
         _≤_:=mul_le_mul_of_nonneg_left (s_df_lower _ _ (by unfold m;omega)) (by positivity)
  convert mul_le_mul_of_nonneg_left hb (b_nonneg n x (k+m)) using 1
  ring

theorem b_growth_integrable (n:ℕ)(f:ℝ→ℝ)(hf:sGrowth f)(x:ℝ≥0):
    Integrable (f ∘ sY n) (bMeasure n x):=by
  obtain ⟨C,hC,r,h⟩:=hf
  apply (b_integrable_iff _ _ _).mpr
  have hh:Summable (fun k=>C*(bWeight n x k*((k:ℝ)+1)^r)):=(b_growth_summable n x r).mul_left C
  apply hh.of_nonneg_of_le (fun k=>mul_nonneg (b_nonneg n x k) (abs_nonneg _))
  intro k
  have hk:=h (sY n k) (s_Y_nonneg n k)
  have hp:(1+sY n k)^r≤((k:ℝ)+1)^r:=pow_le_pow_left₀ (by linarith [s_Y_nonneg n k]) (by linarith [s_Y_le n k]) _
  have hbb:=hk.trans (mul_le_mul_of_nonneg_left hp hC)
  convert mul_le_mul_of_nonneg_left hbb (b_nonneg n x k) using 1
  ring

theorem b_growth_series (n:ℕ)(f:ℝ→ℝ)(hf:sGrowth f)(x:ℝ≥0):
    Summable (fun k=>((n+k).choose k:ℝ)*(x:ℝ)^k/(1+(x:ℝ))^(n+1+k)*|f (sY n k)|) ∧
    bEval n f x=∑' k,((n+k).choose k:ℝ)*(x:ℝ)^k/(1+(x:ℝ))^(n+1+k)*f (sY n k):=by
  have h:=b_growth_integrable n f hf x
  constructor
  · simpa only [Function.comp_apply,b_textbook_weight] using (b_integrable_iff _ _ _).mp h
  · simpa only [bEval,Function.comp_apply,b_textbook_weight] using b_series n x _ h

theorem b_zero_measure (n:ℕ):bMeasure n 0=Measure.dirac (0:ℕ):=by
  rw [b_dirac_sum]
  ext S hS
  rw [Measure.sum_apply _ hS,tsum_eq_single 0]
  · have he:bPMF n 0 0=1:=by change ENNReal.ofReal (bWeight n 0 0)=1;simp [bWeight,bP,bQ]
    simp [he]
  · intro b hb
    have he:bPMF n 0 b=0:=by change ENNReal.ofReal (bWeight n 0 b)=0;simp [bWeight,bP,bQ,zero_pow hb]
    simp [he]

theorem b_eval_zero (n:ℕ)(f:ℝ→ℝ):bEval n f 0=f 0:=by
  unfold bEval bE
  rw [b_zero_measure,integral_dirac]
  simp [sY]

theorem b_const (n:ℕ)(c:ℝ)(x:ℝ≥0):bEval n (fun _=>c) x=c:=by simp [bEval,bE]

theorem b_positive (n:ℕ)(f:ℝ→ℝ)(h:∀ t≥0,0≤f t)(x:ℝ≥0):0≤bEval n f x:=
  integral_nonneg (fun k=>h _ (s_Y_nonneg n k))

theorem b_linear (n:ℕ)(f g:ℝ→ℝ)(hf:sGrowth f)(hg:sGrowth g)(a b:ℝ)(x:ℝ≥0):
    bEval n (fun t=>a*f t+b*g t) x=a*bEval n f x+b*bEval n g x:=by
  unfold bEval bE
  simp only [Function.comp_apply]
  erw [integral_add ((b_growth_integrable n f hf x).const_mul a) ((b_growth_integrable n g hg x).const_mul b),integral_const_mul,integral_const_mul]
  rfl

theorem b_power_integrable (n:ℕ)(x:ℝ≥0)(r:ℕ):
    Integrable (fun k:ℕ=>(k:ℝ)^r) (bMeasure n x):=by
  apply (b_integrable_iff _ _ _).mpr
  apply (b_growth_summable n x r).of_nonneg_of_le (fun k=>mul_nonneg (b_nonneg n x k) (abs_nonneg _))
  intro k
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) (b_nonneg n x k)

theorem b_asc1 (n:ℕ):((n+1).ascFactorial 1:ℝ)=sN n:=by simp [Nat.ascFactorial_succ,sN]
theorem b_asc2 (n:ℕ):((n+1).ascFactorial 2:ℝ)=sN n*(sN n+1):=by simp [Nat.ascFactorial_succ,sN];ring
theorem b_asc3 (n:ℕ):((n+1).ascFactorial 3:ℝ)=sN n*(sN n+1)*(sN n+2):=by simp [Nat.ascFactorial_succ,sN];ring
theorem b_asc4 (n:ℕ):((n+1).ascFactorial 4:ℝ)=sN n*(sN n+1)*(sN n+2)*(sN n+3):=by simp [Nat.ascFactorial_succ,sN];ring

theorem b_raw1 (n:ℕ)(x:ℝ≥0):bE n x (fun k=>(k:ℝ))=sN n*x:=by
  simpa only [s_df_one,pow_one,b_asc1] using b_df_expect n x 1

theorem b_raw2 (n:ℕ)(x:ℝ≥0):bE n x (fun k=>(k:ℝ)^2)=sN n*(sN n+1)*(x:ℝ)^2+sN n*x:=by
  unfold bE
  simp_rw [s_df2]
  rw [integral_add (b_df_int n x 2) (b_df_int n x 1)]
  change bE n x _+bE n x _=_
  rw [b_df_expect,b_df_expect,b_asc2,b_asc1,pow_one]

theorem b_raw3 (n:ℕ)(x:ℝ≥0):bE n x (fun k=>(k:ℝ)^3)=
    sN n*(sN n+1)*(sN n+2)*(x:ℝ)^3+3*sN n*(sN n+1)*(x:ℝ)^2+sN n*x:=by
  unfold bE
  simp_rw [s_df3]
  erw [integral_add ((b_df_int n x 3).add ((b_df_int n x 2).const_mul (3:ℝ))) (b_df_int n x 1),
    integral_add (b_df_int n x 3) ((b_df_int n x 2).const_mul (3:ℝ)),integral_const_mul]
  change bE n x _+3*bE n x _+bE n x _=_
  rw [b_df_expect,b_df_expect,b_df_expect,b_asc3,b_asc2,b_asc1,pow_one]
  ring

theorem b_raw4 (n:ℕ)(x:ℝ≥0):bE n x (fun k=>(k:ℝ)^4)=
    sN n*(sN n+1)*(sN n+2)*(sN n+3)*(x:ℝ)^4+6*sN n*(sN n+1)*(sN n+2)*(x:ℝ)^3+
      7*sN n*(sN n+1)*(x:ℝ)^2+sN n*x:=by
  unfold bE
  simp_rw [s_df4]
  erw [integral_add (((b_df_int n x 4).add ((b_df_int n x 3).const_mul (6:ℝ))).add ((b_df_int n x 2).const_mul (7:ℝ))) (b_df_int n x 1),
    integral_add ((b_df_int n x 4).add ((b_df_int n x 3).const_mul (6:ℝ))) ((b_df_int n x 2).const_mul (7:ℝ)),
    integral_add (b_df_int n x 4) ((b_df_int n x 3).const_mul (6:ℝ)),integral_const_mul,integral_const_mul]
  change bE n x _+6*bE n x _+7*bE n x _+bE n x _=_
  rw [b_df_expect,b_df_expect,b_df_expect,b_df_expect,b_asc4,b_asc3,b_asc2,b_asc1,pow_one]
  ring

theorem b_Y_pow_integrable (n:ℕ)(x:ℝ≥0)(r:ℕ):
    Integrable (fun k=>(sY n k)^r) (bMeasure n x):=by
  simp_rw [sY,div_pow,div_eq_mul_inv]
  exact (b_power_integrable n x r).mul_const _

theorem b_mean (n:ℕ)(x:ℝ≥0):bE n x (sY n)=x:=by
  unfold bE sY
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const]
  change bE n x _ * _=_
  rw [b_raw1]
  field_simp [(s_N_pos n).ne']

theorem b_linear_reproduction (n:ℕ)(x:ℝ≥0):bEval n id x=x:=b_mean n x

theorem b_quad_exact (n:ℕ)(x:ℝ≥0):
    bEval n (fun t=>t^2) x=(x:ℝ)^2+x*(1+(x:ℝ))/sN n:=by
  unfold bEval bE sY
  simp only [Function.comp_apply]
  simp_rw [div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  change bE n x _ * _=_
  rw [b_raw2]
  field_simp [(s_N_pos n).ne']
  ring

/-- Math Workspace anchor: h-96f14530f09ad353
真实任意阶下降阶乘矩、采样二次和三次矩，准确首阶二次偏差。 -/
theorem b_cubic_exact (n:ℕ)(x:ℝ≥0):
    bEval n (fun t=>t^3) x=(x:ℝ)^3+3*(x:ℝ)^2*(1+(x:ℝ))/sN n+x*(1+(x:ℝ))*(1+2*(x:ℝ))/(sN n)^2:=by
  unfold bEval bE sY
  simp only [Function.comp_apply]
  simp_rw [div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  change bE n x _ * _=_
  rw [b_raw3]
  field_simp [(s_N_pos n).ne']
  ring

theorem b_center2_integrable (n:ℕ)(x:ℝ≥0):
    Integrable (fun k=>(sY n k-(x:ℝ))^2) (bMeasure n x):=by
  have h (k:ℕ):(sY n k-(x:ℝ))^2=(sY n k)^2-2*x*sY n k+(x:ℝ)^2:=by ring
  simp_rw [h]
  exact ((b_Y_pow_integrable n x 2).sub ((by simpa using b_Y_pow_integrable n x 1 : Integrable (sY n) (bMeasure n x)).const_mul _)).add (integrable_const _)

theorem b_second_moment (n:ℕ)(x:ℝ≥0):
    bE n x (fun k=>(sY n k-(x:ℝ))^2)=(x:ℝ)*(1+(x:ℝ))/sN n:=by
  unfold bE
  have he(k:ℕ):(sY n k-(x:ℝ))^2=(sY n k)^2-2*x*sY n k+(x:ℝ)^2:=by ring
  simp_rw [he]
  have hi:Integrable (sY n) (bMeasure n x):=by simpa using b_Y_pow_integrable n x 1
  erw [integral_add ((b_Y_pow_integrable n x 2).sub (hi.const_mul (2*(x:ℝ)))) (integrable_const ((x:ℝ)^2)),
    integral_sub (b_Y_pow_integrable n x 2) (hi.const_mul (2*(x:ℝ))),integral_const_mul,integral_const]
  change bEval n (fun t=>t^2) x-2*x*bE n x (sY n)+_ =_
  rw [b_quad_exact,b_mean]
  simp
  ring

theorem b_center4 (n:ℕ)(x:ℝ≥0):
    bE n x (fun k:ℕ=>((k:ℝ)-sN n*x)^4)=sN n*(x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)+
      3*(sN n)^2*(x:ℝ)^2*(1+(x:ℝ))^2:=by
  let a:ℝ:=sN n*x
  unfold bE
  have he(k:ℕ):((k:ℝ)-a)^4=(k:ℝ)^4-4*a*(k:ℝ)^3+6*a^2*(k:ℝ)^2-4*a^3*k+a^4:=by ring
  change (∫ k:ℕ,((k:ℝ)-a)^4 ∂bMeasure n x)=_
  simp_rw [he]
  have hi:Integrable (fun k:ℕ=>(k:ℝ)) (bMeasure n x):=by simpa using b_power_integrable n x 1
  erw [integral_add ((((b_power_integrable n x 4).sub ((b_power_integrable n x 3).const_mul (4*a))).add ((b_power_integrable n x 2).const_mul (6*a^2))).sub (hi.const_mul (4*a^3))) (integrable_const (a^4)),
    integral_sub (((b_power_integrable n x 4).sub ((b_power_integrable n x 3).const_mul (4*a))).add ((b_power_integrable n x 2).const_mul (6*a^2))) (hi.const_mul (4*a^3)),
    integral_add ((b_power_integrable n x 4).sub ((b_power_integrable n x 3).const_mul (4*a))) ((b_power_integrable n x 2).const_mul (6*a^2)),
    integral_sub (b_power_integrable n x 4) ((b_power_integrable n x 3).const_mul (4*a))]
  simp_rw [integral_const_mul,integral_const]
  change bE n x _-4*a*bE n x _+6*a^2*bE n x _-4*a^3*bE n x _+_ =_
  rw [b_raw4,b_raw3,b_raw2,b_raw1]
  simp
  unfold a
  ring

theorem b_center4_integrable (n:ℕ)(x:ℝ≥0):
    Integrable (fun k:ℕ=>((k:ℝ)-sN n*x)^4) (bMeasure n x):=by
  let a:ℝ:=sN n*x
  have he(k:ℕ):((k:ℝ)-a)^4=(k:ℝ)^4-4*a*(k:ℝ)^3+6*a^2*(k:ℝ)^2-4*a^3*k+a^4:=by ring
  change Integrable (fun k:ℕ=>((k:ℝ)-a)^4) _
  simp_rw [he]
  have hi:Integrable (fun k:ℕ=>(k:ℝ)) (bMeasure n x):=by simpa using b_power_integrable n x 1
  exact ((((b_power_integrable n x 4).sub ((b_power_integrable n x 3).const_mul _)).add ((b_power_integrable n x 2).const_mul _)).sub (hi.const_mul _)).add (integrable_const _)

theorem b_fourth_integrable (n:ℕ)(x:ℝ≥0):
    Integrable (fun k=>(sY n k-(x:ℝ))^4) (bMeasure n x):=by
  have he(k:ℕ):(sY n k-(x:ℝ))^4=(((k:ℝ)-sN n*x)/(sN n))^4:=by
    rw [sY];field_simp [(s_N_pos n).ne']
  simp_rw [he,div_pow,div_eq_mul_inv]
  exact (b_center4_integrable n x).mul_const _

theorem b_fourth_moment (n:ℕ)(x:ℝ≥0):
    bE n x (fun k=>(sY n k-(x:ℝ))^4)=
      3*(x:ℝ)^2*(1+(x:ℝ))^2/(sN n)^2+(x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)/(sN n)^3:=by
  have he(k:ℕ):(sY n k-(x:ℝ))^4=(((k:ℝ)-sN n*x)/(sN n))^4:=by
    rw [sY];field_simp [(s_N_pos n).ne']
  unfold bE
  simp_rw [he,div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  change bE n x _ * _=_
  rw [b_center4]
  field_simp [(s_N_pos n).ne']
  ring

theorem b_error_integral (n:ℕ) (f:ℝ→ℝ) (hf:sGrowth f) (x:ℝ≥0):
    bEval n f x-f x=∫ k,f (sY n k)-f x ∂bMeasure n x:=by
  unfold bEval bE
  erw [integral_sub (b_growth_integrable n f hf x) (integrable_const (f x))]
  simp [Function.comp_apply]

theorem b_error_abs (n:ℕ) (f:ℝ→ℝ) (hf:sGrowth f) (x:ℝ≥0):
    |bEval n f x-f x|≤∫ k,|f (sY n k)-f x| ∂bMeasure n x:=by
  rw [b_error_integral n f hf x]
  exact abs_integral_le_integral_abs

theorem b_local_bound (n:ℕ) (f:ℝ→ℝ) (R M d:ℝ) (hR:0≤R ) (hM:0≤M ) (hd:0<d ) (hd1:d≤1)
    (hb:∀ t≥0,|f t|≤M) (x:ℝ≥0) (hx:(x:ℝ)≤R):
    |bEval n f x-f x|≤sMod f (R+1) d+2*M*(R*(1+R))/(sN n*d^2):=by
  have hf:=s_bound_growth f M hM hb
  let μ:=bMeasure n x
  let A:=sMod f (R+1) d
  have hA:0≤A:=s_mod_nonneg f (by linarith) hd.le hb
  have h2:=b_center2_integrable n x
  have hi:Integrable (fun k=>|f (sY n k)-f x|) μ:=((b_growth_integrable n f hf x).sub (integrable_const _)).abs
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
  refine (b_error_abs n f hf x).trans ((integral_mono hi ((integrable_const _).add (h2.const_mul _)) hh).trans ?_)
  change (∫ k,A+(2*M/d^2)*(sY n k-(x:ℝ))^2 ∂bMeasure n x)≤_
  rw [integral_add (integrable_const A) (h2.const_mul (2*M/d^2)),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  change A+(2*M/d^2)*bE n x _≤_
  rw [b_second_moment]
  have he:(2*M/d^2)*((x:ℝ)*(1+(x:ℝ))/sN n)=2*M*((x:ℝ)*(1+(x:ℝ)))/(sN n*d^2):=by ring
  rw [he]
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hx (add_le_add_right hx 1) (by positivity) hR) (by positivity)) (mul_nonneg (s_N_pos n).le (sq_nonneg d))) A

theorem b_local_uniform (f:ℝ→ℝ)(R M:ℝ ) (hR:0≤R ) (hM:0≤M)
    (hf:ContinuousOn f (Ici 0) ) (hb:∀ t≥0,|f t|≤M):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→|bEval n f x-f x|<ε:=by
  intro ε hε
  obtain ⟨d,hd,hd1,hmod⟩:=s_mod_small f (by linarith : 0≤R+1) hf hb (ε/2) (by positivity)
  obtain ⟨N,hN⟩:=exists_nat_gt (4*M*(R*(1+R))/(ε*d^2))
  refine ⟨N,fun n hn x hx=>?_⟩
  have hbnd:=b_local_bound n f R M d hR hM hd hd1 hb x hx
  have hlt:2*M*(R*(1+R))/(sN n*d^2)<ε/2:=by
    apply (div_lt_iff₀ (mul_pos (s_N_pos n) (sq_pos_of_pos hd))).mpr
    have hN':4*M*(R*(1+R))/(ε*d^2)<sN n:=by
      have h:(N:ℝ)≤n:=by exact_mod_cast hn
      unfold sN
      linarith
    have hh:4*M*(R*(1+R))<sN n*(ε*d^2):=(div_lt_iff₀ (by positivity)).mp hN'
    nlinarith
  linarith

theorem b_integrable_dom (n:ℕ)(x:ℝ≥0)(g G:ℕ→ℝ)(hG:Integrable G (bMeasure n x))
    (h:∀ k,|g k|≤G k):Integrable g (bMeasure n x):=
  hG.mono' (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ (fun k=>by simpa [Real.norm_eq_abs] using h k))

theorem b_Rho_product_integrable (F:sSmooth) (n:ℕ) (x:ℝ≥0):
    Integrable (fun k=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2) (bMeasure n x):=by
  apply b_integrable_dom _ _ _ _ ((b_center2_integrable n x).const_mul F.M)
  intro k
  rw [abs_mul,abs_of_nonneg (sq_nonneg (sY n k-(x:ℝ)))]
  exact mul_le_mul_of_nonneg_right (s_Rho_global F x.property (s_Y_nonneg n k)) (sq_nonneg _)

theorem b_scaled_bias_exact (F:sSmooth) (n:ℕ) (x:ℝ≥0):
    sN n*(bEval n F.f x-F.f x)-((x:ℝ)*(1+(x:ℝ))*F.f₂ x/2)=
       sN n*bE n x (fun k=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2):=by
  have he(k:ℕ):F.f (sY n k)=F.f x+F.f₁ x*(sY n k-(x:ℝ))+F.f₂ x/2*(sY n k-(x:ℝ))^2+sRho F x (sY n k)*(sY n k-(x:ℝ))^2:=
    s_Rho_taylor F x.property (s_Y_nonneg n k)
  have h1:Integrable (sY n) (bMeasure n x):=by simpa using b_Y_pow_integrable n x 1
  have hD:=h1.sub (integrable_const (x:ℝ))
  unfold bEval bE
  simp only [Function.comp_apply]
  simp_rw [he]
  erw [integral_add (((integrable_const (F.f x)).add (hD.const_mul (F.f₁ x))).add ((b_center2_integrable n x).const_mul (F.f₂ x/2))) (b_Rho_product_integrable F n x),
    integral_add ((integrable_const (F.f x)).add (hD.const_mul (F.f₁ x))) ((b_center2_integrable n x).const_mul (F.f₂ x/2)),
    integral_add (integrable_const (F.f x)) (hD.const_mul (F.f₁ x)),integral_const_mul,integral_const_mul,
    integral_sub h1 (integrable_const (x:ℝ)),integral_const]
  rw [integral_const]
  simp only [probReal_univ,smul_eq_mul,one_mul]
  change sN n*(F.f x+F.f₁ x*(bE n x (sY n)-(x:ℝ))+F.f₂ x/2*bE n x _+bE n x _-F.f x)-_ =_
  rw [b_mean,b_second_moment]
  field_simp [(s_N_pos n).ne']
  unfold bE
  ring

theorem b_scaled_absolute_remainder_bound (F:sSmooth) (n:ℕ) (x:ℝ≥0) (d:ℝ)(hd:0<d):
    sN n*bE n x (fun k=>|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2)≤
      (x:ℝ)*(1+(x:ℝ))*sGlobalMod F d/2+F.M/d^2*(3*(x:ℝ)^2*(1+(x:ℝ))^2/sN n+(x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)/(sN n)^2):=by
  let μ:=bMeasure n x
  let D:ℕ→ℝ:=fun k=>sY n k-x
  let ρ:ℕ→ℝ:=fun k=>sRho F x (sY n k)
  have hA:0≤sGlobalMod F d:=s_globalMod_nonneg F hd.le
  have hI:=b_Rho_product_integrable F n x
  have h₂:=b_center2_integrable n x
  have h₄:=b_fourth_integrable n x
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
  have hb:bE n x (fun k=>|ρ k*D k^2|)≤
      sGlobalMod F d/2*bE n x (fun k=>D k^2)+F.M/d^2*bE n x (fun k=>D k^4):=by
    unfold bE
    refine (integral_mono hI.abs ((h₂.const_mul _).add (h₄.const_mul _)) hh).trans_eq ?_
    erw [integral_add (h₂.const_mul (sGlobalMod F d/2)) (h₄.const_mul (F.M/d^2)),integral_const_mul,integral_const_mul]
  have hh:=mul_le_mul_of_nonneg_left hb (s_N_pos n).le
  change sN n*bE n x (fun k=>|ρ k*D k^2|)≤sN n*(sGlobalMod F d/2*bE n x _+F.M/d^2*bE n x _) at hh
  rw [b_second_moment,b_fourth_moment] at hh
  have he:(fun k:ℕ=>|ρ k*D k^2|)=(fun k=>|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2):=by
    funext k
    rw [abs_mul,abs_of_nonneg (sq_nonneg (D k))]
  rw [he] at hh
  convert hh using 1
  field_simp [(s_N_pos n).ne',hd.ne']


theorem b_scaled_remainder_bound (F:sSmooth) (n:ℕ) (x:ℝ≥0) (d:ℝ)(hd:0<d):
    |sN n*(bEval n F.f x-F.f x)-(x:ℝ)*(1+(x:ℝ))*F.f₂ x/2|≤
      (x:ℝ)*(1+(x:ℝ))*sGlobalMod F d/2+F.M/d^2*(3*(x:ℝ)^2*(1+(x:ℝ))^2/sN n+(x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)/(sN n)^2):=by
  rw [b_scaled_bias_exact,abs_mul,abs_of_pos (s_N_pos n)]
  have he:|bE n x (fun k=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2)|≤
      bE n x (fun k=>|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2):=by
    unfold bE
    have hb:=abs_integral_le_integral_abs (f:=fun k:ℕ=>sRho F x (sY n k)*(sY n k-(x:ℝ))^2) (μ:=bMeasure n x)
    have he' (k:ℕ):|sRho F x (sY n k)*(sY n k-(x:ℝ))^2|=|sRho F x (sY n k)| *(sY n k-(x:ℝ))^2:=by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (sY n k-(x:ℝ)))]
    simpa only [he'] using hb
  exact (mul_le_mul_of_nonneg_left he (s_N_pos n).le).trans (b_scaled_absolute_remainder_bound F n x d hd)

/-- Math Workspace anchor: h-117cd639f3c03e80
真实 Baskakov 权与负二项 PMF、几何卷积、生成函数（收敛域内）、均值与中心二/四次矩、零点退化、仿射再现、局部一致及 C² Voronovskaya。 -/
theorem b_voronovskaya (F:sSmooth)(R:ℝ)(hR:0≤R):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→
      |sN n*(bEval n F.f x-F.f x)-(x:ℝ)*(1+(x:ℝ))*F.f₂ x/2|<ε:=by
  intro ε hε
  let A:=R*(1+R)
  let B:=3*R^2*(1+R)^2+A*(1+6*R+6*R^2)
  have hA:0≤A:=by unfold A;positivity
  have hB:0≤B:=by unfold B;positivity
  obtain ⟨d,hd,hmod⟩:=s_globalMod_small F (ε/(A+1)) (by positivity)
  obtain ⟨N,hlarge⟩:=exists_nat_gt (2*(F.M/d^2*B)/ε)
  refine ⟨N,fun n hn x hx=>?_⟩
  have hNpos:=s_N_pos n
  have hxA:(x:ℝ)*(1+(x:ℝ))≤A:=mul_le_mul hx (add_le_add_right hx 1) (by positivity) hR
  have hmod0:=s_globalMod_nonneg F hd.le
  have h₁:(x:ℝ)*(1+(x:ℝ))*sGlobalMod F d/2≤ε/2:=by
    have he:=mul_le_mul hxA hmod hmod0 hA
    apply (div_le_div_iff_of_pos_right (by norm_num: (0:ℝ)<2)).mpr
    refine he.trans (le_of_lt ?_)
    rw [show A*(ε/(A+1))=ε*A/(A+1) by ring]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have h₃:3*(x:ℝ)^2*(1+(x:ℝ))^2≤3*R^2*(1+R)^2:=by
    have hh:=pow_le_pow_left₀ (show 0≤(x:ℝ)*(1+(x:ℝ)) by positivity) hxA 2
    unfold A at hh
    simp only [mul_pow] at hh
    linarith only [hh]
  have hx2:(x:ℝ)^2≤R^2:=pow_le_pow_left₀ x.property hx _
  have h₄:(x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)≤A*(1+6*R+6*R^2):=
    mul_le_mul hxA (by linarith only [hx,hx2]) (by positivity) hA
  have h₂:F.M/d^2*(3*(x:ℝ)^2*(1+(x:ℝ))^2/sN n+
       (x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)/(sN n)^2)<ε/2:=by
    have hsmall:(x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)/(sN n)^2≤A*(1+6*R+6*R^2)/sN n:=by
      refine (div_le_div_of_nonneg_right h₄ (sq_nonneg _)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hNpos (by nlinarith [s_N_one n])
    have he:3*(x:ℝ)^2*(1+(x:ℝ))^2/sN n+
        (x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)/(sN n)^2≤B/sN n:=by
      unfold B;rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_right h₃ hNpos.le) hsmall
    refine (mul_le_mul_of_nonneg_left he (div_nonneg F.hM (sq_nonneg _))).trans_lt ?_
    have hlarge':2*(F.M/d^2*B)/ε<sN n:=by
      have hn':(N:ℝ)≤n:=by exact_mod_cast hn
      unfold sN
      linarith
    have HH:= (div_lt_iff₀ hε).mp hlarge'
    rw [show F.M/d^2*(B/sN n)=F.M/d^2*B/sN n by ring]
    exact (div_lt_iff₀ hNpos).mpr (by nlinarith only [HH])
  exact (b_scaled_remainder_bound F n x d hd).trans_lt (by linarith only [h₁,h₂])

-- The coefficient generating function is derived from the convergent negative-binomial series.
theorem b_pgf_inside (n:ℕ)(x:ℝ≥0)(z:ℂ)(hq:‖(bQ (x:ℝ):ℂ)*z‖<1):
    HasSum (fun k:ℕ=>(bWeight n x k:ℂ)*z^k) (1/(1+(x:ℝ)*(1-z))^(n+1)):=by
  have h:=hasSum_choose_mul_geometric_of_norm_lt_one n hq
  have hh:=h.mul_right ((bP (x:ℝ):ℂ)^(n+1))
  have he:(1-(bQ (x:ℝ):ℂ)*z)=(bP (x:ℝ):ℂ)*(1+(x:ℝ)*(1-z)):=by
    unfold bP bQ
    push_cast
    have hne:1+(x:ℝ)≠0:=by positivity
    have hc:(1:ℂ)+(x:ℝ)≠0:=by exact_mod_cast hne
    field_simp [hc]
    ring
  rw [he,mul_pow] at hh
  have hp:(bP (x:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (b_p_pos x.property).ne'
  have hden:1+(x:ℝ)*(1-z)≠0:=by
    intro hz'
    have hzero:1-(bQ (x:ℝ):ℂ)*z=0:=by rw [he,hz',mul_zero]
    have hprod:(bQ (x:ℝ):ℂ)*z=1:=by linear_combination -hzero
    rw [hprod,norm_one] at hq
    exact (lt_irrefl _) hq
  have he':1/((bP (x:ℝ):ℂ)^(n+1)*(1+(x:ℝ)*(1-z))^(n+1))*(bP (x:ℝ):ℂ)^(n+1)=1/(1+(x:ℝ)*(1-z))^(n+1):=by field_simp [hp,hden]
  rw [he'] at hh
  apply hh.congr_fun
  intro k
  unfold bWeight
  push_cast
  rw [mul_pow]
  ring

theorem b_pgf (n:ℕ)(x:ℝ≥0)(z:ℂ)(hz:‖z‖≤1):
    HasSum (fun k:ℕ=>(bWeight n x k:ℂ)*z^k) (1/(1+(x:ℝ)*(1-z))^(n+1)):=by
  have hq:‖(bQ (x:ℝ):ℂ)*z‖<1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤bQ (x:ℝ) from b_q_nonneg x.property)]
    exact (mul_le_of_le_one_right (b_q_nonneg x.property) hz).trans_lt (b_q_lt_one x.property)
  exact b_pgf_inside n x z hq

theorem b_cos_exact (n:ℕ)(x:ℝ≥0):
    bEval n Real.cos x=(1/(1+(x:ℝ)*(1-Complex.exp (Complex.I/(sN n:ℂ))))^(n+1):ℂ).re:=by
  have h:sGrowth Real.cos:=s_bound_growth _ 1 (by norm_num) (fun t _=>Real.abs_cos_le_one t)
  rw [bEval,b_series n x _ (b_growth_integrable n Real.cos h x)]
  have hz:‖Complex.exp (Complex.I/(sN n:ℂ))‖≤1:=by
    rw [Complex.norm_exp]
    have he:(Complex.I/(sN n:ℂ)).re=0:=by
      rw [Complex.div_re]
      simp
    rw [he,Real.exp_zero]
  have hh:=Complex.hasSum_re (b_pgf n x (Complex.exp (Complex.I/(sN n:ℂ))) hz)
  rw [←hh.tsum_eq]
  apply tsum_congr
  intro k
  rw [←Complex.exp_nat_mul]
  have he:(k:ℂ)*(Complex.I/(sN n:ℂ))=((sY n k:ℝ):ℂ)*Complex.I:=by unfold sY;push_cast;ring
  rw [he]
  simp [Function.comp_apply,Complex.mul_re,Complex.mul_im,Complex.exp_re]

def bFarDen (n:ℕ):ℂ:=1+(sFarX n 1:ℝ)*(1-Complex.exp (Complex.I/(sN n:ℂ)))

theorem b_far_den_limit:Tendsto bFarDen atTop (𝓝 (1-2*Real.pi*Complex.I)):=by
  have h:Tendsto (fun n:ℕ=>sCenteredExp n 1*(↑((sN n)⁻¹):ℂ)) atTop (𝓝 0):=by
    have hi:Tendsto (fun n:ℕ=>(↑((sN n)⁻¹):ℂ)) atTop (𝓝 (0:ℂ)):=by
      convert (Complex.continuous_ofReal.tendsto 0).comp s_inv_N_tendsto using 1
    simpa only [mul_zero] using (s_centered_tendsto 1).mul hi
  have hh:=h.const_sub (1-2*Real.pi*Complex.I)
  rw [sub_zero] at hh
  apply hh.congr
  intro n
  unfold bFarDen sFarX sCenteredExp
  push_cast
  have hn:(sN n:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (s_N_pos n).ne'
  field_simp [hn]
  ring

theorem b_far_norm_gt_one:1<‖(1-2*Real.pi*Complex.I:ℂ)‖:=by
  rw [Complex.norm_def]
  have he:Complex.normSq (1-2*Real.pi*Complex.I:ℂ)=1+(2*Real.pi)^2:=by
    rw [Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith [Real.pi_pos])

theorem b_far_inverse_limit:
    Tendsto (fun n:ℕ=>(1/bFarDen n^(n+1):ℂ)) atTop (𝓝 0):=by
  let q:ℝ:=(1+‖(1-2*Real.pi*Complex.I:ℂ)‖)/2
  have hq:1<q:=by unfold q;linarith [b_far_norm_gt_one]
  have hq':q<‖(1-2*Real.pi*Complex.I:ℂ)‖:=by unfold q;linarith [b_far_norm_gt_one]
  have hev:∀ᶠ n in atTop,q<‖bFarDen n‖:=(b_far_den_limit.norm.eventually (lt_mem_nhds hq'))
  have hgeo:Tendsto (fun n:ℕ=>q⁻¹^(n+1)) atTop (𝓝 0):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one₀ (by linarith) |>.mpr hq)).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hgeo ε hε,hev] with n hn hb
  rw [dist_zero_right,norm_div,norm_one,norm_pow,one_div,←inv_pow]
  have hj:(‖bFarDen n‖)⁻¹≤q⁻¹:=inv_anti₀ (by linarith) hb.le
  exact (pow_le_pow_left₀ (by positivity) hj _).trans_lt (by simpa [Real.dist_eq,abs_of_pos (show 0<q from by linarith)] using hn)

theorem b_far_cos_limit:Tendsto (fun n:ℕ=>bEval n Real.cos (sFarX n 1)) atTop (𝓝 0):=by
  have h: Tendsto (fun n:ℕ=>(1/bFarDen n^(n+1):ℂ).re) atTop (𝓝 0):=by
    convert (Complex.continuous_re.tendsto (0:ℂ)).comp b_far_inverse_limit using 1
  apply h.congr
  intro n
  rw [b_cos_exact]
  rfl

theorem b_far_error_limit:
    Tendsto (fun n:ℕ=>|bEval n Real.cos (sFarX n 1)-Real.cos (sFarX n 1:ℝ)|) atTop (𝓝 1):=by
  simpa only [s_far_cos,zero_sub,abs_neg,abs_one] using
    (b_far_cos_limit.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs

/-- Math Workspace anchor: h-1dd759ac23a8fbcc
真实余弦输入，Baskakov 复生成式、远点 x_N=2πN 的分母极限 1−2πi、模大于1，值趋0、误差趋1，全半轴无权不一致；加权趋零。 -/
theorem b_not_global_uniform:
    ¬(∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,|bEval n Real.cos x-Real.cos (x:ℝ)|<ε):=by
  intro h
  obtain ⟨N,hN⟩:=h (1/2) (by norm_num)
  obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp b_far_error_limit (1/2) (by norm_num)
  let n:=max N M
  have h1:=hN n (le_max_left _ _) (sFarX n 1)
  have h2:=hM n (le_max_right _ _)
  rw [Real.dist_eq] at h2
  linarith [(abs_lt.mp h2).1]

-- Both real positive kernels on the positive half-line.
def wMeasure (b:Bool)(n:ℕ)(x:ℝ≥0):Measure ℕ:=if b then bMeasure n x else poissonMeasure (sRate n x)
instance (b:Bool)(n:ℕ)(x:ℝ≥0):IsProbabilityMeasure (wMeasure b n x):=by cases b <;> unfold wMeasure <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance
def wEval (b:Bool)(n:ℕ)(f:ℝ→ℝ)(x:ℝ≥0):ℝ:=∫ k,f (sY n k) ∂wMeasure b n x
theorem w_eval_false (n:ℕ)(f:ℝ→ℝ)(x:ℝ≥0):wEval false n f x=sEval n f x:=rfl
theorem w_eval_true (n:ℕ)(f:ℝ→ℝ)(x:ℝ≥0):wEval true n f x=bEval n f x:=rfl
theorem w_growth_integrable (b:Bool)(n:ℕ)(f:ℝ→ℝ)(hf:sGrowth f)(x:ℝ≥0):
    Integrable (fun k=>f (sY n k)) (wMeasure b n x):=by
  cases b
  · exact s_growth_integrable n f hf x
  · exact b_growth_integrable n f hf x

theorem w_linear (b:Bool)(n:ℕ)(f g:ℝ→ℝ)(hf:sGrowth f)(hg:sGrowth g)(a c:ℝ)(x:ℝ≥0):
    wEval b n (fun t=>a*f t+c*g t) x=a*wEval b n f x+c*wEval b n g x:=by
  cases b
  · exact s_linear n f g hf hg a c x
  · exact b_linear n f g hf hg a c x

theorem w_congr (b:Bool)(n:ℕ)(f g:ℝ→ℝ)(h:∀ t≥0,f t=g t)(x:ℝ≥0):
    wEval b n f x=wEval b n g x:=by
  unfold wEval
  apply integral_congr_ae
  exact ae_of_all _ (fun k=>h _ (s_Y_nonneg n k))

theorem wEval_bound (b:Bool)(n:ℕ)(f:ℝ→ℝ)(M:ℝ)(hM:0≤M)(hf:∀ t≥0,|f t|≤M)(x:ℝ≥0):
    |wEval b n f x|≤M:=by
  unfold wEval
  refine abs_integral_le_integral_abs.trans ?_
  have hi:=w_growth_integrable b n f (s_bound_growth f M hM hf) x
  have h:=integral_mono hi.abs (integrable_const M) (fun k=>hf _ (s_Y_nonneg n k))
  simpa using h

theorem w_local_uniform (b:Bool)(f:ℝ→ℝ)(R M:ℝ)(hR:0≤R)(hM:0≤M)
    (hf:ContinuousOn f (Ici 0))(hb:∀ t≥0,|f t|≤M):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,(x:ℝ)≤R→|wEval b n f x-f x|<ε:=by
  cases b
  · exact s_local_uniform f R M hR hM hf hb
  · exact b_local_uniform f R M hR hM hf hb

def wWeight (t:ℝ):ℝ:=1+t^2
theorem w_pos (t:ℝ):0<wWeight t:=by unfold wWeight;positivity
theorem w_ge_one (t:ℝ):1≤wWeight t:=by unfold wWeight;linarith [sq_nonneg t]
def wBound (f:ℝ→ℝ)(M:ℝ):Prop:=0≤M ∧ ∀ t≥0,|f t|≤M*wWeight t
def wFinite (f:ℝ→ℝ):Prop:=∃ M,wBound f M
def wNorm (f:ℝ→ℝ):ℝ:=sSup {r:ℝ|∃ x:ℝ≥0,r=|f x|/wWeight x}
theorem w_finite_growth (f:ℝ→ℝ)(hf:wFinite f):sGrowth f:=by
  obtain ⟨M,hM,h⟩:=hf
  refine ⟨M,hM,2,fun t ht=>(h t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by unfold wWeight;nlinarith only [ht]) hM

theorem w_norm_bdd (f:ℝ→ℝ)(hf:wFinite f):BddAbove {r:ℝ|∃ x:ℝ≥0,r=|f x|/wWeight x}:=by
  obtain ⟨M,hM,h⟩:=hf
  exact ⟨M,by rintro _ ⟨x,rfl⟩;exact (div_le_iff₀ (w_pos _)).mpr (h _ x.property)⟩

theorem w_norm_point (f:ℝ→ℝ)(hf:wFinite f)(x:ℝ≥0):|f x|/wWeight x≤wNorm f:=
  le_csSup (w_norm_bdd f hf) ⟨x,rfl⟩

theorem w_norm_nonneg (f:ℝ→ℝ)(hf:wFinite f):0≤wNorm f:=
  (div_nonneg (abs_nonneg _) (w_pos _).le).trans (w_norm_point f hf 0)

theorem w_norm_le (f:ℝ→ℝ)(M:ℝ)(hf:wBound f M):wNorm f≤M:=by
  apply csSup_le
  · exact ⟨|f 0|/wWeight 0,0,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact (div_le_iff₀ (w_pos _)).mpr (hf.2 _ x.property)

theorem w_norm_bound (f:ℝ→ℝ)(hf:wFinite f):wBound f (wNorm f):=by
  refine ⟨w_norm_nonneg f hf,fun t ht=>?_⟩
  exact (div_le_iff₀ (w_pos t)).mp (w_norm_point f hf ⟨t,ht⟩)

theorem w_weight_finite:wFinite wWeight:=⟨1,by constructor;norm_num;intro t _;rw [abs_of_pos (w_pos t),one_mul]⟩

theorem w_weight_norm:wNorm wWeight=1:=by
  apply le_antisymm
  · exact w_norm_le _ 1 (by constructor;norm_num;intro t _;rw [abs_of_pos (w_pos t),one_mul])
  · simpa [abs_of_pos (w_pos 0),div_self (w_pos 0).ne'] using w_norm_point wWeight w_weight_finite 0

def wVar (b:Bool)(x:ℝ):ℝ:=if b then x*(1+x) else x
def wSharp (b:Bool):ℝ:=if b then (1+Real.sqrt 2)/2 else 1/2
def wPeak (b:Bool):ℝ≥0:=if b then ⟨1+Real.sqrt 2,by positivity⟩ else 1
theorem w_sharp_nonneg (b:Bool):0≤wSharp b:=by cases b <;> simp [wSharp];positivity
theorem w_sharp_le (b:Bool):wSharp b≤3/2:=by
  cases b
  · norm_num [wSharp]
  · simp [wSharp]
    have hs:Real.sqrt 2≤2:= Real.sqrt_le_iff.mpr (by norm_num)
    linarith
theorem w_var_nonneg (b:Bool){t:ℝ}(ht:0≤t):0≤wVar b t:=by cases b <;> simp [wVar] <;> positivity

theorem w_sharp_upper (b:Bool)(x:ℝ≥0):wVar b x/wWeight x≤wSharp b:=by
  cases b
  · unfold wVar wSharp wWeight
    simp only [Bool.false_eq_true,if_false]
    apply (div_le_iff₀ (by positivity:0<1+(x:ℝ)^2)).mpr
    nlinarith [sq_nonneg ((x:ℝ)-1)]
  · have ha:Real.sqrt 2^2=(2:ℝ):=Real.sq_sqrt (by norm_num)
    have hp:0<Real.sqrt 2:=Real.sqrt_pos.mpr (by norm_num)
    have hb:1<Real.sqrt 2:= (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hc:0≤(Real.sqrt 2-1)*((x:ℝ)-(1+Real.sqrt 2))^2:=mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg _)
    unfold wVar wSharp wWeight
    simp only [if_true]
    apply (div_le_iff₀ (by positivity:0<1+(x:ℝ)^2)).mpr
    nlinarith [hc,congrArg (fun t:ℝ=>t*(x:ℝ)) ha,congrArg (fun t:ℝ=>t*Real.sqrt 2) ha]

theorem w_sharp_attained (b:Bool):wVar b (wPeak b)/wWeight (wPeak b)=wSharp b:=by
  cases b
  · norm_num [wVar,wWeight,wSharp,wPeak]
  · simp [wVar,wWeight,wSharp,wPeak]
    have hc:Real.sqrt 2^2=(2:ℝ):=Real.sq_sqrt (by norm_num)
    have hd:1+(1+Real.sqrt 2)^2≠0:=by positivity
    field_simp [hd]
    nlinarith [hc,congrArg (fun t:ℝ=>t*Real.sqrt 2) hc]

theorem w_sharp_sup (b:Bool):sSup {r:ℝ|∃ x:ℝ≥0,r=wVar b x/wWeight x}=wSharp b:=by
  apply le_antisymm
  · exact csSup_le ⟨_,wPeak b,rfl⟩ (by rintro _ ⟨x,rfl⟩;exact w_sharp_upper b x)
  · rw [←w_sharp_attained b]
    exact le_csSup ⟨wSharp b,by rintro _ ⟨x,rfl⟩;exact w_sharp_upper b x⟩ ⟨wPeak b,rfl⟩

theorem w_quad_exact (b:Bool)(n:ℕ)(x:ℝ≥0):wEval b n (fun t=>t^2) x=(x:ℝ)^2+wVar b x/sN n:=by
  cases b
  · exact s_quad_exact n x
  · exact b_quad_exact n x

theorem w_weight_exact (b:Bool)(n:ℕ)(x:ℝ≥0):
    wEval b n wWeight x=wWeight x+wVar b x/sN n:=by
  unfold wWeight wEval
  have hi:Integrable (fun k=>sY n k^2) (wMeasure b n x):=by cases b;exact s_Y_pow_integrable n x 2;exact b_Y_pow_integrable n x 2
  rw [integral_add (integrable_const (1:ℝ)) hi,integral_const]
  simp only [probReal_univ,one_smul]
  change 1+wEval b n (fun t=>t^2) x=_
  rw [w_quad_exact]
  ring

theorem w_weight_ratio_le (b:Bool)(n:ℕ)(x:ℝ≥0):
    wEval b n wWeight x/wWeight x≤1+wSharp b/sN n:=by
  rw [w_weight_exact,add_div,div_self (w_pos _).ne',div_right_comm]
  exact add_le_add_right (div_le_div_of_nonneg_right (w_sharp_upper b x) (s_N_pos n).le) 1

theorem w_weight_ratio_eq (b:Bool)(n:ℕ):
    wEval b n wWeight (wPeak b)/wWeight (wPeak b)=1+wSharp b/sN n:=by
  rw [w_weight_exact,add_div,div_self (w_pos _).ne',div_right_comm,w_sharp_attained]

theorem w_operator_bound (b:Bool)(n:ℕ)(f:ℝ→ℝ)(M:ℝ)(hf:wBound f M)(x:ℝ≥0):
    |wEval b n f x|/wWeight x≤M*(1+wSharp b/sN n):=by
  have hi:=w_growth_integrable b n f (w_finite_growth f ⟨M,hf⟩) x
  have hw:=w_growth_integrable b n wWeight (w_finite_growth _ w_weight_finite) x
  have h:|wEval b n f x|≤M*wEval b n wWeight x:=by
    unfold wEval
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono hi.abs (hw.const_mul M) (fun k=>hf.2 _ (s_Y_nonneg n k))).trans_eq ?_
    rw [integral_const_mul]
  calc _≤(M*wEval b n wWeight x)/wWeight x:=div_le_div_of_nonneg_right h (w_pos _).le
       _=M*(wEval b n wWeight x/wWeight x):=by ring
       _≤_:=mul_le_mul_of_nonneg_left (w_weight_ratio_le b n x) hf.1

def wAct (b:Bool)(n:ℕ)(f:ℝ→ℝ)(t:ℝ):ℝ:=wEval b n f ⟨max t 0,le_max_right _ _⟩
theorem w_act_eq (b:Bool)(n:ℕ)(f:ℝ→ℝ)(x:ℝ≥0):wAct b n f x=wEval b n f x:=by
  unfold wAct
  congr 1
  exact NNReal.eq (max_eq_left x.property)

theorem w_act_finite (b:Bool)(n:ℕ)(f:ℝ→ℝ)(hf:wFinite f):wFinite (wAct b n f):=by
  refine ⟨wNorm f*(1+wSharp b/sN n),⟨mul_nonneg (w_norm_nonneg f hf) (by have h:=w_sharp_nonneg b;have hN:=s_N_pos n;positivity),?_⟩⟩
  intro t ht
  let x:ℝ≥0:=⟨t,ht⟩
  have h:=w_operator_bound b n f (wNorm f) (w_norm_bound f hf) x
  exact (div_le_iff₀ (w_pos t)).mp (by simpa only [←w_act_eq] using h)

theorem w_norm_operator (b:Bool)(n:ℕ)(f:ℝ→ℝ)(hf:wFinite f):
    wNorm (wAct b n f)≤wNorm f*(1+wSharp b/sN n):=by
  apply w_norm_le
  constructor
  · exact mul_nonneg (w_norm_nonneg f hf) (by have h:=w_sharp_nonneg b;have hN:=s_N_pos n;positivity)
  · intro t ht
    let x:ℝ≥0:=⟨t,ht⟩
    have h:=w_operator_bound b n f (wNorm f) (w_norm_bound f hf) x
    exact (div_le_iff₀ (w_pos t)).mp (by simpa only [←w_act_eq] using h)

theorem w_norm_weight_image (b:Bool)(n:ℕ):
    wNorm (wAct b n wWeight)=1+wSharp b/sN n:=by
  apply le_antisymm
  · simpa only [w_weight_norm,one_mul] using w_norm_operator b n wWeight w_weight_finite
  · have h:=w_norm_point (wAct b n wWeight) (w_act_finite b n wWeight w_weight_finite) (wPeak b)
    rw [w_act_eq,abs_of_nonneg (by rw [w_weight_exact];exact add_nonneg (w_pos _).le (div_nonneg (w_var_nonneg b (wPeak b).property) (s_N_pos n).le)),w_weight_ratio_eq] at h
    exact h

def wOpNorm (b:Bool)(n:ℕ):ℝ:=sSup {v:ℝ|∃ f:ℝ→ℝ,wFinite f∧ContinuousOn f (Ici 0)∧wNorm f≤1∧v=wNorm (wAct b n f)}

/-- Math Workspace anchor: h-25af94652ad1635c
二次尺度 x(1+x)/(1+x²) 的真实最大值 (1+√2)/2（在1+√2处），正算子精确的加权算子范数。 -/
theorem w_op_norm_exact (b:Bool)(n:ℕ):wOpNorm b n=1+wSharp b/sN n:=by
  have hw:ContinuousOn wWeight (Ici 0):=by unfold wWeight;fun_prop
  have he:1+wSharp b/sN n∈{v:ℝ|∃ f:ℝ→ℝ,wFinite f∧ContinuousOn f (Ici 0)∧wNorm f≤1∧v=wNorm (wAct b n f)}:=
    ⟨wWeight,w_weight_finite,hw,w_weight_norm.le,(w_norm_weight_image b n).symm⟩
  have hupper:∀ a∈{v:ℝ|∃ f:ℝ→ℝ,wFinite f∧ContinuousOn f (Ici 0)∧wNorm f≤1∧v=wNorm (wAct b n f)},a≤1+wSharp b/sN n:=by
    rintro _ ⟨f,hf,_,hN,rfl⟩
    exact (w_norm_operator b n f hf).trans (by have h:=w_sharp_nonneg b;have hh:=s_N_pos n;simpa using mul_le_mul_of_nonneg_right hN (by positivity:0≤1+wSharp b/sN n))
  exact le_antisymm (csSup_le ⟨_,he⟩ hupper) (le_csSup ⟨_,hupper⟩ he)

/-- Math Workspace anchor: h-4bf155da8870b00c
真实二次权重范数与两种实际概率算子；二次增长可积，紧区间统一可和级数保证连续；权重像精确式及范数上界。 -/
theorem w_op_norm_simple (b:Bool)(n:ℕ):
    wOpNorm b n≤(if b then 1+3/(2*sN n) else 1+1/(2*sN n)):=by
  rw [w_op_norm_exact]
  cases b
  · simp [wSharp];ring_nf;exact le_rfl
  · simp only [if_true]
    have h:=div_le_div_of_nonneg_right (w_sharp_le true) (s_N_pos n).le
    linarith [show (3:ℝ)/2/sN n=3/(2*sN n) by ring]


-- Uniform absolute majorants on compact intervals give continuity for polynomial-growth data.
theorem b_q_mono {x R:ℝ}(hx:0≤x)(hR:0≤R)(h:x≤R):bQ x≤bQ R:=by
  unfold bQ
  apply (div_le_div_iff₀ (by linarith:0<1+x) (by linarith:0<1+R)).mpr
  nlinarith only [h]

theorem b_series_continuous (n:ℕ)(f:ℝ→ℝ)(hf:sGrowth f)(R:ℝ≥0):
    ContinuousOn (fun t:ℝ=>∑' k,bWeight n t k*f (sY n k)) (Icc 0 (R:ℝ)):=by
  let C:ℝ:=1/(bP R)^(n+1)
  have hsum:Summable (fun k=>C*(bWeight n R k*|f (sY n k)|)):=
    ((b_integrable_iff n R _).mp (b_growth_integrable n f hf R)).mul_left C
  refine continuousOn_tsum (u:=fun k=>C*(bWeight n R k*|f (sY n k)|)) ?_ hsum ?_
  · intro k
    unfold bWeight bP bQ
    apply ContinuousOn.mul _ continuousOn_const
    apply ContinuousOn.mul
    · apply continuousOn_const.mul
      apply ContinuousOn.pow
      apply ContinuousOn.div continuous_id.continuousOn (continuousOn_const.add continuous_id.continuousOn)
      intro t ht
      change (1+t)≠0
      exact ne_of_gt (by linarith [ht.1])
    · apply ContinuousOn.pow
      exact continuousOn_const.div (continuousOn_const.add continuous_id.continuousOn) (fun t ht=>by change (1+t)≠0;exact ne_of_gt (by linarith [ht.1]))
  · intro k t ht
    let x:ℝ≥0:=⟨t,ht.1⟩
    have hp:bP t≤1:=b_p_le ht.1
    have hq:bQ t≤bQ R:=b_q_mono ht.1 R.property ht.2
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤bWeight n t k from b_nonneg n x k)]
    have hpow:bQ t^k≤bQ R^k:=pow_le_pow_left₀ (b_q_nonneg ht.1) hq _
    have hpp:bP t^(n+1)≤1:=pow_le_one₀ (b_p_pos ht.1).le hp
    have hh:bWeight n t k≤((k+n).choose n:ℝ)*bQ R^k:=by
      unfold bWeight
      calc _≤((k+n).choose n:ℝ)*bQ t^k*1:=mul_le_mul_of_nonneg_left hpp (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (b_q_nonneg ht.1) _))
           _≤_:=by rw [mul_one];exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    have he:C*bWeight n R k=((k+n).choose n:ℝ)*bQ R^k:=by
      unfold C bWeight
      have hp:bP (R:ℝ)^(n+1)≠0:=pow_ne_zero _ (b_p_pos R.property).ne'
      calc _=(((k+n).choose n:ℝ)*bQ R^k)*(bP R^(n+1)/bP R^(n+1)):=by ring
           _=_:=by rw [div_self hp,mul_one]
    change bWeight n t k*|f (sY n k)|≤C*(bWeight n R k*|f (sY n k)|)
    rw [←mul_assoc,he]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

def pWeight (n:ℕ)(t:ℝ)(k:ℕ):ℝ:=Real.exp (-(sN n*t))*(sN n*t)^k/k.factorial

theorem p_series_continuous (n:ℕ)(f:ℝ→ℝ)(hf:sGrowth f)(R:ℝ≥0):
    ContinuousOn (fun t:ℝ=>∑' k,pWeight n t k*f (sY n k)) (Icc 0 (R:ℝ)):=by
  let C:=Real.exp (sN n*R)
  have hsum:Summable (fun k=>C*(pWeight n R k*|f (sY n k)|)):=(s_growth_series n f hf R).1.mul_left C
  refine continuousOn_tsum (u:=fun k=>C*(pWeight n R k*|f (sY n k)|)) ?_ hsum ?_
  · intro k
    unfold pWeight
    fun_prop
  · intro k t ht
    have hN:=s_N_pos n
    have hp:0≤pWeight n t k:=by have h:=ht.1;unfold pWeight;positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    have hpow:(sN n*t)^k≤(sN n*R)^k:=pow_le_pow_left₀ (mul_nonneg hN.le ht.1) (mul_le_mul_of_nonneg_left ht.2 hN.le) _
    have he:Real.exp (-(sN n*t))≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hN.le ht.1))
    -- the remaining comparison is written without dividing by t, so R=0 is allowed.
    have hh:pWeight n t k≤(sN n*R)^k/k.factorial:=by
      unfold pWeight
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (mul_le_mul he hpow (pow_nonneg (mul_nonneg hN.le ht.1) _) (by norm_num)).trans_eq (one_mul _)
    have hc:C*pWeight n R k=(sN n*R)^k/k.factorial:=by
      unfold C pWeight
      rw [show Real.exp (sN n*(R:ℝ))*(Real.exp (-(sN n*(R:ℝ)))*(sN n*(R:ℝ))^k/k.factorial)=
        (Real.exp (sN n*(R:ℝ))*Real.exp (-(sN n*(R:ℝ))))*(sN n*(R:ℝ))^k/k.factorial by ring,
        ←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    change pWeight n t k*|f (sY n k)|≤C*(pWeight n R k*|f (sY n k)|)
    rw [←mul_assoc,hc]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

theorem w_act_continuous (b:Bool)(n:ℕ)(f:ℝ→ℝ)(hf:wFinite f):
    ContinuousOn (wAct b n f) (Ici 0):=by
  intro t ht
  let R:ℝ≥0:=⟨t+1,by linarith [show 0≤t from ht]⟩
  have hmem:t∈Icc 0 (R:ℝ):=⟨ht,by change t≤t+1;linarith⟩
  have hnhds:Icc 0 (R:ℝ)∈𝓝[Ici 0] t:=by
    rw [←Ici_inter_Iic]
    apply inter_mem self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show t<t+1 by linarith))
  have hCg:=w_finite_growth f hf
  cases b
  · have hc:=p_series_continuous n f hCg R
    apply (hc.congr (fun u hu=>?_ ) t hmem).mono_of_mem_nhdsWithin hnhds
    let xu:ℝ≥0:=⟨u,hu.1⟩
    have he:= (s_growth_series n f hCg xu).2
    change wAct false n f xu=_
    rw [w_act_eq,w_eval_false,he]
    rfl
  · have hc:=b_series_continuous n f hCg R
    apply (hc.congr (fun u hu=>?_ ) t hmem).mono_of_mem_nhdsWithin hnhds
    let xu:ℝ≥0:=⟨u,hu.1⟩
    change wAct true n f xu=_
    rw [w_act_eq,w_eval_true,bEval,b_series n xu _ (b_growth_integrable n f hCg xu)]
    rfl

-- Weighted convergence on the proper subspace with a finite ratio at infinity.
theorem w_bounded_weighted_uniform (b:Bool)(f:ℝ→ℝ)(M:ℝ)(hM:0≤M)(hf:ContinuousOn f (Ici 0))(hb:∀ t≥0,|f t|≤M):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,|wEval b n f x-f x|/wWeight x<ε:=by
  intro ε hε
  let R:=1+2*M/ε
  have hR:0≤R:=by unfold R;positivity
  obtain ⟨N,hN⟩:=w_local_uniform b f R M hR hM hf hb ε hε
  refine ⟨N,fun n hn x=>?_⟩
  by_cases hx:(x:ℝ)≤R
  · exact (div_le_self (abs_nonneg _) (w_ge_one _)).trans_lt (hN n hn x hx)
  · have hbound:|wEval b n f x-f x|≤2*M:=(abs_sub _ _).trans ((add_le_add (wEval_bound b n f M hM hb x) (hb _ x.property)).trans (by ring_nf;exact le_rfl))
    apply (div_lt_iff₀ (w_pos _)).mpr
    refine hbound.trans_lt ?_
    have hbig:2*M<ε*(x:ℝ):=by
      have htmp:2*M/ε<(x:ℝ):=lt_of_le_of_lt (by unfold R;linarith) (lt_of_not_ge hx)
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp htmp
    have hY:(x:ℝ)≤wWeight x:=by unfold wWeight;nlinarith [sq_nonneg ((x:ℝ)-1/2)]
    exact hbig.trans_le (mul_le_mul_of_nonneg_left hY hε.le)

theorem w_sub_bound (f g:ℝ→ℝ)(M C:ℝ)(hf:wBound f M)(hg:wBound g C):wBound (fun t=>f t-g t) (M+C):=by
  refine ⟨add_nonneg hf.1 hg.1,fun t ht=>?_⟩
  calc _≤|f t|+|g t|:=abs_sub _ _
       _≤M*wWeight t+C*wWeight t:=add_le_add (hf.2 t ht) (hg.2 t ht)
       _=_:=by ring

theorem w_weight_error_exact (b:Bool)(n:ℕ)(x:ℝ≥0):
    |wEval b n wWeight x-wWeight x|/wWeight x=wVar b x/wWeight x/sN n:=by
  rw [w_weight_exact,add_sub_cancel_left,abs_of_nonneg (show 0≤wVar b (x:ℝ)/sN n from div_nonneg (w_var_nonneg b x.property) (s_N_pos n).le),div_right_comm]

theorem w_quad_error_exact (b:Bool)(n:ℕ)(x:ℝ≥0):
    |wEval b n (fun t=>t^2) x-(x:ℝ)^2|/wWeight x=wVar b x/wWeight x/sN n:=by
  rw [w_quad_exact,add_sub_cancel_left,abs_of_nonneg (show 0≤wVar b (x:ℝ)/sN n from div_nonneg (w_var_nonneg b x.property) (s_N_pos n).le),div_right_comm]

/-- Math Workspace anchor: h-a250726a6201162d
两种实际概率算子的二次数据加权误差精确范数 wSharp/N，正 x 处不再现二次，随 N→∞ 加权误差趋零。 -/
theorem w_quad_error_sup (b:Bool)(n:ℕ):
    wNorm (fun t=>wAct b n (fun y=>y^2) t-t^2)=wSharp b/sN n:=by
  have he:∀ x:ℝ≥0, |wAct b n (fun y=>y^2) x-(x:ℝ)^2|/wWeight x=wVar b x/wWeight x/sN n:=by
    intro x
    rw [w_act_eq,w_quad_error_exact]
  unfold wNorm
  apply le_antisymm
  · refine csSup_le ⟨_,wPeak b,rfl⟩ ?_
    rintro _ ⟨x,rfl⟩
    rw [he]
    exact div_le_div_of_nonneg_right (w_sharp_upper b x) (s_N_pos n).le
  · have h:=le_csSup (show BddAbove {r:ℝ|∃ x:ℝ≥0,r=|wAct b n (fun y=>y^2) x-(x:ℝ)^2|/wWeight x} from
      ⟨wSharp b/sN n,by rintro _ ⟨x,rfl⟩;rw [he];exact div_le_div_of_nonneg_right (w_sharp_upper b x) (s_N_pos n).le⟩)
      (show |wAct b n (fun y=>y^2) (wPeak b)-(wPeak b:ℝ)^2|/wWeight (wPeak b)∈_ from ⟨wPeak b,rfl⟩)
    rw [he,w_sharp_attained] at h
    exact h

theorem w_quad_not_reproduced (b:Bool)(n:ℕ)(x:ℝ≥0)(hx:0<x):wEval b n (fun t=>t^2) x>(x:ℝ)^2:=by
  rw [w_quad_exact]
  apply lt_add_of_pos_right
  apply div_pos _ (s_N_pos n)
  cases b <;> simp [wVar] <;> positivity

def wCut (R t:ℝ):ℝ:=min 1 (max 0 (R+1-t))
theorem w_cut_cont (R:ℝ):Continuous (wCut R):=by unfold wCut;fun_prop
theorem w_cut_nonneg (R t:ℝ):0≤wCut R t:=by unfold wCut;exact le_min (by norm_num) (le_max_left _ _)
theorem w_cut_le_one (R t:ℝ):wCut R t≤1:=min_le_left _ _
theorem w_cut_eq_one {R t:ℝ}(ht:t≤R):wCut R t=1:=by
  unfold wCut
  exact min_eq_left ((show (1:ℝ)≤R+1-t by linarith).trans (le_max_right _ _))
theorem w_cut_eq_zero {R t:ℝ}(ht:R+1≤t):wCut R t=0:=by
  unfold wCut
  rw [max_eq_left (by linarith : R+1-t≤0)]
  norm_num

theorem w_cut_approx (g:ℝ→ℝ)(R η:ℝ)(hη:0≤η)(h:∀ t≥R,|g t|≤η*wWeight t):
    wBound (fun t=>g t-wCut R t*g t) η:=by
  refine ⟨hη,fun t _=>?_⟩
  change |g t-wCut R t*g t|≤η*wWeight t
  by_cases hsmall:t≤R
  · rw [w_cut_eq_one hsmall,one_mul,sub_self,abs_zero]
    exact mul_nonneg hη (w_pos t).le
  · have he:g t-wCut R t*g t=(1-wCut R t)*g t:=by ring
    rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr (w_cut_le_one R t))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [w_cut_nonneg R t])).trans (h t (le_of_lt (lt_of_not_ge hsmall)))

theorem w_cut_bounded (g:ℝ→ℝ)(R:ℝ)(_hR:0≤R)(hg:ContinuousOn g (Ici 0)):
    ∃ M≥0,∀ t≥0,|wCut R t*g t|≤M:=by
  have hc:ContinuousOn (fun t=>wCut R t*g t) (Icc 0 (R+1)):=
    (w_cut_cont R).continuousOn.mul (hg.mono Icc_subset_Ici_self)
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 0,le_max_right _ _,fun t ht=>?_⟩
  by_cases hx:t≤R+1
  · exact (by simpa only [Real.norm_eq_abs] using hM t ⟨ht,hx⟩ : |wCut R t*g t|≤M).trans (le_max_left _ _)
  · rw [w_cut_eq_zero (le_of_lt (lt_of_not_ge hx)),zero_mul,abs_zero]
    exact le_max_right _ _

-- A concrete epsilon proof: truncate only the ratio-vanishing part.
theorem w_weighted_uniform (b:Bool)(f:ℝ→ℝ)(_hf:wFinite f)(hc:ContinuousOn f (Ici 0))(L:ℝ)
    (hlim:Tendsto (fun t:ℝ=>f t/wWeight t) atTop (𝓝 L)):
    ∀ ε>0,∃ N:ℕ,∀ n≥N,∀ x:ℝ≥0,|wEval b n f x-f x|/wWeight x<ε:=by
  intro ε hε
  let η:=ε/10
  have hη:0<η:=by unfold η;positivity
  let g:=fun t:ℝ=>f t-L*wWeight t
  have hg:ContinuousOn g (Ici 0):=hc.sub (continuousOn_const.mul (by unfold wWeight;fun_prop))
  have hhlim:Tendsto (fun t:ℝ=>g t/wWeight t) atTop (𝓝 0):=by
    have he(t:ℝ):g t/wWeight t=f t/wWeight t-L:=by unfold g;field_simp [(w_pos t).ne']
    simp_rw [he]
    simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x:=L))
  obtain ⟨R₀,hR₀⟩:=Metric.tendsto_atTop.mp hhlim η hη
  let R:=max R₀ 0
  have hR:0≤R:=le_max_right _ _
  have hsmall:∀ t≥R,|g t|≤η*wWeight t:=by
    intro t ht
    have hh:=hR₀ t ((le_max_left R₀ 0).trans ht)
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (w_pos t)] at hh
    exact (div_le_iff₀ (w_pos t)).mp hh.le
  let h:=fun t:ℝ=>wCut R t*g t
  let d:=fun t:ℝ=>g t-h t
  have hd:wBound d η:=w_cut_approx g R η hη.le hsmall
  have hdg:=w_finite_growth d ⟨η,hd⟩
  obtain ⟨M,hM,hb⟩:=w_cut_bounded g R hR hg
  have hhg:=s_bound_growth h M hM hb
  have hhcont:ContinuousOn h (Ici 0):=(w_cut_cont R).continuousOn.mul hg
  obtain ⟨N,hN⟩:=w_bounded_weighted_uniform b h M hM hhcont hb (ε/4) (by positivity)
  obtain ⟨K,hK⟩:=exists_nat_gt (6*|L|/ε)
  refine ⟨max N K,fun n hn x=>?_⟩
  have hNn:N≤n:=(le_max_left _ _).trans hn
  have hKn:K≤n:=(le_max_right _ _).trans hn
  have hT:wEval b n f x=L*wEval b n wWeight x+wEval b n h x+wEval b n d x:=by
    let v:=fun t:ℝ=>L*wWeight t+h t
    have hvg:sGrowth v:=by
      refine ⟨|L|+M,by positivity,2,fun t ht=>?_⟩
      have hh:|L*wWeight t+h t|≤|L| *wWeight t+M:=(abs_add_le _ _).trans (by rw [abs_mul,abs_of_pos (w_pos _)];exact add_le_add_right (hb t ht) _)
      refine hh.trans ?_
      unfold wWeight
      nlinarith [abs_nonneg L,mul_nonneg (abs_nonneg L) ht,mul_nonneg hM ht,mul_nonneg hM (sq_nonneg t)]
    have he:∀ t≥0,f t=1*v t+1*d t:=by intro t _;unfold v d h g;ring
    rw [w_congr b n f _ he,w_linear b n v d hvg hdg 1 1 x]
    rw [show v=(fun t=>L*wWeight t+1*h t) by funext t;unfold v;ring,
      w_linear b n wWeight h (w_finite_growth _ w_weight_finite) hhg L 1 x]
    ring
  rw [hT]
  have he:L*wEval b n wWeight x+wEval b n h x+wEval b n d x-f x=
      L*(wEval b n wWeight x-wWeight x)+(wEval b n h x-h x)+(wEval b n d x-d x):=by unfold d g;ring
  rw [he]
  have hB:|(L*(wEval b n wWeight x-wWeight x)+(wEval b n h x-h x))+(wEval b n d x-d x)|≤
      |L| *|wEval b n wWeight x-wWeight x|+|wEval b n h x-h x|+|wEval b n d x-d x|:=by
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans_eq ?_)
    rw [abs_mul]
  refine (div_le_div_of_nonneg_right hB (w_pos _).le).trans_lt ?_
  rw [add_div,add_div,mul_div_assoc,w_weight_error_exact]
  have ha:|L| *(wVar b x / wWeight x / sN n)<ε/4:=by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((w_sharp_upper b x).trans (w_sharp_le b)) (s_N_pos n).le) (abs_nonneg _)).trans_lt ?_
    have hbig:6*|L|/ε<sN n:=by
      have hn':(K:ℝ)≤n:=by exact_mod_cast hKn
      unfold sN;linarith
    have hh:6*|L|<sN n*ε:=(div_lt_iff₀ hε).mp hbig
    rw [show |L| *((3:ℝ)/2/sN n)=((3:ℝ)/2*|L|)/sN n by ring]
    exact (div_lt_iff₀ (s_N_pos n)).mpr (by nlinarith only [hh])
  have hdErr:|wEval b n d x-d x|/wWeight x≤(7/2)*η:=by
    refine (div_le_div_of_nonneg_right (abs_sub _ _) (w_pos _).le).trans ?_
    rw [add_div]
    have h1:=w_operator_bound b n d η hd x
    have h2:|d x|/wWeight x≤η:=(div_le_iff₀ (w_pos _)).mpr (hd.2 _ x.property)
    have hfac:1+wSharp b/sN n≤5/2:=by
      have h:=div_le_self (w_sharp_nonneg b) (s_N_one n)
      linarith [w_sharp_le b]
    linarith [h1,h2,mul_le_mul_of_nonneg_left hfac hη.le]
  have hh:=hN n hNn x
  unfold η at hdErr
  linarith only [ha,hh,hdErr,hε]

/-- Math Workspace anchor: h-0fe355f880e750d3
真实连续二次加权函数、无穷远比值有限的子空间上，两种实际概率算子加权范数强收敛。 -/
theorem w_weighted_norm_limit (b:Bool)(f:ℝ→ℝ)(hf:wFinite f)(hc:ContinuousOn f (Ici 0))(L:ℝ)
    (hlim:Tendsto (fun t:ℝ=>f t/wWeight t) atTop (𝓝 L)):
    Tendsto (fun n:ℕ=>wNorm (fun t=>wAct b n f t-f t)) atTop (𝓝 0):=by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=w_weighted_uniform b f hf hc L hlim (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  let d:=fun t:ℝ=>wAct b n f t-f t
  have hd:wBound d (ε/2):=by
    refine ⟨by positivity,fun t ht=>?_⟩
    let x:ℝ≥0:=⟨t,ht⟩
    have he:=hN n hn x
    exact (div_le_iff₀ (w_pos t)).mp (by simpa only [←w_act_eq] using he.le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (w_norm_nonneg d ⟨ε/2,hd⟩)]
  exact (w_norm_le d (ε/2) hd).trans_lt (by linarith)

/-- Math Workspace anchor: h-1e44a6fad6e70ef4
真实余弦在两种概率算子下利用有界性与局部一致直接得加权范数趋零；远点同样加权误差趋零。 -/
theorem w_cos_weighted_direct (b:Bool):
    Tendsto (fun n:ℕ=>wNorm (fun t=>wAct b n Real.cos t-Real.cos t)) atTop (𝓝 0):=by
  have hh:=w_bounded_weighted_uniform b Real.cos 1 (by norm_num) Real.continuous_cos.continuousOn (fun t _=>Real.abs_cos_le_one t)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=hh (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  let d:=fun t:ℝ=>wAct b n Real.cos t-Real.cos t
  have hd:wBound d (ε/2):=by
    refine ⟨by positivity,fun t ht=>?_⟩
    let x:ℝ≥0:=⟨t,ht⟩
    have he:=hN n hn x
    exact (div_le_iff₀ (w_pos t)).mp (by simpa only [←w_act_eq] using he.le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (w_norm_nonneg d ⟨ε/2,hd⟩)]
  exact (w_norm_le d (ε/2) hd).trans_lt (by linarith)

theorem b_geom_single (x:ℝ≥0)(k:ℕ):bWeight 0 x k=geometricPMFReal (bP x) k:=by
  unfold bWeight geometricPMFReal
  have h:1-bQ (x:ℝ)=bP x:=b_pq x.property
  have he:1-bP (x:ℝ)=bQ x:=by linarith only [h]
  simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,he,Nat.zero_add,pow_one]

theorem b_geom_convolution (n k:ℕ)(x:ℝ≥0):
    ∑ j∈Finset.range (k+1),bWeight n x j*bWeight 0 x (k-j)=bWeight (n+1) x k:=by
  have he (j:ℕ)(hj:j∈Finset.range (k+1)):
      bWeight n x j*bWeight 0 x (k-j)=((j+n).choose n:ℝ)*bQ x^k*bP x^(n+1+1):=by
    have hk:j+(k-j)=k:=Nat.add_sub_of_le (by have h:=Finset.mem_range.mp hj;omega)
    unfold bWeight
    simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]
    rw [show bQ (x:ℝ)^k=bQ x^j*bQ x^(k-j) by rw [←pow_add,hk],pow_add (bP x) (n+1) 1,Nat.zero_add,pow_one]
    ring
  rw [Finset.sum_congr rfl he,←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_add_choose]
  unfold bWeight
  rw [show k+n+1=k+(n+1) by omega]

theorem b_quad_scaled_exact (n:ℕ)(x:ℝ≥0):
    sN n*(bEval n (fun t=>t^2) x-(x:ℝ)^2)=(x:ℝ)*(1+(x:ℝ)):=by
  rw [b_quad_exact]
  field_simp [(s_N_pos n).ne']
  ring

-- Degree-four power-series truncation: the five coefficients are kept explicitly.
structure Jet4 where
  c0:ℝ
  c1:ℝ
  c2:ℝ
  c3:ℝ
  c4:ℝ

def jAdd (a b:Jet4):Jet4:=⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3,a.c4+b.c4⟩
def jScale (s:ℝ)(a:Jet4):Jet4:=⟨s*a.c0,s*a.c1,s*a.c2,s*a.c3,s*a.c4⟩
def jMul (a b:Jet4):Jet4:=⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,
  a.c0*b.c2+a.c1*b.c1+a.c2*b.c0,a.c0*b.c3+a.c1*b.c2+a.c2*b.c1+a.c3*b.c0,
  a.c0*b.c4+a.c1*b.c3+a.c2*b.c2+a.c3*b.c1+a.c4*b.c0⟩
def jOne:Jet4:=⟨1,0,0,0,0⟩
def jT:Jet4:=⟨0,1,0,0,0⟩
def jExp (u:Jet4):Jet4:=
  jAdd jOne (jAdd u (jAdd (jScale (1/2) (jMul u u))
   (jAdd (jScale (1/6) (jMul (jMul u u) u)) (jScale (1/24) (jMul (jMul u u) (jMul u u))))))
def jNegLog (u:Jet4):Jet4:=
  jAdd u (jAdd (jScale (1/2) (jMul u u))
   (jAdd (jScale (1/3) (jMul (jMul u u) u)) (jScale (1/4) (jMul (jMul u u) (jMul u u)))))
theorem j_exp_zero (a b c d:ℝ):
    jExp ⟨0,a,b,c,d⟩=⟨1,a,b+a^2/2,c+a*b+a^3/6,d+a*c+b^2/2+a^2*b/2+a^4/24⟩:=by
  simp only [jExp,jMul,jScale,jAdd,jOne]
  congr 1 <;> ring

def jU:Jet4:=⟨0,1,1/2,1/6,1/24⟩

-- Coefficients of -N log(1-x(e^t-1)) up to t^4.
def bLogJet (n:ℕ)(x:ℝ):Jet4:=jScale (sN n) (jNegLog (jScale x jU))
def bCenteredLogJet (n:ℕ)(x:ℝ):Jet4:=jAdd (bLogJet n x) (jScale (-(sN n*x)) jT)
theorem b_log_jet_coeffs (n:ℕ)(x:ℝ):
    bLogJet n x=⟨0,sN n*x,sN n*x*(1+x)/2,sN n*x*(1+x)*(1+2*x)/6,
      sN n*x*(1+x)*(1+6*x+6*x^2)/24⟩:=by
  simp only [bLogJet,jNegLog,jScale,jU,jMul,jAdd]
  congr 1 <;> ring

theorem b_centered_log_jet_coeffs (n:ℕ)(x:ℝ):
    bCenteredLogJet n x=⟨0,0,sN n*x*(1+x)/2,sN n*x*(1+x)*(1+2*x)/6,
      sN n*x*(1+x)*(1+6*x+6*x^2)/24⟩:=by
  rw [bCenteredLogJet,b_log_jet_coeffs]
  simp only [jAdd,jScale,jT]
  congr 1 <;> ring

theorem b_centered_exp_jet_fourth (n:ℕ)(x:ℝ):
    24*(jExp (bCenteredLogJet n x)).c4=
      sN n*x*(1+x)*(1+6*x+6*x^2)+3*(sN n)^2*x^2*(1+x)^2:=by
  rw [b_centered_log_jet_coeffs,j_exp_zero]
  simp only
  ring

def bMomentJet (n:ℕ)(x:ℝ≥0):Jet4:=⟨1,bE n x (fun k=>(k:ℝ)),bE n x (fun k=>(k:ℝ)^2)/2,
  bE n x (fun k=>(k:ℝ)^3)/6,bE n x (fun k=>(k:ℝ)^4)/24⟩
theorem b_moment_jet_log (n:ℕ)(x:ℝ≥0):bMomentJet n x=jExp (bLogJet n x):=by
  rw [b_log_jet_coeffs,j_exp_zero]
  unfold bMomentJet
  rw [b_raw1,b_raw2,b_raw3,b_raw4]
  congr 1 <;> ring

theorem b_jet_centered_fourth (n:ℕ)(x:ℝ≥0):
    (jMul (bMomentJet n x) (jExp (jScale (-(sN n*(x:ℝ))) jT))).c4=(jExp (bCenteredLogJet n x)).c4:=by
  rw [b_moment_jet_log,b_log_jet_coeffs,b_centered_log_jet_coeffs,j_exp_zero,j_exp_zero]
  simp only [jScale,jT,mul_zero,mul_one,j_exp_zero,jMul]
  ring

theorem b_center4_jet_expectation (n:ℕ)(x:ℝ≥0):
    bE n x (fun k:ℕ=>((k:ℝ)-sN n*x)^4)=
      24*(jMul (bMomentJet n x) (jExp (jScale (-(sN n*(x:ℝ))) jT))).c4:=by
  let a:ℝ:=sN n*x
  have he(k:ℕ):((k:ℝ)-a)^4=(k:ℝ)^4-4*a*(k:ℝ)^3+6*a^2*(k:ℝ)^2-4*a^3*k+a^4:=by ring
  change bE n x (fun k:ℕ=>((k:ℝ)-a)^4)=_
  unfold bE
  simp_rw [he]
  have hi:Integrable (fun k:ℕ=>(k:ℝ)) (bMeasure n x):=by simpa using b_power_integrable n x 1
  erw [integral_add ((((b_power_integrable n x 4).sub ((b_power_integrable n x 3).const_mul (4*a))).add ((b_power_integrable n x 2).const_mul (6*a^2))).sub (hi.const_mul (4*a^3))) (integrable_const (a^4)),
    integral_sub (((b_power_integrable n x 4).sub ((b_power_integrable n x 3).const_mul (4*a))).add ((b_power_integrable n x 2).const_mul (6*a^2))) (hi.const_mul (4*a^3)),
    integral_add ((b_power_integrable n x 4).sub ((b_power_integrable n x 3).const_mul (4*a))) ((b_power_integrable n x 2).const_mul (6*a^2)),
    integral_sub (b_power_integrable n x 4) ((b_power_integrable n x 3).const_mul (4*a))]
  simp_rw [integral_const_mul,integral_const]
  change bE n x _-4*a*bE n x _+6*a^2*bE n x _-4*a^3*bE n x _+_ =_
  simp only [probReal_univ,one_smul]
  simp only [bMomentJet,jScale,jT,mul_zero,mul_one,j_exp_zero,jMul]
  unfold a
  ring

/-- Math Workspace anchor: h-56071cc16ce52e64
真实矩生成函数前四阶的截断系数，几何对数系数的中心化使一阶消失；从四阶与二阶平方关系独立核验真实四次中心矩。 -/
theorem b_center4_via_log (n:ℕ)(x:ℝ≥0):
    bE n x (fun k:ℕ=>((k:ℝ)-sN n*x)^4)=sN n*(x:ℝ)*(1+(x:ℝ))*(1+6*(x:ℝ)+6*(x:ℝ)^2)+
      3*(sN n)^2*(x:ℝ)^2*(1+(x:ℝ))^2:=by
  rw [b_center4_jet_expectation,b_jet_centered_fourth,b_centered_exp_jet_fourth]

theorem w_quad_norm_limit (b:Bool):
    Tendsto (fun n:ℕ=>wNorm (fun t=>wAct b n (fun y=>y^2) t-t^2)) atTop (𝓝 0):=by
  simp_rw [w_quad_error_sup,div_eq_mul_inv]
  simpa only [mul_zero] using s_inv_N_tendsto.const_mul (wSharp b)

theorem w_cos_ratio_limit:Tendsto (fun t:ℝ=>Real.cos t/wWeight t) atTop (𝓝 0):=by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  refine ⟨1+1/ε,fun t ht=>?_⟩
  have hY:t≤wWeight t:=by unfold wWeight;nlinarith [sq_nonneg (t-1/2)]
  have hbig:1<ε*t:=by
    have h:1/ε<t:=lt_of_lt_of_le (by linarith) ht
    simpa [mul_comm] using (div_lt_iff₀ hε).mp h
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (w_pos t)]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (w_pos _).le).trans_lt
    ((div_lt_iff₀ (w_pos t)).mpr (hbig.trans_le (mul_le_mul_of_nonneg_left hY hε.le)))

theorem b_cos_far_weighted:Tendsto (fun n:ℕ=>|bEval n Real.cos (sFarX n 1)-Real.cos (sFarX n 1:ℝ)|/wWeight (sFarX n 1:ℝ)) atTop (𝓝 0):=by
  have h:=w_bounded_weighted_uniform true Real.cos 1 (by norm_num) Real.continuous_cos.continuousOn (fun t _=>Real.abs_cos_le_one t)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,fun n hn=>?_⟩
  have hh:=hN n hn (sFarX n 1)
  rw [w_eval_true] at hh
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (abs_nonneg _) (w_pos _).le)] using hh

end
end MathLibrary.ApproximationTheory.BaskakovWeighted
