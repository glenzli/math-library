import MathLibrary.AnalyticCombinatorics.InvolutionParityGaussianLimit
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- Real centered exponential transform of the genuine Poisson mass. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoissonCenteredExp_hasSum (r : ℝ≥0) (s : ℝ) :
    HasSum (fun k : ℕ=>poissonPMFReal r k*Real.exp (s*((k:ℝ)-(r:ℝ))))
      (Real.exp ((r:ℝ)*(Real.exp s-1-s))) := by
  let a:ℝ:=r
  have h := (NormedSpace.expSeries_div_hasSum_exp (a*Real.exp s)).mul_left (Real.exp (-a-s*a))
  rw [←Real.exp_eq_exp_ℝ,←Real.exp_add] at h
  convert h using 1
  · funext k
    unfold poissonPMFReal
    change Real.exp (-a)*a^k/(k.factorial:ℝ)*Real.exp (s*((k:ℝ)-a)) =
      Real.exp (-a-s*a)*((a*Real.exp s)^k/(k.factorial:ℝ))
    rw [mul_sub,Real.exp_sub,Real.exp_sub,mul_pow,mul_comm s (k:ℝ),Real.exp_nat_mul]
    ring
  · congr 1
    ring

/-- Recover the actual standard Poisson measure as a sum of genuine atoms. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoissonMeasure_atoms (r : ℝ≥0) :
    poissonMeasure r=Measure.sum (fun k : ℕ=>(poissonPMF r k) • Measure.dirac k) := by
  apply Measure.ext_of_singleton
  intro k
  rw [poissonMeasure,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    Measure.sum_apply _ (MeasurableSet.singleton _),tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

/-- Actual Poisson integrability from a summable real weighted series. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoisson_integrable (r : ℝ≥0) {g : ℕ→ℝ}
    (hg : Summable (fun k=>poissonPMFReal r k*g k)) : Integrable g (poissonMeasure r) := by
  rw [involutionPoissonMeasure_atoms]
  apply integrable_sum_dirac (fun _=>PMF.apply_ne_top _ _)
  simp_rw [poissonCentralMass_pmf,Real.norm_eq_abs]
  convert hg.norm using 1
  ext k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg poissonPMFReal_nonneg]

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoisson_integral (r : ℝ≥0) {g : ℕ→ℝ}
    (hg : Summable (fun k=>poissonPMFReal r k*g k)) :
    (∫ k,g k ∂poissonMeasure r)=∑' k,poissonPMFReal r k*g k := by
  rw [poissonMeasure,PMF.integral_eq_tsum _ _ (involutionPoisson_integrable r hg)]
  simp_rw [poissonCentralMass_pmf,smul_eq_mul]

/-- Actual centered Poisson mgf on the whole real line; this is the
source generating function, not a formal series with unverified moments. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoisson_centered_mgf (r : ℝ≥0) :
    mgf (fun k : ℕ=>(k:ℝ)-(r:ℝ)) (poissonMeasure r)=
      (fun s=>Real.exp ((r:ℝ)*(Real.exp s-1-s))) := by
  funext s
  rw [mgf,involutionPoisson_integral r (involutionPoissonCenteredExp_hasSum r s).summable,
    (involutionPoissonCenteredExp_hasSum r s).tsum_eq]

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoisson_centered_expSet (r : ℝ≥0) :
    integrableExpSet (fun k : ℕ=>(k:ℝ)-(r:ℝ)) (poissonMeasure r)=univ := by
  ext s
  simp only [mem_univ,iff_true]
  exact involutionPoisson_integrable r (involutionPoissonCenteredExp_hasSum r s).summable

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
def involutionCenteredExp (a s : ℝ) : ℝ := Real.exp (a*(Real.exp s-1-s))
/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
def involutionCenteredExpP (a s : ℝ) : ℝ := a*(Real.exp s-1)
/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
def involutionCenteredExpQ (a s : ℝ) : ℝ := a*Real.exp s

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExp_hasDeriv (a s : ℝ) :
    HasDerivAt (involutionCenteredExp a)
      (involutionCenteredExpP a s*involutionCenteredExp a s) s := by
  have h := ((((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)).const_mul a).exp
  change HasDerivAt (involutionCenteredExp a) (involutionCenteredExp a s*involutionCenteredExpP a s) s at h
  simpa only [mul_comm] using h

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExpP_hasDeriv (a s : ℝ) :
    HasDerivAt (involutionCenteredExpP a) (involutionCenteredExpQ a s) s := by
  exact ((Real.hasDerivAt_exp s).sub_const 1).const_mul a

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExpQ_hasDeriv (a s : ℝ) :
    HasDerivAt (involutionCenteredExpQ a) (involutionCenteredExpQ a s) s :=
  (Real.hasDerivAt_exp s).const_mul a

/-- Differentiate the actual smooth exponential generating function
four times. The third and fourth derivative formulas are derived,
not stipulated by their values at zero. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExp_deriv_one (a : ℝ) :
    iteratedDeriv 1 (involutionCenteredExp a)=fun s=>
      involutionCenteredExpP a s*involutionCenteredExp a s := by
  funext s
  rw [iteratedDeriv_one]
  exact (involutionCenteredExp_hasDeriv a s).deriv

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExp_deriv_two (a : ℝ) :
    iteratedDeriv 2 (involutionCenteredExp a)=fun s=>
      (involutionCenteredExpQ a s+(involutionCenteredExpP a s)^2)*involutionCenteredExp a s := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,involutionCenteredExp_deriv_one]
  funext s
  have h:=(involutionCenteredExpP_hasDeriv a s).mul (involutionCenteredExp_hasDeriv a s)
  convert h.deriv using 1
  ring

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExp_deriv_three (a : ℝ) :
    iteratedDeriv 3 (involutionCenteredExp a)=fun s=>
      (involutionCenteredExpQ a s+3*involutionCenteredExpP a s*involutionCenteredExpQ a s+
        (involutionCenteredExpP a s)^3)*involutionCenteredExp a s := by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,involutionCenteredExp_deriv_two]
  funext s
  have h:=((involutionCenteredExpQ_hasDeriv a s).add ((involutionCenteredExpP_hasDeriv a s).pow 2)).mul
      (involutionCenteredExp_hasDeriv a s)
  convert h.deriv using 1
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExp_deriv_four (a : ℝ) :
    iteratedDeriv 4 (involutionCenteredExp a)=fun s=>
      (involutionCenteredExpQ a s+4*involutionCenteredExpP a s*involutionCenteredExpQ a s+
        3*(involutionCenteredExpQ a s)^2+6*(involutionCenteredExpP a s)^2*involutionCenteredExpQ a s+
          (involutionCenteredExpP a s)^4)*involutionCenteredExp a s := by
  rw [iteratedDeriv_succ (n:=3),involutionCenteredExp_deriv_three]
  funext s
  have hP:=involutionCenteredExpP_hasDeriv a s
  have hQ:=involutionCenteredExpQ_hasDeriv a s
  have hE:=involutionCenteredExp_hasDeriv a s
  have h:=((hQ.add ((hP.const_mul 3).mul hQ)).add (hP.pow 3)).mul hE
  convert h.deriv using 1
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  ring

/-- The exact original fourth coefficient, a/24+a²/8, of the centered
exponential transform. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionCenteredExp_coefficient_four (a : ℝ) :
    iteratedDeriv 4 (involutionCenteredExp a) 0/(Nat.factorial 4:ℝ)=a/24+a^2/8 := by
  rw [involutionCenteredExp_deriv_four]
  norm_num [involutionCenteredExpP,involutionCenteredExpQ,involutionCenteredExp,Nat.factorial]
  ring

/-- Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoisson_centeredFourth_mgf (r : ℝ≥0) :
    (∫ k,((k:ℝ)-(r:ℝ))^4 ∂poissonMeasure r)=(r:ℝ)+3*(r:ℝ)^2 := by
  have hi : (0:ℝ)∈interior (integrableExpSet (fun k : ℕ=>(k:ℝ)-(r:ℝ)) (poissonMeasure r)) := by
    rw [involutionPoisson_centered_expSet,interior_univ]
    exact mem_univ _
  change (∫ k,((fun k : ℕ=>(k:ℝ)-(r:ℝ))^4) k ∂poissonMeasure r)=_
  rw [←iteratedDeriv_mgf_zero hi 4,involutionPoisson_centered_mgf]
  change iteratedDeriv 4 (involutionCenteredExp (r:ℝ)) 0=_
  rw [involutionCenteredExp_deriv_four]
  norm_num [involutionCenteredExpP,involutionCenteredExpQ,involutionCenteredExp]

/-- The original centered moment formula holds for the actual atom sum;
the independent factorial-moment proof supplies integrability, while
the value above was calculated by differentiating the actual mgf. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionPoisson_centeredFourth_series (r : ℝ≥0) :
    (∑' k : ℕ,poissonPMFReal r k*((k:ℝ)-(r:ℝ))^4)=(r:ℝ)+3*(r:ℝ)^2 := by
  rw [←involutionPoisson_integral r (poissonCenteredFourth_hasSum r).summable]
  exact involutionPoisson_centeredFourth_mgf r

/-- Exact finite event probability for the truly centered fixed count. Math Workspace anchor: h-3960a320b9a6ea4b -/
def involutionSaddleTailEvent (u : ℝ≥0) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ f∈range (n+1),if t*involutionSaddleDeviation u n< |(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|
    then involutionFixedCountMass n f u else 0

/-- Direct Markov inequality for actual normalized count probabilities,
valid simultaneously for every real t>0. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionSaddleTail_markov (u : ℝ≥0) (hu : 0< u) (n : ℕ) (hn : 0< n) (t : ℝ) (ht : 0< t) :
    involutionSaddleTailEvent u n t≤ involutionSaddleStandardMoment u n 4/t^4 := by
  have hv:=involutionSaddleDeviation_pos u hu n hn
  unfold involutionSaddleTailEvent involutionSaddleStandardMoment
  rw [sum_div]
  apply sum_le_sum
  intro f hf
  have hp:=involutionSaddleMass_nonneg u hu n hn f
  split
  · rename_i h
    have hz : t< |involutionSaddleZ u n f| := by
      change t< |((f:ℝ)-(involutionSaddleAlpha u n:ℝ))/involutionSaddleDeviation u n|
      rw [abs_div,abs_of_pos hv]
      exact (lt_div_iff₀ hv).mpr h
    have h4 : t^4≤(involutionSaddleZ u n f)^4 := by
      have hh:=pow_le_pow_left₀ ht.le hz.le 4
      rw [←abs_pow,abs_of_nonneg (by positivity : 0≤(involutionSaddleZ u n f)^4)] at hh
      exact hh
    apply (le_div_iff₀ (pow_pos ht 4)).mpr
    exact mul_le_mul_of_nonneg_left h4 hp
  · exact div_nonneg (mul_nonneg hp (by positivity)) (by positivity)

/-- Use precisely the mgf-computed fourth moment and the actual
companion mass domination to bound the standardized fourth moment. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionSaddleFourth_mgf_bound (u : ℝ≥0) (hu : 0< u) :
    ∃ M : ℝ,0< M ∧ ∀ᶠ n : ℕ in atTop,involutionSaddleStandardMoment u n 4≤4*M := by
  rcases involutionSaddleActual_mass_domination u hu with ⟨M,hM,hB⟩
  refine ⟨M,hM,?_⟩
  filter_upwards [hB,(involutionSaddleAlpha_atTop u hu).eventually (eventually_ge_atTop (1:ℝ))] with n hn ha
  let a:ℝ:=involutionSaddleAlpha u n
  let r:=involutionSaddleAlpha u n
  have ha1 : 1≤ a:=ha
  have ha0 : 0< a:=by linarith
  have hsq : (Real.sqrt a)^2=a:=Real.sq_sqrt ha0.le
  have h4 : (Real.sqrt a)^4=a^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,hsq]
  have hP : HasSum (fun f : ℕ=>poissonPMFReal r f*((f:ℝ)-(r:ℝ))^4) ((r:ℝ)+3*(r:ℝ)^2) :=
    by rw [←involutionPoisson_centeredFourth_series r]; exact (poissonCenteredFourth_hasSum r).summable.hasSum
  have hQ := (hP.div_const (a^2)).mul_left M
  have hsum : HasSum (fun f : ℕ=>M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^4)
      (M*(3+1/a)) := by
    convert hQ using 1
    · funext f
      unfold involutionSaddleZ involutionSaddlePoissonA
      change M*poissonPMFReal r f*(((f:ℝ)-a)/Real.sqrt a)^4 =
        M*(poissonPMFReal r f*((f:ℝ)-a)^4/a^2)
      rw [div_pow,h4]
      ring
    · change M*(3+1/a)=M*((a+3*a^2)/a^2)
      field_simp [ha0.ne']
      ring
  unfold involutionSaddleStandardMoment
  calc
    _ ≤ ∑ f∈range (n+1),M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^4 :=
      sum_le_sum (fun f _=>mul_le_mul_of_nonneg_right (hn f) (by positivity))
    _ ≤ (∑' f : ℕ,M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^4) :=
      hsum.summable.sum_le_tsum _ (fun f _=>by
        exact mul_nonneg (mul_nonneg hM.le (involutionSaddleA_nonneg u n f)) (by positivity))
    _ = M*(3+1/a) := hsum.tsum_eq
    _ ≤ 4*M := by
      have hle : 1/a≤1:=(div_le_iff₀ ha0).mpr (by linarith)
      nlinarith

/-- Uniform-in-t actual finite tail bound, established with the
independent Poisson fourth moment and global companion mass bound,
rather than inferred from a limiting Gaussian. Math Workspace anchor: h-3960a320b9a6ea4b -/
theorem involutionSaddleTail_uniform (u : ℝ≥0) (hu : 0< u) :
    ∃ C : ℝ,0< C ∧ ∀ᶠ n : ℕ in atTop,∀ t : ℝ,0< t→
      involutionSaddleTailEvent u n t≤ C/t^4 := by
  rcases involutionSaddleFourth_mgf_bound u hu with ⟨M,hM,hB⟩
  refine ⟨4*M,by positivity,?_⟩
  filter_upwards [hB,eventually_ge_atTop (1:ℕ)] with n h4 hn
  intro t ht
  exact (involutionSaddleTail_markov u hu n (by omega) t ht).trans
    (div_le_div_of_nonneg_right h4 (pow_nonneg ht.le _))

end
end MathLibrary.AnalyticCombinatorics
