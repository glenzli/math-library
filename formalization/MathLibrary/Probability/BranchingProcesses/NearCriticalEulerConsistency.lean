import MathLibrary.Probability.BranchingProcesses.CriticalYaglom
import Mathlib.Analysis.SpecialFunctions.Exp

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- The exact cubic remainder, a finite nested geometric sum. -/
noncomputable def third_count_remainder (s : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,second_count_remainder s j

theorem third_count_remainder_one (k : ℕ) :
    third_count_remainder 1 k=(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6 := by
  induction k with
  | zero => simp [third_count_remainder]
  | succ k ih =>
    rw [third_count_remainder,Finset.sum_range_succ]
    change third_count_remainder 1 k+second_count_remainder 1 k=_
    rw [ih,second_count_remainder_one,Nat.cast_succ]
    ring

theorem third_count_remainder_bounds {s : ℝ} (hs : s∈Set.Icc 0 1) (k : ℕ) :
    0≤third_count_remainder s k ∧
      third_count_remainder s k≤(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6 := by
  refine ⟨Finset.sum_nonneg fun j _=>(second_count_remainder_bounds hs j).1,?_⟩
  rw [← third_count_remainder_one]
  exact Finset.sum_le_sum fun j _=>by rw [second_count_remainder_one]; exact (second_count_remainder_bounds hs j).2

theorem third_count_remainder_identity (s : ℝ) (k : ℕ) :
    1-s^k = (k:ℝ)*(1-s) - ((k:ℝ)*((k:ℝ)-1)/2)*(1-s)^2 +
      third_count_remainder s k*(1-s)^3 := by
  have h1 (j : ℕ) : second_count_remainder s j*(1-s) = (j:ℝ)-geom_count s j := by
    rw [second_count_remainder,Finset.sum_mul]
    have hgeom (i : ℕ) : geom_count s i*(1-s)=1-s^i := geom_sum_mul_neg s i
    simp_rw [hgeom]
    rw [Finset.sum_sub_distrib]
    simp [geom_count]
  have h2 : third_count_remainder s k*(1-s)=second_count_remainder 1 k-second_count_remainder s k := by
    rw [third_count_remainder,Finset.sum_mul]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp [second_count_remainder,geom_count]
  have h3 := second_count_remainder_identity s k
  rw [second_count_remainder_one] at h2
  calc
    1-s^k = (k:ℝ)*(1-s)-second_count_remainder s k*(1-s)^2 := by linarith
    _ = _ := by
      have h4 := congrArg (fun v : ℝ=>v*(1-s)^2) h2
      dsimp at h4
      linear_combination -h4

/-- True mean and half-second-factorial and sixth-third-factorial moments,
as ordinary expectations of the specified count functions. -/
noncomputable def near_critical_mean (ν : Measure ℕ) : ℝ :=
  ∫ k : ℕ,(k:ℝ) ∂ν

noncomputable def near_critical_quadratic (ν : Measure ℕ) : ℝ :=
  ∫ k : ℕ,(k:ℝ)*((k:ℝ)-1)/2 ∂ν

noncomputable def near_critical_cubic (ν : Measure ℕ) : ℝ :=
  ∫ k : ℕ,(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6 ∂ν

/-- The genuine finite factorial moments in the near-critical hypothesis.
As in the source, no bounded offspring support assumption is imposed. -/
def NearCriticalFiniteMoments (ν : Measure ℕ) : Prop :=
  Integrable (fun k : ℕ=>(k:ℝ)) ν ∧
  Integrable (fun k : ℕ=>(k:ℝ)*((k:ℝ)-1)/2) ν ∧
  Integrable (fun k : ℕ=>(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6) ν

theorem near_critical_cubic_nonneg (ν : Measure ℕ) : 0≤near_critical_cubic ν := by
  apply integral_nonneg
  intro k
  change 0≤(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6
  rw [← third_count_remainder_one]
  exact (third_count_remainder_bounds (show (1:ℝ)∈Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) k).1

private theorem near_critical_quadratic_nonneg (ν : Measure ℕ) : 0≤near_critical_quadratic ν := by
  apply integral_nonneg
  intro k
  change 0≤(k:ℝ)*((k:ℝ)-1)/2
  rw [← second_count_remainder_one]
  exact (second_count_remainder_bounds (show (1:ℝ)∈Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) k).1

theorem near_critical_mean_nonneg (ν : Measure ℕ) : 0≤near_critical_mean ν :=
  integral_nonneg fun k=>Nat.cast_nonneg k

/-- A cubic finite-moment assumption gives a genuine uniform over count
values Taylor remainder for the ordinary count-law PGF. -/
theorem near_critical_pgf_taylor (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hi : NearCriticalFiniteMoments ν) {y : ℝ} (hy : y∈Set.Icc 0 1) :
    ∃ r : ℝ,0≤r ∧ r≤near_critical_cubic ν ∧
      survival_pgf (fun k=>ν.real {k}) y =
        near_critical_mean ν*y-near_critical_quadratic ν*y^2+r*y^3 := by
  let s := 1-y
  have hs : s∈Set.Icc 0 1 := ⟨by dsimp [s]; linarith [hy.2],by dsimp [s]; linarith [hy.1]⟩
  let R := third_count_remainder s
  have hR (k : ℕ) := third_count_remainder_bounds hs k
  have hRi : Integrable R ν := by
    apply Integrable.mono' hi.2.2 (measurable_of_countable _).aestronglyMeasurable
    exact ae_of_all _ fun k=>by rw [Real.norm_of_nonneg (hR k).1]; exact (hR k).2
  have hp : Integrable (fun k : ℕ=>s^k) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun k=>by rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]; exact pow_le_one₀ hs.1 hs.2)
  have hpgf : pgf (fun k=>ν.real {k}) s = ∫ k : ℕ,s^k ∂ν := by
    rw [integral_countable hp]
    rfl
  refine ⟨∫ k,R k ∂ν,integral_nonneg fun k=>(hR k).1,integral_mono hRi hi.2.2 (fun k=>(hR k).2),?_⟩
  have hident : (fun k : ℕ=>1-s^k) =
      (fun k : ℕ=>(k:ℝ)*y-(k:ℝ)*((k:ℝ)-1)/2*y^2+R k*y^3) := by
    funext k
    have h := third_count_remainder_identity s k
    dsimp [s] at h
    rw [show 1-(1-y)=y by ring] at h
    exact h
  have hh := congrArg (fun f : ℕ→ℝ=>∫ k,f k ∂ν) hident
  change (∫ k : ℕ,1-s^k ∂ν)=(∫ k : ℕ,(k:ℝ)*y-(k:ℝ)*((k:ℝ)-1)/2*y^2+R k*y^3 ∂ν) at hh
  rw [integral_sub (integrable_const _) hp,integral_const] at hh
  simp only [probReal_univ,smul_eq_mul,one_mul] at hh
  have hI1 : Integrable (fun k : ℕ=>(k:ℝ)*y) ν := hi.1.mul_const _
  have hI2 : Integrable (fun k : ℕ=>(k:ℝ)*((k:ℝ)-1)/2*y^2) ν := hi.2.1.mul_const _
  have hI3 : Integrable (fun k : ℕ=>R k*y^3) ν := hRi.mul_const _
  have hcomb := integral_add (hI1.sub hI2) hI3
  change (∫ k : ℕ,(k:ℝ)*y-(k:ℝ)*((k:ℝ)-1)/2*y^2+R k*y^3 ∂ν)=
    (∫ k : ℕ,(k:ℝ)*y-(k:ℝ)*((k:ℝ)-1)/2*y^2 ∂ν)+(∫ k : ℕ,R k*y^3 ∂ν) at hcomb
  rw [hcomb,integral_sub hI1 hI2,integral_mul_const,integral_mul_const,integral_mul_const] at hh
  unfold survival_pgf
  change 1-pgf (fun k=>ν.real {k}) s=_
  rw [hpgf]
  exact hh

/-- The unconditional useful global one-step upper bound g(y)≤m y
follows by the exact geometric defect identity, not from Euler asymptotics. -/
theorem near_critical_survival_pgf_le_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hi : NearCriticalFiniteMoments ν) {y : ℝ} (hy : y∈Set.Icc 0 1) :
    survival_pgf (fun k=>ν.real {k}) y≤near_critical_mean ν*y := by
  let s := 1-y
  have hs : s∈Set.Icc 0 1 := ⟨by dsimp [s]; linarith [hy.2],by dsimp [s]; linarith [hy.1]⟩
  have hp : Integrable (fun k : ℕ=>s^k) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun k=>by rw [Real.norm_of_nonneg (pow_nonneg hs.1 k)]; exact pow_le_one₀ hs.1 hs.2)
  have hpgf : pgf (fun k=>ν.real {k}) s = ∫ k : ℕ,s^k ∂ν := by
    rw [integral_countable hp]
    rfl
  have hb (k : ℕ) : 1-s^k≤(k:ℝ)*y := by
    have h := second_count_remainder_identity s k
    have h0 := mul_nonneg (second_count_remainder_bounds hs k).1 (sq_nonneg (1-s))
    dsimp [s] at h h0
    nlinarith
  have h := integral_mono ((integrable_const (1:ℝ)).sub hp) (hi.1.mul_const y) hb
  change (∫ k : ℕ,1-s^k ∂ν)≤∫ k : ℕ,(k:ℝ)*y ∂ν at h
  rw [integral_sub (integrable_const _) hp,integral_const,integral_mul_const] at h
  simpa [survival_pgf,hpgf,s,near_critical_mean] using h

/-- The actual scaled iterated PGF, including the time-zero iterate.
The sequence is not replaced by an assumed recurrence. -/
noncomputable def near_critical_weight (ν : ℕ→Measure ℕ) (θ : ℝ) (n k : ℕ) : ℝ :=
  (n:ℝ)*(1-(pgf (fun j=> (ν n).real {j}))^[k] (Real.exp (-θ/(n:ℝ))))

theorem near_critical_weight_value_bounds (ν : ℕ→Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    {θ : ℝ} (hθ : 0≤θ) (n k : ℕ) :
    0≤near_critical_weight ν θ n k ∧ near_critical_weight ν θ n k≤(n:ℝ) := by
  have hf := (pgf_properties (fun j=>measureReal_nonneg (μ:=ν n) (s:={j})) (offspring_mass_hasSum (ν n))).1
  have h : (pgf (fun j=>(ν n).real {j}))^[k] (Real.exp (-θ/(n:ℝ)))∈Set.Icc 0 1 :=
    hf.iterate k ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (Nat.cast_nonneg n))⟩
  unfold near_critical_weight
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.2)
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1-(pgf (fun j=>(ν n).real {j}))^[k] (Real.exp (-θ/(n:ℝ)))≤1 by linarith [h.1]) (Nat.cast_nonneg n)

theorem near_critical_weight_succ (ν : ℕ→Measure ℕ) (θ : ℝ) {n : ℕ} (hn : 0<n) (k : ℕ) :
    near_critical_weight ν θ n (k+1) =
      (n:ℝ)*survival_pgf (fun j=>(ν n).real {j}) (near_critical_weight ν θ n k/n) := by
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold near_critical_weight survival_pgf
  rw [Function.iterate_succ_apply']
  congr 2
  field_simp; ring

theorem near_critical_weight_initial_le (ν : ℕ→Measure ℕ) (θ : ℝ)
    {n : ℕ} (hn : 0<n) : near_critical_weight ν θ n 0≤θ := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  unfold near_critical_weight
  simp only [Function.iterate_zero_apply]
  have h := Real.add_one_le_exp (-θ/(n:ℝ))
  have h' : 1-Real.exp (-θ/(n:ℝ))≤θ/(n:ℝ) := by simp only [neg_div] at h ⊢; linarith
  have := (le_div_iff₀ hnR).mp h'
  simpa [mul_comm] using this

/-- Initial scaled PGF converges to θ even when θ=0. -/
theorem near_critical_weight_initial_limit (ν : ℕ→Measure ℕ) (θ : ℝ) :
    Tendsto (fun n=>near_critical_weight ν θ n 0) atTop (𝓝 θ) := by
  have he : ∀ᶠ n : ℕ in atTop, ‖-θ/(n:ℝ)‖≤1 := by
    have h : Tendsto (fun n : ℕ=> -θ/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    exact (h.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖<1 by norm_num))).mono fun n hn=>hn.le
  have hpos : ∀ᶠ n : ℕ in atTop,0<n := eventually_gt_atTop 0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun n=>norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (θ^2))
  filter_upwards [he,hpos] with n hn hn0
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
  have h := Real.norm_exp_sub_one_sub_id_le hn
  unfold near_critical_weight
  simp only [Function.iterate_zero_apply]
  rw [show (n:ℝ)*(1-Real.exp (-θ/(n:ℝ)))-θ =
      -(n:ℝ)*(Real.exp (-θ/(n:ℝ))-1-(-θ/(n:ℝ))) by field_simp; ring]
  rw [norm_mul,norm_neg,Real.norm_of_nonneg hnR.le]
  refine (mul_le_mul_of_nonneg_left h hnR.le).trans_eq ?_
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hnR.le,div_pow,sq_abs]
  field_simp

theorem near_critical_weight_step_le_mean (ν : ℕ→Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) {θ : ℝ} (hθ : 0≤θ) {n : ℕ} (hn : 0<n) (k : ℕ) :
    near_critical_weight ν θ n (k+1)≤near_critical_mean (ν n)*near_critical_weight ν θ n k := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hb := near_critical_weight_value_bounds ν hθ n k
  have hy : near_critical_weight ν θ n k/(n:ℝ)∈Set.Icc 0 1 :=
    ⟨div_nonneg hb.1 hnR.le,(div_le_one hnR).mpr hb.2⟩
  rw [near_critical_weight_succ ν θ hn k]
  calc
    _ ≤ (n:ℝ)*(near_critical_mean (ν n)*(near_critical_weight ν θ n k/(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (near_critical_survival_pgf_le_mean (ν n) (hi n) hy) hnR.le
    _ = _ := by field_simp

theorem near_critical_weight_geometric_bound (ν : ℕ→Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) {θ : ℝ} (hθ : 0≤θ) {n : ℕ} (hn : 0<n) (k : ℕ) :
    near_critical_weight ν θ n k≤θ*(near_critical_mean (ν n))^k := by
  induction k with
  | zero => simpa using near_critical_weight_initial_le ν θ hn
  | succ k ih =>
    refine (near_critical_weight_step_le_mean ν hi hθ hn k).trans ?_
    calc
      _ ≤ near_critical_mean (ν n)*(θ*near_critical_mean (ν n)^k) :=
        mul_le_mul_of_nonneg_left ih (near_critical_mean_nonneg _)
      _ = _ := by rw [pow_succ]; ring

/-- Uniform boundedness on every fixed rescaled time window, from true
offspring means, not a hypothesis on the iterated PGF values. -/
theorem near_critical_weight_uniform_bound (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a θ T : ℝ} (hθ : 0≤θ) (_hT : 0≤T)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a)) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ k : ℕ,(k:ℝ)≤(n:ℝ)*T →
      near_critical_weight ν θ n k≤C := by
  let A := |a| +1
  have hA : 0<A := by dsimp [A]; positivity
  have hAa : a<A := by dsimp [A]; linarith [le_abs_self a]
  refine ⟨θ*Real.exp (A*T),mul_nonneg hθ (Real.exp_pos _).le,?_⟩
  have hme : ∀ᶠ n : ℕ in atTop,(n:ℝ)*(near_critical_mean (ν n)-1)<A :=
    hma.eventually (gt_mem_nhds hAa)
  filter_upwards [hme,eventually_gt_atTop (0:ℕ)] with n hmn hn k hk
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hm : near_critical_mean (ν n)≤Real.exp (A/(n:ℝ)) := by
    have h0 : near_critical_mean (ν n)-1<A/(n:ℝ) :=
      (lt_div_iff₀ hnR).mpr (by simpa [mul_comm] using hmn)
    have h1 := Real.add_one_le_exp (A/(n:ℝ))
    linarith
  calc
    near_critical_weight ν θ n k ≤ θ*near_critical_mean (ν n)^k :=
      near_critical_weight_geometric_bound ν hi hθ hn k
    _ ≤ θ*(Real.exp (A/(n:ℝ)))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (near_critical_mean_nonneg _) hm _) hθ
    _ = θ*Real.exp ((k:ℝ)*(A/(n:ℝ))) := by rw [Real.exp_nat_mul]
    _ ≤ θ*Real.exp (A*T) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hθ
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hnR).mpr
      nlinarith [mul_le_mul_of_nonneg_right hk hA.le]

/-- The scaled iterated PGF equals the actual ordinary single-ancestor
normalized Laplace expectation deficit for the iid labeled tree. -/
theorem near_critical_weight_eq_actual_laplace (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] {θ : ℝ} (hθ : 0≤θ) (n k : ℕ) :
    near_critical_weight ν θ n k =
      (n:ℝ)*(1-∫ x : Label→ℕ,Real.exp (-θ*(generation_size k x:ℝ)/(n:ℝ))
        ∂infinitePi (fun _ : Label=>ν n)) := by
  let P := infinitePi (fun _ : Label=>ν n)
  let X := fun v : Label=>fun x : Label→ℕ=>x v
  have hs : Real.exp (-θ/(n:ℝ))∈Set.Icc 0 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (Nat.cast_nonneg n))⟩
  have hp := generation_pgf_eq_iterate P (ν n) X
    (fun v=>measurable_pi_apply v) (iIndepFun_infinitePi (P:=fun _ : Label=>ν n) (fun _=>measurable_id))
    (fun v=>infinitePi_map_eval _ _) k hs
  unfold near_critical_weight
  rw [← hp,generation_pgf]
  congr 2
  apply integral_congr_ae (ae_of_all _ fun x=>?_ )
  rw [← Real.exp_nat_mul]
  congr 1
  change (generation_size k x:ℝ)*(-θ/(n:ℝ))=-θ*(generation_size k x:ℝ)/(n:ℝ)
  ring

/-- The exact Euler-scaled one-step identity obtained from the actual
offspring PGF, with the specified third-factorial moment remainder. -/
theorem near_critical_weight_euler_exact (ν : ℕ→Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) {θ : ℝ} (hθ : 0≤θ) {n : ℕ} (hn : 0<n) (k : ℕ) :
    ∃ r : ℝ,0≤r ∧ r≤near_critical_cubic (ν n) ∧
      (n:ℝ)*(near_critical_weight ν θ n (k+1)-near_critical_weight ν θ n k) =
        (n:ℝ)*(near_critical_mean (ν n)-1)*near_critical_weight ν θ n k -
        near_critical_quadratic (ν n)*(near_critical_weight ν θ n k)^2 +
        r*(near_critical_weight ν θ n k)^3/(n:ℝ) := by
  let w := near_critical_weight ν θ n k
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hb := near_critical_weight_value_bounds ν hθ n k
  have hy : w/(n:ℝ)∈Set.Icc 0 1 := ⟨div_nonneg hb.1 hnR.le,(div_le_one hnR).mpr hb.2⟩
  obtain ⟨r,hr0,hr1,hr⟩ := near_critical_pgf_taylor (ν n) (hi n) hy
  refine ⟨r,hr0,hr1,?_⟩
  rw [near_critical_weight_succ ν θ hn k,hr]
  change (n:ℝ)*((n:ℝ)*(near_critical_mean (ν n)*(w/(n:ℝ))-
    near_critical_quadratic (ν n)*(w/(n:ℝ))^2+r*(w/(n:ℝ))^3)-w)=_
  field_simp
  dsimp [w]
  ring

/-- Equation 14.2 holds uniformly over k ≤ nT. The coefficients are
actual offspring expectations; the bounded iterates and Taylor series
have been proved above instead of taken as additional assumptions. -/
theorem near_critical_euler_uniform_consistency (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a b θ T K : ℝ} (hθ : 0≤θ) (hT : 0≤T) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) :
    ∃ ε : ℕ→ℝ,(∀ n,0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ k : ℕ,(k:ℝ)≤(n:ℝ)*T →
        |(n:ℝ)*(near_critical_weight ν θ n (k+1)-near_critical_weight ν θ n k)-
          (a*near_critical_weight ν θ n k-b*(near_critical_weight ν θ n k)^2)| ≤ε n := by
  obtain ⟨C,hC,hbound⟩ := near_critical_weight_uniform_bound ν hi hθ hT hma
  let ε := fun n : ℕ=>|(n:ℝ)*(near_critical_mean (ν n)-1)-a| *C+
    |near_critical_quadratic (ν n)-b| *C^2+K*C^3/(n:ℝ)
  refine ⟨ε,fun n=>by dsimp [ε]; positivity,?_,?_⟩
  · have h1 : Tendsto (fun n : ℕ=>|(n:ℝ)*(near_critical_mean (ν n)-1)-a| *C) atTop (𝓝 0) := by
      simpa using ((hma.sub_const a).abs.mul_const C)
    have h2 : Tendsto (fun n : ℕ=>|near_critical_quadratic (ν n)-b| *C^2) atTop (𝓝 0) := by
      simpa using ((hqb.sub_const b).abs.mul_const (C^2))
    have h3 : Tendsto (fun n : ℕ=>K*C^3/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa [ε] using (h1.add h2).add h3
  · filter_upwards [hbound,eventually_gt_atTop (0:ℕ)] with n hnC hn k hk
    let w := near_critical_weight ν θ n k
    let m := near_critical_mean (ν n)
    let β := near_critical_quadratic (ν n)
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    have hw0 : 0≤w := (near_critical_weight_value_bounds ν hθ n k).1
    have hwC : w≤C := hnC k hk
    obtain ⟨r,hr0,hr1,he⟩ := near_critical_weight_euler_exact ν hi hθ hn k
    change |(n:ℝ)*(near_critical_weight ν θ n (k+1)-w)-(a*w-b*w^2)| ≤ε n
    rw [he]
    change |(n:ℝ)*(m-1)*w-β*w^2+r*w^3/(n:ℝ)-(a*w-b*w^2)| ≤ε n
    rw [show (n:ℝ)*(m-1)*w-β*w^2+r*w^3/(n:ℝ)-(a*w-b*w^2)=
      ((n:ℝ)*(m-1)-a)*w+(b-β)*w^2+r*w^3/(n:ℝ) by ring]
    calc
      _ ≤ |((n:ℝ)*(m-1)-a)*w| +|(b-β)*w^2| +|r*w^3/(n:ℝ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |(n:ℝ)*(m-1)-a| *w+|β-b| *w^2+r*w^3/(n:ℝ) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hw0,abs_of_nonneg (sq_nonneg w),
          abs_sub_comm b β,abs_of_nonneg (div_nonneg (mul_nonneg hr0 (pow_nonneg hw0 _)) hnR.le)]
      _ ≤ ε n := by
        apply add_le_add
        · exact add_le_add (mul_le_mul_of_nonneg_left hwC (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hwC _) (abs_nonneg _))
        · apply div_le_div_of_nonneg_right _ hnR.le
          exact mul_le_mul (hr1.trans (hK n)) (pow_le_pow_left₀ hw0 hwC _) (pow_nonneg hw0 _) hK0

/-- Literal uniform o(1)/n version of (14.2), for every positive
integer lying eventually in the fixed rescaled time window. -/
theorem near_critical_euler_uniform_equation (ν : ℕ→Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    {a b θ T K : ℝ} (hθ : 0≤θ) (hT : 0≤T) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) :
    ∃ e : ℕ→ℕ→ℝ,∃ ε : ℕ→ℝ,
      (∀ n,0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ k : ℕ,(k:ℝ)≤(n:ℝ)*T →
        near_critical_weight ν θ n (k+1)=near_critical_weight ν θ n k+
          (a*near_critical_weight ν θ n k-b*(near_critical_weight ν θ n k)^2)/(n:ℝ)+e n k/(n:ℝ) ∧
        |e n k| ≤ε n := by
  obtain ⟨ε,hε,ht,huniform⟩ := near_critical_euler_uniform_consistency ν hi hθ hT hK0 hma hqb hK
  let e := fun (n k : ℕ)=>(n:ℝ)*(near_critical_weight ν θ n (k+1)-near_critical_weight ν θ n k)-
          (a*near_critical_weight ν θ n k-b*(near_critical_weight ν θ n k)^2)
  refine ⟨e,ε,hε,ht,?_⟩
  filter_upwards [huniform,eventually_gt_atTop (0:ℕ)] with n hn' hn k hk
  refine ⟨?_,hn' k hk⟩
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  dsimp [e]
  field_simp
  ring

end MathLibrary.Probability.BranchingProcesses
