import MathLibrary.Probability.BranchingProcesses.MultitypePerronGrowthLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- Population-vector monomial used for genuine multivariate PGFs. -/
noncomputable def typed_count_monomial {d : ℕ} (u : Fin d → ℝ≥0∞) (z : TypeCounts d) : ℝ≥0∞ :=
  ∏ j : Fin d,u j ^ z j

theorem typed_count_monomial_le_one {d : ℕ} {u : Fin d → ℝ≥0∞}
    (hu : u≤1) (z : TypeCounts d) : typed_count_monomial u z≤1 :=
  Finset.prod_le_one' (fun j _ => pow_le_one' (hu j) _)

theorem typed_round_monomial_eq_prod {d : ℕ} (u : Fin d → ℝ≥0∞)
    (z : TypeCounts d) (r : TypedRound d) :
    typed_count_monomial u (typed_round_next z r)=
      ∏ c ∈ typed_children z,typed_count_monomial u (r c) := by
  unfold typed_count_monomial typed_round_next
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

/-- The actual next-generation PGF from any finite current population.
The whole offspring-vector law is preserved. -/
theorem typed_round_monomial_lintegral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (u : Fin d → ℝ≥0∞) (z : TypeCounts d) :
    (∫⁻ r,typed_count_monomial u (typed_round_next z r) ∂typed_round_measure ν)=
      typed_count_monomial (typed_offspring_pgf ν u) z := by
  let X := fun c : TypedChild d => fun r : TypedRound d => typed_count_monomial u (r c)
  have hX : ∀ c,Measurable (X c) := fun c =>
    (measurable_of_countable (typed_count_monomial u)).comp (measurable_pi_apply c)
  have hi : iIndepFun X (typed_round_measure ν) :=
    (typed_round_indep ν).comp (fun _ => typed_count_monomial u) (fun _ => measurable_of_countable _)
  simp only [typed_round_monomial_eq_prod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (typed_children z) X hi hX]
  have h (c : TypedChild d) :
      (∫⁻ r,X c r ∂typed_round_measure ν)=typed_offspring_pgf ν u c.1 := by
    unfold X
    rw [← lintegral_map (measurable_of_countable (typed_count_monomial u))
      (measurable_pi_apply c),typed_round_coordinate]
    rfl
  simp_rw [h]
  rw [typed_children,Finset.prod_sigma]
  simp [typed_count_monomial]

private theorem measurable_typed_round_monomial_fixed {d : ℕ} (u : Fin d → ℝ≥0∞)
    (z : TypeCounts d) : Measurable (fun r : TypedRound d => typed_count_monomial u (typed_round_next z r)) := by
  simp only [typed_round_monomial_eq_prod]
  exact Finset.measurable_prod _ fun c _ =>
    (measurable_of_countable (typed_count_monomial u)).comp (measurable_pi_apply c)

/-- The exact multigeneration conditional PGF identity on every genuine
past event. It is derived iteratively from actual fresh-round independence,
not assumed as a branching generating-function recursion. -/
theorem typed_round_monomial_multistep {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (z : TypeCounts d) (n k : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A) (u : Fin d → ℝ≥0∞) :
    (∫⁻ ω in A,typed_count_monomial u (typed_round_population z (n+k) ω)
      ∂typed_round_process_measure ν)=
      ∫⁻ ω in A,typed_count_monomial ((typed_offspring_pgf ν)^[k] u)
        (typed_round_population z n ω) ∂typed_round_process_measure ν := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hA' : MeasurableSet[typed_round_filtration d (n+k)] A :=
      (typed_round_filtration d).mono (Nat.le_add_right n k) A hA
    have hstep := typed_round_conditional_lintegral ν z (n+k) A hA'
      (fun k r => typed_count_monomial u (typed_round_next k r))
      (measurable_typed_round_monomial_fixed u)
    simp only [typed_round_monomial_lintegral] at hstep
    rw [show n+(k+1)=n+k+1 by omega]
    change (∫⁻ ω in A, typed_count_monomial u
      (typed_round_next (typed_round_population z (n+k) ω) (ω (n+k))) ∂typed_round_process_measure ν)=_
    rw [hstep,ih]
    rfl

theorem typed_offspring_pgf_iterate_le_one {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    {u : Fin d → ℝ≥0∞} (hu : u≤1) (k : ℕ) :
    (typed_offspring_pgf ν)^[k] u≤1 := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact typed_offspring_pgf_le_one ν ih

/-- Single deterministic ancestor of type i. -/
def typed_single_ancestor {d : ℕ} (i : Fin d) : TypeCounts d := fun j => if i=j then 1 else 0

@[simp] theorem typed_count_monomial_single {d : ℕ}
    (u : Fin d → ℝ≥0∞) (i : Fin d) :
    typed_count_monomial u (typed_single_ancestor i)=u i := by
  unfold typed_count_monomial typed_single_ancestor
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · simp

@[simp] theorem typed_perron_weight_single {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    typed_perron_weight v (typed_single_ancestor i)=v i := by
  unfold typed_perron_weight typed_single_ancestor
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [Ne.symm hne]
  · simp

/-- Single-ancestor multigeneration PGFs are actual expectations. -/
theorem typed_single_ancestor_pgf_iterate {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (i : Fin d) (k : ℕ) (u : Fin d → ℝ≥0∞) :
    (∫⁻ ω,typed_count_monomial u (typed_round_population (typed_single_ancestor i) k ω)
      ∂typed_round_process_measure ν)=((typed_offspring_pgf ν)^[k] u) i := by
  have h := typed_round_monomial_multistep ν (typed_single_ancestor i) 0 k
    Set.univ MeasurableSet.univ u
  simpa [typed_round_population] using h

/-- The PGF monomial at exponentials is the true Laplace test of the
weighted population. -/
theorem typed_count_monomial_exp {d : ℕ} (v : Fin d → ℝ)
    (s : ℝ) (z : TypeCounts d) :
    typed_count_monomial (fun j => ENNReal.ofReal (Real.exp (-s*v j))) z =
      ENNReal.ofReal (Real.exp (-s*typed_perron_weight v z)) := by
  unfold typed_count_monomial typed_perron_weight
  simp_rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · exact fun j _ => pow_nonneg (Real.exp_pos _).le _

private theorem typed_count_monomial_toReal {d : ℕ} (u : Fin d → ℝ≥0∞) (z : TypeCounts d) :
    (typed_count_monomial u z).toReal=∏ j : Fin d,(u j).toReal ^ z j := by
  unfold typed_count_monomial
  simp [ENNReal.toReal_prod,ENNReal.toReal_pow]

/-- Actual conditional Laplace identity of a fixed finite future
generation; the single-ancestor expectations are evaluated in the same
genuine round process with that initial type. -/
theorem typed_perron_finite_conditional_laplace {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (z : TypeCounts d) (n k : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A) (t : ℝ) (ht : 0≤t) :
    (∫ ω in A,Real.exp (-t*typed_perron_martingale_weight v ρ z (n+k) ω)
      ∂typed_round_process_measure ν)=
      ∫ ω in A,∏ j : Fin d,
        (∫ y,Real.exp (-(t/ρ^n)*typed_perron_martingale_weight v ρ (typed_single_ancestor j) k y)
          ∂typed_round_process_measure ν) ^ typed_round_population z n ω j
        ∂typed_round_process_measure ν := by
  let P := typed_round_process_measure ν
  have hp : 0<ρ := zero_lt_one.trans hρ
  let u : Fin d → ℝ≥0∞ := fun j => ENNReal.ofReal (Real.exp (-(t/ρ^(n+k))*v j))
  let F := typed_offspring_pgf ν
  have hu : u≤1 := by
    intro j
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg ht (pow_nonneg hp.le _))) (hv j).le))
  have hf := typed_offspring_pgf_iterate_le_one ν hu k
  have h := typed_round_monomial_multistep ν z n k A hA u
  have hL (ω : TypedRoundSpace d) :
      typed_count_monomial u (typed_round_population z (n+k) ω)=
        ENNReal.ofReal (Real.exp (-t*typed_perron_martingale_weight v ρ z (n+k) ω)) := by
    rw [typed_count_monomial_exp]
    unfold typed_perron_martingale_weight
    congr 2
    ring
  have hj (j : Fin d) : ((F^[k] u) j).toReal =
      ∫ y,Real.exp (-(t/ρ^n)*typed_perron_martingale_weight v ρ (typed_single_ancestor j) k y) ∂P := by
    have hj' := typed_single_ancestor_pgf_iterate ν j k u
    have he (ω : TypedRoundSpace d) :
        typed_count_monomial u (typed_round_population (typed_single_ancestor j) k ω)=
        ENNReal.ofReal (Real.exp (-(t/ρ^n)*
          typed_perron_martingale_weight v ρ (typed_single_ancestor j) k ω)) := by
      rw [typed_count_monomial_exp]
      unfold typed_perron_martingale_weight
      congr 2
      rw [pow_add]
      field_simp [hp.ne']
    simp_rw [he] at hj'
    rw [← hj']
    have hme : Measurable (fun ω => Real.exp (-(t/ρ^n)*
        typed_perron_martingale_weight v ρ (typed_single_ancestor j) k ω)) :=
      Real.continuous_exp.measurable.comp
        ((measurable_of_countable (fun b : TypeCounts d => -(t/ρ^n)*(typed_perron_weight v b/ρ^k))).comp
          (measurable_typed_round_population _ _))
    have hto := integral_toReal (μ:=P) (ENNReal.measurable_ofReal.comp hme).aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
    simpa only [Function.comp_apply,ENNReal.toReal_ofReal (Real.exp_pos _).le] using hto.symm
  have hleft : Measurable (fun ω => typed_count_monomial u (typed_round_population z (n+k) ω)) :=
    (measurable_of_countable (typed_count_monomial u)).comp (measurable_typed_round_population z (n+k))
  have hright : Measurable (fun ω => typed_count_monomial (F^[k] u) (typed_round_population z n ω)) :=
    (measurable_of_countable (typed_count_monomial (F^[k] u))).comp (measurable_typed_round_population z n)
  have hLfin : ∀ᵐ ω ∂P.restrict A,typed_count_monomial u (typed_round_population z (n+k) ω)<∞ :=
    ae_of_all _ fun ω => (typed_count_monomial_le_one hu _).trans_lt ENNReal.one_lt_top
  have hRfin : ∀ᵐ ω ∂P.restrict A,typed_count_monomial (F^[k] u) (typed_round_population z n ω)<∞ :=
    ae_of_all _ fun ω => (typed_count_monomial_le_one hf _).trans_lt ENNReal.one_lt_top
  have hL' := integral_toReal (μ:=P.restrict A) hleft.aemeasurable hLfin
  have hR' := integral_toReal (μ:=P.restrict A) hright.aemeasurable hRfin
  rw [h] at hL'
  simp_rw [hL,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hL'
  rw [← hR'] at hL'
  simp_rw [typed_count_monomial_toReal,hj] at hL'
  exact hL'



private theorem measurable_perron_weight {d : ℕ} (v : Fin d → ℝ)
    (ρ : ℝ) (z : TypeCounts d) (n : ℕ) :
    Measurable (typed_perron_martingale_weight v ρ z n) :=
  (measurable_of_countable (fun k : TypeCounts d => typed_perron_weight v k/ρ^n)).comp
    (measurable_typed_round_population z n)

private theorem perron_weight_nonnegative {d : ℕ} (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (z : TypeCounts d) (n : ℕ) (ω : TypedRoundSpace d) :
    0≤typed_perron_martingale_weight v ρ z n ω :=
  div_nonneg (typed_perron_weight_nonneg v (fun i => (hv i).le) _)
    (pow_nonneg (zero_lt_one.trans hρ).le _)

private theorem bounded_integral_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hm : ∀ n,Measurable (f n)) (h0 : ∀ n,∀ᵐ ω ∂P,0≤f n ω ∧ f n ω≤1)
    (hlim : ∀ᵐ ω ∂P,Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω,f n ω ∂P) atTop (𝓝 (∫ ω,g ω ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _) (fun n =>
      (h0 n).mono fun ω hω => by rw [Real.norm_of_nonneg hω.1]; exact hω.2) hlim

private theorem nonneg_bounded_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (hm : Measurable f)
    (h0 : ∀ᵐ ω ∂P,0≤f ω ∧ f ω≤1) :
    0≤∫ ω,f ω ∂P ∧ (∫ ω,f ω ∂P)≤1 := by
  have hi : Integrable f P := Integrable.of_bound hm.aestronglyMeasurable 1
    (h0.mono fun ω hω => by rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  refine ⟨integral_nonneg_of_ae (h0.mono fun _ h => h.1),?_⟩
  simpa using integral_mono_ae hi (integrable_const (1:ℝ)) (h0.mono fun _ h => h.2)

private theorem finite_laplace_mem_unit {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (z : TypeCounts d) (k : ℕ) (s : ℝ) (hs : 0≤s) :
    0≤(∫ ω,Real.exp (-s*typed_perron_martingale_weight v ρ z k ω) ∂typed_round_process_measure ν) ∧
      (∫ ω,Real.exp (-s*typed_perron_martingale_weight v ρ z k ω) ∂typed_round_process_measure ν)≤1 := by
  apply nonneg_bounded_integral
  · exact Real.continuous_exp.measurable.comp ((measurable_perron_weight v ρ z k).const_mul (-s))
  · exact ae_of_all _ fun ω => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (perron_weight_nonnegative v hv ρ hρ z k ω))⟩

/-- Actual Laplace expectation of the already constructed measurable L²
growth limit of one or more initial individuals. -/
noncomputable def typed_perron_limit_laplace {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) (s : ℝ) : ℝ :=
  ∫ ω,Real.exp (-s*typed_perron_L2_limit ν hfin v ρ heig z ω) ∂typed_round_process_measure ν

private theorem limit_laplace_mem_unit {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (s : ℝ) (hs : 0≤s) :
    0≤typed_perron_limit_laplace ν hfin v ρ heig z s ∧
      typed_perron_limit_laplace ν hfin v ρ heig z s≤1 := by
  unfold typed_perron_limit_laplace
  apply nonneg_bounded_integral
  · exact Real.continuous_exp.measurable.comp
      ((Lp.stronglyMeasurable (typed_perron_L2_limit ν hfin v ρ heig z)).measurable.const_mul (-s))
  · filter_upwards [typed_perron_L2_limit_nonneg ν hfin v hv ρ hρ heig z] with ω hω
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hω)⟩

/-- Actual finite-generation Laplace expectations converge to those of
the actual L²/a.s. growth limit, by bounded dominated convergence. -/
theorem typed_perron_finite_laplace_tendsto {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (s : ℝ) (hs : 0≤s) :
    Tendsto (fun k : ℕ => ∫ ω,Real.exp (-s*typed_perron_martingale_weight v ρ z k ω)
      ∂typed_round_process_measure ν) atTop (𝓝 (typed_perron_limit_laplace ν hfin v ρ heig z s)) := by
  unfold typed_perron_limit_laplace
  apply bounded_integral_tendsto
  · exact fun n => Real.continuous_exp.measurable.comp ((measurable_perron_weight v ρ z n).const_mul (-s))
  · exact fun n => ae_of_all _ fun ω => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (perron_weight_nonnegative v hv ρ hρ z n ω))⟩
  · filter_upwards [typed_perron_L2_ae_tendsto ν hfin v hv ρ hρ heig z] with ω hω
    exact Real.continuous_exp.continuousAt.tendsto.comp (hω.const_mul (-s))

/-- Conditional Laplace identity for the true limiting Perron weight, on
every past event, obtained from the exact finite PGF identities and
bounded convergence as the number of remaining rounds tends to infinity. -/
theorem typed_perron_limit_conditional_laplace {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A) (t : ℝ) (ht : 0≤t) :
    (∫ ω in A,Real.exp (-t*typed_perron_L2_limit ν hfin v ρ heig z ω) ∂typed_round_process_measure ν)=
      ∫ ω in A,∏ j : Fin d,
        (typed_perron_limit_laplace ν hfin v ρ heig (typed_single_ancestor j) (t/ρ^n))^
          typed_round_population z n ω j ∂typed_round_process_measure ν := by
  let P := typed_round_process_measure ν
  have hp : 0<ρ := zero_lt_one.trans hρ
  let Z := typed_round_population z n
  let s := t/ρ^n
  have hs : 0≤s := div_nonneg ht (pow_nonneg hp.le _)
  let F := fun k : ℕ => fun ω : TypedRoundSpace d =>
    Real.exp (-t*typed_perron_martingale_weight v ρ z (n+k) ω)
  let G := fun k : ℕ => fun j : Fin d =>
    ∫ y,Real.exp (-s*typed_perron_martingale_weight v ρ (typed_single_ancestor j) k y) ∂P
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  let H := fun j => typed_perron_limit_laplace ν hfin v ρ heig (typed_single_ancestor j) s
  have hshift : Tendsto (fun k : ℕ => n+k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat n
  have hl : Tendsto (fun k => ∫ ω in A,F k ω ∂P) atTop
      (𝓝 (∫ ω in A,Real.exp (-t*L ω) ∂P)) := by
    apply bounded_integral_tendsto
    · exact fun k => Real.continuous_exp.measurable.comp ((measurable_perron_weight v ρ z (n+k)).const_mul (-t))
    · exact fun k => ae_of_all _ fun ω => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
          (perron_weight_nonnegative v hv ρ hρ z (n+k) ω))⟩
    · filter_upwards [ae_restrict_of_ae (typed_perron_L2_ae_tendsto ν hfin v hv ρ hρ heig z)] with ω hω
      exact Real.continuous_exp.continuousAt.tendsto.comp ((hω.comp hshift).const_mul (-t))
  have hG (j : Fin d) : Tendsto (fun k => G k j) atTop (𝓝 (H j)) :=
    typed_perron_finite_laplace_tendsto ν hfin v hv ρ hρ heig (typed_single_ancestor j) s hs
  have hr : Tendsto (fun k => ∫ ω in A,∏ j : Fin d,(G k j)^(Z ω j) ∂P) atTop
      (𝓝 (∫ ω in A,∏ j : Fin d,(H j)^(Z ω j) ∂P)) := by
    apply bounded_integral_tendsto
    · intro k
      exact (measurable_of_countable (fun b : TypeCounts d => ∏ j : Fin d,(G k j)^(b j))).comp
        (measurable_typed_round_population z n)
    · intro k
      have hg (j : Fin d) : 0≤G k j ∧ G k j≤1 :=
        finite_laplace_mem_unit ν v hv ρ hρ (typed_single_ancestor j) k s hs
      exact ae_of_all _ fun ω => ⟨Finset.prod_nonneg (fun j _ => pow_nonneg (hg j).1 _),
        Finset.prod_le_one (fun j _ => pow_nonneg (hg j).1 _) (fun j _ => pow_le_one₀ (hg j).1 (hg j).2)⟩
    · exact ae_of_all _ fun ω => tendsto_finset_prod _ fun j _ => (hG j).pow (Z ω j)
  have he (k : ℕ) : (∫ ω in A,F k ω ∂P)=∫ ω in A,∏ j : Fin d,(G k j)^(Z ω j) ∂P :=
    typed_perron_finite_conditional_laplace ν v hv ρ hρ z n k A hA t ht
  exact tendsto_nhds_unique (hl.congr he) hr

/-- Laplace tests at a growing multiplier converge to the indicator of
the zero event of any nonnegative measurable random variable. The
finite-measure version applies also to arbitrary past event restrictions. -/
private theorem laplace_tendsto_zero_indicator {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ) (hf : Measurable f)
    (hn : ∀ᵐ ω ∂P,0≤f ω) (a : ℝ) (ha : 0<a) :
    Tendsto (fun m : ℕ => ∫ ω,Real.exp (-(m:ℝ)*a*f ω) ∂P) atTop
      (𝓝 (∫ ω,({ω | f ω=0}:Set Ω).indicator (1 : Ω → ℝ) ω ∂P)) := by
  apply bounded_integral_tendsto
  · exact fun m => Real.continuous_exp.measurable.comp (hf.const_mul (-(m:ℝ)*a))
  · intro m
    filter_upwards [hn] with ω hω
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m]) ha.le) hω)⟩
  · filter_upwards [hn] with ω hω
    by_cases hz : f ω=0
    · simp [hz]
    · have hp : 0<f ω := lt_of_le_of_ne hω (fun h => hz h.symm)
      have he := (tendsto_const_nhds (x:=a*f ω)).pos_mul_atTop (mul_pos ha hp) (tendsto_natCast_atTop_atTop (R:=ℝ))
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp he
      have h' : Tendsto (fun m : ℕ => Real.exp (-(m:ℝ)*a*f ω)) atTop (𝓝 0) :=
        h.congr fun m => congrArg Real.exp (by ring : -(a*f ω*(m:ℝ))=-(m:ℝ)*a*f ω)
      simpa [Set.indicator,hz] using h'

/-- The true zero-limit probability r_i, from exactly one type-i ancestor. -/
noncomputable def typed_perron_zero_mass {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (i : Fin d) : ℝ :=
  (typed_round_process_measure ν).real {ω | typed_perron_L2_limit ν hfin v ρ heig (typed_single_ancestor i) ω=0}

private theorem typed_limit_zero_event_measurable {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    MeasurableSet {ω | typed_perron_L2_limit ν hfin v ρ heig z ω=0} :=
  (MeasurableSet.singleton 0).preimage (Lp.stronglyMeasurable _).measurable

theorem typed_perron_limit_laplace_tendsto_zero_mass {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (i : Fin d) (a : ℝ) (ha : 0<a) :
    Tendsto (fun m : ℕ => typed_perron_limit_laplace ν hfin v ρ heig
      (typed_single_ancestor i) ((m:ℝ)*a)) atTop
      (𝓝 (typed_perron_zero_mass ν hfin v ρ heig i)) := by
  let P := typed_round_process_measure ν
  let L := typed_perron_L2_limit ν hfin v ρ heig (typed_single_ancestor i)
  have h := laplace_tendsto_zero_indicator P L (Lp.stronglyMeasurable L).measurable
    (typed_perron_L2_limit_nonneg ν hfin v hv ρ hρ heig (typed_single_ancestor i)) a ha
  rw [integral_indicator (typed_limit_zero_event_measurable ν hfin v ρ heig _)] at h
  simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one] at h
  change Tendsto (fun m : ℕ => ∫ ω,Real.exp (-((m:ℝ)*a)*L ω) ∂P) atTop (𝓝 (P.real {ω | L ω=0}))
  convert h using 1
  funext m
  congr 1
  funext ω
  congr 1
  ring



theorem typed_perron_zero_mass_nonneg_le_one {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (i : Fin d) :
    0≤typed_perron_zero_mass ν hfin v ρ heig i ∧ typed_perron_zero_mass ν hfin v ρ heig i≤1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

/-- Conditional zero-limit probability integrated against every past event,
obtained by taking Laplace multipliers to infinity in the exact true
conditional limit identity. This gives the source's product formula
without assuming pathwise decomposition of the round-indexed labels. -/
theorem typed_perron_zero_limit_setIntegral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A) :
    (∫ ω in A,({ω | typed_perron_L2_limit ν hfin v ρ heig z ω=0}:Set (TypedRoundSpace d)).indicator 1 ω
      ∂typed_round_process_measure ν)=
      ∫ ω in A,∏ j : Fin d,(typed_perron_zero_mass ν hfin v ρ heig j)^typed_round_population z n ω j
        ∂typed_round_process_measure ν := by
  let P := typed_round_process_measure ν
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  let Z := typed_round_population z n
  let r := typed_perron_zero_mass ν hfin v ρ heig
  let a := (ρ^n)⁻¹
  let G := fun m : ℕ => fun j : Fin d =>
    typed_perron_limit_laplace ν hfin v ρ heig (typed_single_ancestor j) ((m:ℝ)*a)
  have hp : 0<ρ := zero_lt_one.trans hρ
  have ha : 0<a := inv_pos.mpr (pow_pos hp _)
  have hl := laplace_tendsto_zero_indicator (P.restrict A) L
    (Lp.stronglyMeasurable L).measurable (ae_restrict_of_ae (typed_perron_L2_limit_nonneg ν hfin v hv ρ hρ heig z))
    1 zero_lt_one
  simp only [mul_one] at hl
  have hG (j : Fin d) : Tendsto (fun m => G m j) atTop (𝓝 (r j)) :=
    typed_perron_limit_laplace_tendsto_zero_mass ν hfin v hv ρ hρ heig j a ha
  have hr : Tendsto (fun m => ∫ ω in A,∏ j : Fin d,(G m j)^(Z ω j) ∂P) atTop
      (𝓝 (∫ ω in A,∏ j : Fin d,(r j)^(Z ω j) ∂P)) := by
    apply bounded_integral_tendsto
    · exact fun m => (measurable_of_countable (fun b : TypeCounts d => ∏ j : Fin d,(G m j)^(b j))).comp
        (measurable_typed_round_population z n)
    · intro m
      have hg (j : Fin d) : 0≤G m j ∧ G m j≤1 :=
        limit_laplace_mem_unit ν hfin v hv ρ hρ heig _ _ (mul_nonneg (Nat.cast_nonneg _) ha.le)
      exact ae_of_all _ fun ω => ⟨Finset.prod_nonneg (fun j _ => pow_nonneg (hg j).1 _),
        Finset.prod_le_one (fun j _ => pow_nonneg (hg j).1 _) (fun j _ => pow_le_one₀ (hg j).1 (hg j).2)⟩
    · exact ae_of_all _ fun ω => tendsto_finset_prod _ fun j _ => (hG j).pow (Z ω j)
  have he (m : ℕ) : (∫ ω in A,Real.exp (-(m:ℝ)*L ω) ∂P)=
      ∫ ω in A,∏ j : Fin d,(G m j)^(Z ω j) ∂P := by
    simpa only [div_eq_mul_inv] using typed_perron_limit_conditional_laplace ν hfin v hv ρ hρ heig
      z n A hA (m:ℝ) (Nat.cast_nonneg m)
  exact tendsto_nhds_unique (hl.congr he) hr

/-- The actual source formula (10.3): conditional probability of a zero
limit at every generation is the product of single-ancestor zero-limit
probabilities, with exponents the actual current counts. -/
theorem typed_perron_zero_limit_condExp {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) :
    (fun ω => ∏ j : Fin d,(typed_perron_zero_mass ν hfin v ρ heig j)^typed_round_population z n ω j)
      =ᵐ[typed_round_process_measure ν]
      (typed_round_process_measure ν)[({ω | typed_perron_L2_limit ν hfin v ρ heig z ω=0}:Set (TypedRoundSpace d)).indicator 1
        | typed_round_filtration d n] := by
  let P := typed_round_process_measure ν
  let F := typed_round_filtration d
  let B : Set (TypedRoundSpace d) := {ω | typed_perron_L2_limit ν hfin v ρ heig z ω=0}
  let g : TypedRoundSpace d → ℝ := B.indicator 1
  let r := typed_perron_zero_mass ν hfin v ρ heig
  let D := fun ω => ∏ j : Fin d,(r j)^typed_round_population z n ω j
  have hB : MeasurableSet B := typed_limit_zero_event_measurable ν hfin v ρ heig z
  have hg : Integrable g P := (integrable_const (1:ℝ)).indicator hB
  have hd : StronglyMeasurable[F n] D :=
    ((measurable_of_countable (fun b : TypeCounts d => ∏ j : Fin d,(r j)^b j)).comp
      (measurable_typed_round_population_past z n)).stronglyMeasurable
  have hbi (j : Fin d) : 0≤r j ∧ r j≤1 := typed_perron_zero_mass_nonneg_le_one ν hfin v ρ heig j
  have hDi : Integrable D P :=
    Integrable.of_bound (hd.mono (F.le n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        have h0 : 0≤D ω := Finset.prod_nonneg fun j _ => pow_nonneg (hbi j).1 _
        rw [Real.norm_of_nonneg h0]
        exact Finset.prod_le_one (fun j _ => pow_nonneg (hbi j).1 _)
          (fun j _ => pow_le_one₀ (hbi j).1 (hbi j).2))
  change D=ᵐ[P] P[g | F n]
  exact ae_eq_condExp_of_forall_setIntegral_eq (F.le n) hg (fun _ _ _ => hDi.integrableOn)
    (fun A hA _ => (typed_perron_zero_limit_setIntegral ν hfin v hv ρ hρ heig z n A hA).symm)
    hd.aestronglyMeasurable

/-- Every single-ancestor growth limit has strictly smaller than unit
probability at zero, because its real mean is the strictly positive
Perron weight. This does not require strictly positive extinction
probabilities. -/
theorem typed_perron_zero_mass_lt_one {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (i : Fin d) :
    typed_perron_zero_mass ν hfin v ρ heig i<1 := by
  let P := typed_round_process_measure ν
  let L := typed_perron_L2_limit ν hfin v ρ heig (typed_single_ancestor i)
  let B : Set (TypedRoundSpace d) := {ω | L ω=0}
  have hB := typed_limit_zero_event_measurable ν hfin v ρ heig (typed_single_ancestor i)
  have hb := (typed_perron_zero_mass_nonneg_le_one ν hfin v ρ heig i).2
  by_contra! h
  have he : P.real B=1 := le_antisymm hb h
  have he' : P B=1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    simpa [Measure.real] using he
  have hzero : ∀ᵐ ω ∂P,L ω=0 := by
    rw [ae_iff]
    change P Bᶜ=0
    rw [prob_compl_eq_one_sub hB,he']
    simp
  have hg := integral_congr_ae (show (L : TypedRoundSpace d → ℝ)=ᵐ[P] (fun _ => 0) from hzero)
  have hmean := typed_perron_L2_limit_mean ν hfin v hv ρ hρ heig (typed_single_ancestor i)
  rw [typed_perron_weight_single] at hmean
  rw [hmean,integral_zero] at hg
  exact (hv i).ne' hg



/-- The supremum of the actual round-history filtration is precisely the
ambient product σ-algebra. Every coordinate is revealed at the next time. -/
theorem typed_round_filtration_iSup_eq (d : ℕ) :
    (⨆ n,typed_round_filtration d n)=(inferInstance : MeasurableSpace (TypedRoundSpace d)) := by
  apply le_antisymm (iSup_le (typed_round_filtration d).le)
  change (⨆ k,MeasurableSpace.comap (fun ω : TypedRoundSpace d => ω k) inferInstance)≤_
  apply iSup_le
  intro k
  exact (le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl).trans
    (le_iSup (fun n => (typed_round_filtration d n : MeasurableSpace (TypedRoundSpace d))) (k+1))

private theorem typed_round_next_zero {d : ℕ} (r : TypedRound d) : typed_round_next 0 r=0 := by
  ext j
  simp [typed_round_next,typed_children]

/-- Extinction is absorbing in the actual recursively sampled process. -/
theorem typed_round_population_zero_absorbing {d : ℕ} (z : TypeCounts d)
    (ω : TypedRoundSpace d) (n : ℕ) (hn : typed_round_population z n ω=0) :
    ∀ k≥n,typed_round_population z k ω=0 := by
  intro k hnk
  induction k, hnk using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    change typed_round_next (typed_round_population z k ω) (ω k)=0
    rw [ih,typed_round_next_zero]

private theorem product_prob_pow_le_selected {d : ℕ} (r : Fin d → ℝ) (z : TypeCounts d)
    (hr : ∀ j,0≤r j ∧ r j≤1) (i : Fin d) (hi : 0<z i) :
    (∏ j : Fin d,r j^z j)≤r i := by
  rw [← Finset.prod_erase_mul (s:=Finset.univ) (f:=fun j => r j^z j) (Finset.mem_univ i)]
  have hprod : (∏ j ∈ Finset.univ.erase i,r j^z j)≤1 :=
    Finset.prod_le_one (fun j _ => pow_nonneg (hr j).1 _) (fun j _ => pow_le_one₀ (hr j).1 (hr j).2)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  calc
    _ ≤ r i^z i := mul_le_of_le_one_left (pow_nonneg (hr i).1 _) hprod
    _ = r i^m*r i := by rw [hm,pow_succ]
    _ ≤ r i := mul_le_of_le_one_left (hr i).1 (pow_le_one₀ (hr i).1 (hr i).2)

/-- The true growth limit is zero exactly on ultimate extinction, up to a
null event. The conditional probability identity, and the upward
conditional-expectation convergence on the actual round filtration,
are the essential ingredients. No assumption of positive extinction
probability for every type is made. -/
theorem typed_perron_limit_zero_iff_extinction {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,
      typed_perron_L2_limit ν hfin v ρ heig z ω=0 ↔
        ∃ n,typed_round_population z n ω=0 := by
  let P := typed_round_process_measure ν
  let F := typed_round_filtration d
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  let W := typed_perron_martingale_weight v ρ z
  let Z := typed_round_population z
  let B : Set (TypedRoundSpace d) := {ω | L ω=0}
  let g : TypedRoundSpace d → ℝ := B.indicator 1
  let r := typed_perron_zero_mass ν hfin v ρ heig
  have hB : MeasurableSet B := typed_limit_zero_event_measurable ν hfin v ρ heig z
  have hg : Integrable g P := (integrable_const (1:ℝ)).indicator hB
  have hgs : StronglyMeasurable[⨆ n,F n] g := by
    rw [typed_round_filtration_iSup_eq d]
    exact stronglyMeasurable_const.indicator hB
  have ht := hg.tendsto_ae_condExp hgs
  have hcond : ∀ᵐ ω ∂P,∀ n,
      (∏ j : Fin d,(r j)^Z n ω j)=P[g | F n] ω :=
    ae_all_iff.2 fun n => typed_perron_zero_limit_condExp ν hfin v hv ρ hρ heig z n
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) r Finset.univ_nonempty
  have hmax : ∀ j,r j≤r i := fun j => hi j (Finset.mem_univ j)
  have hr := fun j => typed_perron_zero_mass_nonneg_le_one ν hfin v ρ heig j
  have hri : r i<1 := typed_perron_zero_mass_lt_one ν hfin v hv ρ hρ heig i
  filter_upwards [typed_perron_L2_ae_tendsto ν hfin v hv ρ hρ heig z,ht,hcond] with ω hW hconv hcondω
  constructor
  · intro hzero
    by_contra! hsurv
    have hconv' : Tendsto (fun n => ∏ j : Fin d,(r j)^Z n ω j) atTop (𝓝 (1:ℝ)) := by
      have he := hconv.congr fun n => (hcondω n).symm
      have hgω : g ω=1 := Set.indicator_of_mem (show ω∈B from hzero) 1
      rwa [hgω] at he
    have hbound (n : ℕ) : (∏ j : Fin d,(r j)^Z n ω j)≤r i := by
      have hne : ∃ j,Z n ω j≠0 := by
        by_contra! hn
        apply hsurv n
        funext j
        exact hn j
      obtain ⟨j,hj⟩ := hne
      exact (product_prob_pow_le_selected r (Z n ω) hr j (Nat.pos_of_ne_zero hj)).trans (hmax j)
    exact (not_le_of_gt hri) (le_of_tendsto' hconv' hbound)
  · rintro ⟨n,hn⟩
    have hzero : ∀ᶠ k : ℕ in atTop,W k ω=0 := by
      filter_upwards [eventually_ge_atTop n] with k hk
      change typed_perron_martingale_weight v ρ z k ω=0
      rw [typed_perron_martingale_weight,typed_round_population_zero_absorbing z ω n hn k hk]
      simp [typed_perron_weight]
    have hlim : Tendsto (fun k => W k ω) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hzero.mono fun k hk => hk.symm)
    exact tendsto_nhds_unique hW hlim



/-- The unweighted actual population size, across all types. -/
def typed_round_total_population {d : ℕ} (z : TypeCounts d) (n : ℕ)
    (ω : TypedRoundSpace d) : ℕ :=
  ∑ j : Fin d,typed_round_population z n ω j

private theorem typed_weight_bounds_of_min_max {d : ℕ} (v : Fin d → ℝ) (a b : ℝ)
    (ha : ∀ i,a≤v i) (hb : ∀ i,v i≤b) (k : TypeCounts d) :
    a*(∑ j : Fin d,(k j:ℝ))≤typed_perron_weight v k ∧
      typed_perron_weight v k≤b*(∑ j : Fin d,(k j:ℝ)) := by
  unfold typed_perron_weight
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro j _
  · rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (ha j) (Nat.cast_nonneg _)
  · rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)

/-- Positive limiting Perron weight entails the exact total population
logarithmic growth rate log ρ on the actual path. The finite positive
minimum and maximum types' weights provide uniform comparison constants. -/
theorem typed_perron_positive_limit_log_rate {d : ℕ} [NeZero d]
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (z : TypeCounts d) (ω : TypedRoundSpace d) (L : ℝ) (hL : 0<L)
    (hlim : Tendsto (fun n => typed_perron_martingale_weight v ρ z n ω) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log (typed_round_total_population z n ω:ℝ)/(n:ℝ))
      atTop (𝓝 (Real.log ρ)) := by
  let N := fun n => (typed_round_total_population z n ω:ℝ)
  let W := fun n => typed_perron_martingale_weight v ρ z n ω
  let V := fun n => typed_perron_weight v (typed_round_population z n ω)
  have hp : 0<ρ := zero_lt_one.trans hρ
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin d)) v Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) v Finset.univ_nonempty
  let a := v i
  let b := v j
  have ha : 0<a := hv i
  have hb : 0<b := hv j
  have hmin (l : Fin d) : a≤v l := hi l (Finset.mem_univ l)
  have hmax (l : Fin d) : v l≤b := hj l (Finset.mem_univ l)
  have hN (n : ℕ) : N n=∑ l : Fin d,(typed_round_population z n ω l:ℝ) := by
    simp [N,typed_round_total_population]
  have hNV (n : ℕ) : a*N n≤V n ∧ V n≤b*N n := by
    rw [hN]
    exact typed_weight_bounds_of_min_max v a b hmin hmax _
  have hsmall : ∀ᶠ n : ℕ in atTop,L/2<W n :=
    hlim.eventually (lt_mem_nhds (by linarith))
  have hlarge : ∀ᶠ n : ℕ in atTop,W n<2*L :=
    hlim.eventually (gt_mem_nhds (by linarith))
  let c₁ := (L/2)/b
  let c₂ := (2*L)/a
  have hc₁ : 0<c₁ := div_pos (by linarith) hb
  have hc₂ : 0<c₂ := div_pos (by linarith) ha
  have hcompare : ∀ᶠ n : ℕ in atTop,c₁*ρ^n≤N n ∧ N n≤c₂*ρ^n := by
    filter_upwards [hsmall,hlarge] with n h1 h2
    have hpow : 0<ρ^n := pow_pos hp _
    have h1' : (L/2)*ρ^n<V n := (lt_div_iff₀ hpow).mp h1
    have h2' : V n<(2*L)*ρ^n := (div_lt_iff₀ hpow).mp h2
    constructor
    · apply (mul_le_mul_iff_right₀ hb).mp
      have he : b*(c₁*ρ^n)=(L/2)*ρ^n := by dsimp [c₁]; field_simp [hb.ne']
      rw [he]
      exact h1'.le.trans (hNV n).2
    · apply (mul_le_mul_iff_right₀ ha).mp
      have he : a*(c₂*ρ^n)=(2*L)*ρ^n := by dsimp [c₂]; field_simp [ha.ne']
      rw [he]
      exact (hNV n).1.trans h2'.le
  have hcomparelog : ∀ᶠ n : ℕ in atTop,
      Real.log c₁/(n:ℝ)+Real.log ρ≤Real.log (N n)/(n:ℝ) ∧
      Real.log (N n)/(n:ℝ)≤Real.log c₂/(n:ℝ)+Real.log ρ := by
    filter_upwards [hcompare,eventually_gt_atTop 0] with n hn hn0
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn0
    have hPow : 0<ρ^n := pow_pos hp n
    have hNpos : 0<N n := (mul_pos hc₁ hPow).trans_le hn.1
    have h1 := Real.log_le_log (mul_pos hc₁ hPow) hn.1
    have h2 := Real.log_le_log hNpos hn.2
    rw [Real.log_mul hc₁.ne' hPow.ne',Real.log_pow] at h1
    rw [Real.log_mul hc₂.ne' hPow.ne',Real.log_pow] at h2
    constructor
    · apply (le_div_iff₀ hn').mpr
      convert h1 using 1
      field_simp [hn'.ne']
    · apply (div_le_iff₀ hn').mpr
      convert h2 using 1
      field_simp [hn'.ne']
  have ht (c : ℝ) : Tendsto (fun n : ℕ => Real.log c/(n:ℝ)+Real.log ρ) atTop (𝓝 (Real.log ρ)) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (Real.log c)
    have h' := h.add_const (Real.log ρ)
    simpa [div_eq_mul_inv] using h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht c₁) (ht c₂)
    (hcomparelog.mono fun _ h => h.1) (hcomparelog.mono fun _ h => h.2)

/-- On the actual nonextinction event, the positive limit gives the
total population logarithmic growth rate, almost surely. -/
theorem typed_perron_survival_log_growth {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,
      (∀ n,typed_round_population z n ω≠0) →
      Tendsto (fun n : ℕ => Real.log (typed_round_total_population z n ω:ℝ)/(n:ℝ)) atTop
        (𝓝 (Real.log ρ)) := by
  filter_upwards [typed_perron_L2_ae_tendsto ν hfin v hv ρ hρ heig z,
    typed_perron_L2_limit_nonneg ν hfin v hv ρ hρ heig z,
    typed_perron_limit_zero_iff_extinction ν hfin v hv ρ hρ heig z] with ω hlim hnn heq hsurv
  have hp : 0<typed_perron_L2_limit ν hfin v ρ heig z ω :=
    lt_of_le_of_ne hnn (fun h => by
      obtain ⟨n,hn⟩ := heq.mp h.symm
      exact hsurv n hn)
  exact typed_perron_positive_limit_log_rate v hv ρ hρ z ω _ hp hlim

/-- The full theorem 10.3: in the actual finite-type branching process,
positive Perron growth limit is equivalent almost surely to
nonextinction; on surviving paths the unweighted total population's
logarithmic growth rate is log ρ. -/
theorem multitype_perron_positive_limit_iff_survival {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,
      (typed_perron_L2_limit ν hfin v ρ heig z ω=0 ↔
        (∃ n,typed_round_population z n ω=0)) ∧
      (0<typed_perron_L2_limit ν hfin v ρ heig z ω ↔
        ∀ n,typed_round_population z n ω≠0) ∧
      ((∀ n,typed_round_population z n ω≠0) →
        Tendsto (fun n : ℕ => Real.log (typed_round_total_population z n ω:ℝ)/(n:ℝ)) atTop
          (𝓝 (Real.log ρ))) := by
  filter_upwards [typed_perron_limit_zero_iff_extinction ν hfin v hv ρ hρ heig z,
    typed_perron_L2_limit_nonneg ν hfin v hv ρ hρ heig z,
    typed_perron_survival_log_growth ν hfin v hv ρ hρ heig z] with ω heq hn hg
  refine ⟨heq,?_,hg⟩
  constructor
  · intro hp n hz
    exact hp.ne' (heq.mpr ⟨n,hz⟩)
  · intro hs
    exact lt_of_le_of_ne hn (fun h => by
      obtain ⟨n,hn'⟩ := heq.mp h.symm
      exact hs n hn')

end MathLibrary.Probability.BranchingProcesses
