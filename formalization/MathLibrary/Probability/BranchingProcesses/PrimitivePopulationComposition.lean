import MathLibrary.Probability.BranchingProcesses.MultitypePerronSurvivalLimit
import MathLibrary.Probability.BranchingProcesses.PrimitivePerronContraction
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology MeasureTheory RealInnerProductSpace

namespace MathLibrary.Probability.BranchingProcesses

private theorem real_composition_L2_norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x : Lp ℝ 2 P) : ‖x‖^2=∫ ω,(x ω)^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun ω=>by change x ω*x ω=(x ω)^2;ring

/-- Every actual finite generation weight, not just the Perron eigenweight,
has a finite second moment because the strictly positive eigenweight dominates
each unweighted coordinate. -/
theorem typed_round_arbitrary_weight_memLp {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v = ρ • v)
    (z : TypeCounts d) (n : ℕ) (a : Fin d → ℝ) :
    MemLp (fun ω=>typed_perron_weight a (typed_round_population z n ω)) 2
      (typed_round_process_measure ν) := by
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i => |a i|/v i)
  let C := max D 0
  have hC : 0≤C := le_max_right _ _
  have hc (i : Fin d) : |a i|≤C*v i :=
    (div_le_iff₀ (hv i)).mp ((hD (Set.mem_range_self i)).trans (le_max_left _ _))
  have hL := (typed_round_population_weight_memLp ν hfin v ρ heig z n).const_mul C
  apply hL.mono'
    ((measurable_of_countable (typed_perron_weight a)).comp
      (measurable_typed_round_population z n)).aestronglyMeasurable
  exact ae_of_all _ fun ω=>by
    let k := typed_round_population z n ω
    change ‖typed_perron_weight a k‖ ≤ C*typed_perron_weight v k
    unfold typed_perron_weight
    rw [Real.norm_eq_abs,Finset.mul_sum]
    calc
      |∑ i : Fin d,(k i:ℝ)*a i| ≤ ∑ i,|(k i:ℝ)*a i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i,(k i:ℝ)*|a i| := by simp only [abs_mul,Nat.abs_cast]
      _ ≤ ∑ i,C*((k i:ℝ)*v i) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ (k i:ℝ)*(C*v i) := mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _)
          _ = _ := by ring

/-- The authentic offspring variance around the conditional mean of any
deterministic test weight: whole offspring vectors may be correlated within
an individual; the variance sum uses only different parents' independence. -/
theorem typed_round_centered_weight_variance {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (a : Fin d → ℝ) (k : TypeCounts d) :
    (∫ r,(typed_perron_weight a (typed_round_next k r) -
        typed_perron_weight (typed_mean_matrix ν *ᵥ a) k)^2 ∂typed_round_measure ν) =
      typed_perron_weight (typed_perron_variance ν a) k := by
  have h := typed_round_weight_variance ν hfin a k
  rw [variance_eq_integral (typed_round_weight_memLp ν hfin a k).aemeasurable,
    typed_round_weight_integral ν hfin a] at h
  exact h

/-- Innovation for an arbitrary test weight and its genuine conditional
mean, on the original branching probability space. -/
noncomputable def typed_weight_innovation {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (a : Fin d → ℝ) (z : TypeCounts d) (n : ℕ) (ω : TypedRoundSpace d) : ℝ :=
  typed_perron_weight a (typed_round_population z (n+1) ω) -
    typed_perron_weight (typed_mean_matrix ν *ᵥ a) (typed_round_population z n ω)

theorem typed_weight_innovation_memLp {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (a : Fin d → ℝ) :
    MemLp (typed_weight_innovation ν a z n) 2 (typed_round_process_measure ν) :=
  (typed_round_arbitrary_weight_memLp ν hfin v hv ρ heig z (n+1) a).sub
    (typed_round_arbitrary_weight_memLp ν hfin v hv ρ heig z n (typed_mean_matrix ν *ᵥ a))

/-- Exact genuine second moment of the one-generation innovation for
all test weights, with the past population averaged under the real law. -/
theorem typed_weight_innovation_second {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (a : Fin d → ℝ) :
    (∫ ω,(typed_weight_innovation ν a z n ω)^2 ∂typed_round_process_measure ν)=
      ((fun j => (z j:ℝ)) ᵥ* (typed_mean_matrix ν)^n) ⬝ᵥ typed_perron_variance ν a := by
  let P := typed_round_process_measure ν
  let c := typed_perron_variance ν a
  let b := typed_mean_matrix ν *ᵥ a
  let f := fun (k : TypeCounts d) r => (typed_perron_weight a (typed_round_next k r)-
    typed_perron_weight b k)^2
  have hfM (k : TypeCounts d) : Measurable (f k) :=
    (((measurable_of_countable (typed_perron_weight a)).comp
      (measurable_typed_round_next.comp (measurable_const.prodMk measurable_id))).sub measurable_const).pow_const 2
  have hfLp (k : TypeCounts d) : MemLp
      (fun r=>typed_perron_weight a (typed_round_next k r)-typed_perron_weight b k)
      2 (typed_round_measure ν) :=
    (typed_round_weight_memLp ν hfin a k).sub (memLp_const _)
  have hfi (k : TypeCounts d) : Integrable (f k) (typed_round_measure ν) :=
    (memLp_two_iff_integrable_sq (hfLp k).aestronglyMeasurable).mp (hfLp k)
  have hf0 : ∀ k r,0≤f k r := fun k r=>sq_nonneg _
  have hg0 (k : TypeCounts d) : 0≤typed_perron_weight c k := by
    rw [← typed_round_centered_weight_variance ν hfin a k]
    exact integral_nonneg fun r=>sq_nonneg _
  have h := typed_round_conditional_ofReal_lintegral ν z n Set.univ MeasurableSet.univ f
    (typed_perron_weight c) hfM hf0 hfi (typed_round_centered_weight_variance ν hfin a)
  simp only [Measure.restrict_univ] at h
  have hI := typed_weight_innovation_memLp ν hfin v hv ρ heig z n a
  have hI' := (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
  have hcI := typed_round_population_weight_integrable ν (typed_finite_mean_of_second ν hfin) c z n
  change (∫⁻ ω,ENNReal.ofReal ((typed_weight_innovation ν a z n ω)^2) ∂P)=
    ∫⁻ ω,ENNReal.ofReal (typed_perron_weight c (typed_round_population z n ω)) ∂P at h
  rw [← ofReal_integral_eq_lintegral_ofReal hI' (ae_of_all _ fun ω=>sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hcI (ae_of_all _ fun ω=>hg0 _)] at h
  apply_fun ENNReal.toReal at h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω=>sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun ω=>hg0 _),
    typed_round_population_weight_integral ν (typed_finite_mean_of_second ν hfin)] at h
  exact h

/-- The actual innovation, divided by the next generation's Perron
scale, has geometrically decaying second moment for every fixed test weight. -/
theorem typed_scaled_weight_innovation_second_bound {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (a : Fin d → ℝ) :
    ∃ C≥0,∀ n : ℕ,
      (∫ ω,(typed_weight_innovation ν a z n ω/ρ^(n+1))^2 ∂typed_round_process_measure ν)
      ≤ C/ρ^n := by
  let c := typed_perron_variance ν a
  let P := typed_round_process_measure ν
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i=> c i/v i)
  let K := max D 0
  have hK : 0≤K := le_max_right _ _
  have hc (i : Fin d) : c i≤K*v i :=
    (div_le_iff₀ (hv i)).mp ((hD (Set.mem_range_self i)).trans (le_max_left _ _))
  have hw (k : TypeCounts d) : typed_perron_weight c k≤K*typed_perron_weight v k := by
    unfold typed_perron_weight
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ (k i:ℝ)*(K*v i) := mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hpos : 0<ρ := zero_lt_one.trans hρ
  have hfin1 := typed_finite_mean_of_second ν hfin
  have hbound (n : ℕ) :
      ((fun j=>(z j:ℝ)) ᵥ* (typed_mean_matrix ν)^n) ⬝ᵥ c ≤
      K*(typed_perron_weight v z*ρ^n) := by
    have hi := typed_round_population_weight_integrable ν hfin1 v z n
    have hcI := typed_round_population_weight_integrable ν hfin1 c z n
    have h := integral_mono hcI (hi.const_mul K) (fun ω=>hw (typed_round_population z n ω))
    rw [integral_const_mul] at h
    have hmean := typed_perron_martingale_weight_mean ν hfin v (fun i=>(hv i).le) ρ hpos heig z n
    unfold typed_perron_martingale_weight at hmean
    rw [integral_div] at hmean
    have hmean' : (∫ ω,typed_perron_weight v (typed_round_population z n ω) ∂P)=
        typed_perron_weight v z*ρ^n := (div_eq_iff (pow_ne_zero _ hpos.ne')).mp hmean
    rw [hmean',typed_round_population_weight_integral ν hfin1 c z n] at h
    exact h
  refine ⟨K*typed_perron_weight v z/ρ^2,
    div_nonneg (mul_nonneg hK (typed_perron_weight_nonneg v (fun i=>(hv i).le) z))
      (sq_nonneg _),fun n=>?_⟩
  simp_rw [div_pow]
  rw [integral_div,typed_weight_innovation_second ν hfin v hv ρ heig]
  calc
    _ ≤ (K*(typed_perron_weight v z*ρ^n))/(ρ^(n+1))^2 :=
      div_le_div_of_nonneg_right (hbound n) (sq_nonneg _)
    _ = _ := by
      rw [pow_succ]
      field_simp [hpos.ne']
      ring


section RowAction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right multiplication of a row with entries in a real normed space by
a scalar matrix. This is used with the actual real L² space. -/
private noncomputable def compositionRowAct (x : ι → E) (A : Matrix ι ι ℝ) : ι → E :=
  fun j=>∑ i : ι,A i j • x i

omit [DecidableEq ι] in
private theorem compositionRowAct_add (x y : ι → E) (A : Matrix ι ι ℝ) :
    compositionRowAct (x+y) A = compositionRowAct x A+compositionRowAct y A := by
  ext j
  simp only [compositionRowAct,Pi.add_apply,smul_add,Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem compositionRowAct_matrix_sub (x : ι → E) (A B : Matrix ι ι ℝ) :
    compositionRowAct x (A-B) = compositionRowAct x A-compositionRowAct x B := by
  ext j
  simp only [compositionRowAct,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib,Pi.sub_apply]

private theorem compositionRowAct_one (x : ι → E) :
    compositionRowAct x (1 : Matrix ι ι ℝ) = x := by
  ext j
  simp [compositionRowAct,Matrix.one_apply,Finset.sum_ite_eq']

omit [DecidableEq ι] in
private theorem compositionRowAct_mul (x : ι → E) (A B : Matrix ι ι ℝ) :
    compositionRowAct (compositionRowAct x A) B=compositionRowAct x (A*B) := by
  ext j
  simp only [compositionRowAct,smul_sum,Matrix.mul_apply,sum_smul,smul_smul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext k
  rw [mul_comm]

omit [DecidableEq ι] in
private theorem compositionRowAct_norm_le (x : ι → E) (A : Matrix ι ι ℝ) (j : ι)
    (c : ℝ) (hc : ∀ i j,‖A i j‖≤c) :
    ‖compositionRowAct x A j‖≤(∑ i,‖x i‖)*c := by
  unfold compositionRowAct
  calc
    _ ≤ ∑ i,‖A i j • x i‖ := norm_sum_le _ _
    _ = ∑ i,‖A i j‖*‖x i‖ := by simp only [norm_smul]
    _ ≤ ∑ i,c*‖x i‖ := sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hc i j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,mul_comm]

/-- Algebraic variation of constants for every actual row recurrence:
the residual at generation n is the deterministic initial residual plus
the finite convolution of every previous innovation with the true matrix
residual. The statement also applies to normed-space-valued rows. -/
private theorem compositionRowAct_residual_formula (x : ℕ → ι → E)
    (A J : Matrix ι ι ℝ) (hAJ : A*J=J)
    (D : ℕ → ι → E)
    (hrec : ∀ n,x (n+1) = compositionRowAct (x n) A + D n) :
    ∀ n m,
      compositionRowAct (x n) (A^m-J) =
      compositionRowAct (x 0) (A^(n+m)-J) +
        ∑ k ∈ range n,compositionRowAct (D k) (A^(n-1-k+m)-J) := by
  intro n
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    rw [hrec,compositionRowAct_add,compositionRowAct_mul,mul_sub,← pow_succ',hAJ,ih (m+1),
      sum_range_succ]
    have hsum : (∑ k ∈ range n, compositionRowAct (D k) (A^(n-1-k+(m+1))-J))=
        ∑ k ∈ range n,compositionRowAct (D k) (A^(n+1-1-k+m)-J) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      congr 3; omega
    rw [hsum,show n+(m+1)=n+1+m by omega,show n+1-1-n+m=m by omega,add_assoc]

/-- Normed-space residuals decay in absolutely summable norm whenever the
actual innovations do, and a deterministic matrix has an all-generation
geometric Perron residual. No orthogonality or random mixing is assumed here. -/
private theorem compositionRowAct_residual_summable (x : ℕ → ι → E)
    (A J : Matrix ι ι ℝ) (hAJ : A*J=J)
    (D : ℕ → ι → E)
    (hrec : ∀ n,x (n+1) = compositionRowAct (x n) A + D n)
    (hD : ∀ i,Summable (fun n=>‖D n i‖))
    (C η : ℝ) (hC : 0≤C) (hη : 0<η) (hη1 : η<1)
    (hB : ∀ n i j, ‖(A^n-J) i j‖≤C*η^n) (j : ι) :
    Summable (fun n=>‖compositionRowAct (x n) (1-J) j‖) := by
  let f := fun n : ℕ=>∑ i : ι,‖D n i‖
  let g := fun n : ℕ=>C*η^n
  have hf0 (n : ℕ) : 0≤f n := sum_nonneg fun i _=>norm_nonneg _
  have hg0 (n : ℕ) : 0≤g n := mul_nonneg hC (pow_nonneg hη.le _)
  have hf : Summable f := by
    simpa only [f,Finset.sum_apply] using (summable_sum (s:=Finset.univ) (fun i _=>hD i))
  have hg : Summable g := (summable_geometric_of_lt_one hη.le hη1).mul_left C
  have hf' : Summable fun n=>‖f n‖ := by simpa only [Real.norm_of_nonneg (hf0 _)] using hf
  have hg' : Summable fun n=>‖g n‖ := by simpa only [Real.norm_of_nonneg (hg0 _)] using hg
  have hconv := summable_sum_mul_range_of_summable_norm' hf' hf hg' hg
  have hinit : Summable (fun n=>(∑ i : ι,‖x 0 i‖)*g (n+1)) :=
    ((summable_nat_add_iff 1).2 hg).mul_left _
  have hs := hinit.add hconv
  apply (summable_nat_add_iff 1).1
  apply hs.of_nonneg_of_le (fun n=>norm_nonneg _) 
  intro n
  have hform := congrFun (compositionRowAct_residual_formula x A J hAJ D hrec (n+1) 0) j
  simp only [pow_zero,add_zero,Pi.add_apply,Finset.sum_apply] at hform
  rw [hform]
  calc
    _ ≤ ‖compositionRowAct (x 0) (A^(n+1)-J) j‖+
      ‖∑ k ∈ range (n+1),compositionRowAct (D k) (A^(n-k)-J) j‖ := norm_add_le _ _
    _ ≤ (∑ i : ι,‖x 0 i‖)*g (n+1)+
      ∑ k ∈ range (n+1),‖compositionRowAct (D k) (A^(n-k)-J) j‖ :=
      add_le_add (compositionRowAct_norm_le _ _ _ _ (hB (n+1))) (norm_sum_le _ _)
    _ ≤ (∑ i : ι,‖x 0 i‖)*g (n+1)+∑ k ∈ range (n+1), f k*g (n-k) :=
      add_le_add le_rfl (sum_le_sum fun k _=>compositionRowAct_norm_le _ _ _ _ (hB (n-k)))

end RowAction


private theorem composition_weight_single {d : ℕ} (k : TypeCounts d) (j : Fin d) :
    typed_perron_weight (Pi.single j (1:ℝ)) k=(k j:ℝ) := by
  exact dotProduct_single_one _ _

/-- Actual normalized unweighted population coordinate. -/
noncomputable def typed_normalized_coordinate {d : ℕ} (ρ : ℝ) (z : TypeCounts d)
    (n : ℕ) (j : Fin d) (ω : TypedRoundSpace d) : ℝ :=
  (typed_round_population z n ω j:ℝ)/ρ^n

theorem typed_normalized_coordinate_memLp {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (j : Fin d) :
    MemLp (typed_normalized_coordinate ρ z n j) 2 (typed_round_process_measure ν) := by
  have h := (typed_round_arbitrary_weight_memLp ν hfin v hv ρ heig z n
    (Pi.single j (1:ℝ))).mul_const (ρ^n)⁻¹
  simpa only [typed_normalized_coordinate,composition_weight_single,div_eq_mul_inv] using h

/-- The genuine normalized population coordinate as a square-integrable
random variable, with its almost-sure representative fixed to the process. -/
noncomputable def typed_normalized_coordinate_L2 {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (j : Fin d) : Lp ℝ 2 (typed_round_process_measure ν) :=
  (typed_normalized_coordinate_memLp ν hfin v hv ρ heig z n j).toLp
    (typed_normalized_coordinate ρ z n j)

theorem typed_normalized_coordinate_L2_ae_eq {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (j : Fin d) :
    (typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n j :
      TypedRoundSpace d → ℝ) =ᵐ[typed_round_process_measure ν] typed_normalized_coordinate ρ z n j :=
  MemLp.coeFn_toLp _

private theorem composition_Lp_sum_ae {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} (s : Finset ι) (x : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ s,x i) =ᵐ[P] fun ω=>∑ i ∈ s,x i ω := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty] using Lp.coeFn_zero ℝ 2 P
  | @insert i s hi ih =>
    rw [sum_insert hi]
    filter_upwards [Lp.coeFn_add (x i) (∑ j ∈ s,x j),ih] with ω h1 h2
    rw [h1,Pi.add_apply,h2,sum_insert hi]

private theorem composition_Lp_rowAct_ae {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} (x : ι → Lp ℝ 2 P) (A : Matrix ι ι ℝ) (j : ι) :
    ⇑(compositionRowAct x A j) =ᵐ[P] fun ω=>∑ i : ι,A i j*x i ω := by
  unfold compositionRowAct
  have hsmul : ∀ᵐ ω ∂P,∀ i : ι,(A i j • x i) ω=A i j*x i ω :=
    ae_all_iff.2 fun i=>Lp.coeFn_smul (A i j) (x i)
  filter_upwards [composition_Lp_sum_ae Finset.univ (fun i => A i j • x i),hsmul] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _=>h2 i

/-- Innovation of the actual normalized coordinate, seen in L².
The recurrence is determined by the true mean matrix, never postulated. -/
noncomputable def typed_normalized_coordinate_innovation_L2 {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (j : Fin d) : Lp ℝ 2 (typed_round_process_measure ν) :=
  typed_normalized_coordinate_L2 ν hfin v hv ρ heig z (n+1) j-
    compositionRowAct (typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n)
      (ρ⁻¹ • typed_mean_matrix ν) j

/-- The L² recurrence error is exactly the centered next-generation error
of the original process, divided by the next generation's scale. -/
theorem typed_normalized_coordinate_innovation_L2_ae {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 0<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (j : Fin d) :
    ⇑(typed_normalized_coordinate_innovation_L2 ν hfin v hv ρ heig z n j)
      =ᵐ[typed_round_process_measure ν]
      fun ω=>typed_weight_innovation ν (Pi.single j (1:ℝ)) z n ω / ρ^(n+1) := by
  let P := typed_round_process_measure ν
  let X := typed_normalized_coordinate_L2 ν hfin v hv ρ heig z
  let A := ρ⁻¹ • typed_mean_matrix ν
  let Y := compositionRowAct (X n) A j
  change ⇑(X (n+1) j-Y) =ᵐ[P] _
  have hx : ∀ᵐ ω ∂P,∀ i,X n i ω=typed_normalized_coordinate ρ z n i ω :=
    ae_all_iff.2 fun i=>typed_normalized_coordinate_L2_ae_eq ν hfin v hv ρ heig z n i
  filter_upwards [Lp.coeFn_sub (X (n+1) j) Y,composition_Lp_rowAct_ae (X n) A j,hx,
    typed_normalized_coordinate_L2_ae_eq ν hfin v hv ρ heig z (n+1) j]
    with ω hsub hY hX hnext
  rw [hsub,Pi.sub_apply,hY,hnext]
  simp_rw [hX,typed_normalized_coordinate,typed_weight_innovation,composition_weight_single,
    Matrix.mulVec_single_one]
  unfold typed_perron_weight A
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.col_apply,sub_div]
  rw [Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  field_simp [hρ.ne']

/-- Actual coordinate innovations are summable in L² norm. -/
theorem typed_normalized_coordinate_innovation_L2_summable {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (j : Fin d) :
    Summable fun n=>‖typed_normalized_coordinate_innovation_L2 ν hfin v hv ρ heig z n j‖ := by
  let D := fun n=>typed_normalized_coordinate_innovation_L2 ν hfin v hv ρ heig z n j
  have hp : 0<ρ := zero_lt_one.trans hρ
  obtain ⟨C,hC,hb⟩ := typed_scaled_weight_innovation_second_bound ν hfin v hv ρ hρ heig z
    (Pi.single j (1:ℝ))
  have hsq (n : ℕ) : ‖D n‖^2≤C/ρ^n := by
    rw [real_composition_L2_norm_sq_eq_integral]
    refine (le_of_eq (integral_congr_ae ?_)).trans (hb n)
    filter_upwards [typed_normalized_coordinate_innovation_L2_ae ν hfin v hv ρ hp heig z n j]
      with ω hω
    rw [hω]
  let q := Real.sqrt ρ⁻¹
  let b := Real.sqrt C
  have hq0 : 0≤q := Real.sqrt_nonneg _
  have hq1 : q<1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (inv_nonneg.mpr hp.le)
      (inv_lt_one_of_one_lt₀ hρ)
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have hbound (n : ℕ) : ‖D n‖≤b*q^n := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb0 (pow_nonneg hq0 _))).mp
    rw [mul_pow,show b^2=C from Real.sq_sqrt hC,← pow_mul,Nat.mul_comm n 2,pow_mul,
      show q^2=ρ⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hp.le),inv_pow,← div_eq_mul_inv]
    exact hsq n
  exact Summable.of_nonneg_of_le (fun n=>norm_nonneg _) hbound
    ((summable_geometric_of_lt_one hq0 hq1).mul_left b)


/-- Residual from the actual Perron component at each generation. -/
noncomputable def typed_normalized_composition_residual_L2 {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (j : Fin d) : Lp ℝ 2 (typed_round_process_measure ν) :=
  typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n j-
    w j • typed_perron_L2 ν hfin v ρ heig z n

theorem typed_normalized_composition_residual_L2_ae {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (j : Fin d) :
    ⇑(typed_normalized_composition_residual_L2 ν hfin v hv w ρ heig z n j)
      =ᵐ[typed_round_process_measure ν] fun ω =>
      typed_normalized_coordinate ρ z n j ω-
        w j*typed_perron_martingale_weight v ρ z n ω := by
  unfold typed_normalized_composition_residual_L2
  filter_upwards [Lp.coeFn_sub (typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n j)
    (w j • typed_perron_L2 ν hfin v ρ heig z n),
    Lp.coeFn_smul (w j) (typed_perron_L2 ν hfin v ρ heig z n),
    typed_normalized_coordinate_L2_ae_eq ν hfin v hv ρ heig z n j,
    typed_perron_L2_ae_eq ν hfin v ρ heig z n] with ω hsub hsmul hx hw
  rw [hsub,Pi.sub_apply,hx,hsmul,Pi.smul_apply,smul_eq_mul,hw]

private theorem composition_L2_Perron_projection {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) :
    compositionRowAct (typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n)
      (Matrix.vecMulVec v w) = fun j=>w j • typed_perron_L2 ν hfin v ρ heig z n := by
  funext j
  let X := typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n
  apply Lp.ext
  have hx : ∀ᵐ ω ∂typed_round_process_measure ν,∀ i,
      X i ω=typed_normalized_coordinate ρ z n i ω :=
    ae_all_iff.2 fun i=>typed_normalized_coordinate_L2_ae_eq ν hfin v hv ρ heig z n i
  filter_upwards [composition_Lp_rowAct_ae X (Matrix.vecMulVec v w) j,
    hx,Lp.coeFn_smul (w j) (typed_perron_L2 ν hfin v ρ heig z n),
    typed_perron_L2_ae_eq ν hfin v ρ heig z n] with ω h1 hX hsmul hW
  rw [h1,hsmul,Pi.smul_apply,smul_eq_mul,hW]
  simp_rw [hX,Matrix.vecMulVec_apply,typed_normalized_coordinate,typed_perron_martingale_weight,
    typed_perron_weight]
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Summability of the true composition residual in L² norm, from the
actual coordinate innovation laws and the primitive-matrix geometric
bound. This uses an absolutely summable Cauchy-product bound rather
than presuming independent colors or orthogonality. -/
theorem typed_normalized_composition_residual_L2_summable {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) (j : Fin d) :
    Summable (fun n => ‖typed_normalized_composition_residual_L2 ν hfin v hv w ρ heig z n j‖) := by
  let X := typed_normalized_coordinate_L2 ν hfin v hv ρ heig z
  let A := ρ⁻¹ • typed_mean_matrix ν
  let J := Matrix.vecMulVec v w
  let D := typed_normalized_coordinate_innovation_L2 ν hfin v hv ρ heig z
  have hp : 0<ρ := zero_lt_one.trans hρ
  have hAJ : A*J=J := by
    dsimp only [A,J]
    rw [Matrix.mul_vecMulVec,Matrix.smul_mulVec,heig,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  have hD : ∀ i,Summable (fun n=>‖D n i‖) :=
    typed_normalized_coordinate_innovation_L2_summable ν hfin v hv ρ hρ heig z
  have hrec : ∀ n,X (n+1)=compositionRowAct (X n) A+D n := by
    intro n
    funext i
    change X (n+1) i = compositionRowAct (X n) A i + (X (n+1) i-compositionRowAct (X n) A i)
    abel
  obtain ⟨C,η,hC,hη,hη1,hB⟩ := primitive_perron_geometric_entries hp hv heig hleig hpair hprim
  have hentries : ∀ n i j,‖(A^n-J) i j‖≤C*η^n := by
    intro n i j
    dsimp only [A,J]
    rw [smul_pow]
    exact hB n i j
  have hs := compositionRowAct_residual_summable X A J hAJ D hrec hD C η hC hη hη1 hentries j
  have he (n : ℕ) : compositionRowAct (X n) (1-J) j =
      typed_normalized_composition_residual_L2 ν hfin v hv w ρ heig z n j := by
    rw [compositionRowAct_matrix_sub,compositionRowAct_one]
    change (X n-compositionRowAct (X n) J) j=_
    rw [composition_L2_Perron_projection ν hfin v hv w ρ heig z n]
    rfl
  simpa only [he] using hs

/-- In a probability space an absolutely summable sequence of L² norms
gives almost surely summable absolute sample values, hence pointwise
convergence to zero. The proof uses the true L¹–L² inequality and Tonelli. -/
private theorem composition_L2_summable_ae_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (R : ℕ → Lp ℝ 2 P)
    (hR : Summable fun n=>‖R n‖) :
    ∀ᵐ ω ∂P,Tendsto (fun n=>R n ω) atTop (𝓝 0) := by
  have hbound (n : ℕ) : (∫⁻ ω,‖R n ω‖ₑ ∂P)≤ENNReal.ofReal ‖R n‖ := by
    rw [ofReal_norm_eq_enorm,Lp.enorm_def,← eLpNorm_one_eq_lintegral_enorm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable (R n))
  have hM (n : ℕ) : Measurable (fun ω=>‖R n ω‖ₑ) := (Lp.stronglyMeasurable (R n)).measurable.enorm
  have hItop : (∫⁻ ω,∑' n,‖R n ω‖ₑ ∂P)≠∞ := by
    rw [lintegral_tsum (fun n=>(hM n).aemeasurable)]
    exact ne_top_of_le_ne_top hR.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hM) hItop] with ω hω
  have hsum := ENNReal.summable_toReal hω.ne
  have hsum' : Summable (fun n=>‖R n ω‖) := by
    simpa only [← ofReal_norm_eq_enorm,ENNReal.toReal_ofReal (norm_nonneg _)] using hsum
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsum'.tendsto_atTop_zero

/-- Genuine L² convergence of every normalized coordinate to the same
branching Perron martingale limit multiplied by the left Perron coordinate. -/
theorem typed_normalized_composition_L2_tendsto {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) (j : Fin d) :
    Tendsto (fun n=>typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n j) atTop
      (𝓝 (w j • typed_perron_L2_limit ν hfin v ρ heig z)) := by
  have hs := typed_normalized_composition_residual_L2_summable ν hfin v hv w ρ hρ heig hleig hpair hprim z j
  have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero
  have hw := (typed_perron_L2_tendsto ν hfin v hv ρ hρ heig z).const_smul (w j)
  have h := hz.add hw
  rw [zero_add] at h
  apply h.congr
  intro n
  unfold typed_normalized_composition_residual_L2
  abel

/-- Actual almost-sure joint normalized population convergence, not merely
convergence of random variable equivalence classes. -/
theorem typed_normalized_composition_ae_tendsto {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,
      Tendsto (fun n j=>typed_normalized_coordinate ρ z n j ω) atTop
        (𝓝 (fun j=>typed_perron_L2_limit ν hfin v ρ heig z ω*w j)) := by
  let P := typed_round_process_measure ν
  let R := typed_normalized_composition_residual_L2 ν hfin v hv w ρ heig z
  have hres : ∀ᵐ ω ∂P,∀ j,Tendsto (fun n=>R n j ω) atTop (𝓝 0) :=
    ae_all_iff.2 fun j=>composition_L2_summable_ae_zero (fun n=>R n j)
      (typed_normalized_composition_residual_L2_summable ν hfin v hv w ρ hρ heig hleig hpair hprim z j)
  have heq : ∀ᵐ ω ∂P,∀ n j,R n j ω=typed_normalized_coordinate ρ z n j ω-
    w j*typed_perron_martingale_weight v ρ z n ω :=
    ae_all_iff.2 fun n=>ae_all_iff.2 fun j=>typed_normalized_composition_residual_L2_ae ν hfin v hv w ρ heig z n j
  filter_upwards [hres,heq,typed_perron_L2_ae_tendsto ν hfin v hv ρ hρ heig z] with ω hR hE hW
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (hR j).add (hW.const_mul (w j))
  rw [zero_add,mul_comm] at h
  apply h.congr
  intro n
  rw [hE]
  ring


/-- Actual coordinate mean-square error tends to zero. -/
theorem typed_normalized_composition_coordinate_mean_square {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) (j : Fin d) :
    Tendsto (fun n => ∫ ω,(typed_normalized_coordinate ρ z n j ω-
      typed_perron_L2_limit ν hfin v ρ heig z ω*w j)^2 ∂typed_round_process_measure ν)
      atTop (𝓝 0) := by
  let X := fun n=>typed_normalized_coordinate_L2 ν hfin v hv ρ heig z n j
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  have ht := ((typed_normalized_composition_L2_tendsto ν hfin v hv w ρ hρ heig hleig hpair hprim z j).sub_const
    (w j • L)).norm.pow 2
  have he (n : ℕ) : ‖X n-w j • L‖^2 =
      ∫ ω,(typed_normalized_coordinate ρ z n j ω-L ω*w j)^2 ∂typed_round_process_measure ν := by
    rw [real_composition_L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (X n) (w j • L), Lp.coeFn_smul (w j) L,
      typed_normalized_coordinate_L2_ae_eq ν hfin v hv ρ heig z n j] with ω h1 h2 h3
    rw [h1,Pi.sub_apply,h2,Pi.smul_apply,smul_eq_mul,h3,mul_comm (w j)]
  simpa only [L,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using ht.congr he

/-- The exact Euclidean square loss, integrated under the original
branching law, tends to zero. Finite summation preserves all coordinates,
with no independence assumption on the coordinates themselves. -/
theorem typed_normalized_composition_euclidean_mean_square {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) :
    Tendsto (fun n=>∫ ω,‖(WithLp.toLp 2 (fun j=>typed_normalized_coordinate ρ z n j ω)
        : EuclideanSpace ℝ (Fin d))-
        WithLp.toLp 2 (fun j=>typed_perron_L2_limit ν hfin v ρ heig z ω*w j)‖^2
      ∂typed_round_process_measure ν) atTop (𝓝 0) := by
  let P := typed_round_process_measure ν
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  let f := fun (j : Fin d) (n : ℕ) (ω : TypedRoundSpace d)=>
    (typed_normalized_coordinate ρ z n j ω-L ω*w j)^2
  have hf (j : Fin d) (n : ℕ) : Integrable (f j n) P := by
    have h := (typed_normalized_coordinate_memLp ν hfin v hv ρ heig z n j).sub
      ((Lp.memLp L).mul_const (w j))
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have ht := tendsto_finset_sum Finset.univ fun (j : Fin d) _ =>
    typed_normalized_composition_coordinate_mean_square ν hfin v hv w ρ hρ heig hleig hpair hprim z j
  simp only [sum_const_zero] at ht
  apply ht.congr
  intro n
  change (∑ j : Fin d,∫ ω,f j n ω ∂P) = _
  rw [← integral_finset_sum Finset.univ (fun j _=>hf j n)]
  apply integral_congr_ae
  exact ae_of_all _ fun ω=>by
    change (∑ j : Fin d,f j n ω)=‖(WithLp.toLp 2 (fun j=>typed_normalized_coordinate ρ z n j ω) : EuclideanSpace ℝ (Fin d))-WithLp.toLp 2 (fun j=>L ω*w j)‖^2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_sub,Pi.sub_apply,Real.norm_eq_abs,sq_abs,f,L]

theorem typed_normalized_composition_euclidean_ae {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,
      Tendsto (fun n => (WithLp.toLp 2 (fun j=>typed_normalized_coordinate ρ z n j ω) :
        EuclideanSpace ℝ (Fin d))) atTop
        (𝓝 (WithLp.toLp 2 (fun j=>typed_perron_L2_limit ν hfin v ρ heig z ω*w j))) := by
  filter_upwards [typed_normalized_composition_ae_tendsto ν hfin v hv w ρ hρ heig hleig hpair hprim z]
    with ω hω
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d=>ℝ)).tendsto _).comp hω

/-- On the actual eternal survival event every type proportion converges
almost surely to the normalized left Perron eigenvector. -/
theorem typed_surviving_population_type_proportions {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (hw : ∀ j,0<w j) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,
      (∀ n,typed_round_population z n ω≠0) →
      Tendsto (fun n j=>(typed_round_population z n ω j:ℝ)/typed_round_total_population z n ω)
        atTop (𝓝 (fun j=>w j/(∑ i,w i))) := by
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  have hsumw : 0<∑ i,w i := Finset.sum_pos (fun i _=>hw i) Finset.univ_nonempty
  have hp : 0<ρ := zero_lt_one.trans hρ
  filter_upwards [typed_normalized_composition_ae_tendsto ν hfin v hv w ρ hρ heig hleig hpair hprim z,
    typed_perron_L2_limit_nonneg ν hfin v hv ρ hρ heig z,
    typed_perron_limit_zero_iff_extinction ν hfin v hv ρ hρ heig z] with ω hvec hnn hzero hsurv
  have hL : 0<L ω := lt_of_le_of_ne hnn fun he=>by
    obtain ⟨n,hn⟩ := hzero.mp he.symm
    exact hsurv n hn
  have hcoord := tendsto_pi_nhds.mp hvec
  have hsum := tendsto_finset_sum Finset.univ fun j _=>hcoord j
  rw [← Finset.mul_sum] at hsum
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (hcoord j).div hsum (mul_ne_zero hL.ne' hsumw.ne')
  rw [mul_div_mul_left _ _ hL.ne'] at h
  apply h.congr
  intro n
  change typed_normalized_coordinate ρ z n j ω/(∑ i,typed_normalized_coordinate ρ z n i ω)=_
  unfold typed_normalized_coordinate typed_round_total_population
  rw [← Finset.sum_div,Nat.cast_sum,div_div_div_cancel_right₀ (pow_ne_zero _ hp.ne')]

/-- Theorem 11.2 in its full original stochastic meaning: Euclidean
a.s. convergence and Euclidean L² convergence of actual normalized
multitype population, followed by almost-sure proportions on survival. -/
theorem primitive_multitype_normalized_composition {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (w : Fin d → ℝ) (hw : ∀ j,0<w j) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (hleig : w ᵥ* typed_mean_matrix ν=ρ • w) (hpair : w ⬝ᵥ v=1)
    (hprim : ∃ r : ℕ,0<r ∧ ∀ i j,0<((typed_mean_matrix ν)^r) i j)
    (z : TypeCounts d) :
    (∀ᵐ ω ∂typed_round_process_measure ν,
      Tendsto (fun n=>(WithLp.toLp 2 (fun j=>typed_normalized_coordinate ρ z n j ω) :
        EuclideanSpace ℝ (Fin d))) atTop
        (𝓝 (WithLp.toLp 2 (fun j=>typed_perron_L2_limit ν hfin v ρ heig z ω*w j)))) ∧
    Tendsto (fun n=>∫ ω,‖(WithLp.toLp 2 (fun j=>typed_normalized_coordinate ρ z n j ω) :
        EuclideanSpace ℝ (Fin d))-
        WithLp.toLp 2 (fun j=>typed_perron_L2_limit ν hfin v ρ heig z ω*w j)‖^2
      ∂typed_round_process_measure ν) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂typed_round_process_measure ν,
      (∀ n,typed_round_population z n ω≠0) →
      Tendsto (fun n j=>(typed_round_population z n ω j:ℝ)/typed_round_total_population z n ω)
        atTop (𝓝 (fun j=>w j/(∑ i,w i)))) :=
  ⟨typed_normalized_composition_euclidean_ae ν hfin v hv w ρ hρ heig hleig hpair hprim z,
    typed_normalized_composition_euclidean_mean_square ν hfin v hv w ρ hρ heig hleig hpair hprim z,
    typed_surviving_population_type_proportions ν hfin v hv w hw ρ hρ heig hleig hpair hprim z⟩

end MathLibrary.Probability.BranchingProcesses
