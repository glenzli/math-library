import MathLibrary.Probability.BranchingProcesses.CriticalManyAncestor
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

private abbrev Square := UnitI × UnitI
private def coordSquare (b : Bool) : C(Square,ℝ) :=
  if b then ⟨fun z => (z.1:ℝ),continuous_subtype_val.comp continuous_fst⟩
  else ⟨fun z => (z.2:ℝ),continuous_subtype_val.comp continuous_snd⟩
private noncomputable def square_polynomial : MvPolynomial Bool ℝ →ₐ[ℝ] C(Square,ℝ) :=
  MvPolynomial.aeval coordSquare

private theorem square_polynomial_separates : square_polynomial.range.SeparatesPoints := by
  intro x y hxy
  by_cases h : x.1 = y.1
  · have h' : x.2 ≠ y.2 := fun hh => hxy (Prod.ext h hh)
    refine ⟨coordSquare false,⟨coordSquare false,(by exact ⟨MvPolynomial.X false,MvPolynomial.aeval_X _ _⟩),rfl⟩,?_⟩
    exact fun he => h' (Subtype.ext he)
  · refine ⟨coordSquare true,⟨coordSquare true,(by exact ⟨MvPolynomial.X true,MvPolynomial.aeval_X _ _⟩),rfl⟩,?_⟩
    exact fun he => h (Subtype.ext he)

private theorem square_continuous_integrable (P : ProbabilityMeasure Square) (f : C(Square,ℝ)) :
    Integrable f (P:Measure Square) :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)

/-- Coordinate mixed integer moments determine true weak convergence
of probability laws on the compact square. Polynomial approximation
uses the separating two-coordinate algebra via Stone--Weierstrass. -/
theorem square_mixed_moments_tendsto
    (P : ℕ → ProbabilityMeasure Square) (Q : ProbabilityMeasure Square)
    (h : ∀ j k : ℕ, Tendsto
      (fun n => ∫ z : Square,(z.1:ℝ)^j*(z.2:ℝ)^k ∂(P n:Measure Square)) atTop
      (𝓝 (∫ z : Square,(z.1:ℝ)^j*(z.2:ℝ)^k ∂(Q:Measure Square)))) :
    Tendsto P atTop (𝓝 Q) := by
  have hpoly (p : MvPolynomial Bool ℝ) :
      Tendsto (fun n => ∫ z, square_polynomial p z ∂(P n:Measure Square)) atTop
        (𝓝 (∫ z, square_polynomial p z ∂(Q:Measure Square))) := by
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      have hd : square_polynomial (MvPolynomial.monomial d c) =
          (algebraMap ℝ C(Square,ℝ)) c * (coordSquare true)^(d true) *
            (coordSquare false)^(d false) := by
        unfold square_polynomial
        rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fintype.prod_bool,mul_assoc]
      have he : (fun z : Square => square_polynomial (MvPolynomial.monomial d c) z) =
          fun z => c*((z.1:ℝ)^(d true)*(z.2:ℝ)^(d false)) := by
        funext z
        rw [hd]
        simp [coordSquare,mul_assoc]
      simp_rw [he,integral_const_mul]
      exact (h (d true) (d false)).const_mul c
    | add p q hp hq =>
      simp only [map_add,ContinuousMap.add_apply]
      have he (R : ProbabilityMeasure Square) :
          (∫ z, square_polynomial p z + square_polynomial q z ∂(R:Measure Square)) =
            (∫ z, square_polynomial p z ∂(R:Measure Square)) +
            (∫ z,square_polynomial q z ∂(R:Measure Square)) :=
        integral_add (square_continuous_integrable R (square_polynomial p))
          (square_continuous_integrable R (square_polynomial q))
      simp_rw [he]
      exact hp.add hq
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let f' := f.toContinuousMap
  change Tendsto (fun n => ∫ z,f' z ∂(P n:Measure Square)) atTop
    (𝓝 (∫ z,f' z ∂(Q:Measure Square)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    square_polynomial.range square_polynomial_separates f' (ε/4) (by positivity)
  let G : C(Square,ℝ) := g
  have hG : ‖G-f'‖ < ε/4 := hg
  obtain ⟨p,hp⟩ := g.property
  have hp' : square_polynomial p = G := hp
  have hlim : Tendsto (fun n => ∫ z,G z ∂(P n:Measure Square)) atTop
    (𝓝 (∫ z,G z ∂(Q:Measure Square))) := by simpa [← hp'] using hpoly p
  have herr (R : ProbabilityMeasure Square) :
      dist (∫ z,f' z ∂(R:Measure Square)) (∫ z,G z ∂(R:Measure Square)) ≤ ε/4 := by
    rw [dist_comm,Real.dist_eq,← integral_sub (square_continuous_integrable R G)
      (square_continuous_integrable R f'),← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    calc
      (∫ z, ‖G z-f' z‖ ∂(R:Measure Square)) ≤ ∫ _ : Square, ε/4 ∂(R:Measure Square) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun z => ((G-f').norm_coe_le_norm z).trans hG.le)
      _ = ε/4 := by simp [integral_const,probReal_univ]
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/4) (by positivity)] with n hn
  calc
    dist (∫ z,f' z ∂(P n:Measure Square)) (∫ z,f' z ∂(Q:Measure Square)) ≤
        dist (∫ z,f' z ∂(P n:Measure Square)) (∫ z,G z ∂(P n:Measure Square)) +
        dist (∫ z,G z ∂(P n:Measure Square)) (∫ z,f' z ∂(Q:Measure Square)) :=
      dist_triangle _ _ _
    _ ≤ dist (∫ z,f' z ∂(P n:Measure Square)) (∫ z,G z ∂(P n:Measure Square)) +
        (dist (∫ z,G z ∂(P n:Measure Square)) (∫ z,G z ∂(Q:Measure Square)) +
        dist (∫ z,G z ∂(Q:Measure Square)) (∫ z,f' z ∂(Q:Measure Square))) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      rw [dist_comm (∫ z,G z ∂(Q:Measure Square)) (∫ z,f' z ∂(Q:Measure Square))]
      linarith [herr (P n),herr Q]

/-- Genuine topological embedding of the count and nonnegative size
into the compact square, not merely a measurable injection. -/
noncomputable def joint_compact_exp (z : ℕ × ℝ≥0) : Square :=
  (nn_compact_exp (z.1:ℝ≥0),nn_compact_exp z.2)

theorem joint_compact_exp_isEmbedding : Topology.IsEmbedding joint_compact_exp := by
  have hn : Topology.IsEmbedding (fun n : ℕ => (n:ℝ≥0)) := by
    apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    exact Nat.isUniformEmbedding_coe_real.isEmbedding
  exact (nn_compact_exp_isEmbedding.comp hn).prodMap nn_compact_exp_isEmbedding

noncomputable def joint_compact_law (P : ProbabilityMeasure (ℕ × ℝ≥0)) :
    ProbabilityMeasure Square :=
  P.map joint_compact_exp_isEmbedding.continuous.measurable.aemeasurable

/-- Actual joint Laplace test (two nonnegative coefficients). -/
noncomputable def joint_laplace_test (p : ℕ) (q : ℝ≥0) (z : ℕ × ℝ≥0) : ℝ :=
  Real.exp (-(p:ℝ)*(z.1:ℝ)) * nn_laplace_test q z.2

theorem continuous_joint_laplace_test (p : ℕ) (q : ℝ≥0) :
    Continuous (joint_laplace_test p q) :=
  (continuous_of_discreteTopology (f := fun n : ℕ => Real.exp (-(p:ℝ)*(n:ℝ)))).comp continuous_fst
    |>.mul ((continuous_nn_laplace_test q).comp continuous_snd)

theorem joint_laplace_test_nonneg (p : ℕ) (q : ℝ≥0) (z : ℕ × ℝ≥0) :
    0 ≤ joint_laplace_test p q z :=
  mul_nonneg (Real.exp_pos _).le (nn_laplace_test_nonneg _ _)

theorem joint_laplace_test_le_one (p : ℕ) (q : ℝ≥0) (z : ℕ × ℝ≥0) :
    joint_laplace_test p q z ≤ 1 := by
  unfold joint_laplace_test
  have h1 : Real.exp (-(p:ℝ)*(z.1:ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact mul_le_one₀ h1 (nn_laplace_test_nonneg _ _) (nn_laplace_test_le_one _ _)

theorem joint_laplace_test_integrable (P : Measure (ℕ × ℝ≥0)) [IsFiniteMeasure P]
    (p : ℕ) (q : ℝ≥0) : Integrable (joint_laplace_test p q) P :=
  Integrable.of_bound (continuous_joint_laplace_test p q).aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (joint_laplace_test_nonneg _ _ _)]; exact joint_laplace_test_le_one _ _ _)

private theorem joint_compact_law_moment (P : ProbabilityMeasure (ℕ × ℝ≥0)) (j k : ℕ) :
    ∫ z : Square,(z.1:ℝ)^j*(z.2:ℝ)^k ∂(joint_compact_law P:Measure Square) =
      ∫ z, joint_laplace_test j (k:ℝ≥0) z ∂(P:Measure (ℕ × ℝ≥0)) := by
  change ∫ z : Square,(z.1:ℝ)^j*(z.2:ℝ)^k ∂(P:Measure (ℕ × ℝ≥0)).map joint_compact_exp = _
  have hm : Continuous (fun z : Square => (z.1:ℝ)^j*(z.2:ℝ)^k) :=
    ((continuous_subtype_val.comp continuous_fst).pow j).mul
      ((continuous_subtype_val.comp continuous_snd).pow k)
  rw [integral_map joint_compact_exp_isEmbedding.continuous.measurable.aemeasurable
    hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  change Real.exp (-(max (z.1:ℝ) 0))^j*Real.exp (-(max (z.2:ℝ) 0))^k =
      Real.exp (-(j:ℝ)*(z.1:ℝ))*Real.exp (-(k:ℝ)*(z.2:ℝ))
  rw [max_eq_left (Nat.cast_nonneg z.1 : (0:ℝ) ≤ z.1),
    max_eq_left (show (0:ℝ) ≤ (z.2:ℝ) from z.2.2),← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 2 <;> ring

/-- Mixed transforms imply weak convergence on the original count × size
space; pull back compact closed-set limsup rather than assuming that
weak convergence is preserved under an arbitrary measurable inverse. -/
theorem joint_probability_tendsto_of_laplace (P : ℕ → ProbabilityMeasure (ℕ × ℝ≥0))
    (Q : ProbabilityMeasure (ℕ × ℝ≥0))
    (h : ∀ j k : ℕ, Tendsto
      (fun n => ∫ z,joint_laplace_test j (k:ℝ≥0) z ∂(P n:Measure (ℕ × ℝ≥0))) atTop
      (𝓝 (∫ z,joint_laplace_test j (k:ℝ≥0) z ∂(Q:Measure (ℕ × ℝ≥0))))) :
    Tendsto P atTop (𝓝 Q) := by
  have hc : Tendsto (fun n => joint_compact_law (P n)) atTop (𝓝 (joint_compact_law Q)) := by
    apply square_mixed_moments_tendsto
    intro j k
    simp_rw [joint_compact_law_moment]
    exact h j k
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  have he : joint_compact_exp ⁻¹' closure (joint_compact_exp '' A) = A := by
    rw [← joint_compact_exp_isEmbedding.closure_eq_preimage_closure_image,hA.closure_eq]
  have hmap (p : ProbabilityMeasure (ℕ × ℝ≥0)) :
      (joint_compact_law p:Measure Square) (closure (joint_compact_exp '' A)) =
        (p:Measure (ℕ × ℝ≥0)) A := by
    change (p:Measure (ℕ × ℝ≥0)).map joint_compact_exp _ = _
    rw [Measure.map_apply joint_compact_exp_isEmbedding.continuous.measurable isClosed_closure.measurableSet,he]
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hc
    (isClosed_closure (s := joint_compact_exp '' A))
  simp_rw [hmap] at hh
  exact hh

section FiniteForest

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- One root contributes one survivor iff its actual generation is
nonempty, and contributes its actual population divided by the external n. -/
noncomputable def root_count_size (X : Label → Ω → ℕ) (m n : ℕ) (ω : Ω) : ℕ × ℝ≥0 :=
  let z := generation_size m (fun v => X v ω)
  (if z=0 then 0 else 1,(z:ℝ≥0)/n)

theorem measurable_root_count_size (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (m n : ℕ) : Measurable (root_count_size X m n) := by
  exact (measurable_of_countable (fun z : ℕ => (if z=0 then 0 else 1,(z:ℝ≥0)/n))).comp
    ((measurable_generation_size m).comp (measurable_pi_lambda _ hm))

/-- The actual count of surviving roots and normalized total population
of the independent labeled roots on their finite product space. -/
noncomputable def forest_count_size (X : Label → Ω → ℕ) (k m n : ℕ)
    (ω : Fin k → Ω) : ℕ × ℝ≥0 :=
  (∑ i,(root_count_size X m n (ω i)).1,∑ i,(root_count_size X m n (ω i)).2)

theorem measurable_forest_count_size (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (k m n : ℕ) : Measurable (forest_count_size X k m n) := by
  have h := measurable_root_count_size X hm m n
  exact (Finset.measurable_sum _ fun i _ => measurable_fst.comp
    (h.comp (measurable_pi_apply i))).prodMk
      (Finset.measurable_sum _ fun i _ => measurable_snd.comp (h.comp (measurable_pi_apply i)))

noncomputable def critical_joint_forest_law
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (k m n : ℕ) :
    ProbabilityMeasure (ℕ × ℝ≥0) :=
  ⟨(Measure.pi (fun _ : Fin k => μ)).map (forest_count_size X k m n),
    Measure.isProbabilityMeasure_map (measurable_forest_count_size X hm k m n).aemeasurable⟩

/-- Finite product mixed-transform identity, obtained from independent
original labels rather than postulating independence of count and size. -/
theorem critical_joint_forest_laplace
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (k m n p : ℕ) (q : ℝ≥0) :
    (∫ z,joint_laplace_test p q z ∂(critical_joint_forest_law μ X hm k m n:Measure (ℕ × ℝ≥0))) =
      (∫ ω,joint_laplace_test p q (root_count_size X m n ω) ∂μ)^k := by
  change ∫ z,joint_laplace_test p q z ∂(Measure.pi (fun _ : Fin k => μ)).map
    (forest_count_size X k m n) = _
  rw [integral_map (measurable_forest_count_size X hm k m n).aemeasurable
    (continuous_joint_laplace_test p q).aestronglyMeasurable]
  have he (ω : Fin k → Ω) :
      joint_laplace_test p q (forest_count_size X k m n ω) =
        ∏ i,joint_laplace_test p q (root_count_size X m n (ω i)) := by
    unfold joint_laplace_test nn_laplace_test forest_count_size
    simp only [Nat.cast_sum,NNReal.coe_sum,Finset.mul_sum,Real.exp_sum,Finset.prod_mul_distrib]
  simp_rw [he]
  simpa using integral_fintype_prod_eq_pow (ι := Fin k) (μ := μ) (fun ω => joint_laplace_test p q (root_count_size X m n ω))

/-- Single-root mixed transform from the actual conditional-on-survival
PGF decomposition, accounting for the fact that zero count and zero
size coincide. -/
theorem root_count_size_laplace_identity (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (m n p : ℕ) (q : ℝ≥0)
    (hp : 0 < branching_survival_probability μ X m) :
    (∫ ω,joint_laplace_test p q (root_count_size X m n ω) ∂μ) =
      1+branching_survival_probability μ X m *
        (Real.exp (-(p:ℝ))*(∫ ω, Real.exp (-(q:ℝ)*(generation_size m (fun v => X v ω):ℝ)/n)
            ∂generation_survival_measure μ X m)-1) := by
  let s := Real.exp (-(q:ℝ)/n)
  let c := Real.exp (-(p:ℝ))
  let A := branching_empty_event X m
  let f := fun ω : Ω => s ^ generation_size m (fun v => X v ω)
  have hA := measurableSet_branching_empty_event X hm m
  have hfi : Integrable f μ := by
    have hme : Measurable f := (measurable_of_countable fun j : ℕ => s^j).comp
      ((measurable_generation_size m).comp (measurable_pi_lambda _ hm))
    apply Integrable.of_bound hme.aestronglyMeasurable 1
    filter_upwards [] with ω
    dsimp [f]
    have hs : 0 ≤ s := (Real.exp_pos _).le
    rw [abs_of_nonneg (pow_nonneg hs _)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.2) (Nat.cast_nonneg _)))
  have he : (fun ω => joint_laplace_test p q (root_count_size X m n ω)) =
      fun ω => c*f ω+(1-c)*A.indicator 1 ω := by
    funext ω
    by_cases hz : generation_size m (fun v => X v ω) = 0
    · have hz' : ω ∈ A := hz
      simp [joint_laplace_test,nn_laplace_test,root_count_size,hz,Set.indicator_of_mem hz',f,c]
    · have hz' : ω ∉ A := hz
      rw [Set.indicator_of_notMem hz']
      unfold joint_laplace_test nn_laplace_test root_count_size
      simp only [if_neg hz,Nat.cast_one,mul_one,NNReal.coe_div,NNReal.coe_natCast,
        mul_zero,add_zero]
      dsimp [f,s,c]
      rw [← Real.exp_nat_mul]
      congr 2
      ring
  have hAi : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hA
  rw [he,integral_add (hfi.const_mul c) (hAi.const_mul (1-c)),
    integral_const_mul,integral_const_mul]
  have hAi' : (∫ ω,A.indicator (1:Ω → ℝ) ω ∂μ) = μ.real A := integral_indicator_one hA
  rw [hAi']
  have hu := branching_survival_probability_eq μ X hm m
  change c * generation_pgf μ X m s + (1-c)*μ.real A = _
  rw [external_generation_pgf_identity μ X hm m n hp q]
  dsimp [A,c] at hu ⊢
  rw [show μ.real (branching_empty_event X m) = 1-branching_survival_probability μ X m by linarith [hu]]
  ring

end FiniteForest

/-- Genuine Poisson count and the sum of that many independent jumps,
both on their joint product probability space. -/
def joint_random_sum (z : ℕ × (ℕ → ℝ≥0)) : ℕ × ℝ≥0 :=
  (z.1,nonnegative_random_sum z)

theorem measurable_joint_random_sum : Measurable joint_random_sum :=
  measurable_fst.prodMk measurable_nonnegative_random_sum

noncomputable def compound_joint_law (rho : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure (ℕ × ℝ≥0) :=
  ⟨((poissonMeasure rho).prod (infinitePi (fun _ : ℕ => nn_exponential r))).map joint_random_sum,
    by
      letI := nn_exponential_probability r hr
      exact Measure.isProbabilityMeasure_map measurable_joint_random_sum.aemeasurable⟩

/-- Independence of the Poisson count from the complete exponential
stream, on the actual joint product space. -/
theorem compound_count_stream_independent (rho : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    IndepFun (Prod.fst : ℕ × (ℕ → ℝ≥0) → ℕ) Prod.snd
      ((poissonMeasure rho).prod (infinitePi (fun _ : ℕ => nn_exponential r))) := by
  letI := nn_exponential_probability r hr
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- The individual jumps are genuinely independent and identically
distributed on the Poisson-count × complete-jump-stream space. -/
theorem compound_stream_iid (rho : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    let P := (poissonMeasure rho).prod (infinitePi (fun _ : ℕ => nn_exponential r))
    iIndepFun (fun i : ℕ => fun z : ℕ × (ℕ → ℝ≥0) => z.2 i) P ∧
      ∀ i : ℕ, P.map (fun z : ℕ × (ℕ → ℝ≥0) => z.2 i) = nn_exponential r := by
  letI := nn_exponential_probability r hr
  let Q := infinitePi (fun _ : ℕ => nn_exponential r)
  let P := (poissonMeasure rho).prod Q
  change iIndepFun (fun i : ℕ => fun z : ℕ × (ℕ → ℝ≥0) => z.2 i) P ∧
    ∀ i : ℕ, P.map (fun z : ℕ × (ℕ → ℝ≥0) => z.2 i) = nn_exponential r
  have hQ : P.map Prod.snd = Q := by simp [P]
  have hM (i : ℕ) : P.map (fun z : ℕ × (ℕ → ℝ≥0) => z.2 i) = nn_exponential r := by
    change P.map ((fun y : ℕ → ℝ≥0 => y i) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd,hQ]
    exact infinitePi_map_eval _ _
  refine ⟨?_,hM⟩
  have hm (i : ℕ) : Measurable (fun z : ℕ × (ℕ → ℝ≥0) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr
  simp_rw [hM]
  exact hQ

/-- The real mean of the genuine nonnegative exponential jump is the
inverse rate. The pushforward does not truncate positive mass. -/
theorem nn_exponential_real_mean (r : ℝ) (hr : 0 < r) :
    ∫ y : ℝ≥0, (y:ℝ) ∂nn_exponential r = r⁻¹ := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [nn_exponential,integral_map measurable_real_toNNReal.aemeasurable
    NNReal.continuous_coe.aestronglyMeasurable]
  have hz : (expMeasure r).real (Iic 0) = 0 := by rw [← cdf_eq_real,cdf_expMeasure_eq hr]; simp
  have h0 := ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  have hpositive : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx => le_of_lt (lt_of_not_ge hx)) h0
  calc
    _ = ∫ x : ℝ, x ∂expMeasure r := by
      apply integral_congr_ae
      filter_upwards [hpositive] with x hx
      exact Real.coe_toNNReal _ hx
    _ = _ := exponential_law_mean r hr

theorem compound_joint_count_marginal (rho : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    (compound_joint_law rho r hr:Measure (ℕ × ℝ≥0)).map Prod.fst =
      poissonMeasure rho := by
  letI := nn_exponential_probability r hr
  change (((poissonMeasure rho).prod (infinitePi (fun _ : ℕ => nn_exponential r))).map
      joint_random_sum).map Prod.fst = _
  rw [Measure.map_map measurable_fst measurable_joint_random_sum]
  change ((poissonMeasure rho).prod (infinitePi (fun _ : ℕ => nn_exponential r))).map Prod.fst = _
  simp

theorem compound_joint_size_marginal (rho : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    (compound_joint_law rho r hr:Measure (ℕ × ℝ≥0)).map Prod.snd =
      compound_exponential_law rho r := by
  change (((poissonMeasure rho).prod (infinitePi (fun _ : ℕ => nn_exponential r))).map
    joint_random_sum).map Prod.snd = _
  rw [Measure.map_map measurable_snd measurable_joint_random_sum]
  exact (compound_exponential_law_eq_independent_random_sum rho r hr).symm

/-- The zero-parameter Poisson count is almost surely zero. -/
theorem poisson_measure_zero_parameter : poissonMeasure 0 = Measure.dirac (0:ℕ) := by
  have h : poissonPMF 0 = PMF.pure (0:ℕ) := by
    ext j
    rw [← poissonPMFReal_ofReal_eq_poissonPMF,poissonPMFReal,PMF.pure_apply]
    by_cases hj : j=0
    · subst j
      simp
    · simp [hj]
  rw [poissonMeasure,h,PMF.toMeasure_pure]

/-- The joint limit for zero Poisson parameter really is the point mass
at (0,0), including the empty random sum. -/
theorem compound_joint_zero_parameter (r : ℝ) (hr : 0 < r) :
    (compound_joint_law 0 r hr:Measure (ℕ × ℝ≥0)) = Measure.dirac (0,0) := by
  let Q := infinitePi (fun _ : ℕ => nn_exponential r)
  letI := nn_exponential_probability r hr
  change ((poissonMeasure 0).prod Q).map joint_random_sum = _
  rw [poisson_measure_zero_parameter,Measure.dirac_prod,
    Measure.map_map measurable_joint_random_sum measurable_prodMk_left]
  have he : joint_random_sum ∘ Prod.mk (0:ℕ) = fun _ : ℕ → ℝ≥0 => ((0:ℕ),(0:ℝ≥0)) := by
    funext y
    simp [joint_random_sum,nonnegative_random_sum]
  rw [he]
  ext A hA
  rw [Measure.map_apply measurable_const hA,Measure.dirac_apply' _ hA]
  by_cases h : ((0:ℕ),(0:ℝ≥0)) ∈ A
  · simp [h,Set.preimage_const_of_mem]
  · simp [h,Set.preimage_const_of_notMem]

/-- Fixed prefix of the actual infinite IID exponential stream. The
standard finite restriction theorem and finite-product integration
give the precise power, derived from the real product probability. -/
theorem infinite_exponential_prefix_laplace (r : ℝ) (hr : 0 < r) (n : ℕ) (q : ℝ≥0) :
    (∫ y : ℕ → ℝ≥0, nn_laplace_test q (∑ i ∈ Finset.range n,y i)
      ∂infinitePi (fun _ : ℕ => nn_exponential r)) = (r/(r+(q:ℝ)))^n := by
  let P := nn_exponential r
  letI := nn_exponential_probability r hr
  let G := fun y : (↑(Finset.range n)) → ℝ≥0 => nn_laplace_test q (∑ i,y i)
  have hG : Measurable G := (continuous_nn_laplace_test q).measurable.comp
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have h := integral_restrict_infinitePi (fun _ : ℕ => P) (s := Finset.range n) hG.aestronglyMeasurable
  have he (y : ℕ → ℝ≥0) : G ((Finset.range n).restrict y) =
      nn_laplace_test q (∑ i ∈ Finset.range n,y i) := by
    unfold G
    congr 1
    exact Finset.sum_coe_sort _ y
  simp_rw [he] at h
  change ∫ y : ℕ → ℝ≥0, nn_laplace_test q (∑ i ∈ Finset.range n,y i)
      ∂infinitePi (fun _ : ℕ => P) = _
  rw [h]
  have he2 (y : (↑(Finset.range n)) → ℝ≥0) : G y = ∏ i,nn_laplace_test q (y i) := by
    unfold G nn_laplace_test
    rw [NNReal.coe_sum,Finset.mul_sum,Real.exp_sum]
  simp_rw [he2]
  rw [integral_fintype_prod_eq_pow (μ := P),Fintype.card_coe,Finset.card_range,
    nn_exponential_real_laplace r hr]

/-- Exact joint Laplace transform of the actual compound independent
Poisson/exponential count-and-size law. -/
theorem compound_joint_laplace (rho : ℝ≥0) (r : ℝ) (hr : 0 < r)
    (p : ℕ) (q : ℝ≥0) :
    ∫ z,joint_laplace_test p q z ∂(compound_joint_law rho r hr:Measure (ℕ × ℝ≥0)) =
      Real.exp ((rho:ℝ)*(Real.exp (-(p:ℝ))*(r/(r+(q:ℝ)))-1)) := by
  let P := poissonMeasure rho
  letI := nn_exponential_probability r hr
  let Q := infinitePi (fun _ : ℕ => nn_exponential r)
  let f := joint_laplace_test p q ∘ joint_random_sum
  have hf : Integrable f (P.prod Q) :=
    Integrable.of_bound ((continuous_joint_laplace_test p q).measurable.comp
      measurable_joint_random_sum).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        change ‖joint_laplace_test p q (joint_random_sum z)‖ ≤ 1
        rw [Real.norm_of_nonneg (joint_laplace_test_nonneg _ _ _)]
        exact joint_laplace_test_le_one _ _ _)
  change ∫ z,joint_laplace_test p q z ∂(P.prod Q).map joint_random_sum = _
  rw [integral_map measurable_joint_random_sum.aemeasurable
    (continuous_joint_laplace_test p q).aestronglyMeasurable]
  change (∫ z,f z ∂P.prod Q) = _
  rw [integral_prod _ hf,integral_countable hf.integral_prod_left]
  have he (j : ℕ) : (∫ y : ℕ → ℝ≥0, f (j,y) ∂Q) =
      (Real.exp (-(p:ℝ))*(r/(r+(q:ℝ))))^j := by
    change ∫ y : ℕ → ℝ≥0, Real.exp (-(p:ℝ)*(j:ℝ)) *
      nn_laplace_test q (∑ i ∈ Finset.range j,y i) ∂Q = _
    rw [integral_const_mul,infinite_exponential_prefix_laplace r hr,mul_pow,← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [he,smul_eq_mul]
  have hP j : P.real {j} = (poissonPMF rho j).toReal := by
    rw [Measure.real,show P= (poissonPMF rho).toMeasure from rfl,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp_rw [hP]
  exact poisson_real_pgf rho _

section CriticalJoint

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν = 1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) ν)
include hm hi hlaw hmean hvar
local notation "a" => (ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν/2)

/-- Mixed Laplace limit of the actual finite forest at positive moving
time and nonnegative moving starting scale. The transform contains
both count and size, so this is not just marginal convergence. -/
theorem critical_joint_forest_laplace_limit (k m : ℕ → ℕ) {x t : ℝ≥0}
    (ht : 0 < t)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (x:ℝ)))
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (t:ℝ))) (p : ℕ) (q : ℝ≥0) :
    Tendsto (fun n => ∫ z,joint_laplace_test p q z
      ∂(critical_joint_forest_law μ X hm (k n) (m n) n:Measure (ℕ × ℝ≥0))) atTop
      (𝓝 (Real.exp ((x:ℝ)/(a*(t:ℝ)) *
        (Real.exp (-(p:ℝ))*(1/(1+a*(t:ℝ)*(q:ℝ)))-1)))) := by
  have ha : 0 < a := div_pos hvar (by norm_num)
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hs := moving_generation_survival_limit μ ν X hm hi hlaw hmean hvar m htR hmt
  have hc := moving_generation_conditional_laplace_limit μ ν X hm hi hlaw hmean hvar m htR hmt q
  let u := fun n => branching_survival_probability μ X (m n)
  let C := fun n => ∫ ω, Real.exp (-(q:ℝ)*(generation_size (m n) (fun v => X v ω):ℝ)/n)
        ∂generation_survival_measure μ X (m n)
  let c := Real.exp (-(p:ℝ))
  let g := fun n => u n*(c*C n-1)
  let z := c*(1/(1+a*(t:ℝ)*(q:ℝ)))-1
  have hg : Tendsto (fun n : ℕ => (n:ℝ)*g n) atTop (𝓝 ((1/(a*(t:ℝ)))*z)) := by
    have h := hs.mul ((hc.const_mul c).sub_const 1)
    unfold g u C z
    simpa only [mul_assoc] using h
  have hpos : ∀ᶠ n in atTop, 0 < 1+g n := by
    have hmtA : Tendsto m atTop atTop := by
      apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos htR hmt
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
      have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp
    have hu := (branching_critical_survival_controls μ ν X hm hi hlaw hmean
      (positive_count_variance_second_moment_finite ν hvar) hvar).2.2.comp hmtA
    have hgz : Tendsto g atTop (𝓝 0) := by
      simpa only [g,u,C,Function.comp_def,zero_mul] using hu.mul ((hc.const_mul c).sub_const 1)
    filter_upwards [hgz.eventually_const_lt (by norm_num : (-1:ℝ) < 0)] with n hn
    linarith
  have h := many_ancestor_power_limit k g (x:ℝ) _ hk hg hpos
  have he : (x:ℝ)*((1/(a*(t:ℝ)))*z) = (x:ℝ)/(a*(t:ℝ))*z := by ring
  rw [he] at h
  refine h.congr ?_
  intro n
  have hp := ((branching_critical_survival_controls μ ν X hm hi hlaw hmean
    (positive_count_variance_second_moment_finite ν hvar) hvar).1 (m n)).1
  rw [critical_joint_forest_laplace μ X hm,root_count_size_laplace_identity μ X hm _ _ _ _ hp]

omit hm hi hlaw hmean [IsProbabilityMeasure ν] in
/-- The actual limiting joint law at time t>0: Poisson count with
parameter x/(at) and independent exponential jumps of rate 1/(at). -/
noncomputable def critical_joint_limit_law (x t : ℝ≥0) (ht : 0 < t) :
    ProbabilityMeasure (ℕ × ℝ≥0) :=
  compound_joint_law (x/(⟨a,(div_pos hvar (by norm_num)).le⟩*t))
    (a*(t:ℝ))⁻¹ (inv_pos.mpr (mul_pos (div_pos hvar (by norm_num)) (by exact_mod_cast ht)))

omit hm hi hlaw hmean [IsProbabilityMeasure ν] in
theorem critical_joint_limit_laplace (x t : ℝ≥0) (ht : 0 < t) (p : ℕ) (q : ℝ≥0) :
    ∫ z,joint_laplace_test p q z ∂(critical_joint_limit_law ν hvar x t ht:Measure (ℕ × ℝ≥0)) =
      Real.exp ((x:ℝ)/(a*(t:ℝ))*(Real.exp (-(p:ℝ))*(1/(1+a*(t:ℝ)*(q:ℝ)))-1)) := by
  have ha : 0 < a := div_pos hvar (by norm_num)
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold critical_joint_limit_law
  rw [compound_joint_laplace]
  push_cast
  have he : (a*(t:ℝ))⁻¹ / ((a*(t:ℝ))⁻¹+(q:ℝ)) = 1/(1+a*(t:ℝ)*(q:ℝ)) := by
    have hden : 0 < (a*(t:ℝ))⁻¹+(q:ℝ) :=
      add_pos_of_pos_of_nonneg (inv_pos.mpr (mul_pos ha htR)) q.2
    have hden' : 0 < 1+a*(t:ℝ)*(q:ℝ) := by positivity
    field_simp [hden.ne',hden'.ne',ha.ne',htR.ne']
  rw [he]

omit hm hi hlaw hmean [IsProbabilityMeasure ν] in
theorem critical_joint_limit_zero_start (t : ℝ≥0) (ht : 0 < t) :
    (critical_joint_limit_law ν hvar 0 t ht:Measure (ℕ × ℝ≥0)) =
      Measure.dirac (0,0) := by
  unfold critical_joint_limit_law
  simpa using compound_joint_zero_parameter (a*(t:ℝ))⁻¹
    (inv_pos.mpr (mul_pos (div_pos hvar (by norm_num)) (by exact_mod_cast ht)))

/-- The complete joint weak limit on the original ℕ × ℝ≥0 space:
surviving-root count and scaled total population converge together to
a genuine Poisson count and its independent exponential random sum.
This includes x=0. -/
theorem critical_joint_forest_weak_limit (k m : ℕ → ℕ) {x t : ℝ≥0}
    (ht : 0 < t)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (x:ℝ)))
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n => critical_joint_forest_law μ X hm (k n) (m n) n) atTop
      (𝓝 (critical_joint_limit_law ν hvar x t ht)) := by
  apply joint_probability_tendsto_of_laplace
  intro p q
  rw [critical_joint_limit_laplace]
  exact critical_joint_forest_laplace_limit μ ν X hm hi hlaw hmean hvar k m ht hk hmt p (q:ℝ≥0)

omit hi hlaw hmean hvar [IsProbabilityMeasure ν] in
/-- The original finite survivor count is exactly the first marginal of
the actual joint law. Its definition is a sum of actual nonempty-root
indicators, independent of any approximation. -/
theorem critical_joint_forest_count_marginal
    (k m n : ℕ) :
    (critical_joint_forest_law μ X hm k m n:Measure (ℕ × ℝ≥0)).map Prod.fst =
      (Measure.pi (fun _ : Fin k => μ)).map
        (fun ω : Fin k → Ω => ∑ i, if generation_size m (fun v => X v (ω i))=0
          then 0 else 1) := by
  change ((Measure.pi (fun _ : Fin k => μ)).map (forest_count_size X k m n)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (measurable_forest_count_size X hm k m n)]
  rfl

omit hi hlaw hmean hvar [IsProbabilityMeasure ν] in
theorem critical_joint_forest_size_marginal (k m n : ℕ) :
    (critical_joint_forest_law μ X hm k m n:Measure (ℕ × ℝ≥0)).map Prod.snd =
      (external_scale_forest_law μ X hm k m n:Measure ℝ≥0) := by
  change ((Measure.pi (fun _ : Fin k => μ)).map (forest_count_size X k m n)).map Prod.snd = _
  rw [Measure.map_map measurable_snd (measurable_forest_count_size X hm k m n),
    external_scale_forest_law_eq_label_product μ X hm]
  rfl

omit hm hi hlaw hmean [IsProbabilityMeasure ν] in
theorem critical_joint_limit_size_marginal (x t : ℝ≥0) (ht : 0 < t) :
    (critical_joint_limit_law ν hvar x t ht:Measure (ℕ × ℝ≥0)).map Prod.snd =
      (critical_forest_limit_law ν hvar x t:Measure ℝ≥0) := by
  unfold critical_joint_limit_law
  rw [compound_joint_size_marginal]
  change _ = branching_transition ⟨a,(div_pos hvar (by norm_num)).le⟩ t x
  rw [branching_transition,if_neg ht.ne']
  rfl

/-- Survivor-count marginal converges weakly to the actual Poisson
measure of parameter x/(at): the first assertion of theorem 6.1. -/
theorem critical_forest_survivor_count_weak_limit (k m : ℕ → ℕ) {x t : ℝ≥0}
    (ht : 0 < t)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (x:ℝ)))
    (hmt : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 (t:ℝ))) :
    Tendsto (fun n => (critical_joint_forest_law μ X hm (k n) (m n) n).map
        (measurable_fst (α := ℕ) (β := ℝ≥0)).aemeasurable) atTop
      (𝓝 (⟨poissonMeasure (x/(⟨a,(div_pos hvar (by norm_num)).le⟩*t)),
            inferInstance⟩ : ProbabilityMeasure ℕ)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (critical_joint_forest_weak_limit μ ν X hm hi hlaw hmean hvar k m ht hk hmt) continuous_fst
  have he : (critical_joint_limit_law ν hvar x t ht).map
      (measurable_fst (α := ℕ) (β := ℝ≥0)).aemeasurable =
      (⟨poissonMeasure (x/(⟨a,(div_pos hvar (by norm_num)).le⟩*t)),inferInstance⟩ : ProbabilityMeasure ℕ) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact compound_joint_count_marginal _ _ _
  rw [he] at h
  exact h

end CriticalJoint
end MathLibrary.Probability.BranchingProcesses
