import MathLibrary.Probability.BranchingProcesses.MultitypePerronMartingale
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Group.InfiniteSum

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology MeasureTheory RealInnerProductSpace

namespace MathLibrary.Probability.BranchingProcesses

private theorem real_L2_inner_eq_integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x y : Lp ℝ 2 P) :
    inner ℝ x y=∫ ω,x ω*y ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by change y ω*x ω=x ω*y ω; ring

private theorem real_L2_norm_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x : Lp ℝ 2 P) :
    ‖x‖^2=∫ ω,(x ω)^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,real_L2_inner_eq_integral_mul]
  simp [pow_two]

/-- The actual normalized population as an element of the real Hilbert
space L² on the branching probability space. -/
noncomputable def typed_perron_L2 {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) : Lp ℝ 2 (typed_round_process_measure ν) :=
  (typed_perron_martingale_weight_memLp ν hfin v ρ heig z n).toLp
    (typed_perron_martingale_weight v ρ z n)

theorem typed_perron_L2_ae_eq {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) :
    typed_perron_L2 ν hfin v ρ heig z n =ᵐ[typed_round_process_measure ν]
      typed_perron_martingale_weight v ρ z n :=
  (typed_perron_martingale_weight_memLp ν hfin v ρ heig z n).coeFn_toLp

theorem typed_perron_L2_dist_sq {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (m n : ℕ) :
    ‖typed_perron_L2 ν hfin v ρ heig z m-typed_perron_L2 ν hfin v ρ heig z n‖^2=
      ∫ ω,(typed_perron_martingale_weight v ρ z m ω-
        typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν := by
  rw [real_L2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (typed_perron_L2 ν hfin v ρ heig z m)
      (typed_perron_L2 ν hfin v ρ heig z n),
    typed_perron_L2_ae_eq ν hfin v ρ heig z m,typed_perron_L2_ae_eq ν hfin v ρ heig z n]
    with ω hsub hm hn
  rw [hsub,Pi.sub_apply,hm,hn]

private theorem summable_norm_of_geometric_sq_bound {E : Type*} [NormedAddCommGroup E]
    (D : ℕ → E) {C ρ : ℝ} (hC : 0≤C) (hρ : 1<ρ)
    (h : ∀ n,‖D n‖^2≤C/ρ^n) :
    Summable (fun n => ‖D n‖) := by
  have hp : 0<ρ := zero_lt_one.trans hρ
  let q := Real.sqrt ρ⁻¹
  let b := Real.sqrt C
  have hq0 : 0≤q := Real.sqrt_nonneg _
  have hq1 : q<1 := by
    have hr : ρ⁻¹<1 := inv_lt_one_of_one_lt₀ hρ
    calc
      q < Real.sqrt (1:ℝ) := Real.sqrt_lt_sqrt (inv_nonneg.mpr hp.le) hr
      _ = 1 := Real.sqrt_one
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have hbound (n : ℕ) : ‖D n‖≤b*q^n := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb0 (pow_nonneg hq0 _))).mp
    rw [mul_pow,show b^2=C from Real.sq_sqrt hC,← pow_mul,Nat.mul_comm n 2,pow_mul,
      show q^2=ρ⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hp.le),inv_pow,← div_eq_mul_inv]
    exact h n
  have hgeo := (summable_geometric_of_lt_one hq0 hq1).mul_left b
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hgeo

/-- Geometric second-moment control of the actual martingale increments
gives summability of their L² norms, hence a genuine L² limit. -/
theorem typed_perron_L2_increment_norm_summable {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    Summable (fun n => ‖typed_perron_L2 ν hfin v ρ heig z (n+1)-
      typed_perron_L2 ν hfin v ρ heig z n‖) := by
  obtain ⟨C,hC,hbound⟩ := typed_perron_martingale_increment_geometric_bound ν hfin v hv ρ hρ heig z
  have hp : 0<ρ := zero_lt_one.trans hρ
  let C' := C*typed_perron_weight v z/ρ^2
  have hC' : 0≤C' := div_nonneg
    (mul_nonneg hC (typed_perron_weight_nonneg v (fun i => (hv i).le) z)) (sq_nonneg _)
  apply summable_norm_of_geometric_sq_bound _ hC' hρ
  intro n
  rw [typed_perron_L2_dist_sq]
  calc
    _ ≤ C*typed_perron_weight v z/ρ^(n+2) := hbound n
    _ = C'/ρ^n := by
      dsimp [C']
      rw [pow_add]
      field_simp [hp.ne']

/-- Construct the growth limit as the initial L² variable plus the
convergent series of its actual L² increments. -/
noncomputable def typed_perron_L2_limit {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) : Lp ℝ 2 (typed_round_process_measure ν) :=
  typed_perron_L2 ν hfin v ρ heig z 0+
    ∑' n : ℕ,(typed_perron_L2 ν hfin v ρ heig z (n+1)-typed_perron_L2 ν hfin v ρ heig z n)

private theorem sum_range_increment {E : Type*} [AddCommGroup E] (X : ℕ → E) (n : ℕ) :
    (∑ i ∈ Finset.range n,(X (i+1)-X i))=X n-X 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; abel

theorem typed_perron_L2_tendsto {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    Tendsto (typed_perron_L2 ν hfin v ρ heig z) atTop
      (𝓝 (typed_perron_L2_limit ν hfin v ρ heig z)) := by
  let X := typed_perron_L2 ν hfin v ρ heig z
  let D := fun n => X (n+1)-X n
  have hsN := typed_perron_L2_increment_norm_summable ν hfin v hv ρ hρ heig z
  have hs : Summable D := hsN.of_norm_bounded (fun _ => le_rfl)
  have hlim := (hs.hasSum.tendsto_sum_nat).const_add (X 0)
  change Tendsto X atTop (𝓝 (X 0+∑' n,D n))
  apply hlim.congr
  intro n
  change X 0+∑ i ∈ Finset.range n,(X (i+1)-X i)=X n
  rw [sum_range_increment]
  abel

/-- The L² limit is also the almost-sure limit of the original actual
normalized population, not merely an a.e.-class limiting surrogate. The
nonnegative martingale has uniformly bounded L¹ norm, so the standard
a.e. martingale convergence theorem gives a full-sequence limit; a
subsequence of L² convergence identifies that limit. -/
theorem typed_perron_L2_ae_tendsto {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,
      Tendsto (fun n => typed_perron_martingale_weight v ρ z n ω) atTop
        (𝓝 (typed_perron_L2_limit ν hfin v ρ heig z ω)) := by
  let P := typed_round_process_measure ν
  let W := typed_perron_martingale_weight v ρ z
  let X := typed_perron_L2 ν hfin v ρ heig z
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  have hpos : 0<ρ := zero_lt_one.trans hρ
  have hM := typed_perron_martingale_weight_is_martingale ν hfin v (fun i => (hv i).le) ρ hpos heig z
  have hs := typed_perron_L2_tendsto ν hfin v hv ρ hρ heig z
  have hW0 (n : ℕ) (ω : TypedRoundSpace d) : 0≤W n ω :=
    div_nonneg (typed_perron_weight_nonneg v (fun i => (hv i).le) _) (pow_nonneg hpos.le _)
  have hB (n : ℕ) : eLpNorm (W n) 1 P≤Real.toNNReal (typed_perron_weight v z) := by
    rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hM.integrable n)]
    have he : (fun ω => ‖W n ω‖)=W n := funext fun ω => Real.norm_of_nonneg (hW0 n ω)
    rw [he,typed_perron_martingale_weight_mean ν hfin v (fun i => (hv i).le) ρ hpos heig z]
    rfl
  have hA := hM.submartingale.exists_ae_tendsto_of_bdd hB
  obtain ⟨u,hu,huAE⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have heq : ∀ᵐ ω ∂P,∀ n,X n ω=W n ω :=
    ae_all_iff.2 (fun n => typed_perron_L2_ae_eq ν hfin v ρ heig z n)
  filter_upwards [hA,huAE,heq] with ω hAω huω heω
  obtain ⟨c,hc⟩ := hAω
  have hcu := hc.comp hu.tendsto_atTop
  have hLu : Tendsto (fun n => W (u n) ω) atTop (𝓝 (L ω)) :=
    huω.congr (fun n => heω (u n))
  have hh := tendsto_nhds_unique hcu hLu
  rwa [hh] at hc

/-- The actual growth limit is nonnegative almost surely. -/
theorem typed_perron_L2_limit_nonneg {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    ∀ᵐ ω ∂typed_round_process_measure ν,0≤typed_perron_L2_limit ν hfin v ρ heig z ω := by
  filter_upwards [typed_perron_L2_ae_tendsto ν hfin v hv ρ hρ heig z] with ω hω
  exact ge_of_tendsto' hω (fun n => div_nonneg
    (typed_perron_weight_nonneg v (fun i => (hv i).le) _) (pow_nonneg (zero_lt_one.trans hρ).le _))



/-- Orthogonality of a martingale difference to any square-integrable
real observable measurable with respect to the past. Derived from the
actual conditional expectation pull-out identity. -/
theorem real_martingale_increment_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ inferInstance)
    (W : ℕ → Ω → ℝ) (hM : Martingale W F P) (hL : ∀ n,MemLp (W n) 2 P)
    (n : ℕ) (G : Ω → ℝ) (hG : StronglyMeasurable[F n] G) (hGL : MemLp G 2 P) :
    (∫ ω,G ω*(W (n+1) ω-W n ω) ∂P)=0 := by
  let D := W (n+1)-W n
  have hD : MemLp D 2 P := (hL (n+1)).sub (hL n)
  have hDi : Integrable D P := (hM.integrable (n+1)).sub (hM.integrable n)
  have hGi : Integrable (G*D) P := hGL.integrable_mul hD
  have he := hM.condExp_ae_eq (Nat.le_succ n)
  have hself : P[W n | F n]=W n :=
    condExp_of_stronglyMeasurable (F.le n) (hM.stronglyMeasurable n) (hM.integrable n)
  have hzero : P[D | F n]=ᵐ[P] 0 := by
    have h := condExp_sub (hM.integrable (n+1)) (hM.integrable n) (F n)
    rw [hself] at h
    filter_upwards [h,he] with ω hω eω
    change P[D | F n] ω=0
    rw [hω,Pi.sub_apply,eω,sub_self]
  have hprod := condExp_mul_of_stronglyMeasurable_left hG hGi hDi
  have hz : P[G*D | F n]=ᵐ[P] 0 := by
    filter_upwards [hprod,hzero] with ω hω hzω
    rw [hω,Pi.mul_apply,hzω]
    simp
  have hi := integral_congr_ae hz
  rw [integral_condExp (F.le n)] at hi
  simpa only [Pi.zero_apply,integral_zero,D,Pi.mul_apply,Pi.sub_apply] using hi

/-- In the actual branching L² process, every difference to an earlier
generation is orthogonal to the next martingale increment. -/
theorem typed_perron_L2_past_orthogonal {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d)
    (k n : ℕ) (hkn : k≤n) :
    inner ℝ (typed_perron_L2 ν hfin v ρ heig z n-typed_perron_L2 ν hfin v ρ heig z k)
      (typed_perron_L2 ν hfin v ρ heig z (n+1)-typed_perron_L2 ν hfin v ρ heig z n)=0 := by
  let W := typed_perron_martingale_weight v ρ z
  let F := typed_round_filtration d
  let P := typed_round_process_measure ν
  let X := typed_perron_L2 ν hfin v ρ heig z
  have hM := typed_perron_martingale_weight_is_martingale ν hfin v (fun i => (hv i).le)
    ρ (zero_lt_one.trans hρ) heig z
  have hL := typed_perron_martingale_weight_memLp ν hfin v ρ heig z
  have hG : StronglyMeasurable[F n] (W n-W k) :=
    (hM.stronglyMeasurable n).sub ((hM.stronglyMeasurable k).mono (F.mono hkn))
  have hzero := real_martingale_increment_orthogonal P F W hM hL n (W n-W k) hG
    ((hL n).sub (hL k))
  rw [real_L2_inner_eq_integral_mul]
  convert hzero using 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (X n) (X k),Lp.coeFn_sub (X (n+1)) (X n),
    typed_perron_L2_ae_eq ν hfin v ρ heig z n,typed_perron_L2_ae_eq ν hfin v ρ heig z k,
    typed_perron_L2_ae_eq ν hfin v ρ heig z (n+1)] with ω ha hb hn hk hs
  change (X n-X k) ω*(X (n+1)-X n) ω=(W n-W k) ω*(W (n+1) ω-W n ω)
  rw [ha,hb,Pi.sub_apply,Pi.sub_apply,hn,hk,hs]
  rfl

/-- Exact finite squared L² distance equals the sum of the squared
increment norms, by actual martingale orthogonality. -/
theorem typed_perron_L2_dist_sq_sum {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d)
    (k m : ℕ) :
    ‖typed_perron_L2 ν hfin v ρ heig z (k+m)-typed_perron_L2 ν hfin v ρ heig z k‖^2=
      ∑ i ∈ Finset.range m,‖typed_perron_L2 ν hfin v ρ heig z (k+i+1)-
        typed_perron_L2 ν hfin v ρ heig z (k+i)‖^2 := by
  let X := typed_perron_L2 ν hfin v ρ heig z
  change ‖X (k+m)-X k‖^2=∑ i ∈ Finset.range m,‖X (k+i+1)-X (k+i)‖^2
  induction m with
  | zero => simp
  | succ m ih =>
    have he : X (k+(m+1))-X k=(X (k+m)-X k)+(X (k+m+1)-X (k+m)) := by
      rw [← Nat.add_assoc]
      abel
    rw [he,norm_add_sq_real,typed_perron_L2_past_orthogonal ν hfin v hv ρ hρ heig z k (k+m) (Nat.le_add_right k m)]
    rw [Finset.sum_range_succ,ih]
    ring

/-- The mean of the true L² growth limit is the deterministic initial
Perron weight, by continuity of inner product with the constant one. -/
theorem typed_perron_L2_limit_mean {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    (∫ ω,typed_perron_L2_limit ν hfin v ρ heig z ω ∂typed_round_process_measure ν)=
      typed_perron_weight v z := by
  let P := typed_round_process_measure ν
  let X := typed_perron_L2 ν hfin v ρ heig z
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  let oneLp : Lp ℝ 2 P := (memLp_const (1:ℝ)).toLp (fun _ => 1)
  have h1 : oneLp=ᵐ[P] (fun _ => (1:ℝ)) := (memLp_const (1:ℝ)).coeFn_toLp
  have hi (f : Lp ℝ 2 P) : inner ℝ oneLp f=∫ ω,f ω ∂P := by
    rw [real_L2_inner_eq_integral_mul]
    exact integral_congr_ae (h1.mono fun ω hω => by
      change oneLp ω*f ω=f ω
      rw [hω]
      simp)
  have hlim := (tendsto_const_nhds (x:=oneLp)).inner (𝕜:=ℝ) (typed_perron_L2_tendsto ν hfin v hv ρ hρ heig z)
  have ht : Tendsto (fun n => ∫ ω,X n ω ∂P) atTop (𝓝 (∫ ω,L ω ∂P)) := by
    simpa only [hi] using hlim
  have hc (n : ℕ) : (∫ ω,X n ω ∂P)=typed_perron_weight v z := by
    rw [integral_congr_ae (typed_perron_L2_ae_eq ν hfin v ρ heig z n),
      typed_perron_martingale_weight_mean ν hfin v (fun i => (hv i).le) ρ (zero_lt_one.trans hρ) heig z]
  simp_rw [hc] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds



/-- The squared increments are summable as real second moments. -/
theorem typed_perron_increment_second_summable {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    Summable (fun n => ∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
      typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν) := by
  obtain ⟨C,hC,hb⟩ := typed_perron_martingale_increment_geometric_bound ν hfin v hv ρ hρ heig z
  have hp : 0<ρ := zero_lt_one.trans hρ
  have hgeo := (summable_geometric_of_lt_one (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hρ)).mul_left
    (C*typed_perron_weight v z/ρ^2)
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hgeo
  intro n
  calc
    _ ≤ C*typed_perron_weight v z/ρ^(n+2) := hb n
    _ = (C*typed_perron_weight v z/ρ^2)*ρ⁻¹^n := by
      rw [pow_add,inv_pow]
      field_simp [hp.ne']

/-- The limit variance is exactly the sum of all normalized increment
second moments. This uses actual L² orthogonality rather than a
hypothesized variance identity. -/
theorem typed_perron_L2_limit_variance_series {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    variance (typed_perron_L2_limit ν hfin v ρ heig z : TypedRoundSpace d → ℝ)
      (typed_round_process_measure ν)=
      ∑' n : ℕ,∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
        typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν := by
  let P := typed_round_process_measure ν
  let X := typed_perron_L2 ν hfin v ρ heig z
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  let D := fun n : ℕ => ∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
        typed_perron_martingale_weight v ρ z n ω)^2 ∂P
  have hvar : variance (L : TypedRoundSpace d → ℝ) P=‖L-X 0‖^2 := by
    rw [variance_eq_integral (Lp.aestronglyMeasurable L).aemeasurable,
      typed_perron_L2_limit_mean ν hfin v hv ρ hρ heig z,real_L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub L (X 0),typed_perron_L2_ae_eq ν hfin v ρ heig z 0]
      with ω hsub h0
    rw [hsub,Pi.sub_apply,h0]
    simp [typed_perron_martingale_weight,typed_round_population]
  have ht := ((typed_perron_L2_tendsto ν hfin v hv ρ hρ heig z).sub_const (X 0)).norm.pow 2
  have hsum (n : ℕ) : ‖X n-X 0‖^2=∑ i ∈ Finset.range n,D i := by
    have h := typed_perron_L2_dist_sq_sum ν hfin v hv ρ hρ heig z 0 n
    simp only [zero_add] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => typed_perron_L2_dist_sq ν hfin v ρ heig z (i+1) i
  have hs : Summable D := typed_perron_increment_second_summable ν hfin v hv ρ hρ heig z
  have ht' := ht.congr hsum
  rw [hvar]
  exact tendsto_nhds_unique ht' hs.hasSum.tendsto_sum_nat

/-- The scaled mean matrix M/ρ², whose powers enter the variance series. -/
noncomputable def typed_perron_scaled_matrix {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (ρ^2)⁻¹ • typed_mean_matrix ν

theorem typed_perron_scaled_matrix_pow {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (ρ : ℝ) (n : ℕ) :
    (typed_perron_scaled_matrix ν ρ)^n=((ρ^2)⁻¹)^n • (typed_mean_matrix ν)^n := by
  unfold typed_perron_scaled_matrix
  rw [smul_pow]

/-- Entrywise Perron bounds justify convergence of the scaled matrix
geometric series, without assuming its convergence or inverse existence. -/
theorem typed_perron_scaled_matrix_summable {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) :
    Summable (fun n : ℕ => (typed_perron_scaled_matrix ν ρ)^n) := by
  have hp : 0<ρ := zero_lt_one.trans hρ
  apply Pi.summable.mpr
  intro i
  apply Pi.summable.mpr
  intro j
  have hzero (n : ℕ) : 0≤(((typed_perron_scaled_matrix ν ρ)^n) i j) := by
    rw [typed_perron_scaled_matrix_pow]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _)
      (typed_mean_pow_perron_bound ν v ρ hv heig n i j).1
  have hbound (n : ℕ) :
      (((typed_perron_scaled_matrix ν ρ)^n) i j)≤ρ⁻¹^n*(v i/v j) := by
    rw [typed_perron_scaled_matrix_pow]
    change ((ρ^2)⁻¹)^n*(((typed_mean_matrix ν)^n) i j)≤_
    calc
      _ ≤ ((ρ^2)⁻¹)^n*(ρ^n*(v i/v j)) :=
        mul_le_mul_of_nonneg_left (typed_mean_pow_perron_bound ν v ρ hv heig n i j).2
          (pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _)
      _ = ρ⁻¹^n*(v i/v j) := by
        rw [← mul_assoc,← mul_pow]
        congr 2
        field_simp [hp.ne']
  exact Summable.of_nonneg_of_le hzero hbound
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hρ)).mul_right _)

/-- The sum of the convergent scaled matrix series is the actual matrix
inverse (I−M/ρ²)^−1. -/
theorem typed_perron_scaled_matrix_resolvent {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) :
    (∑' n : ℕ,(typed_perron_scaled_matrix ν ρ)^n)=(1-typed_perron_scaled_matrix ν ρ)⁻¹ := by
  let A := typed_perron_scaled_matrix ν ρ
  let S := ∑' n : ℕ,A^n
  have hs : Summable (fun n : ℕ => A^n) := typed_perron_scaled_matrix_summable ν v hv ρ hρ heig
  have hr : (1-A)*S=1 := hs.one_sub_mul_tsum_pow
  have hl : S*(1-A)=1 := hs.tsum_pow_mul_one_sub
  have hd : IsUnit (1-A).det := Matrix.isUnit_det_of_right_inverse hr
  change S=(1-A)⁻¹
  calc
    S = S*((1-A)*(1-A)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hd,mul_one]
    _ = (1-A)⁻¹ := by rw [← mul_assoc,hl,one_mul]



/-- The finite row/matrix/column contraction commutes with a convergent
series of matrices. Proved via the finite sums of genuinely summable
individual entries. -/
private theorem hasSum_matrix_contraction {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (hs : Summable A)
    (z c : Fin d → ℝ) :
    HasSum (fun n => (z ᵥ* A n) ⬝ᵥ c) ((z ᵥ* (∑' n,A n)) ⬝ᵥ c) := by
  have hs_i (i : Fin d) : Summable (fun n => A n i) := Pi.summable.mp hs i
  have hs_ij (i j : Fin d) : Summable (fun n => A n i j) := Pi.summable.mp (hs_i i) j
  have he (i j : Fin d) : (∑' n,A n i j)=(∑' n,A n) i j := by
    have h1 : (∑' n,A n) i=∑' n,A n i :=
      tsum_apply (X:=fun _ : Fin d => Fin d → ℝ) (x:=i) hs
    calc
      _ = (∑' n,A n i) j := (tsum_apply (x:=j) (hs_i i)).symm
      _ = _ := congrArg (fun f : Fin d → ℝ => f j) h1.symm
  have hterm (i j : Fin d) :
      HasSum (fun n => (z i*A n i j)*c j) ((z i*(∑' n,A n) i j)*c j) := by
    rw [← he]
    exact (((hs_ij i j).hasSum.mul_left (z i)).mul_right (c j))
  have hj (j : Fin d) :
      HasSum (fun n => ∑ i : Fin d,(z i*A n i j)*c j)
        (∑ i : Fin d,(z i*(∑' n,A n) i j)*c j) :=
    hasSum_sum (s:=Finset.univ) (fun i _ => hterm i j)
  have h := hasSum_sum (s:=Finset.univ) (fun j _ => hj j)
  simp only [Matrix.vecMul,dotProduct,Finset.sum_mul]
  exact h

/-- The genuinely summable variance contributions have the exact finite
matrix resolvent expression of equation (10.2). -/
theorem typed_perron_increment_second_sum_resolvent {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    (∑' n : ℕ,∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
      typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν)=
      (ρ^2)⁻¹*(((fun j => (z j:ℝ)) ᵥ* (1-typed_perron_scaled_matrix ν ρ)⁻¹) ⬝ᵥ typed_perron_variance ν v) := by
  let A := typed_perron_scaled_matrix ν ρ
  let zr := fun j : Fin d => (z j:ℝ)
  let c := typed_perron_variance ν v
  have hp : 0<ρ := zero_lt_one.trans hρ
  have hterm (n : ℕ) :
      (∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
        typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν)=
        (ρ^2)⁻¹*((zr ᵥ* A^n) ⬝ᵥ c) := by
    rw [typed_perron_martingale_increment_second ν hfin v ρ hp heig]
    change ((zr ᵥ* (typed_mean_matrix ν)^n) ⬝ᵥ c)/ρ^(2*n+2)=(ρ^2)⁻¹*((zr ᵥ* (typed_perron_scaled_matrix ν ρ)^n) ⬝ᵥ c)
    rw [typed_perron_scaled_matrix_pow,Matrix.vecMul_smul,smul_dotProduct,smul_eq_mul,pow_add,pow_mul]
    field_simp [hp.ne']
    rw [mul_assoc,← mul_pow]
    have hunit : ρ^2*(1/ρ^2)=1 := by field_simp [hp.ne']
    rw [hunit,one_pow,mul_one]
  have hs := typed_perron_scaled_matrix_summable ν v hv ρ hρ heig
  have hcon := hasSum_matrix_contraction (fun n => A^n) hs zr c
  simp_rw [hterm]
  rw [hcon.summable.tsum_mul_left,hcon.tsum_eq]
  change _=(ρ^2)⁻¹*((zr ᵥ* (1-A)⁻¹) ⬝ᵥ c)
  rw [typed_perron_scaled_matrix_resolvent ν v hv ρ hρ heig]

/-- The true second moment of the difference to the constructed L² limit
tends to zero. -/
theorem typed_perron_L2_mean_square_tendsto {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (hv : ∀ i,0<v i) (ρ : ℝ) (hρ : 1<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    Tendsto (fun n => ∫ ω,(typed_perron_martingale_weight v ρ z n ω-
      typed_perron_L2_limit ν hfin v ρ heig z ω)^2 ∂typed_round_process_measure ν)
      atTop (𝓝 0) := by
  let X := typed_perron_L2 ν hfin v ρ heig z
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  have ht := ((typed_perron_L2_tendsto ν hfin v hv ρ hρ heig z).sub_const L).norm.pow 2
  have h (n : ℕ) : ‖X n-L‖^2=
      ∫ ω,(typed_perron_martingale_weight v ρ z n ω-L ω)^2 ∂typed_round_process_measure ν := by
    rw [real_L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (X n) L,typed_perron_L2_ae_eq ν hfin v ρ heig z n] with ω hsub he
    rw [hsub,Pi.sub_apply,he]
  simpa only [L,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using ht.congr h

/-- The complete finite-second-moment multitype growth limit theorem
10.2: the actual Perron-normalized process has a nonnegative square
integrable real limit, convergence almost surely and in mean square,
mean z·v, and the exact resolvent variance. -/
theorem multitype_perron_growth_limit {d : ℕ} [NeZero d]
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) :
    ∃ W : TypedRoundSpace d → ℝ, Measurable W ∧ MemLp W 2 (typed_round_process_measure ν) ∧
      (∀ᵐ ω ∂typed_round_process_measure ν,0≤W ω) ∧
      (∀ᵐ ω ∂typed_round_process_measure ν,
        Tendsto (fun n => typed_perron_martingale_weight v ρ z n ω) atTop (𝓝 (W ω))) ∧
      Tendsto (fun n => ∫ ω,(typed_perron_martingale_weight v ρ z n ω-W ω)^2 ∂typed_round_process_measure ν)
        atTop (𝓝 0) ∧
      (∫ ω,W ω ∂typed_round_process_measure ν)=typed_perron_weight v z ∧
      variance W (typed_round_process_measure ν)=
        (ρ^2)⁻¹*(((fun j => (z j:ℝ)) ᵥ* (1-typed_perron_scaled_matrix ν ρ)⁻¹) ⬝ᵥ typed_perron_variance ν v) := by
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  refine ⟨L,(Lp.stronglyMeasurable L).measurable,Lp.memLp L,
    typed_perron_L2_limit_nonneg ν hfin v hv ρ hρ heig z,
    typed_perron_L2_ae_tendsto ν hfin v hv ρ hρ heig z,
    typed_perron_L2_mean_square_tendsto ν hfin v hv ρ hρ heig z,
    typed_perron_L2_limit_mean ν hfin v hv ρ hρ heig z,?_⟩
  exact (typed_perron_L2_limit_variance_series ν hfin v hv ρ hρ heig z).trans
    (typed_perron_increment_second_sum_resolvent ν hfin v hv ρ hρ heig z)



/-- Quantitative mean-square remainder estimate in the source proof:
there is a finite C' with E|W−W_n|² ≤ C' ρ^(-n).
The tail bound comes from the exact orthogonal finite increments. -/
theorem typed_perron_growth_limit_geometric_mean_square_error {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) :
    ∃ C'≥0,∀ k,
      (∫ ω,(typed_perron_L2_limit ν hfin v ρ heig z ω-
        typed_perron_martingale_weight v ρ z k ω)^2 ∂typed_round_process_measure ν)≤C'/ρ^k := by
  let P := typed_round_process_measure ν
  let X := typed_perron_L2 ν hfin v ρ heig z
  let L := typed_perron_L2_limit ν hfin v ρ heig z
  let w0 := typed_perron_weight v z
  have hI : 0≤w0 := typed_perron_weight_nonneg v (fun i => (hv i).le) z
  obtain ⟨C,hC,hgeom⟩ := typed_perron_martingale_increment_geometric_bound ν hfin v hv ρ hρ heig z
  have hp : 0<ρ := zero_lt_one.trans hρ
  let q := ρ⁻¹
  have hq0 : 0≤q := inv_nonneg.mpr hp.le
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ hρ
  let C' := C*w0/ρ^2/(1-q)
  have hC' : 0≤C' := div_nonneg (div_nonneg (mul_nonneg hC hI) (sq_nonneg _)) (sub_nonneg.mpr hq1.le)
  refine ⟨C',hC',fun k => ?_⟩
  let B := C*w0/ρ^(k+2)
  have hB : 0≤B := div_nonneg (mul_nonneg hC hI) (pow_nonneg hp.le _)
  have hterm (i : ℕ) : C*w0/ρ^(k+i+2)=B*q^i := by
    dsimp [B,q]
    rw [show k+i+2=k+2+i by omega,pow_add ρ (k+2) i,inv_pow]
    field_simp [hp.ne']
  have hbound (m : ℕ) : ‖X (k+m)-X k‖^2≤C'/ρ^k := by
    rw [typed_perron_L2_dist_sq_sum ν hfin v hv ρ hρ heig z k m]
    calc
      _ ≤ ∑ i ∈ Finset.range m,C*w0/ρ^(k+i+2) :=
        Finset.sum_le_sum fun i _ => by
          rw [typed_perron_L2_dist_sq]
          exact hgeom (k+i)
      _ = B*∑ i ∈ Finset.range m,q^i := by
        simp_rw [hterm]
        rw [Finset.mul_sum]
      _ ≤ B*(∑' i : ℕ,q^i) :=
        mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun _ _ => pow_nonneg hq0 _)) hB
      _ = C'/ρ^k := by
        rw [tsum_geometric_of_lt_one hq0 hq1]
        dsimp [B,C']
        rw [pow_add ρ k 2]
        field_simp [hp.ne',ne_of_gt (sub_pos.mpr hq1)]
  have hseq : Tendsto (fun m : ℕ => X (k+m)) atTop (𝓝 L) := by
    have h := (typed_perron_L2_tendsto ν hfin v hv ρ hρ heig z).comp (tendsto_add_atTop_nat k)
    simpa only [Nat.add_comm] using h
  have hLbound : ‖L-X k‖^2≤C'/ρ^k :=
    le_of_tendsto' ((hseq.sub_const (X k)).norm.pow 2) hbound
  have herr : ‖L-X k‖^2 =
      ∫ ω,(L ω-typed_perron_martingale_weight v ρ z k ω)^2 ∂P := by
    rw [real_L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub L (X k),typed_perron_L2_ae_eq ν hfin v ρ heig z k] with ω hb hc
    rw [hb,Pi.sub_apply,hc]
  rwa [herr] at hLbound

end MathLibrary.Probability.BranchingProcesses
