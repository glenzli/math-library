import MathLibrary.Probability.BranchingProcesses.RandomEnvironmentSecondMoment
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- A walk stopped when its (unshifted) running sum first reaches `-A`.
The shift is chosen so that overshoots cannot cause negative values. -/
noncomputable def lower_stopped_walk {Ω : Type*} (X : ℕ → Ω → ℝ)
    (A C : ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω => A+C+X 0 ω
  | n+1 => fun ω => if C<lower_stopped_walk X A C n ω then
      lower_stopped_walk X A C n ω+X (n+1) ω else lower_stopped_walk X A C n ω

private theorem lower_stopped_walk_bounds {Ω : Type*} (X : ℕ → Ω → ℝ)
    {A C : ℝ} (hA : 0≤A) (hC : 0≤C) (hX : ∀ n ω, |X n ω|≤C)
    (n : ℕ) (ω : Ω) :
    0≤lower_stopped_walk X A C n ω ∧
      lower_stopped_walk X A C n ω≤A+C+((n:ℝ)+1)*C := by
  induction n with
  | zero =>
    simp only [lower_stopped_walk,Nat.cast_zero,zero_add,one_mul]
    have h := abs_le.mp (hX 0 ω)
    constructor <;> linarith
  | succ n ih =>
    have h := abs_le.mp (hX (n+1) ω)
    simp only [lower_stopped_walk,Nat.cast_succ]
    split_ifs with hc
    · constructor <;> linarith [ih.1,ih.2]
    · constructor
      · exact ih.1
      · linarith [ih.2]

private theorem lower_stopped_walk_adapted {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ n,StronglyMeasurable (X n)) (A C : ℝ) :
    StronglyAdapted (Filtration.natural X hX) (lower_stopped_walk X A C) := by
  let F := Filtration.natural X hX
  have had := Filtration.stronglyAdapted_natural hX
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const.add (had 0)
  | succ n ih =>
    have hprev : StronglyMeasurable[F (n+1)] (lower_stopped_walk X A C n) :=
      ih.mono (F.mono (Nat.le_succ n))
    have hs : MeasurableSet[F (n+1)] {ω | C<lower_stopped_walk X A C n ω} :=
      measurableSet_lt measurable_const hprev.measurable
    exact (hprev.add (had (n+1))).ite hs hprev

/-- The stopped shifted walk is a genuine martingale in the natural
filtration. The centered next increment is independent of its past. -/
theorem lower_stopped_walk_martingale {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n,StronglyMeasurable (X n)) (hI : iIndepFun X P)
    (hE : ∀ n,∫ ω,X n ω ∂P=0)
    {A C : ℝ} (hA : 0≤A) (hC : 0≤C) (hB : ∀ n ω,|X n ω|≤C) :
    Martingale (lower_stopped_walk X A C) (Filtration.natural X hX) P := by
  let F := Filtration.natural X hX
  let T := lower_stopped_walk X A C
  have had : StronglyAdapted F T := lower_stopped_walk_adapted X hX A C
  have hiX (n : ℕ) : Integrable (X n) P :=
    Integrable.of_bound (hX n).aestronglyMeasurable C
      (ae_of_all P fun ω => by simpa [Real.norm_eq_abs] using hB n ω)
  have hiT (n : ℕ) : Integrable (T n) P :=
    Integrable.of_bound ((had n).mono (F.le n)).aestronglyMeasurable (A+C+((n:ℝ)+1)*C)
      (ae_of_all P fun ω => by
        have h := lower_stopped_walk_bounds X hA hC hB n ω
        change ‖lower_stopped_walk X A C n ω‖≤_
        rw [Real.norm_of_nonneg h.1]
        exact h.2)
  refine martingale_of_condExp_sub_eq_zero_nat had hiT fun n => ?_
  let K : Ω → ℝ := fun ω => if C<T n ω then 1 else 0
  have hk : StronglyMeasurable[F n] K :=
    stronglyMeasurable_const.ite (measurableSet_lt measurable_const (had n).measurable)
      stronglyMeasurable_const
  have hdiff : T (n+1)-T n=K*X (n+1) := by
    funext ω
    change (if C<T n ω then T n ω+X (n+1) ω else T n ω)-T n ω=
      (if C<T n ω then 1 else 0)*X (n+1) ω
    split_ifs <;> ring
  have hint : Integrable (K*X (n+1)) P := hdiff ▸ (hiT (n+1)).sub (hiT n)
  rw [hdiff]
  have h := condExp_mul_of_stronglyMeasurable_left hk hint (hiX (n+1))
  have he := hI.condExp_natural_ae_eq_of_lt hX (Nat.lt_succ_self n)
  rw [hE (n+1)] at he
  filter_upwards [h,he] with ω hω heω
  rw [hω,Pi.mul_apply,heω]
  simp

private theorem lower_stopped_walk_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n,StronglyMeasurable (X n)) (hI : iIndepFun X P)
    (hE : ∀ n,∫ ω,X n ω ∂P=0)
    {A C : ℝ} (hA : 0≤A) (hC : 0≤C) (hB : ∀ n ω,|X n ω|≤C) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n => lower_stopped_walk X A C n ω) atTop (𝓝 c) := by
  let T := lower_stopped_walk X A C
  let F := Filtration.natural X hX
  have hM : Martingale T F P := lower_stopped_walk_martingale P X hX hI hE hA hC hB
  have hiX : Integrable (X 0) P :=
    Integrable.of_bound (hX 0).aestronglyMeasurable C
      (ae_of_all P fun ω => by simpa [Real.norm_eq_abs] using hB 0 ω)
  have hE0 : ∫ ω,T 0 ω ∂P=A+C := by
    change ∫ ω,A+C+X 0 ω ∂P=A+C
    rw [integral_add (integrable_const _) hiX,hE 0]
    simp
  have hEn (n : ℕ) : ∫ ω,T n ω ∂P=A+C := by
    have he := hM.condExp_ae_eq (Nat.zero_le n)
    have hei := integral_congr_ae he
    rw [integral_condExp (F.le 0)] at hei
    exact hei.trans hE0
  apply hM.submartingale.exists_ae_tendsto_of_bdd (R:=Real.toNNReal (A+C))
  intro n
  rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hM.integrable n)]
  have hnorm : (fun ω => ‖T n ω‖)=T n := by
    funext ω
    exact Real.norm_of_nonneg (lower_stopped_walk_bounds X hA hC hB n ω).1
  rw [hnorm,hEn n]
  rfl

/-- Actual centered independent identically distributed bounded increments
with positive second moment have running sums arbitrarily far below zero,
almost surely. This proof uses the stopped nonnegative martingale and the
strong law of the squared increments, rather than a stopping-time exit bound. -/
theorem centered_bounded_iid_sum_unbounded_below {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n,StronglyMeasurable (X n)) (hI : iIndepFun X P)
    (hid : ∀ n,IdentDistrib (X n) (X 0) P P)
    (hE : ∀ n,∫ ω,X n ω ∂P=0) (hV : 0<∫ ω,(X 0 ω)^2 ∂P)
    {C : ℝ} (hC : 0≤C) (hB : ∀ n ω, |X n ω|≤C) :
    ∀ᵐ ω ∂P, ∀ A : ℕ, ∃ n : ℕ, (∑ i ∈ Finset.range n,X i ω)≤-(A:ℝ) := by
  let Y : ℕ → Ω → ℝ := fun n ω => (X n ω)^2
  have hY (i : ℕ) : Measurable (Y i) := (hX i).measurable.pow_const _
  have hiY : Integrable (Y 0) P :=
    Integrable.of_bound (hY 0).aestronglyMeasurable (C^2)
      (ae_of_all P fun ω => by
        change ‖(X 0 ω)^2‖≤C^2
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB 0 ω) _)
  have hIY : iIndepFun Y P := hI.comp (fun (_ : ℕ) (x : ℝ) => x^2) (fun _ => measurable_id.pow_const 2)
  have hidY (n : ℕ) : IdentDistrib (Y n) (Y 0) P P :=
    (hid n).comp (measurable_id.pow_const _)
  have hS := strong_law_ae_real Y hiY
    (fun _ _ hij => hIY.indepFun hij) hidY
  have hT : ∀ᵐ ω ∂P, ∀ A : ℕ, ∃ c,
      Tendsto (fun n => lower_stopped_walk X A C n ω) atTop (𝓝 c) :=
    ae_all_iff.2 fun A => lower_stopped_walk_converges P X hX hI hE
      (Nat.cast_nonneg A) hC hB
  filter_upwards [hS,hT] with ω hSω hTω A
  by_contra! hn
  obtain ⟨c,hc⟩ := hTω A
  have hTsum (n : ℕ) : lower_stopped_walk X A C n ω=
      (A:ℝ)+C+∑ i ∈ Finset.range (n+1),X i ω := by
    induction n with
    | zero => simp [lower_stopped_walk]
    | succ n ih =>
      have hlt : C<lower_stopped_walk X A C n ω := by rw [ih]; linarith [hn (n+1)]
      simp only [lower_stopped_walk,if_pos hlt]
      rw [ih,Finset.sum_range_succ (f:=fun i => X i ω) (n+1)]
      ring
  have hincr (n : ℕ) :
      X (n+1) ω=lower_stopped_walk X A C (n+1) ω-lower_stopped_walk X A C n ω := by
    rw [hTsum,hTsum,Finset.sum_range_succ]
    ring
  have hzero : Tendsto (fun n => X (n+1) ω) atTop (𝓝 0) := by
    rw [← sub_self c]
    exact ((hc.comp (tendsto_add_atTop_nat 1)).sub hc).congr fun n => (hincr n).symm
  have hzero' : Tendsto (fun n => X n ω) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hzero
  have hsq := hzero'.pow 2
  simp only [zero_pow (by decide : (2:ℕ)≠0)] at hsq
  have hces := hsq.cesaro
  have hces' : Tendsto (fun n => (∑ i ∈ Finset.range n,Y i ω)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [Y,div_eq_mul_inv,mul_comm] using hces
  have hEq := tendsto_nhds_unique hSω hces'
  exact (ne_of_gt hV) hEq



/-- The survival probability at generation n is bounded by the actual
expected count, with its exactly derived product of conditional means. -/
theorem depth_survival_le_mean (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞) (n : ℕ) :
    (depth_offspring_measure ν).real (empty_generation n)ᶜ≤depth_mean_product ν n := by
  let μ := depth_offspring_measure ν
  let A := (empty_generation n)ᶜ
  have hA : MeasurableSet A := (measurableSet_empty_generation n).compl
  have hm : Measurable (fun x => (generation_size n x:ℝ≥0∞)) :=
    (measurable_of_countable _).comp (measurable_generation_size n)
  have hle : μ A≤depth_generation_mean ν n := by
    rw [← lintegral_indicator_one hA]
    apply lintegral_mono
    intro x
    by_cases hx : x∈A
    · rw [Set.indicator_of_mem hx]
      have hne : generation_size n x ≠ 0 := by
        intro hz
        exact hx hz
      change (1:ℝ≥0∞)≤(generation_size n x:ℝ≥0∞)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    · simp [Set.indicator_of_notMem hx]
  rw [← depth_generation_mean_real]
  apply ENNReal.toReal_mono _ hle
  rw [depth_generation_mean_product]
  apply ENNReal.prod_ne_top
  intro j _
  have h := hfin j
  rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at h
  exact h.2

/-- A quenched mean product with arbitrarily small values forces eventual
extinction of the genuine count-label family. -/
theorem depth_extinction_of_arbitrarily_small_mean (ν : ℕ → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞)
    (hsmall : ∀ ε>0, ∃ n,depth_mean_product ν n<ε) :
    (depth_offspring_measure ν).real (⋂ n,(empty_generation n)ᶜ)=0 := by
  apply le_antisymm _ measureReal_nonneg
  by_contra! hp
  obtain ⟨n,hn⟩ := hsmall _ hp
  have hle := measureReal_mono (μ:=depth_offspring_measure ν)
    (iInter_subset (fun n => (empty_generation n)ᶜ) n)
  exact (not_lt_of_ge (hle.trans (depth_survival_le_mean ν hfin n))) hn

/-- The actual finite IID environment with zero logarithmic mean and a
nonconstant logarithmic increment has an arbitrarily small quenched
mean product almost surely. Full support guarantees positive variance. -/
theorem environment_zero_log_mean_small_product {E : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    (hsupp : ∀ e,0<π {e}) (hm : ∀ e,0<environment_mean ν e)
    (hγ : environment_log_mean π ν=0)
    (hvar : ∃ e,Real.log (environment_mean ν e)≠0) :
    ∀ᵐ ω ∂environment_path_measure π, ∀ ε>0, ∃ n,
      depth_mean_product (fun j => ν (ω j)) n<ε := by
  let P := environment_path_measure π
  let a := fun e => Real.log (environment_mean ν e)
  let X := fun i : ℕ => fun ω : ℕ → E => a (ω i)
  have ha : Measurable a := measurable_of_countable _
  have hX (i : ℕ) : Measurable (X i) := ha.comp (measurable_pi_apply i)
  have hXlaw (i : ℕ) : P.map (X i)=π.map a := by
    change P.map (a ∘ fun ω => ω i)=_
    rw [← Measure.map_map ha (measurable_pi_apply i)]
    change ((infinitePi (fun _ : ℕ => π)).map (fun ω => ω i)).map a = _
    rw [infinitePi_map_eval]
  have hI : iIndepFun X P :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => π) (fun _ => ha)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable,(hX 0).aemeasurable,(hXlaw i).trans (hXlaw 0).symm⟩
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun e : E => |a e|)
  have hCE : ∀ e, |a e|≤C := fun e => hC (Set.mem_range_self e)
  have hE (i : ℕ) : ∫ ω,X i ω ∂P=0 := by
    change (∫ ω,a (ω i) ∂P)=0
    rw [← integral_map (measurable_pi_apply i).aemeasurable ha.aestronglyMeasurable]
    change (∫ e,a e ∂(infinitePi (fun _ : ℕ => π)).map (fun ω => ω i))=0
    rw [infinitePi_map_eval]
    exact hγ
  have hV : 0<∫ ω,(X 0 ω)^2 ∂P := by
    change 0<∫ ω,(a (ω 0))^2 ∂P
    rw [← integral_map (μ:=P) (f:=fun e : E => (a e)^2) (measurable_pi_apply (0:ℕ)).aemeasurable (ha.pow_const 2).aestronglyMeasurable]
    change 0<∫ e,(a e)^2 ∂(infinitePi (fun _ : ℕ => π)).map (fun ω => ω 0)
    rw [infinitePi_map_eval]
    obtain ⟨e,he⟩ := hvar
    have hC0 : 0≤C := (abs_nonneg (a e)).trans (hCE e)
    have hint : Integrable (fun e => (a e)^2) π :=
      Integrable.of_bound (ha.pow_const 2).aestronglyMeasurable (C^2)
        (ae_of_all _ fun j => by
          rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hCE j) _)
    rw [integral_pos_iff_support_of_nonneg (fun j => sq_nonneg (a j)) hint]
    apply (hsupp e).trans_le
    apply measure_mono
    intro j hj
    have hj' : j=e := Set.mem_singleton_iff.mp hj
    subst j
    exact pow_ne_zero _ he
  have hC0 : 0≤C := by
    obtain ⟨e,he⟩ := hvar
    exact (abs_nonneg (a e)).trans (hCE e)
  have h := centered_bounded_iid_sum_unbounded_below P X
    (fun i => (hX i).stronglyMeasurable) hI hid hE hV hC0 (fun i ω => hCE (ω i))
  filter_upwards [h] with ω hω ε hε
  obtain ⟨A,hA⟩ := exists_nat_gt (-Real.log ε)
  obtain ⟨n,hn⟩ := hω A
  have hp : 0<depth_mean_product (fun j => ν (ω j)) n :=
    depth_mean_product_pos _ (fun j => hm (ω j)) n
  have hlog : Real.log (depth_mean_product (fun j => ν (ω j)) n) =
      ∑ i ∈ Finset.range n,X i ω := by
    unfold depth_mean_product
    exact Real.log_prod (fun j _ => (hm (ω j)).ne')
  refine ⟨n,?_⟩
  apply (Real.log_lt_log_iff hp hε).mp
  rw [hlog]
  linarith

/-- Zero logarithmic mean with a nonconstant environmental log mean
implies quenched extinction almost surely. -/
theorem environment_zero_log_mean_extinction {E : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    [∀ e,IsProbabilityMeasure (ν e)]
    (hsupp : ∀ e,0<π {e}) (hm : ∀ e,0<environment_mean ν e)
    (hfin : ∀ e,offspring_second_moment (ν e)≠∞)
    (hγ : environment_log_mean π ν=0)
    (hvar : ∃ e f,Real.log (environment_mean ν e)≠Real.log (environment_mean ν f)) :
    ∀ᵐ ω ∂environment_path_measure π,
      (depth_offspring_measure (fun j => ν (ω j))).real (⋂ n,(empty_generation n)ᶜ)=0 := by
  obtain ⟨e,f,hne⟩ := hvar
  have hvar' : ∃ e,Real.log (environment_mean ν e)≠0 := by
    by_cases h : Real.log (environment_mean ν e)=0
    · exact ⟨f,fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨e,h⟩
  filter_upwards [environment_zero_log_mean_small_product π ν hsupp hm hγ hvar'] with ω hω
  exact depth_extinction_of_arbitrarily_small_mean _ (fun j => hfin (ω j)) hω



/-- Actual quenched extinction recursion, obtained from the independent
depth-shifted child families and the disjoint root-count partition. -/
theorem depth_extinction_mass_succ (ν : ℕ → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (n : ℕ) :
    depth_offspring_measure ν (empty_generation (n+1))=
      ∑' k : ℕ,ν 0 {k}*(depth_offspring_measure (fun j => ν (j+1)) (empty_generation n))^k := by
  let μ := depth_offspring_measure ν
  let D := empty_generation n
  let R := fun k : ℕ => ({x : Label → ℕ | x []=k} : Set (Label → ℕ))
  let H := fun k : ℕ => ⋂ i ∈ Finset.range k,(fun x => child_family x i) ⁻¹' D
  let F : (Label → ℕ) → ℝ≥0∞ := D.indicator 1
  have hD := measurableSet_empty_generation n
  have hR (k : ℕ) : MeasurableSet (R k) :=
    (MeasurableSet.singleton k).preimage (measurable_pi_apply [])
  have hH (k : ℕ) : MeasurableSet (H k) := by
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact hD.preimage (measurable_pi_lambda _ fun v => measurable_pi_apply (i::v))
  have hpart (k : ℕ) : μ (R k∩H k)=ν 0 {k}*
      (depth_offspring_measure (fun j => ν (j+1)) D)^k := by
    have hp := depth_root_subtree_product ν (fun _ => F)
      (fun _ => measurable_const.indicator hD) k (Finset.range k)
    have hF : (fun x => ∏ i ∈ Finset.range k,F (child_family x i))=(H k).indicator 1 := by
      funext x
      by_cases h : x∈H k
      · rw [Set.indicator_of_mem h]
        have h' (i : ℕ) (hi : i∈Finset.range k) : child_family x i∈D :=
          (Set.mem_iInter.mp (Set.mem_iInter.mp h i) hi)
        exact Finset.prod_eq_one fun i hi => Set.indicator_of_mem (h' i hi) 1
      · rw [Set.indicator_of_notMem h]
        have h' : ∃ i∈Finset.range k,child_family x i∉D := by
          by_contra! hall
          apply h
          exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => hall i hi
        obtain ⟨i,hi,hi'⟩ := h'
        exact Finset.prod_eq_zero hi (Set.indicator_of_notMem hi' 1)
    rw [hF,lintegral_indicator (hH k)] at hp
    simp only [Pi.one_apply,lintegral_const,Measure.restrict_apply_univ,one_mul] at hp
    rw [Measure.restrict_apply (hH k),Set.inter_comm] at hp
    change μ (R k∩H k)=_ at hp
    have hFi : (∫⁻ x,F x ∂depth_offspring_measure (fun j => ν (j+1))) =
      depth_offspring_measure (fun j => ν (j+1)) D := by
      rw [show F=D.indicator 1 by rfl,lintegral_indicator hD]
      simp [D]
    simpa only [hFi,Finset.prod_const,Finset.card_range] using hp
  rw [empty_generation_succ,measure_iUnion]
  · congr 1
    funext k
    exact hpart k
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.1.symm.trans hy.1)
  · exact fun k => (hR k).inter (hH k)

/-- Exact real generating-function version of the preceding recursion. -/
theorem depth_extinction_probability_succ (ν : ℕ → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (n : ℕ) :
    (depth_offspring_measure ν).real (empty_generation (n+1))=
      pgf (fun k => (ν 0).real {k})
        ((depth_offspring_measure (fun j => ν (j+1))).real (empty_generation n)) := by
  unfold Measure.real pgf
  rw [depth_extinction_mass_succ]
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (measure_ne_top (ν 0) {k})
    (ENNReal.pow_ne_top (measure_ne_top _ _)))]
  congr 1
  funext k
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow]

/-- The generation n extinction probability obtained by composing the
depth-specific generating functions from the last depth back to the root. -/
noncomputable def depth_extinction_composition (ν : ℕ → Measure ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => pgf (fun k => (ν 0).real {k}) (depth_extinction_composition (fun j => ν (j+1)) n)

theorem depth_extinction_probability_composition (ν : ℕ → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (n : ℕ) :
    (depth_offspring_measure ν).real (empty_generation n)=depth_extinction_composition ν n := by
  induction n generalizing ν with
  | zero => rw [empty_generation_zero]; simp [depth_extinction_composition]
  | succ n ih => rw [depth_extinction_probability_succ,depth_extinction_composition,ih]

private theorem critical_pgf_ge_identity (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν=1) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    s≤pgf (fun k => ν.real {k}) s := by
  by_cases hone : ν.real {1}=1
  · rw [(deterministic_one_mean_pgf ν hone).2 s]
  by_cases h : s=1
  · rw [h,(pgf_properties (fun _ => measureReal_nonneg) (offspring_mass_hasSum ν)).2.2.2.2]
  exact (pgf_strictly_above_self_of_mean_le_one ν hmean.le hone ⟨hs.1,lt_of_le_of_ne hs.2 h⟩).le

/-- Number of visits to a fixed environment in the first n rounds. -/
def environment_visits {E : Type*} [DecidableEq E] (e : E) (ω : ℕ → E) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n,if ω j=e then 1 else 0

theorem environment_visits_succ {E : Type*} [DecidableEq E]
    (e : E) (ω : ℕ → E) (n : ℕ) :
    environment_visits e ω (n+1)=
      (if ω 0=e then 1 else 0)+environment_visits e (fun j => ω (j+1)) n := by
  unfold environment_visits
  rw [Finset.sum_range_succ']
  simp only [add_comm]

/-- Deleting other critical environments cannot increase the actual
extinction probability: at least the iterates of one selected critical
offspring law are accumulated at its genuine visit count. -/
theorem depth_critical_extinction_dominates_visits {E : Type*} [DecidableEq E]
    (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)]
    (hm : ∀ e,offspring_mean (ν e)=1) (e : E) (ω : ℕ → E) (n : ℕ) :
    (pgf (fun k => (ν e).real {k}))^[environment_visits e ω n] 0≤
      (depth_offspring_measure (fun j => ν (ω j))).real (empty_generation n) := by
  induction n generalizing ω with
  | zero => simp [environment_visits,empty_generation_zero]
  | succ n ih =>
    let p := fun k => (ν e).real {k}
    let f := pgf p
    let r := environment_visits e (fun j => ω (j+1)) n
    let q := (depth_offspring_measure (fun j => ν (ω (j+1)))).real (empty_generation n)
    have hq : q∈Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
    have hf : f^[r] 0∈Icc (0:ℝ) 1 := by
      rw [← extinction_iterates_eq_iterate]
      exact extinction_iterates_mem_Icc (fun _ => measureReal_nonneg) (offspring_mass_hasSum (ν e)) r
    have hle : f^[r] 0≤q := ih (fun j => ω (j+1))
    rw [environment_visits_succ,depth_extinction_probability_succ]
    by_cases he : ω 0=e
    · simp only [he,if_true,Nat.one_add,Function.iterate_succ_apply']
      exact (pgf_properties (fun _ => measureReal_nonneg) (offspring_mass_hasSum (ν e))).2.1 hf hq hle
    · simp only [he,if_false,zero_add]
      exact hle.trans (critical_pgf_ge_identity (ν (ω 0)) (hm (ω 0)) hq)

/-- A positive-mass environment occurs arbitrarily many times almost surely,
as proved by the strong law of the actual IID coordinate indicators. -/
theorem environment_visits_tendsto_atTop {E : Type*} [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (e : E) (he : 0<π {e}) :
    ∀ᵐ ω ∂environment_path_measure π,
      Tendsto (environment_visits e ω) atTop atTop := by
  let P := environment_path_measure π
  let a : E → ℝ := fun j => if j=e then 1 else 0
  let X : ℕ → (ℕ → E) → ℝ := fun i ω => a (ω i)
  have ha : Measurable a := measurable_const.ite (MeasurableSet.singleton e) measurable_const
  have hX (i : ℕ) : Measurable (X i) := ha.comp (measurable_pi_apply i)
  have hXlaw (i : ℕ) : P.map (X i)=π.map a := by
    change P.map (a ∘ fun ω => ω i)=_
    rw [← Measure.map_map ha (measurable_pi_apply i)]
    change ((infinitePi (fun _ : ℕ => π)).map (fun ω => ω i)).map a = _
    rw [infinitePi_map_eval]
  have hI : iIndepFun X P :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => π) (fun _ => ha)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable,(hX 0).aemeasurable,(hXlaw i).trans (hXlaw 0).symm⟩
  have hint : Integrable (X 0) P :=
    Integrable.of_bound (hX 0).aestronglyMeasurable 1
      (ae_of_all P fun ω => by simp [X,a]; split_ifs <;> norm_num)
  have hE : (∫ ω,X 0 ω ∂P)=π.real {e} := by
    change (∫ ω,a (ω 0) ∂P)=_
    rw [← integral_map (measurable_pi_apply 0).aemeasurable ha.aestronglyMeasurable]
    change (∫ j,a j ∂(infinitePi (fun _ : ℕ => π)).map (fun ω => ω 0))=_
    rw [infinitePi_map_eval]
    have ha' : a=({e}:Set E).indicator 1 := by
      funext j
      by_cases h : j=e <;> simp [a,h]
    rw [ha',integral_indicator (MeasurableSet.singleton e)]
    simp [Measure.real]
  have hp : 0<π.real {e} := ENNReal.toReal_pos he.ne' (measure_ne_top _ _)
  have h := strong_law_ae_real X hint (fun _ _ hij => hI.indepFun hij) hid
  rw [hE] at h
  filter_upwards [h] with ω hω
  have hcast (n : ℕ) : (environment_visits e ω n:ℝ)=∑ i ∈ Finset.range n,X i ω := by
    unfold environment_visits
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : ω i=e <;> simp [X,a,he]
  have hav : Tendsto (fun n => (environment_visits e ω n:ℝ)/(n:ℝ)) atTop (𝓝 (π.real {e})) :=
    hω.congr (fun n => by rw [hcast])
  apply tendsto_atTop.2
  intro K
  have hev : ∀ᶠ n : ℕ in atTop,π.real {e}/2<(environment_visits e ω n:ℝ)/(n:ℝ) :=
    hav.eventually (lt_mem_nhds (show π.real {e}/2<π.real {e} by linarith))
  have hn : ∀ᶠ n : ℕ in atTop, 0<n ∧ (K:ℝ)<(π.real {e}/2)*(n:ℝ) := by
    have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
    have hmul := (tendsto_const_nhds (x:=π.real {e}/2)).pos_mul_atTop (by positivity : 0<π.real {e}/2) ht
    exact (eventually_gt_atTop 0).and (hmul.eventually_gt_atTop _)
  filter_upwards [hev,hn] with n h1 h2
  have hn' : 0<(n:ℝ) := by exact_mod_cast h2.1
  have hlt := (lt_div_iff₀ hn').mp h1
  exact_mod_cast (h2.2.trans hlt).le



/-- The non-degenerate critical single-environment iteration tends to
one, by the already proved least-fixed-point criterion. -/
private theorem critical_iterates_tendsto_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hme : offspring_mean ν=1) (hne : ν.real {1}≠1) :
    Tendsto (fun n : ℕ => (pgf (fun k => ν.real {k}))^[n] 0) atTop (𝓝 1) := by
  obtain ⟨q,hq,hmem,hfix,_⟩ := extinction_iterates_least_fixed_point
    (fun k => measureReal_nonneg (μ:=ν) (s:={k})) (offspring_mass_hasSum ν)
  have heq : q=1 := by
    by_contra h
    have hp := pgf_strictly_above_self_of_mean_le_one ν hme.le hne
      ⟨hmem.1,lt_of_le_of_ne hmem.2 h⟩
    rw [hfix] at hp
    exact (lt_irrefl _) hp
  rw [heq] at hq
  exact hq.congr fun n => extinction_iterates_eq_iterate _ _

/-- If every conditional offspring mean is one, a positive-mass
non-deterministic environment still implies quenched extinction a.s. -/
theorem environment_all_means_one_extinction {E : Type*} [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    [∀ e,IsProbabilityMeasure (ν e)]
    (hm : ∀ e,offspring_mean (ν e)=1)
    (e : E) (he : 0<π {e}) (hne : (ν e).real {1}≠1) :
    ∀ᵐ ω ∂environment_path_measure π,
      (depth_offspring_measure (fun j => ν (ω j))).real (⋂ n,(empty_generation n)ᶜ)=0 := by
  have hf := critical_iterates_tendsto_one (ν e) (hm e) hne
  filter_upwards [environment_visits_tendsto_atTop π e he] with ω hω
  let μ := depth_offspring_measure (fun j => ν (ω j))
  let q := μ.real (⋃ n,empty_generation n)
  have hlim := hf.comp hω
  have hbound (n : ℕ) : (pgf (fun k => (ν e).real {k}))^[environment_visits e ω n] 0≤q :=
    (depth_critical_extinction_dominates_visits ν hm e ω n).trans
      (measureReal_mono (subset_iUnion empty_generation n))
  have hq : q=1 := le_antisymm measureReal_le_one (le_of_tendsto' hlim hbound)
  have hmeas : MeasurableSet (⋃ n,empty_generation n) :=
    MeasurableSet.iUnion measurableSet_empty_generation
  have hq' : μ (⋃ n,empty_generation n)=1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    simpa [Measure.real,q] using hq
  have hc : (⋂ n,(empty_generation n)ᶜ)=(⋃ n,empty_generation n)ᶜ := by
    ext x
    simp
  change μ.real (⋂ n,(empty_generation n)ᶜ)=0
  rw [hc,Measure.real,prob_compl_eq_one_sub hmeas,hq']
  simp

private theorem generation_of_one_labels (x : Label → ℕ) (h : ∀ v,x v=1) (n : ℕ) :
    generation_size n x=1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [generation_size,h []]
    simp [ih (child_family x 0) (fun v => h (0::v))]

/-- The all-deterministic one-child environment is the genuine exceptional
case: every actual generation contains exactly one individual almost surely,
for every environment path. -/
theorem depth_all_deterministic_one (ν : ℕ → Measure ℕ) [∀ j,IsProbabilityMeasure (ν j)]
    (h : ∀ j,(ν j).real {1}=1) :
    ∀ᵐ x ∂depth_offspring_measure ν, ∀ n,generation_size n x=1 := by
  let μ := depth_offspring_measure ν
  have hlabel : ∀ᵐ x ∂μ,∀ v,x v=1 := by
    rw [ae_all_iff]
    intro v
    have hv : ν v.length {1}=1 := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
      simpa [Measure.real] using h v.length
    have he : μ {x | x v=1}=1 := by
      change μ ((fun x : Label → ℕ => x v) ⁻¹' ({1}:Set ℕ))=1
      rw [← map_apply (measurable_pi_apply v) (MeasurableSet.singleton 1),depth_offspring_eval,hv]
    have hm : MeasurableSet {x : Label → ℕ | x v=1} :=
      (MeasurableSet.singleton 1).preimage (measurable_pi_apply v)
    rw [ae_iff]
    change μ ({x : Label → ℕ | x v=1}ᶜ)=0
    rw [prob_compl_eq_one_sub hm,he]
    simp
  exact hlabel.mono (fun x hx n => generation_of_one_labels x hx n)

/-- The full finite-environment zero-log-mean boundary trichotomy with
actual shared IID environment and countably many conditionally independent
vertex offspring labels. All three assertions follow from the precise
source hypotheses (not an assumed extinction recursion or oscillation). -/
theorem random_environment_zero_log_threshold {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    [∀ e,IsProbabilityMeasure (ν e)] (hsupp : ∀ e,0<π {e})
    (hm : ∀ e,0<environment_mean ν e)
    (hfin : ∀ e,offspring_second_moment (ν e)≠∞)
    (hγ : environment_log_mean π ν=0) :
    ((∃ e f,Real.log (environment_mean ν e)≠Real.log (environment_mean ν f)) →
      ∀ᵐ ω ∂environment_path_measure π,
        (depth_offspring_measure (fun j => ν (ω j))).real (⋂ n,(empty_generation n)ᶜ)=0) ∧
    ((∀ e,environment_mean ν e=1) → (∃ e,(ν e).real {1}≠1) →
      ∀ᵐ ω ∂environment_path_measure π,
        (depth_offspring_measure (fun j => ν (ω j))).real (⋂ n,(empty_generation n)ᶜ)=0) ∧
    ((∀ e,(ν e).real {1}=1) →
      ∀ ω : ℕ → E,∀ᵐ x ∂depth_offspring_measure (fun j => ν (ω j)),
        ∀ n,generation_size n x=1) := by
  refine ⟨environment_zero_log_mean_extinction π ν hsupp hm hfin hγ, ?_, ?_⟩
  · intro hm1 ⟨e,he⟩
    have hm' (j : E) : offspring_mean (ν j)=1 := by
      have ht := hfin j
      rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at ht
      apply (ENNReal.toReal_eq_toReal_iff' ht.2 ENNReal.one_ne_top).mp
      simpa [environment_mean] using hm1 j
    exact environment_all_means_one_extinction π ν hm' e (hsupp e) he
  · intro h ω
    exact depth_all_deterministic_one (fun j => ν (ω j)) (fun j => h (ω j))



/-- Quenched extinction a.s. gives extinction for the actual joint
environment/offspring measure, not merely a pointwise surrogate. -/
theorem environment_joint_extinction_of_quenched {E : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    [∀ e,IsProbabilityMeasure (ν e)]
    (h : ∀ᵐ ω ∂environment_path_measure π,
      (depth_offspring_measure (fun j => ν (ω j))).real (⋂ n,(empty_generation n)ᶜ)=0) :
    environment_joint_measure π ν
      (Set.univ ×ˢ (⋂ n,(empty_generation n)ᶜ))=0 := by
  rw [environment_joint_rectangle π ν _ _ MeasurableSet.univ
      (MeasurableSet.iInter fun n => (measurableSet_empty_generation n).compl),Measure.restrict_univ]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [h] with ω hω
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hω

/-- In both non-deterministic zero-threshold regimes the actual joint
probability of eternal survival is zero. -/
theorem random_environment_zero_log_joint_extinction {E : Type*} [Fintype E]
    [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    [∀ e,IsProbabilityMeasure (ν e)] (hsupp : ∀ e,0<π {e})
    (hm : ∀ e,0<environment_mean ν e)
    (hfin : ∀ e,offspring_second_moment (ν e)≠∞)
    (hγ : environment_log_mean π ν=0)
    (h : (∃ e f,Real.log (environment_mean ν e)≠Real.log (environment_mean ν f)) ∨
      ((∀ e,environment_mean ν e=1) ∧ (∃ e,(ν e).real {1}≠1))) :
    environment_joint_measure π ν
      (Set.univ ×ˢ (⋂ n,(empty_generation n)ᶜ))=0 := by
  have ht := random_environment_zero_log_threshold π ν hsupp hm hfin hγ
  apply environment_joint_extinction_of_quenched
  rcases h with h | ⟨h1,h2⟩
  · exact ht.1 h
  · exact ht.2.1 h1 h2



/-- Under zero log mean, failure of variation forces every environmental
mean to equal one. Full support is used elsewhere for the extinction
regimes; here the probability normalization alone suffices. -/
theorem environment_zero_log_mean_cases {E : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    (hm : ∀ e,0<environment_mean ν e) (hγ : environment_log_mean π ν=0) :
    (∃ e f,Real.log (environment_mean ν e)≠Real.log (environment_mean ν f)) ∨
      (∀ e,environment_mean ν e=1) := by
  by_cases h : ∃ e f,Real.log (environment_mean ν e)≠Real.log (environment_mean ν f)
  · exact Or.inl h
  · push Not at h
    right
    intro e
    have hconst : (fun j => Real.log (environment_mean ν j))=
        (fun _ : E => Real.log (environment_mean ν e)) := funext (fun j => h j e)
    unfold environment_log_mean at hγ
    rw [hconst,integral_const] at hγ
    simp at hγ
    rcases hγ with h0 | h1 | hn
    · linarith [hm e]
    · exact h1
    · linarith [hm e]

/-- Every law deterministic at one gives joint probability one of the
simultaneous all-generations-exactly-one event. -/
theorem environment_joint_all_deterministic_one {E : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    [∀ e,IsProbabilityMeasure (ν e)] (h : ∀ e,(ν e).real {1}=1) :
    environment_joint_measure π ν (Set.univ ×ˢ {x | ∀ n,generation_size n x=1})=1 := by
  let B : Set (Label → ℕ) := {x | ∀ n,generation_size n x=1}
  have hB : MeasurableSet B := by
    have heq : B=⋂ n,(generation_size n) ⁻¹' ({1}:Set ℕ) := by
      ext x
      simp [B]
    rw [heq]
    exact MeasurableSet.iInter fun n => (MeasurableSet.singleton 1).preimage (measurable_generation_size n)
  rw [environment_joint_rectangle π ν _ _ MeasurableSet.univ hB,Measure.restrict_univ]
  have hcond (ω : ℕ → E) :
      depth_offspring_measure (fun j => ν (ω j)) B=1 := by
    let μ := depth_offspring_measure (fun j => ν (ω j))
    have ha := depth_all_deterministic_one (fun j => ν (ω j)) (fun j => h (ω j))
    have hz : μ Bᶜ=0 := by
      rw [ae_iff] at ha
      exact ha
    have hprob := prob_compl_eq_one_sub (μ:=μ) hB.compl
    rw [compl_compl,hz,tsub_zero] at hprob
    exact hprob
  simp [hcond]

/-- Exhaustive actual joint zero-log-mean criterion: the only exception
to almost-sure extinction is that all offspring laws are deterministic
at one, in which case every generation contains one individual. -/
theorem random_environment_zero_log_mean_dichotomy {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (π : Measure E) [IsProbabilityMeasure π] (ν : E → Measure ℕ)
    [∀ e,IsProbabilityMeasure (ν e)] (hsupp : ∀ e,0<π {e})
    (hm : ∀ e,0<environment_mean ν e)
    (hfin : ∀ e,offspring_second_moment (ν e)≠∞)
    (hγ : environment_log_mean π ν=0) :
    ((∃ e,(ν e).real {1}≠1) → environment_joint_measure π ν
      (Set.univ ×ˢ (⋂ n,(empty_generation n)ᶜ))=0) ∧
    ((∀ e,(ν e).real {1}=1) → environment_joint_measure π ν
      (Set.univ ×ˢ {x | ∀ n,generation_size n x=1})=1) := by
  refine ⟨?_,environment_joint_all_deterministic_one π ν⟩
  intro hne
  rcases environment_zero_log_mean_cases π ν hm hγ with hv | h1
  · exact random_environment_zero_log_joint_extinction π ν hsupp hm hfin hγ (Or.inl hv)
  · exact random_environment_zero_log_joint_extinction π ν hsupp hm hfin hγ (Or.inr ⟨h1,hne⟩)

end MathLibrary.Probability.BranchingProcesses
