import MathLibrary.AnalyticCombinatorics.StickBreakingMoments
import Mathlib.MeasureTheory.Function.Floor

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped Classical Topology ENNReal
noncomputable section
variable {Ω : Type*} (U : ℕ→Ω→ℝ)

/-- Integer remainder from the actual ceiling recursion, with zero remaining
automatically absorbing. Index j=0 denotes the first fresh uniform. Math Workspace anchor: h-109c0f6949e62d9c -/
def roundRemaining (n : ℕ) : ℕ→Ω→ℕ
  | 0,_=>n
  | j+1,ω=>roundRemaining n j ω-⌈(roundRemaining n j ω:ℝ)*U j ω⌉₊

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
def roundLength (n j : ℕ) (ω : Ω) : ℕ :=
  ⌈(roundRemaining U n j ω:ℝ)*U j ω⌉₊

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
def roundBlock (n j : ℕ) (ω : Ω) : ℝ := (roundLength U n j ω:ℝ)/n

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
def roundEpsilon (n j : ℕ) (ω : Ω) : ℝ :=
  (roundLength U n j ω:ℝ)-U j ω*roundRemaining U n j ω

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
def roundDelta (n j : ℕ) (ω : Ω) : ℝ :=
  stickRemaining U j ω-(roundRemaining U n j ω:ℝ)/n

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
def roundDistance (n : ℕ) (ω : Ω) : ℝ :=
  ∑' j, |roundBlock U n j ω-stickBlock U j ω|

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_zero (n : ℕ) (ω : Ω) : roundRemaining U n 0 ω=n := rfl

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_succ (n j : ℕ) (ω : Ω) :
    roundRemaining U n (j+1) ω=roundRemaining U n j ω-roundLength U n j ω := rfl

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_le (n j : ℕ) (ω : Ω) : roundRemaining U n j ω≤n := by
  induction j with
  | zero => rfl
  | succ j ih => exact (Nat.sub_le _ _).trans ih

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundLength_le (n j : ℕ) (ω : Ω) (hu : U j ω≤1) :
    roundLength U n j ω≤roundRemaining U n j ω := by
  apply Nat.ceil_le.mpr
  nlinarith [show 0≤(roundRemaining U n j ω:ℝ) by positivity]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_cast_succ (n j : ℕ) (ω : Ω) (hu : U j ω≤1) :
    (roundRemaining U n (j+1) ω:ℝ)=
      (roundRemaining U n j ω:ℝ)-(roundLength U n j ω:ℝ) := by
  rw [roundRemaining_succ,Nat.cast_sub (roundLength_le U n j ω hu)]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundEpsilon_bounds (n j : ℕ) (ω : Ω) (hu : 0≤U j ω) :
    0≤roundEpsilon U n j ω ∧ roundEpsilon U n j ω<1 := by
  have h : 0≤(roundRemaining U n j ω:ℝ)*U j ω := mul_nonneg (by positivity) hu
  have h₁ := Nat.le_ceil ((roundRemaining U n j ω:ℝ)*U j ω)
  have h₂ := Nat.ceil_lt_add_one h
  unfold roundEpsilon roundLength
  constructor <;> linarith

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_zero (n : ℕ) (hn : 0<n) (ω : Ω) : roundDelta U n 0 ω=0 := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp [roundDelta,roundRemaining_zero,stickRemaining_zero,hn']

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_succ (n j : ℕ) (hn : 0<n) (ω : Ω) (hu : U j ω≤1) :
    roundDelta U n (j+1) ω=(1-U j ω)*roundDelta U n j ω+roundEpsilon U n j ω/n := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [roundDelta,stickRemaining_succ,roundRemaining_cast_succ U n j ω hu,roundDelta,roundEpsilon]
  field_simp [hn']
  ring

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_path_bound (n j : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    0≤roundDelta U n j ω ∧ roundDelta U n j ω≤(j:ℝ)/n := by
  induction j with
  | zero => simp [roundDelta_zero U n hn ω]
  | succ j ih =>
    rw [roundDelta_succ U n j hn ω (hu j).2]
    have he := roundEpsilon_bounds U n j ω (hu j).1
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have h₁ : 0≤(1-U j ω)*roundDelta U n j ω :=
      mul_nonneg (by linarith [(hu j).2]) ih.1
    have h₂ : (1-U j ω)*roundDelta U n j ω≤roundDelta U n j ω := by
      nlinarith [(hu j).1,ih.1]
    constructor
    · exact add_nonneg h₁ (div_nonneg he.1 hn'.le)
    · push_cast
      rw [add_div]
      linarith [div_le_div_of_nonneg_right he.2.le hn'.le,ih.2]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_unit_bound (n j : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    roundDelta U n j ω∈Set.Icc (0:ℝ) 1 := by
  refine ⟨(roundDelta_path_bound U n j hn ω hu).1,?_⟩
  unfold roundDelta
  exact (sub_le_self _ (by positivity)).trans (stickRemaining_bounds U j ω hu).2

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundBlock_unit_bound (n j : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    roundBlock U n j ω∈Set.Icc (0:ℝ) 1 := by
  refine ⟨by unfold roundBlock; positivity,?_⟩
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  apply (div_le_one hn').mpr
  exact_mod_cast (roundLength_le U n j ω (hu j).2).trans (roundRemaining_le U n j ω)

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundBlock_error_identity (n j : ℕ) (hn : 0<n) (ω : Ω) :
    roundBlock U n j ω-stickBlock U j ω=
      roundEpsilon U n j ω/n-U j ω*roundDelta U n j ω := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold roundBlock stickBlock roundDelta roundEpsilon
  field_simp [hn']
  ring

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundBlock_error_bound (n j : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    |roundBlock U n j ω-stickBlock U j ω|≤U j ω*roundDelta U n j ω+1/(n:ℝ) := by
  rw [roundBlock_error_identity U n j hn ω]
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have he := roundEpsilon_bounds U n j ω (hu j).1
  have hd := roundDelta_path_bound U n j hn ω hu
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg he.1 hn'.le),abs_of_nonneg (mul_nonneg (hu j).1 hd.1)]
  linarith [div_le_div_of_nonneg_right he.2.le hn'.le]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundBlock_deterministic_error (n j : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    |roundBlock U n j ω-stickBlock U j ω|≤((j:ℝ)+1)/n := by
  have hd := roundDelta_path_bound U n j hn ω hu
  refine (roundBlock_error_bound U n j hn ω hu).trans ?_
  rw [add_div]
  linarith [show U j ω*roundDelta U n j ω≤roundDelta U n j ω by nlinarith [(hu j).2,hd.1],hd.2]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundBlock_partial_sum (n k : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    ∑ j∈range k,roundBlock U n j ω=1-(roundRemaining U n k ω:ℝ)/n := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  induction k with
  | zero => simp [roundRemaining_zero,hn']
  | succ k ih =>
    rw [sum_range_succ,ih,roundBlock,roundRemaining_cast_succ U n k ω (hu k).2]
    ring

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundPartial_error_le_two (n k : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    ∑ j∈range k,|roundBlock U n j ω-stickBlock U j ω|≤2 := by
  calc
    _ ≤ ∑ j∈range k,(roundBlock U n j ω+stickBlock U j ω) := by
      apply sum_le_sum
      intro j _
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (roundBlock_unit_bound U n j hn ω hu).1,
        abs_of_nonneg (stickBlock_bounds U j ω hu).1])
    _ = 2 - (roundRemaining U n k ω:ℝ)/n-stickRemaining U k ω := by
      rw [sum_add_distrib,roundBlock_partial_sum U n k hn ω hu,stickBlock_telescoping]
      ring
    _ ≤ 2 := by
      linarith [show 0≤(roundRemaining U n k ω:ℝ)/n by positivity,(stickRemaining_bounds U k ω hu).1]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDistance_summable (n : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    Summable (fun j=>|roundBlock U n j ω-stickBlock U j ω|) ∧
      roundDistance U n ω∈Set.Icc (0:ℝ) 2 := by
  have hs : Summable (fun j=>|roundBlock U n j ω-stickBlock U j ω|) :=
    summable_of_sum_range_le (fun _=>abs_nonneg _) (fun k=>roundPartial_error_le_two U n k hn ω hu)
  exact ⟨hs,tsum_nonneg (fun _=>abs_nonneg _),hs.tsum_le_of_sum_range_le
    (fun k=>roundPartial_error_le_two U n k hn ω hu)⟩

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDistance_head_tail (n k : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1) :
    roundDistance U n ω≤
      (∑ j∈range k,|roundBlock U n j ω-stickBlock U j ω|)+2*stickRemaining U k ω := by
  have hs := (roundDistance_summable U n hn ω hu).1
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop k] with m hm
  rw [←sum_range_add_sum_Ico _ hm]
  have hA : (∑ j∈Ico k m,roundBlock U n j ω) =
      (roundRemaining U n k ω:ℝ)/n-(roundRemaining U n m ω:ℝ)/n := by
    have h:=sum_range_add_sum_Ico (fun j=>roundBlock U n j ω) hm
    rw [roundBlock_partial_sum U n k hn ω hu,roundBlock_partial_sum U n m hn ω hu] at h
    linarith
  have hP : (∑ j∈Ico k m,stickBlock U j ω) =
      stickRemaining U k ω-stickRemaining U m ω := by
    have h:=sum_range_add_sum_Ico (fun j=>stickBlock U j ω) hm
    rw [stickBlock_telescoping,stickBlock_telescoping] at h
    linarith
  have htail : (∑ j∈Ico k m,|roundBlock U n j ω-stickBlock U j ω|)≤2*stickRemaining U k ω := by
    calc
      _ ≤ ∑ j∈Ico k m,(roundBlock U n j ω+stickBlock U j ω) := by
        apply sum_le_sum
        intro j _
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (roundBlock_unit_bound U n j hn ω hu).1,
          abs_of_nonneg (stickBlock_bounds U j ω hu).1])
      _ ≤ _ := by
        rw [sum_add_distrib,hA,hP]
        have hd := (roundDelta_path_bound U n k hn ω hu).1
        unfold roundDelta at hd
        linarith [show 0≤(roundRemaining U n m ω:ℝ)/n by positivity,(stickRemaining_bounds U m ω hu).1]
  linarith

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDistance_path_limit (ω : Ω) (hu : ∀ i,U i ω∈Set.Icc (0:ℝ) 1)
    (hmass : (∑' j,stickBlock U j ω)=1) :
    Tendsto (fun n=>roundDistance U n ω) atTop (𝓝 0) := by
  have hR : Tendsto (fun k=>stickRemaining U k ω) atTop (𝓝 0) := by
    have h := (stickBlock_sum_bounds U ω hu).1.hasSum.tendsto_sum_nat
    rw [hmass] at h
    have h' := tendsto_const_nhds (x:=(1:ℝ)) |>.sub h
    simp only [sub_self] at h'
    convert h' using 1
    funext k
    rw [stickBlock_telescoping]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩:=Metric.tendsto_atTop.mp hR (ε/4) (by positivity)
  have htail : 2*stickRemaining U k ω<ε/2 := by
    have h:=hk k le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (stickRemaining_bounds U k ω hu).1] at h
    linarith
  have h_inv : Tendsto (fun n : ℕ=>(k:ℝ)*(k:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have h:=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [div_eq_mul_inv] using h.const_mul ((k:ℝ)*(k:ℝ))
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h_inv (ε/2) (by positivity)
  refine ⟨max N 1,fun n hn=>?_⟩
  have hn0 : 0<n := by omega
  have hhead : (∑ j∈range k,|roundBlock U n j ω-stickBlock U j ω|)≤(k:ℝ)*(k:ℝ)/n := by
    calc
      _ ≤ ∑ j∈range k,(k:ℝ)/n := by
        apply sum_le_sum
        intro j hj
        refine (roundBlock_deterministic_error U n j hn0 ω hu).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
      _ = _ := by simp [div_eq_mul_inv,mul_assoc]
  have hx:=hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (roundDistance_summable U n hn0 ω hu).2.1]
  linarith [roundDistance_head_tail U n k hn0 ω hu]

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_measurable (hU : ∀ i,Measurable (U i)) (n j : ℕ) :
    Measurable (roundRemaining U n j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have h := Nat.measurable_ceil.comp (((measurable_from_nat : Measurable (fun n : ℕ=>(n:ℝ))).comp ih).mul (hU j))
    exact ih.sub h

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundLength_measurable (hU : ∀ i,Measurable (U i)) (n j : ℕ) :
    Measurable (roundLength U n j) :=
  Nat.measurable_ceil.comp ((measurable_from_nat.comp (roundRemaining_measurable U hU n j)).mul (hU j))

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundBlock_measurable (hU : ∀ i,Measurable (U i)) (n j : ℕ) :
    Measurable (roundBlock U n j) :=
  (measurable_from_nat.comp (roundLength_measurable U hU n j)).div_const _

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_real_measurable (hU : ∀ i,Measurable (U i)) (j : ℕ) :
    Measurable (stickRemaining U j) := by
  unfold stickRemaining
  exact Finset.measurable_fun_prod _ (fun i _=>measurable_const.sub (hU i))

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_measurable (hU : ∀ i,Measurable (U i)) (n j : ℕ) :
    Measurable (roundDelta U n j) :=
  (roundRemaining_real_measurable U hU j).sub
    ((measurable_from_nat.comp (roundRemaining_measurable U hU n j)).div_const _)

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundError_measurable (hU : ∀ i,Measurable (U i)) (n j : ℕ) :
    Measurable (fun ω=>|roundBlock U n j ω-stickBlock U j ω|) :=
  continuous_abs.measurable.comp ((roundBlock_measurable U hU n j).sub (stick_measurable U hU j))

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_prefix_congr {Ξ : Type*} (V : ℕ→Ξ→ℝ) (n j : ℕ) (ω : Ω) (ξ : Ξ)
    (h : ∀ i<j,U i ω=V i ξ) :
    roundRemaining U n j ω=roundRemaining V n j ξ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [roundRemaining]
    rw [ih (fun i hi=>h i (Nat.lt_succ_of_lt hi)),h j (Nat.lt_succ_self j)]

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_prefix_congr {Ξ : Type*} (V : ℕ→Ξ→ℝ) (n j : ℕ) (ω : Ω) (ξ : Ξ)
    (h : ∀ i<j,U i ω=V i ξ) :
    roundDelta U n j ω=roundDelta V n j ξ := by
  unfold roundDelta stickRemaining
  rw [roundRemaining_prefix_congr U V n j ω ξ h]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

/-- The true remainder difference is a measurable function solely of past
uniforms, and therefore independent of the next fresh uniform. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_independent_next (hU : ∀ i,Measurable (U i)) (hInd : iIndepFun U μ)
    (n j : ℕ) : IndepFun (roundDelta U n j) (U j) μ := by
  let S := range j
  let T : Finset ℕ := {j}
  let V : ℕ→(S→ℝ)→ℝ := fun i v=>if hi : i∈S then v ⟨i,hi⟩ else 0
  have hV : ∀ i,Measurable (V i) := by
    intro i
    by_cases hi : i∈S
    · simpa [V,hi] using (measurable_pi_apply (⟨i,hi⟩ : S) : Measurable (fun v : S→ℝ=>v ⟨i,hi⟩))
    · simp [V,hi]
  have hST : Disjoint S T := by simp [S,T]
  let G : (T→ℝ)→ℝ := fun v=>v ⟨j,by simp [T]⟩
  have hG : Measurable G := measurable_pi_apply _
  have hi := (hInd.indepFun_finset S T hST hU).comp (roundDelta_measurable V hV n j) hG
  have he : (roundDelta V n j ∘ fun ω (i : S)=>U i.val ω)=roundDelta U n j := by
    funext ω
    apply roundDelta_prefix_congr V U n j (fun i : S=>U i.val ω) ω
    intro i hi
    have hm : i∈S := mem_range.mpr hi
    simp [V,hm]
  rw [he] at hi
  exact hi

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem round_integrable_bounded [IsProbabilityMeasure μ] {f : Ω→ℝ} (hf : Measurable f)
    {c : ℝ} (h : ∀ᵐ ω ∂μ, f ω∈Set.Icc (0:ℝ) c) : Integrable f μ := by
  apply (integrable_const c).mono' hf.aestronglyMeasurable
  filter_upwards [h] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_integrable [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (n j : ℕ) (hn : 0<n) :
    Integrable (roundDelta U n j) μ := by
  apply round_integrable_bounded (roundDelta_measurable U hU n j) (c:=1)
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  exact roundDelta_unit_bound U n j hn ω hu

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundUniform_mean (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (j : ℕ) :
    ∫ ω,U j ω ∂μ=1/2 := by
  have h:=stick_single_moment U hU hLaw 1 one_pos j
  norm_num [Real.rpow_one] at h ⊢
  exact h

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundComplement_mean (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (j : ℕ) :
    ∫ ω,1-U j ω ∂μ=1/2 := by
  have h:=stick_complement_moment U hU hLaw 1 one_pos j
  norm_num [Real.rpow_one] at h ⊢
  exact h

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_times_uniform_integrable [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (n j : ℕ) (hn : 0<n) :
    Integrable (fun ω=>U j ω*roundDelta U n j ω) μ := by
  apply round_integrable_bounded ((hU j).mul (roundDelta_measurable U hU n j)) (c:=1)
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  have hd := roundDelta_unit_bound U n j hn ω hu
  exact ⟨mul_nonneg (hu j).1 hd.1,by
    nlinarith [mul_le_mul_of_nonneg_right (hu j).2 hd.1,hd.2]⟩

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_times_uniform_mean (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) (n j : ℕ) :
    ∫ ω,U j ω*roundDelta U n j ω ∂μ=(1/2:ℝ)*(∫ ω,roundDelta U n j ω ∂μ) := by
  rw [(roundDelta_independent_next U hU hInd n j).symm.integral_fun_mul_eq_mul_integral
    (hU j).aestronglyMeasurable (roundDelta_measurable U hU n j).aestronglyMeasurable,
    roundUniform_mean U hU hLaw]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDelta_mean_bound [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) (n j : ℕ) (hn : 0<n) :
    ∫ ω,roundDelta U n j ω ∂μ≤2/(n:ℝ) := by
  induction j with
  | zero =>
    have he : (fun ω=>roundDelta U n 0 ω)=(fun _ : Ω=>(0:ℝ)) := funext (roundDelta_zero U n hn)
    rw [he,integral_zero]
    positivity
  | succ j ih =>
    have hi := roundDelta_integrable U hU hLaw n j hn
    have hi' := roundDelta_times_uniform_integrable U hU hLaw n j hn
    have h := integral_mono_ae (roundDelta_integrable U hU hLaw n (j+1) hn)
      ((hi.sub hi').add (integrable_const (1/(n:ℝ)))) (show ∀ᵐ ω ∂μ,
        roundDelta U n (j+1) ω≤roundDelta U n j ω-U j ω*roundDelta U n j ω+1/(n:ℝ) by
          filter_upwards [stick_ae_unit U hU hLaw] with ω hu
          rw [roundDelta_succ U n j hn ω (hu j).2]
          have he := (roundEpsilon_bounds U n j ω (hu j).1).2.le
          linarith [div_le_div_of_nonneg_right he (show 0≤(n:ℝ) by positivity)])
    rw [integral_add' (hi.sub hi') (integrable_const _),integral_sub' hi hi',
      roundDelta_times_uniform_mean U hU hLaw hInd,integral_const,probReal_univ,one_smul] at h
    simp only [div_eq_mul_inv] at h ih ⊢
    linarith

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundError_integrable [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (n j : ℕ) (hn : 0<n) :
    Integrable (fun ω=>|roundBlock U n j ω-stickBlock U j ω|) μ := by
  apply round_integrable_bounded (roundError_measurable U hU n j) (c:=2)
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  refine ⟨abs_nonneg _,(abs_sub _ _).trans ?_⟩
  rw [abs_of_nonneg (roundBlock_unit_bound U n j hn ω hu).1,
    abs_of_nonneg (stickBlock_bounds U j ω hu).1]
  linarith [(roundBlock_unit_bound U n j hn ω hu).2,(stickBlock_bounds U j ω hu).2]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundError_mean_bound [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) (n j : ℕ) (hn : 0<n) :
    ∫ ω,|roundBlock U n j ω-stickBlock U j ω| ∂μ≤2/(n:ℝ) := by
  have hi:=roundDelta_times_uniform_integrable U hU hLaw n j hn
  have h := integral_mono_ae (roundError_integrable U hU hLaw n j hn)
      (hi.add (integrable_const (1/(n:ℝ)))) (show ∀ᵐ ω ∂μ,
        |roundBlock U n j ω-stickBlock U j ω|≤U j ω*roundDelta U n j ω+1/(n:ℝ) by
          filter_upwards [stick_ae_unit U hU hLaw] with ω hu
          exact roundBlock_error_bound U n j hn ω hu)
  rw [integral_add' hi (integrable_const _),roundDelta_times_uniform_mean U hU hLaw hInd,
    integral_const,probReal_univ,one_smul] at h
  have ih := roundDelta_mean_bound U hU hLaw hInd n j hn
  simp only [div_eq_mul_inv] at h ih ⊢
  linarith

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_mean (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) (j : ℕ) :
    ∫ ω,stickRemaining U j ω ∂μ=(1/2:ℝ)^j := by
  have hfin : iIndepFun (fun i : Fin j=>U i.val) μ := hInd.precomp Fin.val_injective
  calc
    _ = ∫ ω,∏ i : Fin j,(1-U i.val ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [stickRemaining]
      exact (Fin.prod_univ_eq_prod_range (fun i : ℕ=>1-U i ω) j).symm
    _ = ∏ i : Fin j,∫ ω,1-U i.val ω ∂μ :=
      hfin.integral_fun_prod_comp (fun i=>(hU i.val).aemeasurable)
        (fun _=> (measurable_const.sub measurable_id).aestronglyMeasurable)
    _ = _ := by simp [roundComplement_mean U hU hLaw]

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundRemaining_integrable [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (j : ℕ) :
    Integrable (stickRemaining U j) μ := by
  apply round_integrable_bounded (roundRemaining_real_measurable U hU j) (c:=1)
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  exact stickRemaining_bounds U j ω hu

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDistance_integrable [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (n : ℕ) (hn : 0<n) :
    Integrable (roundDistance U n) μ := by
  have hlim : ∀ᵐ ω ∂μ, Tendsto
      (fun k=>∑ j∈range k,|roundBlock U n j ω-stickBlock U j ω|) atTop (𝓝 (roundDistance U n ω)) := by
    filter_upwards [stick_ae_unit U hU hLaw] with ω hu
    exact (roundDistance_summable U n hn ω hu).1.hasSum.tendsto_sum_nat
  have hm : AEStronglyMeasurable (roundDistance U n) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop _ hlim
    intro k
    exact (Finset.measurable_fun_sum _ (fun j _=>roundError_measurable U hU n j)).aestronglyMeasurable
  apply (integrable_const (2:ℝ)).mono' hm
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  have h := (roundDistance_summable U n hn ω hu).2
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-- True almost-sure convergence of the full sequence of actual rounded
integer sticks to the continuous iid uniform sticks. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDistance_ae_limit [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    ∀ᵐ ω ∂μ,Tendsto (fun n=>roundDistance U n ω) atTop (𝓝 0) := by
  filter_upwards [stick_ae_unit U hU hLaw,stickBreaking_mass_one_ae U hU hLaw hInd] with ω hu hm
  exact roundDistance_path_limit U ω hu hm

/-- Genuine quantitative expectation bound on the full infinite absolute
difference of the two actual sequences on the same iid probability space. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDistance_mean_bound [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n k : ℕ) (hn : 0<n) :
    ∫ ω,roundDistance U n ω ∂μ≤2*(k:ℝ)/n+2*(1/2:ℝ)^k := by
  have hi : ∀ j∈range k, Integrable (fun ω=>|roundBlock U n j ω-stickBlock U j ω|) μ :=
    fun j _=>roundError_integrable U hU hLaw n j hn
  have hr := (roundRemaining_integrable U hU hLaw k).const_mul 2
  have h := integral_mono_ae (roundDistance_integrable U hU hLaw n hn)
    ((integrable_finset_sum _ hi).add hr) (show ∀ᵐ ω ∂μ,roundDistance U n ω≤
      (∑ j∈range k,|roundBlock U n j ω-stickBlock U j ω|)+2*stickRemaining U k ω by
        filter_upwards [stick_ae_unit U hU hLaw] with ω hu
        exact roundDistance_head_tail U n k hn ω hu)
  rw [integral_add' (integrable_finset_sum _ hi) hr,integral_finset_sum _ hi,
    integral_const_mul,roundRemaining_mean U hU hLaw hInd] at h
  have hsum : ∑ j∈range k,(∫ ω,|roundBlock U n j ω-stickBlock U j ω| ∂μ)≤
      ∑ _j∈range k,2/(n:ℝ) :=
    sum_le_sum (fun j _=>roundError_mean_bound U hU hLaw hInd n j hn)
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  have hc : (k:ℝ)*(2/(n:ℝ))=2*(k:ℝ)/n := by ring
  rw [hc] at hsum
  linarith

/-- Taking the ceiling of the binary logarithm gives the stated
O(log n / n) example, with an explicit eventual constant. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundDistance_mean_log_rate [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    (fun n : ℕ=>∫ ω,roundDistance U n ω ∂μ) =O[atTop]
      (fun n : ℕ=>Real.log (n:ℝ)/(n:ℝ)) := by
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  apply Asymptotics.IsBigO.of_bound (6/Real.log (2:ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn0 : 0<n := by omega
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn0
  have hl : Real.log (2:ℝ)≤Real.log (n:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  let x : ℝ := Real.log (n:ℝ)/Real.log (2:ℝ)
  let k : ℕ := ⌈x⌉₊
  have hx : 1≤x := (le_div_iff₀ hlog).mpr (by simpa using hl)
  have hk₁ : x≤(k:ℝ) := Nat.le_ceil x
  have hk₂ : (k:ℝ)<x+1 := Nat.ceil_lt_add_one (by linarith)
  have heq : (1/2:ℝ)^x=1/(n:ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : 0<(1/2:ℝ))]
    have he : Real.log (1/2:ℝ) = -Real.log (2:ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    rw [he]
    have h : -Real.log (2:ℝ)*x = -Real.log (n:ℝ) := by
      unfold x
      field_simp [hlog.ne']
    rw [h,Real.exp_neg,Real.exp_log hn',one_div]
  have ht : (1/2:ℝ)^k≤1/(n:ℝ) := by
    rw [←Real.rpow_natCast,←heq]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk₁
  have hnonneg : 0≤∫ ω,roundDistance U n ω ∂μ :=
    integral_nonneg (fun ω=>show 0≤roundDistance U n ω from tsum_nonneg (fun _=>abs_nonneg _))
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (div_nonneg (hlog.le.trans hl) hn'.le)]
  have h := roundDistance_mean_bound U hU hLaw hInd n k hn0
  have h' : (∫ ω,roundDistance U n ω ∂μ)≤6*x/n := by
    have hk : 2*(k:ℝ)≤4*x := by linarith
    have h₁:=div_le_div_of_nonneg_right hk hn'.le
    have h₂ : 2/(n:ℝ)≤2*x/n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      linarith
    have h₃ := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)
    simp only [div_eq_mul_inv] at h h₁ h₂ h₃ ⊢
    nlinarith only [h,h₁,h₂,h₃]
  exact h'.trans_eq (by unfold x; ring)

/-- Genuine one-step distribution of the integer ceiling under the actual
continuous open-unit-interval uniform law. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundCeil_uniform (m l : ℕ) (hl : 0<l) (hm : l≤m) :
    stickUnitUniform {x | ⌈(m:ℝ)*x⌉₊=l}=ENNReal.ofReal (1/(m:ℝ)) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hL : 0≤((l-1:ℕ):ℝ)/(m:ℝ) := by positivity
  have hR : (l:ℝ)/(m:ℝ)≤1 := (div_le_one hm').mpr (by exact_mod_cast hm)
  have hceil : Measurable (fun x : ℝ=>⌈(m:ℝ)*x⌉₊) :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  have hs : MeasurableSet {x : ℝ | ⌈(m:ℝ)*x⌉₊=l} := hceil (measurableSet_singleton l)
  rw [stickUnitUniform,Measure.restrict_apply hs]
  let C : Set ℝ := {x : ℝ | ⌈(m:ℝ)*x⌉₊=l} ∩ Set.Ioo (0:ℝ) 1
  change volume C = _
  have he : C =ᵐ[volume] Set.Ioc (((l-1:ℕ):ℝ)/(m:ℝ)) ((l:ℝ)/(m:ℝ)) := by
    filter_upwards [volume.ae_ne (1:ℝ)] with x hx
    apply propext
    change (⌈(m:ℝ)*x⌉₊=l ∧ 0<x ∧ x<1) ↔
      ((l-1:ℕ):ℝ)/(m:ℝ)<x ∧ x≤(l:ℝ)/(m:ℝ)
    have hc : ⌈(m:ℝ)*x⌉₊=l ↔ l-1<⌈(m:ℝ)*x⌉₊ ∧ ⌈(m:ℝ)*x⌉₊≤l := by omega
    rw [hc,Nat.lt_ceil,Nat.ceil_le]
    rw [div_lt_iff₀ hm',le_div_iff₀ hm']
    constructor
    · rintro ⟨⟨h₁,h₂⟩,_,_⟩
      simpa only [mul_comm] using And.intro h₁ h₂
    · rintro ⟨h₁,h₂⟩
      have hpos : 0<x := by
        have h := (div_lt_iff₀ hm').mpr h₁
        exact hL.trans_lt h
      have hle : x≤1 := ((le_div_iff₀ hm').mpr h₂).trans hR
      exact ⟨⟨by simpa only [mul_comm] using h₁,by simpa only [mul_comm] using h₂⟩,
        hpos,lt_of_le_of_ne hle hx⟩
  rw [measure_congr he,Real.volume_Ioc]
  congr 1
  rw [←sub_div,Nat.cast_sub (by omega : 1≤l),Nat.cast_one]
  ring

/-- Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundCeil_event (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (j m l : ℕ) (hl : 0<l) (hm : l≤m) :
    μ {ω | ⌈(m:ℝ)*U j ω⌉₊=l}=ENNReal.ofReal (1/(m:ℝ)) := by
  have hceil : Measurable (fun x : ℝ=>⌈(m:ℝ)*x⌉₊) :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  have hs : MeasurableSet {x : ℝ | ⌈(m:ℝ)*x⌉₊=l} := hceil (measurableSet_singleton l)
  have h := Measure.map_apply (μ:=μ) (hU j) hs
  rw [hLaw j,roundCeil_uniform m l hl hm] at h
  exact h.symm

/-- The actual fresh uniform at step j is independent of the entire
measurable finite prefix, not just of an asserted transition kernel. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundUniform_indep_prefix (hU : ∀ i,Measurable (U i)) (hInd : iIndepFun U μ) (j : ℕ) :
    IndepFun (fun ω (i : (range j : Finset ℕ))=>U i.val ω) (U j) μ := by
  let T : Finset ℕ := {j}
  let G : (T→ℝ)→ℝ := fun v=>v ⟨j,by simp [T]⟩
  have hG : Measurable G := measurable_pi_apply _
  exact (hInd.indepFun_finset (range j) T (by simp [T]) hU).comp measurable_id hG

/-- True conditional kernel on every measurable complete-prefix event
where the remaining label count is fixed to m. No hidden independence of
the remaining count and the same fresh uniform is assumed. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundLength_given_prefix (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) (n j m l : ℕ)
    (hl : 0<l) (hm : l≤m) (A : Set (↥(range j) → ℝ)) (hA : MeasurableSet A)
    (hrem : ∀ ω : Ω, (fun i : ↥(range j)=>U i.val ω) ∈ A → roundRemaining U n j ω=m) :
    μ {ω | (fun i : (range j : Finset ℕ)=>U i.val ω)∈A ∧ roundLength U n j ω=l}=
      μ {ω | (fun i : (range j : Finset ℕ)=>U i.val ω)∈A}*ENNReal.ofReal (1/(m:ℝ)) := by
  have hceil : Measurable (fun x : ℝ=>⌈(m:ℝ)*x⌉₊) :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  have hs : MeasurableSet {x : ℝ | ⌈(m:ℝ)*x⌉₊=l} := hceil (measurableSet_singleton l)
  have h := (roundUniform_indep_prefix U hU hInd j).measure_inter_preimage_eq_mul A _ hA hs
  have he : {ω | (fun i : (range j : Finset ℕ)=>U i.val ω)∈A ∧ roundLength U n j ω=l}=
      ((fun ω (i : (range j : Finset ℕ))=>U i.val ω) ⁻¹' A ∩
        U j ⁻¹' {x : ℝ | ⌈(m:ℝ)*x⌉₊=l}) := by
    ext ω
    change (_ ∧ roundLength U n j ω=l) ↔ (_ ∧ ⌈(m:ℝ)*U j ω⌉₊=l)
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨ha,?_⟩
      simpa [roundLength,hrem ω ha] using hb
    · rintro ⟨ha,hb⟩
      exact ⟨ha,by simpa [roundLength,hrem ω ha] using hb⟩
  rw [he,h]
  exact congrArg (fun z=>μ {ω | (fun i : (range j : Finset ℕ)=>U i.val ω)∈A}*z)
    (roundCeil_event U hU hLaw j m l hl hm)

omit [MeasurableSpace Ω] in
/-- At the absorbing zero remainder the actual ceiling length vanishes. Math Workspace anchor: h-109c0f6949e62d9c -/
theorem roundLength_stop (n j : ℕ) (ω : Ω) (h : roundRemaining U n j ω=0) :
    roundLength U n j ω=0 ∧ roundRemaining U n (j+1) ω=0 := by
  simp [roundLength,roundRemaining_succ,h]

end
end MathLibrary.AnalyticCombinatorics
