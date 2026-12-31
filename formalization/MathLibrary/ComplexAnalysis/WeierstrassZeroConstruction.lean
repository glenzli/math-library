import MathLibrary.ComplexAnalysis.NormalInfiniteProducts
import MathLibrary.ComplexAnalysis.WeierstrassElementaryRemainder
import Mathlib.Data.Set.Card

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Math Workspace anchor: h-1f6bb882a658975e -/
def EscapingZeroSequence (a : ℕ→ℂ) : Prop :=
  ∀ R : ℝ, Set.Finite {n | ‖a n‖≤R}

private theorem escapingZero_eventually (a : ℕ→ℂ) (ha : EscapingZeroSequence a) (R : ℝ) :
    ∀ᶠ n in atTop, R<‖a n‖ := by
  obtain ⟨N,hN⟩ := (ha R).bddAbove
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  by_contra! hn'
  have h := hN hn'
  omega

/-- Math Workspace anchor: h-1f6bb882a658975e -/
def weierstrassZeroDeviation (a : ℕ→ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  weierstrassElementaryFactor (n+1) (z/a n) - 1

/-- Math Workspace anchor: h-1f6bb882a658975e -/
def weierstrassZeroProduct (a : ℕ→ℂ) (z : ℂ) : ℂ :=
  normalProductLimit (weierstrassZeroDeviation a) z

/-- Math Workspace anchor: h-1f6bb882a658975e -/
theorem weierstrassZeroProduct_formula (a : ℕ→ℂ) (z : ℂ) :
    weierstrassZeroProduct a z =
      ∏' n : ℕ, weierstrassElementaryFactor (n+1) (z/a n) := by
  simp [weierstrassZeroProduct,normalProductLimit,weierstrassZeroDeviation]

private theorem zeroDeviation_entire (a : ℕ→ℂ) (n : ℕ) :
    Differentiable ℂ (weierstrassZeroDeviation a n) := by
  unfold weierstrassZeroDeviation
  exact ((weierstrassElementaryFactor_entire (n+1)).comp
    (differentiable_id.div_const _)).sub_const 1

/-- Math Workspace anchor: h-1f6bb882a658975e -/
theorem weierstrassZero_normal (a : ℕ→ℂ) (ha : EscapingZeroSequence a) :
    NormallySummableDeviation univ (weierstrassZeroDeviation a) := by
  intro K hK hn hKU
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
  let R := ‖x‖ + 1
  have hR : 0<R := by dsimp [R]; positivity
  have hbound : ∀ z∈K, ‖z‖≤R := fun z hz => (hmax hz).trans (by dsimp [R]; linarith)
  have hs : Summable (fun n : ℕ => (2*Real.exp 1)*(1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left _
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [escapingZero_eventually a ha (2*R)] with n hn'
  have hb : ∀ z∈K, ‖z/a n‖≤1/2 := by
    intro z hz
    rw [norm_div,div_le_iff₀ (by linarith)]
    linarith [hbound z hz]
  have hnonneg : 0≤compactDeviationSup (weierstrassZeroDeviation a) K n := by
    have hcont : ContinuousOn (fun z => ‖weierstrassZeroDeviation a n z‖) K :=
      (zeroDeviation_entire a n).continuous.continuousOn.norm
    exact (norm_nonneg _).trans (le_csSup (hK.bddAbove_image hcont) (mem_image_of_mem _ hx))
  rw [Real.norm_eq_abs,abs_of_nonneg hnonneg,compactDeviationSup]
  apply csSup_le (hn.image _)
  rintro y ⟨z,hz,rfl⟩
  have hrem := weierstrassElementaryFactor_remainder_bound (p:=n+1) (hb z hz)
  apply hrem.trans
  have hp : ‖z/a n‖^(n+1+1)≤(1/2:ℝ)^n := by
    calc
      _ ≤ (1/2:ℝ)^(n+1+1) := pow_le_pow_left₀ (norm_nonneg _) (hb z hz) _
      _ = (1/2:ℝ)^n * ((1/2:ℝ)^2) := by rw [← pow_add]
      _ ≤ (1/2:ℝ)^n * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := mul_one _
  have hcoef' : 2*Real.exp 1 / (((n+1:ℕ):ℝ) + 1) ≤ 2*Real.exp 1 := by
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (by linarith [show (0:ℝ)≤((n+1:ℕ):ℝ) by positivity])
  exact mul_le_mul hcoef' hp (by positivity) (by positivity)

private theorem weierstrass_scaled_order (p : ℕ) {a : ℂ} (ha : a≠0) (z : ℂ) :
    analyticOrderAt (fun w => weierstrassElementaryFactor p (w/a)) z =
      if z=a then 1 else 0 := by
  have hg : Differentiable ℂ (fun w : ℂ => w/a) := differentiable_id.div_const a
  have he : AnalyticAt ℂ (fun w : ℂ => w/a) z :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hd : deriv (fun w : ℂ => w/a) z ≠ 0 := by
    simp [deriv_div_const,ha]
  change analyticOrderAt ((weierstrassElementaryFactor p) ∘ (fun w => w/a)) z = _
  rw [analyticOrderAt_comp_of_deriv_ne_zero he hd]
  by_cases h : z=a
  · subst z
    simp [ha,weierstrassElementaryFactor_simple_zero]
  · have hn : z/a ≠ 1 := by
      intro h'
      apply h
      exact (div_eq_iff ha).mp h' |>.trans (one_mul a)
    have hA : AnalyticAt ℂ (weierstrassElementaryFactor p) (z/a) :=
      ((weierstrassElementaryFactor_entire p).differentiableOn.analyticOnNhd isOpen_univ) _ (mem_univ _)
    rw [if_neg h,hA.analyticOrderAt_eq_zero.mpr (fun hzero => hn ((weierstrassElementaryFactor_zero_iff p _).mp hzero))]

private theorem zeroDeviation_nontrivial (a : ℕ→ℂ) (n : ℕ) :
    ¬ EqOn (fun z => 1+weierstrassZeroDeviation a n z) 0 univ := by
  intro h
  have he := h (mem_univ (0:ℂ))
  simp [weierstrassZeroDeviation,weierstrassElementaryFactor,weierstrassElementaryExponent] at he

/-- Math Workspace anchor: h-1f6bb882a658975e -/
theorem weierstrassZeroProduct_convergence (a : ℕ→ℂ) (ha : EscapingZeroSequence a) :
    TendstoLocallyUniformlyOn (fun N z =>
      ∏ n ∈ Finset.range N, weierstrassElementaryFactor (n+1) (z/a n))
      (weierstrassZeroProduct a) atTop univ ∧
    Differentiable ℂ (weierstrassZeroProduct a) := by
  have hu : ∀ n, DifferentiableOn ℂ (weierstrassZeroDeviation a n) univ :=
    fun n => (zeroDeviation_entire a n).differentiableOn
  constructor
  · have he : normalProductPartial (weierstrassZeroDeviation a) = (fun N z =>
        ∏ n ∈ Finset.range N, weierstrassElementaryFactor (n+1) (z/a n)) := by
      funext N z
      simp [normalProductPartial,weierstrassZeroDeviation]
    rw [← he]
    exact normalProduct_locally_uniform isOpen_univ hu (weierstrassZero_normal a ha)
  · exact differentiableOn_univ.mp (normalProduct_holomorphic isOpen_univ hu (weierstrassZero_normal a ha))

/-- Math Workspace anchor: h-1f6bb882a658975e -/
theorem weierstrassZeroProduct_at_zero (a : ℕ→ℂ) :
    weierstrassZeroProduct a 0 = 1 := by
  rw [weierstrassZeroProduct_formula]
  simp [weierstrassElementaryFactor,weierstrassElementaryExponent]

/-- Math Workspace anchor: h-1f6bb882a658975e -/
theorem weierstrassZeroProduct_order (a : ℕ→ℂ) (ha : EscapingZeroSequence a)
    (hn : ∀ n, a n≠0) (z : ℂ) :
    analyticOrderAt (weierstrassZeroProduct a) z = ({n | a n=z}.ncard : ℕ∞) := by
  classical
  have hu : ∀ n, DifferentiableOn ℂ (weierstrassZeroDeviation a n) univ :=
    fun n => (zeroDeviation_entire a n).differentiableOn
  obtain ⟨N,hN,horder,_,_⟩ := normalProduct_zero_orders isOpen_univ isConnected_univ hu
    (zeroDeviation_nontrivial a) (weierstrassZero_normal a ha) (mem_univ z)
  have hs : ({n | a n=z} : Set ℕ).Finite :=
    (ha ‖z‖).subset (fun n h => by simp only [mem_setOf_eq] at h ⊢; rw [h])
  let t := (Finset.range N).filter (fun n => a n=z)
  have ht : hs.toFinset=t := by
    ext n
    simp only [Set.Finite.mem_toFinset,mem_setOf_eq,t,Finset.mem_filter,Finset.mem_range]
    refine ⟨fun h=>⟨?_,h⟩,fun h=>h.2⟩
    by_contra! h'
    have hh := hN n h'
    apply hh
    simp [weierstrassZeroDeviation,← h,hn,weierstrassElementaryFactor_zero_iff]
  change analyticOrderAt (normalProductLimit (weierstrassZeroDeviation a)) z = _
  rw [horder,Set.ncard_eq_toFinset_card _ hs,ht]
  have he : ∀ n, (fun w => 1+weierstrassZeroDeviation a n w) =
      (fun w => weierstrassElementaryFactor (n+1) (w/a n)) := by
    intro n; funext w; simp [weierstrassZeroDeviation]
  simp_rw [he,weierstrass_scaled_order _ (hn _)]
  simp [t,eq_comm]

/-- Math Workspace anchor: h-1f6bb882a658975e -/
theorem weierstrassZeroConstruction (a : ℕ→ℂ) (ha : EscapingZeroSequence a)
    (hn : ∀ n, a n≠0) (m : ℕ) :
    Differentiable ℂ (fun z => z^m * weierstrassZeroProduct a z) ∧
    analyticOrderAt (fun z => z^m * weierstrassZeroProduct a z) 0 = (m:ℕ∞) ∧
    ∀ z : ℂ, z≠0 →
      analyticOrderAt (fun z => z^m * weierstrassZeroProduct a z) z = ({n | a n=z}.ncard : ℕ∞) := by
  have hP := (weierstrassZeroProduct_convergence a ha).2
  have hA : ∀ z, AnalyticAt ℂ (weierstrassZeroProduct a) z :=
    fun z => (hP.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  refine ⟨(differentiable_id.pow m).mul hP,?_,?_⟩
  · change analyticOrderAt ((fun z : ℂ => z^m) * weierstrassZeroProduct a) 0 = _
    rw [analyticOrderAt_mul (by fun_prop) (hA _),
      (hA _).analyticOrderAt_eq_zero.mpr (by rw [weierstrassZeroProduct_at_zero]; exact one_ne_zero),
      add_zero]
    change analyticOrderAt ((id : ℂ→ℂ)^m) 0 = _
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_one]
  · intro z hz
    change analyticOrderAt ((fun z : ℂ => z^m) * weierstrassZeroProduct a) z = _
    rw [analyticOrderAt_mul (by fun_prop) (hA z),weierstrassZeroProduct_order a ha hn,
      (show analyticOrderAt (fun w : ℂ => w^m) z=0 from
        (show AnalyticAt ℂ (fun w : ℂ => w^m) z from by fun_prop).analyticOrderAt_eq_zero.mpr (pow_ne_zero _ hz)),
      zero_add]

/-- Math Workspace anchor: h-1f6bb882a658975e -/
theorem weierstrassFiniteConstruction (a : ℕ→ℂ) (N m : ℕ)
    (hn : ∀ n<N, a n≠0) :
    Differentiable ℂ (fun z => z^m * ∏ n ∈ Finset.range N, (1-z/a n)) ∧
    analyticOrderAt (fun z => z^m * ∏ n ∈ Finset.range N, (1-z/a n)) 0 = (m:ℕ∞) ∧
    ∀ z : ℂ, z≠0 → analyticOrderAt
      (fun w => w^m * ∏ n ∈ Finset.range N, (1-w/a n)) z =
        ((Finset.range N).filter (fun n => a n=z)).card := by
  classical
  have hD : Differentiable ℂ (fun z => ∏ n ∈ Finset.range N, (1-z/a n)) := by fun_prop
  have hA : ∀ z, AnalyticAt ℂ (fun w => ∏ n ∈ Finset.range N, (1-w/a n)) z :=
    fun z => (hD.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have horder : ∀ z : ℂ, analyticOrderAt (fun w => ∏ n ∈ Finset.range N, (1-w/a n)) z =
      ∑ n ∈ Finset.range N, if a n=z then (1:ℕ∞) else 0 := by
    intro z
    clear hD hA
    induction N with
    | zero =>
      simp only [Finset.range_zero,Finset.prod_empty,Finset.sum_empty]
      exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z).analyticOrderAt_eq_zero.mpr one_ne_zero
    | succ N ih =>
      have hi := ih (fun n hn' => hn n (by omega))
      have he : (fun w => ∏ n ∈ Finset.range (N+1), (1-w/a n)) =
        (fun w => ∏ n ∈ Finset.range N, (1-w/a n)) * (fun w => 1-w/a N) := by
        funext w
        simp [Finset.prod_range_succ]
      rw [he,analyticOrderAt_mul (by fun_prop) (by fun_prop),hi,Finset.sum_range_succ]
      congr 1
      have hh := weierstrass_scaled_order 0 (hn N (by omega)) z
      simp only [weierstrassElementaryFactor_zero_parameter] at hh
      simpa [eq_comm] using hh
  refine ⟨(differentiable_id.pow m).mul hD,?_,?_⟩
  · change analyticOrderAt ((fun z : ℂ => z^m)*(fun w => ∏ n ∈ Finset.range N, (1-w/a n))) 0 = _
    rw [analyticOrderAt_mul (by fun_prop) (hA _),
      (hA _).analyticOrderAt_eq_zero.mpr (by simp),add_zero]
    change analyticOrderAt ((id : ℂ→ℂ)^m) 0 = _
    rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_one]
  · intro z hz
    change analyticOrderAt ((fun w : ℂ => w^m)*(fun w => ∏ n ∈ Finset.range N, (1-w/a n))) z = _
    rw [analyticOrderAt_mul (by fun_prop) (hA z),horder,
      (show analyticOrderAt (fun w : ℂ => w^m) z=0 from
        (show AnalyticAt ℂ (fun w : ℂ => w^m) z from by fun_prop).analyticOrderAt_eq_zero.mpr (pow_ne_zero _ hz)),
      zero_add]
    simp

end
end MathLibrary.ComplexAnalysis
