import MathLibrary.ApproximationTheory.SparsePowerDistance
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace MathLibrary.ApproximationTheory
open MeasureTheory Set Filter Polynomial
open scoped ENNReal NNReal InnerProductSpace Topology BigOperators
noncomputable section

abbrev MuntzInterval := Set.Icc (0:ℝ) 1
abbrev MuntzContinuous := C(MuntzInterval, ℝ)

def muntzZero : MuntzInterval := ⟨0, by norm_num, by norm_num⟩

def muntzPower (a : ℝ) (ha : 0≤a) : MuntzContinuous :=
  ⟨fun x => (x:ℝ)^a, continuous_subtype_val.rpow_const (fun _ => Or.inr ha)⟩

@[simp] theorem muntzPower_apply (a : ℝ) (ha : 0≤a) (x : MuntzInterval) :
    muntzPower a ha x = (x:ℝ)^a := rfl

def muntzIndicator (a b : ℝ) : SparsePowerL2 :=
  indicatorConstLp 2 (measurableSet_Ioc (a:=a) (b:=b)) (measure_ne_top _ _) 1

theorem muntz_indicator_restrict (a b : MuntzInterval) :
    sparsePowerMeasure.restrict (Ioc (a:ℝ) (b:ℝ)) = volume.restrict (Ioc (a:ℝ) (b:ℝ)) := by
  rw [sparse_power_measure_endpoints, Measure.restrict_restrict_of_subset]
  intro t ht
  exact ⟨a.2.1.trans ht.1.le, ht.2.trans b.2.2⟩

theorem muntz_indicator_norm (a b : MuntzInterval) (hab : (a:ℝ)≤b) :
    ‖muntzIndicator a b‖ = Real.sqrt ((b:ℝ)-a) := by
  unfold muntzIndicator
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  have h : sparsePowerMeasure (Ioc (a:ℝ) (b:ℝ)) = ENNReal.ofReal ((b:ℝ)-a) := by
    calc
      _ = (sparsePowerMeasure.restrict (Ioc (a:ℝ) (b:ℝ))) univ := (Measure.restrict_apply_univ _).symm
      _ = _ := by rw [muntz_indicator_restrict, Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [measureReal_def,h,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),Real.sqrt_eq_rpow]
  norm_num

theorem muntz_indicator_add (a b c : MuntzInterval) (hab : (a:ℝ)≤b) (hbc : (b:ℝ)≤c) :
    muntzIndicator a b + muntzIndicator b c = muntzIndicator a c := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (muntzIndicator a b) (muntzIndicator b c),
    (indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioc (a:=(a:ℝ)) (b:=(b:ℝ)))
      (hμs:=measure_ne_top sparsePowerMeasure _) (c:=(1:ℝ))),
    (indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioc (a:=(b:ℝ)) (b:=(c:ℝ)))
      (hμs:=measure_ne_top sparsePowerMeasure _) (c:=(1:ℝ))),
    (indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioc (a:=(a:ℝ)) (b:=(c:ℝ)))
      (hμs:=measure_ne_top sparsePowerMeasure _) (c:=(1:ℝ)))] with t h hab' hbc' hac'
  change (muntzIndicator a b + muntzIndicator b c) t =
    muntzIndicator a b t + muntzIndicator b c t at h
  change (muntzIndicator a b) t = _ at hab'
  change (muntzIndicator b c) t = _ at hbc'
  change (muntzIndicator a c) t = _ at hac'
  rw [h,hab',hbc',hac']
  by_cases ht : t≤(b:ℝ)
  · by_cases hl : (a:ℝ)<t
    · rw [indicator_of_mem (show t∈Ioc (a:ℝ) (b:ℝ) from ⟨hl,ht⟩), indicator_of_notMem (show t∉Ioc (b:ℝ) (c:ℝ) from fun h => not_lt_of_ge ht h.1), indicator_of_mem (show t∈Ioc (a:ℝ) (c:ℝ) from ⟨hl,ht.trans hbc⟩)]
      simp
    · rw [indicator_of_notMem (show t∉Ioc (a:ℝ) (b:ℝ) from fun h => hl h.1),
        indicator_of_notMem (show t∉Ioc (b:ℝ) (c:ℝ) from fun h => not_lt_of_ge ht h.1),
        indicator_of_notMem (show t∉Ioc (a:ℝ) (c:ℝ) from fun h => hl h.1)]
      simp
  · have hl : (b:ℝ)<t := lt_of_not_ge ht
    have hz : t∉Ioc (a:ℝ) (b:ℝ) := fun h => ht h.2
    by_cases hr : t≤(c:ℝ)
    · rw [indicator_of_notMem hz,indicator_of_mem (show t∈Ioc (b:ℝ) (c:ℝ) from ⟨hl,hr⟩),indicator_of_mem (show t∈Ioc (a:ℝ) (c:ℝ) from ⟨hab.trans_lt hl,hr⟩)]
      simp
    · rw [indicator_of_notMem hz,indicator_of_notMem (show t∉Ioc (b:ℝ) (c:ℝ) from fun h => hr h.2),
        indicator_of_notMem (show t∉Ioc (a:ℝ) (c:ℝ) from fun h => hr h.2)]
      simp

def muntzIntegralValue (h : SparsePowerL2) (x : MuntzInterval) : ℝ :=
  ⟪muntzIndicator muntzZero x, h⟫_ℝ

theorem muntz_integral_value (h : SparsePowerL2) (a b : MuntzInterval) (hab : (a:ℝ)≤b) :
    ⟪muntzIndicator a b,h⟫_ℝ = ∫ t in (a:ℝ)..(b:ℝ), h t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab,← muntz_indicator_restrict]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have hh : (muntzIndicator a b : ℝ→ℝ) =ᵐ[sparsePowerMeasure] (Ioc (a:ℝ) (b:ℝ)).indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [hh] with t ht
  rw [ht]
  by_cases hp : t∈Ioc (a:ℝ) (b:ℝ)
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    change h t * 1 = h t
    ring
  · simp [hp]

/-- Math Workspace anchor: h-d65e875817d360c5
实际 Lebesgue L² 的积分算子 I、点态 √x 与两点 √|x−y| 界、连续性及一致范数界。 -/
theorem muntz_integral_holder (h : SparsePowerL2) (a b : MuntzInterval) :
    |muntzIntegralValue h b-muntzIntegralValue h a| ≤
      Real.sqrt |(b:ℝ)-a| * ‖h‖ := by
  have haux (a b : MuntzInterval) (hab : (a:ℝ)≤b) :
      |muntzIntegralValue h b-muntzIntegralValue h a| ≤
        Real.sqrt |(b:ℝ)-a| * ‖h‖ := by
    have H := muntz_indicator_add muntzZero a b a.2.1 hab
    unfold muntzIntegralValue
    rw [← H,inner_add_left,add_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr hab),← muntz_indicator_norm a b hab]
    exact abs_real_inner_le_norm _ _
  rcases le_total (a:ℝ) (b:ℝ) with hab|hba
  · exact haux a b hab
  · rw [abs_sub_comm (muntzIntegralValue h b),abs_sub_comm (b:ℝ)]
    exact haux b a hba

def muntzIntegral (h : SparsePowerL2) : MuntzContinuous := by
  refine ⟨muntzIntegralValue h,?_⟩
  rw [Metric.continuous_iff]
  intro a ε he
  let δ : ℝ := (ε/(‖h‖+1))^2
  have hpos : 0<ε/(‖h‖+1) := div_pos he (by positivity)
  refine ⟨δ,by dsimp [δ]; positivity, ?_⟩
  intro b hb
  rw [Subtype.dist_eq,Real.dist_eq] at hb
  rw [Real.dist_eq]
  have hs : Real.sqrt |(b:ℝ)-a| < ε/(‖h‖+1) := by
    apply (Real.sqrt_lt (abs_nonneg _) hpos.le).mpr
    simpa [δ] using hb
  have hd := muntz_integral_holder h a b
  have hc : Real.sqrt |(b:ℝ)-a| * ‖h‖ < ε := by
    have hm := mul_lt_mul_of_pos_right hs (show 0<‖h‖+1 by positivity)
    rw [div_mul_cancel₀ _ (by positivity : ‖h‖+1≠0)] at hm
    nlinarith [Real.sqrt_nonneg |(b:ℝ)-a|]
  exact hd.trans_lt hc

@[simp] theorem muntzIntegral_apply (h : SparsePowerL2) (x : MuntzInterval) :
    muntzIntegral h x = muntzIntegralValue h x := rfl

theorem muntz_integral_zero (h : SparsePowerL2) : muntzIntegral h muntzZero=0 := by
  rw [muntzIntegral_apply,muntzIntegralValue,muntz_integral_value h muntzZero muntzZero le_rfl]
  simp

theorem muntz_integral_point_bound (h : SparsePowerL2) (x : MuntzInterval) :
    |muntzIntegral h x|≤Real.sqrt (x:ℝ)*‖h‖ := by
  change |⟪muntzIndicator muntzZero x,h⟫_ℝ|≤_
  calc
    _ ≤ ‖muntzIndicator muntzZero x‖ * ‖h‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [muntz_indicator_norm muntzZero x x.2.1]; simp [muntzZero]

theorem muntz_integral_norm (h : SparsePowerL2) : ‖muntzIntegral h‖≤‖h‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  rw [Real.norm_eq_abs]
  exact (muntz_integral_point_bound h x).trans (by
    have hx : Real.sqrt (x:ℝ)≤1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt x.2.2
    nlinarith [mul_le_mul_of_nonneg_right hx (norm_nonneg h)])

def muntzIntegralLinear : SparsePowerL2 →L[ℝ] MuntzContinuous :=
  LinearMap.mkContinuous
    { toFun := muntzIntegral
      map_add' := by intro h g; ext x; simp [muntzIntegralValue, inner_add_right]
      map_smul' := by intro r h; ext x; simp [muntzIntegralValue, real_inner_smul_right,smul_eq_mul] }
    1 (by intro h; simpa using muntz_integral_norm h)

theorem muntz_integral_power (a : ℝ) (ha : 1/2<a) :
    muntzIntegral (sparsePower (a-1) (by linarith)) = (1/a) • muntzPower a (by linarith) := by
  ext x
  rw [muntzIntegral_apply,muntzIntegralValue,muntz_integral_value _ muntzZero x x.2.1]
  have hh : (∫ t in (0:ℝ)..(x:ℝ), (sparsePower (a-1) (by linarith)) t) =
      ∫ t in (0:ℝ)..(x:ℝ), t^(a-1) := by
    simp only [intervalIntegral.integral_of_le x.2.1]
    have hr := muntz_indicator_restrict muntzZero x
    change sparsePowerMeasure.restrict (Ioc 0 (x:ℝ)) = volume.restrict (Ioc 0 (x:ℝ)) at hr
    rw [← hr]
    apply integral_congr_ae
    exact ae_restrict_of_ae (sparsePower_ae (a-1) (by linarith))
  change (∫ t in (0:ℝ)..(x:ℝ), (sparsePower (a-1) (by linarith)) t) = (1/a)*((x:ℝ)^a)
  rw [hh,integral_rpow (Or.inl (by linarith : -1<a-1))]
  rw [sub_add_cancel,Real.zero_rpow (by linarith : a≠0),sub_zero]
  ring

def muntzFiniteSpace {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i, 0≤a i) : Submodule ℝ MuntzContinuous :=
  Submodule.span ℝ (range (fun i => muntzPower (a i) (ha i)))

def muntzSpace (a : ℕ→ℝ) (ha : ∀ i, 0≤a i) : Submodule ℝ MuntzContinuous :=
  Submodule.span ℝ (range (fun i => muntzPower (a i) (ha i)))

def muntzZeroSpace : Submodule ℝ MuntzContinuous where
  carrier := {f | f muntzZero=0}
  zero_mem' := rfl
  add_mem' := by intro f g hf hg; change f muntzZero=0 at hf; change g muntzZero=0 at hg; change f muntzZero+g muntzZero=0; rw [hf,hg,add_zero]
  smul_mem' := by intro r f hf; change f muntzZero=0 at hf; change r*f muntzZero=0; rw [hf,mul_zero]

/-- Math Workspace anchor: h-a04c9086275abf38
真实 C₀[0,1] 是实际连续函数范数空间的闭子空间，零点求值为零；所有正幂组合包含其中。 -/
theorem muntz_zeroSpace_closed : IsClosed (muntzZeroSpace : Set MuntzContinuous) := by
  exact isClosed_eq (continuous_eval_const muntzZero) continuous_const

theorem muntz_space_zero (a : ℕ→ℝ) (ha : ∀ j, 0<a j) :
    muntzSpace a (fun j => (ha j).le) ≤ muntzZeroSpace := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change (0:ℝ)^(a j)=0
  exact Real.zero_rpow (ha j).ne'

private theorem muntz_proj_distance (U : Submodule ℝ SparsePowerL2) [U.HasOrthogonalProjection]
    (z : SparsePowerL2) : ‖z-U.starProjection z‖=Metric.infDist z (U:Set SparsePowerL2) := by
  rw [← dist_eq_norm]
  apply le_antisymm
  · apply (Metric.le_infDist ⟨_,U.starProjection_apply_mem z⟩).mpr
    intro u hu
    rw [dist_eq_norm,dist_eq_norm]
    have horth := U.starProjection_inner_eq_zero z (U.starProjection z-u)
      (U.sub_mem (U.starProjection_apply_mem z) hu)
    have heq : z-u=(z-U.starProjection z)+(U.starProjection z-u) := by abel
    rw [heq]
    have h := norm_add_sq_real (z-U.starProjection z) (U.starProjection z-u)
    rw [horth] at h
    nlinarith [norm_nonneg (z-U.starProjection z),norm_nonneg ((z-U.starProjection z)+(U.starProjection z-u))]
  · exact Metric.infDist_le_dist_of_mem (U.starProjection_apply_mem z)

/-- Math Workspace anchor: h-10be39dd2e1651d0
所有 q>1/2、有限互异 λ_j>1/2 的实际连续幂组合存在积分投影逼近，实现精确乘积一致上界。 -/
theorem muntz_finite_integrated_bound {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i, 1/2<a i)
    (hinj : Function.Injective a) (q : ℝ) (hq : 1/2<q) :
    ∃ p ∈ muntzFiniteSpace a (fun i => by linarith [ha i]),
      ‖muntzPower q (by linarith)-p‖ ≤
        q/Real.sqrt (2*q-1) * ∏ i, |(q-a i)/(q+a i-1)| := by
  let b : Fin n→ℝ := fun i => a i-1
  have hb (i : Fin n) : -(1/2:ℝ)<b i := by dsimp [b]; linarith [ha i]
  let U := sparsePowerSpace b hb
  haveI : FiniteDimensional ℝ U := by
    unfold U sparsePowerSpace
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let z := sparsePower (q-1) (by linarith)
  let v := U.starProjection z
  let p := q • muntzIntegralLinear v
  have hv : v∈U := U.starProjection_apply_mem z
  have hv' : ∃ c : Fin n→ℝ, ∑ i, c i • sparsePower (b i) (hb i) = v :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  obtain ⟨c,hc⟩ := hv'
  have hmem : p∈muntzFiniteSpace a (fun i => by linarith [ha i]) := by
    dsimp [p]
    apply Submodule.smul_mem
    rw [← hc,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    have hi : muntzIntegralLinear (sparsePower (b i) (hb i)) = (1/a i) • muntzPower (a i) (by linarith [ha i]) :=
      muntz_integral_power (a i) (ha i)
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  use p,hmem
  have hz : q • muntzIntegralLinear z = muntzPower q (by linarith) := by
    change q • muntzIntegral z = _
    rw [muntz_integral_power q hq,smul_smul,mul_one_div,div_self (by linarith : q≠0),one_smul]
  have he : muntzPower q (by linarith)-p = q • muntzIntegralLinear (z-v) := by
    rw [← hz,map_sub,smul_sub]
  have hbi : Function.Injective b := by intro i j hij; apply hinj; dsimp [b] at hij; linarith
  have hd := sparse_power_distance b hb hbi (q-1) (by linarith)
  have hd' : ‖z-v‖ = (1/Real.sqrt (2*q-1))*∏ i, |(q-a i)/(q+a i-1)| := by
    rw [muntz_proj_distance U z]
    change Metric.infDist (sparsePower (q-1) (by linarith)) (sparsePowerSpace b hb : Set SparsePowerL2) = _
    rw [hd]
    congr 1
    · congr 2; ring
    · apply Finset.prod_congr rfl
      intro i _
      dsimp [b]
      congr 2
      all_goals ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<q)]
  calc
    _ ≤ q*‖z-v‖ := mul_le_mul_of_nonneg_left (muntz_integral_norm (z-v)) (by linarith)
    _ = _ := by rw [hd']; ring

def muntzClip (x : ℝ) : MuntzInterval :=
  ⟨max 0 (min x 1), le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem muntz_clip_eq (x : MuntzInterval) : muntzClip x=x := by
  apply Subtype.ext
  simp [muntzClip,min_eq_left x.2.2,max_eq_right x.2.1]

theorem muntzClip_continuous : Continuous muntzClip :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private theorem muntz_memLp (f : MuntzContinuous) :
    MemLp (fun x : ℝ => f (muntzClip x)) 2 sparsePowerMeasure :=
  MemLp.of_bound (f.continuous.comp muntzClip_continuous).aestronglyMeasurable ‖f‖
    (Eventually.of_forall (fun _ => f.norm_coe_le_norm _))

def muntzL2 (f : MuntzContinuous) : SparsePowerL2 := (muntz_memLp f).toLp _

theorem muntzL2_ae (f : MuntzContinuous) :
    (muntzL2 f : ℝ→ℝ) =ᵐ[sparsePowerMeasure] (fun x => f (muntzClip x)) :=
  (muntz_memLp f).coeFn_toLp

theorem muntz_L2_norm (f : MuntzContinuous) : ‖muntzL2 f‖≤‖f‖ := by
  have h : ∀ᵐ x ∂sparsePowerMeasure, ‖muntzL2 f x‖≤‖f‖ := by
    filter_upwards [muntzL2_ae f] with x hx
    rw [hx]
    exact f.norm_coe_le_norm _
  have hb := Lp.norm_le_of_ae_bound (norm_nonneg f) h
  have hμ : measureUnivNNReal sparsePowerMeasure=1 := by unfold measureUnivNNReal; simp
  simpa [hμ] using hb

def muntzL2Linear : MuntzContinuous →L[ℝ] SparsePowerL2 :=
  LinearMap.mkContinuous
    { toFun := muntzL2
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [muntzL2_ae (f+g),muntzL2_ae f,muntzL2_ae g,Lp.coeFn_add (muntzL2 f) (muntzL2 g)] with x h hf hg hh
        change muntzL2 (f+g) x = (muntzL2 f + muntzL2 g) x
        rw [h,hh,Pi.add_apply,hf,hg,ContinuousMap.add_apply]
      map_smul' := by
        intro r f
        apply Lp.ext
        filter_upwards [muntzL2_ae (r•f),muntzL2_ae f,Lp.coeFn_smul r (muntzL2 f)] with x h hf hh
        change muntzL2 (r•f) x = (r•muntzL2 f) x
        rw [h,hh,Pi.smul_apply,hf,ContinuousMap.smul_apply] }
    1 (by intro f; simpa using muntz_L2_norm f)

theorem muntz_L2_power (a : ℝ) (ha : 0≤a) :
    muntzL2Linear (muntzPower a ha) = sparsePower a (by linarith) := by
  apply Lp.ext
  have hI := ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))
  filter_upwards [muntzL2_ae (muntzPower a ha),sparsePower_ae a (by linarith),hI] with x h hx hi
  change muntzL2 (muntzPower a ha) x = _
  rw [h,hx,muntzPower_apply]
  have he : (muntzClip x : ℝ)=x := by
    change max 0 (min x 1)=x
    rw [min_eq_left hi.2.le,max_eq_right hi.1.le]
  rw [he]

theorem muntz_L2_space_le (a : ℕ→ℝ) (ha : ∀ j, 0≤a j) :
    (muntzSpace a ha).map muntzL2Linear.toLinearMap ≤ sparsePowerInfiniteSpace a (fun j => by linarith [ha j]) := by
  rw [muntzSpace,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  change muntzL2Linear (muntzPower (a j) (ha j)) ∈ _
  rw [muntz_L2_power]
  exact Submodule.subset_span (mem_range_self j)

def muntzWithConstant (a : ℕ→ℝ) : ℕ→ℝ := Nat.rec 0 (fun j _ => a j)

@[simp] theorem muntzWithConstant_zero (a : ℕ→ℝ) : muntzWithConstant a 0=0 := rfl
@[simp] theorem muntzWithConstant_succ (a : ℕ→ℝ) (j : ℕ) : muntzWithConstant a (j+1)=a j := rfl

theorem muntz_withConstant_nonneg (a : ℕ→ℝ) (ha : ∀ j, 0<a j) (j : ℕ) :
    0≤muntzWithConstant a j := by
  cases j with
  | zero => simp
  | succ j => exact (ha j).le

theorem muntz_withConstant_injective (a : ℕ→ℝ) (ha : ∀ j, 0<a j) (hinj : Function.Injective a) :
    Function.Injective (muntzWithConstant a) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp at hij; linarith [ha j]
  | succ i =>
    cases j with
    | zero => simp at hij; linarith [ha i]
    | succ j => simp at hij; exact congrArg Nat.succ (hinj hij)

theorem muntz_withConstant_tendsto (a : ℕ→ℝ) (h : Tendsto a atTop atTop) :
    Tendsto (muntzWithConstant a) atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa using h

theorem muntz_withConstant_summable (a : ℕ→ℝ) :
    Summable (fun j => 1/muntzWithConstant a j) ↔ Summable (fun j => 1/a j) := by
  rw [← summable_nat_add_iff (f:=fun j => 1/muntzWithConstant a j) 1]
  simp

theorem muntz_space_le_withConstant (a : ℕ→ℝ) (ha : ∀ j, 0<a j) :
    muntzSpace a (fun j => (ha j).le) ≤ muntzSpace (muntzWithConstant a) (muntz_withConstant_nonneg a ha) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply Submodule.subset_span
  exact ⟨j+1,rfl⟩

private theorem muntz_inv_shift_summable (a : ℕ→ℝ) (ha : ∀ j, 1<a j)
    (ht : Tendsto a atTop atTop) : Summable (fun j => 1/(a j-1)) ↔ Summable (fun j => 1/a j) := by
  constructor
  · intro hs
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards with j
    have hpos : 0<a j := by linarith [ha j]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by linarith [ha j]) (by linarith)
  · intro hs
    have hs' := hs.mul_left (2:ℝ)
    apply hs'.of_norm_bounded_eventually_nat
    filter_upwards [tendsto_atTop.mp ht 2] with j hj
    have h0 := ha j
    have h1 : 0<a j := by linarith
    have h2 : 0<a j-1 := by linarith
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<1/(a j-1))]
    rw [mul_one_div]
    exact (div_le_div_iff₀ h2 h1).mpr (by linarith)

theorem muntz_positive_power_in_closure (a : ℕ→ℝ) (ha : ∀ j, 0<a j)
    (hinj : Function.Injective a) (ht : Tendsto a atTop atTop)
    (hs : ¬Summable (fun j => 1/a j)) (q : ℝ) (hq : 1/2<q) :
    muntzPower q (by linarith) ∈ (muntzSpace a (fun j => (ha j).le)).topologicalClosure := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.mp ht 2)
  let A : ℕ→ℝ := fun j => a (j+N)
  have hA (j : ℕ) : 1<A j := by dsimp [A]; linarith [hN (j+N) (by omega)]
  have hAt : Tendsto A atTop atTop := ht.comp (tendsto_add_atTop_nat N)
  have hAs : ¬Summable (fun j => 1/A j) := fun h => hs ((summable_nat_add_iff N).mp h)
  let b : ℕ→ℝ := fun j => A j-1
  have hb (j : ℕ) : -(1/2:ℝ)<b j := by dsimp [b]; linarith [hA j]
  have hbt : Tendsto b atTop atTop := by
    simpa [b,sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hAt
  have hbs : ¬Summable (fun j => 1/b j) := fun h => hAs ((muntz_inv_shift_summable A hA hAt).mp h)
  have hbi : Function.Injective b := by
    intro i j hij
    have he : a (i+N)=a (j+N) := by dsimp [b,A] at hij; linarith
    exact Nat.add_right_cancel (hinj he)
  let U := sparsePowerInfiniteSpace b hb
  let W := muntzSpace a (fun j => (ha j).le)
  have hd : Dense (U:Set SparsePowerL2) := (sparse_muntz_l2_dense_iff b hb hbi).mpr
    (fun h => hbs ((sparse_muntz_diverging_exponents b hbt).mp h))
  have hm : U.map muntzIntegralLinear.toLinearMap ≤ W := by
    change (sparsePowerInfiniteSpace b hb).map _ ≤ W
    rw [sparsePowerInfiniteSpace,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    change muntzIntegralLinear (sparsePower (b j) (hb j)) ∈ W
    have he : muntzIntegralLinear (sparsePower (b j) (hb j)) =
        (1/A j) • muntzPower (A j) (by linarith [hA j]) :=
      muntz_integral_power (A j) (by linarith [hA j])
    rw [he]
    exact W.smul_mem _ (Submodule.subset_span (mem_range_self (j+N)))
  have hz : muntzIntegralLinear (sparsePower (q-1) (by linarith)) ∈ W.topologicalClosure := by
    change _ ∈ (W.topologicalClosure : Set MuntzContinuous)
    rw [Submodule.topologicalClosure_coe]
    have hmem := image_closure_subset_closure_image muntzIntegralLinear.continuous
      (show muntzIntegralLinear (sparsePower (q-1) (by linarith)) ∈
        muntzIntegralLinear '' closure (U:Set SparsePowerL2) from ⟨_,hd _,rfl⟩)
    apply closure_mono _ hmem
    rintro _ ⟨z,hz,rfl⟩
    exact hm (Submodule.mem_map.mpr ⟨z,hz,rfl⟩)
  have hz' := W.topologicalClosure.smul_mem q hz
  change q • muntzIntegral (sparsePower (q-1) (by linarith)) ∈ W.topologicalClosure at hz'
  rw [muntz_integral_power q hq,smul_smul,mul_one_div,div_self (by linarith : q≠0),one_smul] at hz'
  exact hz'

def muntzRemoveConstant (f : MuntzContinuous) : MuntzContinuous :=
  f - ContinuousMap.const MuntzInterval (f muntzZero)

theorem muntz_remove_constant_norm (f : MuntzContinuous) : ‖muntzRemoveConstant f‖≤2*‖f‖ := by
  unfold muntzRemoveConstant
  apply (norm_sub_le _ _).trans
  have hh : ‖ContinuousMap.const MuntzInterval (f muntzZero)‖≤‖f‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun x => by
      change ‖f muntzZero‖≤‖f‖
      exact f.norm_coe_le_norm muntzZero)
  linarith

theorem muntz_polynomial_without_constant (P : ℝ[X]) :
    muntzRemoveConstant (P.toContinuousMapOn (Icc (0:ℝ) 1)) =
      ∑ j ∈ Finset.range P.natDegree, P.coeff (j+1) • muntzPower (j+1) (by positivity) := by
  ext x
  change P.eval (x:ℝ)-P.eval 0 = _
  rw [ContinuousMap.sum_apply,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_eq_sum_range,Finset.sum_range_succ']
  simp only [pow_zero,mul_one,add_sub_cancel_right,ContinuousMap.smul_apply,muntzPower_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Nat.cast_succ,Real.rpow_natCast]

theorem muntz_uniform_zero_sufficient (a : ℕ→ℝ) (ha : ∀ j, 0<a j)
    (hinj : Function.Injective a) (ht : Tendsto a atTop atTop)
    (hs : ¬Summable (fun j => 1/a j)) :
    (muntzSpace a (fun j => (ha j).le)).topologicalClosure = muntzZeroSpace := by
  let W := muntzSpace a (fun j => (ha j).le)
  apply le_antisymm
  · rw [← SetLike.coe_subset_coe,Submodule.topologicalClosure_coe]
    exact closure_minimal (muntz_space_zero a ha) muntz_zeroSpace_closed
  · intro f hf
    change f muntzZero=0 at hf
    change f∈(W.topologicalClosure : Set MuntzContinuous)
    rw [Submodule.topologicalClosure_coe,Metric.mem_closure_iff]
    intro ε he
    obtain ⟨P,hP⟩ := exists_polynomial_near_continuousMap 0 1 f (ε/4) (by positivity)
    let g := P.toContinuousMapOn (Icc (0:ℝ) 1)
    let p := muntzRemoveConstant g
    have hp : p∈W.topologicalClosure := by
      change muntzRemoveConstant g ∈ _
      rw [muntz_polynomial_without_constant]
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact muntz_positive_power_in_closure a ha hinj ht hs (j+1) (by
        have h : (0:ℝ)≤j := by positivity
        linarith)
    have hpf : ‖p-f‖≤2*‖g-f‖ := by
      have hh : p-f = muntzRemoveConstant (g-f) := by
        ext x
        change (g x-g muntzZero)-f x=(g x-f x)-(g muntzZero-f muntzZero)
        rw [hf,sub_zero]
        ring
      rw [hh]
      exact muntz_remove_constant_norm _
    have hh := Metric.mem_closure_iff.mp (show p ∈ closure (W:Set MuntzContinuous) from hp) (ε/2) (by positivity)
    obtain ⟨u,hu,hu'⟩ := hh
    refine ⟨u,hu,?_⟩
    have hfg : dist f p < ε/2 := by
      rw [dist_comm,dist_eq_norm]
      linarith
    exact (dist_triangle f p u).trans_lt (by linarith)

theorem muntz_uniform_full_sufficient (a : ℕ→ℝ) (ha : ∀ j, 0<a j)
    (hinj : Function.Injective a) (ht : Tendsto a atTop atTop)
    (hs : ¬Summable (fun j => 1/a j)) :
    Dense (muntzSpace (muntzWithConstant a) (muntz_withConstant_nonneg a ha) : Set MuntzContinuous) := by
  let V := muntzSpace (muntzWithConstant a) (muntz_withConstant_nonneg a ha)
  have hzero : muntzZeroSpace ≤ V.topologicalClosure := by
    rw [← muntz_uniform_zero_sufficient a ha hinj ht hs]
    exact Submodule.topologicalClosure_mono (muntz_space_le_withConstant a ha)
  intro f
  change f∈V.topologicalClosure
  have h1 : (ContinuousMap.const MuntzInterval (1:ℝ))∈V := by
    apply Submodule.subset_span
    refine ⟨0,?_⟩
    ext x
    change (x:ℝ)^(muntzWithConstant a 0)=1
    simp
  have hconst : ContinuousMap.const MuntzInterval (f muntzZero) ∈ V := by
    convert V.smul_mem (f muntzZero) h1 using 1
    ext x
    simp [smul_eq_mul]
  have hremove : muntzRemoveConstant f ∈ muntzZeroSpace := by
    change f muntzZero-f muntzZero=0
    ring
  have hsum := V.topologicalClosure.add_mem (hzero hremove) (show _∈V.topologicalClosure from subset_closure hconst)
  convert hsum using 1
  ext x
  change f x = (f x-f muntzZero)+f muntzZero
  ring

theorem muntz_uniform_full_necessary (a : ℕ→ℝ) (ha : ∀ j, 0≤a j)
    (hi : Function.Injective a) (ht : Tendsto a atTop atTop)
    (hd : Dense (muntzSpace a ha : Set MuntzContinuous)) :
    ¬Summable (fun j => 1/a j) := by
  let U := sparsePowerInfiniteSpace a (fun j => by linarith [ha j])
  have hAll (n : ℕ) : naturalPower n∈U.topologicalClosure := by
    have hm := image_closure_subset_closure_image muntzL2Linear.continuous
      (show muntzL2Linear (muntzPower n (by positivity)) ∈
        muntzL2Linear '' closure (muntzSpace a ha:Set MuntzContinuous) from ⟨_,hd _,rfl⟩)
    rw [muntz_L2_power] at hm
    change naturalPower n ∈ closure (U:Set SparsePowerL2)
    apply closure_mono _ hm
    rintro _ ⟨v,hv,rfl⟩
    exact muntz_L2_space_le a ha (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
  have hsub : (Submodule.span ℝ (range naturalPower)) ≤ U.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact hAll n
  have hd' : Dense (U:Set SparsePowerL2) := fun g =>
    closure_minimal hsub isClosed_closure (sparse_natural_powers_dense g)
  intro hs
  exact (sparse_muntz_l2_dense_iff a _ hi).mp hd'
    ((sparse_muntz_diverging_exponents a ht).mpr hs)

theorem muntz_uniform_zero_necessary (a : ℕ→ℝ) (ha : ∀ j, 0<a j)
    (hi : Function.Injective a) (ht : Tendsto a atTop atTop)
    (hd : (muntzSpace a (fun j => (ha j).le)).topologicalClosure=muntzZeroSpace) :
    ¬Summable (fun j => 1/a j) := by
  let V := muntzSpace (muntzWithConstant a) (muntz_withConstant_nonneg a ha)
  have hzero : muntzZeroSpace ≤ V.topologicalClosure := by
    rw [← hd]
    exact Submodule.topologicalClosure_mono (muntz_space_le_withConstant a ha)
  have hd' : Dense (V:Set MuntzContinuous) := by
    intro f
    change f∈V.topologicalClosure
    have h1 : (ContinuousMap.const MuntzInterval (1:ℝ))∈V := by
      apply Submodule.subset_span
      refine ⟨0,?_⟩
      ext x
      change (x:ℝ)^(muntzWithConstant a 0)=1
      simp
    have hc : ContinuousMap.const MuntzInterval (f muntzZero)∈V := by
      convert V.smul_mem (f muntzZero) h1 using 1
      ext x
      simp [smul_eq_mul]
    have hr : muntzRemoveConstant f ∈ muntzZeroSpace := by
      change f muntzZero-f muntzZero=0
      ring
    have hh := V.topologicalClosure.add_mem (hzero hr) (show _∈V.topologicalClosure from subset_closure hc)
    convert hh using 1
    ext x
    change f x = (f x-f muntzZero)+f muntzZero
    ring
  exact fun hs => muntz_uniform_full_necessary _ _ (muntz_withConstant_injective a ha hi)
    (muntz_withConstant_tendsto a ht) hd' ((muntz_withConstant_summable a).mpr hs)

/-- Math Workspace anchor: h-c912af5b1316af8b
经典 Müntz–Szász 两个完整 iff：正严格增长并趋无穷的指数列在 C₀ 及加入常数的 C[0,1] 稠密分别等价于倒数级数发散。 -/
theorem muntz_uniform_density_iff (a : ℕ→ℝ) (ha : ∀ j, 0<a j)
    (hi : StrictMono a) (ht : Tendsto a atTop atTop) :
    ((muntzSpace a (fun j => (ha j).le)).topologicalClosure=muntzZeroSpace ↔
      ¬Summable (fun j => 1/a j)) ∧
    (Dense (muntzSpace (muntzWithConstant a) (muntz_withConstant_nonneg a ha) : Set MuntzContinuous) ↔
      ¬Summable (fun j => 1/a j)) := by
  exact ⟨⟨muntz_uniform_zero_necessary a ha hi.injective ht,muntz_uniform_zero_sufficient a ha hi.injective ht⟩,
    ⟨fun hd hs => muntz_uniform_full_necessary _ _ (muntz_withConstant_injective a ha hi.injective)
      (muntz_withConstant_tendsto a ht) hd ((muntz_withConstant_summable a).mpr hs),
      muntz_uniform_full_sufficient a ha hi.injective ht⟩⟩

/-- Math Workspace anchor: h-4c28a26b7a114bb4
常数项与正幂分离：所有正幂张成的闭包在零点为零，不能覆盖全部连续函数。 -/
theorem muntz_uniform_without_constant_obstruction (a : ℕ→ℝ) (ha : ∀ j, 0<a j) :
    ∀ f ∈ (muntzSpace a (fun j => (ha j).le)).topologicalClosure, f muntzZero=0 := by
  intro f hf
  exact closure_minimal (muntz_space_zero a ha) muntz_zeroSpace_closed hf

/-- Math Workspace anchor: h-2e432fccb9b11293
真实投影导数系数3/2、积分3x²/4、实际一致误差精确1/3且小于误差上界1/2。 -/
theorem muntz_integrated_example :
    ‖muntzPower 1 (by norm_num) - (3/4:ℝ) • muntzPower 2 (by norm_num)‖ = 1/3 ∧
    ⟪naturalPower 1,naturalPower 0-(3/2:ℝ) • naturalPower 1⟫_ℝ=0 ∧
    muntzIntegral ((3/2:ℝ) • naturalPower 1)=(3/4:ℝ) • muntzPower 2 (by norm_num) := by
  refine ⟨?_,?_,?_⟩
  · let f := muntzPower 1 (by norm_num) - (3/4:ℝ) • muntzPower 2 (by norm_num)
    apply le_antisymm
    · apply (ContinuousMap.norm_le f (by norm_num)).mpr
      intro x
      have h0 := x.2.1
      have h1 := x.2.2
      change |(x:ℝ)^(1:ℝ)-3/4*(x:ℝ)^(2:ℝ)|≤1/3
      rw [Real.rpow_one, show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
      apply abs_le.mpr
      constructor
      · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
      · nlinarith [sq_nonneg ((x:ℝ)-2/3)]
    · let x : MuntzInterval := ⟨2/3,by norm_num,by norm_num⟩
      have hh := f.norm_coe_le_norm x
      change |(2/3:ℝ)^(1:ℝ)-3/4*(2/3:ℝ)^(2:ℝ)|≤‖f‖ at hh
      rw [Real.rpow_one,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] at hh
      norm_num at hh
      exact hh
  · rw [inner_sub_right,real_inner_smul_right]
    unfold naturalPower
    rw [sparse_power_inner,sparse_power_inner]
    norm_num
  · change muntzIntegralLinear ((3/2:ℝ) • naturalPower 1)=_
    rw [map_smul]
    have he : muntzIntegralLinear (naturalPower 1) = (1/2:ℝ) • muntzPower 2 (by norm_num) := by
      convert muntz_integral_power 2 (by norm_num) using 2; norm_num [naturalPower]
    rw [he,smul_smul]
    norm_num

def muntzEven (j : ℕ) : ℝ := 2*((j:ℝ)+1)

/-- Math Workspace anchor: h-32711c6ef6ebc020
偶数幂及常数在[0,1]实际一致稠密，y=x²变量替换另一独立证明；[-1,1]所有偶数幂组合拟合 x 至少误差1。 -/
theorem muntz_even_dense :
    Dense (muntzSpace (muntzWithConstant muntzEven)
      (muntz_withConstant_nonneg muntzEven (fun j => by unfold muntzEven; positivity)) : Set MuntzContinuous) := by
  have hp (j : ℕ) : 0<muntzEven j := by unfold muntzEven; positivity
  have hi : Function.Injective muntzEven := by
    intro i j hij
    apply Nat.cast_injective (R:=ℝ)
    unfold muntzEven at hij
    linarith
  have ht : Tendsto muntzEven atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ)) (max b 0)] with j hj
    unfold muntzEven
    linarith [le_max_left b 0,le_max_right b 0]
  apply muntz_uniform_full_sufficient muntzEven hp hi ht
  intro hs
  have h := hs.mul_left (2:ℝ)
  have h' : Summable (fun j : ℕ => 1/((j:ℝ)+1)) := h.congr (fun j => by
    unfold muntzEven
    rw [mul_one_div]
    have hh : (j:ℝ)+1≠0 := by positivity
    field_simp)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using h'))

theorem muntz_even_symmetry_obstruction (p : ℝ→ℝ) (h : p (-1)=p 1) :
    1≤max |p (-1)-(-1)| |p 1-1| := by
  rw [h]
  by_contra! hh
  have h1 := (abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hh)).2
  have h2 := (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hh)).1
  linarith

theorem muntz_even_change_variable (f : MuntzContinuous) (ε : ℝ) (he : 0<ε) :
    ∃ p : ℝ[X], ∀ x : MuntzInterval, |p.eval ((x:ℝ)^2)-f x|<ε := by
  let g : MuntzContinuous :=
    ⟨fun y => f ⟨Real.sqrt (y:ℝ),Real.sqrt_nonneg _,by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt y.2.2⟩,
      f.continuous.comp ((Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 g ε he
  refine ⟨p,fun x => ?_⟩
  let y : MuntzInterval := ⟨(x:ℝ)^2,by positivity,by nlinarith [x.2.1,x.2.2]⟩
  have hh := (p.toContinuousMapOn (Icc (0:ℝ) 1)-g).norm_coe_le_norm y
  have hy : (⟨Real.sqrt (y:ℝ),Real.sqrt_nonneg _,by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt y.2.2⟩ : MuntzInterval) = x := by
    apply Subtype.ext
    exact Real.sqrt_sq x.2.1
  change |p.eval ((x:ℝ)^2)-g y|≤_ at hh
  rw [show g y=f x from congrArg f hy] at hh
  exact hh.trans_lt hp

def muntzRemovedSpace (a : ℕ→ℝ) (ha : ∀ j, 0<a j) (s : Finset ℕ) : Submodule ℝ MuntzContinuous :=
  Submodule.span ℝ ((fun j => muntzPower (a j) (ha j).le) '' {j | j∉s})

theorem muntz_finite_deletion (a : ℕ→ℝ) (ha : ∀ j, 0<a j) (hi : Function.Injective a)
    (ht : Tendsto a atTop atTop) (hs : ¬Summable (fun j => 1/a j)) (s : Finset ℕ) :
    (muntzRemovedSpace a ha s).topologicalClosure=muntzZeroSpace := by
  let V := muntzRemovedSpace a ha s
  have hsub : V≤muntzSpace a (fun j => (ha j).le) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    exact Submodule.subset_span (mem_range_self j)
  have hhi := Submodule.topologicalClosure_mono hsub
  rw [muntz_uniform_zero_sufficient a ha hi ht hs] at hhi
  apply le_antisymm hhi
  let N := s.sup id + 1
  let b : ℕ→ℝ := fun j => a (j+N)
  have hb (j : ℕ) : 0<b j := ha _
  have hbi : Function.Injective b := fun i j h => Nat.add_right_cancel (hi h)
  have hbt : Tendsto b atTop atTop := ht.comp (tendsto_add_atTop_nat N)
  have hbs : ¬Summable (fun j => 1/b j) := fun h => hs ((summable_nat_add_iff N).mp h)
  have hsub' : muntzSpace b (fun j => (hb j).le) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    refine ⟨j+N,?_,rfl⟩
    intro hj
    have hh := Finset.le_sup (f:=id) hj
    dsimp [N] at *
    omega
  have hlow := Submodule.topologicalClosure_mono hsub'
  rw [muntz_uniform_zero_sufficient b hb hbi hbt hbs] at hlow
  exact hlow

def muntzEvenProduct (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (2*(j:ℝ)+1)/(2*(j:ℝ)+2)

theorem muntz_even_product_binomial (n : ℕ) :
    muntzEvenProduct n = (n.centralBinom:ℝ)/4^n := by
  induction n with
  | zero => norm_num [muntzEvenProduct]
  | succ n ih =>
    rw [muntzEvenProduct,Finset.prod_range_succ,← muntzEvenProduct,ih,pow_succ]
    have hc := congrArg (fun k : ℕ => (k:ℝ)) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hc
    have h4 : (4:ℝ)^n≠0 := by positivity
    have hN : 2*(n:ℝ)+2≠0 := by positivity
    field_simp
    nlinarith [hc]

theorem muntz_even_product_factorial (n : ℕ) :
    muntzEvenProduct n = ((2*n).factorial:ℝ)/((2:ℝ)^n*(n.factorial:ℝ))^2 := by
  rw [muntz_even_product_binomial]
  have hc := congrArg (fun k : ℕ => (k:ℝ))
    (Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega))
  rw [show 2*n-n=n by omega,← Nat.centralBinom_eq_two_mul_choose] at hc
  push_cast at hc
  have h4 : (4:ℝ)^n≠0 := by positivity
  have hn : (n.factorial:ℝ)≠0 := by positivity
  have hp : (2:ℝ)^n≠0 := by positivity
  field_simp
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num
  rw [← hc]
  ring

theorem muntz_even_product_asymptotic :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*muntzEvenProduct n) atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  have hl := Stirling.tendsto_self_div_two_mul_self_add_one.div
    Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity : Real.pi/2≠0)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hl
  have he : Real.sqrt ((1/2:ℝ)/(Real.pi/2))=1/Real.sqrt Real.pi := by
    rw [show (1/2:ℝ)/(Real.pi/2)=1/Real.pi by field_simp,Real.sqrt_div (by norm_num),Real.sqrt_one]
  rw [he] at hs
  apply hs.congr'
  filter_upwards with n
  have hw := Real.Wallis.W_eq_factorial_ratio n
  have hpos : 0≤muntzEvenProduct n := by
    unfold muntzEvenProduct
    exact Finset.prod_nonneg (fun _ _ => by positivity)
  have hc : (Real.sqrt (n:ℝ)*muntzEvenProduct n)^2 = ((n:ℝ)/(2*n+1))/Real.Wallis.W n := by
    rw [mul_pow,Real.sq_sqrt (by positivity),muntz_even_product_factorial,hw]
    have hN : ((2*n).factorial:ℝ)≠0 := by positivity
    have hn : (n.factorial:ℝ)≠0 := by positivity
    have hp : (2:ℝ)^n≠0 := by positivity
    field_simp
    rw [Nat.mul_comm 4 n,pow_mul]
  change Real.sqrt ((n:ℝ)/(2*n+1)/Real.Wallis.W n)=Real.sqrt (n:ℝ)*muntzEvenProduct n
  rw [← hc,Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hpos)]

theorem muntz_even_integrated_bound (n : ℕ) :
    ∃ p ∈ muntzFiniteSpace (fun i : Fin n => muntzEven i) (fun _ => by unfold muntzEven; positivity),
      ‖muntzPower 1 (by norm_num)-p‖≤muntzEvenProduct n := by
  have h := muntz_finite_integrated_bound (fun i : Fin n => muntzEven i)
    (fun i => by
      change 1/2<2*((i.val:ℝ)+1)
      have h : (0:ℝ)≤(i.val:ℝ) := by positivity
      linarith)
    (fun i j h => Fin.ext (by
      apply Nat.cast_injective (R:=ℝ)
      unfold muntzEven at h
      linarith)) 1 (by norm_num)
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p,hp,?_⟩
  have he' : (1:ℝ)/Real.sqrt (2*1-1)*∏ i : Fin n, |(1-muntzEven i)/(1+muntzEven i-1)| = muntzEvenProduct n := by
    rw [show (2*(1:ℝ)-1)=1 by norm_num,Real.sqrt_one,div_one,one_mul,muntzEvenProduct]
    rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => (2*(j:ℝ)+1)/(2*(j:ℝ)+2)) n]
    apply Finset.prod_congr rfl
    intro j _
    unfold muntzEven
    have hpos : (0:ℝ)≤(j.val:ℝ) := by positivity
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring
  exact he.trans_eq he'

/-- Math Workspace anchor: h-524a37c3bc116713
实际偶数指数投影积分上界精确为中心二项式系数/4ⁿ及阶乘比；√n 乘该上界趋1/√π，有实际 O(n⁻¹/²) 一致逼近。 -/
theorem muntz_even_rate : ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ p ∈ muntzFiniteSpace (fun i : Fin n => muntzEven i) (fun _ => by unfold muntzEven; positivity),
      ‖muntzPower 1 (by norm_num)-p‖ ≤ C/Real.sqrt (n:ℝ) := by
  refine ⟨1/Real.sqrt Real.pi+1,by positivity,?_⟩
  have hh := (tendsto_order.mp muntz_even_product_asymptotic).2 (1/Real.sqrt Real.pi+1) (by linarith)
  filter_upwards [hh,eventually_ge_atTop 1] with n hn hN
  obtain ⟨p,hp,he⟩ := muntz_even_integrated_bound n
  refine ⟨p,hp,he.trans ?_⟩
  have hpos : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  apply (le_div_iff₀ hpos).mpr
  nlinarith

private theorem muntz_log_series (k : ℕ) :
    Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log (n:ℝ))^k)) ↔ 1<k := by
  let f : ℕ→ℝ := fun n => 1/((n:ℝ)*(Real.log (n:ℝ))^k)
  have hp : 0 ≤ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have hl := Real.log_pos h
    change 0≤1/((n:ℝ)*(Real.log (n:ℝ))^k)
    positivity
  have hm : ∀ᶠ n : ℕ in atTop, f (n+1)≤f n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have hl := Real.log_pos h
    have he : (n:ℝ)≤(n:ℝ)+1 := by linarith
    have hb := Real.log_le_log (by linarith : 0<(n:ℝ)) he
    dsimp [f]
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul he (pow_le_pow_left₀ hl.le hb k) (by positivity) (by positivity)
  rw [← summable_condensed_iff_of_eventually_nonneg hp hm]
  have he : (fun j : ℕ => (2:ℝ)^j * f (2^j)) = (fun j : ℕ => (1/(Real.log 2)^k)*(1/(j:ℝ)^k)) := by
    funext j
    dsimp [f]
    push_cast
    rw [Real.log_pow,mul_pow]
    have h2 : (2:ℝ)^j≠0 := by positivity
    rw [mul_one_div]
    calc
      _ = (2^j*1)/(2^j*((j:ℝ)^k*(Real.log 2)^k)) := by ring
      _ = _ := by rw [mul_div_mul_left _ _ h2,one_div_mul_one_div,mul_comm]
  rw [he,summable_mul_left_iff (by
    have h : 0<Real.log 2 := Real.log_pos (by norm_num)
    positivity : 1/(Real.log 2)^k≠0),Real.summable_one_div_nat_pow]

private theorem muntz_log_plus_series (k : ℕ) :
    Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log ((n:ℝ)+1))^k)) ↔ 1<k := by
  let f : ℕ→ℝ := fun n => 1/((n:ℝ)*(Real.log (n:ℝ))^k)
  let g : ℕ→ℝ := fun n => 1/((n:ℝ)*(Real.log ((n:ℝ)+1))^k)
  have hcmp (n : ℕ) (hn : 2≤n) : 0≤g n ∧ 0≤f n ∧ g n≤f n ∧ f n≤(2:ℝ)^k*g n := by
    have h : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have hp : 0<(n:ℝ) := by linarith
    have hl := Real.log_pos h
    have hl' : 0<Real.log ((n:ℝ)+1) := Real.log_pos (by linarith)
    have hm : Real.log (n:ℝ)≤Real.log ((n:ℝ)+1) := Real.log_le_log hp (by linarith)
    have h2 : Real.log ((n:ℝ)+1)≤2*Real.log (n:ℝ) := by
      have hN : (2:ℝ)≤n := by exact_mod_cast hn
      have hsq : (n:ℝ)+1≤(n:ℝ)^2 := by nlinarith
      have hb := Real.log_le_log (by linarith : 0<(n:ℝ)+1) hsq
      rwa [Real.log_pow] at hb
    refine ⟨by dsimp [g]; positivity,by dsimp [f]; positivity,?_,?_⟩
    · dsimp [f,g]
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hm k) hp.le
    · dsimp [f,g]
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl'.le h2 k) hp.le
      rw [mul_pow] at hh
      simpa [mul_assoc,mul_left_comm,mul_comm] using hh
  rw [← muntz_log_series k]
  constructor
  · intro hg
    have hh := hg.mul_left ((2:ℝ)^k)
    apply hh.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (hcmp n hn).2.1]
    exact (hcmp n hn).2.2.2
  · intro hf
    apply hf.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (hcmp n hn).1]
    exact (hcmp n hn).2.2.1

def muntzLogExponents (k : ℕ) (j : ℕ) : ℝ :=
  ((j:ℝ)+1)*(Real.log ((j:ℝ)+2))^k

theorem muntz_log_exponents_pos (k j : ℕ) : 0<muntzLogExponents k j := by
  unfold muntzLogExponents
  have h : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  positivity

theorem muntz_log_exponents_strict (k : ℕ) : StrictMono (muntzLogExponents k) := by
  intro i j hij
  unfold muntzLogExponents
  have h : (i:ℝ)<j := by exact_mod_cast hij
  have hi : 0<Real.log ((i:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hj : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hle := Real.log_le_log (by positivity : 0<(i:ℝ)+2) (by linarith : (i:ℝ)+2≤(j:ℝ)+2)
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (show (i:ℝ)+1<(j:ℝ)+1 by linarith) (pow_le_pow_left₀ hi.le hle k) (by positivity) (by positivity)

theorem muntz_log_exponents_tendsto (k : ℕ) : Tendsto (muntzLogExponents k) atTop atTop := by
  have h : 0<(Real.log 2)^k := pow_pos (Real.log_pos (by norm_num)) _
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ)) (b/(Real.log 2)^k)] with n hn
  unfold muntzLogExponents
  have hle : (Real.log 2)^k≤(Real.log ((n:ℝ)+2))^k :=
    pow_le_pow_left₀ (Real.log_pos (by norm_num)).le (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])) k
  have hb := (div_le_iff₀ h).mp hn
  have hn0 : (0:ℝ)≤n := by positivity
  exact hb.trans ((mul_le_mul_of_nonneg_right (show (n:ℝ)≤(n:ℝ)+1 by linarith) h.le).trans
    (mul_le_mul_of_nonneg_left hle (by positivity)))

theorem muntz_log_exponents_summable (k : ℕ) :
    Summable (fun j => 1/muntzLogExponents k j) ↔ 1<k := by
  rw [← muntz_log_plus_series k,← summable_nat_add_iff (f:=fun n : ℕ => 1/((n:ℝ)*(Real.log ((n:ℝ)+1))^k)) 1]
  simp only [muntzLogExponents,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]

/-- Math Workspace anchor: h-185c17b38b6955dc
j log(j+1) 与 j(log(j+1))² 两列实际倒数判据，加入常数后前列稠密后列不稠密。 -/
theorem muntz_log_exponents_density (k : ℕ) :
    Dense (muntzSpace (muntzWithConstant (muntzLogExponents k))
      (muntz_withConstant_nonneg _ (muntz_log_exponents_pos k)) : Set MuntzContinuous) ↔ k≤1 := by
  rw [(muntz_uniform_density_iff _ (muntz_log_exponents_pos k)
    (muntz_log_exponents_strict k) (muntz_log_exponents_tendsto k)).2,muntz_log_exponents_summable]
  omega

theorem muntz_off_table_positive_distance (a : ℕ→ℝ) (ha : ∀ j, -(1/2:ℝ)<a j)
    (hi : Function.Injective a) (q : ℝ) (hq : -(1/2:ℝ)<q) (hneq : ∀ j, q≠a j)
    (hs : Summable (fun j => sparseMuntzTerm (a j+1/2))) :
    0<Metric.infDist (sparsePower q hq) (sparsePowerInfiniteSpace a ha : Set SparsePowerL2) := by
  let t (j : ℕ) := sparseProductLoss (q+1/2) (a j+1/2)
  have ht (j : ℕ) : 0≤t j ∧ t j<1 := by
    have hpos := (sparse_loss_comparison (q+1/2) (a j+1/2) (by linarith) (by linarith [ha j])).1.le
    have hsq : 0<((q+1/2-(a j+1/2))/(q+1/2+(a j+1/2)))^2 := by
      apply sq_pos_of_ne_zero
      exact div_ne_zero (sub_ne_zero.mpr (fun h => hneq j (by linarith)))
        (by linarith [ha j])
    have hh := sparse_loss_factor (q+1/2) (a j+1/2) (by linarith) (by linarith [ha j])
    exact ⟨hpos,by dsimp [t]; linarith⟩
  have hs' : Summable t := (sparse_loss_summable_iff (q+1/2) (fun j => a j+1/2)
    (by linarith) (fun j => by linarith [ha j])).mpr hs
  let f (j : ℕ) := 1-t j
  have hpos (j : ℕ) : 0<f j := sub_pos.mpr (ht j).2
  have hlog : Summable (fun j => Real.log (f j)) := by
    simpa [f,sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs'.neg
  let d := Real.sqrt ((1/(2*q+1))*Real.exp (∑' j,Real.log (f j)))
  have hqp : 0<2*q+1 := by linarith
  have hdpos : 0<d := by dsimp [d]; positivity
  have hbound (n : ℕ) : Real.exp (∑' j,Real.log (f j))≤∏ j ∈ Finset.range n, (1-t j) := by
    change _≤∏ j ∈ Finset.range n, f j
    rw [← Real.exp_log (Finset.prod_pos (fun j _ => hpos j)),Real.log_prod (fun j _ => (hpos j).ne')]
    apply Real.exp_le_exp.mpr
    have hn (j : ℕ) := Real.log_nonpos (hpos j).le (show f j≤1 by dsimp [f]; linarith [(ht j).1])
    have hh := hlog.neg.sum_le_tsum (Finset.range n) (fun j _ => neg_nonneg.mpr (hn j))
    simpa [Finset.sum_neg_distrib,tsum_neg] using hh
  apply hdpos.trans_le
  apply (Metric.le_infDist ⟨0,(sparsePowerInfiniteSpace a ha).zero_mem⟩).mpr
  intro g hg
  obtain ⟨n,hn⟩ := sparse_infinite_mem_prefix a ha hg
  have h := Metric.infDist_le_dist_of_mem hn (x:=sparsePower q hq)
  have hb := mul_le_mul_of_nonneg_left (hbound n) (show 0≤1/(2*q+1) by
    have hh : 0<2*q+1 := by linarith
    positivity)
  have hsq : d^2 ≤ Metric.infDist (sparsePower q hq) (sparsePowerPrefix a ha n : Set SparsePowerL2)^2 := by
    rw [sparse_prefix_distance_loss a ha hi q hq]
    dsimp [d]
    rw [Real.sq_sqrt (by positivity)]
    exact hb
  nlinarith [Metric.infDist_nonneg (x:=sparsePower q hq) (s:=(sparsePowerPrefix a ha n:Set SparsePowerL2)),
    dist_nonneg (x:=sparsePower q hq) (y:=g)]

def muntzSquareExponents (j : ℕ) : ℝ := (j:ℝ)^2

theorem muntz_square_nonneg (j : ℕ) : 0≤muntzSquareExponents j := by unfold muntzSquareExponents; positivity

def muntzSquareL2 : Submodule ℝ SparsePowerL2 :=
  (sparsePowerInfiniteSpace muntzSquareExponents (fun j => by linarith [muntz_square_nonneg j])).topologicalClosure

instance muntzSquareComplete : CompleteSpace muntzSquareL2 :=
  completeSpace_coe_iff_isComplete.mpr (Submodule.isClosed_topologicalClosure _).isComplete

theorem muntz_square_target_not_mem : naturalPower 2 ∉ muntzSquareL2 := by
  have hi : Function.Injective muntzSquareExponents := by
    intro i j hij
    apply Nat.cast_injective (R:=ℝ)
    unfold muntzSquareExponents at hij
    nlinarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have hneq (j : ℕ) : (2:ℝ) ≠ muntzSquareExponents j := by
    unfold muntzSquareExponents
    by_cases h : 2≤j
    · have hh : (2:ℝ)≤j := by exact_mod_cast h
      nlinarith
    · have hh : j=0 ∨ j=1 := by omega
      rcases hh with rfl|rfl <;> norm_num
  have ht : Tendsto muntzSquareExponents atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ)) (max b 1)] with j hj
    unfold muntzSquareExponents
    have h1 : 1≤(j:ℝ) := (le_max_right _ _).trans hj
    have h2 : b≤(j:ℝ) := (le_max_left _ _).trans hj
    nlinarith
  have hs : Summable (fun j => sparseMuntzTerm (muntzSquareExponents j+1/2)) :=
    (sparse_muntz_diverging_exponents _ ht).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have h := muntz_off_table_positive_distance muntzSquareExponents
    (fun j => by linarith [muntz_square_nonneg j]) hi 2 (by norm_num) hneq hs
  intro hm
  have hh : sparsePower 2 (by norm_num) ∈ closure
    (sparsePowerInfiniteSpace muntzSquareExponents (fun j => by linarith [muntz_square_nonneg j]) : Set SparsePowerL2) := by
    simpa [muntzSquareL2,naturalPower] using hm
  have h0 := (Metric.mem_closure_iff_infDist_zero
    (show (sparsePowerInfiniteSpace muntzSquareExponents (fun j => by linarith [muntz_square_nonneg j]):Set SparsePowerL2).Nonempty from ⟨0,Submodule.zero_mem _⟩)).mp hh
  linarith

def muntzSquareResidual : SparsePowerL2 :=
  naturalPower 2 - muntzSquareL2.starProjection (naturalPower 2)

theorem muntz_square_residual : muntzSquareResidual≠0 ∧
    (∀ j, ⟪muntzSquareResidual,sparsePower (muntzSquareExponents j) (by linarith [muntz_square_nonneg j])⟫_ℝ=0) ∧
    ⟪muntzSquareResidual,naturalPower 2⟫_ℝ=‖muntzSquareResidual‖^2 ∧ 0<‖muntzSquareResidual‖^2 := by
  let h := muntzSquareResidual
  have hz : h≠0 := by
    intro he
    apply muntz_square_target_not_mem
    change naturalPower 2 - muntzSquareL2.starProjection (naturalPower 2)=0 at he
    rw [sub_eq_zero.mp he]
    exact muntzSquareL2.starProjection_apply_mem _
  have hortho := muntzSquareL2.starProjection_inner_eq_zero (naturalPower 2)
  have hH : ∀ v∈muntzSquareL2, ⟪h,v⟫_ℝ=0 := hortho
  have hmem (j : ℕ) : sparsePower (muntzSquareExponents j) (by linarith [muntz_square_nonneg j]) ∈ muntzSquareL2 :=
    subset_closure (Submodule.subset_span (mem_range_self j))
  refine ⟨hz,fun j => hH _ (hmem j),?_,by positivity⟩
  have he : naturalPower 2=h+muntzSquareL2.starProjection (naturalPower 2) := by
    dsimp [h,muntzSquareResidual]; abel
  rw [he,inner_add_right]
  change ⟪h,h⟫_ℝ+⟪h,muntzSquareL2.starProjection (naturalPower 2)⟫_ℝ=‖h‖^2
  rw [hH _ (muntzSquareL2.starProjection_apply_mem _),add_zero,real_inner_self_eq_norm_sq]

def muntzL1Norm (h : SparsePowerL2) : ℝ :=
  ∫ x, ‖h x‖ ∂sparsePowerMeasure

theorem muntz_L1_positive (h : SparsePowerL2) (hn : h≠0) : 0<muntzL1Norm h := by
  have hi : Integrable (fun x => ‖h x‖) sparsePowerMeasure := ((Lp.memLp h).integrable (by norm_num)).norm
  have h0 : 0≤muntzL1Norm h := integral_nonneg (fun _ => norm_nonneg _)
  by_contra! hh
  have hz := le_antisymm hh h0
  have he := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (h x)) hi).mp hz
  apply hn
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_zero ℝ 2 sparsePowerMeasure] with x hx hzero
  rw [hzero]
  exact norm_eq_zero.mp hx

theorem muntz_L2_pairing_bound (h : SparsePowerL2) (f : MuntzContinuous) :
    |⟪h,muntzL2Linear f⟫_ℝ|≤‖f‖*muntzL1Norm h := by
  change |⟪h,muntzL2 f⟫_ℝ|≤_
  rw [L2.inner_def]
  calc
    _ ≤ (∫ x, ‖⟪h x,muntzL2 f x⟫_ℝ‖ ∂sparsePowerMeasure) := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ:=sparsePowerMeasure) (fun x : ℝ => ⟪h x,muntzL2 f x⟫_ℝ))
    _ ≤ (∫ x, ‖f‖*‖h x‖ ∂sparsePowerMeasure) := by
      apply integral_mono_ae (L2.integrable_inner h (muntzL2 f)).norm
        (((Lp.memLp h).integrable (by norm_num)).norm.const_mul ‖f‖)
      filter_upwards [muntzL2_ae f] with x hx
      rw [Real.norm_eq_abs]
      calc
        _ ≤ ‖h x‖*‖muntzL2 f x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖f‖*‖h x‖ := by
          rw [hx,mul_comm ‖f‖]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

/-- Math Workspace anchor: h-e294a41d240a27c7
实际闭包 V=span{1,x,x⁴,x⁹,…} 的 L² 正交残差 h，非零、各允许幂正交、内积 ‖h‖₂²>0；实际 ‖h‖₁>0，一致误差正下界 ‖h‖₂²/‖h‖₁。 -/
theorem muntz_square_uniform_obstruction :
    0<‖muntzSquareResidual‖^2/muntzL1Norm muntzSquareResidual ∧
    ∀ p∈muntzSpace muntzSquareExponents muntz_square_nonneg,
      ‖muntzPower 2 (by norm_num)-p‖≥‖muntzSquareResidual‖^2/muntzL1Norm muntzSquareResidual := by
  obtain ⟨hn,_horth,hpair,hpos⟩ := muntz_square_residual
  have hL1 := muntz_L1_positive _ hn
  refine ⟨div_pos hpos hL1,?_⟩
  intro p hp
  have hm : muntzL2Linear p∈muntzSquareL2 :=
    subset_closure (muntz_L2_space_le _ _ (Submodule.mem_map.mpr ⟨p,hp,rfl⟩))
  have hh := muntzSquareL2.starProjection_inner_eq_zero (naturalPower 2) (muntzL2Linear p) hm
  change ⟪muntzSquareResidual,muntzL2Linear p⟫_ℝ=0 at hh
  have he := muntz_L2_pairing_bound muntzSquareResidual (muntzPower 2 (by norm_num)-p)
  rw [map_sub,inner_sub_right,muntz_L2_power,hh,sub_zero] at he
  change |⟪muntzSquareResidual,naturalPower 2⟫_ℝ|≤_ at he
  rw [hpair,abs_of_pos hpos] at he
  exact (div_le_iff₀ hL1).mpr he

theorem muntz_even_polynomial_obstruction {n : ℕ} (c : Fin n→ℝ) :
    1≤max |(∑ j, c j*(-1:ℝ)^(2*j.val))-(-1)| |(∑ j, c j*(1:ℝ)^(2*j.val))-1| := by
  apply muntz_even_symmetry_obstruction (fun x => ∑ j, c j*x^(2*j.val))
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_mul]
  norm_num

theorem muntz_integrated_example_coefficient :
    ⟪naturalPower 0,naturalPower 1⟫_ℝ / ⟪naturalPower 1,naturalPower 1⟫_ℝ = 3/2 ∧
    ‖muntzPower 1 (by norm_num) - (3/4:ℝ) • muntzPower 2 (by norm_num)‖ ≤ 1/2 := by
  constructor
  · unfold naturalPower
    rw [sparse_power_inner,sparse_power_inner]
    norm_num
  · rw [muntz_integrated_example.1]
    norm_num

/-- Math Workspace anchor: h-cb701b407fb4590b
任意有限指数删去后 C₀ 真稠密性不变，保留常数仍在 C[0,1] 真稠密、删常数则不稠密。 -/
theorem muntz_finite_deletion_with_constant (a : ℕ→ℝ) (ha : ∀ j, 0<a j) (hi : Function.Injective a)
    (ht : Tendsto a atTop atTop) (hs : ¬Summable (fun j => 1/a j)) (s : Finset ℕ) :
    Dense (((muntzRemovedSpace a ha s ⊔ ℝ ∙ ContinuousMap.const MuntzInterval (1:ℝ)) : Submodule ℝ MuntzContinuous) : Set MuntzContinuous) ∧
      ¬Dense (muntzRemovedSpace a ha s : Set MuntzContinuous) := by
  let V := muntzRemovedSpace a ha s ⊔ ℝ ∙ ContinuousMap.const MuntzInterval (1:ℝ)
  have hzero : muntzZeroSpace ≤ V.topologicalClosure := by
    rw [← muntz_finite_deletion a ha hi ht hs s]
    exact Submodule.topologicalClosure_mono le_sup_left
  refine ⟨?_,?_⟩
  · intro f
    change f∈V.topologicalClosure
    have hc : ContinuousMap.const MuntzInterval (f muntzZero) ∈ V := by
      apply (show ℝ ∙ ContinuousMap.const MuntzInterval (1:ℝ) ≤ V from le_sup_right)
      rw [Submodule.mem_span_singleton]
      refine ⟨f muntzZero,?_⟩
      ext x
      simp [smul_eq_mul]
    have hr : muntzRemoveConstant f ∈ muntzZeroSpace := by
      change f muntzZero-f muntzZero=0
      ring
    have hh := V.topologicalClosure.add_mem (hzero hr) (show _∈V.topologicalClosure from subset_closure hc)
    convert hh using 1
    ext x
    change f x=(f x-f muntzZero)+f muntzZero
    ring
  · intro hd
    have hm := hd (ContinuousMap.const MuntzInterval (1:ℝ))
    change ContinuousMap.const MuntzInterval (1:ℝ) ∈ (muntzRemovedSpace a ha s).topologicalClosure at hm
    rw [muntz_finite_deletion a ha hi ht hs s] at hm
    change (1:ℝ)=0 at hm
    norm_num at hm

theorem muntz_off_table_uniform_obstruction (a : ℕ→ℝ) (ha : ∀ j, 0≤a j)
    (hi : Function.Injective a) (q : ℝ) (hq : 0<q) (hneq : ∀ j, q≠a j)
    (hs : Summable (fun j => sparseMuntzTerm (a j+1/2))) :
    ∃ d : ℝ, 0<d ∧ ∀ p∈muntzSpace a ha, d≤‖muntzPower q hq.le-p‖ := by
  let U := sparsePowerInfiniteSpace a (fun j => by linarith [ha j])
  refine ⟨Metric.infDist (sparsePower q (by linarith)) (U:Set SparsePowerL2),
    muntz_off_table_positive_distance a _ hi q _ hneq hs,?_⟩
  intro p hp
  have hm : muntzL2Linear p ∈ U := muntz_L2_space_le a ha (Submodule.mem_map.mpr ⟨p,hp,rfl⟩)
  have hh := Metric.infDist_le_dist_of_mem hm (x:=sparsePower q (by linarith))
  rw [dist_eq_norm,← muntz_L2_power q hq.le,← map_sub] at hh
  have hb := hh.trans (muntz_L2_norm (muntzPower q hq.le-p))
  rw [muntz_L2_power] at hb
  exact hb

end
end MathLibrary.ApproximationTheory
