import MathLibrary.ApproximationTheory.KorovkinMoments
import MathLibrary.ApproximationTheory.BernsteinBias
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.ApproximationTheory.Kantorovich
open Korovkin
open Set Filter MeasureTheory Topology
open scoped BigOperators unitInterval ENNReal
noncomputable section

def aPower (j : ℕ) (x : I) : C(I,ℝ) := (kId-(x:ℝ) • (1:C(I,ℝ)))^j
def aMoment (L : PosOp I) (j : ℕ) (x : I) : ℝ := L (aPower j x) x

theorem a_power_eval (j : ℕ) (x t : I) : aPower j x t = ((t:ℝ)-(x:ℝ))^j := by
  simp [aPower,kId]

theorem a_even_moment (L : PosOp I) (j : ℕ) (hj : Even j) (x : I) : 0≤aMoment L j x := by
  apply ContinuousMap.le_def.mp (L.map_nonneg _) x
  apply ContinuousMap.le_def.mpr
  intro t
  simpa [a_power_eval] using hj.pow_nonneg ((t:ℝ)-(x:ℝ))

def aUniform (u : ℕ→I→ℝ) (v : I→ℝ) : Prop :=
  ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : I, |u n x-v x|<ε

theorem aUniform_iff_tendsto (u : ℕ→C(I,ℝ)) (v : C(I,ℝ)) :
    aUniform (fun n x=>u n x) v ↔ Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero,Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩:=h (ε/2) (by positivity)
    refine ⟨N,fun n hn=>?_⟩
    have hh : ‖u n-v‖≤ε/2 :=
      (ContinuousMap.norm_le _ (by positivity)).mpr fun x=>by
        simpa [Real.norm_eq_abs] using (hN n hn x).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    linarith
  · intro h ε hε
    obtain ⟨N,hN⟩:=h ε hε
    refine ⟨N,fun n hn x=>?_⟩
    have hh:=hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] at hh
    exact (by simpa [Real.norm_eq_abs] using (u n-v).norm_coe_le_norm x : |u n x-v x|≤‖u n-v‖).trans_lt hh

theorem aUniform_add {u v : ℕ→I→ℝ} {a b : I→ℝ} (hu : aUniform u a) (hv : aUniform v b) :
  aUniform (fun n x=>u n x+v n x) (fun x=>a x+b x) := by
  intro ε hε
  obtain ⟨N1,h1⟩:=hu (ε/2) (by positivity)
  obtain ⟨N2,h2⟩:=hv (ε/2) (by positivity)
  refine ⟨max N1 N2,fun n hn x=>?_⟩
  rw [show u n x+v n x-(a x+b x)=(u n x-a x)+(v n x-b x) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [h1 n ((le_max_left _ _).trans hn) x,h2 n ((le_max_right _ _).trans hn) x])

theorem aUniform_mul_const {u : ℕ→I→ℝ} {a : I→ℝ} (hu : aUniform u a) (g : C(I,ℝ)) :
    aUniform (fun n x=>g x*u n x) (fun x=>g x*a x) := by
  intro ε hε
  obtain ⟨N,hN⟩:=hu (ε/(‖g‖+1)) (by positivity)
  refine ⟨N,fun n hn x=>?_⟩
  rw [← mul_sub,abs_mul]
  have hg : |g x|≤‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
  have hh := hN n hn x
  calc
    _ ≤ (‖g‖+1)*|u n x-a x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (‖g‖+1)*(ε/(‖g‖+1)) := mul_lt_mul_of_pos_left hh (by positivity)
    _ = _ := by field_simp

def aResidual (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (x : I) : C(I,ℝ) :=
  biasF f hf.continuousOn - (f x) • (1:C(I,ℝ)) -
    iteratedDerivWithin 1 f (Icc 0 1) x • aPower 1 x -
    (iteratedDerivWithin 2 f (Icc 0 1) x/2) • aPower 2 x

theorem a_residual_eval (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (x t : I) :
    aResidual f hf x t=f t-biasTaylor f 2 x t := by
  rw [bias_taylor_eval]
  norm_num [Finset.sum_range_succ,iteratedDerivWithin_zero,aResidual,biasF,a_power_eval]
  ring

theorem a_residual_bound (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) {ε : ℝ} (hε : 0<ε) :
    ∃ C≥0, ∀ x t : I, |aResidual f hf x t|≤ε*((t:ℝ)-x)^2+C*((t:ℝ)-x)^4 := by
  obtain ⟨C,hC,h⟩ := bias_taylor_residual_bound f 1 (by decide) (by simpa using hf) ε hε
  exact ⟨C,hC,fun x t=>by rw [a_residual_eval];exact h x t⟩

theorem a_residual_operator (L : PosOp I) (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (ε C : ℝ) (h : ∀ x t : I, |aResidual f hf x t|≤ε*((t:ℝ)-x)^2+C*((t:ℝ)-x)^4) (x : I) :
    |L (aResidual f hf x) x|≤ε*aMoment L 2 x+C*aMoment L 4 x := by
  have hh : kAbs (aResidual f hf x) ≤ ε • aPower 2 x+C • aPower 4 x := by
    apply ContinuousMap.le_def.mpr
    intro t
    simpa [kAbs,a_power_eval] using h x t
  have hm := ContinuousMap.le_def.mp (L.toOrderHom.monotone hh) x
  change L (kAbs (aResidual f hf x)) x ≤ L (ε • aPower 2 x+C • aPower 4 x) x at hm
  rw [map_add,map_smul,map_smul] at hm
  exact (k_abs_estimate L (aResidual f hf x) x).1.trans hm

theorem a_taylor_identity (L : PosOp I) (h1 : L 1=1) (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (x : I) :
    L (biasF f hf.continuousOn) x-f x =
      iteratedDerivWithin 1 f (Icc 0 1) x*aMoment L 1 x+
      (iteratedDerivWithin 2 f (Icc 0 1) x/2)*aMoment L 2 x+L (aResidual f hf x) x := by
  unfold aResidual aMoment
  rw [map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,h1]
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  ring

theorem a_residual_uniform (L : ℕ→PosOp I) (r : ℕ→ℝ) (hr : ∀ n, 0≤r n)
    (a : C(I,ℝ)) (h2 : aUniform (fun n x=>r n*aMoment (L n) 2 x) a)
    (h4 : aUniform (fun n x=>r n*aMoment (L n) 4 x) (fun _=>0))
    (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    aUniform (fun n x=>r n*L n (aResidual f hf x) x) (fun _=>0) := by
  intro ε hε
  obtain ⟨N1,hN1⟩:=h2 1 (by norm_num)
  let e:=ε/(2*(‖a‖+1))
  have he : 0<e := by dsimp [e];positivity
  obtain ⟨C,hC,hR⟩ := a_residual_bound f hf he
  obtain ⟨N2,hN2⟩:=h4 (ε/(2*(C+1))) (by positivity)
  refine ⟨max N1 N2,fun n hn x=>?_⟩
  have h2b : r n*aMoment (L n) 2 x ≤ ‖a‖+1 := by
    have h := hN1 n ((le_max_left _ _).trans hn) x
    have ha : a x≤‖a‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm x)
    linarith [le_abs_self (r n*aMoment (L n) 2 x-a x)]
  have h4b : r n*aMoment (L n) 4 x < ε/(2*(C+1)) := by
    have h:=hN2 n ((le_max_right _ _).trans hn) x
    simpa [abs_of_nonneg (mul_nonneg (hr n) (a_even_moment _ 4 (by decide) x))] using h
  have h := mul_le_mul_of_nonneg_left (a_residual_operator (L n) f hf e C hR x) (hr n)
  rw [sub_zero,abs_mul,abs_of_nonneg (hr n)]
  calc
    _ ≤ e*(r n*aMoment (L n) 2 x)+C*(r n*aMoment (L n) 4 x) := by linarith
    _ ≤ e*(‖a‖+1)+C*(r n*aMoment (L n) 4 x) := add_le_add_left (mul_le_mul_of_nonneg_left h2b he.le) _
    _ < e*(‖a‖+1)+(C+1)*(ε/(2*(C+1))) := by
      apply add_lt_add_right
      calc
        _ ≤ (C+1)*(r n*aMoment (L n) 4 x) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hr n) (a_even_moment _ 4 (by decide) x))
        _ < _ := mul_lt_mul_of_pos_left h4b (by positivity)
    _ = ε := by dsimp [e];field_simp;ring

theorem a_general_asymptotic (L : ℕ→PosOp I) (r : ℕ→ℝ) (hr : ∀ n, 0≤r n)
    (h1 : ∀ n,L n 1=1) (b a : C(I,ℝ))
    (hb : aUniform (fun n x=>r n*aMoment (L n) 1 x) b)
    (ha : aUniform (fun n x=>r n*aMoment (L n) 2 x) a)
    (h4 : aUniform (fun n x=>r n*aMoment (L n) 4 x) (fun _=>0))
    (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    aUniform (fun n x=>r n*(L n (biasF f hf.continuousOn) x-f x))
      (fun x=>b x*iteratedDerivWithin 1 f (Icc 0 1) x+a x*iteratedDerivWithin 2 f (Icc 0 1) x/2) := by
  let g1 := shapeTarget 1 f (hf.of_le (by norm_num))
  let g2 := (1/2:ℝ) • shapeTarget 2 f hf
  have h := aUniform_add (aUniform_add (aUniform_mul_const hb g1) (aUniform_mul_const ha g2))
      (a_residual_uniform L r hr a ha h4 f hf)
  intro ε hε
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,fun n hn x=>?_⟩
  have hh:=hN n hn x
  change |g1 x*(r n*aMoment (L n) 1 x)+g2 x*(r n*aMoment (L n) 2 x)+r n*L n (aResidual f hf x) x-
    (g1 x*b x+g2 x*a x+0)|<ε at hh
  change |r n*(L n (biasF f hf.continuousOn) x-f x)-(b x*iteratedDerivWithin 1 f (Icc 0 1) x+a x*iteratedDerivWithin 2 f (Icc 0 1) x/2)|<ε
  rw [a_taylor_identity (L n) (h1 n) f hf x]
  convert hh using 2
  simp [g1,g2,shapeTarget]
  ring


def aClip (t : ℝ) : I := Set.projIcc 0 1 (by norm_num) t

theorem a_clip_value (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (aClip t:ℝ)=t := by
  rw [aClip,Set.projIcc_of_mem _ ht]

theorem a_clip_cont : Continuous aClip := continuous_projIcc (h := by norm_num)

def aSample (n : ℕ) (k : Fin (n+1)) (u : ℝ) : I :=
  aClip (((k:ℝ)+u)/(n+1))

theorem a_sample_cont (n : ℕ) (k : Fin (n+1)) : Continuous (aSample n k) :=
  a_clip_cont.comp (by fun_prop)

theorem a_sample_value (n : ℕ) (k : Fin (n+1)) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    (aSample n k u:ℝ)=((k:ℝ)+u)/(n+1) := by
  apply a_clip_value
  constructor
  · exact div_nonneg (add_nonneg (by positivity) hu.1) (by positivity)
  · apply (div_le_one (by positivity : (0:ℝ)<n+1)).mpr
    have hk : (k:ℝ)≤n := by exact_mod_cast k.is_le
    linarith [hu.2]

def aAverage (n : ℕ) (k : Fin (n+1)) (f : C(I,ℝ)) : ℝ :=
  ∫ u in (0:ℝ)..1, f (aSample n k u)

theorem a_average_interval (n : ℕ) (k : Fin (n+1)) (f : C(I,ℝ)) :
    aAverage n k f=(n+1:ℝ)*∫ t in ((k:ℝ)/(n+1))..(((k:ℝ)+1)/(n+1)), f (aClip t) := by
  let g := fun t:ℝ => f (aClip t)
  have h := intervalIntegral.integral_comp_add_div (f:=g) (a:=0) (b:=1)
    (c:=(n+1:ℝ)) (by positivity) ((k:ℝ)/(n+1))
  simp only [zero_div,add_zero,smul_eq_mul] at h
  rw [← add_div] at h
  convert h using 2
  apply intervalIntegral.integral_congr
  intro u _
  change f (aClip (((k:ℝ)+u)/(n+1)))=f (aClip ((k:ℝ)/(n+1)+u/(n+1)))
  rw [add_div]

theorem a_avg_integrable (n : ℕ) (k : Fin (n+1)) (f : C(I,ℝ)) :
    IntervalIntegrable (fun u:ℝ => f (aSample n k u)) volume 0 1 :=
  (f.continuous.comp (a_sample_cont n k)).intervalIntegrable _ _

theorem a_avg_one (n : ℕ) (k : Fin (n+1)) : aAverage n k 1=1 := by
  simp [aAverage]

theorem a_avg_add (n : ℕ) (k : Fin (n+1)) (f g : C(I,ℝ)) :
    aAverage n k (f+g)=aAverage n k f+aAverage n k g := by
  unfold aAverage
  exact intervalIntegral.integral_add (a_avg_integrable n k f) (a_avg_integrable n k g)

theorem a_avg_smul (n : ℕ) (k : Fin (n+1)) (c : ℝ) (f : C(I,ℝ)) :
    aAverage n k (c • f)=c*aAverage n k f := by
  unfold aAverage
  exact intervalIntegral.integral_const_mul _ _

theorem a_avg_mono (n : ℕ) (k : Fin (n+1)) (f g : C(I,ℝ)) (h : f≤g) :
    aAverage n k f≤aAverage n k g :=
  intervalIntegral.integral_mono_on (by norm_num) (a_avg_integrable n k f)
    (a_avg_integrable n k g) (fun u _=>h (aSample n k u))

def aK (n : ℕ) : PosOp I where
  toFun f := ∑ k : Fin (n+1), aAverage n k f • bernstein n k
  map_add' f g := by
    simp_rw [a_avg_add,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply,a_avg_smul, mul_smul,Finset.smul_sum]
  monotone' f g h := by
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.coe_smul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (a_avg_mono n k f g h) bernstein_nonneg

theorem a_K_eval (n : ℕ) (f : C(I,ℝ)) (x : I) :
    aK n f x=∑ k : Fin (n+1), bernstein n k x*aAverage n k f := by
  change (∑ k : Fin (n+1), aAverage n k f • bernstein n k) x=_
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.coe_smul,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem a_K_one (n : ℕ) : aK n 1=1 := by
  ext x
  simp [a_K_eval,a_avg_one]

theorem a_K_interval_formula (n : ℕ) (f : C(I,ℝ)) (x : I) :
    aK n f x=(n+1:ℝ)*∑ k : Fin (n+1),bernstein n k x*
      (∫ t in ((k:ℝ)/(n+1))..(((k:ℝ)+1)/(n+1)),f (aClip t)) := by
  rw [a_K_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [a_average_interval]
  ring

-- Product probability of the binomial count and independent uniform variable.
def aUniformMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance aUniformMeasure_prob : IsProbabilityMeasure aUniformMeasure := by
  constructor
  simp [aUniformMeasure,Real.volume_Icc]

local instance (n : ℕ) : MeasurableSpace (Fin (n+1)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin (n+1)) := ⟨fun _=>trivial⟩

def aJoint (n : ℕ) (x : I) : Measure (Fin (n+1) × ℝ) :=
  (kBinomialPMF n x).toMeasure.prod aUniformMeasure

instance aJoint_prob (n : ℕ) (x : I) : IsProbabilityMeasure (aJoint n x) := by
  unfold aJoint
  infer_instance

theorem a_average_uniform (n : ℕ) (k : Fin (n+1)) (f : C(I,ℝ)) :
    aAverage n k f=∫ u, f (aSample n k u) ∂aUniformMeasure := by
  unfold aAverage aUniformMeasure
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  exact (MeasureTheory.integral_Icc_eq_integral_Ioc).symm

/-- Math Workspace anchor: h-11d15825bfa9663c
实际局部区间积分 Kantorovich 算子，正性、线性、精确保常数和真实独立二项变量与均匀变量的概率期望表示。 -/
theorem a_K_expectation (n : ℕ) (f : C(I,ℝ)) (x : I) :
    aK n f x=∫ p, f (aSample n p.1 p.2) ∂aJoint n x := by
  rw [aJoint,integral_prod]
  · rw [PMF.integral_eq_sum,a_K_eval]
    simp only [k_binomial_pmf,smul_eq_mul,a_average_uniform]
  · apply Integrable.of_bound (C:=‖f‖)
    · apply Measurable.aestronglyMeasurable
      -- measurable on finite-slice product
      apply measurable_from_prod_countable_right
      intro k
      exact (f.continuous.comp (a_sample_cont n k)).measurable
    · exact ae_of_all _ fun p=>f.norm_coe_le_norm _


def aRaw (n : ℕ) (k : Fin (n+1)) (x : I) : ℝ := (k:ℝ)-(n:ℝ)*x

theorem a_center_sample (n : ℕ) (k : Fin (n+1)) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (x : I) :
    (aSample n k u:ℝ)-(x:ℝ)=(aRaw n k x+u-(x:ℝ))/(n+1) := by
  rw [a_sample_value n k u hu]
  unfold aRaw
  field_simp
  ring

theorem a_interval_shift_pow (c : ℝ) (j : ℕ) :
    ∫ u in (0:ℝ)..1,(c+u)^j = ((c+1)^(j+1)-c^(j+1))/(j+1) := by
  have h := intervalIntegral.integral_comp_add_left (f:=fun t:ℝ=>t^j) (a:=0) (b:=1) c
  rw [h,add_zero,integral_pow]

theorem a_avg_moment_exact (n : ℕ) (k : Fin (n+1)) (x : I) (j : ℕ) :
    aAverage n k (aPower j x) =
      (((aRaw n k x-(x:ℝ)+1)^(j+1)-(aRaw n k x-(x:ℝ))^(j+1))/(j+1))/(n+1:ℝ)^j := by
  unfold aAverage
  have he : ∫ u in (0:ℝ)..1, aPower j x (aSample n k u) =
    ∫ u in (0:ℝ)..1,(aRaw n k x-(x:ℝ)+u)^j / (n+1:ℝ)^j := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hu
    change aPower j x (aSample n k u)=_
    rw [a_power_eval,a_center_sample n k u hu',div_pow]
    congr 2
    ring
  rw [he,intervalIntegral.integral_div,a_interval_shift_pow]

theorem a_avg_center_one (n : ℕ) (k : Fin (n+1)) (x : I) :
    aAverage n k (aPower 1 x)=(aRaw n k x+(1/2-(x:ℝ)))/(n+1) := by
  rw [a_avg_moment_exact]
  push_cast
  field_simp
  ring

theorem a_avg_center_two (n : ℕ) (k : Fin (n+1)) (x : I) :
    aAverage n k (aPower 2 x)=((aRaw n k x+(1/2-(x:ℝ)))^2+1/12)/(n+1:ℝ)^2 := by
  rw [a_avg_moment_exact]
  push_cast
  field_simp
  ring

theorem a_raw_sum (n j : ℕ) (x : I) :
    (∑ k : Fin (n+1), bernstein n k x*(aRaw n k x)^j)=biasRaw n j x := by
  unfold biasRaw
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [aRaw,mul_comm]

theorem a_K_first_moment (n : ℕ) (x : I) :
    aMoment (aK n) 1 x=(1/2-(x:ℝ))/(n+1) := by
  rw [aMoment,a_K_eval]
  simp_rw [a_avg_center_one,← mul_div_assoc,mul_add]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,bernstein.probability,one_mul]
  have hh := a_raw_sum n 1 x
  simp only [pow_one,bias_raw_one] at hh
  rw [hh,zero_add]

/-- Math Workspace anchor: h-8869a3cea745f539
任意 n、x 的 Kantorovich 中心一阶矩、二阶矩精确原式；二项四阶原矩精确上界 n+6/16 C(n,2)，Kantorovich 四阶矩关于 x 一致 O(n^−2)。 -/
theorem a_K_second_moment (n : ℕ) (x : I) :
    aMoment (aK n) 2 x=
      ((n:ℝ)*biasP x+1/12+(1/2-(x:ℝ))^2)/(n+1:ℝ)^2 := by
  rw [aMoment,a_K_eval]
  let c := 1/2-(x:ℝ)
  have he (k : Fin (n+1)) : bernstein n k x*aAverage n k (aPower 2 x)=
      (bernstein n k x*(aRaw n k x)^2+2*c*(bernstein n k x*(aRaw n k x))+
          (c^2+1/12)*bernstein n k x)/(n+1:ℝ)^2 := by
    rw [a_avg_center_two]
    dsimp [c]
    ring
  simp_rw [he,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
  have h1 := a_raw_sum n 1 x
  simp only [pow_one,bias_raw_one] at h1
  rw [a_raw_sum,h1,bernstein.probability,bias_raw_two]
  dsimp [c]
  ring

theorem a_fourth_split (a b : ℝ) : (a+b)^4≤8*(a^4+b^4) := by
  have h : (a+b)^2≤2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have hn : 0≤2*(a^2+b^2) := by positivity
  have hs := mul_le_mul h h (sq_nonneg _) hn
  nlinarith [sq_nonneg (a^2-b^2)]

theorem a_avg_four_bound (n : ℕ) (k : Fin (n+1)) (x : I) :
    aAverage n k (aPower 4 x)≤8*((aRaw n k x)^4+1)/(n+1:ℝ)^4 := by
  unfold aAverage
  have h : ∀ u∈Icc (0:ℝ) 1, aPower 4 x (aSample n k u)≤8*((aRaw n k x)^4+1)/(n+1:ℝ)^4 := by
    intro u hu
    rw [a_power_eval,a_center_sample n k u hu,div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hd : |u-(x:ℝ)|≤1 := abs_le.mpr ⟨by linarith [hu.1,x.property.2],by linarith [hu.2,x.property.1]⟩
    have hpow : (u-(x:ℝ))^4≤1 := by
      rw [← (show Even (4:ℕ) by decide).pow_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hd 4
    have hs := a_fourth_split (aRaw n k x) (u-(x:ℝ))
    rw [← add_sub_assoc] at hs
    linarith
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (a_avg_integrable n k (aPower 4 x)) (continuous_const.intervalIntegrable 0 1) h
  simpa using hi

theorem a_K_fourth_bound (n : ℕ) (x : I) :
    aMoment (aK n) 4 x≤40/(n+1:ℝ)^2 := by
  rw [aMoment,a_K_eval]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left
      (a_avg_four_bound n k x) (bernstein_nonneg (n:=n) (ν:=k) (x:=x)))
  refine h.trans ?_
  have he (k : Fin (n+1)) : bernstein n k x*(8*(aRaw n k x^4+1)/(n+1:ℝ)^4)=
      (8*(bernstein n k x*(aRaw n k x)^4)+8*bernstein n k x)/(n+1:ℝ)^4 := by ring
  simp_rw [he,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [a_raw_sum,bernstein.probability,bias_raw_four]
  simp only [mul_one]
  have hp:=bias_p_bounds x
  have hp2 : biasP x^2≤1 := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have hn : 0≤(n:ℝ) := by positivity
  have hz : 8*(3*(n:ℝ)^2*biasP x^2+(n:ℝ)*biasP x*(1-6*biasP x))+8 ≤ 40*(n+1:ℝ)^2 := by
    have h1 := mul_le_mul_of_nonneg_left hp2 (show 0≤3*(n:ℝ)^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hp.2 hn
    have h3 : 0≤(n:ℝ)*biasP x^2 := by positivity
    nlinarith
  calc
    _ ≤ (40*(n+1:ℝ)^2)/(n+1:ℝ)^4 := div_le_div_of_nonneg_right hz (by positivity)
    _ = 40/(n+1:ℝ)^2 := by field_simp


def aDrift : C(I,ℝ) := ContinuousMap.const I (1/2:ℝ)-kId
def aDiffusion : C(I,ℝ) := kId*(1-kId)
theorem a_drift_eval (x : I) : aDrift x=1/2-(x:ℝ) := rfl
theorem a_diffusion_eval (x : I) : aDiffusion x=biasP x := rfl

theorem a_drift_bound (x : I) : |aDrift x|≤1/2 :=
  abs_le.mpr ⟨by change -(1/2:ℝ)≤1/2-(x:ℝ);linarith [x.property.2],
    by change (1/2:ℝ)-(x:ℝ)≤1/2;linarith [x.property.1]⟩

theorem aUniform_bounded_by {u : ℕ→I→ℝ} {a : I→ℝ} (q : ℕ→ℝ)
    (hq : Tendsto q atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ x, |u n x-a x|≤q n) : aUniform u a := by
  intro ε hε
  obtain ⟨N1,h1⟩:=Metric.tendsto_atTop.mp hq ε hε
  obtain ⟨N2,h2⟩:=eventually_atTop.mp h
  refine ⟨max N1 N2,fun n hn x=>?_⟩
  have hb:=h1 n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq,sub_zero] at hb
  exact (h2 n ((le_max_right _ _).trans hn) x).trans_lt ((le_abs_self _).trans_lt hb)

theorem a_div_succ_tendsto (C : ℝ) : Tendsto (fun n:ℕ=> C/(n+1:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def,Nat.cast_add,Nat.cast_one] using h

theorem a_K_first_rate (n : ℕ) (x : I) :
    |(n:ℝ)*aMoment (aK n) 1 x-aDrift x|≤1/(n+1:ℝ) := by
  rw [a_K_first_moment,a_drift_eval]
  have he : (n:ℝ)*((1/2-(x:ℝ))/(n+1))-(1/2-(x:ℝ))=-(1/2-(x:ℝ))/(n+1) := by field_simp;ring
  rw [he,abs_div,abs_neg,abs_of_nonneg (by positivity : 0≤(n+1:ℝ))]
  exact div_le_div_of_nonneg_right ((a_drift_bound x).trans (by norm_num)) (by positivity)

theorem a_K_second_rate (n : ℕ) (x : I) :
    |(n:ℝ)*aMoment (aK n) 2 x-aDiffusion x|≤4/(n+1:ℝ) := by
  rw [a_K_second_moment,a_diffusion_eval]
  let c:=1/2-(x:ℝ)
  let p:=biasP x
  have hc : |c|≤1/2 := a_drift_bound x
  have hc2 : c^2≤1/4 := by nlinarith [abs_le.mp hc]
  have hp := bias_p_bounds x
  have hn : 0≤(n:ℝ) := by positivity
  change |(n:ℝ)*((n*p+1/12+c^2)/(n+1)^2)-p|≤_
  have he : (n:ℝ)*((n*p+1/12+c^2)/(n+1)^2)-p=((n:ℝ)*(1/12+c^2)-(2*(n:ℝ)+1)*p)/(n+1:ℝ)^2 := by field_simp;ring
  rw [he,abs_div,abs_of_nonneg (by positivity : 0≤(n+1:ℝ)^2)]
  have hb : |(n:ℝ)*(1/12+c^2)-(2*(n:ℝ)+1)*p|≤4*(n+1:ℝ) := by
    have h := abs_sub ((n:ℝ)*(1/12+c^2)) ((2*(n:ℝ)+1)*p)
    rw [abs_of_nonneg (by positivity : 0≤(n:ℝ)*(1/12+c^2)),abs_of_nonneg (mul_nonneg (by positivity) hp.1)] at h
    have h1 := mul_le_mul_of_nonneg_left (show 1/12+c^2≤1 by linarith) hn
    have h2 := mul_le_mul_of_nonneg_left hp.2 (show 0≤2*(n:ℝ)+1 by positivity)
    linarith
  calc
    _ ≤ (4*(n+1:ℝ))/(n+1:ℝ)^2 := div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

theorem a_K_fourth_rate (n : ℕ) (x : I) :
    |(n:ℝ)*aMoment (aK n) 4 x-0|≤40/(n+1:ℝ) := by
  rw [sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (a_even_moment _ 4 (by decide) x))]
  calc
    _ ≤ (n:ℝ)*(40/(n+1:ℝ)^2) := mul_le_mul_of_nonneg_left (a_K_fourth_bound n x) (by positivity)
    _ ≤ (n+1:ℝ)*(40/(n+1:ℝ)^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

theorem a_K_moments_uniform :
    aUniform (fun n x=>(n:ℝ)*aMoment (aK n) 1 x) aDrift ∧
    aUniform (fun n x=>(n:ℝ)*aMoment (aK n) 2 x) aDiffusion ∧
    aUniform (fun n x=>(n:ℝ)*aMoment (aK n) 4 x) (fun _=>0) :=
  ⟨aUniform_bounded_by _ (a_div_succ_tendsto 1) (Eventually.of_forall a_K_first_rate),
  aUniform_bounded_by _ (a_div_succ_tendsto 4) (Eventually.of_forall a_K_second_rate),
  aUniform_bounded_by _ (a_div_succ_tendsto 40) (Eventually.of_forall a_K_fourth_rate)⟩

def aLead (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) : C(I,ℝ) :=
  aDrift*shapeTarget 1 f (hf.of_le (by norm_num))+(1/2:ℝ) • (aDiffusion*shapeTarget 2 f hf)

theorem a_lead_eval (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (x : I) :
    aLead f hf x=(1/2-(x:ℝ))*iteratedDerivWithin 1 f (Icc 0 1) x+
      biasP x*iteratedDerivWithin 2 f (Icc 0 1) x/2 := by
  simp [aLead,a_drift_eval,a_diffusion_eval,shapeTarget]
  ring

/-- Math Workspace anchor: h-9c1d656d8dcca6aa
真实 Kantorovich 算子，在任意闭区间 C² 函数上 n(K_nf−f) 一致趋于 (1/2−x) f′+x(1−x) f″/2。 -/
theorem a_K_asymptotic (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    Tendsto (fun n : ℕ=>(n:ℝ) • (aK n (biasF f hf.continuousOn)-biasF f hf.continuousOn)) atTop (𝓝 (aLead f hf)) := by
  apply (aUniform_iff_tendsto _ _).mp
  have h := a_general_asymptotic aK (fun n=>(n:ℝ)) (fun n=>by positivity) a_K_one aDrift aDiffusion
    a_K_moments_uniform.1 a_K_moments_uniform.2.1 a_K_moments_uniform.2.2 f hf
  change aUniform (fun n x=>(n:ℝ)*(aK n (biasF f hf.continuousOn) x-f x)) (aLead f hf)
  have he : (⇑(aLead f hf)) = (fun x=>aDrift x*iteratedDerivWithin 1 f (Icc 0 1) x + aDiffusion x*iteratedDerivWithin 2 f (Icc 0 1) x/2) := by
    funext x
    rw [a_lead_eval,a_drift_eval,a_diffusion_eval]
  rw [he]
  exact h


theorem a_lead_zero_const (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (hz : aLead f hf=0) : ∀ x : I, f x=f 0 := by
  let d := fun t:ℝ=>iteratedDerivWithin 1 f (Icc 0 1) t
  let G := fun t:ℝ=>t*(1-t)*d t
  have hchain:=shape_chain_of_contDiff 2 f hf
  have hcont : ContinuousOn G (Icc 0 1) := by
    apply ContinuousOn.mul (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
    exact hchain.1 1 (by decide)
  have hG (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt G 0 t := by
    have h := hchain.2 1 (by decide) t ht
    have hpoly : HasDerivAt (fun t:ℝ=>t*(1-t)) (1-2*t) t := by
      convert (hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) using 1
      simp [id]
      ring
    let x : I := ⟨t,ht.1.le,ht.2.le⟩
    have hp := congrArg (fun g:C(I,ℝ)=>g x) hz
    change aLead f hf x=0 at hp
    rw [a_lead_eval] at hp
    change (1/2-t)*d t+t*(1-t)*iteratedDerivWithin 2 f (Icc 0 1) t/2=0 at hp
    have H := hpoly.mul h
    convert H using 1
    change 0=(1-2*t)*d t+t*(1-t)*iteratedDerivWithin 2 f (Icc 0 1) t
    nlinarith
  have hG0 : ∀ t∈Icc (0:ℝ) 1,G t=0 := by
    intro t ht
    by_cases h0 : t=0
    · simp [G,h0]
    have hpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    obtain ⟨z,hz',he⟩ := exists_deriv_eq_slope G hpos
      (hcont.mono (fun y hy=>⟨hy.1,hy.2.trans ht.2⟩))
      (fun y hy => (hG y ⟨hy.1,hy.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hG z ⟨hz'.1,hz'.2.trans_le ht.2⟩).deriv] at he
    have hh := (eq_div_iff (by linarith : t-0≠0)).mp he
    have hzero : G 0=0 := by simp [G]
    rw [hzero,sub_zero,zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hd0 (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt f 0 t := by
    have h := hG0 t ⟨ht.1.le,ht.2.le⟩
    change t*(1-t)*d t=0 at h
    have hz := (mul_eq_zero.mp h).resolve_left (ne_of_gt (mul_pos ht.1 (sub_pos.mpr ht.2)))
    have h' := hchain.2 0 (by decide) t ht
    simpa [iteratedDerivWithin_zero,hz,d] using h'
  intro x
  by_cases h0 : (x:ℝ)=0
  · simp [h0]
  have hpos : 0<(x:ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm h0)
  obtain ⟨z,hz',he⟩:=exists_deriv_eq_slope f hpos
    (hf.continuousOn.mono (fun y hy=>⟨hy.1,hy.2.trans x.property.2⟩))
    (fun y hy => (hd0 y ⟨hy.1,hy.2.trans_le x.property.2⟩).differentiableAt.differentiableWithinAt)
  rw [(hd0 z ⟨hz'.1,hz'.2.trans_le x.property.2⟩).deriv] at he
  have hh := (eq_div_iff (by linarith : (x:ℝ)-0≠0)).mp he
  linarith

theorem a_K_constants (n : ℕ) (c : ℝ) :
    aK n (ContinuousMap.const I c)=ContinuousMap.const I c := by
  have he : ContinuousMap.const I c = c • (1:C(I,ℝ)) := by ext x; simp
  rw [he,map_smul,a_K_one]

theorem a_saturation_scaled (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    Tendsto (fun n:ℕ=>(n:ℝ)*‖aK n (biasF f hf.continuousOn)-biasF f hf.continuousOn‖) atTop (𝓝 0) ↔
      ∀ x : I, f x=f 0 := by
  constructor
  · intro h
    have h0 : Tendsto (fun n:ℕ=>(n:ℝ) • (aK n (biasF f hf.continuousOn)-biasF f hf.continuousOn)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [norm_smul,Real.norm_natCast] using h
    exact a_lead_zero_const f hf (tendsto_nhds_unique (a_K_asymptotic f hf) h0)
  · intro h
    have he : biasF f hf.continuousOn=ContinuousMap.const I (f 0) := by ext x; exact h x
    simp [he,a_K_constants]

theorem a_little_o_equiv (u : ℕ→ℝ) :
    (u =o[atTop] (fun n:ℕ=>1/(n:ℝ))) ↔ Tendsto (fun n:ℕ=>(n:ℝ)*u n) atTop (𝓝 0) := by
  have he : ∀ᶠ n : ℕ in atTop, 0<n := eventually_gt_atTop 0
  rw [Asymptotics.isLittleO_iff_tendsto' (he.mono fun n hn hn' => by
    have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
    exact (one_div_ne_zero hnR hn').elim)]
  have hc : (fun n : ℕ=>u n / (1/(n:ℝ))) =ᶠ[atTop] (fun n : ℕ=>(n:ℝ)*u n) := by
    apply he.mono
    intro n hn
    have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp
  exact tendsto_congr' hc

/-- Math Workspace anchor: h-0264f0b6b2b89e15
闭区间 C² 中真实 Kantorovich 一致误差 o(1/n) 当且仅当函数恒定；不扩大至没有正则性条件的一般连续函数。 -/
theorem a_saturation (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ((fun n:ℕ=>‖aK n (biasF f hf.continuousOn)-biasF f hf.continuousOn‖)=o[atTop](fun n:ℕ=>1/(n:ℝ))) ↔
      ∀ x : I, f x=f 0 :=
  (a_little_o_equiv _).trans (a_saturation_scaled f hf)

theorem a_twice_tendsto : Tendsto (fun n:ℕ=>2*n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  exact (eventually_ge_atTop a).mono fun n hn => by omega

theorem a_K_extrapolate (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    Tendsto (fun n:ℕ=>(n:ℝ) • ((2:ℝ) • aK (2*n) (biasF f hf.continuousOn)-aK n (biasF f hf.continuousOn)-biasF f hf.continuousOn))
      atTop (𝓝 0) := by
  have h := ((a_K_asymptotic f hf).comp a_twice_tendsto).sub (a_K_asymptotic f hf)
  rw [sub_self] at h
  apply h.congr
  intro n
  ext x
  simp only [Function.comp_def,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Math Workspace anchor: h-2a94fb3b7b61845d
真实 Kantorovich 带符号外推 2K_{2n}−K_n−I 对所有闭区间 C² 函数一致 o(1/n)，保持常数的非负二项凸组合不能消除非恒定函数的主偏差。 -/
theorem a_K_extrapolate_little_o (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    (fun n:ℕ=>‖(2:ℝ) • aK (2*n) (biasF f hf.continuousOn)-aK n (biasF f hf.continuousOn)-biasF f hf.continuousOn‖)
      =o[atTop](fun n:ℕ=>1/(n:ℝ)) := by
  apply (a_little_o_equiv _).mpr
  have h := tendsto_zero_iff_norm_tendsto_zero.mp (a_K_extrapolate f hf)
  simpa [norm_smul,Real.norm_natCast] using h


theorem a_K_linear_error (n : ℕ) (x : I) :
    aK n kId x-(x:ℝ)=(1/2-(x:ℝ))/(n+1) := by
  have h := a_K_first_moment n x
  unfold aMoment aPower at h
  rw [pow_one,map_sub,map_smul,a_K_one] at h
  simpa using h

/-- Math Workspace anchor: h-1681f7aea663a7b5
一次函数的 Kantorovich 点误差恰为 (1/2−x)/(n+1)，一致范数 1/(2(n+1))，n 倍误差一致趋于 1/2−x，且与一般公式独立核对。 -/
theorem a_K_linear_norm (n : ℕ) : ‖aK n kId-kId‖=1/(2*(n+1:ℝ)) := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [ContinuousMap.sub_apply]
    change |aK n kId x-(x:ℝ)|≤_
    rw [a_K_linear_error,abs_div,abs_of_nonneg (by positivity : 0≤(n+1:ℝ))]
    have h := div_le_div_of_nonneg_right (a_drift_bound x) (by positivity : 0≤(n+1:ℝ))
    change |(1/2-(x:ℝ))|/(n+1)≤_ at h
    rw [show (1:ℝ)/(2*(n+1))=(1/2)/(n+1) by field_simp]
    exact h
  · have h := (aK n kId-kId).norm_coe_le_norm 0
    rw [ContinuousMap.sub_apply] at h
    change |aK n kId 0-(0:ℝ)|≤_ at h
    have h0 := a_K_linear_error n (0:I)
    change aK n kId 0-(0:ℝ)=_ at h0
    rw [h0] at h
    change |(1/2-(0:ℝ))/(n+1)|≤_ at h
    rw [abs_of_nonneg (by positivity : 0≤(1/2-(0:ℝ))/(n+1))] at h
    rw [show (1:ℝ)/(2*(n+1))=(1/2-(0:ℝ))/(n+1) by field_simp;ring]
    exact h

theorem a_K_linear_scaled :
    aUniform (fun n x=>(n:ℝ)*(aK n kId x-(x:ℝ))) aDrift := by
  apply aUniform_bounded_by _ (a_div_succ_tendsto 1) (Eventually.of_forall fun n x=>?_ )
  rw [a_K_linear_error]
  exact (by
    have h:=a_K_first_rate n x
    rw [a_K_first_moment] at h
    exact h)

theorem a_K_square_error (n : ℕ) (x : I) :
    aK n kSq x-(x:ℝ)^2 = 2*(x:ℝ)*aMoment (aK n) 1 x+aMoment (aK n) 2 x := by
  have he : kSq = aPower 2 x+(2*(x:ℝ)) • aPower 1 x+(x:ℝ)^2 • (1:C(I,ℝ)) := by
    ext t
    simp [a_power_eval,kSq,kId]
    ring
  have h := congrArg (fun g:C(I,ℝ)=>aK n g x) he
  change aK n kSq x = aK n (aPower 2 x+(2*(x:ℝ)) • aPower 1 x+(x:ℝ)^2 • (1:C(I,ℝ))) x at h
  rw [map_add,map_add,map_smul,map_smul,a_K_one] at h
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one] at h
  unfold aMoment
  linarith

def aSquareLead : C(I,ℝ) := (2:ℝ) • kId-(3:ℝ) • kSq

/-- Math Workspace anchor: h-6cdbacdbaab93948
平方函数 n 倍 Kantorovich 误差一致趋于 2x−3x²，按两中心矩计算与一般公式独立核对。 -/
theorem a_K_square_scaled : aUniform (fun n x=>(n:ℝ)*(aK n kSq x-(x:ℝ)^2)) aSquareLead := by
  have h := aUniform_add (aUniform_mul_const a_K_moments_uniform.1 ((2:ℝ) • kId)) a_K_moments_uniform.2.1
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun n hn x=>?_⟩
  change |(n:ℝ)*(aK n kSq x-(x:ℝ)^2)-aSquareLead x|<ε
  rw [a_K_square_error]
  have hh:=hN n hn x
  change |2*(x:ℝ)*((n:ℝ)*aMoment (aK n) 1 x)+(n:ℝ)*aMoment (aK n) 2 x-
    (2*(x:ℝ)*aDrift x+aDiffusion x)|<ε at hh
  rw [a_drift_eval,a_diffusion_eval] at hh
  convert hh using 2
  change _-(2*(x:ℝ)-3*(x:ℝ)^2)=_
  unfold biasP
  ring

theorem a_midpoint_moments (n : ℕ) :
    aMoment (aK n) 1 midpoint=0 ∧
    aMoment (aK n) 2 midpoint=((n:ℝ)/4+1/12)/(n+1:ℝ)^2 := by
  rw [a_K_first_moment,a_K_second_moment]
  norm_num [midpoint,biasP]
  ring

/-- Math Workspace anchor: h-2458d4546375c311
x=1/2 处 Kantorovich 一阶中心矩为零、二阶为 (n/4+1/12)/(n+1)^2，乘 n 趋于1/4。 -/
theorem a_midpoint_limit :
    Tendsto (fun n:ℕ=>(n:ℝ)*aMoment (aK n) 2 midpoint) atTop (𝓝 (1/4)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=a_K_moments_uniform.2.1 ε hε
  exact ⟨N,fun n hn=>by
    rw [Real.dist_eq]
    have h:=hN n hn midpoint
    have he : aDiffusion midpoint=1/4 := by norm_num [a_diffusion_eval,biasP,midpoint]
    rwa [he] at h⟩

theorem a_lead_linear (hf : ContDiffOn ℝ 2 (fun t:ℝ=>t) (Icc 0 1)) :
    aLead (fun t:ℝ=>t) hf=aDrift := by
  ext x
  rw [a_lead_eval,a_drift_eval]
  have h1 : iteratedDerivWithin 1 (fun t:ℝ=>t) (Icc 0 1) x=1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property]
    norm_num [iteratedDeriv_fun_id]
  have h2 : iteratedDerivWithin 2 (fun t:ℝ=>t) (Icc 0 1) x=0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property]
    norm_num [iteratedDeriv_fun_id]
  rw [h1,h2]
  ring

theorem a_lead_square (hf : ContDiffOn ℝ 2 (fun t:ℝ=>t^2) (Icc 0 1)) :
    aLead (fun t:ℝ=>t^2) hf=aSquareLead := by
  ext x
  rw [a_lead_eval,bias_square_derivative]
  have h1 : iteratedDerivWithin 1 (fun t:ℝ=>t^2) (Icc 0 1) x=2*(x:ℝ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property,iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  rw [h1]
  change _=2*(x:ℝ)-3*(x:ℝ)^2
  unfold biasP
  ring


def aParabolaLead : C(I,ℝ) := ContinuousMap.const I (1/2:ℝ)-(3:ℝ) • kId+(3:ℝ) • kSq

theorem a_lead_parabola (hf : ContDiffOn ℝ 2 (fun t:ℝ=>t*(1-t)) (Icc 0 1)) :
    aLead (fun t:ℝ=>t*(1-t)) hf=aParabolaLead := by
  ext x
  rw [a_lead_eval]
  have he : (fun t:ℝ=>t*(1-t)) = (fun t:ℝ=>t)-(fun t:ℝ=>t^2) := by funext t; simp; ring
  rw [he,iteratedDerivWithin_sub x.property (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) (by fun_prop),
    iteratedDerivWithin_sub x.property (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) (by fun_prop)]
  have h1 : iteratedDerivWithin 1 (fun t:ℝ=>t^2) (Icc 0 1) x=2*(x:ℝ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property,iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have h2 : iteratedDerivWithin 1 (fun t:ℝ=>t) (Icc 0 1) x=1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property]
    norm_num [iteratedDeriv_fun_id]
  have h3 : iteratedDerivWithin 2 (fun t:ℝ=>t) (Icc 0 1) x=0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property]
    norm_num [iteratedDeriv_fun_id]
  rw [h1,h2,h3,bias_square_derivative]
  change _=1/2-3*(x:ℝ)+3*(x:ℝ)^2
  unfold biasP
  ring

theorem a_parabola_lead_extrema :
    aParabolaLead 0=1/2 ∧ aParabolaLead 1=1/2 ∧ aParabolaLead midpoint= -1/4 ∧
      ∀ x : I, -1/4≤aParabolaLead x ∧ aParabolaLead x≤1/2 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [aParabolaLead,kId,kSq]
  · norm_num [aParabolaLead,kId,kSq]
  · norm_num [aParabolaLead,kId,kSq,midpoint]
  · intro x
    change -1/4≤1/2-3*(x:ℝ)+3*(x:ℝ)^2 ∧ 1/2-3*(x:ℝ)+3*(x:ℝ)^2≤1/2
    have hx := mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)
    constructor <;> nlinarith [sq_nonneg ((x:ℝ)-1/2)]

theorem a_parabola_lead_norm : ‖aParabolaLead‖=1/2 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    rw [Real.norm_eq_abs]
    have h:=a_parabola_lead_extrema.2.2.2 x
    exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  · have h:=aParabolaLead.norm_coe_le_norm 0
    rw [a_parabola_lead_extrema.1] at h
    norm_num [Real.norm_eq_abs] at h
    exact h

/-- Math Workspace anchor: h-6f8853bc4dbd70de
对真实 f=x(1−x)，主偏差 1/2−3x+3x²，端点1/2，中点−1/4为最小，一致范数和 n 倍 Kantorovich 误差范数极限1/2。 -/
theorem a_parabola_error_limit (hf : ContDiffOn ℝ 2 (fun t:ℝ=>t*(1-t)) (Icc 0 1)) :
    Tendsto (fun n:ℕ=>(n:ℝ)*‖aK n aDiffusion-aDiffusion‖) atTop (𝓝 (1/2)) := by
  have h := (a_K_asymptotic _ hf).norm
  rw [a_lead_parabola,a_parabola_lead_norm] at h
  have he : biasF (fun t:ℝ=>t*(1-t)) hf.continuousOn=aDiffusion := rfl
  simpa [he,norm_smul,Real.norm_natCast] using h

theorem a_bernstein_moment_eq (n j : ℕ) (x : I) :
    aMoment (kBernstein n) j x=biasMoment n j x := by
  rw [aMoment,k_bernstein_eval,biasMoment,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [a_power_eval]
  change bernstein n k x*((k:ℝ)/n-(x:ℝ))^j=_
  ring

theorem a_bernstein_moment_tests :
    aUniform (fun n x=>(n:ℝ)*aMoment (kBernstein n) 1 x) (fun _=>0) ∧
    aUniform (fun n x=>(n:ℝ)*aMoment (kBernstein n) 2 x) aDiffusion ∧
    aUniform (fun n x=>(n:ℝ)*aMoment (kBernstein n) 4 x) (fun _=>0) := by
  have he : ∀ᶠ n : ℕ in atTop, 0<n := eventually_gt_atTop 0
  refine ⟨?_,?_,?_⟩
  · apply aUniform_bounded_by (fun _=>0) tendsto_const_nhds
    filter_upwards [he] with n hn
    intro x
    rw [a_bernstein_moment_eq,(bias_moment_formulas n (Nat.ne_of_gt hn) x).2.1]
    simp
  · apply aUniform_bounded_by (fun _=>0) tendsto_const_nhds
    filter_upwards [he] with n hn
    intro x
    rw [a_bernstein_moment_eq,(bias_moment_formulas n (Nat.ne_of_gt hn) x).2.2.1,a_diffusion_eval]
    have hnR : (n:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
    rw [mul_div_cancel₀ _ hnR]
    simp
  · apply aUniform_bounded_by (fun n=>4/(n:ℝ)) (tendsto_const_div_atTop_nhds_zero_nat 4)
    filter_upwards [he] with n hn
    intro x
    rw [sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (a_even_moment _ 4 (by decide) x)),a_bernstein_moment_eq]
    have h := (bias_moment_even_bounds n (Nat.ne_of_gt hn) x).2.1
    calc
      _ ≤ (n:ℝ)*(4/(n:ℝ)^2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp

/-- Math Workspace anchor: h-b3ea7797c8f1d23f
实际 Bernstein 算子中心一阶矩为零、二阶 x(1−x)/n、四阶 O(n⁻²)，验证全部一般条件，并由通用定理恢复任意闭区间 C² 的经典一阶渐近。 -/
theorem a_bernstein_via_general (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    aUniform (fun n x=>(n:ℝ)*(kBernstein n (biasF f hf.continuousOn) x-f x))
      (fun x=>biasP x*iteratedDerivWithin 2 f (Icc 0 1) x/2) := by
  have h := a_general_asymptotic kBernstein (fun n=>(n:ℝ)) (fun _=>by positivity) k_bernstein_one
    (0:C(I,ℝ)) aDiffusion a_bernstein_moment_tests.1 a_bernstein_moment_tests.2.1 a_bernstein_moment_tests.2.2 f hf
  simpa [ContinuousMap.zero_apply,a_diffusion_eval] using h

theorem a_binomial_fourth_precise_bound (n : ℕ) (x : I) :
    biasRaw n 4 x≤(n:ℝ)+(6/16:ℝ)*(n.choose 2:ℝ) := by
  by_cases hn : n=0
  · subst n
    simp [bias_raw_origin 4 (by decide)]
  have hp := bias_p_bounds x
  have hp1 : biasP x≤1/4 := by unfold biasP; nlinarith [sq_nonneg ((x:ℝ)-1/2)]
  have hp2 : biasP x^2≤1/16 := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp1)]
  have hN : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : (0:ℝ)≤n := by positivity
  rw [bias_raw_four]
  have hs : 3*(n:ℝ)^2*biasP x^2+(n:ℝ)*biasP x*(1-6*biasP x) =
    (n:ℝ)*biasP x*(1-3*biasP x)+3*(n:ℝ)*((n:ℝ)-1)*biasP x^2 := by ring
  rw [hs]
  have h1 := mul_le_mul_of_nonneg_left hp.2 hn0
  have h2 := mul_le_mul_of_nonneg_left hp2 (show 0≤3*(n:ℝ)*((n:ℝ)-1) by exact mul_nonneg (by positivity) (sub_nonneg.mpr hN))
  have hchoose : 2*(n.choose 2:ℝ)=(n:ℝ)*((n:ℝ)-1) := by rw [Nat.cast_choose_two];ring
  nlinarith [mul_nonneg hn0 (sq_nonneg (biasP x))]


theorem a_residual_modulus (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (x t : I) :
    |aResidual f hf x t|≤((t:ℝ)-(x:ℝ))^2*kModulus (shapeTarget 2 f hf) (dist t x)/2 := by
  obtain ⟨z,hz,he⟩ := bias_taylor_diff f 1 (by simpa using hf) x t
  have hh := k_mod_bound (shapeTarget 2 f hf) (x:=z) (y:=x) (by exact hz)
  change |iteratedDerivWithin 2 f (Icc 0 1) z-iteratedDerivWithin 2 f (Icc 0 1) x|≤_ at hh
  rw [a_residual_eval,he]
  norm_num only [Nat.reduceAdd,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,mul_one]
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg ((t:ℝ)-(x:ℝ))),abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg ((t:ℝ)-(x:ℝ)))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change _≤((t:ℝ)-(x:ℝ))^2*kModulus (shapeTarget 2 f hf) |(t:ℝ)-(x:ℝ)|
  exact hm.trans_eq (mul_comm _ _)

theorem a_K_convex_bias (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (θ : ℝ) :
    Tendsto (fun n:ℕ=>(n:ℝ) •
      (θ • aK (2*n) (biasF f hf.continuousOn)+(1-θ) • aK n (biasF f hf.continuousOn)-biasF f hf.continuousOn))
      atTop (𝓝 ((1-θ/2) • aLead f hf)) := by
  have h1 := ((a_K_asymptotic f hf).comp a_twice_tendsto).const_smul (θ/2)
  have h2 := (a_K_asymptotic f hf).const_smul (1-θ)
  have h := h1.add h2
  have he : (θ/2) • aLead f hf+(1-θ) • aLead f hf = (1-θ/2) • aLead f hf := by
    rw [← add_smul]
    congr 1
    ring
  rw [he] at h
  apply h.congr
  intro n
  ext x
  simp only [Function.comp_def,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem a_K_convex_cannot_cancel (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) (θ : ℝ)
    (hθ : 0≤θ ∧ θ≤1) (hnonconst : ¬∀ x : I,f x=f 0) :
    (1-θ/2) • aLead f hf≠0 := by
  intro h
  have h0 : 1-θ/2≠0 := by linarith [hθ.2]
  have he := (smul_eq_zero.mp h).resolve_left h0
  exact hnonconst (a_lead_zero_const f hf he)


theorem a_modulus_le_two_norm (g : C(I,ℝ)) {δ : ℝ} (hδ : 0≤δ) :
    kModulus g δ≤2*‖g‖ := by
  apply csSup_le
  · refine ⟨0,⟨(0,0),?_,by simp⟩⟩
    simpa using hδ
  · rintro _ ⟨⟨x,y⟩,_,rfl⟩
    have hx := g.norm_coe_le_norm x
    have hy := g.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at hx hy
    linarith [abs_sub (g x) (g y)]

theorem a_residual_tail_bound (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) {δ : ℝ}
    (hδ : 0<δ) (x t : I) :
    |aResidual f hf x t|≤
      (1/2)*kModulus (shapeTarget 2 f hf) δ*((t:ℝ)-x)^2+
      ‖shapeTarget 2 f hf‖/δ^2*((t:ℝ)-x)^4 := by
  let g := shapeTarget 2 f hf
  have hR := a_residual_modulus f hf x t
  have hw := k_mod_nonneg g hδ.le
  by_cases h : dist t x≤δ
  · have hm : kModulus g (dist t x)≤kModulus g δ := by
      apply csSup_le
      · refine ⟨0,⟨(0,0),?_,by simp⟩⟩
        simp
      · rintro _ ⟨⟨a,b⟩,hab,rfl⟩
        exact k_mod_bound g (hab.trans h)
    have he := mul_le_mul_of_nonneg_left hm (sq_nonneg ((t:ℝ)-x))
    have hnn : 0≤‖g‖/δ^2*((t:ℝ)-x)^4 := by positivity
    change |aResidual f hf x t|≤(1/2)*kModulus g δ*((t:ℝ)-x)^2+_
    linarith [show ((t:ℝ)-x)^2*kModulus g δ/2=(1/2)*kModulus g δ*((t:ℝ)-x)^2 by ring]
  · have h' : δ≤|(t:ℝ)-x| := le_of_not_ge (by exact h)
    have hsq : δ^2≤((t:ℝ)-x)^2 := by
      have hh:=pow_le_pow_left₀ hδ.le h' 2
      rwa [sq_abs] at hh
    have hm := mul_le_mul_of_nonneg_left (a_modulus_le_two_norm g (dist_nonneg (x:=t) (y:=x)))
      (sq_nonneg ((t:ℝ)-x))
    have hbound : ‖g‖*((t:ℝ)-x)^2≤‖g‖/δ^2*((t:ℝ)-x)^4 := by
      have hh := mul_le_mul_of_nonneg_left hsq (show 0≤‖g‖*((t:ℝ)-x)^2 by positivity)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : 0<δ^2)).mpr
      nlinarith
    change |aResidual f hf x t|≤(1/2)*kModulus g δ*((t:ℝ)-x)^2+_
    have hnn : 0≤(1/2)*kModulus g δ*((t:ℝ)-x)^2 := by positivity
    linarith [show ((t:ℝ)-x)^2*(2*‖g‖)/2=‖g‖*((t:ℝ)-x)^2 by ring]

theorem a_residual_tail_operator (L : PosOp I) (r : ℝ) (hr : 0≤r)
    (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) {δ : ℝ} (hδ : 0<δ) (x : I) :
    r*|L (aResidual f hf x) x|≤
      (1/2)*kModulus (shapeTarget 2 f hf) δ*(r*aMoment L 2 x)+
      ‖shapeTarget 2 f hf‖/δ^2*(r*aMoment L 4 x) := by
  have h := mul_le_mul_of_nonneg_left (a_residual_operator L f hf
    ((1/2)*kModulus (shapeTarget 2 f hf) δ) (‖shapeTarget 2 f hf‖/δ^2)
    (fun x t=>a_residual_tail_bound f hf hδ x t) x) hr
  linarith


def aMomentMap (L : PosOp I) (j : ℕ) : C(I,ℝ) :=
  ⟨aMoment L j,by
    change Continuous (fun x : I => kContinuous L (aPower j x) x)
    have h : Continuous (fun x : I => aPower j x) := by unfold aPower; fun_prop
    exact continuous_eval.comp (((kContinuous L).continuous.comp h).prodMk continuous_id)⟩

theorem a_moment_map_eval (L : PosOp I) (j : ℕ) (x : I) :
    aMomentMap L j x=aMoment L j x := rfl

/-- Math Workspace anchor: h-1f4b32eb6c478c75
任意保持常数正线性算子、缩放 r_n≥0，连续一阶漂移和二阶扩散一致极限、缩放四阶中心矩一致范数趋零，使每个闭区间 C² 函数的缩放误差一致趋于 b f′+a f″/2；第一、二矩不充分。 -/
theorem a_general_asymptotic_norm (L : ℕ→PosOp I) (r : ℕ→ℝ) (hr : ∀ n, 0≤r n)
    (h1 : ∀ n,L n 1=1) (b a : C(I,ℝ))
    (hb : Tendsto (fun n=>r n • aMomentMap (L n) 1) atTop (𝓝 b))
    (ha : Tendsto (fun n=>r n • aMomentMap (L n) 2) atTop (𝓝 a))
    (h4 : Tendsto (fun n=>r n*‖aMomentMap (L n) 4‖) atTop (𝓝 0))
    (f : ℝ→ℝ) (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    Tendsto (fun n=>r n • (L n (biasF f hf.continuousOn)-biasF f hf.continuousOn)) atTop
      (𝓝 (b*shapeTarget 1 f (hf.of_le (by norm_num))+(1/2:ℝ) • (a*shapeTarget 2 f hf))) := by
  have hb' : aUniform (fun n x=>r n*aMoment (L n) 1 x) b := (aUniform_iff_tendsto _ _).mpr hb
  have ha' : aUniform (fun n x=>r n*aMoment (L n) 2 x) a := (aUniform_iff_tendsto _ _).mpr ha
  have h4' : Tendsto (fun n=>r n • aMomentMap (L n) 4) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr _)] using h4
  have h4'' : aUniform (fun n x=>r n*aMoment (L n) 4 x) (fun _=>0) := (aUniform_iff_tendsto _ _).mpr h4'
  have h := a_general_asymptotic L r hr h1 b a hb' ha' h4'' f hf
  apply (aUniform_iff_tendsto _ _).mp
  change aUniform (fun n x=>r n*(L n (biasF f hf.continuousOn) x-f x)) _
  have he : (⇑(b*shapeTarget 1 f (hf.of_le (by norm_num))+(1/2:ℝ) • (a*shapeTarget 2 f hf))) =
      (fun x=>b x*iteratedDerivWithin 1 f (Icc 0 1) x+a x*iteratedDerivWithin 2 f (Icc 0 1) x/2) := by
    funext x
    simp [shapeTarget]
    ring
  rw [he]
  exact h


def aTail (n : ℕ) : PosOp I where
  toFun f := ((n:ℝ)/(n+1)) • f + (f 0/(n+1:ℝ)) • (1:C(I,ℝ))
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp; ring
  monotone' f g h := by
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (h x) (by positivity))
      (div_le_div_of_nonneg_right (h 0) (by positivity))

theorem a_tail_one (n : ℕ) : aTail n 1=1 := by
  ext x
  change ((n:ℝ)/(n+1))*1+(1/(n+1:ℝ))*1=1
  field_simp

theorem a_tail_moment (n j : ℕ) (hj : 0<j) (x : I) :
    (n+1:ℝ)*aMoment (aTail n) j x=(-(x:ℝ))^j := by
  change (n+1:ℝ)*((n:ℝ)/(n+1)*aPower j x x+(aPower j x 0/(n+1))*1)=_
  rw [a_power_eval,a_power_eval,sub_self,zero_pow (Nat.ne_of_gt hj),show ((0:I):ℝ)=0 by rfl,zero_sub]
  field_simp
  ring

theorem a_tail_first_second_tests :
    aUniform (fun n x=>(n+1:ℝ)*aMoment (aTail n) 1 x) (-kId) ∧
    aUniform (fun n x=>(n+1:ℝ)*aMoment (aTail n) 2 x) kSq ∧
    (∀ n : ℕ, (n+1:ℝ)*aMoment (aTail n) 4 1=1) := by
  refine ⟨?_,?_,?_⟩
  · intro ε hε
    refine ⟨0,fun n _ x=>?_⟩
    change |(n+1:ℝ)*aMoment (aTail n) 1 x-(-(x:ℝ))|<ε
    rw [a_tail_moment n 1 (by decide) x,pow_one,sub_self,abs_zero]
    exact hε
  · intro ε hε
    refine ⟨0,fun n _ x=>?_⟩
    change |(n+1:ℝ)*aMoment (aTail n) 2 x-(x:ℝ)^2|<ε
    rw [a_tail_moment n 2 (by decide) x,neg_sq,sub_self,abs_zero]
    exact hε
  · intro n
    rw [a_tail_moment n 4 (by decide) 1]
    norm_num

theorem a_tail_cubic_fails :
    ¬aUniform (fun n x=>(n+1:ℝ)*(aTail n (kId^3) x-(kId^3) x)) (fun _=>0) := by
  intro h
  obtain ⟨N,hN⟩:=h (1/2) (by norm_num)
  have hh := hN N le_rfl 1
  change |(N+1:ℝ)*((N:ℝ)/(N+1)*1^3+(0^3/(N+1:ℝ))*1-1^3)-0|<1/2 at hh
  have he : (N+1:ℝ)*((N:ℝ)/(N+1)*1^3+(0^3/(N+1:ℝ))*1-1^3)-0= -1 := by field_simp;ring
  rw [he] at hh
  norm_num at hh

theorem a_tail_cubic_prediction_zero (x : I) :
    (-kId) x*iteratedDerivWithin 1 (fun t:ℝ=>t^3) (Icc 0 1) x+
      kSq x*iteratedDerivWithin 2 (fun t:ℝ=>t^3) (Icc 0 1) x/2=0 := by
  have h1 : iteratedDerivWithin 1 (fun t:ℝ=>t^3) (Icc 0 1) x=3*(x:ℝ)^2 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property,iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have h2 : iteratedDerivWithin 2 (fun t:ℝ=>t^3) (Icc 0 1) x=6*(x:ℝ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (by fun_prop) x.property,iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  rw [h1,h2]
  change -(x:ℝ)*(3*(x:ℝ)^2)+(x:ℝ)^2*(6*(x:ℝ))/2=0
  ring

end
end MathLibrary.ApproximationTheory.Kantorovich
