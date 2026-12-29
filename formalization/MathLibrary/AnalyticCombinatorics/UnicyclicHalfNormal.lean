import MathLibrary.AnalyticCombinatorics.UnicyclicWeightBounds
import MathLibrary.AnalyticCombinatorics.TreeDistanceRealMoments
import Mathlib.Probability.Distributions.Gaussian.Real

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory Set
open scoped Classical Topology ENNReal
noncomputable section

/-- Normalized cycle length, using the actual graph's integer length. Math Workspace anchor: h-4594447991809911 -/
def unicyclicScaledLength (n k : ℕ) : ℝ := (k:ℝ)/Real.sqrt (n:ℝ)

/-- A right-ended Riemann grid cell for the exact coefficient weight. Math Workspace anchor: h-4594447991809911 -/
def unicyclicGridCell (n k : ℕ) : Set ℝ :=
  Ioc (((k:ℝ)-1)/Real.sqrt (n:ℝ)) (unicyclicScaledLength n k)

/-- Math Workspace anchor: h-4594447991809911 -/
def unicyclicGridIndex (n : ℕ) (x : ℝ) : ℕ := ⌈x*Real.sqrt (n:ℝ)⌉₊

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicSqrt_tendsto : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridIndex_cell (n k : ℕ) (hn : 0<n) (hk : 0<k) (x : ℝ) :
    x∈unicyclicGridCell n k ↔ unicyclicGridIndex n x=k := by
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [unicyclicGridIndex,Nat.ceil_eq_iff hk.ne']
  have he : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_one]
  rw [he]
  simp only [unicyclicGridCell,unicyclicScaledLength,Set.mem_Ioc]
  rw [div_lt_iff₀ hs,le_div_iff₀ hs]

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridIndex_scaled_limit (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n => unicyclicScaledLength n (unicyclicGridIndex n x)) atTop (𝓝 x) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp unicyclicSqrt_tendsto
  have htop : Tendsto (fun n : ℕ => x+(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    exact (le_div_iff₀ hs).2 (Nat.le_ceil _)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    unfold unicyclicScaledLength
    apply (div_le_iff₀ hs).2
    rw [add_mul,inv_mul_cancel₀ hs.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hx hs.le)).le

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridIndex_valid (x : ℝ) (hx : 0<x) :
    ∀ᶠ n in atTop, 3≤unicyclicGridIndex n x ∧ unicyclicGridIndex n x≤n := by
  have hl := unicyclicSqrt_tendsto.eventually_ge_atTop (3/x)
  have ht := unicyclicSqrt_tendsto.eventually_ge_atTop x
  filter_upwards [hl,ht,eventually_ge_atTop (1:ℕ)] with n hn0 hnx hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_,Nat.ceil_le.mpr ?_⟩
  · have h := Nat.le_ceil (x*Real.sqrt (n:ℝ))
    have hm : 3≤x*Real.sqrt (n:ℝ) := by
      have := (div_le_iff₀ hx).mp hn0
      nlinarith
    exact_mod_cast hm.trans h
  · calc
      _ ≤ Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ) :=
        mul_le_mul_of_nonneg_right hnx hs.le
      _ = n := Real.mul_self_sqrt (by positivity)

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridIndex_mem_cell (x : ℝ) (hx : 0<x) :
    ∀ᶠ n in atTop, x∈unicyclicGridCell n (unicyclicGridIndex n x) := by
  filter_upwards [unicyclicGridIndex_valid x hx,eventually_ge_atTop (1:ℕ)] with n hk hn
  exact (unicyclicGridIndex_cell n _ (by omega) (by omega) x).2 rfl

/-- Local weight limit, for every actual sequence of lengths, including the
fixed-length boundary x=0. The upper admissibility k≤n follows eventually
from the finite scaled limit itself. Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicWeight_tendsto_scaled (k : ℕ→ℕ) (x : ℝ) (hx : 0≤x)
    (hk : ∀ᶠ n in atTop, 3≤k n)
    (ht : Tendsto (fun n => unicyclicScaledLength n (k n)) atTop (𝓝 x)) :
    Tendsto (fun n => realUnicyclicWeight n (k n)) atTop (𝓝 (Real.exp (-x^2/2))) := by
  let M := x+1
  have hM : 0<M := by dsimp [M]; linarith
  have htM : ∀ᶠ n in atTop, unicyclicScaledLength n (k n)<M :=
    ht.eventually (gt_mem_nhds (show x<M by dsimp [M]; linarith))
  have hNK : ∀ᶠ n in atTop, 3≤k n ∧ k n≤n ∧ (k n:ℝ)≤M*Real.sqrt (n:ℝ) := by
    filter_upwards [hk,htM,unicyclicSqrt_tendsto.eventually_ge_atTop M,
      eventually_ge_atTop (1:ℕ)] with n h3 htop hsM hn
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    have hh := (div_lt_iff₀ hs).mp htop
    have hkn : (k n:ℝ)≤n := by
      calc
        _ ≤ M*Real.sqrt (n:ℝ) := hh.le
        _ ≤ Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ) := mul_le_mul_of_nonneg_right hsM hs.le
        _ = n := Real.mul_self_sqrt (by positivity)
    exact ⟨h3,by exact_mod_cast hkn,hh.le⟩
  let a := fun n : ℕ => -(unicyclicScaledLength n (k n))^2/2
  let b := fun n : ℕ => (2*M^3+M/2)/Real.sqrt (n:ℝ)
  have ha : Tendsto a atTop (𝓝 (-x^2/2)) := ((ht.pow 2).neg.div_const 2)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_const_nhds.div_atTop unicyclicSqrt_tendsto
  have hlow : Tendsto (fun n => a n-b n) atTop (𝓝 (-x^2/2)) := by
    simpa using ha.sub hb
  have hhigh : Tendsto (fun n => a n+b n) atTop (𝓝 (-x^2/2)) := by
    simpa using ha.add hb
  have hlogbounds : ∀ᶠ n in atTop,
      a n-b n≤Real.log (realUnicyclicWeight n (k n)) ∧
      Real.log (realUnicyclicWeight n (k n))≤a n+b n := by
    filter_upwards [hNK,unicyclicWeight_uniform_short M hM,eventually_ge_atTop (1:ℕ)] with n hnk hu hn
    obtain ⟨e,he,hle⟩ := hu (k n) hnk.1 hnk.2.2
    have hsq : (Real.sqrt (n:ℝ))^2=(n:ℝ) := Real.sq_sqrt (by positivity)
    have hh : -((k n:ℝ)^2/(2*(n:ℝ)))=a n := by
      dsimp [a,unicyclicScaledLength]
      rw [div_pow,hsq]
      ring
    rw [he,Real.log_exp,hh]
    obtain ⟨h1,h2⟩ := abs_le.mp hle
    dsimp [b]
    constructor <;> linarith
  have hl : Tendsto (fun n => Real.log (realUnicyclicWeight n (k n))) atTop (𝓝 (-x^2/2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (hlogbounds.mono fun _ h => h.1) (hlogbounds.mono fun _ h => h.2)
  apply (Real.continuous_exp.continuousAt.tendsto.comp hl).congr'
  filter_upwards [hNK] with n hn
  exact Real.exp_log (realUnicyclicWeight_pos n _ (by omega) hn.2.1)

/-- The exact unnormalized Riemann-cell density with test function f. Its
integral is the actual sum divided by sqrt n, not a surrogate measure. Math Workspace anchor: h-4594447991809911 -/
def unicyclicGridDensity (f : ℝ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k∈Finset.Icc 3 n, (unicyclicGridCell n k).indicator
    (fun _ => f (unicyclicScaledLength n k)*realUnicyclicWeight n k) x

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridDensity_eval (f : ℝ→ℝ) (n : ℕ) (hn : 0<n) (x : ℝ) :
    unicyclicGridDensity f n x=
      if 3≤unicyclicGridIndex n x ∧ unicyclicGridIndex n x≤n then
        f (unicyclicScaledLength n (unicyclicGridIndex n x))*
          realUnicyclicWeight n (unicyclicGridIndex n x) else 0 := by
  unfold unicyclicGridDensity
  by_cases h : 3≤unicyclicGridIndex n x ∧ unicyclicGridIndex n x≤n
  · rw [if_pos h]
    rw [sum_eq_single (unicyclicGridIndex n x)]
    · rw [indicator_of_mem ((unicyclicGridIndex_cell n _ hn (by omega) x).2 rfl)]
    · intro k hk hne
      rw [indicator_of_notMem]
      intro hmem
      exact hne ((unicyclicGridIndex_cell n k hn (by have := Finset.mem_Icc.mp hk; omega) x).1 hmem).symm
    · exact fun hnmem => False.elim (hnmem (Finset.mem_Icc.mpr h))
  · rw [if_neg h]
    apply sum_eq_zero
    intro k hk
    rw [indicator_of_notMem]
    intro hmem
    apply h
    have he := (unicyclicGridIndex_cell n k hn (by have := Finset.mem_Icc.mp hk; omega) x).1 hmem
    rw [he]
    exact Finset.mem_Icc.mp hk

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridDensity_measurable (f : ℝ→ℝ) (n : ℕ) :
    Measurable (unicyclicGridDensity f n) := by
  unfold unicyclicGridDensity
  exact Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ioc

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridDensity_integral (f : ℝ→ℝ) (n : ℕ) :
    (∫ x in Ioi (0:ℝ),unicyclicGridDensity f n x)=
      (∑ k∈Finset.Icc 3 n,f (unicyclicScaledLength n k)*realUnicyclicWeight n k)/Real.sqrt (n:ℝ) := by
  by_cases hn : 3≤n
  · have hn0 : 0<n := by omega
    have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    unfold unicyclicGridDensity
    have hfin (k : ℕ) (hk : k∈Finset.Icc 3 n) :
        Integrable ((unicyclicGridCell n k).indicator (fun _ =>
          f (unicyclicScaledLength n k)*realUnicyclicWeight n k))
          (volume.restrict (Ioi 0)) := by
      rw [integrable_indicator_iff (show MeasurableSet (unicyclicGridCell n k) from measurableSet_Ioc)]
      apply integrableOn_const
      · apply ne_of_lt
        exact ((Measure.le_iff'.1 (Measure.restrict_le_self : volume.restrict (Ioi (0:ℝ))≤volume)) _).trans_lt (by
          rw [unicyclicGridCell,Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top)
      · finiteness
    rw [integral_finset_sum _ hfin,Finset.sum_div]
    apply sum_congr rfl
    intro k hk
    have hk3 : (3:ℝ)≤k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hsub : unicyclicGridCell n k⊆Ioi 0 := by
      intro x hx
      exact lt_of_le_of_lt (div_nonneg (by linarith) hs.le) hx.1
    have hm : MeasurableSet (unicyclicGridCell n k) := measurableSet_Ioc
    rw [integral_indicator_const _ hm,measureReal_restrict_apply hm,
      inter_eq_left.mpr hsub,unicyclicGridCell,unicyclicScaledLength,Real.volume_real_Ioc_of_le
        (div_le_div_of_nonneg_right (by linarith : (k:ℝ)-1≤k) hs.le)]
    rw [smul_eq_mul]
    ring
  · have h : Finset.Icc 3 n=∅ := Finset.Icc_eq_empty (by omega)
    simp [unicyclicGridDensity,h]

/-- The genuine mesh sum converges by dominated convergence whenever the
test factor converges along the rounded grid and has the stated support
bound. This separates the compact local estimate from the global tail. Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicGridDensity_limit (f : ℝ→ℝ) (bound : ℝ→ℝ)
    (hb : Integrable bound (volume.restrict (Ioi 0)))
    (hbound : ∀ x>0, ∀ n k : ℕ, 3≤k → k≤n → x∈unicyclicGridCell n k →
      |f (unicyclicScaledLength n k)| *Real.exp (-x^2/4)≤bound x)
    (hnonneg : ∀ x>0,0≤bound x)
    (hf : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => f (unicyclicScaledLength n (unicyclicGridIndex n x))) atTop (𝓝 (f x))) :
    Tendsto (fun n => (∑ k∈Finset.Icc 3 n,
      f (unicyclicScaledLength n k)*realUnicyclicWeight n k)/Real.sqrt (n:ℝ)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ),f x*Real.exp (-x^2/2))) := by
  simp_rw [←unicyclicGridDensity_integral]
  apply tendsto_integral_of_dominated_convergence bound
  · exact fun n => (unicyclicGridDensity_measurable f n).aestronglyMeasurable
  · exact hb
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx0 : 0<x := hx
    by_cases hn : 0<n
    · rw [unicyclicGridDensity_eval f n hn]
      split_ifs with hk
      · let k := unicyclicGridIndex n x
        have hcell : x∈unicyclicGridCell n k :=
          (unicyclicGridIndex_cell n k hn (by omega) x).2 rfl
        have hg := unicyclicWeight_global_gaussian n k hk.1 hk.2
        have hkg : realUnicyclicWeight n k≤Real.exp (-x^2/4) := by
          apply hg.2.trans
          apply Real.exp_le_exp.mpr
          have hpos : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
          have hgrid : x≤unicyclicScaledLength n k := hcell.2
          have hp := pow_le_pow_left₀ hx0.le hgrid 2
          rw [unicyclicScaledLength,div_pow,Real.sq_sqrt (by positivity)] at hp
          rw [show -((k:ℝ)^2/(4*(n:ℝ)))= -((k:ℝ)^2/(n:ℝ))/4 by ring]
          exact div_le_div_of_nonneg_right (neg_le_neg hp) (by norm_num)
        change ‖f (unicyclicScaledLength n k)*realUnicyclicWeight n k‖≤bound x
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hg.1.le]
        exact (mul_le_mul_of_nonneg_left hkg (abs_nonneg _)).trans
          (hbound x hx0 n k hk.1 hk.2 hcell)
      · simpa using hnonneg x hx0
    · have he : Finset.Icc 3 n=∅ := Finset.Icc_eq_empty (by omega)
      simpa [unicyclicGridDensity,he] using hnonneg x hx0
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,hf] with x hx hfx
    have hx0 : 0<x := hx
    have hk := unicyclicGridIndex_valid x hx0
    have hw := unicyclicWeight_tendsto_scaled (fun n => unicyclicGridIndex n x) x hx0.le
      (hk.mono fun _ h => h.1) (unicyclicGridIndex_scaled_limit x hx0.le)
    apply (hfx.mul hw).congr'
    filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with n hk hn
    rw [unicyclicGridDensity_eval f n (by omega),if_pos hk]

/-- The exact D_n normalization; the Gaussian integral is evaluated in Mathlib. Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicLengthNormalizer_limit :
    Tendsto (fun n => unicyclicLengthNormalizer n/Real.sqrt (n:ℝ)) atTop
      (𝓝 (Real.sqrt (Real.pi/2))) := by
  have hb : Integrable (fun x:ℝ => Real.exp (-x^2/4)) (volume.restrict (Ioi 0)) := by
    have h : Integrable (fun x:ℝ => Real.exp (-(1/4)*x^2)) (volume.restrict (Ioi 0)) :=
      (integrable_exp_neg_mul_sq (by norm_num : 0<(1/4:ℝ))).integrableOn
    have he : (fun x:ℝ => Real.exp (-(1/4)*x^2))=(fun x:ℝ => Real.exp (-x^2/4)) := by
      funext x
      congr 1
      ring
    rwa [he] at h
  have h := unicyclicGridDensity_limit (fun _ => 1) _ hb
    (fun x _ n k _ _ _ => by simp) (fun x _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun _ => tendsto_const_nhds)
  simp only [one_mul] at h
  change Tendsto (fun n => unicyclicLengthNormalizer n/Real.sqrt (n:ℝ)) atTop _ at h
  have hg : (∫ x in Ioi (0:ℝ),Real.exp (-x^2/2))=Real.sqrt (Real.pi/2) := by
    have h₀ := integral_gaussian_Ioi (1/2:ℝ)
    simp only [show ∀ x:ℝ, -(1/2:ℝ)*x^2= -x^2/2 by intro x; ring] at h₀
    rw [h₀]
    have hpi : 0≤Real.pi/2 := by positivity
    have he : Real.pi/(1/2:ℝ)=4*(Real.pi/2) := by ring
    rw [he,Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    ring
  rwa [hg] at h

/-- Actual probability mass, extended by zero for the finitely many n<3. Math Workspace anchor: h-4594447991809911 -/
def unicyclicActualLengthMass (n k : ℕ) : ℝ :=
  if hn : 3≤n then (unicyclicLengthPMF n hn k).toReal else 0

/-- The exact local probability (17.3), including x=0. Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicHalfNormal_local (k : ℕ→ℕ) (x : ℝ) (hx : 0≤x)
    (hk : ∀ᶠ n in atTop,3≤k n)
    (ht : Tendsto (fun n => unicyclicScaledLength n (k n)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*unicyclicActualLengthMass n (k n)) atTop
      (𝓝 (Real.sqrt (2/Real.pi)*Real.exp (-x^2/2))) := by
  have h := (unicyclicWeight_tendsto_scaled k x hx hk ht).div
    unicyclicLengthNormalizer_limit (by positivity)
  have he : Real.exp (-x^2/2)/Real.sqrt (Real.pi/2)=
      Real.sqrt (2/Real.pi)*Real.exp (-x^2/2) := by
    rw [div_eq_mul_inv,←Real.sqrt_inv,show (Real.pi/2)⁻¹=2/Real.pi by ring,mul_comm]
  rw [he] at h
  apply h.congr'
  filter_upwards [hk,ht.eventually (gt_mem_nhds (show x<x+1 by linarith)),
    unicyclicSqrt_tendsto.eventually_ge_atTop (x+1),eventually_ge_atTop (3:ℕ)] with n hk ht hsn hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  have hkn : k n≤n := by
    have h₀ := (div_lt_iff₀ hs).mp ht
    have h₁ : (k n:ℝ)≤n := by
      calc
        _ ≤ (x+1)*Real.sqrt (n:ℝ) := h₀.le
        _ ≤ Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ) := mul_le_mul_of_nonneg_right hsn hs.le
        _ = n := Real.mul_self_sqrt (by positivity)
    exact_mod_cast h₁
  rw [unicyclicActualLengthMass,dif_pos hn,unicyclicLengthPMF_normalized n _ hn hk hkn]
  have hD := unicyclicLengthNormalizer_pos n hn
  change realUnicyclicWeight n (k n)/(unicyclicLengthNormalizer n/Real.sqrt (n:ℝ)) =
    Real.sqrt (n:ℝ)*(realUnicyclicWeight n (k n)/unicyclicLengthNormalizer n)
  field_simp

/-- The density factor giving the distribution of the absolute value of a
standard normal: the positive half-line has the entire mass, with reflection. Math Workspace anchor: h-4594447991809911 -/
def halfNormalDensity (x : ℝ) : ℝ :=
  if 0≤x then Real.sqrt (2/Real.pi)*Real.exp (-x^2/2) else 0

/-- Reflection of the actual standard normal PDF on both sides of zero. Math Workspace anchor: h-4594447991809911 -/
theorem halfNormalDensity_reflected_normal (x : ℝ) (hx : 0≤x) :
    halfNormalDensity x=ProbabilityTheory.gaussianPDFReal 0 1 x+
      ProbabilityTheory.gaussianPDFReal 0 1 (-x) := by
  rw [halfNormalDensity,if_pos hx]
  simp only [ProbabilityTheory.gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,neg_sq]
  have h : Real.sqrt (2/Real.pi)=2*(Real.sqrt (2*Real.pi))⁻¹ := by
    have hpi : 0<Real.pi := Real.pi_pos
    have hp : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hq : 0≤Real.sqrt (2/Real.pi) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (show 0≤2/Real.pi by positivity)
    have hsp := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
    have he : (Real.sqrt (2/Real.pi)*Real.sqrt (2*Real.pi))^2=4 := by
      rw [mul_pow,hsq,hsp]
      field_simp [Real.pi_ne_zero]; norm_num
    have hh : Real.sqrt (2/Real.pi)*Real.sqrt (2*Real.pi)=2 := by
      nlinarith [mul_nonneg hq hp.le]
    rw [←div_eq_mul_inv]
    exact (eq_div_iff hp.ne').2 hh
  rw [h]
  ring

/-- Math Workspace anchor: h-4594447991809911 -/
theorem halfNormalDensity_nonneg (x : ℝ) : 0≤halfNormalDensity x := by
  unfold halfNormalDensity
  split <;> positivity

/-- Math Workspace anchor: h-4594447991809911 -/
theorem halfNormalDensity_integral :
    (∫ x in Ioi (0:ℝ),halfNormalDensity x)=1 := by
  have he : (∫ x in Ioi (0:ℝ),halfNormalDensity x)=
      Real.sqrt (2/Real.pi)*(∫ x in Ioi (0:ℝ),Real.exp (-x^2/2)) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    simp [halfNormalDensity,show 0≤x from (show 0<x from hx).le]
  rw [he]
  have ht : (∫ x in Ioi (0:ℝ),Real.exp (-x^2/2))=Real.sqrt (Real.pi/2) := by
    have h₀ := integral_gaussian_Ioi (1/2:ℝ)
    simp only [show ∀ x:ℝ, -(1/2:ℝ)*x^2= -x^2/2 by intro x; ring] at h₀
    rw [h₀,show Real.pi/(1/2:ℝ)=4*(Real.pi/2) by ring,
      Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    ring
  rw [ht,←Real.sqrt_mul (by positivity : 0≤2/Real.pi),
    show 2/Real.pi*(Real.pi/2)=1 by field_simp [Real.pi_ne_zero],Real.sqrt_one]

/-- Expectation of a test function under the true finite uniform graph law. Math Workspace anchor: h-4594447991809911 -/
def unicyclicScaledExpectation (f : ℝ→ℝ) (n : ℕ) : ℝ :=
  ∑ k∈Finset.Icc 3 n, f (unicyclicScaledLength n k)*unicyclicActualLengthMass n k

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicScaledExpectation_normalized (f : ℝ→ℝ) (n : ℕ) (hn : 3≤n) :
    unicyclicScaledExpectation f n=
      ((∑ k∈Finset.Icc 3 n,f (unicyclicScaledLength n k)*realUnicyclicWeight n k)/
        Real.sqrt (n:ℝ))/(unicyclicLengthNormalizer n/Real.sqrt (n:ℝ)) := by
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  have hD := unicyclicLengthNormalizer_pos n hn
  rw [div_div_div_cancel_right₀ hs.ne',unicyclicScaledExpectation,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  rw [unicyclicActualLengthMass,dif_pos hn,unicyclicLengthPMF_normalized n _ hn
    (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2,mul_div_assoc]

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicScaledExpectation_limit (f : ℝ→ℝ)
    (h : Tendsto (fun n => (∑ k∈Finset.Icc 3 n,
      f (unicyclicScaledLength n k)*realUnicyclicWeight n k)/Real.sqrt (n:ℝ)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ),f x*Real.exp (-x^2/2)))) :
    Tendsto (unicyclicScaledExpectation f) atTop
      (𝓝 (∫ x in Ioi (0:ℝ),f x*halfNormalDensity x)) := by
  have hh := h.div unicyclicLengthNormalizer_limit (by positivity)
  have he : (∫ x in Ioi (0:ℝ),f x*Real.exp (-x^2/2))/Real.sqrt (Real.pi/2)=
      ∫ x in Ioi (0:ℝ),f x*halfNormalDensity x := by
    rw [←integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have h0 : 0≤x := (show 0<x from hx).le
    rw [halfNormalDensity,if_pos h0,div_eq_mul_inv,←Real.sqrt_inv,
      show (Real.pi/2)⁻¹=2/Real.pi by ring]
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  exact (unicyclicScaledExpectation_normalized f n hn).symm

/-- The original CDF, not only a test of individual probabilities. Math Workspace anchor: h-4594447991809911 -/
def unicyclicScaledCDF (n : ℕ) (a : ℝ) : ℝ :=
  unicyclicScaledExpectation (fun x => if x≤a then 1 else 0) n

/-- Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicHalfNormal_CDF (a : ℝ) :
    Tendsto (fun n => unicyclicScaledCDF n a) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), (if x≤a then 1 else 0)*halfNormalDensity x)) := by
  apply unicyclicScaledExpectation_limit
  have hb : Integrable (fun x:ℝ => Real.exp (-x^2/4)) (volume.restrict (Ioi 0)) := by
    have h : Integrable (fun x:ℝ => Real.exp (-(1/4)*x^2)) (volume.restrict (Ioi 0)) :=
      (integrable_exp_neg_mul_sq (by norm_num : 0<(1/4:ℝ))).integrableOn
    have he : (fun x:ℝ => Real.exp (-(1/4)*x^2))=(fun x:ℝ => Real.exp (-x^2/4)) := by
      funext x
      congr 1
      ring
    rwa [he] at h
  apply unicyclicGridDensity_limit _ _ hb
  · intro x hx n k hk hkn hc
    split_ifs <;> simp [(Real.exp_pos (-x^2/4)).le]
  · exact fun x _ => (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,
      (volume.restrict (Ioi (0:ℝ))).ae_ne a] with x hx hne
    have hx0 : 0<x := hx
    have ht := unicyclicGridIndex_scaled_limit x hx0.le
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have he : ∀ᶠ n in atTop,unicyclicScaledLength n (unicyclicGridIndex n x)<a :=
        ht.eventually (gt_mem_nhds hlt)
      rw [if_pos hlt.le]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp [hn.le]
    · have he : ∀ᶠ n in atTop,a<unicyclicScaledLength n (unicyclicGridIndex n x) :=
        ht.eventually (lt_mem_nhds hgt)
      rw [if_neg hgt.not_ge]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp [hn.not_ge]

/-- Uniform domination for arbitrary fixed positive real moments, using
the same full-range tail instead of treating weak convergence as enough. Math Workspace anchor: h-4594447991809911 -/
theorem unicyclicHalfNormal_realMoment (s : ℝ) (hs : 0<s) :
    Tendsto (unicyclicScaledExpectation (fun x => x^s)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ),x^s*halfNormalDensity x)) := by
  apply unicyclicScaledExpectation_limit
  let bound := fun x : ℝ => (2:ℝ)^s*(x^s*Real.exp (-x^2/4))
  have hb0 : Integrable (fun x:ℝ => x^s*Real.exp (-x^2/4)) (volume.restrict (Ioi 0)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=s) (b:=1/4)
      (by linarith : -1<s) (by norm_num) (by norm_num)
    have he : (fun x:ℝ => x^s*Real.exp (-(1/4)*x^(2:ℝ)))=
        (fun x : ℝ => x^s*Real.exp (-x^2/4)) := by
      funext x
      rw [Real.rpow_two]
      congr 2
      ring
    simpa only [he] using h
  apply unicyclicGridDensity_limit _ bound (hb0.const_mul _)
  · intro x hx n k hk hkn hcell
    have hS : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
    have hgrid : unicyclicScaledLength n k≤2*x := by
      have h1 : ((k:ℝ)-1)/Real.sqrt (n:ℝ)<x := hcell.1
      have h2 := (div_lt_iff₀ hS).mp h1
      have hkR : (3:ℝ)≤k := by exact_mod_cast hk
      unfold unicyclicScaledLength
      apply (div_le_iff₀ hS).2
      nlinarith
    have hnonneg : 0≤unicyclicScaledLength n k := by unfold unicyclicScaledLength; positivity
    rw [abs_of_nonneg (Real.rpow_nonneg hnonneg _)]
    calc
      _ ≤ (2*x)^s*Real.exp (-x^2/4) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnonneg hgrid hs.le) (Real.exp_pos _).le
      _ = bound x := by rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hx.le]; dsimp [bound]; ring
  · intro x hx
    dsimp [bound]
    positivity
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx0 : 0<x := hx
    exact (Real.continuousAt_rpow_const x s (Or.inr hs.le)).tendsto.comp
      (unicyclicGridIndex_scaled_limit x hx0.le)

end
end MathLibrary.AnalyticCombinatorics
