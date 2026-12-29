import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace MathLibrary.ApproximationTheory
open Set MeasureTheory Filter Polynomial
open scoped Topology BigOperators Interval Convolution Pointwise
noncomputable section

/-- Index n means order n+1, including the half-open first box. -/
def splineBox : ℝ→ℝ := (Ico (0:ℝ) 1).indicator (fun _ => 1)

def cardinalSpline : ℕ→ℝ→ℝ
  | 0 => splineBox
  | n+1 => splineBox ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] cardinalSpline n

def centeredSpline (n : ℕ) (x : ℝ) : ℝ :=
  cardinalSpline n (x+((n:ℝ)+1)/2)

theorem spline_box_apply (x : ℝ) : splineBox x=if 0≤x ∧ x<1 then 1 else 0 := by
  rw [splineBox,Set.indicator_apply]; rfl

theorem spline_box_integrable : Integrable splineBox := by
  unfold splineBox
  exact (integrableOn_const (C:=1) (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico

theorem cardinal_spline_integrable (n : ℕ) : Integrable (cardinalSpline n) := by
  induction n with
  | zero => exact spline_box_integrable
  | succ n ih =>
    exact spline_box_integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) ih

/-- Math Workspace anchor: h-4ffaf4be1f945722
实际 B_m 与 M_m（Lean 自然数索引 n 对应阶 m=n+1）；B_1 为半开指示，递推等于实际 Lebesgue 卷积和区间积分。 -/
theorem cardinal_spline_succ_interval (n : ℕ) (x : ℝ) :
    cardinalSpline (n+1) x=∫ u in (0:ℝ)..1, cardinalSpline n (x-u) := by
  rw [cardinalSpline,convolution_def]
  change (∫ u : ℝ, splineBox u*cardinalSpline n (x-u))=_
  have he : (fun u => splineBox u*cardinalSpline n (x-u))=
      (Ico (0:ℝ) 1).indicator (fun u => cardinalSpline n (x-u)) := by
    funext u
    rw [spline_box_apply]
    by_cases h : 0≤u ∧ u<1 <;> simp [h]
  rw [he,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num)]

theorem cardinal_spline_nonneg (n : ℕ) (x : ℝ) : 0≤cardinalSpline n x := by
  induction n generalizing x with
  | zero =>
    rw [cardinalSpline,spline_box_apply]
    split <;> norm_num
  | succ n ih =>
    rw [cardinal_spline_succ_interval]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun u _ => ih (x-u))

theorem cardinal_spline_support (n : ℕ) : Function.support (cardinalSpline n)⊆Icc 0 ((n:ℝ)+1) := by
  induction n with
  | zero =>
    intro x hx
    change splineBox x≠0 at hx
    rw [spline_box_apply] at hx
    split at hx <;> simp_all; linarith
  | succ n ih =>
    intro x hx
    have h := (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)
      (f:=splineBox) (g:=cardinalSpline n) (μ:=volume))
    change x∈Function.support (splineBox ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] cardinalSpline n) at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp (h hx)
    have ha' : a∈Icc (0:ℝ) 1 := by
      change splineBox a≠0 at ha
      rw [spline_box_apply] at ha
      split at ha <;> simp_all; linarith
    have hb' := ih hb
    constructor <;> push_cast <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2]

theorem cardinal_spline_zero_outside (n : ℕ) (x : ℝ) (hx : x<0 ∨ (n:ℝ)+1<x) :
    cardinalSpline n x=0 := by
  by_contra h
  have hh := cardinal_spline_support n h
  exact hx.elim (fun h => (not_le_of_gt h) hh.1) (fun h => (not_le_of_gt h) hh.2)

theorem cardinal_spline_mass (n : ℕ) : (∫ x : ℝ, cardinalSpline n x)=1 := by
  have hbox : (∫ x : ℝ,splineBox x)=1 := by
    rw [splineBox,integral_indicator measurableSet_Ico,setIntegral_const]
    simp [Measure.real,Real.volume_Ico]
  induction n with
  | zero => exact hbox
  | succ n ih =>
    rw [cardinalSpline,integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
      spline_box_integrable (cardinal_spline_integrable n),hbox,ih]
    simp

theorem spline_box_ae_closed :
    splineBox =ᵐ[volume] (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) := by
  have hh : ∀ᵐ x : ℝ ∂volume, x≠1 := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.setOf_eq_eq_singleton] using (measure_singleton (μ:=volume) (1:ℝ))
  filter_upwards [hh] with x hx
  rw [spline_box_apply]
  by_cases h : 0≤x ∧ x<1
  · simp [h,h.2.le]
  · have hh : ¬(0≤x ∧ x≤1) := by intro hp; exact h ⟨hp.1,lt_of_le_of_ne hp.2 hx⟩
    simp [h,hh]

theorem cardinal_spline_two_overlap (x : ℝ) :
    cardinalSpline 1 x=max (min 1 x-max 0 (x-1)) 0 := by
  let b : ℝ→ℝ := (Icc (0:ℝ) 1).indicator (fun _ => 1)
  have he := convolution_congr (L:=ContinuousLinearMap.mul ℝ ℝ) spline_box_ae_closed spline_box_ae_closed
  have he' : cardinalSpline 1=b ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] b := he
  rw [he',convolution_def]
  change (∫ u : ℝ,b u*b (x-u))=_
  have hh : (fun u => b u*b (x-u))=(Icc (max 0 (x-1)) (min 1 x)).indicator (fun _ => (1:ℝ)) := by
    funext u
    by_cases hu : u∈Icc (0:ℝ) 1 <;> by_cases hv : x-u∈Icc (0:ℝ) 1
    · have hp : u∈Icc (max 0 (x-1)) (min 1 x) :=
        ⟨max_le hu.1 (by linarith [hv.2]),le_min hu.2 (by linarith [hv.1])⟩
      rw [Set.indicator_of_mem hp]
      simp [b,hu,hv]
    · have hn : u∉Icc (max 0 (x-1)) (min 1 x) := by
        intro h
        apply hv
        simp only [mem_Icc,max_le_iff,le_min_iff] at h
        constructor <;> linarith [h.1.2,h.2.2]
      simp [b,hu,hv,hn]
    · have hn : u∉Icc (max 0 (x-1)) (min 1 x) := by
        intro h
        apply hu
        simp only [mem_Icc,max_le_iff,le_min_iff] at h
        exact ⟨h.1.1,h.2.1⟩
      simp [b,hu,hv,hn]
    · have hn : u∉Icc (max 0 (x-1)) (min 1 x) := by
        intro h
        apply hu
        simp only [mem_Icc,max_le_iff,le_min_iff] at h
        exact ⟨h.1.1,h.2.1⟩
      simp [b,hu,hv,hn]
  rw [hh,integral_indicator measurableSet_Icc,setIntegral_const,Measure.real,Real.volume_Icc]
  simp only [smul_eq_mul,mul_one,ENNReal.toReal_ofReal']

theorem cardinal_spline_two (x : ℝ) : cardinalSpline 1 x=max (1-|x-1|) 0 := by
  rw [cardinal_spline_two_overlap]
  by_cases hx : x≤1
  · rw [min_eq_right hx,max_eq_left (by linarith : x-1≤0),abs_of_nonpos (by linarith : x-1≤0)]
    congr 1
    ring
  · have hx' : 1≤x := le_of_not_ge hx
    rw [min_eq_left hx',max_eq_right (by linarith : 0≤x-1),abs_of_nonneg (by linarith : 0≤x-1)]

theorem centered_spline_two (x : ℝ) : centeredSpline 1 x=max (1-|x|) 0 := by
  rw [centeredSpline,cardinal_spline_two]
  norm_num

theorem centered_spline_succ_interval (n : ℕ) (x : ℝ) :
    centeredSpline (n+1) x=∫ u in (-1/2:ℝ)..(1/2), centeredSpline n (x-u) := by
  unfold centeredSpline
  rw [cardinal_spline_succ_interval]
  have h := intervalIntegral.integral_comp_add_right
    (a:=(-1/2:ℝ)) (b:=(1/2:ℝ))
    (fun u => cardinalSpline n (x+((↑(n+1):ℝ)+1)/2-u)) (1/2)
  rw [show (-1/2:ℝ)+1/2=0 by norm_num,show (1/2:ℝ)+1/2=1 by norm_num] at h
  rw [← h]
  congr 1
  funext u
  congr 1
  push_cast
  ring

theorem centered_spline_support (n : ℕ) :
    Function.support (centeredSpline n)⊆Icc (-((n:ℝ)+1)/2) (((n:ℝ)+1)/2) := by
  intro x hx
  have hh := cardinal_spline_support n (show x+((n:ℝ)+1)/2∈Function.support (cardinalSpline n) from hx)
  constructor <;> linarith [hh.1,hh.2]

theorem centered_spline_nonneg (n : ℕ) (x : ℝ) : 0≤centeredSpline n x := cardinal_spline_nonneg _ _

theorem centered_spline_zero_outside (n : ℕ) (x : ℝ) (hx : ((n:ℝ)+1)/2 < |x|) :
    centeredSpline n x=0 := by
  by_contra h
  have hh := centered_spline_support n h
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith [hh.1],hh.2⟩)) hx

theorem centered_spline_even (n : ℕ) : Function.Even (centeredSpline (n+1)) := by
  induction n with
  | zero => intro x; simp [centered_spline_two]
  | succ n ih =>
    intro x
    rw [centered_spline_succ_interval,centered_spline_succ_interval]
    have h : (fun u : ℝ => centeredSpline (n+1) (-x-u)) =
      (fun u : ℝ => centeredSpline (n+1) (x-(-u))) := by
      funext u
      rw [show -x-u=-(x-(-u)) by ring,ih]
    rw [h]
    have hh := intervalIntegral.integral_comp_neg (a:=(-1/2:ℝ)) (b:=(1/2:ℝ))
      (fun v => centeredSpline (n+1) (x-v))
    rw [show -(1/2:ℝ)=(-1/2:ℝ) by ring,show -(-1/2:ℝ)=(1/2:ℝ) by ring] at hh
    exact hh

theorem cardinal_spline_two_continuous : Continuous (cardinalSpline 1) := by
  simp_rw [show cardinalSpline 1=(fun x => max (1-|x-1|) 0) from funext cardinal_spline_two]
  fun_prop

theorem cardinal_spline_derivative (n : ℕ) (hc : Continuous (cardinalSpline n)) (x : ℝ) :
    HasDerivAt (cardinalSpline (n+1)) (cardinalSpline n x-cardinalSpline n (x-1)) x := by
  let F (y : ℝ) := ∫ s in (0:ℝ)..y,cardinalSpline n s
  have hF (y : ℝ) : HasDerivAt F (cardinalSpline n y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : cardinalSpline (n+1) = fun y => F y-F (y-1) := by
    funext y
    rw [cardinal_spline_succ_interval,intervalIntegral.integral_comp_sub_left,sub_zero]
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) (0:ℝ) (y-1)) (hc.intervalIntegrable (μ:=volume) (y-1) y)
    change (∫ s in y-1..y,cardinalSpline n s) = F y-F (y-1)
    dsimp [F]
    linarith
  rw [he]
  have hh := (hF x).sub ((hF (x-1)).comp x ((hasDerivAt_id x).sub_const 1))
  simpa [Function.comp_def] using hh

theorem cardinal_spline_smooth (n : ℕ) : ContDiff ℝ (n:ℕ) (cardinalSpline (n+1)) := by
  induction n with
  | zero => simpa [contDiff_zero] using cardinal_spline_two_continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    have hd (x : ℝ) := cardinal_spline_derivative (n+1) ih.continuous x
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    have he : deriv (cardinalSpline (n+1+1))=fun x => cardinalSpline (n+1) x-cardinalSpline (n+1) (x-1) :=
      funext (fun x => (hd x).deriv)
    rw [he]
    exact ih.sub (ih.comp (contDiff_id.sub contDiff_const))

theorem cardinal_spline_positive (n : ℕ) (x : ℝ) (hx : 0<x) (hx' : x<(n:ℝ)+1) :
    0<cardinalSpline n x := by
  induction n generalizing x with
  | zero =>
    rw [cardinalSpline,spline_box_apply,if_pos ⟨hx.le,by simpa using hx'⟩]
    norm_num
  | succ n ih =>
    cases n with
    | zero =>
      rw [cardinal_spline_two]
      exact lt_max_of_lt_left (sub_pos.mpr (abs_lt.mpr (by push_cast at hx'; constructor <;> linarith)))
    | succ n =>
      rw [cardinal_spline_succ_interval]
      have hh : max 0 (x-((n:ℝ)+2))<min 1 x := by
        push_cast at hx'
        exact max_lt_iff.mpr ⟨lt_min (by norm_num) hx,lt_min (by linarith) (by linarith)⟩
      let u := (max 0 (x-((n:ℝ)+2))+min 1 x)/2
      have h1 : max 0 (x-((n:ℝ)+2))≤u := by dsimp [u]; linarith
      have h2 : u<min 1 x := by dsimp [u]; linarith
      have h3 : x-((n:ℝ)+2)<u := by
        exact (le_max_right (0:ℝ) (x-((n:ℝ)+2))).trans_lt (by dsimp [u]; linarith)
      apply intervalIntegral.integral_pos (by norm_num)
        (((cardinal_spline_smooth n).continuous.comp (continuous_const.sub continuous_id)).continuousOn)
        (fun v _ => cardinal_spline_nonneg _ _)
      exact ⟨u,⟨(le_max_left _ _).trans h1,((lt_min_iff.mp h2).1).le⟩,
        ih (x-u) (by linarith [(lt_min_iff.mp h2).2]) (by push_cast; linarith)⟩

theorem spline_pos_power_integral (d : ℕ) (hd : 0<d) (a b : ℝ) (hab : a≤b) :
    (∫ x in a..b,(max x 0)^d)=((max b 0)^(d+1)-(max a 0)^(d+1))/(d+1) := by
  have hneg (c e : ℝ) (hce : c≤e) (he : e≤0) :
      (∫ x in c..e,(max x 0)^d)=0 := by
    calc
      _ = ∫ x in c..e,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hce] at hx
        change (max x 0)^d=0
        rw [max_eq_right (hx.2.trans he),zero_pow hd.ne']
      _ = 0 := intervalIntegral.integral_zero
  have hpos (c e : ℝ) (hce : c≤e) (hc : 0≤c) :
      (∫ x in c..e,(max x 0)^d)=(e^(d+1)-c^(d+1))/(d+1) := by
    calc
      _ = ∫ x in c..e,x^d := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hce] at hx
        change (max x 0)^d=x^d
        rw [max_eq_left (hc.trans hx.1)]
      _ = _ := integral_pow d
  by_cases hb : b≤0
  · rw [hneg a b hab hb,max_eq_right hb,max_eq_right (hab.trans hb)]
    simp
  · have hb' : 0≤b := le_of_not_ge hb
    by_cases ha : 0≤a
    · rw [hpos a b hab ha,max_eq_left hb',max_eq_left ha]
    · have ha' : a≤0 := le_of_not_ge ha
      have hc : Continuous (fun x : ℝ => (max x 0)^d) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 b),
        hneg a 0 ha' le_rfl,hpos 0 b hb' le_rfl,max_eq_left hb',max_eq_right ha',zero_add]

def splineTruncSum (m d : ℕ) (x : ℝ) : ℝ :=
  ∑ j∈Finset.range (m+1),(-1:ℝ)^j*(m.choose j:ℝ)*(max (x-(j:ℝ)) 0)^d

theorem spline_trunc_step (m d : ℕ) (x : ℝ) :
    splineTruncSum (m+1) d x=splineTruncSum m d x-splineTruncSum m d (x-1) := by
  let f (j : ℕ) : ℝ := (-1:ℝ)^j*(m.choose j:ℝ)*(max (x-(j:ℝ)) 0)^d
  let g (j : ℕ) : ℝ := (-1:ℝ)^j*(m.choose j:ℝ)*(max (x-1-(j:ℝ)) 0)^d
  have hstep (j : ℕ) : (-1:ℝ)^(j+1)*((m+1).choose (j+1):ℝ)*
      (max (x-((j+1:ℕ):ℝ)) 0)^d=f (j+1)-g j := by
    rw [Nat.choose_succ_succ]
    dsimp [f,g]
    push_cast
    rw [show x-((j:ℝ)+1)=x-1-j by ring,pow_succ]
    ring
  have hzero : f (m+1)=0 := by
    dsimp [f]
    rw [Nat.choose_eq_zero_of_lt (by omega : m<m+1)]
    simp
  have hlast : (∑ j∈Finset.range (m+1),f (j+1))=splineTruncSum m d x-f 0 := by
    rw [Finset.sum_range_succ,hzero,add_zero]
    change (∑ j∈Finset.range m,f (j+1))=(∑ j∈Finset.range (m+1),f j)-f 0
    rw [Finset.sum_range_succ']
    ring
  unfold splineTruncSum
  rw [Finset.sum_range_succ']
  simp_rw [hstep,Finset.sum_sub_distrib,hlast]
  change splineTruncSum m d x-f 0-(∑ j∈Finset.range (m+1),g j)+
      (-1:ℝ)^0*((m+1).choose 0:ℝ)*(max (x-(0:ℕ)) 0)^d=_
  have hf : f 0=(max x 0)^d := by simp [f]
  rw [hf]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,Nat.cast_zero,sub_zero,one_mul]
  change splineTruncSum m d x-(max x 0)^d-splineTruncSum m d (x-1)+(max x 0)^d=_
  unfold splineTruncSum
  ring

theorem cardinal_spline_two_trunc (x : ℝ) :
    cardinalSpline 1 x=splineTruncSum 2 1 x := by
  rw [cardinal_spline_two,splineTruncSum]
  simp [Finset.sum_range_succ]
  by_cases h0 : x≤0
  · rw [max_eq_right h0,max_eq_right (by linarith : x-1≤0),max_eq_right (by linarith : x-2≤0),
      abs_of_nonpos (by linarith : x-1≤0),max_eq_right (by linarith : 1-( -(x-1))≤0)]
    ring
  · have h0' : 0≤x := le_of_not_ge h0
    by_cases h1 : x≤1
    · rw [max_eq_left h0',max_eq_right (by linarith : x-1≤0),max_eq_right (by linarith : x-2≤0),
        abs_of_nonpos (by linarith : x-1≤0),max_eq_left (by linarith : 0≤1-(-(x-1)))]
      ring
    · have h1' : 1≤x := le_of_not_ge h1
      by_cases h2 : x≤2
      · rw [max_eq_left h0',max_eq_left (by linarith : 0≤x-1),max_eq_right (by linarith : x-2≤0),
          abs_of_nonneg (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤1-(x-1))]
        ring
      · have h2' : 2≤x := le_of_not_ge h2
        rw [max_eq_left h0',max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
          abs_of_nonneg (by linarith : 0≤x-1),max_eq_right (by linarith : 1-(x-1)≤0)]
        ring

theorem spline_trunc_integral (m d : ℕ) (hd : 0<d) (x : ℝ) :
    (∫ u in (0:ℝ)..1,splineTruncSum m d (x-u)) =
      (splineTruncSum m (d+1) x-splineTruncSum m (d+1) (x-1))/(d+1) := by
  unfold splineTruncSum
  rw [intervalIntegral.integral_finset_sum]
  · have h (j : ℕ) : (∫ u in (0:ℝ)..1,(-1:ℝ)^j*(m.choose j:ℝ)*
        (max (x-u-(j:ℝ)) 0)^d)=
          ((-1:ℝ)^j*(m.choose j:ℝ)*(max (x-j) 0)^(d+1)-
          (-1:ℝ)^j*(m.choose j:ℝ)*(max (x-1-j) 0)^(d+1))/(d+1) := by
        rw [intervalIntegral.integral_const_mul]
        have hh : (fun u : ℝ => (max (x-u-(j:ℝ)) 0)^d)=
            (fun u : ℝ => (max (x-(j:ℝ)-u) 0)^d) := by funext u; rw [show x-u-(j:ℝ)=x-j-u by ring]
        rw [hh]
        have hi := intervalIntegral.integral_comp_sub_left
          (a:=(0:ℝ)) (b:=(1:ℝ)) (fun z : ℝ => (max z 0)^d) (x-(j:ℝ))
        rw [hi,sub_zero,spline_pos_power_integral d hd _ _ (by linarith)]
        rw [show x-(j:ℝ)-1=x-1-j by ring]
        ring
    simp_rw [h,div_eq_mul_inv,sub_mul,Finset.sum_sub_distrib,← Finset.sum_mul]
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Math Workspace anchor: h-69fd18ff2afe8747
任意阶基数 B 样条真实非负、拓扑支撑 [0,m]、归一积分1、内部严格正；m≥2 有 C^(m−2) 和截断幂闭式。居中样条真实支撑、分段多项式次数≤m−1、m≥2 对称，m=1 只在两端点非对称。 -/
theorem cardinal_spline_truncated (d : ℕ) (hd : 0<d) (x : ℝ) :
    cardinalSpline d x=splineTruncSum (d+1) d x/(d.factorial:ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction n generalizing x with
  | zero =>
    simpa using cardinal_spline_two_trunc x
  | succ n ih =>
    rw [cardinal_spline_succ_interval]
    simp_rw [ih _ (by omega)]
    rw [intervalIntegral.integral_div,spline_trunc_integral _ _ (by omega),← spline_trunc_step]
    rw [show (n+1).succ=n.succ+1 by omega,Nat.factorial_succ n.succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_div]

def splinePiece (d : ℕ) (j : ℤ) : ℝ[X] :=
  C ((d.factorial:ℝ)⁻¹) * ∑ k ∈ Finset.range (d+2),
    if (k:ℤ)≤j then C ((-1:ℝ)^k*((d+1).choose k:ℝ))*(X-C (k:ℝ))^d else 0

theorem spline_piece_degree (d : ℕ) (j : ℤ) : (splinePiece d j).natDegree≤d := by
  unfold splinePiece
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro k _
  split
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow]
    have h : (X-C (k:ℝ) : ℝ[X]).natDegree≤1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left d h).trans_eq (Nat.mul_one _)
  · simp

theorem spline_piece_eval (d : ℕ) (hd : 0<d) (j : ℤ) (x : ℝ)
    (hx : (j:ℝ)≤x) (hx' : x≤(j:ℝ)+1) :
    cardinalSpline d x=(splinePiece d j).eval x := by
  rw [cardinal_spline_truncated d hd,splinePiece,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_finset_sum]
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  unfold splineTruncSum
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k:ℤ)≤j
  · rw [if_pos hk]
    have h : (k:ℝ)≤(j:ℝ) := by exact_mod_cast hk
    rw [max_eq_left (by linarith : 0≤x-k)]
    simp
  · rw [if_neg hk]
    have h : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show j+1≤(k:ℤ) by omega)
    rw [max_eq_right (by linarith : x-k≤0),zero_pow hd.ne']
    simp

theorem centered_spline_piece (d : ℕ) (hd : 0<d) (j : ℤ) :
    ∃ p : ℝ[X], p.natDegree≤d ∧
      ∀ x : ℝ, (j:ℝ)-((d:ℝ)+1)/2≤x → x≤(j:ℝ)+1-((d:ℝ)+1)/2 →
        centeredSpline d x=p.eval x := by
  let p := (splinePiece d j).comp (X+C (((d:ℝ)+1)/2))
  refine ⟨p,?_,?_⟩
  · have h := natDegree_comp_le (p:=splinePiece d j) (q:=X+C (((d:ℝ)+1)/2))
    exact h.trans ((Nat.mul_le_mul (spline_piece_degree d j) (by
      exact (natDegree_add_le _ _).trans (by simp))).trans_eq (Nat.mul_one _))
  · intro x h1 h2
    rw [centeredSpline,spline_piece_eval d hd j _ (by linarith) (by linarith)]
    simp [p]

theorem centered_spline_box (x : ℝ) : centeredSpline 0 x=if -1/2≤x ∧ x<1/2 then 1 else 0 := by
  rw [centeredSpline,cardinalSpline,spline_box_apply]
  norm_num
  have he : (0≤x+1/2 ∧ x+1/2<1) ↔ (-(1/2:ℝ)≤x ∧ x<1/2) := by
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  simp only [he]

theorem centered_spline_box_even_except (x : ℝ) (h : x≠1/2) (h' : x≠-1/2) :
    centeredSpline 0 (-x)=centeredSpline 0 x := by
  rw [centered_spline_box,centered_spline_box]
  split_ifs <;> (try rfl)
  all_goals exfalso
  · exact ‹¬(-1/2≤x ∧ x<1/2)› ⟨by linarith [‹-1/2≤-x ∧ -x<1/2›.2],
      lt_of_le_of_ne (by linarith [‹-1/2≤-x ∧ -x<1/2›.1]) h⟩
  · exact ‹¬(-1/2≤-x ∧ -x<1/2)› ⟨by linarith [‹-1/2≤x ∧ x<1/2›.2],
      lt_of_le_of_ne (by linarith [‹-1/2≤x ∧ x<1/2›.1]) (fun he => h' (by linarith))⟩

theorem centered_spline_box_endpoints : centeredSpline 0 (-1/2)=1 ∧ centeredSpline 0 (1/2)=0 := by
  norm_num [centered_spline_box]

def splineMomentTerm (n q : ℕ) (t : ℝ) (k : ℤ) : ℝ :=
  ((k:ℝ)-t)^q*centeredSpline n (t-k)

def splineMoment (n q : ℕ) (t : ℝ) : ℝ := ∑' k : ℤ, splineMomentTerm n q t k

def splineBand (n : ℕ) (t : ℝ) : Finset ℤ :=
  Finset.Icc (⌊t⌋-(n:ℤ)-2) (⌊t⌋+(n:ℤ)+2)

theorem spline_band_zero (n : ℕ) (t u : ℝ) (hu : |u|≤1/2) (k : ℤ) (hk : k∉splineBand n t) :
    centeredSpline n (t-u-k)=0 := by
  have hf := Int.floor_le t
  have hf' := Int.lt_floor_add_one t
  have hu' := abs_le.mp hu
  simp only [splineBand,Finset.mem_Icc,not_and_or,not_le] at hk
  apply centered_spline_zero_outside
  rcases hk with h|h
  · have h' : (k:ℝ)<(⌊t⌋:ℝ)-(n:ℝ)-2 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0≤t-u-k)]
    linarith
  · have h' : (⌊t⌋:ℝ)+(n:ℝ)+2<(k:ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : t-u-k≤0)]
    linarith

theorem spline_moment_finset (n q : ℕ) (t : ℝ) :
    splineMoment n q t=∑ k∈splineBand n t,splineMomentTerm n q t k := by
  unfold splineMoment
  apply tsum_eq_sum
  intro k hk
  unfold splineMomentTerm
  rw [show t-(k:ℝ)=t-0-k by ring,spline_band_zero n t 0 (by norm_num) k hk,mul_zero]

theorem spline_moment_summable (n q : ℕ) (t : ℝ) : Summable (splineMomentTerm n q t) := by
  apply summable_of_ne_finset_zero (s:=splineBand n t)
  intro k hk
  unfold splineMomentTerm
  rw [show t-(k:ℝ)=t-0-k by ring,spline_band_zero n t 0 (by norm_num) k hk,mul_zero]

theorem spline_moment_add_int (n q : ℕ) (t : ℝ) (j : ℤ) :
    splineMoment n q (t+j)=splineMoment n q t := by
  unfold splineMoment
  rw [← (Equiv.addRight j).tsum_eq (splineMomentTerm n q (t+j))]
  congr 1
  funext k
  change splineMomentTerm n q (t+j) (k+j)=splineMomentTerm n q t k
  simp only [splineMomentTerm,Int.cast_add]
  rw [show (k:ℝ)+j-(t+j)=k-t by ring,show t+j-(k+j)=t-k by ring]

/-- Math Workspace anchor: h-326029967d170d64
实际整数格点矩 D_q^(m)(t)，任意 q，精确有限支撑和任意紧区间统一有限求和；任意整数平移周期。 -/
theorem spline_moment_periodic (n q : ℕ) : Function.Periodic (splineMoment n q) 1 := by
  intro t
  simpa using spline_moment_add_int n q t 1

theorem centered_spline_integrable (n : ℕ) : Integrable (centeredSpline n) := by
  unfold centeredSpline
  exact (cardinal_spline_integrable n).comp_add_right _

theorem spline_moment_local_finset (n q : ℕ) (t u : ℝ) (hu : |u|≤1/2) :
    splineMoment n q (t-u)=∑ k∈splineBand n t,splineMomentTerm n q (t-u) k := by
  unfold splineMoment
  apply tsum_eq_sum
  intro k hk
  rw [splineMomentTerm,spline_band_zero n t u hu k hk,mul_zero]

theorem spline_moment_continuous (n q : ℕ) : Continuous (splineMoment (n+1) q) := by
  have hc : Continuous (centeredSpline (n+1)) :=
    (cardinal_spline_smooth n).continuous.comp (continuous_id.add continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro t
  let f : ℝ→ℝ := fun y => ∑ k∈splineBand (n+1) t,splineMomentTerm (n+1) q y k
  have hf : Continuous f := by
    unfold f splineMomentTerm
    apply continuous_finset_sum
    intro k _
    exact ((continuous_const.sub continuous_id).pow _).mul (hc.comp (continuous_id.sub continuous_const))
  apply hf.continuousAt.congr
  filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1/2)] with y hy
  have hy' : dist y t<1/2 := hy
  rw [Real.dist_eq,abs_sub_comm] at hy'
  have huv : |t-y|≤1/2 := hy'.le
  have h := spline_moment_local_finset (n+1) q t (t-y) huv
  rw [show t-(t-y)=y by ring] at h
  exact h.symm

theorem spline_band_zero_next (n : ℕ) (t : ℝ) (k : ℤ) (hk : k∉splineBand n t) :
    centeredSpline (n+1) (t-k)=0 := by
  have hf := Int.floor_le t
  have hf' := Int.lt_floor_add_one t
  simp only [splineBand,Finset.mem_Icc,not_and_or,not_le] at hk
  apply centered_spline_zero_outside
  push_cast
  rcases hk with h|h
  · have h' : (k:ℝ)<(⌊t⌋:ℝ)-(n:ℝ)-2 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0≤t-k)]
    linarith
  · have h' : (⌊t⌋:ℝ)+(n:ℝ)+2<(k:ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : t-k≤0)]
    linarith

def splineShiftMoment (n q : ℕ) (t u : ℝ) : ℝ :=
  ∑' k : ℤ, (((k:ℝ)-(t-u))-u)^q*centeredSpline n (t-u-k)

theorem spline_shift_moment_finite (n q : ℕ) (t u : ℝ) (hu : |u|≤1/2) :
    splineShiftMoment n q t u =
      ∑ k∈splineBand n t,(((k:ℝ)-(t-u))-u)^q*centeredSpline n (t-u-k) := by
  unfold splineShiftMoment
  apply tsum_eq_sum
  intro k hk
  rw [spline_band_zero n t u hu k hk,mul_zero]

theorem spline_moment_step (n q : ℕ) (t : ℝ) :
    splineMoment (n+1) q t=∫ u in (-1/2:ℝ)..1/2,splineShiftMoment n q t u := by
  have he : splineMoment (n+1) q t =
      ∑ k∈splineBand n t,splineMomentTerm (n+1) q t k := by
    unfold splineMoment
    apply tsum_eq_sum
    intro k hk
    rw [splineMomentTerm,spline_band_zero_next n t k hk,mul_zero]
  rw [he]
  simp only [splineMomentTerm,centered_spline_succ_interval]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finset_sum]
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have habs : |u|≤1/2 := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])
    rw [spline_shift_moment_finite n q t u habs]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (k:ℝ)-(t-u)-u=k-t by ring,show t-(k:ℝ)-u=t-u-k by ring]
  · intro k _
    have hi : IntervalIntegrable (centeredSpline n) volume (t-(k:ℝ)-1/2) (t-k+1/2) :=
      (centered_spline_integrable n).intervalIntegrable
    have hh := hi.comp_sub_left (t-(k:ℝ))
    rw [show t-(k:ℝ)-(t-k+1/2)=-1/2 by ring,show t-(k:ℝ)-(t-k-1/2)=1/2 by ring] at hh
    exact hh.symm.const_mul _

theorem spline_shift_zero (n : ℕ) (t u : ℝ) (hu : |u|≤1/2) :
    splineShiftMoment n 0 t u=splineMoment n 0 (t-u) := by
  rw [spline_shift_moment_finite n 0 t u hu,spline_moment_local_finset n 0 t u hu]
  simp [splineMomentTerm]

theorem spline_shift_one (n : ℕ) (t u : ℝ) (hu : |u|≤1/2) :
    splineShiftMoment n 1 t u=splineMoment n 1 (t-u)-u*splineMoment n 0 (t-u) := by
  rw [spline_shift_moment_finite n 1 t u hu,spline_moment_local_finset n 1 t u hu,
    spline_moment_local_finset n 0 t u hu]
  simp only [splineMomentTerm,pow_one,pow_zero,one_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem spline_shift_two (n : ℕ) (t u : ℝ) (hu : |u|≤1/2) :
    splineShiftMoment n 2 t u=splineMoment n 2 (t-u)-2*u*splineMoment n 1 (t-u)+u^2*splineMoment n 0 (t-u) := by
  rw [spline_shift_moment_finite n 2 t u hu,spline_moment_local_finset n 2 t u hu,
    spline_moment_local_finset n 1 t u hu,spline_moment_local_finset n 0 t u hu]
  simp only [splineMomentTerm,pow_one,pow_zero,one_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem spline_shift_three (n : ℕ) (t u : ℝ) (hu : |u|≤1/2) :
    splineShiftMoment n 3 t u=splineMoment n 3 (t-u)-3*u*splineMoment n 2 (t-u)+
      3*u^2*splineMoment n 1 (t-u)-u^3*splineMoment n 0 (t-u) := by
  rw [spline_shift_moment_finite n 3 t u hu,spline_moment_local_finset n 3 t u hu,
    spline_moment_local_finset n 2 t u hu,spline_moment_local_finset n 1 t u hu,spline_moment_local_finset n 0 t u hu]
  simp only [splineMomentTerm,pow_one,pow_zero,one_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem spline_moment_box_partition (t : ℝ) : splineMoment 0 0 t=1 := by
  let j : ℤ := ⌊t+1/2⌋
  have hj1 : (j:ℝ)≤t+1/2 := Int.floor_le _
  have hj2 : t+1/2<(j:ℝ)+1 := Int.lt_floor_add_one _
  unfold splineMoment
  rw [tsum_eq_single j]
  · rw [splineMomentTerm,pow_zero,one_mul,centered_spline_box,if_pos ⟨by linarith,by linarith⟩]
  · intro k hk
    rw [splineMomentTerm,centered_spline_box]
    have hn : ¬(-1/2≤t-(k:ℝ) ∧ t-k<1/2) := by
      intro h
      have hh : ⌊t+1/2⌋=k := Int.floor_eq_iff.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
      exact hk hh.symm
    rw [if_neg hn,mul_zero]

theorem spline_moment_partition (n : ℕ) (t : ℝ) : splineMoment n 0 t=1 := by
  induction n generalizing t with
  | zero => exact spline_moment_box_partition t
  | succ n ih =>
    rw [spline_moment_step]
    calc
      _ = ∫ u in (-1/2:ℝ)..1/2,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by norm_num)] at hu
        change splineShiftMoment n 0 t u=1
        rw [spline_shift_zero n t u (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])),ih]
      _ = 1 := by norm_num

theorem spline_moment_two_formula (q : ℕ) (s : ℝ) (hs : 0≤s) (hs' : s≤1) :
    splineMoment 1 q s=(1-s)*(-s)^q+s*(1-s)^q := by
  unfold splineMoment
  rw [tsum_eq_sum (s:={0,1})]
  · rw [Finset.sum_pair (by decide : (0:ℤ)≠1)]
    simp only [splineMomentTerm,centered_spline_two,Int.cast_zero,Int.cast_one,sub_zero,zero_sub]
    rw [abs_of_nonneg hs,max_eq_left (by linarith : 0≤1-s),abs_of_nonpos (by linarith : s-1≤0),
      max_eq_left (by linarith : 0≤1-(-(s-1)))]
    ring
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    rw [splineMomentTerm,centered_spline_two]
    have h : 1≤|s-(k:ℝ)| := by
      have h' : k≤ -1 ∨ 2≤k := by omega
      rcases h' with h'|h'
      · have h'' : (k:ℝ)≤ -1 := by exact_mod_cast h'
        rw [abs_of_nonneg (by linarith : 0≤s-k)]
        linarith
      · have h'' : 2≤(k:ℝ) := by exact_mod_cast h'
        rw [abs_of_nonpos (by linarith : s-k≤0)]
        linarith
    rw [max_eq_right (by linarith : 1-|s-(k:ℝ)|≤0),mul_zero]

theorem spline_moment_two_fraction (q : ℕ) (t : ℝ) :
    splineMoment 1 q t=(1-Int.fract t)*(-Int.fract t)^q+Int.fract t*(1-Int.fract t)^q := by
  have hh := spline_moment_add_int 1 q (Int.fract t) ⌊t⌋
  have he : Int.fract t+(⌊t⌋:ℝ)=t := by change t-(⌊t⌋:ℝ)+(⌊t⌋:ℝ)=t; ring
  rw [he] at hh
  rw [hh,spline_moment_two_formula q _ (Int.fract_nonneg t) (Int.fract_lt_one t).le]

theorem spline_moment_two_first (t : ℝ) : splineMoment 1 1 t=0 := by
  rw [spline_moment_two_fraction]
  ring

theorem spline_moment_two_second (t : ℝ) : splineMoment 1 2 t=Int.fract t*(1-Int.fract t) := by
  rw [spline_moment_two_fraction]
  ring

theorem spline_moment_two_third (t : ℝ) : splineMoment 1 3 t=Int.fract t*(1-Int.fract t)*(1-2*Int.fract t) := by
  rw [spline_moment_two_fraction]
  ring

theorem spline_moment_first (n : ℕ) (t : ℝ) : splineMoment (n+1) 1 t=0 := by
  induction n generalizing t with
  | zero => exact spline_moment_two_first t
  | succ n ih =>
    rw [spline_moment_step]
    calc
      _ = ∫ u in (-1/2:ℝ)..1/2,-u := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le (by norm_num)] at hu
        rw [spline_shift_one _ _ _ (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])),ih,spline_moment_partition]
        ring
      _ = 0 := by
        rw [intervalIntegral.integral_neg,integral_id]
        norm_num

theorem spline_moment_period_average (n q : ℕ) (t : ℝ) :
    (∫ u in (-1/2:ℝ)..1/2,splineMoment n q (t-u))=∫ u in (0:ℝ)..1,splineMoment n q u := by
  rw [intervalIntegral.integral_comp_sub_left]
  have hh := (spline_moment_periodic n q).intervalIntegral_add_eq (t-1/2) 0
  rw [show t-1/2+1=t-(-1/2) by ring,zero_add] at hh
  exact hh

theorem spline_moment_second_step (n : ℕ) (t : ℝ) :
    splineMoment (n+1+1) 2 t=(∫ u in (0:ℝ)..1,splineMoment (n+1) 2 u)+1/12 := by
  rw [spline_moment_step]
  have he : (∫ u in (-1/2:ℝ)..1/2,splineShiftMoment (n+1) 2 t u)=
      ∫ u in (-1/2:ℝ)..1/2,splineMoment (n+1) 2 (t-u)+u^2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    change splineShiftMoment (n+1) 2 t u=splineMoment (n+1) 2 (t-u)+u^2
    rw [spline_shift_two _ _ _ (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])),
      spline_moment_first,spline_moment_partition]
    ring
  have hc : Continuous (fun u : ℝ => splineMoment (n+1) 2 (t-u)) :=
    (spline_moment_continuous n 2).comp (continuous_const.sub continuous_id)
  have hp : Continuous (fun u : ℝ => u^2) := by fun_prop
  rw [he,intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _),
    spline_moment_period_average,integral_pow]
  norm_num

theorem spline_moment_two_second_average :
    (∫ u in (0:ℝ)..1,splineMoment 1 2 u)=1/6 := by
  have he : (∫ u in (0:ℝ)..1,splineMoment 1 2 u)=∫ u in (0:ℝ)..1,u-u^2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    change splineMoment 1 2 u=u-u^2
    rw [spline_moment_two_formula 2 u hu.1 hu.2]
    ring
  have hc : Continuous (fun u : ℝ => u^2) := by fun_prop
  have hi : IntervalIntegrable (fun u : ℝ => u) volume 0 1 := continuous_id.intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub (f:=fun u : ℝ => u) (g:=fun u : ℝ => u^2) hi
    (hc.intervalIntegrable _ _),integral_id,integral_pow]
  norm_num

theorem spline_moment_second (n : ℕ) (t : ℝ) :
    splineMoment (n+2) 2 t=((n:ℝ)+3)/12 := by
  induction n generalizing t with
  | zero =>
    rw [show 0+2=0+1+1 by omega,spline_moment_second_step,spline_moment_two_second_average]
    norm_num
  | succ n ih =>
    rw [show n+1+2=n+1+1+1 by omega,spline_moment_second_step]
    simp_rw [show n+1+1=n+2 by omega,ih]
    rw [intervalIntegral.integral_const]
    simp only [sub_zero,one_smul]
    push_cast
    ring

theorem spline_moment_third_odd (n : ℕ) : Function.Odd (splineMoment (n+1) 3) := by
  intro t
  unfold splineMoment
  rw [← (Equiv.neg ℤ).tsum_eq (splineMomentTerm (n+1) 3 (-t))]
  have he (k : ℤ) : splineMomentTerm (n+1) 3 (-t) ((Equiv.neg ℤ) k)= -splineMomentTerm (n+1) 3 t k := by
    change splineMomentTerm (n+1) 3 (-t) (-k)=_
    unfold splineMomentTerm
    rw [Int.cast_neg,show -t-(-(k:ℝ))=-(t-k) by ring,centered_spline_even n]
    ring
  simp_rw [he,tsum_neg]

theorem spline_moment_third_average (n : ℕ) :
    (∫ u in (0:ℝ)..1,splineMoment (n+1) 3 u)=0 := by
  have hp := (spline_moment_periodic (n+1) 3).intervalIntegral_add_eq (-1/2) 0
  rw [show (-1/2:ℝ)+1=1/2 by norm_num,zero_add] at hp
  rw [← hp]
  have hn := intervalIntegral.integral_comp_neg (a:=(-1/2:ℝ)) (b:=(1/2:ℝ)) (splineMoment (n+1) 3)
  have he : (fun u : ℝ => splineMoment (n+1) 3 (-u))=fun u => -splineMoment (n+1) 3 u :=
    funext (spline_moment_third_odd n)
  rw [he] at hn
  rw [show -(1/2:ℝ)=-1/2 by ring,show -(-1/2:ℝ)=1/2 by ring,intervalIntegral.integral_neg] at hn
  linarith

theorem spline_moment_third (n : ℕ) (t : ℝ) : splineMoment (n+3) 3 t=0 := by
  rw [show n+3=n+2+1 by omega,spline_moment_step]
  have he : (∫ u in (-1/2:ℝ)..1/2,splineShiftMoment (n+2) 3 t u)=
      ∫ u in (-1/2:ℝ)..1/2,splineMoment (n+2) 3 (t-u)-(3*((n:ℝ)+3)/12)*u-u^3 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    change splineShiftMoment (n+2) 3 t u=splineMoment (n+2) 3 (t-u)-(3*((n:ℝ)+3)/12)*u-u^3
    rw [spline_shift_three _ _ _ (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])),
      spline_moment_second,spline_moment_first (n+1),spline_moment_partition]
    ring
  rw [he]
  have hc : Continuous (fun u : ℝ => splineMoment (n+2) 3 (t-u)) :=
    (spline_moment_continuous (n+1) 3).comp (continuous_const.sub continuous_id)
  have hlin : Continuous (fun u : ℝ => (3*((n:ℝ)+3)/12)*u) := by fun_prop
  have hpow : Continuous (fun u : ℝ => u^3) := by fun_prop
  rw [intervalIntegral.integral_sub (hc.sub hlin |>.intervalIntegrable _ _) (hpow.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hlin.intervalIntegrable _ _),
    spline_moment_period_average,spline_moment_third_average (n+1),intervalIntegral.integral_const_mul,integral_id,integral_pow]
  norm_num

/-- Math Workspace anchor: h-0c2ba82a53a6b47c
真实中心格点矩：D_0=1（m≥1），D_1=0（m≥2），D_2=m/12（m≥3），D_3=0（m≥4）。 -/
theorem spline_moment_law (n : ℕ) (t : ℝ) :
    splineMoment n 0 t=1 ∧ splineMoment (n+1) 1 t=0 ∧
      splineMoment (n+2) 2 t=((n:ℝ)+3)/12 ∧ splineMoment (n+3) 3 t=0 :=
  ⟨spline_moment_partition n t,spline_moment_first n t,spline_moment_second n t,spline_moment_third n t⟩

/-- Math Workspace anchor: h-82e0f7ff05f1a2e0
二阶中心核在 t=1/4 的一次矩0、二次矩3/16，在每个整数位置 t 二次矩0。 -/
theorem spline_moment_example_19_3 :
    splineMoment 1 1 (1/4)=0 ∧ splineMoment 1 2 (1/4)=3/16 ∧
      ∀ j : ℤ, splineMoment 1 2 j=0 := by
  refine ⟨?_,?_,?_⟩
  · rw [spline_moment_two_formula 1 _ (by norm_num) (by norm_num)]
    norm_num
  · rw [spline_moment_two_formula 2 _ (by norm_num) (by norm_num)]
    norm_num
  · intro j
    have hh := spline_moment_add_int 1 2 0 j
    rw [zero_add] at hh
    rw [hh,spline_moment_two_formula 2 _ (by norm_num) (by norm_num)]
    norm_num

theorem centered_spline_three_nonneg (x : ℝ) (hx : 0≤x) :
    centeredSpline 2 x =
      if x≤1/2 then 3/4-x^2 else if x≤3/2 then (3/2-x)^2/2 else 0 := by
  rw [centeredSpline,cardinal_spline_truncated 2 (by decide),splineTruncSum]
  norm_num [Finset.sum_range_succ]
  have h0 : 0≤x+3/2 := by linarith
  have h1 : 0≤x+3/2-1 := by linarith
  rw [max_eq_left h0,max_eq_left h1]
  by_cases h2 : x≤1/2
  · rw [max_eq_right (by linarith : x+3/2-2≤0),max_eq_right (by linarith : x+3/2-3≤0),if_pos h2]
    ring
  · rw [max_eq_left (by linarith : 0≤x+3/2-2),if_neg h2]
    by_cases h3 : x≤3/2
    · rw [max_eq_right (by linarith : x+3/2-3≤0),if_pos h3]
      ring
    · rw [max_eq_left (by linarith : 0≤x+3/2-3),if_neg h3]
      ring

theorem centered_spline_three (x : ℝ) :
    centeredSpline 2 x =
      if |x|≤1/2 then 3/4-x^2 else if |x|≤3/2 then (3/2-|x|)^2/2 else 0 := by
  have he : centeredSpline 2 x=centeredSpline 2 |x| := by
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos (le_of_not_ge hx),centered_spline_even 1]
  rw [he,centered_spline_three_nonneg _ (abs_nonneg _),sq_abs]

theorem centered_spline_three_derivative (x : ℝ) :
    HasDerivAt (centeredSpline 2) (centeredSpline 1 (x+1/2)-centeredSpline 1 (x-1/2)) x := by
  have hh := (cardinal_spline_derivative 1 cardinal_spline_two_continuous (x+3/2)).comp x
    ((hasDerivAt_id x).add_const (3/2))
  have he : centeredSpline 2=cardinalSpline 2 ∘ (fun y : ℝ => y+3/2) := by
    funext y
    norm_num [centeredSpline,Function.comp_def]
  rw [he,centeredSpline,centeredSpline]
  simp only [Nat.cast_one]
  change HasDerivAt _ (cardinalSpline 1 (x+1/2+((1:ℝ)+1)/2)-
    cardinalSpline 1 (x-1/2+((1:ℝ)+1)/2)) x
  rw [show x+1/2+((1:ℝ)+1)/2=x+3/2 by ring,show x-1/2+((1:ℝ)+1)/2=x+3/2-1 by ring]
  simpa using hh

theorem spline_ex01_values :
    centeredSpline 2 (-1/2)=1/2 ∧ centeredSpline 2 (1/2)=1/2 ∧
      centeredSpline 2 (-3/2)=0 ∧ centeredSpline 2 (3/2)=0 := by
  norm_num [centered_spline_three]

/-- Math Workspace anchor: h-ca6045a2ffc7213d
实际卷积导出的 M2 三角形与 M3 分段式：内段3/4−x²，外段 (3/2−|x|)²/2，边界外0；±1/2 值1/2、导数∓1；±3/2 值和导数均0。 -/
theorem spline_ex01_derivatives :
    HasDerivAt (centeredSpline 2) 1 (-1/2) ∧
      HasDerivAt (centeredSpline 2) (-1) (1/2) ∧
      HasDerivAt (centeredSpline 2) 0 (-3/2) ∧
      HasDerivAt (centeredSpline 2) 0 (3/2) := by
  refine ⟨?_,?_,?_,?_⟩
  · have hh := centered_spline_three_derivative (-1/2)
    norm_num [centered_spline_two] at hh
    simpa [neg_div] using hh
  · have hh := centered_spline_three_derivative (1/2)
    norm_num [centered_spline_two] at hh
    exact hh
  · have hh := centered_spline_three_derivative (-3/2)
    norm_num [centered_spline_two] at hh
    simpa [neg_div] using hh
  · have hh := centered_spline_three_derivative (3/2)
    norm_num [centered_spline_two] at hh
    exact hh

/-- Math Workspace anchor: h-dfbd084d15fe42a1
二阶真实零/一/二次矩：t=1/4 时(1,0,3/16)，t=1/2 时(1,0,1/4)，二次矩均不等于 m/12=1/6。 -/
theorem spline_ex02 :
    (splineMoment 1 0 (1/4)=1 ∧ splineMoment 1 1 (1/4)=0 ∧ splineMoment 1 2 (1/4)=3/16) ∧
    (splineMoment 1 0 (1/2)=1 ∧ splineMoment 1 1 (1/2)=0 ∧ splineMoment 1 2 (1/2)=1/4) ∧
    splineMoment 1 2 (1/4)≠(2:ℝ)/12 ∧ splineMoment 1 2 (1/2)≠(2:ℝ)/12 := by
  simp only [spline_moment_two_formula _ _ (by norm_num : 0≤(1/4:ℝ)) (by norm_num : (1/4:ℝ)≤1),
    spline_moment_two_formula _ _ (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1)]
  norm_num

theorem centered_three_integer_weights :
    centeredSpline 2 (-1)=1/8 ∧ centeredSpline 2 0=3/4 ∧ centeredSpline 2 1=1/8 ∧
      ∀ k : ℤ, k∉({-1,0,1}:Finset ℤ) → centeredSpline 2 k=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [centered_spline_three]
  · norm_num [centered_spline_three]
  · norm_num [centered_spline_three]
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    have h : k≤ -2 ∨ 2≤k := by omega
    rw [centered_spline_three]
    have hh : (3/2:ℝ) < |(k:ℝ)| := by
      rcases h with h|h
      · have hh : (k:ℝ)≤ -2 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith : (k:ℝ)≤0)]
        linarith
      · have hh : 2≤(k:ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith : 0≤(k:ℝ))]
        linarith
    rw [if_neg (by linarith),if_neg hh.not_ge]

theorem centered_three_half_weights :
    centeredSpline 2 (1/2)=1/2 ∧ centeredSpline 2 (-1/2)=1/2 ∧
      ∀ k : ℤ, k∉({0,1}:Finset ℤ) → centeredSpline 2 (1/2-k)=0 := by
  refine ⟨by norm_num [centered_spline_three],by norm_num [centered_spline_three],?_⟩
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  have h : k≤ -1 ∨ 2≤k := by omega
  have hh : (3/2:ℝ)≤|(1/2:ℝ)-k| := by
    rcases h with h|h
    · have hh : (k:ℝ)≤ -1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0≤(1/2:ℝ)-k)]
      linarith
    · have hh : 2≤(k:ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (1/2:ℝ)-k≤0)]
      linarith
  rw [centered_spline_three,if_neg (by linarith)]
  split_ifs with he
  · have hv : |(1/2:ℝ)-k|=3/2 := le_antisymm he hh
    rw [hv]
    norm_num
  · rfl

theorem spline_moment_three_at_zero (q : ℕ) :
    splineMoment 2 q 0=(-1:ℝ)^q/8+0^q*(3/4)+(1:ℝ)^q/8 := by
  unfold splineMoment
  rw [tsum_eq_sum (s:={-1,0,1})]
  · rw [Finset.sum_insert (by decide : (-1:ℤ)∉({0,1}:Finset ℤ)),Finset.sum_pair (by decide : (0:ℤ)≠1)]
    have h := centered_three_integer_weights
    simp only [splineMomentTerm,Int.cast_neg,Int.cast_one,Int.cast_zero,sub_zero,zero_sub,neg_neg,h.1,h.2.1,h.2.2.1]
    ring
  · intro k hk
    rw [splineMomentTerm,zero_sub]
    have hk' : -k∉({-1,0,1}:Finset ℤ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk ⊢
      omega
    rw [← Int.cast_neg,centered_three_integer_weights.2.2.2 (-k) hk',mul_zero]

theorem spline_moment_three_at_half (q : ℕ) :
    splineMoment 2 q (1/2)=(-1/2:ℝ)^q/2+(1/2:ℝ)^q/2 := by
  unfold splineMoment
  rw [tsum_eq_sum (s:={0,1})]
  · rw [Finset.sum_pair (by decide : (0:ℤ)≠1)]
    simp only [splineMomentTerm,Int.cast_zero,Int.cast_one,sub_zero,zero_sub,centered_three_half_weights.1]
    rw [show (1:ℝ)-1/2=1/2 by ring,show (1/2:ℝ)-1= -1/2 by ring,centered_three_half_weights.2.1]
    ring
  · intro k hk
    rw [splineMomentTerm,centered_three_half_weights.2.2 k hk,mul_zero]

/-- Math Workspace anchor: h-8b0a5bb625407af8
三阶真实分段核在 t=0 的 −1,0,1 权重1/8,3/4,1/8；t=1/2 时仅0,1 非零各1/2；两点 D_0=1,D_1=0,D_2=1/4。 -/
theorem spline_ex03 :
    (splineMoment 2 0 0=1 ∧ splineMoment 2 1 0=0 ∧ splineMoment 2 2 0=1/4) ∧
    (splineMoment 2 0 (1/2)=1 ∧ splineMoment 2 1 (1/2)=0 ∧ splineMoment 2 2 (1/2)=1/4) := by
  norm_num [spline_moment_three_at_zero,spline_moment_three_at_half]

theorem centered_four_values :
    centeredSpline 3 0=2/3 ∧ centeredSpline 3 1=1/6 ∧ centeredSpline 3 2=0 := by
  unfold centeredSpline
  rw [cardinal_spline_truncated 3 (by decide),cardinal_spline_truncated 3 (by decide),cardinal_spline_truncated 3 (by decide)]
  norm_num [splineTruncSum,Finset.sum_range_succ,show Nat.choose 4 2=6 by decide]

theorem centered_four_integer_weights :
    centeredSpline 3 (-1)=1/6 ∧ centeredSpline 3 0=2/3 ∧ centeredSpline 3 1=1/6 ∧
      ∀ k : ℤ, k∉({-1,0,1}:Finset ℤ) → centeredSpline 3 k=0 := by
  refine ⟨by rw [centered_spline_even 2,centered_four_values.2.1],centered_four_values.1,centered_four_values.2.1,?_⟩
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  have h : k≤ -3 ∨ k= -2 ∨ k=2 ∨ 3≤k := by omega
  rcases h with h|rfl|rfl|h
  · have h' : (k:ℝ)≤ -3 := by exact_mod_cast h
    apply centered_spline_zero_outside
    rw [abs_of_nonpos (by linarith : (k:ℝ)≤0)]
    norm_num
    linarith
  · simp only [Int.cast_neg,Int.cast_ofNat]
    rw [centered_spline_even 2,centered_four_values.2.2]
  · exact centered_four_values.2.2
  · have h' : 3≤(k:ℝ) := by exact_mod_cast h
    apply centered_spline_zero_outside
    rw [abs_of_nonneg (by linarith : 0≤(k:ℝ))]
    norm_num
    linarith

theorem spline_moment_four_at_zero (q : ℕ) :
    splineMoment 3 q 0=(-1:ℝ)^q/6+0^q*(2/3)+(1:ℝ)^q/6 := by
  unfold splineMoment
  rw [tsum_eq_sum (s:={-1,0,1})]
  · rw [Finset.sum_insert (by decide : (-1:ℤ)∉({0,1}:Finset ℤ)),Finset.sum_pair (by decide : (0:ℤ)≠1)]
    have h := centered_four_integer_weights
    simp only [splineMomentTerm,Int.cast_neg,Int.cast_one,Int.cast_zero,sub_zero,zero_sub,neg_neg,h.1,h.2.1,h.2.2.1]
    ring
  · intro k hk
    rw [splineMomentTerm,zero_sub]
    have hk' : -k∉({-1,0,1}:Finset ℤ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk ⊢
      omega
    rw [← Int.cast_neg,centered_four_integer_weights.2.2.2 (-k) hk',mul_zero]

/-- Math Workspace anchor: h-4cd5628bde8eff82
四阶真实截断幂式 M4(0)=2/3,M4(1)=1/6,M4(2)=0；t=0 真实 D0=1,D2=1/3。 -/
theorem spline_ex04 : splineMoment 3 0 0=1 ∧ splineMoment 3 2 0=1/3 := by
  norm_num [spline_moment_four_at_zero]

/-- Math Workspace anchor: h-e42ca01cbb718bb8
二阶 D3(t)=s(1−s)(1−2s)，s 为实际小数部分；周期平均0，t=1/4 实际值3/32≠0。 -/
theorem spline_ex05 :
    (∀ t : ℝ, splineMoment 1 3 t=Int.fract t*(1-Int.fract t)*(1-2*Int.fract t)) ∧
    (∫ u in (0:ℝ)..1,splineMoment 1 3 u)=0 ∧ splineMoment 1 3 (1/4)=3/32 := by
  refine ⟨spline_moment_two_third,spline_moment_third_average 0,?_⟩
  rw [spline_moment_two_formula 3 _ (by norm_num) (by norm_num)]
  norm_num

theorem cardinal_spline_tsupport (n : ℕ) : tsupport (cardinalSpline n)=Icc 0 ((n:ℝ)+1) := by
  apply le_antisymm
  · exact closure_minimal (cardinal_spline_support n) isClosed_Icc
  · rw [← closure_Ioo (by positivity : (0:ℝ)≠(n:ℝ)+1)]
    apply closure_mono
    intro x hx
    exact (cardinal_spline_positive n x hx.1 hx.2).ne'

theorem centered_spline_positive (n : ℕ) (x : ℝ) (hx : |x|<((n:ℝ)+1)/2) :
    0<centeredSpline n x := by
  unfold centeredSpline
  have h := abs_lt.mp hx
  exact cardinal_spline_positive n _ (by linarith [h.1]) (by linarith [h.2])

theorem centered_spline_tsupport (n : ℕ) :
    tsupport (centeredSpline n)=Icc (-((n:ℝ)+1)/2) (((n:ℝ)+1)/2) := by
  apply le_antisymm
  · exact closure_minimal (centered_spline_support n) isClosed_Icc
  · have hn : 0≤(n:ℝ) := by positivity
    rw [← closure_Ioo (ne_of_lt (by linarith : -((n:ℝ)+1)/2 < ((n:ℝ)+1)/2))]
    apply closure_mono
    intro x hx
    exact (centered_spline_positive n x (abs_lt.mpr ⟨by linarith [hx.1],hx.2⟩)).ne'

theorem centered_spline_mass (n : ℕ) : (∫ x : ℝ,centeredSpline n x)=1 := by
  unfold centeredSpline
  rw [integral_add_right_eq_self,cardinal_spline_mass]

theorem spline_moment_uniform_compact_band (n q : ℕ) (a b : ℝ) :
    ∃ S : Finset ℤ, ∀ t ∈ Icc a b, splineMoment n q t=∑ k∈S,splineMomentTerm n q t k := by
  refine ⟨Finset.Icc (⌊a⌋-(n:ℤ)-2) (⌊b⌋+(n:ℤ)+2),?_⟩
  intro t ht
  unfold splineMoment
  apply tsum_eq_sum
  intro k hk
  have hh : k∉splineBand n t := by
    intro h
    apply hk
    have h1 := Int.floor_mono ht.1
    have h2 := Int.floor_mono ht.2
    simp only [splineBand,Finset.mem_Icc] at h ⊢
    omega
  rw [splineMomentTerm,show t-(k:ℝ)=t-0-k by ring,spline_band_zero n t 0 (by norm_num) k hh,mul_zero]

theorem centered_spline_box_piece (j : ℤ) :
    ∃ p : ℝ[X], p.natDegree≤0 ∧
      ∀ x : ℝ, (j:ℝ)-1/2≤x → x<(j:ℝ)+1/2 → centeredSpline 0 x=p.eval x := by
  refine ⟨C (if j=0 then 1 else 0),(natDegree_C _).le,?_⟩
  intro x hx hx'
  rw [centered_spline_box,Polynomial.eval_C]
  by_cases hj : j=0
  · subst j
    simp only [Int.cast_zero,zero_sub,zero_add] at hx hx'
    rw [if_pos ⟨by linarith,hx'⟩,if_pos rfl]
  · have hj' : j≤ -1 ∨ 1≤j := by omega
    have hn : ¬(-1/2≤x ∧ x<1/2) := by
      intro h
      rcases hj' with h'|h'
      · have hr : (j:ℝ)≤ -1 := by exact_mod_cast h'
        linarith [h.1]
      · have hr : 1≤(j:ℝ) := by exact_mod_cast h'
        linarith [h.2]
    rw [if_neg hn,if_neg hj]

end
end MathLibrary.ApproximationTheory
