import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

noncomputable section
open scoped unitInterval ENNReal BigOperators
open MeasureTheory Filter Topology Set
namespace MathLibrary.ApproximationTheory.Korovkin

abbrev PosOp (X : Type*) [TopologicalSpace X] := C(X,ℝ) →ₚ[ℝ] C(X,ℝ)

section Basic
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def kAbs (f : C(X,ℝ)) : C(X,ℝ) := ⟨fun x => |f x|, f.continuous.abs⟩

theorem k_abs_estimate (L : PosOp X) (f : C(X,ℝ)) (x : X) :
    |L f x| ≤ L (kAbs f) x ∧ L (kAbs f) x ≤ ‖f‖ * L 1 x := by
  have h1 : f ≤ kAbs f := ContinuousMap.le_def.mpr fun x => le_abs_self (f x)
  have h2 : -f ≤ kAbs f := ContinuousMap.le_def.mpr fun x => neg_le_abs (f x)
  have h3 : kAbs f ≤ ‖f‖ • (1 : C(X,ℝ)) := by
    apply ContinuousMap.le_def.mpr
    intro t
    simpa [kAbs, Real.norm_eq_abs] using f.norm_coe_le_norm t
  have a := ContinuousMap.le_def.mp (L.toOrderHom.monotone h1) x
  have b := ContinuousMap.le_def.mp (L.toOrderHom.monotone h2) x
  have c := ContinuousMap.le_def.mp (L.toOrderHom.monotone h3) x
  change L f x ≤ L (kAbs f) x at a
  change L (-f) x ≤ L (kAbs f) x at b
  change L (kAbs f) x ≤ L (‖f‖ • (1 : C(X,ℝ))) x at c
  rw [map_neg] at b
  rw [map_smul] at c
  simp only [ContinuousMap.neg_apply] at b
  simp only [ContinuousMap.smul_apply, smul_eq_mul] at c
  exact ⟨abs_le.mpr ⟨by linarith, a⟩, c⟩

theorem k_norm_bound (L : PosOp X) (f : C(X,ℝ)) :
    ‖L f‖ ≤ ‖L 1‖ * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖f‖ * L 1 x := (k_abs_estimate L f x).1.trans (k_abs_estimate L f x).2
    _ ≤ ‖f‖ * ‖L 1‖ := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (L 1).norm_coe_le_norm x)) (norm_nonneg _)
    _ = _ := mul_comm _ _

def kContinuous (L : PosOp X) : C(X,ℝ) →L[ℝ] C(X,ℝ) :=
  L.toLinearMap.mkContinuous ‖L 1‖ (k_norm_bound L)

theorem k_norm_exact (L : PosOp X) : ‖kContinuous L‖ = ‖L 1‖ := by
  apply le_antisymm
  · exact (kContinuous L).opNorm_le_bound (norm_nonneg _) (k_norm_bound L)
  · have h := (kContinuous L).le_opNorm (1 : C(X,ℝ))
    have h1 : ‖(1 : C(X,ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ (by norm_num)).mpr (by simp)
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) h1)

def kEvalCompact (L : PosOp X) (x : X) :
    CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ where
  toFun f := L f.toContinuousMap x
  map_add' f g := by change L (f.toContinuousMap + g.toContinuousMap) x = _; rw [map_add]; rfl
  map_smul' r f := by change L (r • f.toContinuousMap) x = _; rw [map_smul]; rfl
  monotone' f g h := by
    exact ContinuousMap.le_def.mp (L.toOrderHom.monotone
      (ContinuousMap.le_def.mpr fun y => h y)) x

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

def kMeasure (L : PosOp X) (x : X) : Measure X := RealRMK.rieszMeasure (kEvalCompact L x)

theorem k_measure_integral (L : PosOp X) (x : X) (f : C(X,ℝ)) :
    ∫ t, f t ∂kMeasure L x = L f x := by
  exact RealRMK.integral_rieszMeasure (kEvalCompact L x)
    (CompactlySupportedContinuousMap.continuousMapEquiv f)

instance kMeasure_finite (L : PosOp X) (x : X) : IsFiniteMeasure (kMeasure L x) := by
  unfold kMeasure
  infer_instance

theorem k_measure_mass (L : PosOp X) (x : X) :
    (kMeasure L x).real univ = L 1 x := by
  simpa [ContinuousMap.one_apply, integral_const] using k_measure_integral L x (1 : C(X,ℝ))

theorem k_measure_probability (L : PosOp X) (h : L 1 = 1) (x : X) :
    IsProbabilityMeasure (kMeasure L x) := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  simpa [Measure.real, h] using k_measure_mass L x

end Basic

section General
variable {X : Type*} [MetricSpace X] [CompactSpace X]

def kSquared (x : X) : C(X,ℝ) := ⟨fun t => dist t x ^ 2, by fun_prop⟩
def kMoment (L : PosOp X) (x : X) := L (kSquared x) x
def kError (L : PosOp X) (f : C(X,ℝ)) := ‖L f - f‖

omit [CompactSpace X] in
theorem k_moment_nonneg (L : PosOp X) (x : X) : 0 ≤ kMoment L x := by
  exact ContinuousMap.le_def.mp (L.map_nonneg
    (ContinuousMap.le_def.mpr fun t => sq_nonneg (dist t x))) x

omit [CompactSpace X] in
theorem k_mass_nonneg (L : PosOp X) (x : X) : 0 ≤ L 1 x := by
  exact ContinuousMap.le_def.mp (L.map_nonneg
    (ContinuousMap.le_def.mpr fun _ => zero_le_one)) x

theorem k_eval_error (L : PosOp X) (f : C(X,ℝ)) (x : X) :
    |L f x-f x| ≤ L (kAbs (f - f x • (1 : C(X,ℝ)))) x +
      |L 1 x-1| * |f x| := by
  have h := (k_abs_estimate L (f - f x • (1:C(X,ℝ))) x).1
  rw [map_sub,map_smul] at h
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul] at h
  have he : L f x-f x = (L f x-f x*L 1 x) + (L 1 x-1)*f x := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add_left h _)

theorem k_envelope (L : PosOp X) (f : C(X,ℝ)) (x : X) (a b : ℝ)
    (h : ∀ t : X, |f t-f x| ≤ a+b*dist t x^2) :
    |L f x-f x| ≤ a*L 1 x+b*kMoment L x+|L 1 x-1| * |f x| := by
  have hd : kAbs (f-f x • (1:C(X,ℝ))) ≤ a • (1:C(X,ℝ))+b • kSquared x := by
    apply ContinuousMap.le_def.mpr
    intro t
    simpa [kAbs,kSquared] using h t
  have hm := ContinuousMap.le_def.mp (L.toOrderHom.monotone hd) x
  change L (kAbs (f-f x • (1:C(X,ℝ)))) x ≤ L (a • (1:C(X,ℝ))+b • kSquared x) x at hm
  rw [map_add,map_smul,map_smul] at hm
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul] at hm
  exact (k_eval_error L f x).trans (add_le_add_left hm _)

theorem k_uniform_envelope (f : C(X,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x t : X, |f t-f x| ≤ ε+2*‖f‖ / δ^2 * dist t x^2 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  refine ⟨δ,hδ,fun x t => ?_⟩
  by_cases hs : dist t x < δ
  · have hh := hd hs
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right (by positivity))
  · have hb : |f t-f x| ≤ 2*‖f‖ := by
      have ht := f.norm_coe_le_norm t
      have hx := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at ht hx
      linarith [abs_sub (f t) (f x)]
    have hratio : 1 ≤ dist t x^2 / δ^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith [dist_nonneg (x:=t) (y:=x)])
    have hm := mul_le_mul_of_nonneg_left hratio (show 0≤2*‖f‖ by positivity)
    linarith [show 2*‖f‖* (dist t x^2 / δ^2) = 2*‖f‖ / δ^2 * dist t x^2 by ring]

theorem k_uniform_from_moment [Nonempty X] (L : ℕ → PosOp X) (D : ℕ → ℝ)
    (hD : ∀ n x, kMoment (L n) x ≤ D n) (hD0 : Tendsto D atTop (𝓝 0))
    (h1 : Tendsto (fun n => kError (L n) 1) atTop (𝓝 0)) (f : C(X,ℝ)) :
    Tendsto (fun n => kError (L n) f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := k_uniform_envelope f (show 0<ε/2 by positivity)
  let b := 2*‖f‖/δ^2
  let u : ℕ → ℝ := fun n => (ε/2)*(1+kError (L n) 1)+b*D n+‖f‖*kError (L n) 1
  have hu : Tendsto u atTop (𝓝 (ε/2)) := by
    have hh := (((tendsto_const_nhds (x := (1:ℝ))).add h1).const_mul (ε/2)).add (hD0.const_mul b) |>.add (h1.const_mul ‖f‖)
    simpa [u] using hh
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hu (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have he : kError (L n) f ≤ u n := by
    have hpoint (x : X) : |L n f x-f x| ≤ u n := by
      have hm := k_envelope (L n) f x (ε/2) b (hd x)
      have hmassabs : |L n 1 x-1| ≤ kError (L n) 1 := by
        simpa [kError,Real.norm_eq_abs] using (L n 1-1).norm_coe_le_norm x
      have hmass : L n 1 x ≤ 1+kError (L n) 1 := by linarith [le_abs_self (L n 1 x-1)]
      have hfx : |f x|≤‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
      have ha := mul_le_mul_of_nonneg_left hmass (show 0≤ε/2 by positivity)
      have hb := mul_le_mul_of_nonneg_left (hD n x) (show 0≤b by dsimp [b]; positivity)
      have hc := mul_le_mul hmassabs hfx (abs_nonneg _) ((abs_nonneg _).trans hmassabs)
      dsimp [u]
      nlinarith [mul_comm ‖f‖ (kError (L n) 1)]
    apply (ContinuousMap.norm_le _ ((abs_nonneg _).trans (hpoint (Classical.choice ‹Nonempty X›)))).mpr
    intro y
    simpa [Real.norm_eq_abs] using hpoint y
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤kError (L n) f from norm_nonneg _)]
  have hupper := hN n hn
  rw [Real.dist_eq] at hupper
  linarith [le_abs_self (u n-ε/2)]

end General

def kId : C(I,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
def kSq : C(I,ℝ) := kId^2

/-- Math Workspace anchor: h-dd32b25e6d62ca40
任意实际正线性算子自动有界，精确算子范数等于 L1 的一致范数；每点 Riesz 非负测度总质量 L1，保持常数即为概率测度；中心二次矩非负且精确展开。 -/
theorem k_interval_moment_expansion (L : PosOp I) (x : I) :
    kMoment L x = L kSq x-2*(x:ℝ)*L kId x+(x:ℝ)^2*L 1 x := by
  have he : kSquared x = kSq -(2*(x:ℝ)) • kId + (x:ℝ)^2 • (1:C(I,ℝ)) := by
    ext t
    change dist (t:ℝ) (x:ℝ)^2 = (t:ℝ)^2-(2*(x:ℝ))*(t:ℝ)+(x:ℝ)^2*1
    rw [Real.dist_eq,sq_abs]
    ring
  rw [kMoment, he, map_add,map_sub,map_smul,map_smul]
  rfl

theorem k_interval_moment_bound (L : PosOp I) (x : I) :
    kMoment L x ≤ kError L kSq+2*kError L kId+kError L 1 := by
  have hx0 := x.property.1
  have hx1 := x.property.2
  have h0 : |L 1 x-1| ≤ kError L 1 := by simpa [kError,Real.norm_eq_abs] using (L 1-1).norm_coe_le_norm x
  have h1 : |L kId x-(x:ℝ)| ≤ kError L kId := by simpa [kError,kId,Real.norm_eq_abs] using (L kId-kId).norm_coe_le_norm x
  have h2 : |L kSq x-(x:ℝ)^2| ≤ kError L kSq := by simpa [kError,kSq,kId,Real.norm_eq_abs] using (L kSq-kSq).norm_coe_le_norm x
  rw [k_interval_moment_expansion]
  have h10 := mul_le_mul_of_nonneg_left (neg_abs_le (L kId x-(x:ℝ))) (show 0≤2*(x:ℝ) by positivity)
  have h11 := mul_le_mul_of_nonneg_left h1 (show 0≤2*(x:ℝ) by positivity)
  have h12 := mul_le_mul_of_nonneg_right hx1 (show 0≤2*kError L kId by unfold kError; positivity)
  have h00 := mul_le_mul_of_nonneg_left (le_abs_self (L 1 x-1)) (sq_nonneg (x:ℝ))
  have h01 := mul_le_mul_of_nonneg_left h0 (sq_nonneg (x:ℝ))
  have h02 := mul_le_mul_of_nonneg_right (show (x:ℝ)^2≤1 by nlinarith) (show 0≤kError L 1 from norm_nonneg _)
  nlinarith only [le_abs_self (L kSq x-(x:ℝ)^2),h2,h10,h11,h12,h00,h01,h02]

/-- Math Workspace anchor: h-b3951ce519a6480b
任意一列区间正线性算子，常数、一次、二次三个测试收敛等价于所有连续函数一致收敛；三个测试均不能无条件省略。 -/
theorem k_interval_korovkin (L : ℕ → PosOp I) :
    (Tendsto (fun n => kError (L n) 1) atTop (𝓝 0) ∧
     Tendsto (fun n => kError (L n) kId) atTop (𝓝 0) ∧
     Tendsto (fun n => kError (L n) kSq) atTop (𝓝 0)) ↔
    ∀ f : C(I,ℝ), Tendsto (fun n => kError (L n) f) atTop (𝓝 0) := by
  constructor
  · rintro ⟨h0,h1,h2⟩ f
    apply k_uniform_from_moment L (fun n => kError (L n) kSq + 2*kError (L n) kId+kError (L n) 1)
      (fun n x => k_interval_moment_bound (L n) x) _ h0 f
    simpa using (h2.add (h1.const_mul 2)).add h0
  · intro h
    exact ⟨h 1,h kId,h kSq⟩

def kEndpoint (g : C(I,ℝ)) (hg : ∀ x, 0≤g x ∧ g x≤1) : PosOp I where
  toFun f := f 0 • (1-g) + f 1 • g
  map_add' f h := by ext x; simp; ring
  map_smul' a f := by ext x; simp; ring
  monotone' f h hfh := by
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hfh 0) (sub_nonneg.mpr (hg x).2))
      (mul_le_mul_of_nonneg_right (hfh 1) (hg x).1)

theorem k_endpoint_eval (g : C(I,ℝ)) (hg : ∀ x, 0≤g x ∧ g x≤1) (f : C(I,ℝ)) (x : I) :
    kEndpoint g hg f x = (1-g x)*f 0+g x*f 1 := by
  change f 0*(1-g x)+f 1*g x = _
  ring

def kEndLinear : PosOp I := kEndpoint kId (fun x => x.property)
def kEndSquare : PosOp I := kEndpoint kSq (fun x => by
  change 0≤(x:ℝ)^2 ∧ (x:ℝ)^2≤1
  exact ⟨sq_nonneg _,by nlinarith [x.property.1,x.property.2]⟩)

def kAddOrigin : PosOp I where
  toFun f := f + f 0 • (1:C(I,ℝ))
  map_add' f g := by ext x; simp; ring
  map_smul' r f := by ext x; simp
  monotone' f g h := by
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact add_le_add (h x) (h 0)

theorem k_tests_necessary_examples :
    kEndLinear 1=1 ∧ kEndLinear kId=kId ∧ kEndLinear kSq≠kSq ∧
    kEndSquare 1=1 ∧ kEndSquare kSq=kSq ∧ kEndSquare kId≠kId ∧
    kAddOrigin kId=kId ∧ kAddOrigin kSq=kSq ∧ kAddOrigin 1≠1 := by
  let m : I := ⟨1/2,by constructor <;> norm_num⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · ext x; simp [kEndLinear,k_endpoint_eval]
  · ext x; simp [kEndLinear,k_endpoint_eval,kId]
  · intro h
    have hv := congrArg (fun f:C(I,ℝ)=>f m) h
    simp [kEndLinear,k_endpoint_eval,kSq,kId,m] at hv
    norm_num at hv
  · ext x; simp [kEndSquare,k_endpoint_eval]
  · ext x; simp [kEndSquare,k_endpoint_eval,kSq,kId]
  · intro h
    have hv := congrArg (fun f:C(I,ℝ)=>f m) h
    simp [kEndSquare,k_endpoint_eval,kSq,kId,m] at hv
    norm_num at hv
  · ext x; change (x:ℝ)+(0:ℝ)*1 = x; ring
  · ext x; change (x:ℝ)^2+(0:ℝ)^2*1 = (x:ℝ)^2; ring
  · intro h
    have hv := congrArg (fun f:C(I,ℝ)=>f m) h
    change (1:ℝ)+1*1=1 at hv
    norm_num at hv

theorem k_endpoint_moment (x : I) :
    kEndLinear 1=1 ∧ kEndLinear kId=kId ∧ kEndLinear kSq=kId ∧
    kMoment kEndLinear x=(x:ℝ)*(1-(x:ℝ)) := by
  have h := k_tests_necessary_examples
  have hsq : kEndLinear kSq=kId := by ext t; simp [kEndLinear,k_endpoint_eval,kSq,kId]
  refine ⟨h.1,h.2.1,hsq,?_⟩
  rw [k_interval_moment_expansion,h.1,h.2.1,hsq]
  change (x:ℝ)-2*(x:ℝ)*(x:ℝ)+(x:ℝ)^2*1=_
  ring

theorem k_endpoint_error : kError kEndLinear kSq=1/4 := by
  have hsq := (k_endpoint_moment 0).2.2.1
  unfold kError
  rw [hsq]
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    change |(x:ℝ)-(x:ℝ)^2|≤1/4
    rw [abs_of_nonneg (by nlinarith [x.property.1,x.property.2])]
    nlinarith [sq_nonneg ((x:ℝ)-1/2)]
  · let m : I := ⟨1/2,by constructor <;> norm_num⟩
    have h := (kId-kSq).norm_coe_le_norm m
    change ‖(1/2:ℝ)-(1/2:ℝ)^2‖ ≤ _ at h
    norm_num [Real.norm_eq_abs] at h ⊢
    exact h


section Euclidean
variable {d : ℕ}
variable (K : Set (EuclideanSpace ℝ (Fin d)))

def kCoord (i : Fin d) : C(K,ℝ) :=
  ⟨fun x => x.val.ofLp i,(PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_subtype_val⟩
def kNormSq : C(K,ℝ) := ⟨fun x => ‖x.val‖^2,by fun_prop⟩

theorem k_euclidean_moment_expansion (L : PosOp K) (x : K) :
    kMoment L x = L (kNormSq K) x - 2*(∑ i : Fin d, kCoord K i x * L (kCoord K i) x) +
      kNormSq K x * L 1 x := by
  have he : kSquared x = kNormSq K - (2:ℝ) • (∑ i : Fin d, kCoord K i x • kCoord K i) +
    kNormSq K x • (1:C(K,ℝ)) := by
    ext t
    change dist t.val x.val ^ 2 = _
    rw [EuclideanSpace.dist_sq_eq]
    simp only [kCoord,kNormSq,Real.dist_eq,sq_abs, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply,smul_eq_mul,ContinuousMap.coe_mk,
      ContinuousMap.coe_sum, Finset.sum_apply]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [kMoment,he,map_add,map_sub,map_smul,map_sum,map_smul]
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.coe_sum,Finset.sum_apply,map_smul]

variable [CompactSpace K]

theorem k_euclidean_moment_bound (L : PosOp K) (x : K) :
    kMoment L x ≤ kError L (kNormSq K) +
      2*(∑ i : Fin d, ‖kCoord K i‖*kError L (kCoord K i))+
      ‖kNormSq K‖*kError L 1 := by
  rw [k_euclidean_moment_expansion]
  let a := fun i : Fin d => kCoord K i x
  let b := fun i : Fin d => L (kCoord K i) x
  have he : kNormSq K x = ∑ i, a i ^ 2 := EuclideanSpace.real_norm_sq_eq x.val
  have hsum : (∑ i, -a i*(b i-a i)) ≤ ∑ i, ‖kCoord K i‖*kError L (kCoord K i) := by
    apply Finset.sum_le_sum
    intro i _
    have ha : |a i|≤‖kCoord K i‖ := by simpa [a,Real.norm_eq_abs] using (kCoord K i).norm_coe_le_norm x
    have hb : |b i-a i|≤kError L (kCoord K i) := by
      simpa [a,b,kError,Real.norm_eq_abs] using (L (kCoord K i)-kCoord K i).norm_coe_le_norm x
    calc
      _ ≤ |-a i*(b i-a i)| := le_abs_self _
      _ = |a i| * |b i-a i| := by rw [abs_mul,abs_neg]
      _ ≤ _ := mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
  have h0 : |L 1 x-1|≤kError L 1 := by simpa [kError,Real.norm_eq_abs] using (L 1-1).norm_coe_le_norm x
  have hsq : |L (kNormSq K) x-kNormSq K x|≤kError L (kNormSq K) := by
    simpa [kError,Real.norm_eq_abs] using (L (kNormSq K)-kNormSq K).norm_coe_le_norm x
  have hx : |kNormSq K x| ≤ ‖kNormSq K‖ := by simpa [Real.norm_eq_abs] using (kNormSq K).norm_coe_le_norm x
  have hp : kNormSq K x*(L 1 x-1) ≤ ‖kNormSq K‖*kError L 1 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hx h0 (abs_nonneg _) (norm_nonneg _))
  have hs : (∑ i, -a i*(b i-a i)) = -(∑ i, a i*b i) + kNormSq K x := by
    rw [he, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs] at hsum
  change L (kNormSq K) x - 2*(∑ i, a i*b i)+kNormSq K x*L 1 x≤_
  linarith [le_abs_self (L (kNormSq K) x-kNormSq K x)]

/-- Math Workspace anchor: h-a3eae8d81d56dcf7
任意非空有限维真实欧氏紧子集上的正线性算子，只测试常数、每个坐标及平方模函数即可一致收敛；单位圆周仅需三个测试。 -/
theorem k_euclidean_korovkin [Nonempty K] (L : ℕ → PosOp K)
    (h0 : Tendsto (fun n => kError (L n) 1) atTop (𝓝 0))
    (hc : ∀ i : Fin d, Tendsto (fun n => kError (L n) (kCoord K i)) atTop (𝓝 0))
    (hs : Tendsto (fun n => kError (L n) (kNormSq K)) atTop (𝓝 0)) :
    ∀ f : C(K,ℝ), Tendsto (fun n => kError (L n) f) atTop (𝓝 0) := by
  intro f
  let D := fun n => kError (L n) (kNormSq K) +
      2*(∑ i : Fin d, ‖kCoord K i‖*kError (L n) (kCoord K i))+
      ‖kNormSq K‖*kError (L n) 1
  have hsum : Tendsto (fun n => ∑ i : Fin d, ‖kCoord K i‖ * kError (L n) (kCoord K i)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.univ : Finset (Fin d))
      (fun i _ => (hc i).const_mul ‖kCoord K i‖)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using (hs.add (hsum.const_mul 2)).add (h0.const_mul ‖kNormSq K‖)
  exact k_uniform_from_moment L D (fun n x => k_euclidean_moment_bound K (L n) x) hD h0 f

theorem k_unit_sphere_korovkin [Nonempty K] (hK : ∀ x : K, ‖x.val‖=1) (L : ℕ → PosOp K)
    (h0 : Tendsto (fun n => kError (L n) 1) atTop (𝓝 0))
    (hc : ∀ i : Fin d, Tendsto (fun n => kError (L n) (kCoord K i)) atTop (𝓝 0)) :
    (kNormSq K = 1) ∧ ∀ f : C(K,ℝ), Tendsto (fun n => kError (L n) f) atTop (𝓝 0) := by
  have hsq : kNormSq K=1 := by ext x; change ‖x.val‖^2=1; rw [hK]; norm_num
  exact ⟨hsq,k_euclidean_korovkin K L h0 hc (hsq ▸ h0)⟩
end Euclidean


section Modulus

def kDistance (x : I) : C(I,ℝ) := ⟨fun t => dist t x, by fun_prop⟩
def kModValues (f : C(I,ℝ)) (δ : ℝ) : Set ℝ :=
  (fun p : I × I => |f p.1-f p.2|) '' {p | dist p.1 p.2 ≤ δ}
def kModulus (f : C(I,ℝ)) (δ : ℝ) : ℝ := sSup (kModValues f δ)

theorem k_mod_bdd (f : C(I,ℝ)) (δ : ℝ) : BddAbove (kModValues f δ) := by
  refine ⟨2*‖f‖,?_⟩
  rintro _ ⟨⟨x,y⟩,_,rfl⟩
  have hx := f.norm_coe_le_norm x
  have hy := f.norm_coe_le_norm y
  rw [Real.norm_eq_abs] at hx hy
  linarith [abs_sub (f x) (f y)]

theorem k_mod_bound (f : C(I,ℝ)) {δ : ℝ} {x y : I} (h : dist x y ≤ δ) :
    |f x-f y| ≤ kModulus f δ :=
  le_csSup (k_mod_bdd f δ) ⟨(x,y),h,rfl⟩

theorem k_mod_nonneg (f : C(I,ℝ)) {δ : ℝ} (h : 0≤δ) : 0≤kModulus f δ := by
  simpa using k_mod_bound f (x:=0) (y:=0) (by simpa using h)

theorem k_mod_steps (f : C(I,ℝ)) {δ : ℝ} (hδ : 0<δ) (n : ℕ) (x y : I)
    (h : dist x y ≤ (n:ℝ)*δ) : |f x-f y| ≤ (n:ℝ)*kModulus f δ := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,dist_le_zero] at h ⊢
    simp [h]
  | succ k ih =>
    let a : ℝ := (k:ℝ)/(k+1)
    have ha0 : 0≤a := by dsimp [a]; positivity
    have ha1 : a≤1 := (div_le_one (by positivity : (0:ℝ)<k+1)).mpr (by linarith)
    let zval := (1-a)*x.val+a*y.val
    have hz0 : 0≤zval := by
      dsimp [zval]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) x.property.1) (mul_nonneg ha0 y.property.1)
    have hz1 : zval≤1 := by
      have h1 := mul_le_mul_of_nonneg_left x.property.2 (sub_nonneg.mpr ha1)
      have h2 := mul_le_mul_of_nonneg_left y.property.2 ha0
      dsimp [zval]
      nlinarith
    let z : I := ⟨zval,hz0,hz1⟩
    have h1 : dist x z≤(k:ℝ)*δ := by
      change |x.val-zval|≤_
      have he : x.val-zval=a*(x.val-y.val) := by dsimp [zval];ring
      rw [he,abs_mul,abs_of_nonneg ha0]
      calc
        _ ≤ a*((k+1:ℝ)*δ) := mul_le_mul_of_nonneg_left (by simpa [Nat.cast_succ] using h) ha0
        _ = _ := by dsimp [a];field_simp
    have h2 : dist z y≤δ := by
      change |zval-y.val|≤_
      have he : zval-y.val=(1-a)*(x.val-y.val) := by dsimp [zval];ring
      rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha1)]
      calc
        _ ≤ (1-a)*((k+1:ℝ)*δ) := mul_le_mul_of_nonneg_left (by simpa [Nat.cast_succ] using h) (sub_nonneg.mpr ha1)
        _ = _ := by dsimp [a];field_simp;ring
    calc
      _ ≤ |f x-f z|+|f z-f y| := abs_sub_le _ _ _
      _ ≤ (k:ℝ)*kModulus f δ+kModulus f δ := add_le_add (ih x z h1) (k_mod_bound f h2)
      _ = _ := by push_cast;ring

theorem k_mod_subdivision (f : C(I,ℝ)) {δ : ℝ} (hδ : 0<δ) (x y : I) :
    |f x-f y| ≤ (1+dist x y/δ)*kModulus f δ := by
  have hceil : dist x y ≤ (⌈dist x y/δ⌉₊:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  refine (k_mod_steps f hδ _ x y hceil).trans (mul_le_mul_of_nonneg_right ?_ (k_mod_nonneg f hδ.le))
  linarith [Nat.ceil_lt_add_one (div_nonneg (dist_nonneg (x:=x) (y:=y)) hδ.le)]

theorem k_first_moment_CS (L : PosOp I) (x : I) :
    L (kDistance x) x ≤ Real.sqrt (L 1 x*kMoment L x) := by
  let a := L 1 x
  let b := L (kDistance x) x
  let c := kMoment L x
  have ha : 0≤a := k_mass_nonneg L x
  have hc : 0≤c := k_moment_nonneg L x
  have hq (r : ℝ) : 0≤a*(r*r)+(-2*b)*r+c := by
    let g : C(I,ℝ) := (kDistance x-r • (1:C(I,ℝ)))^2
    have hg : 0≤g := ContinuousMap.le_def.mpr fun t => by change 0≤(dist t x-r*1)^2; exact sq_nonneg _
    have he : g = kSquared x - (2*r) • kDistance x + r^2 • (1:C(I,ℝ)) := by
      ext t
      change (dist t x-r*1)^2 = dist t x^2-(2*r)*dist t x+r^2*1
      ring
    have h := ContinuousMap.le_def.mp (L.map_nonneg hg) x
    change 0≤L g x at h
    rw [he,map_add,map_sub,map_smul,map_smul] at h
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul] at h
    change 0≤c-2*r*b+r^2*a at h
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hs := Real.sq_sqrt (mul_nonneg ha hc)
  change b≤Real.sqrt (a*c)
  by_contra! hf
  have hpos := Real.sqrt_nonneg (a*c)
  nlinarith

/-- Math Workspace anchor: h-2079b80bfe939127
实际单位区间连续函数模、任意正算子、任意 δ>0 的精确中心二次矩误差；保持常数下的 2ω(f,√D) 及 D=0 为恒等算子。 -/
theorem k_quantitative (L : PosOp I) (f : C(I,ℝ)) {δ : ℝ} (hδ : 0<δ) (x : I) :
    |L f x-f x| ≤ |L 1 x-1| * |f x| +
      kModulus f δ*(L 1 x+Real.sqrt (L 1 x*kMoment L x)/δ) := by
  let w := kModulus f δ
  have hw : 0≤w := k_mod_nonneg f hδ.le
  have hd : kAbs (f-f x • (1:C(I,ℝ))) ≤ w • (1:C(I,ℝ))+(w/δ) • kDistance x := by
    apply ContinuousMap.le_def.mpr
    intro t
    change |f t-f x*1|≤w*1+(w/δ)*dist t x
    have h := k_mod_subdivision f hδ t x
    calc
      _ = |f t-f x| := by rw [mul_one]
      _ ≤ _ := h
      _ = _ := by dsimp [w];ring
  have hm := ContinuousMap.le_def.mp (L.toOrderHom.monotone hd) x
  change L (kAbs (f-f x • (1:C(I,ℝ)))) x ≤ L (w • (1:C(I,ℝ))+(w/δ) • kDistance x) x at hm
  rw [map_add,map_smul,map_smul] at hm
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul] at hm
  have hcs := mul_le_mul_of_nonneg_left (k_first_moment_CS L x) (div_nonneg hw hδ.le)
  have h := k_eval_error L f x
  change _ ≤ _ + w*(L 1 x+Real.sqrt (L 1 x*kMoment L x)/δ)
  linarith [show w/δ*Real.sqrt (L 1 x*kMoment L x)=w*(Real.sqrt (L 1 x*kMoment L x)/δ) by ring]

theorem k_quantitative_preserving (L : PosOp I) (h1 : L 1=1) (f : C(I,ℝ)) {D : ℝ}
    (hD : 0<D) (hbound : ∀ x, kMoment L x≤D) :
    kError L f≤2*kModulus f (Real.sqrt D) := by
  have hh := Real.sqrt_pos.2 hD
  unfold kError
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (k_mod_nonneg f hh.le))).mpr
  intro x
  have h := k_quantitative L f hh x
  rw [h1] at h
  simp only [ContinuousMap.one_apply,sub_self,abs_zero,zero_mul,zero_add,one_mul] at h
  have hb : Real.sqrt (kMoment L x)/Real.sqrt D≤1 := (div_le_one hh).mpr (Real.sqrt_le_sqrt (hbound x))
  have hx := mul_le_mul_of_nonneg_left (show 1+Real.sqrt (kMoment L x)/Real.sqrt D≤2 by linarith) (k_mod_nonneg f hh.le)
  have hres : |L f x-f x| ≤ 2*kModulus f (Real.sqrt D) := h.trans (by linarith)
  simpa [Real.norm_eq_abs] using hres

theorem k_zero_moment_identity (L : PosOp I) (h1 : L 1=1) (hD : ∀ x, kMoment L x = 0) :
    ∀ f, L f=f := by
  intro f
  ext x
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := k_uniform_envelope f hε
  have h := k_envelope L f x ε (2*‖f‖/δ^2) (he x)
  simpa [h1,hD x] using h

end Modulus


section Bernstein

def kBernstein (n : ℕ) : PosOp I where
  toFun := bernsteinApproximation n
  map_add' f g := by ext x; simp [bernsteinApproximation.apply,mul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    ext x
    simp only [bernsteinApproximation.apply,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  monotone' f g h := by
    apply ContinuousMap.le_def.mpr
    intro x
    simp only [bernsteinApproximation.apply, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) bernstein_nonneg

theorem k_bernstein_eval (n : ℕ) (f : C(I,ℝ)) (x : I) :
    kBernstein n f x = ∑ i : Fin (n+1), bernstein n i x * f (bernstein.z i) :=
  bernsteinApproximation.apply n f x

theorem k_bernstein_one (n : ℕ) : kBernstein n 1 = 1 := by
  ext x
  simp [k_bernstein_eval]

theorem k_bernstein_moment (n : ℕ) (hn : n≠0) (x : I) :
    kMoment (kBernstein n) x=(x:ℝ)*(1-(x:ℝ))/n := by
  rw [kMoment,k_bernstein_eval]
  convert bernstein.variance hn x using 1
  apply Finset.sum_congr rfl
  intro i _
  change bernstein n i x * |(bernstein.z i:ℝ)-(x:ℝ)|^2 = _
  rw [sq_abs]
  ring

theorem k_bernstein_first (n : ℕ) (hn : n≠0) : kBernstein n kId = kId := by
  ext x
  rw [k_bernstein_eval]
  have h := congrArg (Polynomial.aeval (x : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
  have h' : (∑ k : Fin (n + 1), (k : ℝ) * bernstein n k x) = (n : ℝ) * x := by
    simpa only [map_sum,map_nsmul,nsmul_eq_mul,Finset.sum_range,bernstein,
      Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,
      Polynomial.coe_aeval_eq_eval,Polynomial.eval_mul,Polynomial.eval_natCast,Polynomial.eval_X] using h
  change (∑ k : Fin (n+1), bernstein n k x * ((k:ℝ)/n)) = (x:ℝ)
  simp_rw [← mul_div_assoc,mul_comm (bernstein n _ x) (_:ℝ)]
  rw [← Finset.sum_div,h']
  field_simp

theorem k_bernstein_second (n : ℕ) (hn : n≠0) (x : I) :
    kBernstein n kSq x=(x:ℝ)^2+(x:ℝ)*(1-(x:ℝ))/n := by
  have h := k_bernstein_moment n hn x
  rw [k_interval_moment_expansion,k_bernstein_one,k_bernstein_first n hn] at h
  change kBernstein n kSq x-2*(x:ℝ)*(x:ℝ)+(x:ℝ)^2*1 = _ at h
  linarith

/-- Math Workspace anchor: h-d55ae5d649f26b4c
真实 Bernstein 正算子及其归一二项概率表示、三个测试的精确值、中心矩 x(1−x)/n，任意 n>0 的模界及由 Korovkin 判据所得一致收敛。 -/
theorem k_bernstein_modulus (n : ℕ) (hn : n≠0) (f : C(I,ℝ)) :
    kError (kBernstein n) f≤2*kModulus f (1/(2*Real.sqrt n)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hD : 0<(1:ℝ)/(4*n) := by positivity
  have he : Real.sqrt (1/(4*(n:ℝ)))=1/(2*Real.sqrt n) := by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_mul (by norm_num),Real.sqrt_one,show Real.sqrt 4=2 by norm_num]
  rw [← he]
  apply k_quantitative_preserving (kBernstein n) (k_bernstein_one n) f hD
  intro x
  rw [k_bernstein_moment n hn]
  have h := x.property.1
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((x:ℝ)-1/2)]) hnR.le

theorem k_bernstein_convergence (f : C(I,ℝ)) : Tendsto (fun n=> kError (kBernstein n) f) atTop (𝓝 0) := by
  exact (tendsto_iff_norm_sub_tendsto_zero.mp (bernsteinApproximation_uniform f))

/-- Math Workspace anchor: h-aa80059c2fbe9d22
任意真实单位区间 Hölder 函数、A≥0、0<β≤1、n>0，Bernstein 误差不超过 A(4n)^{−β/2}。 -/
theorem k_bernstein_holder (n : ℕ) (hn : n≠0) (f : C(I,ℝ)) (A β : ℝ)
    (hA : 0≤A) (hβ : 0<β) (hβ1 : β≤1) (hf : ∀ t x : I, |f t-f x| ≤ A*(dist t x)^β) :
    kError (kBernstein n) f≤A*(4*(n:ℝ))^(-β/2) := by
  let w := fun k : Fin (n+1) => bernstein n k
  let p := fun (x : I) (k : Fin (n+1)) => dist (bernstein.z k) x ^ 2
  have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (ContinuousMap.norm_le _ (mul_nonneg hA (Real.rpow_nonneg (by positivity) _))).mpr
  intro x
  change |kBernstein n f x-f x| ≤ _
  have hj := (Real.concaveOn_rpow (p:=β/2) (by linarith) (by linarith)).le_map_sum
    (t:=Finset.univ) (w:=fun k=>w k x) (p:=p x)
    (fun i _ => bernstein_nonneg) (bernstein.probability n x) (fun i _ => show 0≤p x i from sq_nonneg _)
  simp only [smul_eq_mul] at hj
  have he : (∑ i, w i x * p x i) = kMoment (kBernstein n) x := by rw [kMoment,k_bernstein_eval];rfl
  have hdiff : kBernstein n f x-f x = ∑ i, w i x*(f (bernstein.z i)-f x) := by
    rw [k_bernstein_eval, Finset.sum_congr rfl (fun i _ => mul_sub (w i x) _ _),
      Finset.sum_sub_distrib,← Finset.sum_mul]
    change _ = _ - (∑ i : Fin (n+1), bernstein n i x)*f x
    rw [bernstein.probability,one_mul]
  rw [hdiff]
  have h2 : ∑ i : Fin (n+1), |w i x*(f (bernstein.z i)-f x)|≤A*∑ i, w i x*(p x i)^(β/2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (show 0≤w i x from bernstein_nonneg)]
    have hb := mul_le_mul_of_nonneg_left (hf (bernstein.z i) x) (show 0≤w i x from bernstein_nonneg)
    have hpow : (p x i)^(β/2) = dist (bernstein.z i) x ^ β := by
      dsimp [p]
      rw [← Real.rpow_natCast,← Real.rpow_mul dist_nonneg]
      congr 1
      push_cast
      ring
    rw [hpow]
    linarith [show w i x*(A*dist (bernstein.z i) x ^ β)=A*(w i x*dist (bernstein.z i) x ^ β) by ring]
  have h3 := mul_le_mul_of_nonneg_left hj hA
  rw [he,k_bernstein_moment n hn] at h3
  have hm : (x:ℝ)*(1-(x:ℝ))/n≤1/(4*(n:ℝ)) := by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((x:ℝ)-1/2)]) hnR.le
  have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (show 0≤(x:ℝ)*(1-(x:ℝ))/n by
    exact div_nonneg (mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)) hnR.le)
    hm (show 0≤β/2 by linarith)) hA
  have hp : (1/(4*(n:ℝ)))^(β/2)=(4*(n:ℝ))^(-β/2) := by
    rw [one_div,Real.inv_rpow (by positivity),show -β/2=-(β/2) by ring,Real.rpow_neg (by positivity)]
  rw [← hp]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (h2.trans (h3.trans h4))

end Bernstein

/-- Math Workspace anchor: h-b373a318fa50cca1
常数保持正算子、中心矩一致上界 1/100、Lipschitz 常数五：一般界为 1，直接 Cauchy–Schwarz 界为 1/2。 -/
theorem k_ex_lipschitz (L : PosOp I) (h1 : L 1=1) (hD : ∀ x,kMoment L x≤1/100)
    (f : C(I,ℝ)) (hf : ∀ t x : I, |f t-f x|≤5*dist t x) :
    kError L f≤1 ∧ kError L f≤1/2 := by
  have hw : kModulus f (1/10)≤1/2 := by
    apply csSup_le
    · refine ⟨0,⟨(0,0),?_,by simp⟩⟩
      simp
    · rintro _ ⟨⟨t,x⟩,h,rfl⟩
      have hd := hf t x
      change dist t x≤1/10 at h
      linarith
  have hgen := k_quantitative_preserving L h1 f (D:=1/100) (by norm_num) hD
  have hs : Real.sqrt (1/100:ℝ)=1/10 := by norm_num [Real.sqrt_div]
  rw [hs] at hgen
  refine ⟨by linarith,?_⟩
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro x
  have h := k_eval_error L f x
  have he : kAbs (f-f x • (1:C(I,ℝ))) ≤ (5:ℝ) • kDistance x := by
    apply ContinuousMap.le_def.mpr
    intro t
    simpa [kAbs,kDistance] using hf t x
  have hm := ContinuousMap.le_def.mp (L.toOrderHom.monotone he) x
  change L (kAbs (f-f x • (1:C(I,ℝ)))) x ≤ L ((5:ℝ) • kDistance x) x at hm
  rw [map_smul] at hm
  change _≤5*L (kDistance x) x at hm
  have hc := k_first_moment_CS L x
  rw [h1] at hc h
  simp only [ContinuousMap.one_apply,one_mul,sub_self,abs_zero,zero_mul,add_zero] at hc h
  have hb := Real.sqrt_le_sqrt (hD x)
  rw [hs] at hb
  change |L f x-f x|≤1/2
  linarith

/-- Math Workspace anchor: h-06c281021691e430
实际一列正算子三个测试误差分别至多 1/n²、2/n、3/n；中心矩一致上界 7/n+1/n²，且每个连续函数一致逼近。 -/
theorem k_ex_tests_rate (L : ℕ → PosOp I)
    (h : ∀ n, 0<n → kError (L n) 1≤1/(n:ℝ)^2 ∧ kError (L n) kId≤2/(n:ℝ) ∧
      kError (L n) kSq≤3/(n:ℝ)) :
    (∀ n, 0<n → ∀ x, 0≤kMoment (L n) x ∧ kMoment (L n) x≤7/(n:ℝ)+1/(n:ℝ)^2) ∧
    ∀ f : C(I,ℝ), Tendsto (fun n=>kError (L n) f) atTop (𝓝 0) := by
  refine ⟨?_,?_⟩
  · intro n hn x
    refine ⟨k_moment_nonneg _ _,?_⟩
    obtain ⟨h0,h1,h2⟩ := h n hn
    have hb := k_interval_moment_bound (L n) x
    calc
      _ ≤ _ := hb
      _ ≤ 3/(n:ℝ)+2*(2/(n:ℝ))+1/(n:ℝ)^2 := by linarith
      _ = _ := by ring
  · apply (k_interval_korovkin L).mp
    have hp : Tendsto (fun n:ℕ=>(1:ℝ)/n^2) atTop (𝓝 0) := by
      have hh := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
      simpa only [div_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0)] using hh.pow 2
    have hpos : ∀ᶠ n : ℕ in atTop, 0<n := eventually_gt_atTop 0
    refine ⟨?_,?_,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
        (Eventually.of_forall fun _ => norm_nonneg _) (hpos.mono fun n hn => (h n hn).1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
        (Eventually.of_forall fun _ => norm_nonneg _) (hpos.mono fun n hn => (h n hn).2.1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
        (Eventually.of_forall fun _ => norm_nonneg _) (hpos.mono fun n hn => (h n hn).2.2)


def kCircle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
instance kCircleCompact : CompactSpace kCircle := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

def kCircleParam (θ : ℝ) : kCircle :=
  ⟨WithLp.toLp 2 ![Real.cos θ,Real.sin θ],by
    rw [kCircle,Metric.mem_sphere,dist_zero_right]
    have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ![Real.cos θ,Real.sin θ] : EuclideanSpace ℝ (Fin 2))
    rw [Fin.sum_univ_two] at h
    change ‖(WithLp.toLp 2 ![Real.cos θ,Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖^2 =
      Real.cos θ ^ 2 + Real.sin θ ^ 2 at h
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ,Real.sin θ] : EuclideanSpace ℝ (Fin 2)),Real.sin_sq_add_cos_sq θ]⟩

instance kCircleNonempty : Nonempty kCircle := ⟨kCircleParam 0⟩

theorem k_circle_cos (θ : ℝ) : kCoord kCircle 0 (kCircleParam θ)=Real.cos θ := rfl
theorem k_circle_sin (θ : ℝ) : kCoord kCircle 1 (kCircleParam θ)=Real.sin θ := rfl

theorem k_circle_param_surjective : Function.Surjective kCircleParam := by
  intro x
  let z : ℂ := ⟨x.val.ofLp 0,x.val.ofLp 1⟩
  have hnorm : ‖x.val‖=1 := by have hx : dist x.val 0=1 := x.property; rw [dist_zero_right] at hx; exact hx
  have h : (x.val.ofLp 0)^2+(x.val.ofLp 1)^2=1 := by
    have h := EuclideanSpace.real_norm_sq_eq x.val
    rw [hnorm,Fin.sum_univ_two] at h
    linarith
  have hz : ‖z‖=1 := by
    have hs := Complex.sq_norm z
    rw [Complex.normSq_apply] at hs
    change ‖z‖^2= (x.val.ofLp 0)*(x.val.ofLp 0)+(x.val.ofLp 1)*(x.val.ofLp 1) at hs
    nlinarith [norm_nonneg z]
  have hcos := Complex.norm_mul_cos_arg z
  have hsin := Complex.norm_mul_sin_arg z
  rw [hz,one_mul] at hcos hsin
  refine ⟨z.arg,Subtype.ext ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hcos
  · exact hsin

theorem k_circle_korovkin (L : ℕ → PosOp kCircle)
    (h0 : Tendsto (fun n=>kError (L n) 1) atTop (𝓝 0))
    (hc : Tendsto (fun n=>kError (L n) (kCoord kCircle 0)) atTop (𝓝 0))
    (hs : Tendsto (fun n=>kError (L n) (kCoord kCircle 1)) atTop (𝓝 0)) :
    kNormSq kCircle=1 ∧ ∀ f : C(kCircle,ℝ), Tendsto (fun n=> kError (L n) f) atTop (𝓝 0) := by
  apply k_unit_sphere_korovkin kCircle (fun x=>by have hx : dist x.val 0=1 := x.property; rw [dist_zero_right] at hx; exact hx) L h0
  intro i
  fin_cases i
  · exact hc
  · exact hs


theorem k_zero_moment_dirac (L : PosOp I) (h1 : L 1=1) (hD : ∀ x, kMoment L x=0) (x : I) :
    kMeasure L x=Measure.dirac x := by
  letI : (kMeasure L x).Regular := by unfold kMeasure; infer_instance
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_dirac]
  change (∫ t, f.toContinuousMap t ∂kMeasure L x) = f.toContinuousMap x
  rw [k_measure_integral,k_zero_moment_identity L h1 hD]

theorem k_endpoint_maximum :
    (∀ x : I, kMoment kEndLinear x≤1/4) ∧
      ∃ x : I, kMoment kEndLinear x=1/4 := by
  constructor
  · intro x
    rw [(k_endpoint_moment x).2.2.2]
    nlinarith [sq_nonneg ((x:ℝ)-1/2)]
  · let x : I := ⟨1/2,by constructor <;> norm_num⟩
    refine ⟨x,?_⟩
    rw [(k_endpoint_moment x).2.2.2]
    norm_num [x]

theorem k_fixed_nonconvergence (L : PosOp I) (f : C(I,ℝ)) (h : L f≠f) :
    ¬Tendsto (fun _ : ℕ => kError L f) atTop (𝓝 0) := by
  intro ht
  have he := tendsto_nhds_unique tendsto_const_nhds ht
  unfold kError at he
  exact h (sub_eq_zero.mp (norm_eq_zero.mp he))

theorem k_three_fixed_failures :
    (¬Tendsto (fun _ : ℕ=>kError kEndLinear kSq) atTop (𝓝 0)) ∧
    (¬Tendsto (fun _ : ℕ=>kError kEndSquare kId) atTop (𝓝 0)) ∧
    (¬Tendsto (fun _ : ℕ=>kError kAddOrigin 1) atTop (𝓝 0)) :=
  ⟨k_fixed_nonconvergence _ _ k_tests_necessary_examples.2.2.1,
    k_fixed_nonconvergence _ _ k_tests_necessary_examples.2.2.2.2.2.1,
    k_fixed_nonconvergence _ _ k_tests_necessary_examples.2.2.2.2.2.2.2.2⟩


def kCircleToComplex (x : kCircle) : Circle :=
  ⟨⟨x.val.ofLp 0,x.val.ofLp 1⟩,by
    have hx : dist x.val 0=1 := x.property
    rw [dist_zero_right] at hx
    have h := EuclideanSpace.real_norm_sq_eq x.val
    rw [hx,Fin.sum_univ_two] at h
    let z : ℂ := ⟨x.val.ofLp 0,x.val.ofLp 1⟩
    have hz := Complex.sq_norm z
    rw [Complex.normSq_apply] at hz
    change ‖z‖^2=(x.val.ofLp 0)*(x.val.ofLp 0)+(x.val.ofLp 1)*(x.val.ofLp 1) at hz
    change z∈Metric.sphere 0 1
    rw [Metric.mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg z]⟩

theorem k_circle_complex_injective : Function.Injective kCircleToComplex := by
  intro x y h
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have hc := congrArg (fun z:Circle => (z:ℂ)) h
  fin_cases i
  · exact congrArg Complex.re hc
  · exact congrArg Complex.im hc

theorem k_circle_complex_param (θ : ℝ) : kCircleToComplex (kCircleParam θ) = Circle.exp θ := by
  apply Subtype.ext
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp [kCircleToComplex,kCircleParam,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem k_circle_complex_surjective : Function.Surjective kCircleToComplex := by
  intro z
  exact ⟨kCircleParam (Complex.arg z), (k_circle_complex_param _).trans (Circle.exp_arg z)⟩

def kCircleHomeo : kCircle ≃ₜ Circle := by
  let e := Equiv.ofBijective kCircleToComplex ⟨k_circle_complex_injective,k_circle_complex_surjective⟩
  apply Continuous.homeoOfEquivCompactToT2 (f:=e)
  change Continuous kCircleToComplex
  apply Continuous.subtype_mk
  change Continuous (fun x:kCircle => Complex.mk (x.val.ofLp 0) (x.val.ofLp 1))
  exact Complex.equivRealProdCLM.symm.continuous.comp ((kCoord kCircle 0).continuous.prodMk (kCoord kCircle 1).continuous)

theorem k_circle_periodic_descends (f : ℝ→ℝ) (hc : Continuous f)
    (hp : Function.Periodic f (2*Real.pi)) :
    ∃ g : C(kCircle,ℝ), ∀ t : ℝ, g (kCircleParam t)=f t := by
  let h := AddCircle.homeomorphCircle'
  let g : C(AddCircle (2*Real.pi),ℝ) := ⟨hp.lift,by
    apply continuous_coinduced_dom.mpr
    simpa only [Function.comp_def,Function.Periodic.lift_coe] using hc⟩
  let q : C(kCircle,ℝ) := g.comp ⟨fun x=>h.symm (kCircleHomeo x),h.symm.continuous.comp kCircleHomeo.continuous⟩
  refine ⟨q,fun t => ?_⟩
  change g (h.symm (kCircleToComplex (kCircleParam t)))=f t
  rw [k_circle_complex_param,← AddCircle.homeomorphCircle'_apply_mk,h.symm_apply_apply]
  exact hp.lift_coe t

theorem k_circle_uniform_pullback (L : ℕ → PosOp kCircle) (f : C(kCircle,ℝ))
    (h : Tendsto (fun n=>kError (L n) f) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
      |L n f (kCircleParam t)-f (kCircleParam t)|<ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨N,fun n hn t=> ?_⟩
  have he := hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤kError (L n) f from norm_nonneg _)] at he
  exact (show |L n f (kCircleParam t)-f (kCircleParam t)|≤kError (L n) f by
    simpa [kError,Real.norm_eq_abs] using (L n f-f).norm_coe_le_norm (kCircleParam t)).trans_lt he


/-- Math Workspace anchor: h-d08a006bc6efd375
实际单位圆周及任意实连续 2π 周期函数的三个测试，平方模恒等于1，参数化真实 cos、sin，所有函数一致趋向恒等。 -/
theorem k_periodic_korovkin (L : ℕ → PosOp kCircle)
    (h0 : Tendsto (fun n=>kError (L n) 1) atTop (𝓝 0))
    (hc : Tendsto (fun n=>kError (L n) (kCoord kCircle 0)) atTop (𝓝 0))
    (hs : Tendsto (fun n=>kError (L n) (kCoord kCircle 1)) atTop (𝓝 0))
    (f : ℝ→ℝ) (hf : Continuous f) (hp : Function.Periodic f (2*Real.pi)) :
    ∃ g : C(kCircle,ℝ), (∀ t : ℝ, g (kCircleParam t)=f t) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, |L n g (kCircleParam t)-f t|<ε := by
  obtain ⟨g,hg⟩ := k_circle_periodic_descends f hf hp
  refine ⟨g,hg,fun ε hε=>?_⟩
  obtain ⟨N,hN⟩ := k_circle_uniform_pullback L g ((k_circle_korovkin L h0 hc hs).2 g) ε hε
  refine ⟨N,fun n hn t=>?_⟩
  rw [← hg t]
  exact hN n hn t

theorem k_measure_ennreal_mass (L : PosOp I) (x : I) :
    kMeasure L x univ=ENNReal.ofReal (L 1 x) := by
  rw [← k_measure_mass L x,Measure.real]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

def kIntervalMomentMap (L : PosOp I) : C(I,ℝ) :=
  L kSq - (2:ℝ) • (kId*L kId) + kSq * L 1

theorem k_interval_moment_map_eval (L : PosOp I) (x : I) :
    kIntervalMomentMap L x=kMoment L x := by
  rw [k_interval_moment_expansion]
  change L kSq x-2*((x:ℝ)*L kId x)+(x:ℝ)^2*L 1 x=_
  ring

theorem k_interval_sup_norm (L : PosOp I) :
    ‖kIntervalMomentMap L‖ = ⨆ x : I, kMoment L x := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  congr 1
  funext x
  rw [k_interval_moment_map_eval,Real.norm_eq_abs,abs_of_nonneg (k_moment_nonneg L x)]

/-- Math Workspace anchor: h-a4ac5f2d95f9476d
端点线性插值三个测试分别为 1,x,x，中心矩恰为 x(1−x)，实际中心矩上确界和二次函数一致误差都是 1/4，常值序列不收敛。 -/
theorem k_endpoint_sup_exact : ‖kIntervalMomentMap kEndLinear‖ = 1/4 := by
  obtain ⟨x,hx⟩ := k_endpoint_maximum.2
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro y
    rw [k_interval_moment_map_eval,Real.norm_eq_abs,abs_of_nonneg (k_moment_nonneg _ _)]
    exact k_endpoint_maximum.1 y
  · have h := (kIntervalMomentMap kEndLinear).norm_coe_le_norm x
    rw [k_interval_moment_map_eval,hx] at h
    norm_num [Real.norm_eq_abs] at h
    exact h

section Probability
-- The actual finite binomial law on the success-count sample space Fin (n+1).
def kBinomialPMF (n : ℕ) (x : I) : PMF (Fin (n+1)) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (bernstein n k x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => bernstein_nonneg),bernstein.probability,ENNReal.ofReal_one])

theorem k_binomial_pmf (n : ℕ) (x : I) (k : Fin (n+1)) :
    ((kBinomialPMF n x) k).toReal=bernstein n k x := by
  change (ENNReal.ofReal (bernstein n k x)).toReal=_
  exact ENNReal.toReal_ofReal bernstein_nonneg

local instance (n : ℕ) : MeasurableSpace (Fin (n+1)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin (n+1)) := ⟨fun _ => trivial⟩

theorem k_bernstein_expectation (n : ℕ) (x : I) (f : C(I,ℝ)) :
    ∫ k : Fin (n+1), f (bernstein.z k) ∂(kBinomialPMF n x).toMeasure = kBernstein n f x := by
  rw [PMF.integral_eq_sum,k_bernstein_eval]
  simp only [smul_eq_mul,k_binomial_pmf]
end Probability


theorem k_bernstein_via_tests (f : C(I,ℝ)) :
    Tendsto (fun n=>kError (kBernstein n) f) atTop (𝓝 0) := by
  apply (k_interval_korovkin kBernstein).mp
  have he : ∀ᶠ n : ℕ in atTop, 0<n := eventually_gt_atTop 0
  refine ⟨?_,?_,?_⟩
  · simp [kError,k_bernstein_one]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun n => norm_nonneg _)
    filter_upwards [he] with n hn
    simp [k_bernstein_first n (Nat.ne_of_gt hn)]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (1/4:ℝ))
      (Eventually.of_forall fun n => norm_nonneg _)
    filter_upwards [he] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [ContinuousMap.sub_apply,k_bernstein_second n (Nat.ne_of_gt hn) x]
    change ‖(x:ℝ)^2+(x:ℝ)*(1-(x:ℝ))/n-(x:ℝ)^2‖≤_
    rw [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)) hnR.le)]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((x:ℝ)-1/2)]) hnR.le


def kEuclideanMomentMap {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (L : PosOp K) : C(K,ℝ) :=
  L (kNormSq K) - (2:ℝ) • (∑ i : Fin d,kCoord K i * L (kCoord K i)) + kNormSq K * L 1

theorem k_euclidean_moment_map_eval {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (L : PosOp K) (x : K) :
    kEuclideanMomentMap K L x=kMoment L x := by
  rw [k_euclidean_moment_expansion]
  simp [kEuclideanMomentMap,ContinuousMap.coe_sum,Finset.sum_apply]

theorem k_general_uniform_bound {X : Type*} [MetricSpace X] [CompactSpace X] (L : PosOp X)
    (f D : C(X,ℝ)) (hD : ∀ x,D x=kMoment L x) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, kError L f ≤ ε*‖L 1‖+2*‖f‖*‖D‖/δ^2+‖f‖*kError L 1 := by
  obtain ⟨δ,hδ,hd⟩ := k_uniform_envelope f hε
  refine ⟨δ,hδ,?_⟩
  unfold kError
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change |L f x-f x|≤_
  have h := k_envelope L f x ε (2*‖f‖/δ^2) (hd x)
  have h0 : L 1 x≤‖L 1‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (L 1).norm_coe_le_norm x)
  have h1 : kMoment L x≤‖D‖ := by rw [← hD x]; exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using D.norm_coe_le_norm x)
  have h2 : |L 1 x-1|≤‖L 1-1‖ := by simpa [Real.norm_eq_abs] using (L 1-1).norm_coe_le_norm x
  have h3 : |f x|≤‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have h4 := mul_le_mul_of_nonneg_left h0 hε.le
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0≤2*‖f‖/δ^2 by positivity)
  have h6 := mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
  calc
    _ ≤ _ := h
    _ ≤ ε*‖L 1‖+2*‖f‖/δ^2*‖D‖+‖L 1-1‖*‖f‖ := by linarith
    _ = _ := by ring

end MathLibrary.ApproximationTheory.Korovkin
