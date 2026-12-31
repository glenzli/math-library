import MathLibrary.ComplexAnalysis.HolomorphicLocalInverse
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-e0e2a2317616830d -/
def expCounterexampleStrip : Set ℂ :=
  {w | -Real.pi/2<w.im ∧ w.im<5*Real.pi/2}

/-- Math Workspace anchor: h-e0e2a2317616830d -/
noncomputable def expCounterexampleMap (w : expCounterexampleStrip) : ({0}ᶜ : Set ℂ) :=
  ⟨exp (w:ℂ),exp_ne_zero _⟩

private theorem strip_open : IsOpen expCounterexampleStrip :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

private theorem twoPi_im : (2*(Real.pi:ℂ)*Complex.I).im=2*Real.pi := by
  simp [mul_im,mul_re]

private theorem halfPi_im : (((Real.pi:ℂ)/2)*Complex.I).im=Real.pi/2 := by
  rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,←ofReal_div]
  simp [mul_im]

private theorem strip_zero : (0:ℂ)∈expCounterexampleStrip := by
  change -Real.pi/2<0 ∧ 0<5*Real.pi/2
  constructor <;> linarith [Real.pi_pos]

private theorem strip_twoPi : 2*(Real.pi:ℂ)*Complex.I∈expCounterexampleStrip := by
  change -Real.pi/2<(2*(Real.pi:ℂ)*Complex.I).im ∧
    (2*(Real.pi:ℂ)*Complex.I).im<5*Real.pi/2
  rw [twoPi_im]
  constructor <;> linarith [Real.pi_pos]

private theorem strip_halfPi : (Real.pi:ℂ)/2*Complex.I∈expCounterexampleStrip := by
  change -Real.pi/2<((Real.pi:ℂ)/2*Complex.I).im ∧
    ((Real.pi:ℂ)/2*Complex.I).im<5*Real.pi/2
  rw [halfPi_im]
  constructor <;> linarith [Real.pi_pos]

/-- Math Workspace anchor: h-e0e2a2317616830d -/
theorem exp_strip_surjective : Function.Surjective expCounterexampleMap := by
  intro y
  have hn : (y:ℂ)≠0 := y.property
  have hlow := neg_pi_lt_log_im (y:ℂ)
  have hhigh := log_im_le_pi (y:ℂ)
  by_cases h : -Real.pi/2<(log y).im
  · refine ⟨⟨log y,h,by linarith [Real.pi_pos]⟩,Subtype.ext (exp_log hn)⟩
  · have hs : log (y:ℂ)+2*(Real.pi:ℂ)*Complex.I∈expCounterexampleStrip := by
      change -Real.pi/2<(log (y:ℂ)+2*(Real.pi:ℂ)*Complex.I).im ∧
        (log (y:ℂ)+2*(Real.pi:ℂ)*Complex.I).im<5*Real.pi/2
      rw [add_im,twoPi_im]
      constructor <;> linarith [Real.pi_pos,le_of_not_gt h]
    refine ⟨⟨_,hs⟩,?_⟩
    apply Subtype.ext
    change exp (log (y:ℂ)+2*(Real.pi:ℂ)*Complex.I)=y
    rw [exp_add,exp_log hn,exp_two_pi_mul_I,mul_one]

/-- Math Workspace anchor: h-e0e2a2317616830d -/
theorem exp_strip_holomorphic_local_inverse (a : expCounterexampleStrip) :
    ∃ U V : Set ℂ,∃ g : ℂ→ℂ,
      IsOpen U ∧ IsOpen V ∧ (a:ℂ)∈U ∧ exp (a:ℂ)∈V ∧
      U⊆expCounterexampleStrip ∧ V⊆({0}ᶜ : Set ℂ) ∧
      BijOn exp U V ∧ MapsTo g V U ∧ InvOn g exp U V ∧ DifferentiableOn ℂ g V := by
  have hd : deriv exp (a:ℂ)≠0 := by rw [Complex.deriv_exp]; exact exp_ne_zero _
  obtain ⟨U,V,g,hU,hV,ha,hfa,hsub,hbij,hmap,hinv,hg,_⟩ :=
    holomorphic_local_inverse_of_deriv_ne_zero strip_open a.property differentiable_exp.differentiableOn hd
  refine ⟨U,V,g,hU,hV,ha,hfa,hsub,?_,hbij,hmap,hinv,hg⟩
  intro y hy
  rw [←hinv.2 hy]
  exact exp_ne_zero _

private theorem int_period_im (k : ℤ) : ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)).im=
    (k:ℝ)*(2*Real.pi) := by simp [mul_im]

/-- Math Workspace anchor: h-e0e2a2317616830d -/
theorem exp_strip_fiber_one {w : ℂ} :
    w∈expCounterexampleStrip ∧ exp w=1 ↔ w=0 ∨ w=2*(Real.pi:ℂ)*Complex.I := by
  constructor
  · rintro ⟨hw,he⟩
    obtain ⟨k,hk⟩ := exp_eq_one_iff.mp he
    have hlo : -Real.pi/2<w.im := hw.1
    have hhi : w.im<5*Real.pi/2 := hw.2
    rw [hk,int_period_im] at hlo hhi
    have hkn : 0≤k := by
      by_contra! hn
      have hle : (k:ℝ)≤-1 := by exact_mod_cast (show k≤-1 by omega)
      have hh := mul_le_mul_of_nonneg_right hle (by positivity : 0≤2*Real.pi)
      linarith [Real.pi_pos]
    have hk1 : k≤1 := by
      by_contra! hn
      have hle : (2:ℝ)≤(k:ℝ) := by exact_mod_cast (show 2≤k by omega)
      have hh := mul_le_mul_of_nonneg_right hle (by positivity : 0≤2*Real.pi)
      linarith [Real.pi_pos]
    rcases (show k=0 ∨ k=1 by omega) with h|h
    · left; simp [hk,h]
    · right; simp [hk,h]
  · rintro (rfl|rfl)
    · exact ⟨strip_zero,exp_zero⟩
    · exact ⟨strip_twoPi,exp_two_pi_mul_I⟩

/-- Math Workspace anchor: h-e0e2a2317616830d -/
theorem exp_strip_fiber_I {w : ℂ} :
    w∈expCounterexampleStrip ∧ exp w=Complex.I ↔ w=(Real.pi:ℂ)/2*Complex.I := by
  constructor
  · rintro ⟨hw,he⟩
    have h := he.trans (exp_log I_ne_zero).symm
    obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp h
    rw [log_I] at hk
    have hlo : -Real.pi/2<w.im := hw.1
    have hhi : w.im<5*Real.pi/2 := hw.2
    rw [hk,add_im,halfPi_im,int_period_im] at hlo hhi
    have hkn : 0≤k := by
      by_contra! hn
      have hle : (k:ℝ)≤-1 := by exact_mod_cast (show k≤-1 by omega)
      have hh := mul_le_mul_of_nonneg_right hle (by positivity : 0≤2*Real.pi)
      linarith [Real.pi_pos]
    have hk1 : k<1 := by
      by_contra! hn
      have hle : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hn
      have hh := mul_le_mul_of_nonneg_right hle (by positivity : 0≤2*Real.pi)
      linarith [Real.pi_pos]
    have hzero : k=0 := by omega
    simpa [hzero] using hk
  · rintro rfl
    exact ⟨strip_halfPi,by rw [←log_I,exp_log I_ne_zero]⟩

/-- Math Workspace anchor: h-e0e2a2317616830d -/
theorem exp_strip_not_covering : ¬ IsCoveringMap expCounterexampleMap := by
  intro hc
  let γ : C(I,({0}ᶜ : Set ℂ)) := ⟨fun t=>⟨exp ((Real.pi:ℂ)/2*Complex.I*((t:ℝ):ℂ)),exp_ne_zero _⟩,by fun_prop⟩
  let a : expCounterexampleStrip := ⟨0,strip_zero⟩
  let b : expCounterexampleStrip := ⟨2*(Real.pi:ℂ)*Complex.I,strip_twoPi⟩
  have ha : γ 0=expCounterexampleMap a := by
    apply Subtype.ext
    simp [γ,a,expCounterexampleMap]
  have hb : γ 0=expCounterexampleMap b := by
    apply Subtype.ext
    simp [γ,b,expCounterexampleMap,exp_two_pi_mul_I]
  have hγ1 : (γ 1:ℂ)=Complex.I := by
    change exp ((Real.pi:ℂ)/2*Complex.I*((↑((1:I):ℝ)):ℂ))=Complex.I
    rw [show ((↑((1:I):ℝ)):ℂ)=1 by norm_num,mul_one,←log_I,exp_log I_ne_zero]
  obtain ⟨A,hA,hA0⟩ := hc.exists_path_lifts γ a ha
  obtain ⟨B,hB,hB0⟩ := hc.exists_path_lifts γ b hb
  have hA1 : (A 1:ℂ)=(Real.pi:ℂ)/2*Complex.I := by
    apply exp_strip_fiber_I.mp
    refine ⟨(A 1).property,?_⟩
    exact (congrArg Subtype.val (congrFun hA 1)).trans hγ1
  have hB1 : (B 1:ℂ)=(Real.pi:ℂ)/2*Complex.I := by
    apply exp_strip_fiber_I.mp
    refine ⟨(B 1).property,?_⟩
    exact (congrArg Subtype.val (congrFun hB 1)).trans hγ1
  have he := hc.eq_of_comp_eq A.continuous B.continuous (hA.trans hB.symm) 1
    (Subtype.ext (hA1.trans hB1.symm))
  have hstart := congrFun he 0
  rw [hA0,hB0] at hstart
  have hh := congrArg (fun z : expCounterexampleStrip=>(z:ℂ).im) hstart
  change (0:ℂ).im=(2*(Real.pi:ℂ)*Complex.I).im at hh
  rw [zero_im,twoPi_im] at hh
  linarith [Real.pi_pos]

end MathLibrary.ComplexAnalysis
