import MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFive
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFour
open Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
def lCBCPhase (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (2*Real.pi*(k:ℝ)*x)*Complex.I)

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
def lCBCKernelTerm (s γ : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.ofReal (lWeightedInvFactor s γ k)*lCBCPhase k x

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
def lCBCKernelC (s γ x : ℝ) : ℂ := ∑' k : ℤ,lCBCKernelTerm s γ k x

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
def lCBCKernelCos (s γ x : ℝ) : ℝ :=
  1+2*γ*(∑' n : ℕ,((n:ℝ)+1)^(-(2*s))*Real.cos (2*Real.pi*((n:ℝ)+1)*x))

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_phase_norm (k : ℤ) (x : ℝ) : ‖lCBCPhase k x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_phase_periodic (k : ℤ) : Function.Periodic (lCBCPhase k) 1 := by
  intro x
  unfold lCBCPhase
  have h : Complex.ofReal (2*Real.pi*(k:ℝ)*(x+1))*Complex.I=
      Complex.ofReal (2*Real.pi*(k:ℝ)*x)*Complex.I+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast
    ring
  rw [h,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_term_zero (s γ x : ℝ) : lCBCKernelTerm s γ 0 x=1 := by
  simp [lCBCKernelTerm,lCBCPhase,l_weighted_inv_zero]

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_term_norm (s : ℝ) {γ : ℝ} (hg : 0<γ) (k : ℤ) (x : ℝ) :
    ‖lCBCKernelTerm s γ k x‖=lWeightedInvFactor s γ k := by
  unfold lCBCKernelTerm
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (l_weighted_inv_pos s hg k).le,l_cbc_phase_norm,mul_one]

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_absolute {s γ : ℝ} (hs : 1/2<s) (hg : 0<γ) (x : ℝ) :
    Summable (fun k : ℤ=>‖lCBCKernelTerm s γ k x‖) ∧ Summable (fun k : ℤ=>lCBCKernelTerm s γ k x) := by
  have h := (l_weighted_inv_factor_sum hs γ).1
  exact ⟨h.congr (fun k=>(l_cbc_kernel_term_norm s hg k x).symm),h.of_norm_bounded (fun k=>(l_cbc_kernel_term_norm s hg k x).le)⟩

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_uniform {s γ : ℝ} (hs : 1/2<s) (hg : 0<γ) :
    TendstoUniformly (fun t : Finset ℤ=>fun x : ℝ=>∑ k∈t,lCBCKernelTerm s γ k x)
      (fun x : ℝ=>lCBCKernelC s γ x) atTop :=
  tendstoUniformly_tsum (l_weighted_inv_factor_sum hs γ).1 (fun k x=>(l_cbc_kernel_term_norm s hg k x).le)

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernelC_periodic (s γ : ℝ) : Function.Periodic (lCBCKernelC s γ) 1 := by
  intro x
  unfold lCBCKernelC
  apply tsum_congr
  intro k
  exact congrArg (fun z : ℂ=>Complex.ofReal (lWeightedInvFactor s γ k)*z) (l_cbc_phase_periodic k x)

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_cos_absolute {s : ℝ} (hs : 1/2<s) (x : ℝ) :
    Summable (fun n : ℕ=>‖((n:ℝ)+1)^(-(2*s))*Real.cos (2*Real.pi*((n:ℝ)+1)*x)‖) := by
  have h := (l_cbc_ex4_shifted_zeta (2*s) (by linarith)).1
  apply h.of_nonneg_of_le
  · intro n; exact norm_nonneg _
  · intro n
    have h0 : 0≤((n:ℝ)+1)^(-(2*s)) := Real.rpow_nonneg (by positivity) _
    rw [norm_mul,Real.norm_of_nonneg h0,Real.norm_eq_abs]
    exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_pair (s γ x : ℝ) {k : ℤ} (hk : 0<k) :
    lCBCKernelTerm s γ k x+lCBCKernelTerm s γ (-k) x=
      Complex.ofReal (2*γ*((k:ℝ)^(-(2*s))*Real.cos (2*Real.pi*(k:ℝ)*x))) := by
  have hkR : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  unfold lCBCKernelTerm
  rw [l_weighted_inv_nonzero s γ hk.ne',l_weighted_inv_nonzero s γ (neg_ne_zero.mpr hk.ne')]
  simp only [Int.cast_neg,abs_neg,abs_of_nonneg hkR.le]
  unfold lCBCPhase
  rw [Int.cast_neg,show 2*Real.pi*(-(k:ℝ))*x= -(2*Real.pi*(k:ℝ)*x) by ring]
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast
  ring

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_cos_eq {s γ : ℝ} (hs : 1/2<s) (hg : 0<γ) (x : ℝ) :
    lCBCKernelC s γ x=Complex.ofReal (lCBCKernelCos s γ x) := by
  let f := fun k : ℤ=>lCBCKernelTerm s γ k x
  have hf : Summable f := (l_cbc_kernel_absolute hs hg x).2
  have hS := summable_int_iff_summable_nat_and_neg.mp hf
  have hpos : Summable (fun n : ℕ+=>f (n:ℕ)) :=
    (summable_pnat_iff_summable_nat (f:=fun n : ℕ=>f n)).2 hS.1
  have hneg : Summable (fun n : ℕ+=>f (-((n:ℕ):ℤ))) :=
    (summable_pnat_iff_summable_nat (f:=fun n : ℕ=>f (-(n:ℤ)))).2 hS.2
  let F := fun n : ℕ=>Complex.ofReal (2*γ*((n:ℝ)^(-(2*s))*Real.cos (2*Real.pi*(n:ℝ)*x)))
  have hpair (n : ℕ+) : f (n:ℕ)+f (-((n:ℕ):ℤ))=F n := by
    have hn : (0:ℤ)<((n:ℕ):ℤ) := by exact_mod_cast n.pos
    simpa only [f,F,Int.cast_natCast] using (l_cbc_kernel_pair s γ x hn)
  calc
    _ = f 0+(∑' n : ℕ+,f (n:ℕ))+(∑' n : ℕ+,f (-((n:ℕ):ℤ))) := tsum_int_eq_zero_add_tsum_pnat hf
    _ = f 0+(∑' n : ℕ+, (f (n:ℕ)+f (-((n:ℕ):ℤ)))) := by rw [add_assoc,hpos.tsum_add hneg]
    _ = (1:ℂ)+(∑' n : ℕ+,F n) := by
      rw [show f 0=1 from l_cbc_kernel_term_zero s γ x]
      exact congrArg (fun z : ℂ=>1+z) (tsum_congr hpair)
    _ = (1:ℂ)+(∑' n : ℕ,F (n+1)) := by rw [tsum_pnat_eq_tsum_succ (f:=F)]
    _ = (1:ℂ)+(∑' n : ℕ,Complex.ofReal (2*γ*(((n:ℝ)+1)^(-(2*s))*Real.cos (2*Real.pi*((n:ℝ)+1)*x)))) := by
      simp only [F,Nat.cast_add,Nat.cast_one]
    _ = Complex.ofReal (1+(∑' n : ℕ,2*γ*(((n:ℝ)+1)^(-(2*s))*Real.cos (2*Real.pi*((n:ℝ)+1)*x)))) := by
      rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_tsum]
    _ = _ := by unfold lCBCKernelCos; rw [tsum_mul_left]

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_real {s γ : ℝ} (hs : 1/2<s) (hg : 0<γ) (x : ℝ) :
    (lCBCKernelC s γ x).re=lCBCKernelCos s γ x ∧ (lCBCKernelC s γ x).im=0 := by
  rw [l_cbc_kernel_cos_eq hs hg x,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-f0295d7c521b76f5 -/
theorem l_cbc_kernel_cos_periodic {s γ : ℝ} (hs : 1/2<s) (hg : 0<γ) :
    Function.Periodic (lCBCKernelCos s γ) 1 := by
  intro x
  apply Complex.ofReal_injective
  rw [←l_cbc_kernel_cos_eq hs hg (x+1),←l_cbc_kernel_cos_eq hs hg x]
  exact l_cbc_kernelC_periodic s γ x

end
end MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
