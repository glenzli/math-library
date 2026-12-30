import MathLibrary.ApproximationTheory.PeriodicTrapezoid
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open scoped BigOperators
noncomputable section

def xGrid (l:ℕ):Finset ℝ:=(Finset.range (2^l)).image (qGrid (2^l))
def xQ (l:ℕ)(g:ℝ→ℂ):ℂ:=((2^l:ℕ):ℂ)⁻¹*∑ j∈Finset.range (2^l),g (qGrid (2^l) j)
def xDelta : ℕ→(ℝ→ℂ)→ℂ
  | 0,g=>xQ 0 g
  | l+1,g=>xQ (l+1) g-xQ l g
def xMode (k:ℤ)(x:ℝ):ℂ:=pExp k (x:ℂ)
def xV (k:ℤ):ℕ:=padicValNat 2 k.natAbs

theorem x_grid_injective {N:ℕ}(hN:0<N):Function.Injective (qGrid N):=by
  intro j k h
  unfold qGrid at h
  have hNr:0<(N:ℝ):=Nat.cast_pos.mpr hN
  have hJ:2*Real.pi*(j:ℝ)=2*Real.pi*(k:ℝ):=by
    have H:=congrArg (fun z:ℝ=>z*(N:ℝ)) h
    simpa only [div_mul_cancel₀ _ hNr.ne'] using H
  exact_mod_cast (mul_left_cancel₀ Real.two_pi_pos.ne' hJ)

theorem x_grid_card (l:ℕ):(xGrid l).card=2^l:=by
  unfold xGrid
  rw [Finset.card_image_of_injective _ (x_grid_injective (by positivity)),Finset.card_range]

theorem x_grid_nested (l:ℕ):xGrid l⊆xGrid (l+1):=by
  intro x hx
  unfold xGrid at hx ⊢
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
  have hj':j<2^l:=Finset.mem_range.mp hj
  refine Finset.mem_image.mpr ⟨2*j,Finset.mem_range.mpr ?_,?_⟩
  · rw [pow_succ]
    omega
  · unfold qGrid
    rw [pow_succ]
    push_cast
    have hN:0<(2:ℝ)^l:=by positivity
    field_simp [hN.ne']

theorem x_grid_sum (l:ℕ)(g:ℝ→ℂ):
    xQ l g=((2^l:ℕ):ℂ)⁻¹*∑ x∈xGrid l,g x:=by
  unfold xQ xGrid
  rw [Finset.sum_image (fun _ _ _ _ h=>x_grid_injective (by positivity) h)]

theorem x_orth (l:ℕ)(k:ℤ):
    xQ l (xMode k)=if ((2^l:ℕ):ℤ)∣k then 1 else 0:=by
  exact q_orth (N:=2^l) (by positivity) k

theorem x_Q_zero (k:ℤ):xQ 0 (xMode k)=1:=by rw [x_orth];simp

theorem x_delta_zero (k:ℤ):xDelta 0 (xMode k)=1:=x_Q_zero k

theorem x_delta_succ (l:ℕ)(k:ℤ):
    xDelta (l+1) (xMode k)=
      (if ((2^(l+1):ℕ):ℤ)∣k then 1 else 0)-(if ((2^l:ℕ):ℤ)∣k then 1 else 0):=by
  rw [xDelta,x_orth,x_orth]

theorem x_delta_zero_frequency (l:ℕ):xDelta (l+1) (xMode 0)=0:=by
  rw [x_delta_succ];simp

theorem x_dvd_valuation {k:ℤ}(hk:k≠0)(l:ℕ):
    ((2^l:ℕ):ℤ)∣k ↔ l≤xV k:=by
  rw [Int.natCast_dvd,xV]
  exact Nat.pow_dvd_iff_le_padicValNat (by decide) (by simpa using hk)

theorem x_delta_unique {k:ℤ}(hk:k≠0)(l:ℕ):
    xDelta (l+1) (xMode k)=if l=xV k then -1 else 0:=by
  rw [x_delta_succ]
  simp_rw [x_dvd_valuation hk]
  rcases lt_trichotomy l (xV k) with h|h|h
  · rw [if_pos (by omega),if_pos h.le,if_neg h.ne]; ring
  · rw [if_neg (by omega),if_pos h.le,if_pos h]; ring
  · rw [if_neg (by omega),if_neg (by omega),if_neg h.ne']; ring

/-- Math Workspace anchor: h-ab43ca5ba634cbc3
真实嵌套 dyadic 均匀网格 G_l、样本平均 Q_l 与层差 Δ_l，逐层单位根精确响应；正层 k=0 响应零，非零整数频率仅 l=v2(|k|)+1 响应−1。 -/
theorem x_delta_positive {k:ℤ}(hk:k≠0){l:ℕ}(hl:0<l):
    xDelta l (xMode k)=if l=xV k+1 then -1 else 0:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [x_delta_unique hk]
  simp

/-- Math Workspace anchor: h-3f59ab5a20a04d9b
完整配对：真实嵌套梯形的单模式响应、零层及每个正层差值、非零频率的唯一响应−1；零频全正层为零。 -/
theorem x_ex1:
    (∀ l,xGrid l⊆xGrid (l+1)) ∧
    (∀ l k,xQ l (xMode k)=if ((2^l:ℕ):ℤ)∣k then 1 else 0) ∧
    (∀ k,xDelta 0 (xMode k)=1) ∧
    (∀ l k,xDelta (l+1) (xMode k)=
      (if ((2^(l+1):ℕ):ℤ)∣k then 1 else 0)-(if ((2^l:ℕ):ℤ)∣k then 1 else 0)) ∧
    (∀ l,xDelta (l+1) (xMode 0)=0) ∧
    (∀ k≠0,∀ l>0,xDelta l (xMode k)=if l=xV k+1 then -1 else 0):=
  ⟨x_grid_nested,x_orth,x_delta_zero,x_delta_succ,x_delta_zero_frequency,
    fun _ hk _ hl=>x_delta_positive hk hl⟩

end
end MathLibrary.ApproximationTheory.SmolyakDyadicMode
