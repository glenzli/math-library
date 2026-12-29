import MathLibrary.AnalyticCombinatorics.UnicyclicLocalExercise

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter Asymptotics
open scoped Classical Topology
noncomputable section

/-- Actual uniform graph event L_n≥cn, summing the true mass on every
permitted cycle length. Math Workspace anchor: h-95036484bf9e5814 -/
def unicyclicLinearTail (n : ℕ) (c : ℝ) : ℝ :=
  ∑ k∈Finset.Icc 3 n, if c*(n:ℝ)≤(k:ℝ) then unicyclicActualLengthMass n k else 0

/-- Math Workspace anchor: h-95036484bf9e5814 -/
theorem unicyclicLinearTail_nonneg (n : ℕ) (c : ℝ) :
    0≤unicyclicLinearTail n c := by
  unfold unicyclicLinearTail
  apply sum_nonneg
  intro k hk
  unfold unicyclicActualLengthMass
  split_ifs <;> positivity

/-- Math Workspace anchor: h-95036484bf9e5814 -/
theorem unicyclicWeight_linear_tail_bound (n k : ℕ) (c : ℝ)
    (hc : 0<c) (hk : 3≤k) (hkn : k≤n) (hcn : c*(n:ℝ)≤k) :
    realUnicyclicWeight n k≤Real.exp (-(c^2*(n:ℝ)/4)) := by
  have hn : 0<n := by omega
  have hnR : 0<(n:ℝ) := by positivity
  have hw := (unicyclicWeight_global_gaussian n k hk hkn).2
  apply hw.trans
  apply Real.exp_le_exp.mpr
  have hp := pow_le_pow_left₀ (mul_nonneg hc.le hnR.le) hcn 2
  have hq := div_le_div_of_nonneg_right hp (show 0≤4*(n:ℝ) by positivity)
  have he : (c*(n:ℝ))^2/(4*(n:ℝ))=c^2*(n:ℝ)/4 := by
    field_simp
  rw [he] at hq
  linarith

/-- The precise finite bound in the worked answer, before the asymptotic
normalization is used. Math Workspace anchor: h-95036484bf9e5814 -/
theorem unicyclicLinearTail_finite_bound (n : ℕ) (hn : 3≤n) (c : ℝ) (hc : 0<c) :
    unicyclicLinearTail n c≤(n:ℝ)*Real.exp (-(c^2*(n:ℝ)/4))/unicyclicLengthNormalizer n := by
  have hD := unicyclicLengthNormalizer_pos n hn
  let e := Real.exp (-(c^2*(n:ℝ)/4))
  have hcard : (Finset.Icc 3 n).card≤n := by
    rw [Nat.card_Icc]
    omega
  unfold unicyclicLinearTail
  calc
    _ ≤ ∑ k∈Finset.Icc 3 n,e/unicyclicLengthNormalizer n := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk3,hkn⟩ := Finset.mem_Icc.mp hk
      by_cases h : c*(n:ℝ)≤(k:ℝ)
      · rw [if_pos h,unicyclicActualLengthMass,dif_pos hn,unicyclicLengthPMF_normalized n k hn hk3 hkn]
        exact div_le_div_of_nonneg_right (unicyclicWeight_linear_tail_bound n k c hc hk3 hkn h) hD.le
      · rw [if_neg h]
        dsimp [e]
        positivity
    _ = ((Finset.Icc 3 n).card:ℝ)*(e/unicyclicLengthNormalizer n) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ)*(e/unicyclicLengthNormalizer n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp [e]; positivity)
    _ = _ := by dsimp [e]; ring

/-- Math Workspace anchor: h-95036484bf9e5814 -/
theorem unicyclicLinearTail_eventual_bound (c : ℝ) (hc : 0<c) :
    ∀ᶠ n in atTop,unicyclicLinearTail n c≤
      (2/Real.sqrt (Real.pi/2))*(Real.sqrt (n:ℝ)*Real.exp (-(c^2*(n:ℝ)/4))) := by
  let A := Real.sqrt (Real.pi/2)
  have hA : 0<A := by dsimp [A]; positivity
  have hAL : A/2<A := by linarith
  have hlow : ∀ᶠ n in atTop,A/2<unicyclicLengthNormalizer n/Real.sqrt (n:ℝ) :=
    unicyclicLengthNormalizer_limit.eventually (lt_mem_nhds hAL)
  filter_upwards [hlow,eventually_ge_atTop (3:ℕ)] with n hnL hn
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  have hD := unicyclicLengthNormalizer_pos n hn
  let e := Real.exp (-(c^2*(n:ℝ)/4))
  calc
    _ ≤ (n:ℝ)*e/unicyclicLengthNormalizer n := unicyclicLinearTail_finite_bound n hn c hc
    _ = (Real.sqrt (n:ℝ)*e)/(unicyclicLengthNormalizer n/Real.sqrt (n:ℝ)) := by
      have he : (Real.sqrt (n:ℝ))^2=(n:ℝ) := Real.sq_sqrt (by positivity)
      field_simp
      rw [he]
      ring
    _ ≤ (Real.sqrt (n:ℝ)*e)/(A/2) :=
      div_le_div_of_nonneg_left (by dsimp [e]; positivity) (by positivity) hnL.le
    _ = _ := by dsimp [A,e]; ring

/-- The actual O(sqrt n exp(-c²n/4)) statement (the given 0<c<1 is allowed). Math Workspace anchor: h-95036484bf9e5814 -/
theorem unicyclicLinearTail_isBigO (c : ℝ) (hc : 0<c) (_hc' : c<1) :
    (fun n => unicyclicLinearTail n c) =O[atTop]
      (fun n : ℕ => Real.sqrt (n:ℝ)*Real.exp (-(c^2*(n:ℝ)/4))) := by
  refine Asymptotics.isBigO_iff.2 ⟨2/Real.sqrt (Real.pi/2),?_⟩
  filter_upwards [unicyclicLinearTail_eventual_bound c hc] with n h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (unicyclicLinearTail_nonneg n c),
    abs_of_nonneg (by positivity : 0≤Real.sqrt (n:ℝ)*Real.exp (-(c^2*(n:ℝ)/4)))]
  exact h

/-- Uniformly for every length in the true linear tail, the scaled length
eventually exceeds any fixed compact-window bound M. Thus the short-range
estimate (17.1) has no applicability there. Math Workspace anchor: h-95036484bf9e5814 -/
theorem unicyclicLinearTail_outside_local_window (c M : ℝ) (hc : 0<c) (_hM : 0<M) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, c*(n:ℝ)≤(k:ℝ) →
      M<unicyclicScaledLength n k ∧ M*Real.sqrt (n:ℝ)<(k:ℝ) := by
  filter_upwards [unicyclicSqrt_tendsto.eventually_ge_atTop (M/c+1),
    eventually_ge_atTop (1:ℕ)] with n hS hn
  intro k hk
  have hp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsc : M<c*Real.sqrt (n:ℝ) := by
    have h₀ : M/c<Real.sqrt (n:ℝ) := by linarith
    have h₁ := (div_lt_iff₀ hc).mp h₀
    linarith
  have htail : M*Real.sqrt (n:ℝ)<(k:ℝ) := by
    calc
      _ < (c*Real.sqrt (n:ℝ))*Real.sqrt (n:ℝ) := mul_lt_mul_of_pos_right hsc hp
      _ = c*(n:ℝ) := by rw [mul_assoc,Real.mul_self_sqrt (by positivity)]
      _ ≤ _ := hk
  exact ⟨(lt_div_iff₀ hp).2 htail,htail⟩

end
end MathLibrary.AnalyticCombinatorics
