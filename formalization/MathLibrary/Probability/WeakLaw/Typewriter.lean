import MathLibrary.Probability.WeakLaw.UniformCounterexamples
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MathLibrary.Probability.WeakLaw

/-- The level and the in-level position of a positive integer in the dyadic enumeration. -/
def dyadicLevel (n : ℕ) : ℕ := Nat.log 2 n

def dyadicOffset (n : ℕ) : ℕ := n - 2 ^ dyadicLevel n

theorem dyadicIndex_spec {n : ℕ} (hn : 0 < n) :
    n = 2 ^ dyadicLevel n + dyadicOffset n ∧ dyadicOffset n < 2 ^ dyadicLevel n := by
  have hLow : 2 ^ dyadicLevel n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hHigh : n < 2 ^ (dyadicLevel n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  rw [pow_succ] at hHigh
  unfold dyadicOffset
  omega

theorem dyadicIndex_unique {n k j : ℕ} (hn : n = 2^k+j) (hj : j < 2^k) :
    dyadicLevel n = k ∧ dyadicOffset n = j := by
  have hLo : 2^k ≤ n := by omega
  have hHi : n < 2^(k+1) := by rw [pow_succ]; omega
  have hK : dyadicLevel n = k := Nat.log_eq_of_pow_le_of_lt_pow hLo hHi
  refine ⟨hK,?_⟩
  rw [dyadicOffset,hK,hn]
  omega

theorem dyadicLevel_tendsto_atTop : Tendsto dyadicLevel atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2^k : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

/-- One half-open cell in the level-k partition of the unit interval. -/
noncomputable def dyadicCell (k j : ℕ) : Set ℝ :=
  Ico ((j:ℝ) / 2^k) (((j:ℝ)+1) / 2^k)

/-- At each level and for each point in the half-open unit interval exactly one cell contains it. -/
theorem dyadicCell_unique (k : ℕ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ∃! j : ℕ, j < 2^k ∧ u ∈ dyadicCell k j := by
  let d : ℝ := 2^k
  have hd : 0 < d := by dsimp [d]; positivity
  have hNonneg : 0 ≤ u * d := mul_nonneg hu.1 hd.le
  let j := ⌊u*d⌋₊
  have hJ : j < 2^k := by
    apply (Nat.floor_lt hNonneg).mpr
    have h := mul_lt_mul_of_pos_right hu.2 hd
    simpa [d] using h
  have hMem : u ∈ dyadicCell k j := by
    exact ⟨(div_le_iff₀ hd).mpr (Nat.floor_le hNonneg),
      (lt_div_iff₀ hd).mpr (Nat.lt_floor_add_one (u*d))⟩
  refine ⟨j,⟨hJ,hMem⟩,?_⟩
  rintro l ⟨_,hl⟩
  exact ((Nat.floor_eq_iff hNonneg).mpr
    ⟨(div_le_iff₀ hd).mp hl.1,(lt_div_iff₀ hd).mp hl.2⟩).symm

/-- The typewriter sequence visits the dyadic cells in the order of their levels. -/
noncomputable def typewriterReadout (n : ℕ) : ℝ → ℝ :=
  (dyadicCell (dyadicLevel n) (dyadicOffset n)).indicator (fun _ ↦ 1)

theorem typewriterReadout_at {k j : ℕ} (hj : j < 2^k) :
    typewriterReadout (2^k+j) = (dyadicCell k j).indicator (fun _ ↦ 1) := by
  obtain ⟨hK,hJ⟩ := dyadicIndex_unique (show 2^k+j = 2^k+j from rfl) hj
  rw [typewriterReadout,hK,hJ]

theorem typewriterReadout_memLp (n : ℕ) : MemLp (typewriterReadout n) 2 unitUniformLaw :=
  (memLp_const (1:ℝ)).indicator measurableSet_Ico

theorem typewriterReadout_squared_error {n : ℕ} (hn : 0 < n) :
    (∫ u, typewriterReadout n u ^ 2 ∂unitUniformLaw) = (2:ℝ)⁻¹ ^ dyadicLevel n := by
  let k := dyadicLevel n
  let j := dyadicOffset n
  have hj : j < 2^k := (dyadicIndex_spec hn).2
  have hD : 0 < (2:ℝ)^k := by positivity
  have hTop : (j : ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.succ_le_of_lt hj
  have hSq : (fun u ↦ typewriterReadout n u ^ 2) = (dyadicCell k j).indicator (fun _ ↦ (1:ℝ)) := by
    funext u
    change ((dyadicCell k j).indicator (fun _ ↦ (1:ℝ)) u)^2 = _
    by_cases hu : u ∈ dyadicCell k j
    · simp only [indicator_of_mem hu,one_pow]
    · simp only [indicator_of_notMem hu,zero_pow two_ne_zero]
  have hMeas : MeasurableSet (dyadicCell k j) := measurableSet_Ico
  rw [hSq,integral_indicator_const _ hMeas,smul_eq_mul,mul_one]
  change unitUniformLaw.real (Ico ((j:ℝ)/2^k) (((j:ℝ)+1)/2^k)) = _
  rw [unitUniformLaw_half_open_mass (by positivity)
    (div_le_div_of_nonneg_right (by linarith : (j:ℝ) ≤ (j:ℝ)+1) hD.le)
    ((div_le_one hD).mpr hTop), inv_pow]
  change ((j:ℝ)+1)/2^k-(j:ℝ)/2^k = ((2:ℝ)^k)⁻¹
  field_simp
  ring

/-- Beyond every index this path takes both one and zero, on every point of the unit interval. -/
theorem typewriterReadout_late_ones_and_zeros {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (N : ℕ) :
    (∃ n ≥ N, typewriterReadout n u = 1) ∧ (∃ n ≥ N, typewriterReadout n u = 0) := by
  let k := N+1
  have hBase : N ≤ 2^k := Nat.le_of_lt ((show N < k by omega).trans k.lt_two_pow_self)
  have hTwo : 2 ≤ 2^k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k by omega))
  obtain ⟨j,⟨hj,hHit⟩,hUnique⟩ := dyadicCell_unique k hu
  let j' := if j = 0 then 1 else 0
  have hj' : j' < 2^k := by dsimp [j']; split <;> omega
  have hDifferent : j' ≠ j := by dsimp [j']; split <;> omega
  have hMiss : u ∉ dyadicCell k j' := fun h ↦ hDifferent (hUnique j' ⟨hj',h⟩)
  refine ⟨⟨2^k+j,by omega,?_⟩, ⟨2^k+j',by omega,?_⟩⟩
  · rw [typewriterReadout_at hj,indicator_of_mem hHit]
  · rw [typewriterReadout_at hj',indicator_of_notMem hMiss]

theorem typewriterReadout_no_path_limit {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (z : ℝ) :
    ¬ Tendsto (fun n ↦ typewriterReadout n u) atTop (𝓝 z) := by
  intro h
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (1/3) (by norm_num)
  obtain ⟨⟨n,hn,hOne⟩, ⟨m,hm,hZero⟩⟩ := typewriterReadout_late_ones_and_zeros hu N
  have hA := hN n hn
  have hB := hN m hm
  rw [hOne,Real.dist_eq,abs_lt] at hA
  rw [hZero,Real.dist_eq,abs_lt] at hB
  linarith [hA.2,hB.1]

/-- The typewriter sequence converges in mean square and probability, with no almost-sure limit. -/
theorem typewriterReadout_convergence :
    MeanSquareConverges unitUniformLaw typewriterReadout (fun _ ↦ 0) ∧
    TendstoInMeasure unitUniformLaw typewriterReadout atTop (fun _ ↦ 0) ∧
    ¬ ∃ Z : ℝ → ℝ, ∀ᵐ u ∂unitUniformLaw,
      Tendsto (fun n ↦ typewriterReadout n u) atTop (𝓝 (Z u)) := by
  have hPow : Tendsto (fun k : ℕ ↦ (2:ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hSquare : MeanSquareConverges unitUniformLaw typewriterReadout (fun _ ↦ 0) := by
    refine ⟨typewriterReadout_memLp,memLp_const _,?_⟩
    simp only [sub_zero]
    apply (hPow.comp dyadicLevel_tendsto_atTop).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (typewriterReadout_squared_error (by omega)).symm
  refine ⟨hSquare,hSquare.tendstoInMeasure,?_⟩
  rintro ⟨Z,hZ⟩
  obtain ⟨u,hHit,hLimit⟩ := (unitUniformLaw_ae_half_open.and hZ).exists
  exact typewriterReadout_no_path_limit hHit (Z u) hLimit

end MathLibrary.Probability.WeakLaw
