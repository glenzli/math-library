import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Length and integral control of metric curves

The length is the extended variation of the curve on the time interval.
Prescribing both endpoints in the partition formula preserves the supremum.
An integrable control for distances controls every subinterval length.
-/

namespace MathLibrary.Analysis

open Set MeasureTheory
open scoped ENNReal NNReal

private theorem extend_initial_endpoint {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X)
    {a b : ℝ} {n : ℕ} {u : ℕ → ℝ} (hu : StrictMonoOn u (Iic n))
    (hm : ∀ i ∈ Iic n, u i ∈ Icc a b) :
    ∃ (m : ℕ) (v : ℕ → ℝ), StrictMonoOn v (Iic m) ∧ (∀ i ∈ Iic m, v i ∈ Icc a b) ∧
      v 0 = a ∧ v m = u n ∧
      (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) ≤
        ∑ i ∈ Finset.range m, edist (γ (v (i + 1))) (γ (v i)) := by
  have hzero := hm 0 (Nat.zero_le n)
  rcases hzero.1.eq_or_lt with he | hlt
  · exact ⟨n, u, hu, hm, he.symm, rfl, le_rfl⟩
  let v (i : ℕ) := if i = 0 then a else u (i - 1)
  have hv0 : v 0 = a := by simp [v]
  have hvSucc (i : ℕ) : v (i + 1) = u i := by simp [v]
  refine ⟨n + 1, v, ?_, ?_, hv0, hvSucc n, ?_⟩
  · intro i hi j hj hij
    simp only [mem_Iic] at hi hj
    cases j with
    | zero => omega
    | succ j =>
      rw [hvSucc]
      cases i with
      | zero =>
        rw [hv0]
        exact hlt.trans_le (hu.monotoneOn (Nat.zero_le n) (show j ≤ n by omega) (Nat.zero_le j))
      | succ i =>
        rw [hvSucc]
        exact hu (show i ≤ n by omega) (show j ≤ n by omega) (by omega)
  · intro i hi
    simp only [mem_Iic] at hi
    cases i with
    | zero => rw [hv0]; exact ⟨le_rfl, hzero.1.trans hzero.2⟩
    | succ i => rw [hvSucc]; exact hm i (show i ≤ n by omega)
  · rw [Finset.sum_range_succ']
    simp only [hvSucc]
    exact le_add_of_nonneg_right (zero_le _)

private theorem extend_final_endpoint {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X)
    {a b : ℝ} {n : ℕ} {u : ℕ → ℝ} (hu : StrictMonoOn u (Iic n))
    (hm : ∀ i ∈ Iic n, u i ∈ Icc a b) :
    ∃ (m : ℕ) (v : ℕ → ℝ), StrictMonoOn v (Iic m) ∧ (∀ i ∈ Iic m, v i ∈ Icc a b) ∧
      v 0 = u 0 ∧ v m = b ∧
      (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) ≤
        ∑ i ∈ Finset.range m, edist (γ (v (i + 1))) (γ (v i)) := by
  have hn := hm n (mem_Iic.mpr le_rfl)
  rcases hn.2.eq_or_lt with he | hlt
  · exact ⟨n, u, hu, hm, rfl, he, le_rfl⟩
  let v (i : ℕ) := if i ≤ n then u i else b
  have hv (i : ℕ) (hi : i ≤ n) : v i = u i := if_pos hi
  have hvb : v (n + 1) = b := if_neg (by omega)
  refine ⟨n + 1, v, ?_, ?_, hv 0 (Nat.zero_le _), hvb, ?_⟩
  · intro i hi j hj hij
    simp only [mem_Iic] at hi hj
    have hin : i ≤ n := by omega
    rw [hv i hin]
    by_cases hjn : j ≤ n
    · rw [hv j hjn]
      exact hu hin hjn hij
    · have heq : j = n + 1 := by omega
      rw [heq, hvb]
      exact (hu.monotoneOn hin (mem_Iic.mpr le_rfl) hin).trans_lt hlt
  · intro i hi
    simp only [mem_Iic] at hi
    by_cases hin : i ≤ n
    · rw [hv i hin]
      exact hm i hin
    · have heq : i = n + 1 := by omega
      rw [heq, hvb]
      exact ⟨hn.1.trans hn.2, le_rfl⟩
  · rw [Finset.sum_range_succ, hvb, hv n le_rfl]
    have hsum : (∑ i ∈ Finset.range n, edist (γ (v (i + 1))) (γ (v i))) =
        ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [hv i hi.le, hv (i + 1) hi]
    rw [hsum]
    exact le_add_of_nonneg_right (zero_le _)

/-- The length is the supremum of real distance sums over finite strictly
increasing partitions containing both endpoints. The supremum may be infinite. -/
theorem eVariationOn_eq_metric_endpoint_partition_sums {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ → X) (a b : ℝ) :
    eVariationOn γ (Icc a b) =
      ⨆ p : (n : ℕ) × {u : ℕ → ℝ // StrictMonoOn u (Iic n) ∧
          (∀ i ∈ Iic n, u i ∈ Icc a b) ∧ u 0 = a ∧ u n = b},
        ENNReal.ofReal (∑ i ∈ Finset.range p.1, dist (γ (p.2.1 (i + 1))) (γ (p.2.1 i))) := by
  have sum_edist (n : ℕ) (u : ℕ → ℝ) :
      ENNReal.ofReal (∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i))) =
        ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    simp only [edist_dist]
  apply le_antisymm
  · rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le ?_
    rintro ⟨n, u, hu, hm⟩
    obtain ⟨m, v, hv, hvm, hvl, _, hl⟩ := extend_initial_endpoint γ hu hm
    obtain ⟨k, w, hw, hwm, hwl, hwr, hr⟩ := extend_final_endpoint γ hv hvm
    refine (hl.trans hr).trans ?_
    exact (sum_edist k w).symm.le.trans (le_iSup_of_le ⟨k, w, hw, hwm, hwl.trans hvl, hwr⟩ le_rfl)
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hm, _, _⟩
    rw [sum_edist]
    exact eVariationOn.sum_le_of_monotoneOn_Iic hu.monotoneOn hm

/-- A nonnegative Lebesgue-integrable control bounds the chord of every
ordered pair of times in the closed parameter interval. -/
structure HasIntervalIntegralControlOn {X : Type*} [PseudoMetricSpace X]
    (γ : ℝ → X) (a b : ℝ) (g : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable g volume a b
  nonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] g
  dist_le : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
    dist (γ s) (γ t) ≤ ∫ x in s..t, g x

section IntegralControl

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {g : ℝ → ℝ} {a b : ℝ}

/-- Open-interval (L^1) data and almost-everywhere positivity suffice for
the closed-interval control; endpoint values of the integrand are immaterial. -/
theorem hasIntervalIntegralControlOn_iff_integrableOn_Ioo (hab : a ≤ b) :
    HasIntervalIntegralControlOn γ a b g ↔
      IntegrableOn g (Ioo a b) ∧ (0 ≤ᵐ[volume.restrict (Ioo a b)] g) ∧
      ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
        dist (γ s) (γ t) ≤ ∫ x in s..t, g x := by
  have hRestrict : volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
    restrict_Ioo_eq_restrict_Icc
  constructor
  · intro h
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h.integrable,
      hRestrict.symm ▸ h.nonneg, h.dist_le⟩
  · rintro ⟨hInt, hNonneg, hDist⟩
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hInt,
      hRestrict ▸ hNonneg, hDist⟩

/-- A Lipschitz constant itself is an integrable control on every closed
bounded parameter interval. -/
theorem hasIntervalIntegralControlOn_const_of_lipschitzOnWith {K : ℝ≥0}
    (h : LipschitzOnWith K γ (Icc a b)) :
    HasIntervalIntegralControlOn γ a b (fun _ => (K : ℝ)) := by
  refine ⟨intervalIntegrable_const, Filter.Eventually.of_forall (fun _ => K.2), ?_⟩
  intro s t hs ht hst
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  simpa only [Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] using
    h.dist_le_mul s hs t ht

namespace HasIntervalIntegralControlOn

/-- Interval-integral control implies the usual metric epsilon-delta
absolute continuity, by domination by an absolutely continuous primitive. -/
theorem absolutelyContinuousOnInterval (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval γ a b := by
  let F (t : ℝ) := ∫ x in a..t, g x
  have hF : AbsolutelyContinuousOnInterval F a b :=
    h.integrable.absolutelyContinuousOnInterval_intervalIntegral (by simp [hab])
  have hdom : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b →
      dist (γ s) (γ t) ≤ dist (F s) (F t) := by
    intro s t hs ht
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm (γ s), dist_comm (F s)]
      exact this ht hs (le_of_not_ge hst)
    have has : IntervalIntegrable g volume a s := h.integrable.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right hs.2)
    have hat : IntervalIntegrable g volume a t := h.integrable.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2)
    rw [Real.dist_eq, abs_sub_comm]
    change dist (γ s) (γ t) ≤ |(∫ x in a..t, g x) - ∫ x in a..s, g x|
    rw [intervalIntegral.integral_interval_sub_left hat has]
    exact (h.dist_le hs ht hst).trans (le_abs_self _)
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := hF ε hε
  refine ⟨δ, hδ, fun E hE hLength => lt_of_le_of_lt (Finset.sum_le_sum ?_) (hFδ E hE hLength)⟩
  intro i hi
  have hmem := hE.1 i hi
  rw [uIcc_of_le hab] at hmem
  exact hdom hmem.1 hmem.2

/-- Summing the chord bound over each partition gives the integral bound
on extended length, including the zero-length subinterval. -/
theorem eVariationOn_le (h : HasIntervalIntegralControlOn γ a b g) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    eVariationOn γ (Icc s t) ≤ ENNReal.ofReal (∫ x in s..t, g x) := by
  have hab := hs.1.trans hs.2
  rw [eVariationOn_eq_metric_endpoint_partition_sums]
  refine iSup_le ?_
  rintro ⟨n, u, hu, hm, hFirst, hLast⟩
  have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hNode i (hi : i ≤ n) : u i ∈ Icc a b := hSub (hm i hi)
  have hMono i (hi : i < n) : u i ≤ u (i + 1) :=
    hu.monotoneOn hi.le hi (Nat.le_succ _)
  have hIntegrable i (hi : i < n) : IntervalIntegrable g volume (u i) (u (i + 1)) := by
    apply h.integrable.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (hMono i hi)]
    exact Icc_subset_Icc (hNode i hi.le).1 (hNode (i + 1) hi).2
  apply ENNReal.ofReal_le_ofReal
  calc
    (∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i))) ≤
        ∑ i ∈ Finset.range n, ∫ x in u i..u (i + 1), g x := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [dist_comm]
      exact h.dist_le (hNode i hi.le) (hNode (i + 1) hi) (hMono i hi)
    _ = ∫ x in s..t, g x := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hIntegrable, hFirst, hLast]

/-- The bound on extended length implies the real-valued bound used for
curves with an integrable control. -/
theorem length_toReal_le (h : HasIntervalIntegralControlOn γ a b g) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (eVariationOn γ (Icc s t)).toReal ≤ ∫ x in s..t, g x := by
  have hNonneg := dist_nonneg.trans (h.dist_le hs ht hst)
  have hBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.eVariationOn_le hs ht)
  rwa [ENNReal.toReal_ofReal hNonneg] at hBound

end HasIntervalIntegralControlOn

end IntegralControl

end MathLibrary.Analysis
