import MathLibrary.Analysis.BorelSmoothJets

/-!
# Even and odd realizations of prescribed smooth jets

The reflection projections preserve the prescribed derivatives exactly
when the derivative sequence has the corresponding parity.
-/

namespace MathLibrary.Analysis

open Filter Function Set
open scoped Topology

private theorem exists_borel_jet_with_reflection (a : ℕ → ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hCompat : ∀ n, σ * ((-1 : ℝ) ^ n * a n) = a n) {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ tsupport G ⊆ s ∧
      (∀ x, G (-x) = σ * G x) ∧ ∀ n, iteratedDeriv n G 0 = a n := by
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp hs
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hRange : Icc (-r) r ⊆ s := by
    intro x hx
    apply hBall
    rw [Metric.mem_ball, Real.dist_0_eq_abs]
    exact (abs_le.mpr hx).trans_lt (half_lt_self hR)
  obtain ⟨F, hF, _, hSupp, hJets⟩ := exists_borelSmoothJet a (Icc_mem_nhds (neg_neg_of_pos hr) hr)
  let G : ℝ → ℝ := fun x => (F x + σ * F (-x)) / 2
  have hReflect : ContDiff ℝ (⊤ : ℕ∞) (fun x => σ * F (-x)) :=
    contDiff_const.mul (hF.comp contDiff_id.neg)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := (hF.add hReflect).div_const 2
  have hGS : tsupport G ⊆ Icc (-r) r := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    by_contra h
    have hf0 : F x = 0 := by
      by_contra hn
      exact h (hSupp (subset_closure (mem_support.mpr hn)))
    have hf1 : F (-x) = 0 := by
      by_contra hn
      have hnI := hSupp (subset_closure (mem_support.mpr hn))
      apply h
      exact abs_le.mp (by simpa only [abs_neg] using abs_le.mpr hnI)
    exact (mem_support.mp hx) (by simp [G, hf0, hf1])
  refine ⟨G, hG, isCompact_Icc.of_isClosed_subset isClosed_closure hGS, hGS.trans hRange, ?_, ?_⟩
  · intro x
    dsimp [G]
    rw [neg_neg]
    calc
      (F (-x) + σ * F x) / 2 = (σ ^ 2 * F (-x) + σ * F x) / 2 := by rw [hσ, one_mul]
      _ = σ * ((F x + σ * F (-x)) / 2) := by ring
  · intro n
    have hOrder : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    have hFn : ContDiff ℝ n F := hF.of_le hOrder
    have hRn : ContDiff ℝ n (fun x => σ * F (-x)) := hReflect.of_le hOrder
    dsimp only [G]
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_add hFn.contDiffAt hRn.contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, hJets, hCompat]
    ring

private theorem derivative_at_zero_of_reflection {F : ℝ → ℝ} {σ : ℝ}
    (hF : ∀ x, F (-x) = σ * F x) (n : ℕ) :
    (-1 : ℝ) ^ n * iteratedDeriv n F 0 = σ * iteratedDeriv n F 0 := by
  calc
    _ = iteratedDeriv n (fun x => F (-x)) 0 := by
      rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
    _ = _ := by
      rw [funext hF, iteratedDeriv_const_mul_field]

/-- The odd-order data vanish exactly when an even compactly supported
realization can be chosen inside a prescribed neighborhood of zero. -/
theorem exists_even_borelSmoothJet_iff (a : ℕ → ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    (∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ s ∧
      Function.Even F ∧ ∀ n, iteratedDeriv n F 0 = a n) ↔ ∀ n, Odd n → a n = 0 := by
  constructor
  · rintro ⟨F, _, _, _, hEven, hJets⟩ n hn
    have h := derivative_at_zero_of_reflection (σ := 1) (fun x => by simpa using hEven x) n
    rw [hJets, hn.neg_one_pow, one_mul] at h
    linarith
  · intro hOddZero
    have hCompat (n : ℕ) : (1 : ℝ) * ((-1 : ℝ) ^ n * a n) = a n := by
      rcases Nat.even_or_odd n with he | ho
      · simp [he.neg_one_pow]
      · simp [hOddZero n ho]
    obtain ⟨F, hF, hc, hSupp, hPar, hJets⟩ :=
      exists_borel_jet_with_reflection a (by norm_num) hCompat hs
    exact ⟨F, hF, hc, hSupp, fun x => by simpa using hPar x, hJets⟩

/-- The even-order data, including the value, vanish exactly when the jet
admits an odd compactly supported realization. -/
theorem exists_odd_borelSmoothJet_iff (a : ℕ → ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    (∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ s ∧
      Function.Odd F ∧ ∀ n, iteratedDeriv n F 0 = a n) ↔ ∀ n, Even n → a n = 0 := by
  constructor
  · rintro ⟨F, _, _, _, hOdd, hJets⟩ n hn
    have h := derivative_at_zero_of_reflection (σ := -1) (fun x => by simpa using hOdd x) n
    rw [hJets, hn.neg_one_pow, one_mul] at h
    linarith
  · intro hEvenZero
    have hCompat (n : ℕ) : (-1 : ℝ) * ((-1 : ℝ) ^ n * a n) = a n := by
      rcases Nat.even_or_odd n with he | ho
      · simp [hEvenZero n he]
      · simp [ho.neg_one_pow]
    obtain ⟨F, hF, hc, hSupp, hPar, hJets⟩ :=
      exists_borel_jet_with_reflection a (by norm_num) hCompat hs
    exact ⟨F, hF, hc, hSupp, fun x => by simpa using hPar x, hJets⟩

end MathLibrary.Analysis
