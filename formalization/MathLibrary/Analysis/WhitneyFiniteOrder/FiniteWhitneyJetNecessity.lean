import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyJetDefs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Bornology
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Filter Set
open scoped BigOperators ContDiff ENNReal Topology

/-- Uniform real remainder ratios give exactly the zero right limit of the
extended nonnegative supremum. -/
theorem jetRemainderModulus_tendsto_zero_iff {m : ℕ} {E : Set ℝ} {f : ℕ → ℝ → ℝ} :
    Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ p ∈ E, ∀ q ∈ E, ∀ j ≤ m, 0 < |q - p| → |q - p| ≤ δ →
          |f j q - jetTaylor m j f p q| ≤ ε * |q - p| ^ (m - j) := by
  constructor
  · intro h ε hε
    have hNear := (ENNReal.tendsto_nhds_zero.mp h) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨r, hr, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
    refine ⟨r / 2, half_pos hr, ?_⟩
    intro p hp q hq j hj hDistance hRadius
    have hMod : jetRemainderModulus m E f (r / 2) ≤ ENNReal.ofReal ε :=
      hIoo ⟨half_pos hr, half_lt_self hr⟩
    have hRatio : jetRemainderRatio m j f p q ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε.le).mp
        ((ofReal_jetRemainderRatio_le_modulus hp hq hj hDistance hRadius).trans hMod)
    exact (div_le_iff₀ (pow_pos hDistance _)).mp hRatio
  · intro h
    apply ENNReal.tendsto_nhds_zero.mpr
    intro b hb
    obtain ⟨ε, _, hε, hεb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    obtain ⟨δ, hδ, hUniform⟩ := h ε (ENNReal.ofReal_pos.mp hε)
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨δ, hδ, ?_⟩
    intro r hr
    refine le_trans ?_ hεb.le
    apply jetRemainderModulus_le_iff.mpr
    intro p hp q hq j hj hDistance hRadius
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_iff₀ (pow_pos hDistance _)).mpr
      (hUniform p hp q hq j hj hDistance (hRadius.trans hr.2.le))

private theorem iteratedDeriv_iteratedDeriv_eq_add (F : ℝ → ℝ) (j k : ℕ) :
    iteratedDeriv k (iteratedDeriv j F) = iteratedDeriv (j + k) F := by
  simp only [iteratedDeriv_eq_iterate, Nat.add_comm j k, Function.iterate_add_apply]

private theorem exists_oriented_taylor_lagrange {G : ℝ → ℝ} {n : ℕ}
    (hG : ContDiff ℝ (n + 1 : ℕ) G) (p q : ℝ) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      G q - (∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k G p / (k.factorial : ℝ)) * (q - p) ^ k) =
      iteratedDeriv (n + 1) G (p + (q - p) * u) * (q - p) ^ (n + 1) /
        ((n + 1).factorial : ℝ) := by
  let a := q - p
  let H : ℝ → ℝ := fun u => G (p + a * u)
  have hH : ContDiff ℝ (n + 1 : ℕ) H := hG.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hHD (k : ℕ) (hk : k ≤ n + 1) (u : ℝ) :
      iteratedDeriv k H u = a ^ k * iteratedDeriv k G (p + a * u) := by
    have hGk : ContDiff ℝ (k : ℕ) G := hG.of_le (Nat.cast_le.mpr hk)
    have hTrans : ContDiff ℝ (k : ℕ) (fun y : ℝ => G (p + y)) :=
      hGk.comp (contDiff_const.add contDiff_id)
    calc
      _ = a ^ k * iteratedDeriv k (fun y : ℝ => G (p + y)) (a * u) :=
        congrFun (iteratedDeriv_comp_const_mul hTrans a) u
      _ = _ := by rw [iteratedDeriv_comp_const_add]
  have hHIcc : ContDiffOn ℝ (n + 1) H (Icc (0 : ℝ) 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hH.contDiffOn
  obtain ⟨u, hu, hLag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := n) zero_lt_one hHIcc
  have hEval : taylorWithinEval H n (Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k G p / (k.factorial : ℝ)) * a ^ k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_range.mp hk).le
    have hHk : ContDiff ℝ (k : ℕ) H := hH.of_le (Nat.cast_le.mpr hk')
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hHk.contDiffAt
      (left_mem_Icc.mpr zero_le_one), hHD k hk']
    simp only [sub_zero, one_pow, mul_one, mul_zero, add_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have hAtOne : H 1 = G q := by
    dsimp [H, a]
    congr 1
    ring
  refine ⟨u, hu, ?_⟩
  rw [hAtOne, hEval, hHD (n + 1) le_rfl] at hLag
  simpa only [a, sub_zero, one_pow, mul_one, mul_comm] using hLag

/-- The jets of an actual `C^m` extension on a compact set satisfy a uniform
Taylor bound. The estimate retains the factorial of the missing order. -/
theorem jetRemainder_uniform_factorial_bound_of_contDiff {m : ℕ} {E : Set ℝ} {f : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} (hE : IsCompact E) (hF : ContDiff ℝ (m : ℕ) F)
    (hJet : ∀ j ≤ m, EqOn (iteratedDeriv j F) (f j) E) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ E, ∀ q ∈ E, ∀ j ≤ m, 0 < |q - p| → |q - p| ≤ δ →
        |f j q - jetTaylor m j f p q| ≤
          ε * |q - p| ^ (m - j) / ((m - j).factorial : ℝ) := by
  intro ε hε
  let a := sInf E
  let b := sSup E
  have hK : E ⊆ Icc a b := hE.isBounded.subset_Icc_sInf_sSup
  have hHighest : Continuous (iteratedDeriv m F) := hF.continuous_iteratedDeriv' m
  have hUniform : UniformContinuousOn (iteratedDeriv m F) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hHighest.continuousOn
  obtain ⟨δ, hδ, hNear⟩ := Metric.uniformContinuousOn_iff_le.mp hUniform ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp q hq j hj hDistance hRadius
  by_cases hTop : j = m
  · subst j
    have hOne : m + 1 - m = 1 := by omega
    have hTaylor : jetTaylor m m f p q = f m p := by simp [jetTaylor, hOne]
    rw [hTaylor, ← hJet m le_rfl hp, ← hJet m le_rfl hq, Nat.sub_self, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    simpa only [Real.dist_eq] using hNear q (hK hq) p (hK hp) (by rwa [Real.dist_eq])
  · let n := m - j - 1
    have hjm : j < m := lt_of_le_of_ne hj hTop
    have hIndex : n + 1 + j = m := by dsimp [n]; omega
    have hDegree : m - j = n + 1 := by omega
    let G := iteratedDeriv j F
    have hG : ContDiff ℝ (n + 1 : ℕ) G := by
      change ContDiff ℝ (n + 1 : ℕ) (iteratedDeriv j F)
      rw [iteratedDeriv_eq_iterate]
      apply ContDiff.iterate_deriv'
      simpa only [hIndex] using hF
    obtain ⟨u, hu, hLag⟩ := exists_oriented_taylor_lagrange hG p q
    let t := p + (q - p) * u
    have htK : t ∈ Icc a b := by
      convert (convex_Icc a b) (hK hp) (hK hq) (sub_nonneg.mpr hu.2.le) hu.1.le
        (show 1 - u + u = 1 by ring) using 1
      dsimp [t]
      ring
    have htp : |t - p| ≤ |q - p| := by
      rw [show t - p = (q - p) * u by dsimp [t]; ring, abs_mul, abs_of_nonneg hu.1.le]
      exact mul_le_of_le_one_right (abs_nonneg _) hu.2.le
    have hDiff : |iteratedDeriv m F t - iteratedDeriv m F p| ≤ ε := by
      simpa only [Real.dist_eq] using hNear t htK p (hK hp)
        (by simpa only [Real.dist_eq] using htp.trans hRadius)
    have hTaylor : jetTaylor m j f p q =
        (∑ k ∈ Finset.range (n + 1), (iteratedDeriv k G p / (k.factorial : ℝ)) * (q - p) ^ k) +
          (iteratedDeriv m F p / ((n + 1).factorial : ℝ)) * (q - p) ^ (n + 1) := by
      rw [jetTaylor, show m + 1 - j = n + 1 + 1 by omega, Finset.sum_range_succ]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        dsimp only [G]
        rw [iteratedDeriv_iteratedDeriv_eq_add, hJet (j + k) (by omega) hp]
      · rw [show j + (n + 1) = m by omega, hJet m le_rfl hp]
    have hLag' :
        G q - (∑ k ∈ Finset.range (n + 1), (iteratedDeriv k G p / (k.factorial : ℝ)) * (q - p) ^ k) =
          iteratedDeriv m F t * (q - p) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hTopDeriv : iteratedDeriv (n + 1) G t = iteratedDeriv m F t := by
        dsimp only [G]
        rw [iteratedDeriv_iteratedDeriv_eq_add, show j + (n + 1) = m by omega]
      change _ = iteratedDeriv (n + 1) G t * (q - p) ^ (n + 1) / _ at hLag
      simpa only [hTopDeriv] using hLag
    have hRemainder : f j q - jetTaylor m j f p q =
        (iteratedDeriv m F t - iteratedDeriv m F p) * (q - p) ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by
      rw [hTaylor, ← hJet j hj hq]
      change G q - _ = _
      rw [sub_add_eq_sub_sub, hLag']
      ring
    rw [hRemainder, hDegree, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1).factorial)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDiff (pow_nonneg (abs_nonneg _) _))
      (Nat.cast_nonneg _)

/-- Whitney's compatibility condition is necessary for an actual real
extension of arbitrary finite differentiability on a compact set.

Math Workspace anchor: h-9fcb084466edf63a
-/
theorem jetRemainderModulus_tendsto_zero_of_contDiff {m : ℕ} {E : Set ℝ} {f : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} (hE : IsCompact E) (hF : ContDiff ℝ (m : ℕ) F)
    (hJet : ∀ j ≤ m, EqOn (iteratedDeriv j F) (f j) E) :
    Tendsto (jetRemainderModulus m E f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply jetRemainderModulus_tendsto_zero_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hUniform⟩ := jetRemainder_uniform_factorial_bound_of_contDiff hE hF hJet ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp q hq j hj hDistance hRadius
  exact (hUniform p hp q hq j hj hDistance hRadius).trans
    (div_le_self (mul_nonneg hε.le (pow_nonneg (abs_nonneg _) _))
      (by exact_mod_cast Nat.factorial_pos (m - j)))

end MathLibrary.Analysis.WhitneyFiniteOrder
