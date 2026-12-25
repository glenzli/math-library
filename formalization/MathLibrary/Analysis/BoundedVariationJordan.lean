import MathLibrary.Analysis.DarbouxStep
import MathLibrary.Analysis.RiemannStieltjesIntegrationByParts

/-!
# The endpoint-normalized Jordan decomposition

The canonical positive and negative parts use half the sum and half the
difference of the variation from the left endpoint and the function increment.
-/

namespace MathLibrary.Analysis

open Set
open scoped ENNReal

private theorem exists_strict_partition_with_left_endpoint (f : ℝ → ℝ) {a b : ℝ} {n : ℕ}
    {u : ℕ → ℝ} (hu : StrictMonoOn u (Iic n)) (hm : ∀ i ∈ Iic n, u i ∈ Icc a b) :
    ∃ (m : ℕ) (v : ℕ → ℝ), StrictMonoOn v (Iic m) ∧ (∀ i ∈ Iic m, v i ∈ Icc a b) ∧
      v 0 = a ∧ v m = u n ∧
      (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤
        ∑ i ∈ Finset.range m, edist (f (v (i + 1))) (f (v i)) := by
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

private theorem exists_strict_partition_with_right_endpoint (f : ℝ → ℝ) {a b : ℝ} {n : ℕ}
    {u : ℕ → ℝ} (hu : StrictMonoOn u (Iic n)) (hm : ∀ i ∈ Iic n, u i ∈ Icc a b) :
    ∃ (m : ℕ) (v : ℕ → ℝ), StrictMonoOn v (Iic m) ∧ (∀ i ∈ Iic m, v i ∈ Icc a b) ∧
      v 0 = u 0 ∧ v m = b ∧
      (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤
        ∑ i ∈ Finset.range m, edist (f (v (i + 1))) (f (v i)) := by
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
    have hsum : (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))) =
        ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [hv i hi.le, hv (i + 1) hi]
    rw [hsum]
    exact le_add_of_nonneg_right (zero_le _)

/-- Mathlib's variation equals the supremum of the textbook's strictly
increasing partition sums with both prescribed endpoints. -/
theorem eVariationOn_eq_endpoint_partition_sums (f : ℝ → ℝ) (a b : ℝ) :
    eVariationOn f (Icc a b) =
      ⨆ p : (n : ℕ) × {u : ℕ → ℝ // StrictMonoOn u (Iic n) ∧
          (∀ i ∈ Iic n, u i ∈ Icc a b) ∧ u 0 = a ∧ u n = b},
        ENNReal.ofReal (∑ i ∈ Finset.range p.1, |f (p.2.1 (i + 1)) - f (p.2.1 i)|) := by
  have hSum (n : ℕ) (u : ℕ → ℝ) :
      ENNReal.ofReal (∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)|) =
        ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (f (u (i + 1)) - f (u i)))]
    simp only [edist_dist, Real.dist_eq]
  apply le_antisymm
  · rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le ?_
    rintro ⟨n, u, hu, hm⟩
    obtain ⟨m, v, hv, hvm, hvl, _, hl⟩ := exists_strict_partition_with_left_endpoint f hu hm
    obtain ⟨k, w, hw, hwm, hwl, hwr, hr⟩ := exists_strict_partition_with_right_endpoint f hv hvm
    refine (hl.trans hr).trans ?_
    exact (hSum k w).symm.le.trans (le_iSup_of_le ⟨k, w, hw, hwm, hwl.trans hvl, hwr⟩ le_rfl)
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hm, _, _⟩
    rw [hSum]
    exact eVariationOn.sum_le_of_monotoneOn_Iic hu.monotoneOn hm

private theorem abs_increment_le_variation_difference {f : ℝ → ℝ} {a b s t : ℝ}
    (hf : BoundedVariationOn f (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |f t - f s| ≤ (eVariationOn f (Icc a t)).toReal - (eVariationOn f (Icc a s)).toReal := by
  have hstFinite := hf.mono (Icc_subset_Icc hs.1 ht.2)
  have hasFinite := hf.mono (Icc_subset_Icc le_rfl hs.2)
  have hAdd := eVariationOn.Icc_add_Icc (s := univ) f hs.1 hst (mem_univ s)
  simp only [univ_inter] at hAdd
  have hSum := congrArg ENNReal.toReal hAdd
  rw [ENNReal.toReal_add hasFinite hstFinite] at hSum
  have hDist := hstFinite.dist_le (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
    (show s ∈ Icc s t from ⟨le_rfl, hst⟩)
  rw [Real.dist_eq] at hDist
  linarith

/-- On a closed interval the textbook's two specified variation parts are
nondecreasing, vanish at the left endpoint, and are bounded by total variation. -/
theorem boundedVariation_jordan_normalized {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : BoundedVariationOn f (Icc a b)) :
    let v := fun t => (eVariationOn f (Icc a t)).toReal
    let p := fun t => (v t + f t - f a) / 2
    let q := fun t => (v t - f t + f a) / 2
    p a = 0 ∧ q a = 0 ∧ MonotoneOn p (Icc a b) ∧ MonotoneOn q (Icc a b) ∧
      (∀ t ∈ Icc a b, p t ∈ Icc 0 (v b) ∧ q t ∈ Icc 0 (v b)) ∧
      EqOn f (fun t => f a + p t - q t) (Icc a b) := by
  intro v p q
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hv0 : v a = 0 := by
    dsimp [v]
    rw [Icc_self, eVariationOn.subsingleton _ (subsingleton_singleton), ENNReal.toReal_zero]
  have hp0 : p a = 0 := by dsimp [p]; rw [hv0]; ring
  have hq0 : q a = 0 := by dsimp [q]; rw [hv0]; ring
  have hp : MonotoneOn p (Icc a b) := by
    intro s hs t ht hst
    have h := (abs_le.mp (abs_increment_le_variation_difference hf hs ht hst)).1
    dsimp [p]
    change -(v t - v s) ≤ f t - f s at h
    linarith
  have hq : MonotoneOn q (Icc a b) := by
    intro s hs t ht hst
    have h := (abs_le.mp (abs_increment_le_variation_difference hf hs ht hst)).2
    dsimp [q]
    change f t - f s ≤ v t - v s at h
    linarith
  have hSum : p b + q b = v b := by dsimp [p, q]; ring
  have hpb : 0 ≤ p b := by simpa only [hp0] using hp ha hb hab
  have hqb : 0 ≤ q b := by simpa only [hq0] using hq ha hb hab
  refine ⟨hp0, hq0, hp, hq, fun t ht => ?_, fun t _ => ?_⟩
  · have hpt := hp ha ht ht.1
    have hqt := hq ha ht ht.1
    rw [hp0] at hpt
    rw [hq0] at hqt
    exact ⟨⟨hpt, (hp ht hb ht.2).trans (by linarith)⟩,
      ⟨hqt, (hq ht hb ht.2).trans (by linarith)⟩⟩
  · dsimp [p, q]
    ring

/-- Finite variation gives ordinary Darboux integrability on the closed interval. -/
theorem darbouxIntegrableOn_of_boundedVariationOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : BoundedVariationOn f (Icc a b)) : Darboux.IntegrableOn f a b := by
  obtain ⟨hg, _⟩ := RiemannStieltjes.hasIntegral_integrationByParts (f := id) hab hf
    contDiff_id.contDiffOn
  apply (Darboux.integrableOn_congr_off_finset hg ∅ ?_).1
  intro t ht
  have hd : derivWithin id (Icc a b) t = 1 :=
    (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht.1)
  simp [hd]

end MathLibrary.Analysis
