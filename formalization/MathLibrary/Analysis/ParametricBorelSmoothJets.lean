import MathLibrary.Analysis.BorelSmoothJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Borel jets with smooth parameters

The cutoff radius at each index controls the mixed derivatives on a ball in
parameter space. These balls exhaust the parameter space, so the same series
can be differentiated locally on every parameter compact set.
-/

namespace MathLibrary.Analysis

open Filter Function Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A separated term with the original cutoff in the real coordinate. -/
noncomputable def parametricBorelJetTerm (a : E → ℝ) (n : ℕ) (ε : ℝ) (p : ℝ × E) : ℝ :=
  a p.2 * borelJetTerm 1 n ε p.1

private theorem contDiff_borelUnitTerm (n : ℕ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (borelJetTerm 1 n ε) := by
  have hArg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x / ε) := contDiff_id.div_const _
  exact (contDiff_const.mul (contDiff_id.pow n)).mul (smoothFlatCutoff_contDiff.comp hArg)

private theorem contDiff_parametricBorelJetTerm {a : E → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (n : ℕ) (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (parametricBorelJetTerm a n ε) :=
  (ha.comp contDiff_snd).mul ((contDiff_borelUnitTerm n ε).comp contDiff_fst)

private theorem borelUnitTerm_eq_zero {n : ℕ} {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    borelJetTerm 1 n ε x = 0 := by
  have hRatio : 1 ≤ |x / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
    exact hx
  simp [borelJetTerm, (smoothFlatCutoff_eq_zero_iff _).mpr hRatio]

private theorem abs_iteratedDeriv_profile_bound (n j : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ x, |iteratedDeriv j (fun t : ℝ => t ^ n * smoothFlatCutoff t) x| ≤ B := by
  let g : ℝ → ℝ := fun t => t ^ n * smoothFlatCutoff t
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (contDiff_id.pow n).mul smoothFlatCutoff_contDiff
  have hSupp : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    intro x hx
    by_contra h
    have hOut : 1 ≤ |x| := (lt_of_not_ge fun hAbs : |x| ≤ 1 => h (abs_le.mp hAbs)).le
    exact hx (by simp [g, (smoothFlatCutoff_eq_zero_iff _).mpr hOut])
  have hC : Continuous (fun x => ‖iteratedFDeriv ℝ j g x‖) :=
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).norm
  obtain ⟨x₀, hx₀⟩ := hC.exists_forall_ge_of_hasCompactSupport ((hSupp.iteratedFDeriv j).norm)
  refine ⟨‖iteratedFDeriv ℝ j g x₀‖, norm_nonneg _, fun x => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hx₀ x

private theorem iteratedFDeriv_bound_on_compact {a : E → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {K : Set E} (hK : IsCompact K) (j : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ y ∈ K, ‖iteratedFDeriv ℝ j a y‖ ≤ B := by
  have hC : Continuous (fun y => ‖iteratedFDeriv ℝ j a y‖) :=
    (ha.continuous_iteratedFDeriv (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).norm
  obtain ⟨B, hB⟩ := (hK.image hC).bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun y hy => (hB (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩

private theorem exists_parametricBorel_radius [ProperSpace E] {a : E → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ε ≤ r ∧ ∀ j < n, ∀ k ≤ n, ∀ x y, y ∈ closedBall (0 : E) (n : ℝ) →
      ‖iteratedFDeriv ℝ k a y‖ * |iteratedDeriv j (borelJetTerm 1 n ε) x| ≤ (1 / 4 : ℝ) ^ n := by
  choose A hA0 hA using fun k => iteratedFDeriv_bound_on_compact ha (isCompact_closedBall (0 : E) (n : ℝ)) k
  choose B hB0 hB using fun j => abs_iteratedDeriv_profile_bound n j
  let U := ∑ i ∈ Finset.range (n + 1), A i
  let V := ∑ i ∈ Finset.range n, B i
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => hA0 i
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => hB0 i
  let C := |1 / (n.factorial : ℝ)| * V * U
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (abs_nonneg _) hV) hU
  let δ := (1 / 4 : ℝ) ^ n / (C + 1)
  have hDen : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos (pow_pos (by norm_num) _) hDen
  let ε := min r (min 1 δ)
  have hε : 0 < ε := lt_min hr (lt_min zero_lt_one hδ)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hBudget : C * ε ≤ (1 / 4 : ℝ) ^ n := by
    calc
      _ ≤ (C + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_left hεδ hDen.le
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hDen.ne']
  refine ⟨ε, hε, min_le_left _ _, fun j hj k hk x y hy => ?_⟩
  have hA' : ‖iteratedFDeriv ℝ k a y‖ ≤ U :=
    (hA k y hy).trans (Finset.single_le_sum (fun i _ => hA0 i) (Finset.mem_range_succ_iff.mpr hk))
  have hB' : |iteratedDeriv j (fun t : ℝ => t ^ n * smoothFlatCutoff t) (x / ε)| ≤ V :=
    (hB j _).trans (Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_range.mpr hj))
  have hPow : ε ^ (n - j) ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε1 (show 1 ≤ n - j by omega)
  rw [iteratedDeriv_borelJetTerm_of_le 1 hj.le hε, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
  calc
    _ ≤ U * (|1 / (n.factorial : ℝ)| * ε ^ (n - j) * V) := by gcongr
    _ = C * ε ^ (n - j) := by dsimp [C]; ring
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hPow hC
    _ ≤ (1 / 4 : ℝ) ^ n := hBudget

private theorem norm_iteratedFDeriv_comp_unit {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (L : P →L[ℝ] Q) (hL : ‖L‖ ≤ 1)
    {f : Q → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private theorem norm_parametricBorelJetTerm_iteratedFDeriv_le {a : E → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (n k : ℕ) (ε : ℝ) (p : ℝ × E) :
    ‖iteratedFDeriv ℝ k (parametricBorelJetTerm a n ε) p‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i a p.2‖ *
        |iteratedDeriv (k - i) (borelJetTerm 1 n ε) p.1| := by
  let g := borelJetTerm 1 n ε
  have hg := contDiff_borelUnitTerm n ε
  let L := ContinuousLinearMap.snd ℝ ℝ E
  let R := ContinuousLinearMap.fst ℝ ℝ E
  have hLE (m : ℕ) := norm_iteratedFDeriv_comp_unit L (ContinuousLinearMap.norm_snd_le ℝ ℝ E) ha m p
  have hRE (m : ℕ) := norm_iteratedFDeriv_comp_unit R (ContinuousLinearMap.norm_fst_le ℝ ℝ E) hg m p
  change ‖iteratedFDeriv ℝ k (fun p => (a ∘ L) p * (g ∘ R) p) p‖ ≤ _
  refine (norm_iteratedFDeriv_mul_le (ha.comp L.contDiff) (hg.comp R.contDiff) p
    (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hLE i) (Nat.cast_nonneg _)) (hRE (k - i))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- The separated term's actual iterated parameter derivative after `j`
derivatives in the real coordinate. -/
theorem iteratedFDeriv_parametricBorelJetTerm {a : E → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (n j k : ℕ) (ε x : ℝ) (y : E) :
    iteratedFDeriv ℝ k (fun v => iteratedDeriv j (fun t => parametricBorelJetTerm a n ε (t, v)) x) y =
      iteratedDeriv j (borelJetTerm 1 n ε) x • iteratedFDeriv ℝ k a y := by
  simp only [parametricBorelJetTerm, iteratedDeriv_const_mul_field]
  let t := iteratedDeriv j (borelJetTerm 1 n ε) x
  have hK : ContDiffAt ℝ k a y := (ha.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
  change iteratedFDeriv ℝ k (fun v => a v * t) y = _
  exact (show (fun v => a v * t) = fun v => t • a v by funext v; rw [smul_eq_mul, mul_comm]) ▸
    iteratedFDeriv_const_smul_apply' hK

/-- Radii chosen on the expanding parameter balls control all lower joint
derivatives, and the separate real and parameter orders in the source estimate. -/
theorem exists_parametricBorelJetRadii [ProperSpace E] (a : ℕ → E → ℝ)
    (ha : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (a n)) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ r) ∧
      (∀ (n k : ℕ), k < n → ∀ x y, y ∈ closedBall (0 : E) (n : ℝ) →
        ‖iteratedFDeriv ℝ k (parametricBorelJetTerm (a n) n (ε n)) (x, y)‖ ≤ (1 / 2 : ℝ) ^ n) ∧
      (∀ (n j : ℕ), j < n → ∀ k ≤ n, ∀ x y, y ∈ closedBall (0 : E) (n : ℝ) →
        ‖iteratedFDeriv ℝ k (fun v => iteratedDeriv j
          (fun t => parametricBorelJetTerm (a n) n (ε n) (t, v)) x) y‖ ≤ (1 / 2 : ℝ) ^ n) := by
  choose ε hε hεr hSep using fun n => exists_parametricBorel_radius (ha n) n hr
  refine ⟨ε, fun n => ⟨hε n, hεr n⟩, ?_, ?_⟩
  · intro n k hk x y hy
    refine (norm_parametricBorelJetTerm_iteratedFDeriv_le (ha n) n k (ε n) (x, y)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (1 / 4 : ℝ) ^ n := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range_succ_iff.mp hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hSep n (k - i) ((Nat.sub_le _ _).trans_lt hk) i (hi'.trans hk.le) x y hy) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ n := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      _ ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) (by positivity)
      _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  · intro n j hj k hk x y hy
    rw [iteratedFDeriv_parametricBorelJetTerm (ha n), norm_smul, Real.norm_eq_abs, mul_comm]
    exact (hSep n j hj k hk x y hy).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) n)

private theorem norm_iteratedFDeriv_parametricBorelJetTerm_bound [ProperSpace E]
    {a : E → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (n k : ℕ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ p : ℝ × E, p.2 ∈ closedBall 0 R →
      ‖iteratedFDeriv ℝ k (parametricBorelJetTerm a n ε) p‖ ≤ B := by
  let f := parametricBorelJetTerm a n ε
  have hSupport : tsupport f ⊆ Prod.fst ⁻¹' Icc (-ε) ε := by
    refine closure_minimal ?_ (isClosed_Icc.preimage continuous_fst)
    intro p hp
    by_contra hOut
    have hεx : ε ≤ |p.1| :=
      (lt_of_not_ge fun h : |p.1| ≤ ε => hOut (abs_le.mp h)).le
    exact hp (by simp [f, parametricBorelJetTerm, borelUnitTerm_eq_zero hε hεx])
  have hCont : Continuous (fun p => ‖iteratedFDeriv ℝ k f p‖) :=
    ((contDiff_parametricBorelJetTerm ha n ε).continuous_iteratedFDeriv
      (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).norm
  have hCompact : IsCompact (Icc (-ε) ε ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := (hCompact.image hCont).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun p hp => ?_⟩
  by_cases hx : p.1 ∈ Icc (-ε) ε
  · exact (hB (mem_image_of_mem _ ⟨hx, hp⟩)).trans (le_max_right _ _)
  · have hz : iteratedFDeriv ℝ k f p = 0 :=
      by by_contra h; exact hx (hSupport (support_iteratedFDeriv_subset k h))
    rw [hz, norm_zero]
    exact le_max_left _ _

private theorem exists_summable_bound_of_tail {Y : Type*} {w : ℕ → ℝ → Y → ℝ} {K : Set Y}
    (hBound : ∀ n, ∃ B, ∀ x y, y ∈ K → w n x y ≤ B)
    (hTail : ∃ N : ℕ, ∀ n ≥ N, ∀ x y, y ∈ K → w n x y ≤ (1 / 2 : ℝ) ^ n) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n x y, y ∈ K → w n x y ≤ v n := by
  choose B hB using hBound
  obtain ⟨N, hN⟩ := hTail
  let v (n : ℕ) := if N ≤ n then (1 / 2 : ℝ) ^ n else B n
  refine ⟨v, ?_, fun n x y hy => ?_⟩
  · refine (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    change ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n = v n
    exact eventually_atTop.mpr ⟨N, fun n hn => by simp only [v, if_pos hn]⟩
  · by_cases hn : N ≤ n
    · simpa only [v, if_pos hn] using hN n hn x y hy
    · simpa only [v, if_neg hn] using hB n x y hy

/-- On any compact parameter set the joint derivative series at a fixed
order has a uniform summable majorant, uniform also in the real coordinate. -/
theorem parametricBorelJetTerm_joint_summable_bounds [ProperSpace E]
    (a : ℕ → E → ℝ) (ha : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (a n)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hTail : ∀ (n k : ℕ), k < n → ∀ x y, y ∈ closedBall (0 : E) (n : ℝ) →
      ‖iteratedFDeriv ℝ k (parametricBorelJetTerm (a n) n (ε n)) (x, y)‖ ≤ (1 / 2 : ℝ) ^ n)
    {K : Set E} (hK : IsCompact K) (k : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n x y, y ∈ K →
      ‖iteratedFDeriv ℝ k (parametricBorelJetTerm (a n) n (ε n)) (x, y)‖ ≤ v n := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  refine exists_summable_bound_of_tail (fun n => ?_) ⟨max (k + 1) m, fun n hn x y hy => ?_⟩
  · obtain ⟨B, _, hB⟩ := norm_iteratedFDeriv_parametricBorelJetTerm_bound (ha n) n k (hε n) R
    exact ⟨B, fun x y hy => hB (x, y) (hR hy)⟩
  · have hk : k < n := (Nat.lt_succ_self k).trans_le ((le_max_left _ _).trans hn)
    have hmn : m ≤ n := (le_max_right _ _).trans hn
    exact hTail n k hk x y (closedBall_subset_closedBall (hm.trans (by exact_mod_cast hmn)) (hR hy))

/-- At any fixed orders in the two variables, the mixed derivative series has
a uniform summable majorant on each compact parameter set. -/
theorem parametricBorelJetTerm_mixed_summable_bounds
    (a : ℕ → E → ℝ) (ha : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (a n)) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hTail : ∀ (n j : ℕ), j < n → ∀ k ≤ n, ∀ x y, y ∈ closedBall (0 : E) (n : ℝ) →
      ‖iteratedFDeriv ℝ k (fun v => iteratedDeriv j
        (fun t => parametricBorelJetTerm (a n) n (ε n) (t, v)) x) y‖ ≤ (1 / 2 : ℝ) ^ n)
    {K : Set E} (hK : IsCompact K) (j k : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n x y, y ∈ K →
      ‖iteratedFDeriv ℝ k (fun z => iteratedDeriv j
        (fun t => parametricBorelJetTerm (a n) n (ε n) (t, z)) x) y‖ ≤ v n := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  refine exists_summable_bound_of_tail (fun n => ?_) ⟨max (j + 1) (max k m), fun n hn x y hy => ?_⟩
  · obtain ⟨A, hA0, hA⟩ := iteratedFDeriv_bound_on_compact (ha n) hK k
    obtain ⟨B, _, hB⟩ := abs_iteratedDeriv_profile_bound n j
    let c := |1 / (n.factorial : ℝ)| * (ε n) ^ ((n : ℤ) - j)
    have hc : 0 ≤ c := mul_nonneg (abs_nonneg _) (zpow_nonneg (hε n).le _)
    refine ⟨(c * B) * A, fun x y hy => ?_⟩
    rw [iteratedFDeriv_parametricBorelJetTerm (ha n), norm_smul, Real.norm_eq_abs,
      iteratedDeriv_borelJetTerm 1 n j (hε n), abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg (hε n).le _)]
    change (c * |iteratedDeriv j (fun t : ℝ => t ^ n * smoothFlatCutoff t) (x / ε n)|) * _ ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _) hc) (hA y hy)
      (norm_nonneg _) (mul_nonneg hc ((abs_nonneg _).trans (hB (x / ε n))))
  · have hj : j < n := (Nat.lt_succ_self j).trans_le ((le_max_left _ _).trans hn)
    have hkm : max k m ≤ n := (le_max_right _ _).trans hn
    have hmn : m ≤ n := (le_max_right _ _).trans hkm
    exact hTail n j hj k ((le_max_left _ _).trans hkm) x y
      (closedBall_subset_closedBall (hm.trans (by exact_mod_cast hmn)) (hR hy))

private theorem hasFDerivAt_iteratedFDeriv_tsum_on {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : ℕ → P → ℝ} {s : Set P} (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hs : IsOpen s) (hConn : IsPreconnected s) {v : ℕ → ℕ → ℝ}
    (hSumm : ∀ k, Summable (v k)) (hBound : ∀ k n x, x ∈ s → ‖iteratedFDeriv ℝ k (f n) x‖ ≤ v k n)
    {k : ℕ} (hEq : EqOn (iteratedFDeriv ℝ k (fun z => ∑' n, f n z))
      (fun z => ∑' n, iteratedFDeriv ℝ k (f n) z) s) {x : P} (hx : x ∈ s) :
    HasFDerivAt (iteratedFDeriv ℝ k (fun z => ∑' n, f n z))
      (∑' n, fderiv ℝ (iteratedFDeriv ℝ k (f n)) x) x := by
  have hDiff (n : ℕ) (z : P) : HasFDerivAt (iteratedFDeriv ℝ k (f n))
      (fderiv ℝ (iteratedFDeriv ℝ k (f n)) z) z := by
    have hk : (k : WithTop ℕ∞) < (⊤ : ℕ∞) := by exact_mod_cast ENat.coe_lt_top k
    exact ((hf n).differentiable_iteratedFDeriv hk).differentiableAt.hasFDerivAt
  have hBound' (n : ℕ) (z : P) (hz : z ∈ s) :
      ‖fderiv ℝ (iteratedFDeriv ℝ k (f n)) z‖ ≤ v (k + 1) n := by
    rw [fderiv_iteratedFDeriv, comp_apply, LinearIsometryEquiv.norm_map]
    exact hBound _ _ _ hz
  have hAt : Summable (fun n => iteratedFDeriv ℝ k (f n) x) :=
    .of_norm_bounded (hSumm k) fun n => hBound k n x hx
  exact (hasFDerivAt_tsum_of_isPreconnected (hSumm (k + 1)) hs hConn
    (fun n z _ => hDiff n z) hBound' hx hAt hx).congr_of_eventuallyEq
      (hEq.eventuallyEq_of_mem (hs.mem_nhds hx))

private theorem iteratedFDeriv_tsum_eqOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : ℕ → P → ℝ} {s : Set P} (hf : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n))
    (hs : IsOpen s) (hConn : IsPreconnected s) {v : ℕ → ℕ → ℝ}
    (hSumm : ∀ k, Summable (v k)) (hBound : ∀ k n x, x ∈ s → ‖iteratedFDeriv ℝ k (f n) x‖ ≤ v k n)
    (k : ℕ) : EqOn (iteratedFDeriv ℝ k (fun z => ∑' n, f n z))
      (fun z => ∑' n, iteratedFDeriv ℝ k (f n) z) s := by
  induction k with
  | zero =>
    intro x _
    simp only [iteratedFDeriv_zero_eq_comp, comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ P ℝ).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    intro x hx
    have hDeriv := hasFDerivAt_iteratedFDeriv_tsum_on hf hs hConn hSumm hBound ih hx
    rw [iteratedFDeriv_succ_eq_comp_left, comp_apply, hDeriv.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => P) ℝ).symm.toContinuousLinearEquiv.map_tsum

private theorem iteratedDeriv_slice_eq_apply {F : ℝ × E → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (j : ℕ) (x : ℝ) (y : E) :
    iteratedDeriv j (fun t => F (t, y)) x =
      iteratedFDeriv ℝ j F (x, y) (fun _ => (1, 0)) := by
  let L := ContinuousLinearMap.inl ℝ ℝ E
  let g : ℝ × E → ℝ := fun p => F (p + (0, y))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hF.comp (contDiff_id.add contDiff_const)
  have hEq : (fun t => F (t, y)) = g ∘ L := by funext t; simp [g, L]
  rw [iteratedDeriv_eq_iteratedFDeriv, hEq,
    L.iteratedFDeriv_comp_right hg x (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞)),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ j (fun p => F (p + (0, y))) (L x) (fun _ => L 1) = _
  rw [iteratedFDeriv_comp_add_right]
  simp [L]

omit [NormedSpace ℝ E] in
private theorem tsupport_parametricBorelJetTerm_subset {a : E → ℝ} {n : ℕ} {ε r : ℝ}
    (hε : 0 < ε) (hr : ε ≤ r) : tsupport (parametricBorelJetTerm a n ε) ⊆ Prod.fst ⁻¹' Icc (-r) r := by
  refine closure_minimal ?_ (isClosed_Icc.preimage continuous_fst)
  intro p hp
  by_contra hOut
  have hOut' : r < |p.1| := lt_of_not_ge (fun h => hOut (abs_le.mp h))
  exact hp (by simp [parametricBorelJetTerm, borelUnitTerm_eq_zero hε (hr.trans hOut'.le)])

/-- Borel's theorem with smooth parameters. In particular it applies to
`E = EuclideanSpace ℝ (Fin d)` for every finite `d`. A single compact set
contains the support of every real slice. The chosen series has summable
joint derivative majorants on every compact parameter set. -/
theorem exists_parametricBorelSmoothJet [ProperSpace E]
    (a : ℕ → E → ℝ) (ha : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (a n)) {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    ∃ F : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ s ∧ ∀ y, tsupport (fun x => F (x, y)) ⊆ K) ∧
      (∀ y n, iteratedDeriv n (fun x => F (x, y)) 0 = a n y) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ F = (fun p => ∑' n, parametricBorelJetTerm (a n) n (ε n) p) ∧
        (∀ K : Set E, IsCompact K → ∀ k, ∃ v : ℕ → ℝ, Summable v ∧ ∀ n x y, y ∈ K →
          ‖iteratedFDeriv ℝ k (parametricBorelJetTerm (a n) n (ε n)) (x, y)‖ ≤ v n) ∧
        (∀ K : Set E, IsCompact K → ∀ j k, ∃ v : ℕ → ℝ, Summable v ∧ ∀ n x y, y ∈ K →
          ‖iteratedFDeriv ℝ k (fun z => iteratedDeriv j
            (fun t => parametricBorelJetTerm (a n) n (ε n) (t, z)) x) y‖ ≤ v n) ∧
        (∀ p k, iteratedFDeriv ℝ k F p = ∑' n, iteratedFDeriv ℝ k (parametricBorelJetTerm (a n) n (ε n)) p) ∧
        ∀ (n j : ℕ), j < n → ∀ k ≤ n, ∀ x y, y ∈ closedBall (0 : E) (n : ℝ) →
          ‖iteratedFDeriv ℝ k (fun z => iteratedDeriv j
            (fun t => parametricBorelJetTerm (a n) n (ε n) (t, z)) x) y‖ ≤ (1 / 2 : ℝ) ^ n := by
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp hs
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hInterval : Icc (-r) r ⊆ s := by
    intro x hx
    apply hBall
    rw [Metric.mem_ball, Real.dist_0_eq_abs]
    exact (abs_le.mpr hx).trans_lt (half_lt_self hR)
  obtain ⟨ε, hεr, hJoint, hMixed⟩ := exists_parametricBorelJetRadii a ha hr
  have hε n := (hεr n).1
  let f (n : ℕ) := parametricBorelJetTerm (a n) n (ε n)
  let F (p : ℝ × E) : ℝ := ∑' n, f n p
  have hf n := contDiff_parametricBorelJetTerm (ha n) n (ε n)
  have hCompactJoint (K : Set E) (hK : IsCompact K) (k : ℕ) :=
    parametricBorelJetTerm_joint_summable_bounds a ha ε hε hJoint hK k
  have hCompactMixed (K : Set E) (hK : IsCompact K) (j k : ℕ) :=
    parametricBorelJetTerm_mixed_summable_bounds a ha ε hε hMixed hK j k
  let slab (R : ℝ) : Set (ℝ × E) := univ ×ˢ ball 0 R
  have hOpen R : IsOpen (slab R) := isOpen_univ.prod isOpen_ball
  have hConn R : IsPreconnected (slab R) := isPreconnected_univ.prod (convex_ball _ _).isPreconnected
  have hMaj (R : ℝ) (k : ℕ) : ∃ v : ℕ → ℝ, Summable v ∧
      ∀ n p, p ∈ slab R → ‖iteratedFDeriv ℝ k (f n) p‖ ≤ v n := by
    obtain ⟨v, hv, hV⟩ := hCompactJoint _ (isCompact_closedBall (0 : E) R) k
    exact ⟨v, hv, fun n p hp => hV n p.1 p.2 (ball_subset_closedBall hp.2)⟩
  choose v hSumm hBound using hMaj
  have hTermwise (R : ℝ) (k : ℕ) := iteratedFDeriv_tsum_eqOn hf (hOpen R) (hConn R)
    (hSumm R) (hBound R) k
  have hSlab (p : ℝ × E) : p ∈ slab (‖p.2‖ + 1) := by
    refine ⟨mem_univ _, mem_ball.mpr ?_⟩
    rw [dist_zero_right]
    exact lt_add_of_pos_right _ zero_lt_one
  have hDiff (k : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ k F) := by
    intro p
    let R := ‖p.2‖ + 1
    exact (hasFDerivAt_iteratedFDeriv_tsum_on hf (hOpen R) (hConn R) (hSumm R) (hBound R)
      (hTermwise R k) (hSlab p)).differentiableAt
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_iff_continuous_differentiable.mpr
    ⟨fun k _ => (hDiff k).continuous, fun k _ => hDiff k⟩
  refine ⟨F, hF, ⟨Icc (-r) r, isCompact_Icc, hInterval, ?_⟩, ?_,
    ε, hε, rfl, hCompactJoint, hCompactMixed, ?_, hMixed⟩
  · intro y
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    by_contra hOut
    have hZero (n : ℕ) : f n (x, y) = 0 := by
      by_contra hn
      exact hOut (tsupport_parametricBorelJetTerm_subset (hε n) (hεr n).2 (subset_closure hn))
    exact hx (by simp only [F, hZero, tsum_zero])
  · intro y j
    let p : ℝ × E := (0, y)
    let R := ‖y‖ + 1
    have hEval := (hTermwise R j) (hSlab p)
    have hSummAt : Summable (fun n => iteratedFDeriv ℝ j (f n) p) :=
      .of_norm_bounded (hSumm R j) fun n => hBound R j n p (hSlab p)
    rw [iteratedDeriv_slice_eq_apply hF, hEval, ContinuousMultilinearMap.tsum_eval hSummAt]
    calc
      _ = ∑' n, if j = n then a n y else 0 := by
        refine tsum_congr fun n => ?_
        rw [← iteratedDeriv_slice_eq_apply (hf n)]
        have hTerm : (fun t => f n (t, y)) = borelJetTerm (a n y) n (ε n) := by
          funext t
          simp only [f, parametricBorelJetTerm, borelJetTerm, div_eq_mul_inv, one_mul]
          ring
        rw [hTerm, iteratedDeriv_borelJetTerm_zero _ _ _ (hε n)]
      _ = a j y := by rw [tsum_eq_single j (fun n hne => if_neg hne.symm), if_pos rfl]
  · intro p j
    exact (hTermwise (‖p.2‖ + 1) j) (hSlab p)

end MathLibrary.Analysis
