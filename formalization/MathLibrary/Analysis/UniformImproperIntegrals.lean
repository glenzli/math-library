import MathLibrary.Analysis.CalculusExamples
import MathLibrary.Analysis.DarbouxProperties
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Tail criteria for Darboux improper integrals -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

open Darboux (IntegrableOn orientedIntegral orientedIntegral_eq_intervalIntegral_of_continuousOn)

private theorem tail_eq_difference_of_cutoffs {u : ℝ → ℝ} {a A B : ℝ}
    (hu : ∀ R > a, IntegrableOn u a R) (ha : a ≤ A) (hAB : A ≤ B) :
    orientedIntegral u A B = orientedIntegral u a B - orientedIntegral u a A := by
  let R := max B (a + 1)
  have hR : a < R := (lt_add_of_pos_right a zero_lt_one).trans_le (le_max_right _ _)
  have hBR : B ≤ R := le_max_left _ _
  have he := Darboux.orientedIntegral_add (hu R hR) ⟨le_rfl, hR.le⟩
    ⟨ha, hAB.trans hBR⟩ ⟨ha.trans hAB, hBR⟩
  linarith

/-- The Darboux improper integral exists exactly when every sufficiently
late ordered tail has arbitrarily small integral. -/
theorem darboux_improper_tail_cauchy {u : ℝ → ℝ} {a : ℝ}
    (hu : ∀ R > a, IntegrableOn u a R) :
    (∃ L, HasTailImproperIntegral u a L) ↔
      ∀ ε > (0 : ℝ), ∃ A₀ ≥ a, ∀ A ≥ A₀, ∀ B ≥ A, |orientedIntegral u A B| < ε := by
  have hc : (∃ L, HasTailImproperIntegral u a L) ↔
      CauchySeq (fun R : ℝ ↦ orientedIntegral u a R) := by
    change (∃ L, HasTailImproperIntegral u a L) ↔ Cauchy (map (orientedIntegral u a) atTop)
    rw [cauchy_map_iff_exists_tendsto]
    exact ⟨fun ⟨L, _, hL⟩ ↦ ⟨L, hL⟩, fun ⟨L, hL⟩ ↦ ⟨L, hu, hL⟩⟩
  rw [hc, Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨max a N, le_max_left _ _, fun A hA B hB ↦ ?_⟩
    have hga : a ≤ A := (le_max_left _ _).trans hA
    have hgN : N ≤ A := (le_max_right _ _).trans hA
    rw [tail_eq_difference_of_cutoffs hu hga hB, ← Real.dist_eq]
    exact hN B (hgN.trans hB) A hgN
  · intro h ε hε
    obtain ⟨N, hN, hn⟩ := h ε hε
    refine ⟨N, fun A hA B hB ↦ ?_⟩
    rcases le_total B A with hBA | hAB
    · simpa only [Real.dist_eq, ← tail_eq_difference_of_cutoffs hu (hN.trans hB) hBA] using hn B hB A hBA
    · rw [dist_comm, Real.dist_eq, ← tail_eq_difference_of_cutoffs hu (hN.trans hA) hAB]
      exact hn A hA B hAB

/-- Pointwise absolute domination bounds the absolute Darboux integral,
without continuity assumptions on either integrand. -/
theorem darboux_integral_abs_le_of_domination {u v : ℝ → ℝ} {a b : ℝ}
    (hu : IntegrableOn u a b) (hv : IntegrableOn v a b) (hdom : ∀ t ∈ Icc a b, |u t| ≤ v t) :
    |orientedIntegral u a b| ≤ orientedIntegral v a b := by
  open Darboux in
  have hup : lowerIntegral u a b ≤ lowerIntegral v a b :=
    lowerIntegral_mono hu hv (fun t ht ↦ (le_abs_self _).trans (hdom t ht))
  have hlow : -Darboux.lowerIntegral u a b ≤ Darboux.lowerIntegral v a b := by
    open Darboux in
    rw [hv.2.2.2]
    haveI : Nonempty (Partition a b) := Partition.nonempty_of_le hu.1
    apply le_csInf (range_nonempty _)
    rintro _ ⟨P, rfl⟩
    have hcell (J : Cell) (hJ : J ∈ P.cells) : -cellInf u J ≤ cellSup v J := by
      apply neg_le.mpr
      have hnonempty : (u '' closedCell J).Nonempty := (nonempty_Icc.mpr (J.lower_le_upper 0)).image u
      apply le_csInf hnonempty
      rintro _ ⟨t, ht, rfl⟩
      have hb : v t ≤ cellSup v J := le_cellSup (hv.2.2.1.mono (image_mono (P.closedCell_subset hJ))) ht
      exact neg_le.mp ((neg_le_abs _).trans ((hdom t (P.closedCell_subset hJ ht)).trans hb))
    have hp : -lowerSum u P ≤ upperSum v P := by
      rw [lowerSum, upperSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun J hJ ↦ ?_
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (hcell J hJ) (width_nonneg J)
    exact (neg_le_neg (integrals_between_sums P hu.2.1 hu.2.2.1).1).trans hp
  rw [Darboux.orientedIntegral_of_le hu.1, Darboux.orientedIntegral_of_le hu.1]
  exact abs_le.mpr ⟨neg_le.mp hlow, hup⟩

/-- Integral comparison on finite intervals extends to the Darboux tail.
Taking the dominator to be the absolute value gives absolute convergence. -/
theorem darboux_improper_comparison {u v : ℝ → ℝ} {a L : ℝ}
    (hu : ∀ R > a, IntegrableOn u a R) (hv : HasTailImproperIntegral v a L)
    (hdom : ∀ x ≥ a, |u x| ≤ v x) : ∃ C, HasTailImproperIntegral u a C := by
  apply (darboux_improper_tail_cauchy hu).mpr
  intro ε hε
  obtain ⟨R₀, hR₀, htail⟩ := (darboux_improper_tail_cauchy hv.1).mp ⟨L, hv⟩ ε hε
  refine ⟨R₀, hR₀, fun A hA B hB ↦ ?_⟩
  let R := max B (a + 1)
  have hR : a < R := (lt_add_of_pos_right a zero_lt_one).trans_le (le_max_right _ _)
  have hAB : a ≤ A := hR₀.trans hA
  have hBR : B ≤ R := le_max_left _ _
  have huAB := (hu R hR).restrict hAB hB hBR
  have hvAB := (hv.1 R hR).restrict hAB hB hBR
  exact (darboux_integral_abs_le_of_domination huAB hvAB (fun x hx ↦ hdom x (hAB.trans hx.1))).trans_lt
    ((le_abs_self _).trans_lt (htail A hA B hB))

/-- A bounded primitive and a nonincreasing positive weight tending to
zero give a convergent Darboux improper integral, with tail `2 M g(A)`. -/
theorem darboux_oscillatory_improper_tail {h H g : ℝ → ℝ} {a M : ℝ}
    (hh : ContinuousOn h (Ici a))
    (hH : ∀ x ∈ Ici a, HasDerivWithinAt H (h x) (Ici a) x)
    (hbound : ∀ x ≥ a, |H x| ≤ M) (hg : ContDiffOn ℝ 1 g (Ici a))
    (hMono : AntitoneOn g (Ici a)) (hgn : ∀ x ≥ a, 0 ≤ g x)
    (hlim : Tendsto g atTop (𝓝 0)) :
    (∀ A ≥ a, ∀ B ≥ A, |orientedIntegral (fun t ↦ g t * h t) A B| ≤ 2 * M * g A) ∧
      ∃ L, HasTailImproperIntegral (fun t ↦ g t * h t) a L := by
  let D := derivWithin g (Ici a)
  have hM : 0 ≤ M := (abs_nonneg (H a)).trans (hbound a le_rfl)
  have hD : ContinuousOn D (Ici a) := hg.continuousOn_derivWithin (uniqueDiffOn_Ici _) le_rfl
  have hgd (t : ℝ) (ht : t ∈ Ici a) : HasDerivWithinAt g (D t) (Ici a) t :=
    ((hg t ht).differentiableWithinAt (by decide)).hasDerivWithinAt
  have hnegD (t : ℝ) : D t ≤ 0 := hMono.derivWithin_nonpos
  have hHC : ContinuousOn H (Ici a) := fun t ht ↦ (hH t ht).continuousWithinAt
  have hprod : ContinuousOn (fun t ↦ g t * h t) (Ici a) := hg.continuousOn.mul hh
  have htail (A : ℝ) (hA : a ≤ A) (B : ℝ) (hAB : A ≤ B) :
      |orientedIntegral (fun t ↦ g t * h t) A B| ≤ 2 * M * g A := by
    have hsub : uIcc A B ⊆ Ici a := by
      rw [uIcc_of_le hAB]
      exact fun _ hx ↦ hA.trans hx.1
    have hDint : IntervalIntegrable D volume A B := (hD.mono hsub).intervalIntegrable
    have hhInt : IntervalIntegrable h volume A B := (hh.mono hsub).intervalIntegrable
    have hFTC : ∫ x in A..B, D x = g B - g A :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hAB
        (hg.continuousOn.mono (uIcc_of_le hAB ▸ hsub))
        (fun t ht ↦ (hgd t (hA.trans ht.1.le)).mono (fun _ hx ↦ (hA.trans ht.1.le).trans hx.le)) hDint
    have hparts : ∫ t in A..B, g t * h t =
        g B * H B - g A * H A - ∫ t in A..B, D t * H t :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (fun t ht ↦ (hgd t (hsub ht)).mono hsub) (fun t ht ↦ (hH t (hsub ht)).mono hsub) hDint hhInt
    have hminor : |∫ t in A..B, D t * H t| ≤ M * (g A - g B) := by
      have hleft : IntervalIntegrable (fun t ↦ |D t * H t|) volume A B :=
        ((hD.mul hHC).abs.mono hsub).intervalIntegrable
      have hright : IntervalIntegrable (fun t ↦ M * (-D t)) volume A B :=
        ((continuousOn_const.mul hD.neg).mono hsub).intervalIntegrable
      calc
        |∫ t in A..B, D t * H t| ≤ ∫ t in A..B, |D t * H t| :=
          intervalIntegral.abs_integral_le_integral_abs hAB
        _ ≤ ∫ t in A..B, M * (-D t) := by
          apply intervalIntegral.integral_mono_on hAB hleft hright
          intro t ht
          rw [abs_mul, abs_of_nonpos (hnegD t), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hbound t (hA.trans ht.1)) (neg_nonneg.mpr (hnegD t))
        _ = M * (g A - g B) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hFTC, neg_sub]
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (hprod.mono hsub), hparts]
    calc
      _ ≤ |g B * H B - g A * H A| + |∫ t in A..B, D t * H t| := abs_sub _ _
      _ ≤ (|g B * H B| + |g A * H A|) + M * (g A - g B) := add_le_add (abs_sub _ _) hminor
      _ ≤ (g B * M + g A * M) + M * (g A - g B) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hgn B (hA.trans hAB)), abs_of_nonneg (hgn A hA)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hbound B (hA.trans hAB))
          (hgn B (hA.trans hAB))) (mul_le_mul_of_nonneg_left (hbound A hA) (hgn A hA))) le_rfl
      _ = 2 * M * g A := by ring
  refine ⟨htail, (darboux_improper_tail_cauchy (fun R hR ↦
    Darboux.integrableOn_of_continuousOn hR.le (hprod.mono fun _ hx ↦ hx.1))).mpr ?_⟩
  intro ε hε
  have hden : 0 < 2 * M + 1 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (div_pos hε hden)))
  refine ⟨max a N, le_max_left _ _, fun A hA B hB ↦ ?_⟩
  have haA := (le_max_left a N).trans hA
  have hnA := (le_max_right a N).trans hA
  calc
    _ ≤ 2 * M * g A := htail A haA B hB
    _ ≤ (2 * M + 1) * g A := mul_le_mul_of_nonneg_right (by linarith) (hgn A haA)
    _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hden).mp (hN A hnA)

private theorem continuous_darboux_cutoff {u : ℝ → ℝ → ℝ} {J : Set ℝ} {a R : ℝ}
    (hJoint : ContinuousOn (Function.uncurry u) (J ×ˢ Ici a)) (hR : a ≤ R) :
    ContinuousOn (fun t ↦ orientedIntegral (u t) a R) J := by
  let clamp (t : J) (x : ℝ) := u t (max a x)
  have hclamp : Continuous (Function.uncurry clamp) :=
    hJoint.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.max continuous_snd)) (fun t ↦ by
        change ((t.1 : ℝ), max a t.2) ∈ J ×ˢ Ici a
        exact ⟨t.1.2, mem_Ici.mpr (le_max_left a t.2)⟩)
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hclamp a R
  apply continuousOn_iff_continuous_restrict.mpr
  convert hI using 1
  funext t
  have hu : ContinuousOn (u t) (uIcc a R) := by
    rw [uIcc_of_le hR]
    exact hJoint.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨t.property, hx.1⟩)
  rw [show J.restrict (fun t ↦ orientedIntegral (u t) a R) t = orientedIntegral (u t) a R from rfl,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hu]
  refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
  rw [uIcc_of_le hR] at hx
  change u t x = u t (max a x)
  rw [max_eq_right hx.1]

/-- A common tail bound for jointly continuous integrands gives uniform
convergence of the actual Darboux truncations and continuity of the limit. -/
theorem uniform_darboux_tail_continuity {u : ℝ → ℝ → ℝ} {J : Set ℝ} {a : ℝ}
    (hJoint : ContinuousOn (Function.uncurry u) (J ×ˢ Ici a))
    (hTail : ∀ ε > (0 : ℝ), ∃ A₀ ≥ a, ∀ t ∈ J, ∀ A ≥ A₀, ∀ B ≥ A,
      |orientedIntegral (u t) A B| < ε) :
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasTailImproperIntegral (u t) a (F t)) ∧
      TendstoUniformlyOn (fun R t ↦ orientedIntegral (u t) a R) F atTop J ∧ ContinuousOn F J := by
  classical
  have hlocal (t : ℝ) (ht : t ∈ J) (R : ℝ) (hR : a < R) : IntegrableOn (u t) a R := by
    refine Darboux.integrableOn_of_continuousOn hR.le ?_
    exact hJoint.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨ht, hx.1⟩)
  have hExists (t : ℝ) : ∃ L, t ∈ J → HasTailImproperIntegral (u t) a L := by
    by_cases ht : t ∈ J
    · obtain ⟨L, hL⟩ := (darboux_improper_tail_cauchy (hlocal t ht)).mpr (fun ε hε ↦ by
        obtain ⟨A₀, ha₀, hh⟩ := hTail ε hε
        exact ⟨A₀, ha₀, hh t ht⟩)
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨0, fun h ↦ (ht h).elim⟩
  choose F hF using hExists
  have hUnif : TendstoUniformlyOn (fun R t ↦ orientedIntegral (u t) a R) F atTop J := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨A₀, ha₀, hA₀⟩ := hTail (ε / 2) (by positivity)
    refine eventually_atTop.mpr ⟨A₀, fun R hR t ht ↦ ?_⟩
    have hlim : Tendsto (fun B ↦ |orientedIntegral (u t) a B - orientedIntegral (u t) a R|)
        atTop (𝓝 |F t - orientedIntegral (u t) a R|) :=
      ((hF t ht).2.sub tendsto_const_nhds).abs
    have hlate : ∀ᶠ B in atTop, |orientedIntegral (u t) a B - orientedIntegral (u t) a R| ≤ ε / 2 :=
      eventually_atTop.mpr ⟨R, fun B hB ↦ by
        rw [← tail_eq_difference_of_cutoffs (hlocal t ht) (ha₀.trans hR) hB]
        exact (hA₀ t ht R hR B hB).le⟩
    rw [Real.dist_eq]
    exact (le_of_tendsto hlim hlate).trans_lt (half_lt_self hε)
  refine ⟨F, hF, hUnif, hUnif.continuousOn ?_⟩
  exact (eventually_atTop.mpr ⟨a, fun _ hR ↦ continuous_darboux_cutoff hJoint hR⟩).frequently

/-- A nonnegative parameter can make every finite cutoff continuous while
its improper limit jumps at zero. The supremum of the cutoff error is one. -/
theorem exponential_parameter_cutoff_discontinuity :
    let J := Icc (0 : ℝ) 1
    let u (t x : ℝ) := t * Real.exp (-(t * x))
    let F (t : ℝ) := if t = 0 then 0 else 1
    (∀ t ∈ J, HasTailImproperIntegral (u t) 0 (F t)) ∧
    (∀ R : ℝ, ∀ t : ℝ, orientedIntegral (u t) 0 R = 1 - Real.exp (-(t * R))) ∧
    (∀ R : ℝ, Continuous (fun t ↦ orientedIntegral (u t) 0 R)) ∧
    (∀ R ≥ (0 : ℝ), IsLUB ((fun t ↦ |F t - orientedIntegral (u t) 0 R|) '' J) 1) ∧
    ¬ ContinuousWithinAt F J 0 := by
  intro J u F
  have huC (t : ℝ) : Continuous (u t) := by dsimp [u]; fun_prop
  have hcut (R t : ℝ) : orientedIntegral (u t) 0 R = 1 - Real.exp (-(t * R)) := by
    let G (x : ℝ) := 1 - Real.exp (-(t * x))
    have hG : Continuous G := by dsimp [G]; fun_prop
    have hder (x : ℝ) : HasDerivAt G (u t x) x := by
      have hd : HasDerivAt (fun s : ℝ ↦ -(t * s)) (-t) x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).const_mul t).neg
      convert hd.exp.const_sub 1 using 1
      dsimp [u]
      ring
    simpa [G] using
      (Darboux.orientedIntegral_eq_sub_of_continuousOn (huC t).continuousOn hG.continuousOn
        (fun x _ ↦ hder x) (a := 0) (b := R)).2
  have hcut0 (R : ℝ) : orientedIntegral (u 0) 0 R = 0 := by simp [hcut]
  have hF0 : F 0 = 0 := by simp [F]
  have hFpos (t : ℝ) (ht : 0 < t) : F t = 1 := if_neg ht.ne'
  have htail (t : ℝ) (ht : t ∈ J) : HasTailImproperIntegral (u t) 0 (F t) := by
    refine ⟨fun R hR ↦ Darboux.integrableOn_of_continuousOn hR.le (huC t).continuousOn, ?_⟩
    by_cases hzero : t = 0
    · subst t
      simpa only [hF0, hcut0] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℝ)))
    · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
      have hmul : Tendsto (fun R : ℝ ↦ t * R) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hpos).mpr tendsto_id
      have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      simpa only [hFpos _ hpos, hcut, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have htpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htJ (n : ℕ) : t n ∈ J := ⟨(htpos n).le, by
    apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mpr
    simp⟩
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have herror (R s : ℝ) (hs : 0 < s) :
      |F s - orientedIntegral (u s) 0 R| = Real.exp (-(s * R)) := by
    rw [hFpos s hs, hcut, sub_sub_cancel, abs_of_pos (Real.exp_pos _)]
  refine ⟨htail, hcut, ?_, ?_, ?_⟩
  · intro R
    simp_rw [hcut]
    fun_prop
  · intro R hR
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      by_cases hzero : s = 0
      · subst s
        simp [hF0, hcut0]
      · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hzero)
        change |F s - orientedIntegral (u s) 0 R| ≤ 1
        rw [herror R s hpos, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg hpos.le hR)
    · intro M hM
      have hexp : Tendsto (fun n ↦ Real.exp (-(t n * R))) atTop (𝓝 1) := by
        have hneg : Tendsto (fun n ↦ -(t n * R)) atTop (𝓝 0) :=
          by simpa only [zero_mul, neg_zero] using (ht0.mul_const R).neg
        exact Real.tendsto_exp_nhds_zero_nhds_one.comp hneg
      apply le_of_tendsto hexp
      exact Eventually.of_forall fun n ↦ by
        rw [← herror R _ (htpos n)]
        exact hM (mem_image_of_mem _ (htJ n))
  · intro hF
    have htJ0 : Tendsto t atTop (𝓝[J] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨ht0, Eventually.of_forall htJ⟩
    have hlim := hF.tendsto.comp htJ0
    rw [hF0] at hlim
    have hconst : Tendsto (F ∘ t) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun n ↦ (hFpos _ (htpos n)).symm
    exact zero_ne_one (tendsto_nhds_unique hlim hconst)

end MathLibrary.Analysis
