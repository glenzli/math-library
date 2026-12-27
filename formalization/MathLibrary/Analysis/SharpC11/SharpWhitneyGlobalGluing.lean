import MathLibrary.Analysis.SharpC11.SharpWhitneyLipschitzPasting
import MathLibrary.Analysis.SharpC11.LipschitzQuadraticIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open MathLibrary.Analysis.Whitney

/-- The quadratic bound from the fundamental theorem of calculus for a function
whose first derivative has the given Lipschitz constant. -/
theorem abs_sub_linear_le_of_contDiff_one_lipschitz_deriv {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : LipschitzWith M (deriv F)) (p q : ℝ) :
    |F q - F p - deriv F p * (q - p)| ≤ (M : ℝ) / 2 * |q - p|^2 := by
  have hDiff := (contDiff_one_iff_deriv.mp hF).1
  have hIntegral : F q - F p = ∫ t in p..q, deriv F t :=
    (intervalIntegral.integral_deriv_eq_sub (fun t _ => hDiff t)
      (hM.continuous.intervalIntegrable _ _)).symm
  exact abs_quadratic_remainder_le_of_intervalIntegral_from_side hM left_mem_uIcc
    (by simp) hIntegral

/-- Pairwise extensions with a common derivative Lipschitz bound give one global
extension with that same bound. Each bounded gap uses its endpoint extension;
the two exterior rays use the corresponding endpoint lines. -/
theorem exists_global_c11_of_pairwise_extensions {E : Set ℝ} (hE : IsCompact E)
    (hNonempty : E.Nonempty) {a d : ℝ → ℝ} {M : ℝ≥0}
    (hPair : ∀ p ∈ E, ∀ q ∈ E, p < q → ∃ P : ℝ → ℝ,
      ContDiff ℝ 1 P ∧ LipschitzWith M (deriv P) ∧
        P p = a p ∧ P q = a q ∧ deriv P p = d p ∧ deriv P q = d q) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      EqOn F a E ∧ EqOn (deriv F) d E := by
  classical
  obtain ⟨lo, hLo⟩ := hE.exists_isLeast hNonempty
  obtain ⟨hi, hHi⟩ := hE.exists_isGreatest hNonempty
  have hLoHi : lo ≤ hi := hLo.2 hHi.1
  have hCompatibility (p : ℝ) (hp : p ∈ E) (q : ℝ) (hq : q ∈ E) :
      dist (d p) (d q) ≤ (M : ℝ) * dist p q ∧
        |a q - a p - d p * (q - p)| ≤ (M : ℝ) / 2 * |q - p|^2 := by
    have hWitness (P : ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hLip : LipschitzWith M (deriv P))
        (hValP : P p = a p) (hValQ : P q = a q)
        (hSlopeP : deriv P p = d p) (hSlopeQ : deriv P q = d q) :
        dist (d p) (d q) ≤ (M : ℝ) * dist p q ∧
          |a q - a p - d p * (q - p)| ≤ (M : ℝ) / 2 * |q - p|^2 := by
      constructor
      · simpa only [hSlopeP, hSlopeQ] using hLip.dist_le_mul p q
      · simpa only [hValP, hValQ, hSlopeP] using
          abs_sub_linear_le_of_contDiff_one_lipschitz_deriv hP hLip p q
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · obtain ⟨P, hP, hLip, hVp, hVq, hDp, hDq⟩ := hPair p hp q hq hpq
      exact hWitness P hP hLip hVp hVq hDp hDq
    · simp
    · obtain ⟨P, hP, hLip, hVq, hVp, hDq, hDp⟩ := hPair q hq p hp hqp
      exact hWitness P hP hLip hVp hVq hDp hDq
  have hGapWitness (I : Gap E) : ∃ P : ℝ → ℝ,
      ContDiff ℝ 1 P ∧ LipschitzWith M (deriv P) ∧
        P I.left = a I.left ∧ P I.right = a I.right ∧
          deriv P I.left = d I.left ∧ deriv P I.right = d I.right :=
    hPair I.left I.left_mem I.right I.right_mem I.left_lt_right
  choose P hSmooth hLip hValLeft hValRight hSlopeLeft hSlopeRight using hGapWitness
  have hGapAt (x : ℝ) (hx : x ∉ E) (hLeft : ¬ x < lo) (hRight : ¬ hi < x) :
      ∃ I : Gap E, x ∈ Ioo I.left I.right := by
    rcases compact_complement_gap_cases hE hLo hHi hx with h | h | h
    · exact (hLeft h).elim
    · exact (hRight h).elim
    · exact h
  let field (x : ℝ) : ℝ × ℝ :=
    if hx : x ∈ E then (a x, d x)
    else if hl : x < lo then (a lo + d lo * (x - lo), d lo)
    else if hr : hi < x then (a hi + d hi * (x - hi), d hi)
    else
      let I := (hGapAt x hx hl hr).choose
      (P I x, deriv (P I) x)
  let F (x : ℝ) : ℝ := (field x).1
  let g (x : ℝ) : ℝ := (field x).2
  have hFieldE (x : ℝ) (hx : x ∈ E) : field x = (a x, d x) := by simp [field, hx]
  have hFieldLeft (x : ℝ) (hx : x ≤ lo) :
      field x = (a lo + d lo * (x - lo), d lo) := by
    rcases eq_or_lt_of_le hx with heq | hlt
    · subst x
      simp [hFieldE lo hLo.1]
    · have hxE : x ∉ E := fun hxE => hlt.not_ge (hLo.2 hxE)
      simp [field, hxE, hlt]
  have hFieldRight (x : ℝ) (hx : hi ≤ x) :
      field x = (a hi + d hi * (x - hi), d hi) := by
    rcases eq_or_lt_of_le hx with heq | hlt
    · subst x
      simp [hFieldE hi hHi.1]
    · have hxE : x ∉ E := fun hxE => hlt.not_ge (hHi.2 hxE)
      have hLeft : ¬ x < lo := not_lt.mpr (hLoHi.trans hlt.le)
      simp [field, hxE, hLeft, hlt]
  have hFieldGap (I : Gap E) (x : ℝ) (hx : x ∈ Icc I.left I.right) :
      field x = (P I x, deriv (P I) x) := by
    rcases eq_or_lt_of_le hx.1 with heq | hl
    · subst x
      rw [hFieldE _ I.left_mem, hValLeft I, hSlopeLeft I]
    rcases eq_or_lt_of_le hx.2 with heq | hr
    · subst x
      rw [hFieldE _ I.right_mem, hValRight I, hSlopeRight I]
    have hxE : x ∉ E := Set.disjoint_left.mp I.disjoint ⟨hl, hr⟩
    have hLeft : ¬ x < lo := not_lt.mpr ((hLo.2 I.left_mem).trans hl.le)
    have hRight : ¬ hi < x := not_lt.mpr (hr.le.trans (hHi.2 I.right_mem))
    have hSame : (hGapAt x hxE hLeft hRight).choose = I :=
      Gap.eq_of_mem_inter (hGapAt x hxE hLeft hRight).choose_spec ⟨hl, hr⟩
    simp only [field, dif_neg hxE, dif_neg hLeft, dif_neg hRight, hSame]
  have hFE : EqOn F a E := fun x hx => congrArg Prod.fst (hFieldE x hx)
  have hGE : EqOn g d E := fun x hx => congrArg Prod.snd (hFieldE x hx)
  have hFLeft (x : ℝ) (hx : x ≤ lo) : F x = a lo + d lo * (x - lo) :=
    congrArg Prod.fst (hFieldLeft x hx)
  have hGLeft (x : ℝ) (hx : x ≤ lo) : g x = d lo :=
    congrArg Prod.snd (hFieldLeft x hx)
  have hFRight (x : ℝ) (hx : hi ≤ x) : F x = a hi + d hi * (x - hi) :=
    congrArg Prod.fst (hFieldRight x hx)
  have hGRight (x : ℝ) (hx : hi ≤ x) : g x = d hi :=
    congrArg Prod.snd (hFieldRight x hx)
  have hFGap (I : Gap E) : EqOn F (P I) (Icc I.left I.right) :=
    fun x hx => congrArg Prod.fst (hFieldGap I x hx)
  have hGGap (I : Gap E) : EqOn g (deriv (P I)) (Icc I.left I.right) :=
    fun x hx => congrArg Prod.snd (hFieldGap I x hx)
  have hGLip : LipschitzWith M g := by
    apply lipschitzWith_of_compact_gap_pieces hE hLo hHi
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [hGE hx, hGE hy]
      exact (hCompatibility x hx y hy).1
    · intro I
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [hGGap I hx, hGGap I hy]
      exact (hLip I).dist_le_mul x y
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [hGLeft x hx, hGLeft y hy, dist_self]
      exact mul_nonneg M.coe_nonneg dist_nonneg
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [hGRight x hx, hGRight y hy, dist_self]
      exact mul_nonneg M.coe_nonneg dist_nonneg
  have hLeftIntegral (x : ℝ) (hx : x ≤ lo) : F x - F lo = ∫ t in lo..x, g t := by
    have hSeg : EqOn g (fun _ => d lo) (uIcc lo x) := by
      rw [uIcc_of_ge hx]
      exact fun t ht => hGLeft t ht.2
    rw [hFLeft x hx, hFE hLo.1, intervalIntegral.integral_congr hSeg,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hRightIntegral (x : ℝ) (hx : hi ≤ x) : F x - F hi = ∫ t in hi..x, g t := by
    have hSeg : EqOn g (fun _ => d hi) (uIcc hi x) := by
      rw [uIcc_of_le hx]
      exact fun t ht => hGRight t ht.1
    rw [hFRight x hx, hFE hHi.1, intervalIntegral.integral_congr hSeg,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hGapIntegral (I : Gap E) {q x : ℝ} (hq : q ∈ Icc I.left I.right)
      (hx : x ∈ Icc I.left I.right) : F x - F q = ∫ t in q..x, g t := by
    have hSeg := (hGGap I).mono (uIcc_subset_Icc hq hx)
    rw [hFGap I hx, hFGap I hq, intervalIntegral.integral_congr hSeg]
    have hDiff := (contDiff_one_iff_deriv.mp (hSmooth I)).1
    exact (intervalIntegral.integral_deriv_eq_sub (fun t _ => hDiff t)
      ((hLip I).continuous.intervalIntegrable _ _)).symm
  have hOnEDeriv (p : ℝ) (hp : p ∈ E) : HasDerivAt F (g p) p := by
    apply hasDerivAt_of_quadratic_remainder (C := (M : ℝ) / 2)
    filter_upwards with x
    by_cases hx : x ∈ E
    · simpa only [hFE hx, hFE hp, hGE hp] using (hCompatibility p hp x hx).2
    · obtain ⟨q, hq, hOrder, -, hSide⟩ :=
        exists_compact_complement_side_endpoint hE hLo hHi hp hx
      have hEndpoint : |F q - F p - g p * (q - p)| ≤ (M : ℝ) / 2 * |q - p|^2 := by
        simpa only [hFE hq, hFE hp, hGE hp] using (hCompatibility p hp q hq).2
      have hIntegral : F x - F q = ∫ t in q..x, g t := by
        rcases hSide with ⟨hxl, rfl⟩ | ⟨hxr, rfl⟩ | ⟨I, hxI, hqI⟩
        · exact hLeftIntegral x hxl.le
        · exact hRightIntegral x hxr.le
        · apply hGapIntegral I _ ⟨hxI.1.le, hxI.2.le⟩
          rcases hqI with rfl | rfl
          · exact ⟨le_rfl, I.left_lt_right.le⟩
          · exact ⟨I.left_lt_right.le, le_rfl⟩
      exact abs_quadratic_remainder_le_of_intervalIntegral_from_side hGLip hOrder hEndpoint
        hIntegral
  have hOffEDeriv (x : ℝ) (hx : x ∉ E) : HasDerivAt F (g x) x := by
    rcases compact_complement_gap_cases hE hLo hHi hx with hxl | hxr | ⟨I, hxI⟩
    · rw [hGLeft x hxl.le]
      have hLocal : HasDerivAt (fun t => a lo + d lo * (t - lo)) (d lo) x := by
        simpa using ((((hasDerivAt_id' x).sub_const lo).const_mul (d lo)).const_add (a lo))
      apply hLocal.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hxl] with t ht
      exact hFLeft t (le_of_lt (show t < lo from ht))
    · rw [hGRight x hxr.le]
      have hLocal : HasDerivAt (fun t => a hi + d hi * (t - hi)) (d hi) x := by
        simpa using ((((hasDerivAt_id' x).sub_const hi).const_mul (d hi)).const_add (a hi))
      apply hLocal.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hxr] with t ht
      exact hFRight t (le_of_lt (show hi < t from ht))
    · rw [hGGap I ⟨hxI.1.le, hxI.2.le⟩]
      have hDiff := (contDiff_one_iff_deriv.mp (hSmooth I)).1 x
      apply hDiff.hasDerivAt.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with t ht
      exact hFGap I ⟨ht.1.le, ht.2.le⟩
  have hDeriv (x : ℝ) : HasDerivAt F (g x) x := by
    by_cases hx : x ∈ E
    · exact hOnEDeriv x hx
    · exact hOffEDeriv x hx
  have hDerivEq : deriv F = g := funext fun x => (hDeriv x).deriv
  refine ⟨F, contDiff_one_iff_deriv.mpr ⟨fun x => (hDeriv x).differentiableAt, ?_⟩, ?_, hFE, ?_⟩
  · rw [hDerivEq]
    exact hGLip.continuous
  · rw [hDerivEq]
    exact hGLip
  · rw [hDerivEq]
    exact hGE

end MathLibrary.Analysis.WhitneyFiniteOrder
