import MathLibrary.Analysis.SharpC11.SharpWhitneyLipschitzPasting
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Filter Set
open scoped NNReal Topology

namespace MathLibrary.Analysis.WhitneyFiniteOrder

private theorem exists_c11_of_matching_at {P Q : ℝ → ℝ} {M : ℝ≥0} {c : ℝ}
    (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hPLip : LipschitzWith M (deriv P)) (hQLip : LipschitzWith M (deriv Q))
    (hValue : P c = Q c) (hSlope : deriv P c = deriv Q c) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      EqOn F P (Iic c) ∧ EqOn F Q (Ici c) ∧
      EqOn (deriv F) (deriv P) (Iic c) ∧ EqOn (deriv F) (deriv Q) (Ici c) := by
  let F (t : ℝ) := if t ≤ c then P t else Q t
  let g (t : ℝ) := if t ≤ c then deriv P t else deriv Q t
  have hFLeft : EqOn F P (Iic c) := fun t ht => if_pos ht
  have hGLeft : EqOn g (deriv P) (Iic c) := fun t ht => if_pos ht
  have hFRight : EqOn F Q (Ici c) := by
    intro t ht
    rcases eq_or_lt_of_le (show c ≤ t from ht) with heq | hlt
    · subst t
      simpa [F] using hValue
    · simp [F, hlt.not_ge]
  have hGRight : EqOn g (deriv Q) (Ici c) := by
    intro t ht
    rcases eq_or_lt_of_le (show c ≤ t from ht) with heq | hlt
    · subst t
      simpa [g] using hSlope
    · simp [g, hlt.not_ge]
  have hCutMin : IsLeast ({c} : Set ℝ) c := by
    refine ⟨by simp, ?_⟩
    intro t ht
    simp only [mem_singleton_iff] at ht
    exact ht.ge
  have hCutMax : IsGreatest ({c} : Set ℝ) c := by
    refine ⟨by simp, ?_⟩
    intro t ht
    simp only [mem_singleton_iff] at ht
    exact ht.le
  have hgLip : LipschitzWith M g := by
    apply lipschitzWith_of_compact_gap_pieces isCompact_singleton hCutMin hCutMax
    · refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      simp only [mem_singleton_iff] at ht hs
      simp [ht, hs]
    · intro I
      have hl := mem_singleton_iff.mp I.left_mem
      have hr := mem_singleton_iff.mp I.right_mem
      exact (I.left_lt_right.ne (hl.trans hr.symm)).elim
    · refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [hGLeft ht, hGLeft hs]
      exact hPLip.dist_le_mul t s
    · refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
      rw [hGRight ht, hGRight hs]
      exact hQLip.dist_le_mul t s
  have hPDiff := (contDiff_one_iff_deriv.mp hP).1
  have hQDiff := (contDiff_one_iff_deriv.mp hQ).1
  have hDeriv (t : ℝ) : HasDerivAt F (g t) t := by
    rcases lt_trichotomy t c with hlt | hEq | hgt
    · rw [hGLeft hlt.le]
      apply (hPDiff t).hasDerivAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact hFLeft (le_of_lt (show s < c from hs))
    · subst t
      rw [hGLeft (self_mem_Iic : c ∈ Iic c)]
      have hL : HasDerivWithinAt F (deriv P c) (Iic c) c :=
        (hPDiff c).hasDerivAt.hasDerivWithinAt.congr_of_mem hFLeft self_mem_Iic
      have hR : HasDerivWithinAt F (deriv Q c) (Ici c) c :=
        (hQDiff c).hasDerivAt.hasDerivWithinAt.congr_of_mem hFRight self_mem_Ici
      rw [← hSlope] at hR
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · rw [hGRight hgt.le]
      apply (hQDiff t).hasDerivAt.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact hFRight (le_of_lt (show c < s from hs))
  have hDEq : deriv F = g := funext fun t => (hDeriv t).deriv
  refine ⟨F, contDiff_one_iff_deriv.mpr ⟨fun t => (hDeriv t).differentiableAt, ?_⟩,
    ?_, hFLeft, hFRight, ?_⟩
  · rw [hDEq]
    exact hgLip.continuous
  · rw [hDEq]
    exact hgLip
  · rw [hDEq]
    exact ⟨hGLeft, hGRight⟩

private theorem affine_c11 (p a d : ℝ) (M : ℝ≥0) :
    ContDiff ℝ 1 (fun t => a + d * (t - p)) ∧
      LipschitzWith M (deriv (fun t => a + d * (t - p))) ∧
      (∀ t, deriv (fun t => a + d * (t - p)) t = d) := by
  have hDeriv (t : ℝ) : HasDerivAt (fun s => a + d * (s - p)) d t := by
    simpa using ((((hasDerivAt_id' t).sub_const p).const_mul d).const_add a)
  have hEq : deriv (fun t => a + d * (t - p)) = fun _ => d := funext fun t => (hDeriv t).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hDeriv t).differentiableAt, ?_⟩,
    ?_, fun t => (hDeriv t).deriv⟩
  · rw [hEq]
    exact continuous_const
  · rw [hEq]
    exact (LipschitzWith.const d).weaken (zero_le M)

/-- The endpoint data on an increasing finite sequence admit a global `C¹`
extension at the common derivative Lipschitz bound supplied by adjacent pairs.
The construction successively joins the adjacent extensions at their shared
nodes and uses the exterior endpoint lines. -/
theorem exists_global_c11_of_adjacent_extensions {N : ℕ} {e a d : Fin (N + 1) → ℝ}
    {M : ℝ≥0} (he : StrictMono e)
    (hAdjacent : ∀ i : Fin N, ∃ P : ℝ → ℝ,
      ContDiff ℝ 1 P ∧ LipschitzWith M (deriv P) ∧
        P (e i.castSucc) = a i.castSucc ∧ P (e i.succ) = a i.succ ∧
        deriv P (e i.castSucc) = d i.castSucc ∧ deriv P (e i.succ) = d i.succ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      ∀ i, F (e i) = a i ∧ deriv F (e i) = d i := by
  induction N with
  | zero =>
      obtain ⟨hA, hALip, hADeriv⟩ := affine_c11 (e 0) (a 0) (d 0) M
      refine ⟨fun t => a 0 + d 0 * (t - e 0), hA, hALip, ?_⟩
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact ⟨by simp, hADeriv (e 0)⟩
  | succ N ih =>
      have hPrev : ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
          ∀ i : Fin (N + 1), F (e i.castSucc) = a i.castSucc ∧
            deriv F (e i.castSucc) = d i.castSucc := by
        apply ih (e := fun i => e i.castSucc) (a := fun i => a i.castSucc)
          (d := fun i => d i.castSucc)
        · exact fun _ _ h => he (Fin.castSucc_lt_castSucc_iff.mpr h)
        · intro i
          simpa only [Fin.succ_castSucc] using hAdjacent i.castSucc
      obtain ⟨F, hFC, hFLip, hFNodes⟩ := hPrev
      let j := Fin.last N
      obtain ⟨P, hPC, hPLip, hPL, hPR, hDPL, hDPR⟩ := hAdjacent j
      have hStep : e j.castSucc < e j.succ := he j.castSucc_lt_succ
      let Q (t : ℝ) := a j.succ + d j.succ * (t - e j.succ)
      have hQRight : Q (e j.succ) = a j.succ := by simp [Q]
      obtain ⟨hQC, hQLip, hQD⟩ := affine_c11 (e j.succ) (a j.succ) (d j.succ) M
      obtain ⟨R, hRC, hRLip, hRP, hRQ, hDRP, hDRQ⟩ :=
        exists_c11_of_matching_at (Q := Q) hPC hQC hPLip hQLip
          (hPR.trans hQRight.symm) (hDPR.trans (hQD _).symm)
      have hCutValue : F (e j.castSucc) = R (e j.castSucc) :=
        (hFNodes j).1.trans (hPL.symm.trans (hRP hStep.le).symm)
      have hCutSlope : deriv F (e j.castSucc) = deriv R (e j.castSucc) :=
        (hFNodes j).2.trans (hDPL.symm.trans (hDRP hStep.le).symm)
      obtain ⟨G, hGC, hGLip, hGF, hGR, hDGF, hDGR⟩ :=
        exists_c11_of_matching_at hFC hRC hFLip hRLip hCutValue hCutSlope
      refine ⟨G, hGC, hGLip, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · have hj : j.succ = Fin.last (N + 1) := Fin.succ_last N
        rw [← hj]
        have hAtRight : e j.succ ∈ Ici (e j.castSucc) := hStep.le
        have hRight : e j.succ ∈ Ici (e j.succ) := self_mem_Ici
        exact ⟨(hGR hAtRight).trans ((hRQ hRight).trans hQRight),
          (hDGR hAtRight).trans ((hDRQ hRight).trans (hQD _))⟩
      · have hk : e k.castSucc ∈ Iic (e j.castSucc) :=
          he.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k))
        exact ⟨(hGF hk).trans (hFNodes k).1, (hDGF hk).trans (hFNodes k).2⟩

end MathLibrary.Analysis.WhitneyFiniteOrder
