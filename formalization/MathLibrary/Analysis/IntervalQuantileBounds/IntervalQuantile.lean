import MathLibrary.Analysis.MonotoneInverseMeasure.MonotoneIntervalMeasure
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The clipped-domain generalized inverse, defined using the actual superlevel set. -/
noncomputable def intervalQuantile (G : ℝ → ℝ) (a b p : ℝ) : ℝ :=
  sInf {x ∈ Icc a b | p ≤ G x}

/-- Right continuity on the closed interval makes a nonempty threshold set attain its infimum. -/
theorem intervalQuantile_mem_level_of_rightContinuous {G : ℝ → ℝ} {a b p : ℝ}
    (hab : a ≤ b) (hp : p ≤ G b)
    (hRight : ∀ x ∈ Icc a b, ContinuousWithinAt G (Icc x b) x) :
    intervalQuantile G a b p ∈ Icc a b ∧ p ≤ G (intervalQuantile G a b p) := by
  let S := {x ∈ Icc a b | p ≤ G x}
  let q := intervalQuantile G a b p
  have hb : b ∈ S := ⟨⟨hab, le_rfl⟩, hp⟩
  have hNonempty : S.Nonempty := ⟨b, hb⟩
  have hBdd : BddBelow S := ⟨a, fun _ hx => hx.1.1⟩
  have hqLeft : a ≤ q := le_csInf hNonempty fun _ hx => hx.1.1
  have hqRight : q ≤ b := csInf_le hBdd hb
  have hq : q ∈ Icc a b := ⟨hqLeft, hqRight⟩
  have hClosure : q ∈ closure S := csInf_mem_closure hNonempty hBdd
  have hSub : S ⊆ Icc q b := fun x hx => ⟨csInf_le hBdd hx, hx.1.2⟩
  have hImage : G q ∈ closure (Ici p) :=
    ((hRight q hq).mono hSub).mem_closure hClosure (fun _ hx => hx.2)
  rw [isClosed_Ici.closure_eq] at hImage
  exact ⟨hq, hImage⟩

/-- For a nondecreasing, right-continuous map the actual generalized inverse
characterizes when a source point reaches the given threshold. -/
theorem intervalQuantile_le_iff_of_rightContinuous {G : ℝ → ℝ} {a b p x : ℝ}
    (hab : a ≤ b) (hp : p ≤ G b) (hMono : MonotoneOn G (Icc a b))
    (hRight : ∀ y ∈ Icc a b, ContinuousWithinAt G (Icc y b) y) (hx : x ∈ Icc a b) :
    intervalQuantile G a b p ≤ x ↔ p ≤ G x := by
  have hHit := intervalQuantile_mem_level_of_rightContinuous hab hp hRight
  refine ⟨fun h => hHit.2.trans (hMono hHit.1 hx h), ?_⟩
  intro h
  exact csInf_le ⟨a, fun _ hy => hy.1.1⟩ ⟨hx, h⟩

/-- When a threshold is attained by a strictly increasing map, its unique crossing
is the generalized inverse, including at the two endpoints. -/
theorem intervalQuantile_eq_of_strictMonoOn_of_value {F : ℝ → ℝ} {a b p x : ℝ}
    (hStrict : StrictMonoOn F (Icc a b)) (hx : x ∈ Icc a b) (hValue : F x = p) :
    intervalQuantile F a b p = x := by
  have hLeast : IsLeast {y ∈ Icc a b | p ≤ F y} x := by
    refine ⟨⟨hx, hValue.ge⟩, ?_⟩
    intro y hy
    exact (hStrict.le_iff_le hx hy.1).mp (hValue ▸ hy.2)
  exact hLeast.csInf_eq

/-- For a continuous strictly increasing map, the infimum inverse is the actual
continuous inverse on the entire closed range. -/
theorem intervalQuantile_inverse_data {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hStrict : StrictMonoOn F (Icc a b)) (hCont : ContinuousOn F (Icc a b)) :
    MapsTo (intervalQuantile F a b) (Icc (F a) (F b)) (Icc a b) ∧
      LeftInvOn (intervalQuantile F a b) F (Icc a b) ∧
      LeftInvOn F (intervalQuantile F a b) (Icc (F a) (F b)) ∧
      ContinuousOn (intervalQuantile F a b) (Icc (F a) (F b)) := by
  let e := monotoneIntervalHomeomorph hab hCont hStrict
  have hVal (p : Icc (F a) (F b)) : F (e.symm p : ℝ) = (p : ℝ) := by
    simpa only [monotoneIntervalHomeomorph_apply_coe] using
      congrArg Subtype.val (e.apply_symm_apply p)
  have hQuantile (p : Icc (F a) (F b)) : intervalQuantile F a b p = (e.symm p : ℝ) :=
    intervalQuantile_eq_of_strictMonoOn_of_value hStrict (e.symm p).property (hVal p)
  refine ⟨?_, fun x hx => intervalQuantile_eq_of_strictMonoOn_of_value hStrict hx rfl, ?_, ?_⟩
  · intro p hp
    rw [hQuantile (⟨p, hp⟩ : Icc (F a) (F b))]
    exact (e.symm ⟨p, hp⟩).property
  · intro p hp
    rw [hQuantile (⟨p, hp⟩ : Icc (F a) (F b))]
    exact hVal ⟨p, hp⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun p : Icc (F a) (F b) => intervalQuantile F a b p)
    rw [funext hQuantile]
    exact continuous_subtype_val.comp e.symm.continuous

/-- The reference quantile at the two clipped probabilities brackets the actual
infimum quantile. This also includes endpoint levels and retains threshold attainment.

Math Workspace anchor: h-5e887d19805a4f7e
-/
theorem intervalQuantile_clip_bracket {F G : ℝ → ℝ} {a b δ p : ℝ}
    (hab : a ≤ b) (hF : StrictMonoOn F (Icc a b)) (hCont : ContinuousOn F (Icc a b))
    (hZero : F a = 0) (hOne : F b = 1) (hGb : G b = 1)
    (hGMono : MonotoneOn G (Icc a b))
    (hGRight : ∀ x ∈ Icc a b, ContinuousWithinAt G (Icc x b) x)
    (hp : p ∈ Icc (0 : ℝ) 1) (hClose : ∀ x ∈ Icc a b, |G x - F x| ≤ δ) :
    intervalQuantile F a b (max 0 (p - δ)) ≤ intervalQuantile G a b p ∧
      intervalQuantile G a b p ≤ intervalQuantile F a b (min 1 (p + δ)) := by
  let Q := intervalQuantile F a b
  let q := intervalQuantile G a b p
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hClose a ha)
  have hQ := intervalQuantile_inverse_data hab hF hCont
  rw [hZero, hOne] at hQ
  have hLeftProb : max 0 (p - δ) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hp.2])⟩
  have hRightProb : min 1 (p + δ) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [hp.1]), min_le_left _ _⟩
  have hLevel : p ≤ G b := hGb ▸ hp.2
  have hHit := intervalQuantile_mem_level_of_rightContinuous hab hLevel hGRight
  have hFNonneg : 0 ≤ F q := hZero ▸ hF.monotoneOn ha hHit.1 hHit.1.1
  have hCloseQ := (abs_le.mp (hClose q hHit.1)).2
  have hLower : max 0 (p - δ) ≤ F q := max_le hFNonneg (by linarith [hHit.2])
  change Q (max 0 (p - δ)) ≤ q ∧ q ≤ Q (min 1 (p + δ))
  refine ⟨(hF.le_iff_le (hQ.1 hLeftProb) hHit.1).mp ?_, ?_⟩
  · rw [hQ.2.2.1 hLeftProb]
    exact hLower
  · by_cases h : p + δ ≤ 1
    · have hx := hQ.1 hRightProb
      apply (intervalQuantile_le_iff_of_rightContinuous hab hLevel hGMono hGRight hx).mpr
      have hDiff := (abs_le.mp (hClose _ hx)).1
      rw [hQ.2.2.1 hRightProb, min_eq_right h] at hDiff
      rw [min_eq_right h]
      linarith
    · have hAtOne : Q 1 = b := by
        rw [← hOne]
        exact hQ.2.1 hb
      rw [min_eq_left (le_of_not_ge h), hAtOne]
      exact hHit.1.2

end MathLibrary.Analysis
