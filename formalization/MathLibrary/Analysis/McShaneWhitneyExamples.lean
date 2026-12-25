import MathLibrary.Analysis.McShaneWhitneyExtensions
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.Snowflaking

/-!
# Examples and applications of the extremal real extensions

Zero data give the signed distance envelopes. The two-point example shows
the difference between a forced value and an interval of values. Clipping
and the snowflake metric give two further extension constructions.
-/

namespace MathLibrary.Analysis

open Metric Set
open scoped NNReal Pointwise

variable {M : Type*} [PseudoMetricSpace M]

/-- For zero data and constant one the extremal extensions are the signed
distances to the given set. -/
theorem mcShaneWhitney_zero_envelopes (A : Set M) (x : M) :
    mcShaneWhitneyLower A 1 (fun _ => 0) x = -infDist x A ∧
      mcShaneWhitneyUpper A 1 (fun _ => 0) x = infDist x A := by
  have hLower : (range fun a : A => (0 : ℝ) - ((1 : ℝ≥0) : ℝ) * dist (a : M) x) =
      -(range fun a : A => dist x a) := by
    ext t
    simp only [mem_range, mem_neg, NNReal.coe_one, one_mul, zero_sub, neg_eq_iff_eq_neg,
      dist_comm x]
  constructor
  · rw [mcShaneWhitneyLower, hLower, Real.sSup_neg, infDist_eq_iInf, iInf]
  · simp only [mcShaneWhitneyUpper, infDist_eq_iInf, iInf, NNReal.coe_one, one_mul,
      zero_add, dist_comm x]

/-- The value of a zero-data extension is forced exactly on the closure,
without assuming the original set is closed. -/
theorem mcShaneWhitney_zero_unique_iff_mem_closure {A : Set M} (hA : A.Nonempty) (x : M) :
    (∃! t, ∃ F : M → ℝ, LipschitzWith 1 F ∧ EqOn F (fun _ => 0) A ∧ F x = t) ↔
      x ∈ closure A := by
  have hf : LipschitzOnWith 1 (fun _ : M => (0 : ℝ)) A :=
    ((show LipschitzWith 0 (fun _ : M => (0 : ℝ)) from LipschitzWith.const _).weaken
      zero_le_one).lipschitzOnWith
  obtain ⟨hLower, hUpper⟩ := mcShaneWhitney_zero_envelopes A x
  rw [mcShaneWhitney_uniqueValue_iff hA hf, hLower, hUpper, mem_closure_iff_infDist_zero hA]
  constructor
  · intro h
    linarith only [h]
  · intro h
    simp [h]

private theorem two_point_half_lipschitz : LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ => x / 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
  norm_num [div_eq_mul_inv, mul_comm]

/-- Data `0 ↦ 0` and `2 ↦ 1` have minimum Lipschitz constant `1/2`. -/
theorem mcShaneWhitney_twoPoint_lipschitz_iff (L : ℝ≥0) :
    LipschitzOnWith L (fun x : ℝ => x / 2) ({0, 2} : Set ℝ) ↔ 1 / 2 ≤ L := by
  constructor
  · intro hLip
    have h := hLip.dist_le_mul 0 (by simp) 2 (by simp)
    norm_num [Real.dist_eq] at h
    have hL : ((1 / 2 : ℝ≥0) : ℝ) ≤ (L : ℝ) := by
      norm_num
      linarith only [h]
    exact_mod_cast hL
  · intro hL
    exact (two_point_half_lipschitz.weaken hL).lipschitzOnWith

private theorem two_point_half_envelopes (x : ℝ) :
    mcShaneWhitneyLower ({0, 2} : Set ℝ) (1 / 2) (fun y => y / 2) x =
      max (-dist 0 x / 2) (1 - dist 2 x / 2) ∧
    mcShaneWhitneyUpper ({0, 2} : Set ℝ) (1 / 2) (fun y => y / 2) x =
      min (dist 0 x / 2) (1 + dist 2 x / 2) := by
  have hPair (g : ℝ → ℝ) : (range fun a : ({0, 2} : Set ℝ) => g a) = {g 0, g 2} := by
    rw [← image_eq_range g ({0, 2} : Set ℝ), image_pair]
  unfold mcShaneWhitneyLower mcShaneWhitneyUpper
  rw [hPair (fun a => a / 2 - ((1 / 2 : ℝ≥0) : ℝ) * dist a x),
    hPair (fun a => a / 2 + ((1 / 2 : ℝ≥0) : ℝ) * dist a x), csSup_pair, csInf_pair]
  norm_num [div_eq_mul_inv, neg_mul, mul_comm]

/-- To the right of the two prescribed points, every value in the indicated
closed interval is attained by a global extension of constant `1/2`. -/
theorem mcShaneWhitney_twoPoint_values_right {x : ℝ} (hx : 2 ≤ x) :
    {t | ∃ F : ℝ → ℝ, LipschitzWith (1 / 2) F ∧ EqOn F (fun y => y / 2) {0, 2} ∧ F x = t} =
      Icc (2 - x / 2) (x / 2) := by
  have hx₀ : 0 ≤ x := by linarith
  have hzero : dist (0 : ℝ) x = x := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx₀]
  have htwo : dist (2 : ℝ) x = x - 2 := by rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)]
  obtain ⟨hLower, hUpper⟩ := two_point_half_envelopes x
  rw [mcShaneWhitney_extensionValues (insert_nonempty _ _) two_point_half_lipschitz.lipschitzOnWith x,
    hLower, hUpper, hzero, htwo, max_eq_right (by linarith : -x / 2 ≤ 1 - (x - 2) / 2),
    show 1 + (x - 2) / 2 = x / 2 by ring, min_self]
  congr 1
  ring

/-- Between the two prescribed points the same bound forces the value `x/2`. -/
theorem mcShaneWhitney_twoPoint_values_between {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    {t | ∃ F : ℝ → ℝ, LipschitzWith (1 / 2) F ∧ EqOn F (fun y => y / 2) {0, 2} ∧ F x = t} =
      {x / 2} := by
  have hzero : dist (0 : ℝ) x = x := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx.1]
  have htwo : dist (2 : ℝ) x = 2 - x := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
  obtain ⟨hLower, hUpper⟩ := two_point_half_envelopes x
  rw [mcShaneWhitney_extensionValues (insert_nonempty _ _) two_point_half_lipschitz.lipschitzOnWith x,
    hLower, hUpper, hzero, htwo, show 1 - (2 - x) / 2 = x / 2 by ring,
    max_eq_right (by linarith [hx.1] : -x / 2 ≤ x / 2),
    min_eq_left (by linarith [hx.2] : x / 2 ≤ 1 + (2 - x) / 2), Icc_self]

/-- A map with values in a closed real interval extends with the same
Lipschitz bound and the same interval as target. -/
theorem exists_lipschitz_extension_Icc {A : Set M} {L : ℝ≥0} {m u : ℝ}
    (hA : A.Nonempty) {f : A → Icc m u} (hf : LipschitzWith L f) :
    ∃ F : M → Icc m u, LipschitzWith L F ∧ ∀ a : A, F a = f a := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  have hmu : m ≤ u := (f ⟨a₀, ha₀⟩).2.1.trans (f ⟨a₀, ha₀⟩).2.2
  let g (x : M) : ℝ := if hx : x ∈ A then (f ⟨x, hx⟩ : ℝ) else m
  have hg : LipschitzOnWith L g A := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa only [g, dif_pos hx, dif_pos hy, Subtype.dist_eq] using hf.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨G, hG, he⟩ := hg.extend_real
  refine ⟨projIcc m u hmu ∘ G, ?_, fun a => ?_⟩
  · simpa only [one_mul] using (LipschitzWith.projIcc hmu).comp hG
  · have ha : G a = (f a : ℝ) := (he a.2).symm.trans (dif_pos a.2)
    simpa only [Function.comp_apply, ha] using (projIcc_of_mem hmu (f a).2)

private theorem clipped_extension {A : Set M} {L : ℝ≥0} {m u : ℝ} {f F : M → ℝ}
    (hmu : m ≤ u) (hRange : MapsTo f A (Icc m u)) (hF : LipschitzWith L F) (he : EqOn F f A) :
    LipschitzWith L (fun x => min u (max m (F x))) ∧
      EqOn (fun x => min u (max m (F x))) f A ∧
      MapsTo (fun x => min u (max m (F x))) univ (Icc m u) := by
  refine ⟨(hF.const_max m).const_min u, fun x hx => ?_, fun x _ => ?_⟩
  · change min u (max m (F x)) = f x
    rw [he hx, max_eq_right (hRange hx).1, min_eq_right (hRange hx).2]
  · exact ⟨le_min hmu (le_max_left _ _), min_le_left _ _⟩

/-- Clipping each actual extremal envelope gives a same-constant extension
whose entire range is in the prescribed interval. -/
theorem mcShaneWhitney_clipped_extensions {A : Set M} {L : ℝ≥0} {m u : ℝ} {f : M → ℝ}
    (hA : A.Nonempty) (hf : LipschitzOnWith L f A) (hRange : MapsTo f A (Icc m u)) :
    let F₁ := fun x => min u (max m (mcShaneWhitneyLower A L f x))
    let F₂ := fun x => min u (max m (mcShaneWhitneyUpper A L f x))
    (LipschitzWith L F₁ ∧ EqOn F₁ f A ∧ MapsTo F₁ univ (Icc m u)) ∧
      LipschitzWith L F₂ ∧ EqOn F₂ f A ∧ MapsTo F₂ univ (Icc m u) := by
  obtain ⟨a, ha⟩ := hA
  have hmu : m ≤ u := (hRange ha).1.trans (hRange ha).2
  obtain ⟨hLower, heLower, hUpper, heUpper, _⟩ := mcShaneWhitney_extremal_extensions ⟨a, ha⟩ hf
  exact ⟨clipped_extension hmu hRange hLower heLower, clipped_extension hmu hRange hUpper heUpper⟩

/-- The upper envelope using the powered distance is a real Hölder extension
with the original constant and exponent. The existing snowflake metric is
used on a separate type and the result is transported to the original space. -/
theorem mcShaneWhitney_holder_upper {A : Set M} {L α : ℝ≥0} {f : M → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hf : HolderOnWith L α f A) :
    let F := fun x : M => sInf (range fun a : A => f a + (L : ℝ) * dist x a ^ (α : ℝ))
    HolderWith L α F ∧ EqOn F f A := by
  intro F
  rcases eq_empty_or_nonempty A with rfl | hA
  · have hZero : F = fun _ => 0 := by
      funext x
      change sInf (range fun a : (∅ : Set M) => f a + (L : ℝ) * dist x a ^ (α : ℝ)) = 0
      rw [range_eq_empty_iff.mpr inferInstance, Real.sInf_empty]
    rw [hZero]
    exact ⟨fun _ _ => by simp, eqOn_empty _ _⟩
  let N := Metric.Snowflaking M (α : ℝ) (by exact_mod_cast hα) (by exact_mod_cast hα₁.le)
  let e : M ≃ N := Metric.Snowflaking.toSnowflaking
  let B : Set N := e.symm ⁻¹' A
  let g : N → ℝ := f ∘ e.symm
  have hB : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨e a, ha⟩
  have hg : LipschitzOnWith L g B := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    change dist (f (e.symm p)) (f (e.symm q)) ≤ (L : ℝ) * dist (e.symm p) (e.symm q) ^ (α : ℝ)
    exact hf.dist_le hp hq
  obtain ⟨_, _, hUpper, he, _⟩ := mcShaneWhitney_extremal_extensions hB hg
  have hFormula (x : M) : F x = mcShaneWhitneyUpper B L g (e x) := by
    unfold mcShaneWhitneyUpper
    change sInf (range fun a : A => f a + (L : ℝ) * dist x a ^ (α : ℝ)) = _
    apply congrArg sInf
    ext t
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨⟨e a, a.2⟩, ?_⟩
      change f a + (L : ℝ) * dist (a : M) x ^ (α : ℝ) = f a + (L : ℝ) * dist x a ^ (α : ℝ)
      rw [dist_comm (a : M) x]
    · rintro ⟨b, rfl⟩
      refine ⟨⟨e.symm b, b.2⟩, ?_⟩
      change f (e.symm b) + (L : ℝ) * dist x (e.symm b) ^ (α : ℝ) =
        f (e.symm b) + (L : ℝ) * dist (e.symm b) x ^ (α : ℝ)
      rw [dist_comm x (e.symm b)]
  refine ⟨fun x y => ?_, fun x hx => ?_⟩
  · rw [hFormula x, hFormula y]
    exact hUpper (e x) (e y)
  · exact (hFormula x).trans (he (show e x ∈ B from hx))

end MathLibrary.Analysis
