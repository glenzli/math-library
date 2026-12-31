import MathLibrary.UncertaintyQuantification.FairBinarySumQuantiles
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Filter Set
open scoped Topology

noncomputable section

/-- With finite candidate quantiles, separately attained pointwise envelopes determine both
quantile extrema by their first crossings of the chosen probability level. -/
theorem finite_quantile_envelope_crossings {A : Type*} [Nonempty A] (F : A → StieltjesFunction ℝ)
    (S : Finset ℝ) (L U : ℝ → ℝ) {u : ℝ} (hu : 0 < u) (hu₁ : u < 1)
    (hBot : ∀ a, Tendsto (F a) atBot (𝓝 0)) (hTop : ∀ a, Tendsto (F a) atTop (𝓝 1))
    (hSupport : ∀ a, cdfLeftQuantile (F a) u ∈ S)
    (hL : ∀ t ∈ S, IsLeast (range fun a => F a t) (L t))
    (hU : ∀ t ∈ S, IsGreatest (range fun a => F a t) (U t)) :
    ∃ qMin qMax : ℝ,
      IsLeast {t | t ∈ S ∧ u ≤ U t} qMin ∧ IsLeast {t | t ∈ S ∧ u ≤ L t} qMax ∧
      IsLeast (range fun a => cdfLeftQuantile (F a) u) qMin ∧
      IsGreatest (range fun a => cdfLeftQuantile (F a) u) qMax := by
  let Q (a : A) := cdfLeftQuantile (F a) u
  let upperCross : Set ℝ := {t | t ∈ S ∧ u ≤ U t}
  let lowerCross : Set ℝ := {t | t ∈ S ∧ u ≤ L t}
  have hThresh (a : A) (t : ℝ) : Q a ≤ t ↔ u ≤ F a t :=
    cdfLeftQuantile_le_iff (F a) (hBot a) (hTop a) hu hu₁ t
  have hQFinite : (range Q).Finite := S.finite_toSet.subset (range_subset_iff.mpr hSupport)
  have hQMax : IsGreatest (range Q) (sSup (range Q)) :=
    ⟨(range_nonempty Q).csSup_mem hQFinite, fun _ ht => le_csSup hQFinite.bddAbove ht⟩
  have hRangeS : sSup (range Q) ∈ S := by
    obtain ⟨a, ha⟩ := hQMax.1
    rw [← ha]
    exact hSupport a
  have hUpperCross (a : A) : Q a ∈ upperCross := by
    have hAt := (hThresh a (Q a)).1 le_rfl
    exact ⟨hSupport a, hAt.trans ((hU _ (hSupport a)).2 ⟨a, rfl⟩)⟩
  have hAtMax : sSup (range Q) ∈ lowerCross := by
    refine ⟨hRangeS, ?_⟩
    obtain ⟨a, ha⟩ := (hL _ hRangeS).1
    rw [← ha]
    exact (hThresh _ _).1 (hQMax.2 ⟨a, rfl⟩)
  have hLowerLeast : IsLeast lowerCross (sSup (range Q)) := by
    refine ⟨hAtMax, fun t ht => ?_⟩
    obtain ⟨a, ha⟩ := hQMax.1
    rw [← ha]
    exact (hThresh a t).2 (ht.2.trans ((hL t ht.1).2 ⟨a, rfl⟩))
  have hUpperFinite : upperCross.Finite := S.finite_toSet.subset (fun _ ht => ht.1)
  have hUpperNonempty : upperCross.Nonempty := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨Q a, hUpperCross a⟩
  have hUpperLeast : IsLeast upperCross (sInf upperCross) :=
    ⟨hUpperNonempty.csInf_mem hUpperFinite, fun _ ht => csInf_le hUpperFinite.bddBelow ht⟩
  have hQMin : IsLeast (range Q) (sInf upperCross) := by
    obtain ⟨a, ha⟩ := (hU _ hUpperLeast.1.1).1
    have hQa : Q a ≤ sInf upperCross := by
      apply (hThresh a _).2
      change F a (sInf upperCross) = U (sInf upperCross) at ha
      rw [ha]
      exact hUpperLeast.1.2
    refine ⟨⟨a, hQa.antisymm (hUpperLeast.2 (hUpperCross a))⟩, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact hUpperLeast.2 (hUpperCross b)
  exact ⟨sInf upperCross, sSup (range Q), hUpperLeast, hLowerLeast, hQMin, hQMax⟩

/-- The admissible overlap masses give every fair binary coupling from Exercise 31.1. -/
def fairBinaryOverlap := {z : ℝ // z ∈ Icc (0 : ℝ) (1 / 2)}

def fairBinaryOverlapCDF (z : fairBinaryOverlap) : StieltjesFunction ℝ :=
  fairBinarySumCDF (fairBinaryCoupling z.val) (fairBinaryCoupling_admissible z.property)

theorem fairBinaryOverlapCDF_atBot (z : fairBinaryOverlap) : Tendsto (fairBinaryOverlapCDF z) atBot (𝓝 0) := by
  have hConst : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  unfold fairBinaryOverlapCDF
  rw [fairBinarySumCDF_apply]
  simp [not_le.mpr ht, show ¬ (1 : ℝ) ≤ t by linarith, show ¬ (2 : ℝ) ≤ t by linarith]

theorem fairBinaryOverlapCDF_atTop (z : fairBinaryOverlap) : Tendsto (fairBinaryOverlapCDF z) atTop (𝓝 1) := by
  have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  unfold fairBinaryOverlapCDF
  rw [fairBinarySumCDF_apply]
  norm_num [show (0 : ℝ) ≤ t by linarith, show (1 : ℝ) ≤ t by linarith, ht]
  ring

theorem fairBinaryOverlap_quantile (z : fairBinaryOverlap) {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    cdfLeftQuantile (fairBinaryOverlapCDF z) u = if u ≤ z.val then 0 else if u ≤ 1 - z.val then 1 else 2 := by
  have hZ := z.property
  have hLevel : {t | u ≤ fairBinaryOverlapCDF z t} =
      Ici (if u ≤ z.val then 0 else if u ≤ 1 - z.val then 1 else 2) := by
    ext t
    change u ≤ fairBinaryOverlapCDF z t ↔ (if u ≤ z.val then 0 else if u ≤ 1 - z.val then 1 else 2) ≤ t
    unfold fairBinaryOverlapCDF
    rw [fairBinarySumCDF_apply]
    split_ifs <;> constructor <;> intro h <;> linarith [hZ.1, hZ.2]
  rw [cdfLeftQuantile, hLevel, csInf_Ici]

def fairBinaryLowerEnvelope (t : ℝ) : ℝ := if t < 1 then 0 else if t < 2 then 1 / 2 else 1

def fairBinaryUpperEnvelope (t : ℝ) : ℝ := if t < 0 then 0 else if t < 1 then 1 / 2 else 1

theorem fairBinaryOverlap_CDF_envelopes (t : ℝ) :
    IsLeast (range fun z => fairBinaryOverlapCDF z t) (fairBinaryLowerEnvelope t) ∧
    IsGreatest (range fun z => fairBinaryOverlapCDF z t) (fairBinaryUpperEnvelope t) := by
  let same : fairBinaryOverlap := ⟨1 / 2, ⟨by norm_num, le_rfl⟩⟩
  let cross : fairBinaryOverlap := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  have hLowerWitness : fairBinaryOverlapCDF (if t < 1 then cross else same) t = fairBinaryLowerEnvelope t := by
    unfold fairBinaryOverlapCDF fairBinaryLowerEnvelope
    rw [fairBinarySumCDF_apply]
    split_ifs <;> (try dsimp [same, cross]) <;> linarith
  have hUpperWitness : fairBinaryOverlapCDF (if t < 1 then same else cross) t = fairBinaryUpperEnvelope t := by
    unfold fairBinaryOverlapCDF fairBinaryUpperEnvelope
    rw [fairBinarySumCDF_apply]
    split_ifs <;> (try dsimp [same, cross]) <;> linarith
  refine ⟨⟨⟨_, hLowerWitness⟩, ?_⟩, ⟨⟨_, hUpperWitness⟩, ?_⟩⟩
  · rintro _ ⟨z, rfl⟩
    change fairBinaryLowerEnvelope t ≤ fairBinaryOverlapCDF z t
    unfold fairBinaryOverlapCDF fairBinaryLowerEnvelope
    rw [fairBinarySumCDF_apply]
    split_ifs <;> linarith [z.property.1, z.property.2]
  · rintro _ ⟨z, rfl⟩
    change fairBinaryOverlapCDF z t ≤ fairBinaryUpperEnvelope t
    unfold fairBinaryOverlapCDF fairBinaryUpperEnvelope
    rw [fairBinarySumCDF_apply]
    split_ifs <;> linarith [z.property.1, z.property.2]

/-- Math Workspace anchor: h-b3fc347a69deec27

Exercise 31.5. No one coupling achieves both upper bounds. Nevertheless, both finite
quantile endpoints follow from the indicated first crossings, with a coupling attaining each. -/
theorem fair_binary_distinct_envelope_optimizers :
    fairBinaryUpperEnvelope 0 = 1 / 2 ∧ fairBinaryUpperEnvelope 1 = 1 ∧
    (¬ ∃ (π : Fin 2 → Fin 2 → ℝ) (hπ : admissibleFairBinaryCoupling π),
      fairBinarySumCDF π hπ 0 = fairBinaryUpperEnvelope 0 ∧
      fairBinarySumCDF π hπ 1 = fairBinaryUpperEnvelope 1) ∧
    (∀ u : ℝ, 0 < u → u < 1 →
      ∃ qMin qMax : ℝ,
        IsLeast {t | t ∈ ({0, 1, 2} : Finset ℝ) ∧ u ≤ fairBinaryUpperEnvelope t} qMin ∧
        IsLeast {t | t ∈ ({0, 1, 2} : Finset ℝ) ∧ u ≤ fairBinaryLowerEnvelope t} qMax ∧
        IsLeast {q | ∃ (π : Fin 2 → Fin 2 → ℝ) (hπ : admissibleFairBinaryCoupling π),
          cdfLeftQuantile (fairBinarySumCDF π hπ) u = q} qMin ∧
        IsGreatest {q | ∃ (π : Fin 2 → Fin 2 → ℝ) (hπ : admissibleFairBinaryCoupling π),
          cdfLeftQuantile (fairBinarySumCDF π hπ) u = q} qMax) := by
  have h0 : fairBinaryUpperEnvelope 0 = 1 / 2 := by norm_num [fairBinaryUpperEnvelope]
  have h1 : fairBinaryUpperEnvelope 1 = 1 := by norm_num [fairBinaryUpperEnvelope]
  refine ⟨h0, h1, ?_, ?_⟩
  · rintro ⟨π, hπ, hZero, hOne⟩
    obtain ⟨z, _, rfl⟩ := (fairBinaryCoupling_iff π).1 hπ
    obtain ⟨hF0, hF1⟩ := fairBinarySumCDF_integer_thresholds z hπ
    rw [hF0, h0] at hZero
    rw [hF1, h1] at hOne
    linarith
  · intro u hu hu₁
    haveI : Nonempty fairBinaryOverlap := ⟨⟨0, ⟨le_rfl, by norm_num⟩⟩⟩
    have hRange :
        {q | ∃ (π : Fin 2 → Fin 2 → ℝ) (hπ : admissibleFairBinaryCoupling π),
          cdfLeftQuantile (fairBinarySumCDF π hπ) u = q} =
            range (fun z => cdfLeftQuantile (fairBinaryOverlapCDF z) u) := by
      ext q
      constructor
      · rintro ⟨π, hπ, rfl⟩
        obtain ⟨z, hz, rfl⟩ := (fairBinaryCoupling_iff π).1 hπ
        exact ⟨⟨z, hz⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨fairBinaryCoupling z.val, fairBinaryCoupling_admissible z.property, rfl⟩
    rw [hRange]
    apply finite_quantile_envelope_crossings fairBinaryOverlapCDF _ _ _ hu hu₁
      fairBinaryOverlapCDF_atBot fairBinaryOverlapCDF_atTop
    · intro z
      rw [fairBinaryOverlap_quantile z hu hu₁.le]
      split_ifs <;> simp
    · exact fun t _ => (fairBinaryOverlap_CDF_envelopes t).1
    · exact fun t _ => (fairBinaryOverlap_CDF_envelopes t).2

end

end MathLibrary.UncertaintyQuantification
