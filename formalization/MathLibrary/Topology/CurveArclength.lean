import Mathlib.Analysis.ConstantSpeed
import Mathlib.Topology.Order.Compact

/-!
# Arclength reparameterization of an abstract rectifiable metric curve

The standard extended variation and natural parameterization are reused.
The new argument proves continuous cumulative length on the whole
closed interval, its exact image, and the complete source factorization.
-/

open Set Filter Topology
open scoped ENNReal NNReal

namespace MathLibrary.Topology.CurveArclength

variable {X : Type*} [MetricSpace X]

private theorem continuousOn_cumulative {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hf : BoundedVariationOn γ (Icc a b))
    (hc : ContinuousOn γ (Icc a b)) :
    ContinuousOn (variationOnFromTo γ (Icc a b) a) (Icc a b) := by
  intro x hx
  let S := Icc a b
  let g := variationOnFromTo γ S a
  have ha : a ∈ S := ⟨le_rfl,hab⟩
  have hlv : LocallyBoundedVariationOn γ S := hf.locallyBoundedVariationOn
  have hleft := hf.tendsto_eVariationOn_Icc_zero_left ((hc x hx).mono (inter_subset_left))
  have hright := hf.tendsto_eVariationOn_Icc_zero_right x ((hc x hx).mono (inter_subset_left))
  have hl : Tendsto (fun y => (eVariationOn γ (S ∩ Icc y x)).toReal) (𝓝[S] x) (𝓝 (0 : ℝ)) := by
    simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hleft
  have hr : Tendsto (fun y => (eVariationOn γ (S ∩ Icc x y)).toReal) (𝓝[S] x) (𝓝 (0 : ℝ)) := by
    simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hright
  have hsum : Tendsto (fun y => g x + (eVariationOn γ (S ∩ Icc x y)).toReal -
      (eVariationOn γ (S ∩ Icc y x)).toReal) (𝓝[S] x) (𝓝 (g x)) := by
    simpa only [add_zero, sub_zero] using (tendsto_const_nhds.add hr).sub hl
  change Tendsto g (𝓝[S] x) (𝓝 (g x))
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hadd := variationOnFromTo.add hlv ha hx hy
  rcases le_total x y with hxy | hyx
  · have hz : eVariationOn γ (S ∩ Icc y x) = 0 :=
      eVariationOn.subsingleton γ (by
        intro z hz w hw
        exact le_antisymm (hz.2.2.trans (hxy.trans hw.2.1)) (hw.2.2.trans (hxy.trans hz.2.1)))
    rw [variationOnFromTo.eq_of_le γ S hxy] at hadd
    change g x + (eVariationOn γ (S ∩ Icc x y)).toReal = g y at hadd
    simpa only [hz, ENNReal.toReal_zero, sub_zero] using hadd
  · have hz : eVariationOn γ (S ∩ Icc x y) = 0 :=
      eVariationOn.subsingleton γ (by
        intro z hz w hw
        exact le_antisymm (hz.2.2.trans (hyx.trans hw.2.1)) (hw.2.2.trans (hyx.trans hz.2.1)))
    rw [variationOnFromTo.eq_of_ge γ S hyx] at hadd
    change g x + -(eVariationOn γ (S ∩ Icc y x)).toReal = g y at hadd
    simpa only [hz, ENNReal.toReal_zero, add_zero, sub_eq_add_neg] using hadd

/-- Math Workspace anchor: h-0a46abac971edb00
A continuous finite-length metric curve has a continuous nondecreasing
cumulative length with exactly the interval [0,L] as its image; the
standard natural parameterization is a unique factor on that interval,
is 1-Lipschitz, and has length v-u on each [u,v]. -/
theorem cumulative_and_arclength {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) :
    let L := (eVariationOn γ (Icc a b)).toReal
    let s := variationOnFromTo γ (Icc a b) a
    let α := naturalParameterization γ (Icc a b) a
    (∀ t ∈ Icc a b, s t = (eVariationOn γ (Icc a t)).toReal) ∧
      ContinuousOn s (Icc a b) ∧ MonotoneOn s (Icc a b) ∧
      s '' Icc a b = Icc 0 L ∧
      EqOn (α ∘ s) γ (Icc a b) ∧ LipschitzOnWith 1 α (Icc 0 L) ∧
      (∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, u ≤ v →
        eVariationOn α (Icc u v) = ENNReal.ofReal (v-u)) ∧
      (∀ β : ℝ → X, EqOn (β ∘ s) γ (Icc a b) → EqOn β α (Icc 0 L)) := by
  dsimp only
  let S := Icc a b
  let L := (eVariationOn γ S).toReal
  let s := variationOnFromTo γ S a
  let α := naturalParameterization γ S a
  have ha : a ∈ S := ⟨le_rfl,hab⟩
  have hb : b ∈ S := ⟨hab,le_rfl⟩
  have hlv : LocallyBoundedVariationOn γ S := hf.locallyBoundedVariationOn
  have hs (t : ℝ) (ht : t ∈ S) : s t = (eVariationOn γ (Icc a t)).toReal := by
    change variationOnFromTo γ S a t = _
    rw [variationOnFromTo.eq_of_le γ S ht.1]
    rw [inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2)]
  have hsa : s a = 0 := variationOnFromTo.self _ _ _
  have hsb : s b = L := hs b hb
  have hsc : ContinuousOn s S := continuousOn_cumulative hab hf hc
  have hsm : MonotoneOn s S := variationOnFromTo.monotoneOn hlv ha
  have himage : s '' S = Icc 0 L := by
    change s '' Icc a b = _
    rw [ContinuousOn.image_Icc_of_monotoneOn hab hsc hsm, hsa, hsb]
  have hfactor : EqOn (α ∘ s) γ S := by
    intro t ht
    exact edist_eq_zero.mp (edist_naturalParameterization_eq_zero hlv ha ht)
  have hspeed : HasUnitSpeedOn α (Icc 0 L) := by
    rw [← himage]
    exact has_unit_speed_naturalParameterization γ hlv ha
  have hlength (u : ℝ) (hu : u ∈ Icc 0 L) (v : ℝ) (hv : v ∈ Icc 0 L) (huv : u ≤ v) :
      eVariationOn α (Icc u v) = ENNReal.ofReal (v-u) := by
    have h := hspeed hu hv
    simpa only [inter_eq_right.mpr (Icc_subset_Icc hu.1 hv.2), NNReal.coe_one, one_mul] using h
  have hlip : LipschitzOnWith 1 α (Icc 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm u v, dist_comm (α u) (α v)]
      exact this v hv u hu (le_of_not_ge huv)
    have h := eVariationOn.edist_le α (s := Icc u v) ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩
    rw [hlength u hu v hv huv, edist_dist] at h
    have h' : dist (α u) (α v) ≤ v-u :=
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr huv) |>.mp h
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] using h'
  refine ⟨hs, hsc, hsm, himage, hfactor, hlip, hlength, ?_⟩
  intro β hβ t ht
  obtain ⟨y, hy, rfl⟩ := himage ▸ ht
  exact (hβ hy).trans (hfactor hy).symm


/-- Math Workspace anchor: h-0a46abac971edb00
On the actual subtype of real parameters [0,L], there exists exactly one
curve satisfying the factorization, Lipschitz bound and unit length on
every parameter subinterval. -/
theorem arclength_existsUnique_subtype {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) :
    let L := (eVariationOn γ (Icc a b)).toReal
    let s := variationOnFromTo γ (Icc a b) a
    ∃! α : Icc 0 L → X,
      (∀ t ∈ Icc a b, ∃ ht : s t ∈ Icc 0 L, α ⟨s t, ht⟩ = γ t) ∧
      LipschitzWith 1 α ∧
      (∀ u v : Icc 0 L, u ≤ v →
        eVariationOn α (Icc u v) = ENNReal.ofReal ((v : ℝ) - (u : ℝ))) := by
  dsimp only
  let S := Icc a b
  let L := (eVariationOn γ S).toReal
  let T := Icc 0 L
  let s := variationOnFromTo γ S a
  let α := naturalParameterization γ S a
  let α' : T → X := fun u => α u
  obtain ⟨_, _, _, himage, hfactor, hlip, hlength, _⟩ := cumulative_and_arclength hab hf hc
  have himage' : s '' S = T := himage
  have hfactor' : EqOn (α ∘ s) γ S := hfactor
  have hlip' : LipschitzOnWith 1 α T := hlip
  refine ⟨α', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have hmem : s t ∈ T := by rw [← himage']; exact mem_image_of_mem s ht
    exact ⟨hmem, hfactor' ht⟩
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    exact hlip'.dist_le_mul u u.property v v.property
  · intro u v huv
    have hm : MonotoneOn (Subtype.val : T → ℝ) univ := fun _ _ _ _ h => h
    have h := eVariationOn.comp_inter_Icc_eq_of_monotoneOn α Subtype.val hm
      (mem_univ u) (mem_univ v)
    rw [univ_inter, image_univ, Subtype.range_coe_subtype] at h
    change eVariationOn α' (Icc u v) = eVariationOn α (T ∩ Icc (u : ℝ) (v : ℝ)) at h
    rw [inter_eq_right.mpr (Icc_subset_Icc u.property.1 v.property.2)] at h
    exact h.trans (hlength u u.property v v.property huv)
  · intro β hβ
    funext u
    have hmemb : (u : ℝ) ∈ T := u.property
    have hmemb' : (u : ℝ) ∈ s '' S := by rwa [himage']
    obtain ⟨t, ht, he⟩ := hmemb'
    obtain ⟨hmem, h_eq⟩ := hβ.1 t ht
    have hu : (⟨s t, hmem⟩ : T) = u := Subtype.ext he
    rw [← hu]
    exact h_eq.trans (hfactor' ht).symm

end MathLibrary.Topology.CurveArclength
