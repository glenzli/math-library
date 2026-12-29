import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialGraphStrictVolume

noncomputable section

open MeasureTheory Metric Set
open scoped symmDiff

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => sphere (0 : 𝔼[d]) 1

private theorem norm_radial_smul {d : ℕ} (θ : 𝕊[d]) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • (θ : 𝔼[d])‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mem_sphere_zero_iff_norm.mp θ.property, mul_one]

private theorem zero_mem_radial_graph_domain {m : ℕ} {r : 𝕊[m + 1] → ℝ} (hr : ∀ θ, 0 < r θ) :
    0 ∈ radial_graph_domain r := by
  obtain ⟨x, hx⟩ : (𝕊[m + 1]).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  exact ⟨⟨x, hx⟩, 0, le_rfl, hr _, zero_smul ℝ _⟩

/-- Away from the origin, the source's radial domain uses exactly the norm
and the unique unit direction of the ordinary polar coordinate homeomorphism. -/
theorem mem_radial_graph_domain_polar {d : ℕ} (r : 𝕊[d] → ℝ) (x : ({0}ᶜ : Set 𝔼[d])) :
    (x : 𝔼[d]) ∈ radial_graph_domain r ↔
      ‖(x : 𝔼[d])‖ < r ((homeomorphUnitSphereProd 𝔼[d]) x).1 := by
  let e := homeomorphUnitSphereProd 𝔼[d]
  change (x : 𝔼[d]) ∈ radial_graph_domain r ↔ ‖(x : 𝔼[d])‖ < r (e x).1
  rw [← homeomorphUnitSphereProd_apply_snd_coe 𝔼[d] x]
  change (x : 𝔼[d]) ∈ radial_graph_domain r ↔ (e x).2.val < r (e x).1
  constructor
  · rintro ⟨θ, t, ht, hlt, heq⟩
    have ht' : 0 < t := by
      refine lt_of_le_of_ne ht ?_
      intro hz
      have hNonzero : (x : 𝔼[d]) ≠ 0 := x.property
      exact hNonzero (by simpa only [← hz, zero_smul] using heq.symm)
    let p : 𝕊[d] × Ioi (0 : ℝ) := (θ, ⟨t, ht'⟩)
    have hback : e.symm p = x := Subtype.ext (by
      rw [homeomorphUnitSphereProd_symm_apply_coe]
      exact heq)
    have hp : p = e x := e.symm.injective (hback.trans (e.symm_apply_apply x).symm)
    rw [← hp]
    exact hlt
  · intro hlt
    refine ⟨(e x).1, (e x).2, (e x).2.property.le, hlt, ?_⟩
    exact (homeomorphUnitSphereProd_symm_apply_coe _ (e x)).symm.trans
      (congrArg Subtype.val (e.symm_apply_apply x))

/-- A positive constant radial graph bounds the actual open Euclidean ball. -/
theorem radial_graph_domain_const_eq_ball {m : ℕ} {R : ℝ} (hR : 0 < R) :
    radial_graph_domain (fun _ : 𝕊[m + 1] => R) = ball (0 : 𝔼[m + 1]) R := by
  ext x
  by_cases hx : x = 0
  · subst x
    exact iff_of_true (zero_mem_radial_graph_domain (fun _ => hR)) (mem_ball_self hR)
  · let p : ({0}ᶜ : Set 𝔼[m + 1]) := ⟨x, by simpa using hx⟩
    change (p : 𝔼[m + 1]) ∈ radial_graph_domain (fun _ : 𝕊[m + 1] => R) ↔
      (p : 𝔼[m + 1]) ∈ ball 0 R
    rw [mem_radial_graph_domain_polar, mem_ball, dist_zero_right]

/-- The larger pointwise radius gives the exact union of the two graph domains. -/
theorem radial_graph_domain_max {d : ℕ} (r s : 𝕊[d] → ℝ) :
    radial_graph_domain (fun θ => max (r θ) (s θ)) = radial_graph_domain r ∪ radial_graph_domain s := by
  ext x
  constructor
  · rintro ⟨θ, t, ht, h, hx⟩
    rcases lt_max_iff.mp h with hr | hs
    · exact Or.inl ⟨θ, t, ht, hr, hx⟩
    · exact Or.inr ⟨θ, t, ht, hs, hx⟩
  · rintro (⟨θ, t, ht, hr, hx⟩ | ⟨θ, t, ht, hs, hx⟩)
    · exact ⟨θ, t, ht, hr.trans_le (le_max_left _ _), hx⟩
    · exact ⟨θ, t, ht, hs.trans_le (le_max_right _ _), hx⟩

/-- The smaller positive radius gives the exact intersection, including the
origin, which both positive radial domains contain. -/
theorem radial_graph_domain_min {m : ℕ} {r s : 𝕊[m + 1] → ℝ}
    (hr : ∀ θ, 0 < r θ) (hs : ∀ θ, 0 < s θ) :
    radial_graph_domain (fun θ => min (r θ) (s θ)) = radial_graph_domain r ∩ radial_graph_domain s := by
  ext x
  by_cases hx : x = 0
  · subst x
    exact iff_of_true (zero_mem_radial_graph_domain (fun θ => lt_min (hr θ) (hs θ)))
      ⟨zero_mem_radial_graph_domain hr, zero_mem_radial_graph_domain hs⟩
  · let p : ({0}ᶜ : Set 𝔼[m + 1]) := ⟨x, by simpa using hx⟩
    change (p : 𝔼[m + 1]) ∈ radial_graph_domain (fun θ => min (r θ) (s θ)) ↔
      (p : 𝔼[m + 1]) ∈ radial_graph_domain r ∩ radial_graph_domain s
    simp only [mem_inter_iff, mem_radial_graph_domain_polar, lt_min_iff]

/-- The punctured graph domain is a measurable strict subgraph in polar
coordinates. Adding the origin if present preserves measurability. -/
theorem measurableSet_radial_graph_domain {d : ℕ} {r : 𝕊[d] → ℝ} (hr : Continuous r) :
    MeasurableSet (radial_graph_domain r) := by
  let e := homeomorphUnitSphereProd 𝔼[d]
  let T : Set ({0}ᶜ : Set 𝔼[d]) := {x | ‖(x : 𝔼[d])‖ < r (e x).1}
  have hT : MeasurableSet T :=
    (isOpen_lt continuous_subtype_val.norm (hr.comp (continuous_fst.comp e.continuous))).measurableSet
  have hDiffSet : radial_graph_domain r \ {0} =
      (Subtype.val : ({0}ᶜ : Set 𝔼[d]) → 𝔼[d]) '' T := by
    ext x
    constructor
    · rintro ⟨hx, hne⟩
      exact ⟨⟨x, hne⟩, (mem_radial_graph_domain_polar r _).mp hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(mem_radial_graph_domain_polar r x).mpr hx, x.property⟩
  have hDiff : MeasurableSet (radial_graph_domain r \ {0}) := by
    rw [hDiffSet]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).measurableSet_image.mpr hT
  by_cases h₀ : (0 : 𝔼[d]) ∈ radial_graph_domain r
  · convert hDiff.union (measurableSet_singleton (0 : 𝔼[d])) using 1
    ext x
    by_cases hx : x = 0 <;> simp [hx, h₀]
  · convert hDiff using 1
    ext x
    by_cases hx : x = 0 <;> simp [hx, h₀]

/-- A continuous radius on the compact unit sphere gives a domain of finite volume. -/
theorem volume_radial_graph_domain_lt_top {d : ℕ} {r : 𝕊[d] → ℝ} (hr : Continuous r) :
    (volume : Measure 𝔼[d]) (radial_graph_domain r) < ⊤ := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  have hSub : radial_graph_domain r ⊆ ball (0 : 𝔼[d]) R := by
    rintro x ⟨θ, t, ht, hlt, rfl⟩
    rw [mem_ball, dist_zero_right, norm_radial_smul θ ht]
    exact hlt.trans_le ((le_abs_self (r θ)).trans (by simpa only [Real.norm_eq_abs] using hR θ (mem_univ θ)))
  exact (measure_mono hSub).trans_lt measure_ball_lt_top

private theorem pow_max_sub_pow_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ) :
    (max x y) ^ d - (min x y) ^ d = |x ^ d - y ^ d| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h d)), neg_sub]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h d))]

/-- The Lebesgue volume of the actual symmetric difference is the normalized
surface integral of the absolute difference of radial powers. -/
theorem volume_real_radial_graph_symmDiff {m : ℕ} {r s : 𝕊[m + 1] → ℝ}
    (hr : Continuous r) (hs : Continuous s) (hrpos : ∀ θ, 0 < r θ) (hspos : ∀ θ, 0 < s θ) :
    (volume : Measure 𝔼[m + 1]).real (radial_graph_domain r ∆ radial_graph_domain s) =
      (1 / ((m + 1 : ℕ) : ℝ)) * ∫ θ, |r θ ^ (m + 1) - s θ ^ (m + 1)| ∂radialSphereArea m := by
  have hSet : radial_graph_domain r ∆ radial_graph_domain s =
      radial_graph_domain (fun θ => max (r θ) (s θ)) \
        radial_graph_domain (fun θ => min (r θ) (s θ)) := by
    rw [radial_graph_domain_max, radial_graph_domain_min hrpos hspos]
    exact symmDiff_eq_sup_sdiff_inf (a := radial_graph_domain r) (b := radial_graph_domain s)
  have hSub : radial_graph_domain (fun θ => min (r θ) (s θ)) ⊆
      radial_graph_domain (fun θ => max (r θ) (s θ)) := by
    rw [radial_graph_domain_max, radial_graph_domain_min hrpos hspos]
    exact inter_subset_left.trans subset_union_left
  have hMax := hr.max hs
  have hMin := hr.min hs
  have hMaxPos (θ) : 0 < max (r θ) (s θ) := (hrpos θ).trans_le (le_max_left _ _)
  have hMinPos (θ) : 0 < min (r θ) (s θ) := lt_min (hrpos θ) (hspos θ)
  have hMaxInt : Integrable (fun θ => (max (r θ) (s θ)) ^ (m + 1)) (radialSphereArea m) :=
    (hMax.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMinInt : Integrable (fun θ => (min (r θ) (s θ)) ^ (m + 1)) (radialSphereArea m) :=
    (hMin.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hSet, measureReal_diff hSub (measurableSet_radial_graph_domain hMin)
      (volume_radial_graph_domain_lt_top hMax).ne,
    volume_real_radial_graph_hausdorff hMax hMaxPos, volume_real_radial_graph_hausdorff hMin hMinPos,
    ← mul_sub, ← integral_sub hMaxInt hMinInt]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ => pow_max_sub_pow_min (hrpos θ).le (hspos θ).le _)

/-- The true symmetric difference with the unit ball equals the surface
integral of the absolute difference from the unit radial power.

Math Workspace anchor: h-ba3cde540c8ae789
-/
theorem volume_real_radial_graph_symmDiff_unit_ball {m : ℕ} {r : 𝕊[m + 1] → ℝ}
    (hr : Continuous r) (hrpos : ∀ θ, 0 < r θ) :
    (volume : Measure 𝔼[m + 1]).real (radial_graph_domain r ∆ ball 0 1) =
      (1 / ((m + 1 : ℕ) : ℝ)) * ∫ θ, |r θ ^ (m + 1) - 1| ∂radialSphereArea m := by
  rw [← radial_graph_domain_const_eq_ball (m := m) (R := 1) zero_lt_one]
  simpa only [one_pow] using
    volume_real_radial_graph_symmDiff hr continuous_const hrpos (fun _ => zero_lt_one)

end MathLibrary.GeometricMeasureTheory
