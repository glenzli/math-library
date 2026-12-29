import MathLibrary.MathematicalRelativity.CuspFermatReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-! Actual real root regions of the normalized cusp cubic. -/

open Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- cuspCubicHeight.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
noncomputable def cuspCubicHeight (u : ℝ) : ℝ := 2 * (Real.sqrt (-u / 3)) ^ 3

private noncomputable def cuspProfile (u q : ℝ) : ℝ := q ^ 3 + u * q

private theorem root_iff_profile (u v q : ℝ) :
    cuspCubic u v q = 0 ↔ cuspProfile u q = v := sub_eq_zero

private theorem cusp_profile_continuous (u : ℝ) : Continuous (cuspProfile u) := by
  unfold cuspProfile
  fun_prop

private theorem cusp_profile_deriv (u q : ℝ) : deriv (cuspProfile u) q = u + 3 * q ^ 2 := by
  have he : cuspProfile u = cuspCubic u 0 := by funext x; simp [cuspProfile,cuspCubic]
  rw [he, (cusp_cubic_hasDerivAt u 0 q).deriv]

private theorem cusp_profile_large (u v d : ℝ) :
    ∃ r > max d 0, cuspProfile u (-r) < v ∧ v < cuspProfile u r := by
  let r := |u| + |v| + |d| + 2
  have hr1 : 1 ≤ r := by
    dsimp [r]
    linarith [abs_nonneg u, abs_nonneg v, abs_nonneg d]
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hd : d < r := by
    dsimp [r]
    linarith [le_abs_self d, abs_nonneg u, abs_nonneg v]
  have hrv : |v| < r := by
    dsimp [r]
    linarith [abs_nonneg u, abs_nonneg d]
  have hs : r ≤ r ^ 2 := by
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hS : 1 ≤ r ^ 2 + u := by
    have hAbs := neg_abs_le u
    dsimp [r] at hs
    linarith [abs_nonneg v, abs_nonneg d]
  have hP : r ≤ cuspProfile u r := by
    unfold cuspProfile
    nlinarith [mul_le_mul_of_nonneg_left hS hr.le]
  have hn : cuspProfile u (-r) = -cuspProfile u r := by
    unfold cuspProfile
    ring
  refine ⟨r, max_lt hd hr, ?_, (le_abs_self v).trans_lt (hrv.trans_le hP)⟩
  rw [hn]
  linarith [neg_abs_le v, hrv.trans_le hP]

private theorem cusp_profile_intermediate {u v a b : ℝ} (hab : a ≤ b)
    (h₀ : cuspProfile u a ≤ v) (h₁ : v ≤ cuspProfile u b) :
    ∃ x ∈ Icc a b, cuspProfile u x = v :=
  intermediate_value_Icc hab (cusp_profile_continuous u).continuousOn ⟨h₀, h₁⟩

private theorem cusp_profile_intermediate_rev {u v a b : ℝ} (hab : a ≤ b)
    (h₀ : cuspProfile u b ≤ v) (h₁ : v ≤ cuspProfile u a) :
    ∃ x ∈ Icc a b, cuspProfile u x = v :=
  intermediate_value_Icc' hab (cusp_profile_continuous u).continuousOn ⟨h₀, h₁⟩

private theorem cusp_profile_shape {u : ℝ} (hu : u < 0) :
    let d := Real.sqrt (-u / 3)
    0 < d ∧ cuspProfile u (-d) = cuspCubicHeight u ∧ cuspProfile u d = -cuspCubicHeight u ∧
      StrictMonoOn (cuspProfile u) (Iic (-d)) ∧ StrictAntiOn (cuspProfile u) (Icc (-d) d) ∧
      StrictMonoOn (cuspProfile u) (Ici d) := by
  let d := Real.sqrt (-u / 3)
  have hArg : 0 < -u / 3 := div_pos (neg_pos.mpr hu) (by norm_num)
  have hd : 0 < d := Real.sqrt_pos.mpr hArg
  have hdsq : d ^ 2 = -u / 3 := Real.sq_sqrt hArg.le
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩
  · change (-d) ^ 3 + u * (-d) = 2 * d ^ 3
    linear_combination -3 * d * hdsq
  · change d ^ 3 + u * d = -(2 * d ^ 3)
    linear_combination 3 * d * hdsq
  · apply strictMonoOn_of_deriv_pos (convex_Iic _) (cusp_profile_continuous u).continuousOn
    intro q hq
    rw [interior_Iic] at hq
    have hqd : q < -d := hq
    have hQ : d < -q := by linarith
    have hSq := (sq_lt_sq₀ hd.le (hd.le.trans hQ.le)).mpr hQ
    rw [neg_sq] at hSq
    rw [cusp_profile_deriv]
    linarith
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cusp_profile_continuous u).continuousOn
    intro q hq
    rw [interior_Icc] at hq
    have hSq := sq_lt_sq' hq.1 hq.2
    rw [cusp_profile_deriv]
    linarith
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) (cusp_profile_continuous u).continuousOn
    intro q hq
    rw [interior_Ici] at hq
    have hSq := (sq_lt_sq₀ hd.le (hd.le.trans (le_of_lt hq))).mpr hq
    rw [cusp_profile_deriv]
    linarith

/-- cusp cubic nonnegative u unique.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_nonnegative_u_unique {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    ∃! q : ℝ, cuspCubic u v q = 0 := by
  have hMono : StrictMono (cuspProfile u) := by
    intro a b hab
    exact add_lt_add_of_lt_of_le ((show Odd 3 by decide).strictMono_pow hab)
      (mul_le_mul_of_nonneg_left hab.le hu)
  obtain ⟨r, hr, hL, hR⟩ := cusp_profile_large u v 0
  have hR0 : 0 < r := (le_max_right _ _).trans_lt hr
  obtain ⟨q, _, hq⟩ := cusp_profile_intermediate (a := -r) (b := r) (by linarith) hL.le hR.le
  exact ⟨q, (root_iff_profile u v q).mpr hq, fun z hz => hMono.injective
    (((root_iff_profile u v z).mp hz).trans hq.symm)⟩

/-- cusp cubic inside exact roots.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_inside_exact_roots {u v : ℝ} (hu : u < 0) (hv : |v| < cuspCubicHeight u) :
    let d := Real.sqrt (-u / 3)
    ∃ a b c : ℝ, a < -d ∧ -d < b ∧ b < d ∧ d < c ∧
      ∀ q : ℝ, cuspCubic u v q = 0 ↔ q = a ∨ q = b ∨ q = c := by
  let d := Real.sqrt (-u / 3)
  obtain ⟨hd, hLd, hRd, hLmono, hMid, hRmono⟩ := cusp_profile_shape hu
  obtain ⟨r, hr, hRl, hRr⟩ := cusp_profile_large u v d
  have hdr : d < r := (le_max_left _ _).trans_lt hr
  have hLow : cuspProfile u d < v := by rw [hRd]; exact (abs_lt.mp hv).1
  have hHigh : v < cuspProfile u (-d) := by rw [hLd]; exact (abs_lt.mp hv).2
  have hMd : -d ≤ d := by linarith
  obtain ⟨a, ha, hA⟩ := cusp_profile_intermediate (neg_le_neg hdr.le) hRl.le hHigh.le
  obtain ⟨b, hb, hB⟩ := cusp_profile_intermediate_rev hMd hLow.le hHigh.le
  obtain ⟨c, hc, hC⟩ := cusp_profile_intermediate hdr.le hLow.le hRr.le
  have ha' : a < -d := lt_of_le_of_ne ha.2 (fun he => hHigh.ne' (he ▸ hA))
  have hb₀ : -d < b := lt_of_le_of_ne hb.1 (fun he => hHigh.ne (he ▸ hB.symm))
  have hb₁ : b < d := lt_of_le_of_ne hb.2 (fun he => hLow.ne (he ▸ hB))
  have hc' : d < c := lt_of_le_of_ne hc.1 (fun he => hLow.ne' (he ▸ hC.symm))
  refine ⟨a, b, c, ha', hb₀, hb₁, hc', fun q => ?_⟩
  rw [root_iff_profile]
  constructor
  · intro hq
    by_cases hL : q ≤ -d
    · exact Or.inl (hLmono.injOn hL ha'.le (hq.trans hA.symm))
    · by_cases hR : d ≤ q
      · exact Or.inr (Or.inr (hRmono.injOn hR hc'.le (hq.trans hC.symm)))
      · exact Or.inr (Or.inl (hMid.injOn ⟨le_of_not_ge hL, le_of_not_ge hR⟩
          ⟨hb₀.le, hb₁.le⟩ (hq.trans hB.symm)))
  · rintro (rfl | rfl | rfl)
    · exact hA
    · exact hB
    · exact hC

/-- cusp cubic outside unique.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_outside_unique {u v : ℝ} (hu : u < 0) (hv : cuspCubicHeight u < |v|) :
    ∃! q : ℝ, cuspCubic u v q = 0 := by
  let d := Real.sqrt (-u / 3)
  obtain ⟨hd, hLd, hRd, hLmono, hMid, hRmono⟩ := cusp_profile_shape hu
  obtain ⟨r, hr, hRl, hRr⟩ := cusp_profile_large u v d
  have hdr : d < r := (le_max_left _ _).trans_lt hr
  have hMd : -d ≤ d := by linarith
  rcases lt_or_ge v 0 with hV | hV
  · rw [abs_of_neg hV] at hv
    have hBelow : v < cuspProfile u d := by rw [hRd]; linarith
    have hLeft : v ≤ cuspProfile u (-d) := by
      have hMon := hMid.antitoneOn (show -d ∈ Icc (-d) d from ⟨le_rfl, hMd⟩)
        (show d ∈ Icc (-d) d from ⟨hMd, le_rfl⟩) hMd
      exact hBelow.le.trans hMon
    obtain ⟨a, ha, hA⟩ := cusp_profile_intermediate (neg_le_neg hdr.le) hRl.le hLeft
    refine ⟨a, (root_iff_profile u v a).mpr hA, fun q hq => ?_⟩
    change cuspCubic u v q = 0 at hq
    rw [root_iff_profile] at hq
    have hQ : q ≤ -d := by
      by_contra! hn
      rcases le_or_gt q d with hqd | hqd
      · have hM := hMid.antitoneOn (show q ∈ Icc (-d) d from ⟨hn.le, hqd⟩)
          (show d ∈ Icc (-d) d from ⟨hMd, le_rfl⟩) hqd
        linarith
      · have hM := hRmono.monotoneOn (mem_Ici.mpr (le_refl d))
          (show q ∈ Ici d from hqd.le) hqd.le
        linarith
    exact hLmono.injOn hQ ha.2 (hq.trans hA.symm)
  · rw [abs_of_nonneg hV] at hv
    have hAbove : cuspProfile u (-d) < v := by rwa [hLd]
    have hRight : cuspProfile u d ≤ v := by
      have hMon := hMid.antitoneOn (show -d ∈ Icc (-d) d from ⟨le_rfl, hMd⟩)
        (show d ∈ Icc (-d) d from ⟨hMd, le_rfl⟩) hMd
      exact hMon.trans hAbove.le
    obtain ⟨c, hc, hC⟩ := cusp_profile_intermediate hdr.le hRight hRr.le
    refine ⟨c, (root_iff_profile u v c).mpr hC, fun q hq => ?_⟩
    change cuspCubic u v q = 0 at hq
    rw [root_iff_profile] at hq
    have hQ : d ≤ q := by
      by_contra! hn
      rcases le_or_gt q (-d) with hqd | hqd
      · have hM := hLmono.monotoneOn (show q ∈ Iic (-d) from hqd)
          (mem_Iic.mpr (le_refl (-d))) hqd
        linarith
      · have hM := hMid.antitoneOn (show -d ∈ Icc (-d) d from ⟨le_rfl, hMd⟩)
          (show q ∈ Icc (-d) d from ⟨hqd.le, hn.le⟩) hqd.le
        linarith
    exact hRmono.injOn hQ hc.1 (hq.trans hC.symm)

/-- cusp cubic caustic iff.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_caustic_iff (u v t : ℝ) :
    cuspCubic u v t = 0 ∧ deriv (cuspCubic u v) t = 0 ↔ u = -3 * t ^ 2 ∧ v = -2 * t ^ 3 := by
  rw [(cusp_cubic_hasDerivAt u v t).deriv]
  constructor
  · rintro ⟨hP, hD⟩
    have hu : u = -3 * t ^ 2 := by linarith
    rw [hu] at hP
    unfold cuspCubic at hP
    exact ⟨hu, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩
    unfold cuspCubic
    constructor <;> ring

/-- cusp cubic caustic factor.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_caustic_factor (t q : ℝ) :
    cuspCubic (-3 * t ^ 2) (-2 * t ^ 3) q = (q - t) ^ 2 * (q + 2 * t) := by
  unfold cuspCubic
  ring

/-- cusp cubic boundary factor.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_boundary_factor {u v : ℝ} (hu : u < 0) (hv : |v| = cuspCubicHeight u) :
    ∃ t : ℝ, t ≠ 0 ∧ u = -3 * t ^ 2 ∧ v = -2 * t ^ 3 ∧
      ∀ q : ℝ, cuspCubic u v q = (q - t) ^ 2 * (q + 2 * t) := by
  let d := Real.sqrt (-u / 3)
  have hArg : 0 < -u / 3 := div_pos (neg_pos.mpr hu) (by norm_num)
  have hd : 0 < d := Real.sqrt_pos.mpr hArg
  have hdsq : d ^ 2 = -u / 3 := Real.sq_sqrt hArg.le
  have hU : u = -3 * d ^ 2 := by linarith
  rcases lt_or_ge v 0 with h | h
  · rw [abs_of_neg h] at hv
    have hV : v = -2 * d ^ 3 := by change -v = 2 * d ^ 3 at hv; linarith
    exact ⟨d, hd.ne', hU, hV, fun q => by rw [hU, hV, cusp_cubic_caustic_factor]⟩
  · rw [abs_of_nonneg h] at hv
    have hV : v = -2 * (-d) ^ 3 := by change v = 2 * d ^ 3 at hv; rw [hv]; ring
    have hU' : u = -3 * (-d) ^ 2 := by rwa [neg_sq]
    exact ⟨-d, neg_ne_zero.mpr hd.ne', hU', hV, fun q => by rw [hU', hV, cusp_cubic_caustic_factor]⟩

/-- cusp cubic triple origin.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_triple_origin (q : ℝ) : cuspCubic 0 0 q = q ^ 3 := by
  simp [cuspCubic]

/-- cusp cubic three iff.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_three_iff (u v : ℝ) :
    ({q : ℝ | cuspCubic u v q = 0} : Set ℝ).ncard = 3 ↔ u < 0 ∧ |v| < cuspCubicHeight u := by
  let R := {q : ℝ | cuspCubic u v q = 0}
  have hOne (h : ∃! q : ℝ, cuspCubic u v q = 0) : R.ncard = 1 := by
    obtain ⟨q, hq, h⟩ := h
    apply ncard_eq_one.mpr
    refine ⟨q, Set.ext fun x => ?_⟩
    exact ⟨h x, fun e => (mem_singleton_iff.mp e).symm ▸ hq⟩
  change R.ncard = 3 ↔ _
  constructor
  · intro h
    have hu : u < 0 := by
      by_contra! hn
      have h1 := hOne (cusp_cubic_nonnegative_u_unique hn v)
      omega
    refine ⟨hu, ?_⟩
    rcases lt_trichotomy |v| (cuspCubicHeight u) with hi | he | ho
    · exact hi
    · obtain ⟨t, ht, _, _, hF⟩ := cusp_cubic_boundary_factor hu he
      have hEq : R = {t, -2 * t} := by
        ext q
        change cuspCubic u v q = 0 ↔ q ∈ ({t, -2 * t} : Set ℝ)
        rw [hF, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero,
          mem_insert_iff, mem_singleton_iff, ← sub_eq_zero (a := q) (b := -2 * t)]
        ring_nf
      have hNe : t ≠ -2 * t := fun h => ht (by linarith)
      have h2 : R.ncard = 2 := hEq ▸ ncard_pair hNe
      omega
    · have h1 := hOne (cusp_cubic_outside_unique hu ho)
      omega
  · rintro ⟨hu, hv⟩
    obtain ⟨a, b, c, ha, hb₀, hb₁, hc, hF⟩ := cusp_cubic_inside_exact_roots hu hv
    refine ncard_eq_three.mpr ⟨a, b, c, (ha.trans hb₀).ne, ((ha.trans hb₀).trans (hb₁.trans hc)).ne,
      (hb₁.trans hc).ne, Set.ext fun q => ?_⟩
    simpa only [mem_insert_iff, mem_singleton_iff] using hF q

/-- cusp cubic inside derivative signs.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_inside_derivative_signs {u v a b c : ℝ} (hu : u < 0)
    (ha : a < -Real.sqrt (-u / 3)) (hb₀ : -Real.sqrt (-u / 3) < b)
    (hb₁ : b < Real.sqrt (-u / 3)) (hc : Real.sqrt (-u / 3) < c) :
    0 < deriv (cuspCubic u v) a ∧ deriv (cuspCubic u v) b < 0 ∧
      0 < deriv (cuspCubic u v) c := by
  let d := Real.sqrt (-u / 3)
  have hArg : 0 < -u / 3 := div_pos (neg_pos.mpr hu) (by norm_num)
  have hD : 0 < d := Real.sqrt_pos.mpr hArg
  have hDSq : d ^ 2 = -u / 3 := Real.sq_sqrt hArg.le
  have hA := (sq_lt_sq₀ hD.le (by linarith : 0 ≤ -a)).mpr (by linarith : d < -a)
  rw [neg_sq] at hA
  have hB := sq_lt_sq' hb₀ hb₁
  have hC := (sq_lt_sq₀ hD.le (by linarith : 0 ≤ c)).mpr hc
  simp only [(cusp_cubic_hasDerivAt _ _ _).deriv]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem cusp_reduced_second (u v q : ℝ) :
    deriv (deriv (cuspFermatReduced u v)) q = deriv (cuspCubic u v) q := by
  have h : deriv (cuspFermatReduced u v) = cuspCubic u v :=
    funext fun t => (cusp_fermat_reduced_hasDerivAt u v t).deriv
  rw [h]

private theorem cusp_reduced_continuous (u v : ℝ) : Continuous (cuspFermatReduced u v) := by
  unfold cuspFermatReduced
  fun_prop

/-- cusp fermat minimum.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_fermat_minimum {u v q : ℝ} (hRoot : cuspCubic u v q = 0)
    (hD : 0 < deriv (cuspCubic u v) q) : IsLocalMin (cuspFermat u v) (cuspImage u q) := by
  have hFirst : deriv (cuspFermatReduced u v) q = 0 :=
    (cusp_fermat_reduced_hasDerivAt u v q).deriv.trans hRoot
  have hSecond : 0 < deriv (deriv (cuspFermatReduced u v)) q := by rwa [cusp_reduced_second]
  have hMin := isLocalMin_of_deriv_deriv_pos hSecond hFirst (cusp_reduced_continuous u v).continuousAt
  have hProj : ContinuousAt (Prod.snd : ℝ × ℝ → ℝ) (cuspImage u q) := continuous_snd.continuousAt
  have hNear := hProj.tendsto.eventually
    (show ∀ᶠ z in 𝓝 q, cuspFermatReduced u v q ≤ cuspFermatReduced u v z from hMin)
  refine hNear.mono fun z hz => ?_
  rw [cusp_fermat_at_image, cusp_fermat_completed_square]
  exact hz.trans (le_add_of_nonneg_left (by positivity))

private theorem two_local_extrema_second_zero {f : ℝ → ℝ} {q : ℝ}
    (hMin : IsLocalMin f q) (hMax : IsLocalMax f q) : deriv (deriv f) q = 0 := by
  have he : f =ᶠ[𝓝 q] fun _ => f q := by
    filter_upwards [show ∀ᶠ t in 𝓝 q, f q ≤ f t from hMin, show ∀ᶠ t in 𝓝 q, f t ≤ f q from hMax] with _ hm hM
    exact hM.antisymm hm
  simpa using he.deriv.deriv_eq

/-- cusp fermat saddle.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_fermat_saddle {u v q : ℝ} (hRoot : cuspCubic u v q = 0)
    (hD : deriv (cuspCubic u v) q < 0) :
    fderiv ℝ (cuspFermat u v) (cuspImage u q) = 0 ∧
      ¬ IsLocalExtr (cuspFermat u v) (cuspImage u q) := by
  have hRoot' : fderiv ℝ (cuspFermat u v) (cuspImage u q) = 0 :=
    (cusp_fermat_stationary_iff _ _ _).mpr ⟨rfl, hRoot⟩
  refine ⟨hRoot', ?_⟩
  let x := cuspImage u q
  let φ := cuspFermat u v
  let W := cuspFermatReduced u v
  have hFirst : deriv W q = 0 := (cusp_fermat_reduced_hasDerivAt u v q).deriv.trans hRoot
  have hSecond : deriv (deriv W) q < 0 := (cusp_reduced_second u v q).symm ▸ hD
  have hMaxW := isLocalMax_of_deriv_deriv_neg hSecond hFirst (cusp_reduced_continuous u v).continuousAt
  change ¬ (IsLocalMin φ x ∨ IsLocalMax φ x)
  rintro (hMin | hMax)
  · have hCont : Continuous (cuspImage u) := by unfold cuspImage; fun_prop
    have hMinW : IsLocalMin W q := by
      have he : φ ∘ cuspImage u = W := funext (cusp_fermat_at_image u v)
      rw [← he]
      exact IsLocalMin.comp_continuous (g := cuspImage u) hMin hCont.continuousAt
    exact hSecond.ne (two_local_extrema_second_zero hMinW hMaxW)
  · let line := fun t : ℝ => (x.1 + t, q)
    let f := fun t : ℝ => t ^ 2 / 2 + W q
    have hCont : Continuous line := by unfold line; fun_prop
    have hEq : φ ∘ line = f := by
      funext t
      change cuspFermat u v (x.1 + t, q) = t ^ 2 / 2 + W q
      rw [cusp_fermat_completed_square]
      dsimp [x, cuspImage, W]
      ring
    have hD1 : deriv f = id := by
      funext t
      have h := (((hasDerivAt_pow 2 t).div_const 2).add_const (W q)).deriv
      change deriv f t = t
      rw [h]
      ring
    have hD2 : deriv (deriv f) 0 = 1 := by
      rw [hD1]
      exact (hasDerivAt_id (0 : ℝ)).deriv
    have hf : Continuous f := by unfold f; fun_prop
    have hfMin := isLocalMin_of_deriv_deriv_pos (by rw [hD2]; norm_num)
      (by rw [hD1]; rfl) hf.continuousAt
    have hMaxF : IsLocalMax f 0 := by
      rw [← hEq]
      apply IsLocalMax.comp_continuous _ hCont.continuousAt
      simpa [line, x, cuspImage] using hMax
    have hz := two_local_extrema_second_zero hfMin hMaxF
    rw [hD2] at hz
    norm_num at hz

/-- cusp fermat inside types.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_fermat_inside_types {u v : ℝ} (hu : u < 0) (hv : |v| < cuspCubicHeight u) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧
      (∀ x : ℝ × ℝ, fderiv ℝ (cuspFermat u v) x = 0 ↔
        x = cuspImage u a ∨ x = cuspImage u b ∨ x = cuspImage u c) ∧
      IsLocalMin (cuspFermat u v) (cuspImage u a) ∧
      ¬ IsLocalExtr (cuspFermat u v) (cuspImage u b) ∧
      IsLocalMin (cuspFermat u v) (cuspImage u c) := by
  obtain ⟨a, b, c, ha, hb₀, hb₁, hc, hRoots⟩ := cusp_cubic_inside_exact_roots hu hv
  obtain ⟨hDA, hDB, hDC⟩ := cusp_cubic_inside_derivative_signs (v := v) hu ha hb₀ hb₁ hc
  have hA := (hRoots a).mpr (Or.inl rfl)
  have hB := (hRoots b).mpr (Or.inr (Or.inl rfl))
  have hC := (hRoots c).mpr (Or.inr (Or.inr rfl))
  refine ⟨a, b, c, ha.trans hb₀, hb₁.trans hc, fun x => ?_, cusp_fermat_minimum hA hDA,
    (cusp_fermat_saddle hB hDB).2, cusp_fermat_minimum hC hDC⟩
  rw [cusp_fermat_stationary_iff, hRoots]
  constructor
  · rintro ⟨hx, hr | hr | hr⟩
    · exact Or.inl (hx.trans (congrArg (cuspImage u) hr))
    · exact Or.inr (Or.inl (hx.trans (congrArg (cuspImage u) hr)))
    · exact Or.inr (Or.inr (hx.trans (congrArg (cuspImage u) hr)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- cusp cubic homogeneous.
Math Workspace anchor: h-a28013655f27911c -/
theorem cusp_cubic_homogeneous (h A B z : ℝ) :
    cuspCubic (-h ^ 2 * A) (h ^ 3 * B) (h * z) = h ^ 3 * cuspCubic (-A) B z ∧
      cuspImage (-h ^ 2 * A) (h * z) = (h ^ 2 * (-A - z ^ 2 / 2), h * z) ∧
      cuspFermatReduced (-h ^ 2 * A) (h ^ 3 * B) (h * z) = h ^ 4 * cuspFermatReduced (-A) B z ∧
      cuspSignedMagnification (-h ^ 2 * A) (h * z) = (h ^ 2)⁻¹ / (3 * z ^ 2 - A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cuspCubic
    ring
  · unfold cuspImage
    exact Prod.ext (by dsimp; ring) rfl
  · unfold cuspFermatReduced
    ring
  · rw [cusp_signed_magnification_eq _ 0, (cusp_cubic_hasDerivAt _ _ _).deriv,
      show -(h ^ 2) * A + 3 * (h * z) ^ 2 = h ^ 2 * (3 * z ^ 2 - A) by ring,
      div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- cusp fermat pair delay homogeneous.
Math Workspace anchor: h-a28013655f27911c -/
theorem cusp_fermat_pair_delay_homogeneous (h A B z w : ℝ) :
    cuspFermat (-h ^ 2 * A) (h ^ 3 * B) (cuspImage (-h ^ 2 * A) (h * z)) -
        cuspFermat (-h ^ 2 * A) (h ^ 3 * B) (cuspImage (-h ^ 2 * A) (h * w)) =
      h ^ 4 * (cuspFermatReduced (-A) B z - cuspFermatReduced (-A) B w) := by
  rw [cusp_fermat_at_image, cusp_fermat_at_image, (cusp_cubic_homogeneous h A B z).2.2.1,
    (cusp_cubic_homogeneous h A B w).2.2.1]
  ring

/-- cusp homogeneous roots iff.
Math Workspace anchor: h-a28013655f27911c -/
theorem cusp_homogeneous_roots_iff {h : ℝ} (hh : h ≠ 0) (A B q : ℝ) :
    cuspCubic (-h ^ 2 * A) (h ^ 3 * B) q = 0 ↔ cuspCubic (-A) B (q / h) = 0 := by
  conv_lhs => rw [← mul_div_cancel₀ q hh]
  rw [(cusp_cubic_homogeneous h A B (q / h)).1, mul_eq_zero, or_iff_right (pow_ne_zero 3 hh)]

/-- cusp cubic fold simple other.
Math Workspace anchor: h-d0e8b339d2ba6dc9 -/
theorem cusp_cubic_fold_simple_other {t : ℝ} (ht : t ≠ 0) :
    deriv (cuspCubic (-3 * t ^ 2) (-2 * t ^ 3)) t = 0 ∧
      0 < deriv (cuspCubic (-3 * t ^ 2) (-2 * t ^ 3)) (-2 * t) := by
  simp only [(cusp_cubic_hasDerivAt _ _ _).deriv]
  exact ⟨by ring, by nlinarith [sq_pos_of_ne_zero ht]⟩

end MathLibrary.MathematicalRelativity
