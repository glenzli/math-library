import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arc length from the norm of the velocity
Only derivatives within the parameter interval are required, including at endpoints.
-/

namespace MathLibrary.DifferentialGeometry.C1Arclength

open Set MeasureTheory
open scoped Interval RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The length induced by a continuous velocity on an ordered compact segment. -/
noncomputable def arclength (v : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖v t‖

/-- Total length is the extended-real supremum of lengths on compact subintervals. -/
noncomputable def total_arclength (I : Set ℝ) (v : ℝ → E) : ℝ≥0∞ :=
  ⨆ (a : I) (b : I), if (a : ℝ) ≤ b then ENNReal.ofReal (arclength v a b) else 0

omit [CompleteSpace E] in
private theorem continuous_on_of_deriv {f : ℝ → E} {v : ℝ → E} {I : Set ℝ}
    (h : ∀ t ∈ I, HasDerivWithinAt f (v t) I t) : ContinuousOn f I :=
  fun t ht => (h t ht).continuousWithinAt

omit [CompleteSpace E] in
private theorem has_deriv_at_of_mem_Ioo {f : ℝ → E} {v : ℝ → E} {I : Set ℝ} {a b t : ℝ}
    (h : ∀ x ∈ I, HasDerivWithinAt f (v x) I x) (hsub : Icc a b ⊆ I)
    (ht : t ∈ Ioo a b) : HasDerivAt f (v t) t :=
  ((h t (hsub (Ioo_subset_Icc_self ht))).mono (Ioo_subset_Icc_self.trans hsub)).hasDerivAt
    (Ioo_mem_nhds ht.1 ht.2)

private theorem integral_velocity {γ v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) : (∫ t in a..b, v t) = γ b - γ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (continuous_on_of_deriv hγ)
    (fun _ ht => has_deriv_at_of_mem_Ioo hγ Subset.rfl ht) (hv.intervalIntegrable_of_Icc hab)

omit [CompleteSpace E] in
private theorem reparam_deriv {γ v : ℝ → E} {I J : Set ℝ} {φ p : ℝ → ℝ}
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (v t) I t)
    (hφ : ∀ u ∈ J, HasDerivWithinAt φ (p u) J u) (hmap : MapsTo φ J I) :
    ∀ u ∈ J, HasDerivWithinAt (γ ∘ φ) (p u • v (φ u)) J u :=
  fun u hu => (hγ (φ u) (hmap hu)).scomp u (hφ u hu) hmap

omit [CompleteSpace E] in
private theorem arclength_reparam_integral {v : ℝ → E} {I J : Set ℝ} {φ p : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) (hv : ContinuousOn v I)
    (hφ : ∀ u ∈ J, HasDerivWithinAt φ (p u) J u) (hp : ContinuousOn p J)
    (hmap : MapsTo φ J I) (hm : MonotoneOn φ (Icc a b) ∨ AntitoneOn φ (Icc a b)) :
    arclength (fun u => p u • v (φ u)) a b =
      arclength v (min (φ a) (φ b)) (max (φ a) (φ b)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [arclength]
  have hpa : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hpb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt φ (p u) (Icc a b) u :=
    fun u hu => (hφ u (hsub hu)).mono hsub
  have hcv : ContinuousOn (fun t => ‖v t‖) (φ '' uIcc a b) := hv.norm.mono (by
    rw [uIcc_of_le hab.le]
    rintro _ ⟨u, hu, rfl⟩
    exact hmap (hsub hu))
  have hchange : (∫ u in a..b, ‖v (φ u)‖ * p u) = ∫ t in φ a..φ b, ‖v t‖ :=
    intervalIntegral.integral_comp_mul_deriv''
      (by rw [uIcc_of_le hab.le]; exact (continuous_on_of_deriv hφ).mono hsub)
      (by
        rw [min_eq_left hab.le, max_eq_right hab.le]
        exact fun u hu => (has_deriv_at_of_mem_Ioo hφ hsub hu).hasDerivWithinAt)
      (by rw [uIcc_of_le hab.le]; exact hp.mono hsub) hcv
  rcases hm with hm | hm
  · have hend := hm hpa hpb hab.le
    rw [min_eq_left hend, max_eq_right hend]
    unfold arclength
    rw [← hchange]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro u hu
    have hsign : 0 ≤ p u := by
      rw [← (hderiv u hu).derivWithin (uniqueDiffOn_Icc hab u hu)]
      exact hm.derivWithin_nonneg
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsign, mul_comm]
  · have hend := hm hpa hpb hab.le
    rw [min_eq_right hend, max_eq_left hend]
    unfold arclength
    rw [intervalIntegral.integral_symm (φ a) (φ b), ← hchange,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro u hu
    have hsign : p u ≤ 0 := by
      rw [← (hderiv u hu).derivWithin (uniqueDiffOn_Icc hab u hu)]
      exact hm.derivWithin_nonpos
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonpos hsign, mul_comm]

omit [CompleteSpace E] in
/-- Math Workspace anchor: h-853f49554ea64904
A nonstrict increasing or decreasing C¹ reparametrization preserves length on
the corresponding unoriented segment, with its actual chain-rule derivative. -/
theorem arclength_monotone_reparam {γ v : ℝ → E} {I J : Set ℝ} {φ p : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (v t) I t) (hv : ContinuousOn v I)
    (hφ : ∀ u ∈ J, HasDerivWithinAt φ (p u) J u) (hp : ContinuousOn p J)
    (hmap : MapsTo φ J I) (hm : MonotoneOn φ (Icc a b) ∨ AntitoneOn φ (Icc a b)) :
    (∀ u ∈ J, HasDerivWithinAt (γ ∘ φ) (p u • v (φ u)) J u) ∧
      arclength (fun u => p u • v (φ u)) a b =
        arclength v (min (φ a) (φ b)) (max (φ a) (φ b)) :=
  ⟨reparam_deriv hγ hφ hmap, arclength_reparam_integral hab hsub hv hφ hp hmap hm⟩

omit [CompleteSpace E] in
/-- Math Workspace anchor: h-853f49554ea64904
A bijective C¹ parameter map preserves total length. Inverse differentiability
is not needed for this stronger length assertion. -/
theorem total_arclength_bijective_reparam {γ v : ℝ → E} {I J : Set ℝ} {φ p : ℝ → ℝ}
    (hJ : J.OrdConnected) (hγ : ∀ t ∈ I, HasDerivWithinAt γ (v t) I t)
    (hv : ContinuousOn v I) (hφ : ∀ u ∈ J, HasDerivWithinAt φ (p u) J u)
    (hp : ContinuousOn p J) (hbij : BijOn φ J I) :
    (∀ u ∈ J, HasDerivWithinAt (γ ∘ φ) (p u • v (φ u)) J u) ∧
      total_arclength J (fun u => p u • v (φ u)) = total_arclength I v := by
  refine ⟨reparam_deriv hγ hφ hbij.mapsTo, ?_⟩
  have hloc : ∀ a b : J, (a : ℝ) ≤ b →
      arclength (fun t => p t • v (φ t)) a b =
        arclength v (min (φ a) (φ b)) (max (φ a) (φ b)) := by
    intro a b hab
    have hin := hJ.out a.property b.property
    have hc := (continuous_on_of_deriv hφ).mono hin
    have hm := hc.strictMonoOn_of_injOn_Icc' hab (hbij.injOn.mono hin)
    exact arclength_reparam_integral hab hin hv hφ hp hbij.mapsTo
      (hm.imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn)
  have hbound (K : Set ℝ) (w : ℝ → E) (a b : K) (hab : (a : ℝ) ≤ b) :
      ENNReal.ofReal (arclength w a b) ≤ total_arclength K w := by
    have h := le_trans
      (le_iSup (fun s : K => if (a : ℝ) ≤ s then ENNReal.ofReal (arclength w a s) else 0) b)
      (le_iSup (fun t : K => ⨆ u : K, if (t : ℝ) ≤ u then
         ENNReal.ofReal (arclength w t u) else 0) a)
    simpa only [if_pos hab, total_arclength] using h
  apply le_antisymm
  · unfold total_arclength at *
    refine iSup_le fun a => iSup_le fun b => ?_
    split_ifs with hab
    · rw [hloc a b hab]
      let x : I := ⟨min (φ a) (φ b), by
        rcases le_total (φ a) (φ b) with h | h
        · rw [min_eq_left h]; exact hbij.mapsTo a.property
        · rw [min_eq_right h]; exact hbij.mapsTo b.property⟩
      let y : I := ⟨max (φ a) (φ b), by
        rcases le_total (φ a) (φ b) with h | h
        · rw [max_eq_right h]; exact hbij.mapsTo b.property
        · rw [max_eq_left h]; exact hbij.mapsTo a.property⟩
      exact hbound I v x y (min_le_max)
    · exact bot_le
  · unfold total_arclength at *
    refine iSup_le fun x => iSup_le fun y => ?_
    split_ifs with hxy
    · obtain ⟨a, ha, hax⟩ := hbij.surjOn x.property
      obtain ⟨b, hb, hby⟩ := hbij.surjOn y.property
      rcases le_total a b with hab | hab
      · have h := hbound J (fun u => p u • v (φ u)) ⟨a, ha⟩ ⟨b, hb⟩ hab
        rw [hloc ⟨a, ha⟩ ⟨b, hb⟩ hab] at h
        simpa [hax, hby, min_eq_left hxy, max_eq_right hxy] using h
      · have h := hbound J (fun u => p u • v (φ u)) ⟨b, hb⟩ ⟨a, ha⟩ hab
        rw [hloc ⟨b, hb⟩ ⟨a, ha⟩ hab] at h
        simpa [hax, hby, min_eq_right hxy, max_eq_left hxy] using h
    · exact bot_le

/-- Math Workspace anchor: h-5f83144acdd9930f
The endpoint chord is no longer than the arclength of a regular C¹ curve,
with equality exactly when the normalized velocity is constant on the whole
closed interval. -/
theorem chord_le_arclength_and_eq_iff {γ v : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hreg : ∀ t ∈ Icc a b, 0 < ‖v t‖) :
    ‖γ b - γ a‖ ≤ arclength v a b ∧
      (arclength v a b = ‖γ b - γ a‖ ↔
        ∃ e : E, ∀ t ∈ Icc a b, (‖v t‖)⁻¹ • v t = e) := by
  let D := γ b - γ a
  have hint : IntervalIntegrable v volume a b := hv.intervalIntegrable_of_Icc hab.le
  have hFTC : (∫ t in a..b, v t) = D := integral_velocity hab.le hγ hv
  have hLpos : 0 < arclength v a b :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hv.norm.intervalIntegrable_of_Icc hab.le) (fun t ht => hreg t (Ioo_subset_Icc_self ht)) hab
  refine ⟨?_, ?_⟩
  · change ‖D‖ ≤ _
    rw [← hFTC]
    exact intervalIntegral.norm_integral_le_integral_norm hab.le
  constructor
  · intro heq
    have hD : 0 < ‖D‖ := heq ▸ hLpos
    let e : E := ‖D‖⁻¹ • D
    have he : ‖e‖ = 1 := by simp [e, norm_smul, hD.ne']
    have hei : ⟪e, D⟫ = ‖D‖ := by
      rw [show e = ‖D‖⁻¹ • D from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hD.ne']
    have hI : (∫ t in a..b, ⟪e, v t⟫) = arclength v a b := by
      calc
        (∫ t in a..b, ⟪e, v t⟫) = ⟪e, (∫ t in a..b, v t)⟫ :=
          (innerSL ℝ e).intervalIntegral_comp_comm hint
        _ = arclength v a b := by rw [hFTC, hei, heq]
    have hle : ∀ t, ⟪e, v t⟫ ≤ ‖v t‖ := fun t => by
      simpa [he] using real_inner_le_norm e (v t)
    have hEq : ∀ t ∈ Icc a b, ⟪e, v t⟫ = ‖v t‖ := by
      intro t ht
      apply le_antisymm (hle t)
      by_contra! hlt
      have hc : ContinuousOn (fun t => ⟪e, v t⟫) (Icc a b) :=
        (innerSL ℝ e).continuous.comp_continuousOn hv
      have hcompare := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hab hc hv.norm (fun u _ => hle u) ⟨t, ht, hlt⟩
      change (∫ u in a..b, ⟪e, v u⟫) < arclength v a b at hcompare
      exact (lt_irrefl (arclength v a b)) (hI ▸ hcompare)
    refine ⟨e, fun t ht => ?_⟩
    have hp := hreg t ht
    let T : E := ‖v t‖⁻¹ • v t
    have hT : ‖T‖ = 1 := by simp [T, norm_smul, hp.ne']
    have heT : ⟪e, T⟫ = 1 := by
      rw [show T = ‖v t‖⁻¹ • v t from rfl, real_inner_smul_right, hEq t ht, inv_mul_cancel₀ hp.ne']
    have hs : ‖e - T‖ ^ 2 = 0 := by rw [norm_sub_sq_real, he, hT, heT]; norm_num
    have hz : e - T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
    exact (sub_eq_zero.mp hz).symm
  · rintro ⟨e, he⟩
    have hnorm : ‖e‖ = 1 := by
      have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
      have ha' := hreg a ha
      rw [← he a ha]
      simp [norm_smul, ha'.ne']
    have hve : ∀ t ∈ Icc a b, v t = ‖v t‖ • e := by
      intro t ht
      rw [← he t ht, smul_smul, mul_inv_cancel₀ (hreg t ht).ne', one_smul]
    have hD : D = (arclength v a b) • e := by
      rw [← hFTC]
      calc
        (∫ t in a..b, v t) = ∫ t in a..b, ‖v t‖ • e := by
          apply intervalIntegral.integral_congr
          simpa only [uIcc_of_le hab.le] using hve
        _ = arclength v a b • e := intervalIntegral.integral_smul_const _ _
    change arclength v a b = ‖D‖
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hLpos, hnorm, mul_one]

end MathLibrary.DifferentialGeometry.C1Arclength
