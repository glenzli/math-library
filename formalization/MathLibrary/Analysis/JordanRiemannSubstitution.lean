import MathLibrary.Analysis.JordanAreaBridge

/-!
# Continuous weights on Jordan regions

Uniform continuity controls the tagged sums away from a small open
neighborhood of the frontier. The same constant gauge controls all the
axis-parallel rectangles of a tagged Riemann partition.
-/

open Set Metric MeasureTheory BoxIntegral Filter
open scoped BigOperators ENNReal NNReal

namespace MathLibrary.Analysis

noncomputable section

private theorem ae_eq_closure_of_null_frontier {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (h : μ (frontier S) = 0) : S =ᵐ[μ] closure S := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
  exact propext ⟨fun hS => subset_closure hS, fun hy => interior_subset
    (not_not.mp fun hn => hx ⟨hy, hn⟩)⟩

private theorem setIntegral_eq_sum_box_partition {ι : Type*} [Fintype ι]
    {I : Box ι} {μ : Measure (ι → ℝ)} {g : (ι → ℝ) → ℝ} {π : TaggedPrepartition I}
    (hπ : π.IsPartition) (hg : IntegrableOn g (I : Set (ι → ℝ)) μ) :
    ∫ x in (I : Set (ι → ℝ)), g x ∂μ =
      ∑ J ∈ π.toPrepartition.boxes, ∫ x in (J : Set (ι → ℝ)), g x ∂μ := by
  classical
  have hUnion : π.iUnion = I := (TaggedPrepartition.isPartition_iff_iUnion_eq (π := π)).mp hπ
  rw [← hUnion, TaggedPrepartition.iUnion_def]
  exact integral_biUnion_finset _ (fun J _ => J.measurableSet_coe) π.toPrepartition.pairwiseDisjoint
    (fun J hJ => hg.mono_set (π.le_of_mem' J hJ))

private theorem has_riemann_integral_indicator_of_null_frontier {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ] [Measure.OuterRegular μ]
    (I : Box ι) {S : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} (hS : IsCompact (closure S))
    (hfrontier : μ (frontier S) = 0) (hf : ContinuousOn f (closure S)) :
    HasIntegral I IntegrationParams.Riemann (S.indicator f) μ.toBoxAdditive.toSMul
      (∫ x in (I : Set (ι → ℝ)), S.indicator f x ∂μ) := by
  classical
  let G := S.indicator f
  have hG : Integrable G μ :=
    ((hf.integrableOn_compact hS).integrable_indicator isClosed_closure.measurableSet).congr
      (indicator_ae_eq_of_ae_eq_set (ae_eq_closure_of_null_frontier hfrontier).symm)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf
  let B := max M 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  have hGbound (x) : ‖G x‖ ≤ B := by
    by_cases hx : x ∈ S
    · rw [show G x = f x from indicator_of_mem hx _]
      exact (hM x (subset_closure hx)).trans (le_max_left _ _)
    · rw [show G x = 0 from indicator_of_notMem hx _ , norm_zero]
      exact hB
  apply hasIntegral_iff.mpr
  intro ε hε
  let e := ε / (2 * (μ.real (I : Set (ι → ℝ)) + 1))
  let v := ε / (2 * (2 * B + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨V, hFV, hVopen, hVsmall⟩ := (frontier S).exists_isOpen_lt_of_lt (ENNReal.ofReal v)
    (by rw [hfrontier]; exact ENNReal.ofReal_pos.mpr hv)
  let U := interior S ∪ V
  let F := closure S \ V
  have hVfin : μ V ≠ ∞ := hVsmall.ne_top
  have hU : IsOpen U := isOpen_interior.union hVopen
  have hF : IsCompact F := hS.diff hVopen
  have hSU : closure S ⊆ U := by
    intro x hx
    by_cases hi : x ∈ interior S
    · exact Or.inl hi
    · exact Or.inr (hFV ⟨hx, hi⟩)
  have hFinside : F ⊆ interior S := by
    intro x hx
    by_contra h
    exact hx.2 (hFV ⟨hx.1, h⟩)
  obtain ⟨d₁, hd₁, hUthick⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨d₂, hd₂, hFthick⟩ := hF.exists_cthickening_subset_open isOpen_interior hFinside
  obtain ⟨d₃, hd₃, hclose⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hS.uniformContinuousOn_of_continuous hf) e he
  let δ := min (min d₁ d₂) d₃
  have hδ : 0 < δ := lt_min (lt_min hd₁ hd₂) hd₃
  have hδ₁ : δ ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ d₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ d₃ := min_le_right _ _
  have hUpper : cthickening δ (closure S) ⊆ U := (cthickening_mono hδ₁ _).trans hUthick
  have hLower : cthickening δ F ⊆ interior S := (cthickening_mono hδ₂ _).trans hFthick
  refine ⟨fun _ _ => ⟨δ, hδ⟩, fun _ _ _ => rfl, ?_⟩
  intro c π hπ hπp
  let H := fun x => e + V.indicator (fun _ => 2 * B) x
  have hIμ : μ (I : Set (ι → ℝ)) ≠ ∞ := (I.measure_coe_lt_top μ).ne
  have hH : IntegrableOn H (I : Set (ι → ℝ)) μ := (integrableOn_const hIμ).add
    ((integrableOn_const (C := 2 * B) hVfin).integrable_indicator hVopen.measurableSet).integrableOn
  have hdiff (J : Box ι) (hJ : J ∈ π) (x : ι → ℝ) (hx : x ∈ (J : Set (ι → ℝ))) :
      ‖G (π.tag J) - G x‖ ≤ H x := by
    have hdist : dist x (π.tag J) ≤ δ := hπ.1 J hJ (Box.coe_subset_Icc hx)
    by_cases hxV : x ∈ V
    · change _ ≤ e + V.indicator (fun _ => 2 * B) x
      rw [indicator_of_mem hxV]
      exact (norm_sub_le _ _).trans ((add_le_add (hGbound _) (hGbound _)).trans (by linarith))
    · have hxTag : x ∈ S ↔ π.tag J ∈ S := by
        constructor
        · intro hxS
          have hxF : x ∈ F := ⟨subset_closure hxS, hxV⟩
          exact interior_subset (hLower (closedBall_subset_cthickening hxF δ
            (by rw [mem_closedBall, dist_comm]; exact hdist)))
        · intro htag
          exact interior_subset ((hUpper (closedBall_subset_cthickening (subset_closure htag) δ hdist)).resolve_right hxV)
      change _ ≤ e + V.indicator (fun _ => 2 * B) x
      rw [indicator_of_notMem hxV, add_zero]
      by_cases hxS : x ∈ S
      · change ‖S.indicator f (π.tag J) - S.indicator f x‖ ≤ e
        rw [indicator_of_mem (hxTag.mp hxS), indicator_of_mem hxS, ← dist_eq_norm, dist_comm]
        exact hclose x (subset_closure hxS) (π.tag J) (subset_closure (hxTag.mp hxS)) (hdist.trans hδ₃)
      · change ‖S.indicator f (π.tag J) - S.indicator f x‖ ≤ e
        rw [indicator_of_notMem (mt hxTag.mpr hxS), indicator_of_notMem hxS, sub_zero, norm_zero]
        exact he.le
  have hlocal (J : Box ι) (hJ : J ∈ π) :
      ‖μ.real J * G (π.tag J) - ∫ x in (J : Set (ι → ℝ)), G x ∂μ‖ ≤
        ∫ x in (J : Set (ι → ℝ)), H x ∂μ := by
    have hjG : IntegrableOn G (J : Set (ι → ℝ)) μ := hG.integrableOn
    have hjH := hH.mono_set (π.le_of_mem' J hJ)
    have hjC : IntegrableOn (fun _ : ι → ℝ => G (π.tag J)) (J : Set (ι → ℝ)) μ :=
      integrableOn_const (J.measure_coe_lt_top μ).ne
    have hsub : (∫ x in (J : Set (ι → ℝ)), (G (π.tag J) - G x) ∂μ) =
        μ.real J * G (π.tag J) - ∫ x in (J : Set (ι → ℝ)), G x ∂μ := by
      rw [integral_sub hjC hjG, setIntegral_const, smul_eq_mul]
    rw [← hsub]
    exact norm_integral_le_of_norm_le hjH ((ae_restrict_mem J.measurableSet_coe).mono (hdiff J hJ))
  have hεe : e * (2 * (μ.real (I : Set (ι → ℝ)) + 1)) = ε := by dsimp [e]; field_simp
  have hεv : v * (2 * (2 * B + 1)) = ε := by dsimp [v]; field_simp
  have hHupper : (∫ x in (I : Set (ι → ℝ)), H x ∂μ) ≤ ε := by
    change (∫ x in (I : Set (ι → ℝ)), (e + V.indicator (fun _ => 2 * B) x) ∂μ) ≤ ε
    have hconst : IntegrableOn (fun _ : ι → ℝ => e) (I : Set (ι → ℝ)) μ := integrableOn_const hIμ
    have hind : IntegrableOn (V.indicator (fun _ => 2 * B)) (I : Set (ι → ℝ)) μ :=
      ((integrableOn_const (C := 2 * B) hVfin).integrable_indicator hVopen.measurableSet).integrableOn
    rw [MeasureTheory.integral_add hconst hind,
      setIntegral_const, integral_indicator_const _ hVopen.measurableSet, smul_eq_mul, smul_eq_mul,
      measureReal_restrict_apply hVopen.measurableSet]
    have hsmall : μ.real (V ∩ (I : Set (ι → ℝ))) ≤ v :=
      (measureReal_mono inter_subset_left hVfin).trans (ENNReal.toReal_lt_of_lt_ofReal hVsmall).le
    have heHalf : μ.real (I : Set (ι → ℝ)) * e ≤ ε / 2 := by nlinarith [he.le]
    have hvHalf : v * (2 * B) ≤ ε / 2 := by nlinarith [hv.le]
    linarith [heHalf, (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 2 * B)).trans hvHalf]
  change dist (integralSum G μ.toBoxAdditive.toSMul π) (∫ x in (I : Set (ι → ℝ)), G x ∂μ) ≤ ε
  rw [dist_eq_norm, setIntegral_eq_sum_box_partition hπp hG.integrableOn]
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun J hJ => hlocal J hJ)).trans ?_)
  rw [← setIntegral_eq_sum_box_partition hπp hH]
  exact hHupper

/-- The rectangular Riemann integral of a continuous weight, extended by
zero off the designated planar region. -/
def jordanIntegralOnBox (I : Box (Fin 2)) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  BoxIntegral.integral I IntegrationParams.Riemann
    (((Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' D).indicator (f ∘ Homeomorph.finTwoArrow))
    (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul

/-- A weight continuous on the closure of a bounded Jordan region, extended
by zero, has the usual rectangular Riemann integral on any containing box.
Its value is the corresponding planar Bochner set integral. -/
theorem has_riemann_integral_jordan_weight {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (I : Box (Fin 2)) (hD : Bornology.IsBounded D) (hfrontier : HasJordanZeroArea (frontier D))
    (hf : ContinuousOn f (closure D)) (hbox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' closure D ⊆ I.Icc) :
    HasIntegral I IntegrationParams.Riemann
      (((Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' D).indicator (f ∘ Homeomorph.finTwoArrow))
      (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul (∫ x in D, f x) := by
  let coords := Homeomorph.finTwoArrow (X := ℝ)
  let S := coords ⁻¹' D
  let μ : Measure (Fin 2 → ℝ) := volume
  letI : Measure.OuterRegular μ := by dsimp [μ]; infer_instance
  have hpres : MeasurePreserving coords μ (volume : Measure (ℝ × ℝ)) := volume_preserving_finTwoArrow ℝ
  have hclosure : closure S = coords ⁻¹' closure D := (coords.preimage_closure D).symm
  have hS : IsCompact (closure S) := hclosure.symm ▸ coords.isCompact_preimage.mpr hD.isCompact_closure
  have hμF : μ (frontier S) = 0 := by
    have hFmeas : MeasurableSet (frontier D) := isClosed_frontier.measurableSet
    change μ (frontier (coords ⁻¹' D)) = 0
    rw [← coords.preimage_frontier, hpres.measure_preimage hFmeas.nullMeasurableSet, hfrontier.volume_eq_zero]
  have hg : ContinuousOn (f ∘ coords) (closure S) := by
    rw [hclosure]
    exact hf.comp coords.continuous.continuousOn (fun _ hx => hx)
  have hrest : (∫ x in (I : Set (Fin 2 → ℝ)), S.indicator (f ∘ coords) x ∂μ) =
      ∫ x, S.indicator (f ∘ coords) x ∂μ := by
    rw [← integral_indicator I.measurableSet_coe]
    apply integral_congr_ae
    filter_upwards [Box.coe_ae_eq_Icc I] with x hx
    by_cases hs : x ∈ S
    · rw [indicator_of_mem ((Iff.of_eq hx).mpr (hbox (subset_closure hs)))]
    · by_cases hI : x ∈ (I : Set (Fin 2 → ℝ)) <;> simp [hI, hs]
  have htarget : (∫ x, S.indicator (f ∘ coords) x ∂μ) = ∫ x in D, f x := by
    have hAe := ae_eq_closure_of_null_frontier hμF
    rw [integral_congr_ae (indicator_ae_eq_of_ae_eq_set hAe), integral_indicator isClosed_closure.measurableSet,
      ← Measure.restrict_congr_set hAe]
    exact hpres.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding f D
  change HasIntegral I IntegrationParams.Riemann (S.indicator (f ∘ coords)) μ.toBoxAdditive.toSMul _
  rw [← htarget, ← hrest]
  exact has_riemann_integral_indicator_of_null_frontier μ I hS hμF hg

/-- The same set integral is obtained from any closed bounding rectangle. -/
theorem jordanIntegralOnBox_eq_setIntegral {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (I : Box (Fin 2)) (hD : Bornology.IsBounded D) (hfrontier : HasJordanZeroArea (frontier D))
    (hf : ContinuousOn f (closure D)) (hbox : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' closure D ⊆ I.Icc) :
    jordanIntegralOnBox I D f = ∫ x in D, f x :=
  (has_riemann_integral_jordan_weight I hD hfrontier hf hbox).integral_eq

/-- The choice of bounding rectangle and of which frontier points belong
to the region leaves the continuous-weight integral unchanged. -/
theorem jordanIntegralOnBox_eq_of_boundary_selection {D D' : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (I J : Box (Fin 2)) (hD : Bornology.IsBounded D) (hfrontier : HasJordanZeroArea (frontier D))
    (hf : ContinuousOn f (closure D)) (hI : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' closure D ⊆ I.Icc)
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' closure D ⊆ J.Icc)
    (hi : interior D ⊆ D') (hc : D' ⊆ closure D) :
    jordanIntegralOnBox I D f = jordanIntegralOnBox J D' f := by
  have hcl : closure D' ⊆ closure D := closure_minimal hc isClosed_closure
  have hfr : frontier D' ⊆ frontier D := by
    intro x hx
    exact ⟨hcl hx.1, fun hxI => hx.2 (interior_maximal hi isOpen_interior hxI)⟩
  have hD' := hD.isCompact_closure.isBounded.subset hc
  have hcompact : IsCompact (frontier D') :=
    hD'.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr' : HasJordanZeroArea (frontier D') := hasJordanZeroArea_of_isCompact_of_volume_eq_zero hcompact
    (measure_mono_null hfr hfrontier.volume_eq_zero)
  have hae : D' =ᵐ[volume] D := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hfrontier.volume_eq_zero] with x hx
    exact propext ⟨fun hx' => interior_subset (not_not.mp fun hn => hx ⟨hc hx', hn⟩),
      fun hxD => hi (not_not.mp fun hn => hx ⟨subset_closure hxD, hn⟩)⟩
  rw [jordanIntegralOnBox_eq_setIntegral I hD hfrontier hf hI,
    jordanIntegralOnBox_eq_setIntegral J hD' hfr' (hf.mono hcl) (fun _ hx => hJ (hcl hx)),
    Measure.restrict_congr_set hae]

private theorem has_riemann_integral_zero_of_bounded_null_support
    {K : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {M : ℝ} (I : Box (Fin 2))
    (hK : IsCompact K) (hnull : volume K = 0) (hM : 0 ≤ M)
    (hI : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' K ⊆ I.Icc)
    (hsupport : ∀ x ∉ K, g x = 0) (hbound : ∀ x ∈ K, ‖g x‖ ≤ M) :
    HasIntegral I IntegrationParams.Riemann (g ∘ Homeomorph.finTwoArrow)
      (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul 0 := by
  let coords := Homeomorph.finTwoArrow (X := ℝ)
  let S := coords ⁻¹' K
  let H := S.indicator (fun _ => (1 : ℝ))
  let μ : Measure (Fin 2 → ℝ) := volume
  have hfront : frontier K ⊆ K := frontier_subset_iff_isClosed.mpr hK.isClosed
  have hKfrontier : HasJordanZeroArea (frontier K) := hasJordanZeroArea_of_isCompact_of_volume_eq_zero
    (hK.of_isClosed_subset isClosed_frontier hfront) (measure_mono_null hfront hnull)
  have hInd := has_riemann_integral_indicator_of_compact_jordan I hK hKfrontier hI
  have hreal : volume.real K = 0 := by simp [Measure.real, hnull]
  rw [hreal] at hInd
  apply HasIntegral.of_mul M
  intro ε hε
  obtain ⟨r, hr, hest⟩ := hasIntegral_iff.mp hInd ε hε
  refine ⟨r, hr, ?_⟩
  intro c π hπ hπp
  have hle (x : Fin 2 → ℝ) : ‖g (coords x)‖ ≤ M * H x := by
    by_cases hx : x ∈ S
    · simpa only [H, indicator_of_mem hx, mul_one] using hbound (coords x) hx
    · rw [hsupport (coords x) hx, norm_zero]
      simp only [H, indicator_of_notMem hx, mul_zero, le_refl]
  have hSsum : integralSum H μ.toBoxAdditive.toSMul π ≤ ε :=
    (le_abs_self _).trans (by simpa only [Real.dist_eq, sub_zero] using hest c π hπ hπp)
  rw [dist_eq_norm, sub_zero]
  calc
    ‖integralSum (g ∘ Homeomorph.finTwoArrow) μ.toBoxAdditive.toSMul π‖ ≤
        ∑ J ∈ π.toPrepartition.boxes, μ.real J * ‖g (coords (π.tag J))‖ := by
      simp only [integralSum, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
        smul_eq_mul, Function.comp_apply]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => ?_)
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
    _ ≤ ∑ J ∈ π.toPrepartition.boxes, μ.real J * (M * H (π.tag J)) :=
      Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hle _) measureReal_nonneg
    _ = M * integralSum H μ.toBoxAdditive.toSMul π := by
      simp only [integralSum, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ M * ε := mul_le_mul_of_nonneg_left hSsum hM

/-- Bounded changes to the zero extension on the frontier of a Jordan
region preserve the actual Riemann integral on a bounding rectangle. -/
theorem has_riemann_integral_jordan_weight_of_eq_off_frontier {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (I : Box (Fin 2)) (hD : Bornology.IsBounded D) (hfrontier : HasJordanZeroArea (frontier D))
    (hf : ContinuousOn f (closure D)) (hI : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' closure D ⊆ I.Icc)
    (heq : ∀ x ∉ frontier D, g x = D.indicator f x)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ frontier D, ‖g x - D.indicator f x‖ ≤ M) :
    HasIntegral I IntegrationParams.Riemann (g ∘ Homeomorph.finTwoArrow)
      (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul (∫ x in D, f x) := by
  let coords := Homeomorph.finTwoArrow (X := ℝ)
  let w : ℝ × ℝ → ℝ := fun x => g x - D.indicator f x
  have hF := hD.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hw : HasIntegral I IntegrationParams.Riemann (w ∘ coords)
      (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul 0 :=
    has_riemann_integral_zero_of_bounded_null_support I hF hfrontier.volume_eq_zero hM
      (fun _ hx => hI (frontier_subset_closure hx)) (fun x hx => sub_eq_zero.mpr (heq x hx)) hbound
  have hsum := (has_riemann_integral_jordan_weight I hD hfrontier hf hI).add hw
  have hfun : (coords ⁻¹' D).indicator (f ∘ coords) + w ∘ coords = g ∘ coords := by
    funext x
    by_cases hx : coords x ∈ D <;> simp [Pi.add_apply, w, Function.comp_def, hx, sub_eq_add_neg]
  change HasIntegral I IntegrationParams.Riemann ((coords ⁻¹' D).indicator (f ∘ coords) + w ∘ coords)
    (volume : Measure (Fin 2 → ℝ)).toBoxAdditive.toSMul _ at hsum
  simpa only [hfun, add_zero] using hsum

/-- Change of variables for the rectangular Riemann integrals on compact
planar Jordan regions. The domain and its image may have different bounding
rectangles. -/
theorem jordan_riemann_change_of_variables
    {Ω U : Set (ℝ × ℝ)} {T : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (I J : Box (Fin 2)) (hΩ : IsCompact Ω) (hΩfrontier : HasJordanZeroArea (frontier Ω))
    (hU : IsOpen U) (hΩU : Ω ⊆ U) (hT : ContDiffOn ℝ 1 T U) (hTinj : InjOn T U)
    (hdet : ∀ x ∈ U, (fderiv ℝ T x).det ≠ 0) (hf : ContinuousOn f (T '' Ω))
    (hI : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' Ω ⊆ I.Icc)
    (hJ : (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' (T '' Ω) ⊆ J.Icc) :
    jordanIntegralOnBox J (T '' Ω) f =
      jordanIntegralOnBox I Ω (fun x => f (T x) * |(fderiv ℝ T x).det|) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  obtain ⟨himage, himagefrontier⟩ := compact_jordan_region_image_of_contDiffOn_injOn_det_ne_zero
    hΩ hU hΩU hT hTinj hdet hΩfrontier
  have hT' : ∀ x ∈ Ω, HasFDerivWithinAt T (fderiv ℝ T x) Ω x := by
    intro x hx
    exact ((hT.contDiffAt (hU.mem_nhds (hΩU hx))).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
  have hcomp : ContinuousOn (f ∘ T) Ω :=
    hf.comp (hT.continuousOn.mono hΩU) (fun _ hx => mem_image_of_mem T hx)
  have hdetCont : ContinuousOn (fun x => (fderiv ℝ T x).det) Ω :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hT.continuousOn_fderiv_of_isOpen hU le_rfl).mono hΩU)
  have hweight : ContinuousOn (fun x => f (T x) * |(fderiv ℝ T x).det|) Ω := hcomp.mul hdetCont.abs
  calc
    _ = ∫ x in T '' Ω, f x := jordanIntegralOnBox_eq_setIntegral J himage.isBounded himagefrontier
      (by rw [himage.isClosed.closure_eq]; exact hf) (by rw [himage.isClosed.closure_eq]; exact hJ)
    _ = ∫ x in Ω, f (T x) * |(fderiv ℝ T x).det| := by
      simpa only [smul_eq_mul, mul_comm] using
        integral_image_eq_integral_abs_det_fderiv_smul volume hΩ.isClosed.measurableSet hT' (hTinj.mono hΩU) f
    _ = _ := (jordanIntegralOnBox_eq_setIntegral I hΩ.isBounded hΩfrontier
      (by rw [hΩ.isClosed.closure_eq]; exact hweight) (by rw [hΩ.isClosed.closure_eq]; exact hI)).symm

/-- Both stated numbers for the interlaced nonlinear grid are values of the
ordinary rectangular Riemann integral on the compact Jordan image. -/
theorem skew_grid_jordan_area_and_riemann_weight (I : Box (Fin 2)) :
    let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2, p.1 ^ 2 + p.2)
    let Q := Icc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) 1
    (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' (T '' Q) ⊆ I.Icc →
      jordanAreaOnBox I (T '' Q) = 3 / 16 ∧ jordanIntegralOnBox I (T '' Q) (fun p => p.1 - p.2) = 9 / 512 := by
  intro T Q hI
  let U : Set (ℝ × ℝ) := Iio (1 / 2 : ℝ) ×ˢ Set.univ
  obtain ⟨hC, hU, hQU, hInj, hD, hPos, _, harea, hweight⟩ := skew_grid_planar_substitution
  have hDet : ∀ x ∈ U, (fderiv ℝ T x).det ≠ 0 := by
    intro x hx
    have hFD := (hD x).1.fderiv
    change fderiv ℝ T x = _ at hFD
    rw [hFD]
    exact (hPos x hx).ne'
  obtain ⟨hQ, hQfrontier⟩ := compact_rectangle_and_jordan_null_frontier
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨himage, hfrontier⟩ := compact_jordan_region_image_of_contDiffOn_injOn_det_ne_zero
    (show IsCompact Q from hQ) hU hQU hC.contDiffOn hInj hDet hQfrontier
  refine ⟨(jordanAreaOnBox_eq_volume_of_compact_jordan I himage hfrontier hI).trans harea, ?_⟩
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 - p.2) := continuous_fst.sub continuous_snd
  exact (jordanIntegralOnBox_eq_setIntegral I himage.isBounded hfrontier hcont.continuousOn
    (by rw [himage.isClosed.closure_eq]; exact hI)).trans hweight

end

end MathLibrary.Analysis
