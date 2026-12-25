import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.RiemannStieltjes
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Integration by parts for Riemann–Stieltjes sums

The finite product identity uses a left tag for the integrand and the right
endpoint for the other factor. The ordinary integral is the Darboux integral
of the product with the within-interval derivative.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open BoxIntegral Darboux Metric Set
open scoped BoxIntegral Topology

/-- Attach a closed-cell tag to each box of a prepartition. -/
private noncomputable def tagCells {I : Cell} (π : Prepartition I)
    (tag : ∀ J ∈ π, Box.Icc J) : TaggedPrepartition I := by
  classical
  refine ⟨π, fun J => if h : J ∈ π then ↑(tag J h) else I.lower, ?_⟩
  intro J
  change (if h : J ∈ π then ↑(tag J h) else I.lower) ∈ Box.Icc I
  split_ifs with hJ
  · exact Box.le_iff_Icc.mp (π.le_of_mem hJ) (tag J hJ).property
  · exact I.lower_mem_Icc

private theorem tagCells_apply {I : Cell} {π : Prepartition I}
    (tag : ∀ J ∈ π, Box.Icc J) {J : Cell} (hJ : J ∈ π) :
    (tagCells π tag).tag J = ↑(tag J hJ) := by
  classical
  simp [tagCells, hJ]

private theorem tagCells_isHenstock {I : Cell} {π : Prepartition I}
    (tag : ∀ J ∈ π, Box.Icc J) : (tagCells π tag).IsHenstock := by
  intro J hJ
  rw [tagCells_apply tag hJ]
  exact (tag J hJ).property

private theorem tagCells_boxes {I : Cell} {π : Prepartition I} (tag : ∀ J ∈ π, Box.Icc J) :
    (tagCells π tag).boxes = π.boxes := rfl

private theorem abs_bound_on_closed_interval {a b : ℝ} {g : ℝ → ℝ}
    (h : ContinuousOn g (Icc a b)) : ∃ B ≥ (0 : ℝ), ∀ x ∈ Icc a b, |g x| ≤ B := by
  have hcompact := isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn h)
  obtain ⟨B, hB⟩ := hcompact.bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

private theorem dist_le_width {J : Cell} {x y : ℝ} (hx : x ∈ closedCell J) (hy : y ∈ closedCell J) :
    dist x y ≤ width J := by
  rw [Real.dist_eq, abs_le, width]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem integralSum_id {a b : ℝ} {hab : a < b} (g : ℝ → ℝ)
    (π : TaggedPrepartition (intervalBox hab)) :
    integralSum (fun z => g (z 0)) (increments id).toSMul π =
      ∑ J ∈ π.boxes, g (π.tag J 0) * width J := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, increments_apply, id_eq, smul_eq_mul, width]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- An ordinary tagged Riemann integral for a bounded function agrees with the
Darboux integral. Tags approximating the cell extrema give both Darboux sums. -/
theorem darbouxIntegral_of_hasIntegral_id {a b : ℝ} {g : ℝ → ℝ} {ℓ : ℝ}
    (hab : a < b) (hbelow : BddBelow (g '' Icc a b)) (habove : BddAbove (g '' Icc a b))
    (hℓ : HasIntegral (intervalBox hab) IntegrationParams.Riemann
      (fun z => g (z 0)) (increments id).toSMul ℓ) :
    Darboux.IntegrableOn g a b ∧ lowerIntegral g a b = ℓ := by
  have approximate (ε : ℝ) (hε : 0 < ε) :
      ∃ P : Partition a b, ℓ - ε ≤ lowerSum g P ∧ upperSum g P ≤ ℓ + ε := by
    obtain ⟨δ, hδ, hClose⟩ := hasIntegral_iff_uniform_mesh.mp hℓ (ε / 2) (half_pos hε)
    obtain ⟨P, hFine⟩ := exists_fine_partition hab.le hδ
    cases P with
    | singleton h => exact (hab.ne h).elim
    | ofBoxes h ρ hρ =>
      let P : Partition a b := .ofBoxes h ρ hρ
      have hMesh : mesh ρ ≤ δ := (mesh_le_iff ρ hδ.le).mpr fun J hJ => by
        rw [endpoint_dist_eq_width]
        exact (hFine J hJ).le
      let η := ε / (2 * (b - a + 1))
      have hden : 0 < 2 * (b - a + 1) := by linarith
      have hη : 0 < η := div_pos hε hden
      have hBudget : η * (b - a) ≤ ε / 2 := by
        have hEq : η * (2 * (b - a + 1)) = ε := div_mul_cancel₀ _ hden.ne'
        nlinarith
      have hLow (J : Cell) (hJ : J ∈ ρ) : ∃ t ∈ closedCell J, g t < cellInf g J + η := by
        have hSet : (g '' closedCell J).Nonempty :=
          (nonempty_Icc.mpr (J.lower_le_upper 0)).image g
        have hBound := hbelow.mono (image_mono (P.closedCell_subset hJ))
        obtain ⟨_, ⟨t, ht, rfl⟩, hval⟩ := (csInf_lt_iff hBound hSet).mp (lt_add_of_pos_right _ hη)
        exact ⟨t, ht, hval⟩
      have hHigh (J : Cell) (hJ : J ∈ ρ) : ∃ t ∈ closedCell J, cellSup g J - η < g t := by
        have hSet : (g '' closedCell J).Nonempty :=
          (nonempty_Icc.mpr (J.lower_le_upper 0)).image g
        have hBound := habove.mono (image_mono (P.closedCell_subset hJ))
        obtain ⟨_, ⟨t, ht, rfl⟩, hval⟩ := (lt_csSup_iff hBound hSet).mp (sub_lt_self _ hη)
        exact ⟨t, ht, hval⟩
      choose low hlo hlow using hLow
      choose high hhi hhigh using hHigh
      let lowerTag (J : Cell) (hJ : J ∈ ρ) : Box.Icc J :=
        ⟨fun _ => low J hJ, ⟨fun i => by simpa only [Fin.eq_zero i] using (hlo J hJ).1,
          fun i => by simpa only [Fin.eq_zero i] using (hlo J hJ).2⟩⟩
      let upperTag (J : Cell) (hJ : J ∈ ρ) : Box.Icc J :=
        ⟨fun _ => high J hJ, ⟨fun i => by simpa only [Fin.eq_zero i] using (hhi J hJ).1,
          fun i => by simpa only [Fin.eq_zero i] using (hhi J hJ).2⟩⟩
      have hLower := hClose (tagCells ρ lowerTag) hρ (tagCells_isHenstock lowerTag) hMesh
      have hUpper := hClose (tagCells ρ upperTag) hρ (tagCells_isHenstock upperTag) hMesh
      simp only [integralSum_id, tagCells_boxes, Real.dist_eq, abs_le] at hLower hUpper
      have hL : (∑ J ∈ ρ.boxes, g ((tagCells ρ lowerTag).tag J 0) * width J) ≤
          lowerSum g P + η * (b - a) := by
        calc
          _ ≤ ∑ J ∈ ρ.boxes, (cellInf g J + η) * width J := by
            refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
            rw [tagCells_apply lowerTag hJ]
            exact (hlow J hJ).le
          _ = _ := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← P.sum_width,
              lowerSum, P, Partition.cells]
      have hU : upperSum g P - η * (b - a) ≤
          ∑ J ∈ ρ.boxes, g ((tagCells ρ upperTag).tag J 0) * width J := by
        calc
          _ = ∑ J ∈ ρ.boxes, (cellSup g J - η) * width J := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← P.sum_width,
              upperSum, P, Partition.cells]
          _ ≤ _ := by
            refine Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J)
            rw [tagCells_apply upperTag hJ]
            exact (hhigh J hJ).le
      exact ⟨P, by linarith [hLower.1], by linarith [hUpper.2]⟩
  have hL : ℓ ≤ lowerIntegral g a b := by
    refine le_of_forall_gt_imp_ge_of_dense fun v hv => ?_
    obtain ⟨P, hP, _⟩ := approximate (v - lowerIntegral g a b) (sub_pos.mpr hv)
    linarith [(integrals_between_sums P hbelow habove).1]
  have hU : upperIntegral g a b ≤ ℓ := by
    refine le_of_forall_gt_imp_ge_of_dense fun v hv => ?_
    obtain ⟨P, _, hP⟩ := approximate (v - ℓ) (sub_pos.mpr hv)
    linarith [(integrals_between_sums P hbelow habove).2.2]
  have hLU := (integrals_between_sums (.ofBoxes hab ⊤ (Prepartition.isPartitionTop _))
    hbelow habove).2.1
  exact ⟨⟨hab.le, hbelow, habove, le_antisymm hLU (hU.trans hL)⟩,
    le_antisymm (hLU.trans hU) hL⟩

private theorem mem_closedCell_of_tag {I : Cell} {π : TaggedPrepartition I} (hπ : π.IsHenstock)
    {J : Cell} (hJ : J ∈ π) : π.tag J 0 ∈ closedCell J :=
  ⟨(hπ J hJ).1 0, (hπ J hJ).2 0⟩

private theorem integralSum_left_add_right {a b : ℝ} {hab : a < b} (f α : ℝ → ℝ)
    (ρ : Prepartition (intervalBox hab)) (hρ : ρ.IsPartition) :
    let left := tagCells ρ (fun J _ => ⟨J.lower, J.lower_mem_Icc⟩)
    integralSum (fun z => f (z 0)) (increments α).toSMul left +
        (∑ J ∈ ρ.boxes, α (J.upper 0) * increments f J) = f b * α b - f a * α a := by
  let tags (J : Cell) (_ : J ∈ ρ) : Box.Icc J := ⟨J.lower, J.lower_mem_Icc⟩
  change integralSum (fun z => f (z 0)) (increments α).toSMul (tagCells ρ tags) + _ = _
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, tagCells_boxes,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ J ∈ ρ.boxes, increments (fun x => f x * α x) J := by
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [tagCells_apply tags hJ]
      change increments α J * f (J.lower 0) + α (J.upper 0) * increments f J = _
      simp only [increments_apply]
      ring
    _ = _ := (increments (fun x => f x * α x)).sum_partition_boxes le_top hρ

private theorem mesh_width_le {I : Cell} (ρ : Prepartition I) {J : Cell} (hJ : J ∈ ρ) :
    width J ≤ mesh ρ := by
  change J.upper 0 - J.lower 0 ≤ mesh ρ
  rw [← endpoint_dist_eq_width]
  exact (mesh_le_iff ρ (by unfold mesh; exact NNReal.coe_nonneg _)).mp le_rfl J hJ

private theorem exists_increment_approximation {a b : ℝ} {G g : ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hDeriv : ∀ x ∈ Ioo a b, HasDerivAt G (g x) x) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ J : Cell, closedCell J ⊆ Icc a b → width J ≤ δ →
      ∀ t ∈ closedCell J, |increments G J - g t * width J| ≤ η * width J := by
  obtain ⟨d, hd, hClose⟩ := uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
  refine ⟨d / 2, half_pos hd, fun J hJ hWidth t ht => ?_⟩
  have hlo : a ≤ J.lower 0 := (hJ ⟨le_rfl, J.lower_le_upper 0⟩).1
  have hhi : J.upper 0 ≤ b := (hJ ⟨J.lower_le_upper 0, le_rfl⟩).2
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope G g (J.lower_lt_upper 0) (hG.mono hJ)
    (fun x hx => hDeriv x (Ioo_subset_Ioo hlo hhi hx))
  have hcClosed : c ∈ closedCell J := Ioo_subset_Icc_self hc
  have hct : dist c t < d := ((dist_le_width hcClosed ht).trans hWidth).trans_lt (half_lt_self hd)
  have hError := (hClose c (hJ hcClosed) t (hJ ht) hct).le
  rw [Real.dist_eq] at hError
  have hΔ : g c * width J = increments G J :=
    (eq_div_iff (sub_ne_zero.mpr (J.lower_lt_upper 0).ne')).mp heq
  rw [← hΔ, ← sub_mul, abs_mul, abs_of_nonneg (width_nonneg J)]
  exact mul_le_mul_of_nonneg_right hError (width_nonneg J)

private theorem dist_weighted_sums_le {a b : ℝ} {hab : a < b} {G g : ℝ → ℝ} {η B : ℝ}
    {π : TaggedPrepartition (intervalBox hab)} (hπ : π.IsPartition) (w : Cell → ℝ)
    (hBound : ∀ J ∈ π, |w J| ≤ B)
    (hApprox : ∀ J ∈ π, |increments G J - g (π.tag J 0) * width J| ≤ η * width J) :
    dist (∑ J ∈ π.boxes, w J * increments G J)
      (∑ J ∈ π.boxes, w J * g (π.tag J 0) * width J) ≤ (B * (b - a)) * η := by
  let P : Partition a b := .ofBoxes hab π.toPrepartition hπ
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ J ∈ π.boxes, B * η * width J := by
      refine Finset.sum_le_sum fun J hJ => ?_
      rw [mul_assoc (w J), ← mul_sub, abs_mul, mul_assoc B]
      exact mul_le_mul (hBound J hJ) (hApprox J hJ) (abs_nonneg _)
        ((abs_nonneg _).trans (hBound J hJ))
    _ = B * η * (b - a) := by rw [← Finset.mul_sum, ← P.sum_width, Partition.cells]
    _ = (B * (b - a)) * η := by ring

private theorem differentiability_inside {a b : ℝ} {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt G (derivWithin G (Icc a b) x) x := by
  have hs : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  exact ((hG.differentiableOn_one x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt hs

private theorem dist_retag_product_le {a b : ℝ} {hab : a < b} {α g p q : ℝ → ℝ}
    {B δ : ℝ} (hB : 0 ≤ B) (hg : ∀ t ∈ Icc a b, |g t| ≤ B) (hα : α = p - q)
    (hp : MonotoneOn p (Icc a b)) (hq : MonotoneOn q (Icc a b))
    {π : TaggedPrepartition (intervalBox hab)} (hπ : π.IsPartition) (hTag : π.IsHenstock)
    (hMesh : mesh π.toPrepartition ≤ δ) :
    dist (∑ J ∈ π.boxes, α (J.upper 0) * g (π.tag J 0) * width J)
      (∑ J ∈ π.boxes, α (π.tag J 0) * g (π.tag J 0) * width J) ≤
      (B * ((p b - p a) + (q b - q a))) * δ := by
  let P : Partition a b := .ofBoxes hab π.toPrepartition hπ
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ J ∈ π.boxes, (increments p J + increments q J) * B * δ := by
      refine Finset.sum_le_sum fun J hJ => ?_
      have hJI := P.closedCell_subset hJ
      have hLower := hJI ⟨le_rfl, J.lower_le_upper 0⟩
      have hUpper := hJI ⟨J.lower_le_upper 0, le_rfl⟩
      have ht := mem_closedCell_of_tag hTag hJ
      have htI := hJI ht
      have hPlo := hp hLower htI ht.1
      have hPhi := hp htI hUpper ht.2
      have hQlo := hq hLower htI ht.1
      have hQhi := hq htI hUpper ht.2
      have hDiff : |α (J.upper 0) - α (π.tag J 0)| ≤ increments p J + increments q J := by
        rw [hα, abs_le]
        simp only [Pi.sub_apply, increments_apply]
        constructor <;> linarith
      have hNonneg := (abs_nonneg _).trans hDiff
      rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (width_nonneg J)]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul hDiff (hg _ htI) (abs_nonneg _) hNonneg) (width_nonneg J)).trans ?_
      exact mul_le_mul_of_nonneg_left ((mesh_width_le π.toPrepartition hJ).trans hMesh)
        (mul_nonneg hNonneg hB)
    _ = ((p b - p a) + (q b - q a)) * B * δ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
        (increments p).sum_partition_boxes le_top hπ,
        (increments q).sum_partition_boxes le_top hπ, increments_apply, increments_apply]
      rfl
    _ = _ := by ring

private theorem bounds_of_abs_bound {a b : ℝ} {g : ℝ → ℝ} {B : ℝ}
    (h : ∀ x ∈ Icc a b, |g x| ≤ B) :
    BddBelow (g '' Icc a b) ∧ BddAbove (g '' Icc a b) := by
  refine ⟨⟨-B, ?_⟩, ⟨B, ?_⟩⟩ <;> rintro _ ⟨x, hx, rfl⟩
  · exact (abs_le.mp (h x hx)).1
  · exact (abs_le.mp (h x hx)).2

/-- The tagged Riemann–Stieltjes integration-by-parts formula on `[a,b]`.
The derivative is taken within the closed interval, with no endpoint extension
assumption on `f` or continuity assumption on `α`. -/
theorem hasIntegral_integrationByParts {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Icc a b)) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    let g := fun x => α x * derivWithin f (Icc a b) x
    Darboux.IntegrableOn g a b ∧
      HasIntegral (intervalBox hab) IntegrationParams.Riemann
        (fun z => f (z 0)) (increments α).toSMul (f b * α b - f a * α a - lowerIntegral g a b) := by
  let f' := derivWithin f (Icc a b)
  let g : ℝ → ℝ := fun x => α x * f' x
  let I := intervalBox hab
  have hf' : ContinuousOn f' (Icc a b) := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hfI : ContinuousOn (fun z : Fin 1 → ℝ => f (z 0)) (Box.Icc I) :=
    hf.continuousOn.comp (continuous_apply 0).continuousOn (fun _ hz => ⟨hz.1 0, hz.2 0⟩)
  obtain ⟨ℓ, hℓ⟩ := integrable_of_continuousOn_of_variationBound hfI
    (variationBound_of_boundedVariationOn hα)
  let A := (eVariationOn α (Icc a b)).toReal + |α a|
  have hA (x : ℝ) (hx : x ∈ Icc a b) : |α x| ≤ A := by
    have hd := hα.dist_le hx (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
    rw [Real.dist_eq] at hd
    have ht := abs_add_le (α x - α a) (α a)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add hd le_rfl)
  obtain ⟨B, hB, hBound⟩ := abs_bound_on_closed_interval hf'
  obtain ⟨p, q, hp, hq, hαeq⟩ := hα.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hgHas : HasIntegral I IntegrationParams.Riemann (fun z => g (z 0)) (increments id).toSMul
      (f b * α b - f a * α a - ℓ) := by
    apply hasIntegral_iff_uniform_mesh.mpr
    intro ε hε
    have hThird : 0 < ε / 3 := by positivity
    obtain ⟨η, hη, hηBudget⟩ := exists_pos_mul_lt hThird (A * (b - a))
    obtain ⟨d, hd, hdBudget⟩ := exists_pos_mul_lt hThird (B * ((p b - p a) + (q b - q a)))
    obtain ⟨δ₁, hδ₁, hApprox⟩ := exists_increment_approximation hf.continuousOn hf'
      (fun _ hx => differentiability_inside hf hx) hη
    obtain ⟨δ₂, hδ₂, hStClose⟩ := hasIntegral_iff_uniform_mesh.mp hℓ (ε / 3) hThird
    refine ⟨min d (min δ₁ δ₂), lt_min hd (lt_min hδ₁ hδ₂), ?_⟩
    intro π hπ hTag hMesh
    let left := tagCells π.toPrepartition (fun J _ => ⟨J.lower, J.lower_mem_Icc⟩)
    let P : Partition a b := .ofBoxes hab π.toPrepartition hπ
    have hIbp := integralSum_left_add_right f α π.toPrepartition hπ
    change integralSum (fun z => f (z 0)) (increments α).toSMul left + _ = _ at hIbp
    have hLeft := hStClose left hπ (tagCells_isHenstock _) (hMesh.trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    have hRight := dist_weighted_sums_le hπ (fun J => α (J.upper 0))
      (fun J hJ => hA _ (P.closedCell_subset hJ ⟨J.lower_le_upper 0, le_rfl⟩))
      (fun J hJ => hApprox J (P.closedCell_subset hJ)
        ((mesh_width_le π.toPrepartition hJ).trans (hMesh.trans ((min_le_right _ _).trans
          (min_le_left _ _)))) _ (mem_closedCell_of_tag hTag hJ))
    have hRetag := dist_retag_product_le hB hBound hαeq hp hq hπ hTag
      (hMesh.trans (min_le_left _ _))
    rw [integralSum_id]
    change dist (∑ J ∈ π.boxes, (α (π.tag J 0) * f' (π.tag J 0)) * width J) _ ≤ ε
    simp only [Real.dist_eq, abs_le] at hLeft hRight hRetag ⊢
    constructor <;> linarith [hLeft.1, hLeft.2, hRight.1, hRight.2, hRetag.1, hRetag.2]
  have hAg : 0 ≤ A := add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  obtain ⟨hbelow, habove⟩ := bounds_of_abs_bound (a := a) (b := b) (B := A * B) (fun x hx => by
    change |α x * f' x| ≤ A * B
    rw [abs_mul]
    exact mul_le_mul (hA x hx) (hBound x hx) (abs_nonneg _) hAg)
  obtain ⟨hg, hgEq⟩ := darbouxIntegral_of_hasIntegral_id hab hbelow habove hgHas
  refine ⟨hg, ?_⟩
  change HasIntegral I IntegrationParams.Riemann (fun z => f (z 0)) (increments α).toSMul
    (f b * α b - f a * α a - lowerIntegral g a b)
  rw [hgEq, sub_sub_cancel]
  exact hℓ

/-- A continuously differentiable integrator gives the ordinary Darboux
integral against its derivative for every continuous integrand. -/
theorem hasIntegral_of_contDiffOn_integrator {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hα : ContDiffOn ℝ 1 α (Icc a b)) :
    let g := fun x => f x * derivWithin α (Icc a b) x
    Darboux.IntegrableOn g a b ∧
      HasIntegral (intervalBox hab) IntegrationParams.Riemann
        (fun z => f (z 0)) (increments α).toSMul (lowerIntegral g a b) := by
  let α' := derivWithin α (Icc a b)
  let g : ℝ → ℝ := fun x => f x * α' x
  let I := intervalBox hab
  have hα' : ContinuousOn α' (Icc a b) := hα.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hg : ContinuousOn g (Icc a b) := hf.mul hα'
  have hgI : ContinuousOn (fun z : Fin 1 → ℝ => g (z 0)) (Box.Icc I) :=
    hg.comp (continuous_apply 0).continuousOn (fun _ hz => ⟨hz.1 0, hz.2 0⟩)
  obtain ⟨ℓ, hℓ⟩ := integrable_of_continuousOn_of_variationBound hgI
    (variationBound_of_monotoneOn ((monotone_id : Monotone (id : ℝ → ℝ)).monotoneOn _))
  obtain ⟨B, _, hBound⟩ := abs_bound_on_closed_interval hf
  have hF : HasIntegral I IntegrationParams.Riemann (fun z => f (z 0)) (increments α).toSMul ℓ := by
    apply hasIntegral_iff_uniform_mesh.mpr
    intro ε hε
    obtain ⟨η, hη, hBudget⟩ := exists_pos_mul_lt (half_pos hε) (B * (b - a))
    obtain ⟨δ₁, hδ₁, hApprox⟩ := exists_increment_approximation hα.continuousOn hα'
      (fun _ hx => differentiability_inside hα hx) hη
    obtain ⟨δ₂, hδ₂, hClose⟩ := hasIntegral_iff_uniform_mesh.mp hℓ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun π hπ hTag hMesh => ?_⟩
    let P : Partition a b := .ofBoxes hab π.toPrepartition hπ
    have hOrd := hClose π hπ hTag (hMesh.trans (min_le_right _ _))
    rw [integralSum_id] at hOrd
    have hWidth J (hJ : J ∈ π) : width J ≤ δ₁ :=
      (mesh_width_le π.toPrepartition hJ).trans (hMesh.trans (min_le_left _ _))
    have hDiff := dist_weighted_sums_le hπ (fun J => f (π.tag J 0))
      (fun J hJ => hBound _ (P.closedCell_subset hJ (mem_closedCell_of_tag hTag hJ)))
      (fun J hJ => hApprox J (P.closedCell_subset hJ) (hWidth J hJ) _ (mem_closedCell_of_tag hTag hJ))
    simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, mul_comm (increments α _)]
    refine (dist_triangle _ (∑ J ∈ π.boxes, g (π.tag J 0) * width J) _).trans ?_
    exact (add_le_add hDiff hOrd).trans (by linarith [hBudget])
  have hcompact := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨hIntegrable, hEq⟩ := darbouxIntegral_of_hasIntegral_id hab hcompact.bddBelow hcompact.bddAbove hℓ
  refine ⟨hIntegrable, ?_⟩
  change HasIntegral I IntegrationParams.Riemann (fun z => f (z 0)) (increments α).toSMul
    (lowerIntegral g a b)
  rwa [hEq]

end MathLibrary.Analysis.RiemannStieltjes
