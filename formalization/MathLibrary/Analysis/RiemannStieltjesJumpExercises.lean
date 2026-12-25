import MathLibrary.Analysis.RiemannStieltjesJumps

/-!
# Tagged grid and endpoint-change examples

The midpoint step is tested on common partitions with two closed-cell tags.
Independent changes at the endpoints use the open left and closed right steps.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open BoxIntegral Darboux Filter Set
open scoped BoxIntegral Topology

local notation "unitBox" => Darboux.intervalBox (zero_lt_one : (0 : ℝ) < 1)
local notation "midStep" => (Set.indicator (Icc (1 / 2 : ℝ) 1) (1 : ℝ → ℝ))

private theorem integralSum_congr_on_interval {a b : ℝ} {hab : a < b} {α β : ℝ → ℝ}
    (h : EqOn α β (Icc a b)) (f : ℝ → ℝ) (π : TaggedPrepartition (intervalBox hab)) :
    integralSum (fun z => f (z 0)) (increments α).toSMul π =
      integralSum (fun z => f (z 0)) (increments β).toSMul π := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, increments_apply]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hlo : a ≤ J.lower 0 := Box.antitone_lower (π.le_of_mem hJ) 0
  have hhi : J.upper 0 ≤ b := Box.monotone_upper (π.le_of_mem hJ) 0
  rw [h ⟨hlo, (J.lower_le_upper 0).trans hhi⟩, h ⟨hlo.trans (J.lower_le_upper 0), hhi⟩]

private noncomputable def unitGridCuts (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 1)).image fun i : ℕ => (i : ℝ) / (n : ℝ)

private theorem exists_unitGrid_partition {n : ℕ} (hn : 0 < n) :
    ∃ π : Prepartition unitBox, ∃ hπ : π.IsPartition,
      (Partition.ofBoxes zero_lt_one π hπ).points = unitGridCuts n ∧ mesh π = 1 / (n : ℝ) ∧
      π.boxes.card = n ∧ ∀ J ∈ π, width J = 1 / (n : ℝ) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ∈ unitGridCuts n := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
  have h1 : 1 ∈ unitGridCuts n := by
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), div_self hnR.ne'⟩
  have hI : ∀ x ∈ unitGridCuts n, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨div_nonneg (Nat.cast_nonneg _) hnR.le,
      (div_le_one hnR).mpr (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
  obtain ⟨P, hP⟩ := Partition.exists_points (unitGridCuts n) h0 h1 hI
  cases P with
  | singleton h => exact (zero_ne_one h).elim
  | ofBoxes h π hπ =>
    let P : Partition 0 1 := .ofBoxes h π hπ
    have hWidth (J : Cell) (hJ : J ∈ π) : width J = 1 / (n : ℝ) := by
      have hLow := P.lower_mem_points hJ
      have hHigh := P.upper_mem_points hJ
      change J.lower 0 ∈ (Partition.ofBoxes h π hπ).points at hLow
      change J.upper 0 ∈ (Partition.ofBoxes h π hπ).points at hHigh
      rw [hP] at hLow hHigh
      obtain ⟨i, hi, hiEq⟩ := Finset.mem_image.mp hLow
      obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hHigh
      have hij : i < j := by
        have hlt : (i : ℝ) < j := (div_lt_div_iff_of_pos_right hnR).mp
          (hiEq.trans_lt ((J.lower_lt_upper 0).trans_eq hjEq.symm))
        exact_mod_cast hlt
      have hnext : i + 1 = j := by
        by_contra hne
        have hmid : i + 1 < j := by omega
        have hPt : ((i + 1 : ℕ) : ℝ) / (n : ℝ) ∈ P.points := by
          change _ ∈ (Partition.ofBoxes h π hπ).points
          rw [hP]
          exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr
            (hmid.trans (Finset.mem_range.mp hj)), rfl⟩
        have hx : ((i + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Ioo (J.lower 0) (J.upper 0) := by
          rw [← hiEq, ← hjEq]
          exact ⟨(div_lt_div_iff_of_pos_right hnR).mpr (by exact_mod_cast Nat.lt_succ_self i),
            (div_lt_div_iff_of_pos_right hnR).mpr (by exact_mod_cast hmid)⟩
        exact P.no_point_inside_cell hJ hPt hx
      simp only [width, ← hjEq, ← hiEq, ← hnext, Nat.cast_add, Nat.cast_one]
      ring
    have hCard : π.boxes.card = n := by
      have hSum := P.sum_width
      change (∑ J ∈ π.boxes, width J) = 1 - 0 at hSum
      rw [Finset.sum_congr rfl hWidth, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one_div] at hSum
      have hReal := (div_eq_iff hnR.ne').mp hSum
      rw [one_mul] at hReal
      exact_mod_cast hReal
    refine ⟨π, hπ, hP, le_antisymm ?_ ?_, hCard, hWidth⟩
    · refine (mesh_le_iff π (div_nonneg zero_le_one hnR.le)).mpr fun J hJ => ?_
      exact (endpoint_dist_eq_width J).trans_le ((hWidth J hJ).le)
    · obtain ⟨J, hJ⟩ := hπ.nonempty_boxes
      have hNonneg : 0 ≤ mesh π := by unfold mesh; exact NNReal.coe_nonneg _
      have hJmesh := (mesh_le_iff π hNonneg).mp le_rfl J hJ
      rwa [endpoint_dist_eq_width, show J.upper 0 - J.lower 0 = 1 / (n : ℝ) from hWidth J hJ] at hJmesh

private theorem midpoint_mem_unitGrid_iff {n : ℕ} (hn : 0 < n) :
    (1 / 2 : ℝ) ∈ unitGridCuts n ↔ ∃ m : ℕ, n = 2 * m := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp h
    have hEq := (div_eq_iff hnR.ne').mp hm
    have hReal : (n : ℝ) = 2 * m := by linarith
    exact ⟨m, by exact_mod_cast hReal⟩
  · rintro ⟨m, hm⟩
    have hMem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    refine Finset.mem_image.mpr ⟨m, hMem, (div_eq_iff hnR.ne').mpr ?_⟩
    have hReal : (n : ℝ) = 2 * m := by exact_mod_cast hm
    linarith

private noncomputable def tagBoxesAt {I : Cell} (π : Prepartition I) (tag : ∀ J : Cell, Box.Icc J) :
    TaggedPrepartition I :=
  π.biUnionTagged fun J => TaggedPrepartition.single J J le_rfl (tag J) (tag J).property

private theorem tagBoxesAt_toPrepartition {I : Cell} (π : Prepartition I) (tag : ∀ J : Cell, Box.Icc J) :
    (tagBoxesAt π tag).toPrepartition = π :=
  π.biUnion_top

private theorem tagBoxesAt_apply {I : Cell} {π : Prepartition I} (tag : ∀ J : Cell, Box.Icc J)
    {J : Cell} (hJ : J ∈ π) : (tagBoxesAt π tag).tag J = ↑(tag J) :=
  π.tag_biUnionTagged hJ ((TaggedPrepartition.mem_single le_rfl (tag J).property).mpr rfl)

private theorem tagBoxesAt_isHenstock {I : Cell} (π : Prepartition I) (tag : ∀ J : Cell, Box.Icc J) :
    (tagBoxesAt π tag).IsHenstock :=
  TaggedPrepartition.isHenstock_biUnionTagged.mpr fun J _ =>
    TaggedPrepartition.isHenstock_single (tag J).property

/-- The midpoint step has two distinct tagged limits on common equal grids.
An odd offset gives the grids of the solution, and an even offset puts the
midpoint on a cut of every grid. -/
theorem exists_midpointStep_tagged_sequences (k : ℕ) (hk : 0 < k) :
    ∃ left right : ℕ → TaggedPrepartition unitBox,
      (∀ j, ∃ hLeft : (left j).IsPartition,
        (right j).IsPartition ∧ (left j).toPrepartition = (right j).toPrepartition ∧
        (left j).IsHenstock ∧ (right j).IsHenstock ∧
        mesh (left j).toPrepartition = 1 / ((2 * j + k : ℕ) : ℝ) ∧
        (left j).boxes.card = 2 * j + k ∧
        (∀ J ∈ left j, width J = 1 / ((2 * j + k : ℕ) : ℝ)) ∧
        ((1 / 2 : ℝ) ∈ (Partition.ofBoxes zero_lt_one (left j).toPrepartition hLeft).points ↔
          ∃ m : ℕ, k = 2 * m) ∧
        integralSum (fun z => midStep (z 0)) (increments midStep).toSMul (left j) = 0 ∧
        integralSum (fun z => midStep (z 0)) (increments midStep).toSMul (right j) = 1) ∧
      Tendsto (fun j => mesh (left j).toPrepartition) atTop (𝓝 0) ∧
      Tendsto (fun j => integralSum (fun z => midStep (z 0)) (increments midStep).toSMul (left j))
        atTop (𝓝 0) ∧
      Tendsto (fun j => integralSum (fun z => midStep (z 0)) (increments midStep).toSMul (right j))
        atTop (𝓝 1) := by
  have hGrid (j : ℕ) := exists_unitGrid_partition (n := 2 * j + k) (by omega)
  choose π hπ hCuts hMesh hCard hWidth using hGrid
  let lo (J : Cell) : Box.Icc J := ⟨J.lower, J.lower_mem_Icc⟩
  let hi (J : Cell) : Box.Icc J := ⟨J.upper, J.upper_mem_Icc⟩
  let left (j : ℕ) := tagBoxesAt (π j) lo
  let right (j : ℕ) := tagBoxesAt (π j) hi
  have hLeft j : (left j).toPrepartition = π j := tagBoxesAt_toPrepartition _ _
  have hRight j : (right j).toPrepartition = π j := tagBoxesAt_toPrepartition _ _
  have hLeftPart j : (left j).IsPartition := by change (left j).toPrepartition.IsPartition; rw [hLeft]; exact hπ j
  have hRightPart j : (right j).IsPartition := by change (right j).toPrepartition.IsPartition; rw [hRight]; exact hπ j
  have hEq : EqOn midStep ((Ici (1 / 2 : ℝ)).indicator 1) (Icc 0 1) :=
    fun x hx => by simp [indicator, hx.2]
  have hLow j : integralSum (fun z => midStep (z 0)) (increments midStep).toSMul (left j) = 0 := by
    rw [integralSum_congr_on_interval hEq]
    obtain ⟨J, hJ, hStep, _, hSum⟩ := integralSum_closedStep (zero_lt_one : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) midStep (hLeftPart j)
    have hJπ : J ∈ π j := by change J ∈ (left j).toPrepartition at hJ; rwa [hLeft] at hJ
    rw [hSum, tagBoxesAt_apply lo hJπ]
    change midStep (J.lower 0) = 0
    exact indicator_of_notMem (fun h : J.lower 0 ∈ Icc (1 / 2 : ℝ) 1 => (not_le.mpr hStep.1) h.1) _
  have hHigh j : integralSum (fun z => midStep (z 0)) (increments midStep).toSMul (right j) = 1 := by
    rw [integralSum_congr_on_interval hEq]
    obtain ⟨J, hJ, hStep, _, hSum⟩ := integralSum_closedStep (zero_lt_one : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) midStep (hRightPart j)
    have hJπ : J ∈ π j := by change J ∈ (right j).toPrepartition at hJ; rwa [hRight] at hJ
    have hEnd : J.upper 0 ≤ 1 := Box.monotone_upper ((π j).le_of_mem hJπ) 0
    rw [hSum, tagBoxesAt_apply hi hJπ]
    change midStep (J.upper 0) = 1
    exact indicator_of_mem (show J.upper 0 ∈ Icc (1 / 2 : ℝ) 1 from ⟨hStep.2, hEnd⟩) _
  refine ⟨left, right, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hLeftPart j, hRightPart j, (hLeft j).trans (hRight j).symm, tagBoxesAt_isHenstock _ _,
      tagBoxesAt_isHenstock _ _, by rw [hLeft, hMesh], ?_, ?_, ?_, hLow j, hHigh j⟩
    · change ((left j).toPrepartition.boxes).card = _
      rw [hLeft, hCard]
    · intro J hJ
      change J ∈ (left j).toPrepartition at hJ
      rw [hLeft] at hJ
      exact hWidth j J hJ
    · have hPoints : (Partition.ofBoxes zero_lt_one (left j).toPrepartition (hLeftPart j)).points =
          unitGridCuts (2 * j + k) := by
        simp only [Partition.points, Partition.cells, hLeft]
        exact hCuts j
      rw [hPoints, midpoint_mem_unitGrid_iff (by omega)]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m - j, by omega⟩
      · rintro ⟨m, hm⟩
        exact ⟨j + m, by omega⟩
  · have hAtTop : Tendsto (fun j : ℕ => 2 * j + k) atTop atTop :=
      tendsto_atTop_mono (fun j => show j ≤ 2 * j + k by omega) tendsto_id
    have hReal : Tendsto (fun j : ℕ => ((2 * j + k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hAtTop
    have hReciprocal : Tendsto (fun j : ℕ => 1 / ((2 * j + k : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using (tendsto_inv_atTop_zero.comp hReal)
    exact hReciprocal.congr fun j => by rw [hLeft, hMesh]
  · exact tendsto_const_nhds.congr (fun j => (hLow j).symm)
  · exact tendsto_const_nhds.congr (fun j => (hHigh j).symm)

/-- A bounded-variation integrator and a bounded integrand can fail to have
a common tagged limit when they jump at the same point. -/
theorem midpointStep_not_integrable :
    BoundedVariationOn midStep (Icc 0 1) ∧
      ¬ Integrable unitBox IntegrationParams.Riemann (fun z => midStep (z 0))
        (increments midStep).toSMul := by
  have hMono : MonotoneOn midStep (Icc 0 1) := by
    intro x hx y hy hxy
    by_cases hl : (1 / 2 : ℝ) ≤ x
    · rw [indicator_of_mem (show x ∈ Icc (1 / 2 : ℝ) 1 from ⟨hl, hx.2⟩),
        indicator_of_mem (show y ∈ Icc (1 / 2 : ℝ) 1 from ⟨hl.trans hxy, hy.2⟩)]
      exact le_rfl
    · rw [indicator_of_notMem (fun h : x ∈ Icc (1 / 2 : ℝ) 1 => hl h.1)]
      by_cases hr : (1 / 2 : ℝ) ≤ y
      · rw [indicator_of_mem (show y ∈ Icc (1 / 2 : ℝ) 1 from ⟨hr, hy.2⟩)]
        exact zero_le_one
      · rw [indicator_of_notMem (fun h : y ∈ Icc (1 / 2 : ℝ) 1 => hr h.1)]
  refine ⟨?_, ?_⟩
  · simpa only [inter_self] using hMono.locallyBoundedVariationOn 0 1 (by norm_num) (by norm_num)
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨left, right, hFamily, hMesh, _, _⟩ := exists_midpointStep_tagged_sequences 1 (by omega)
    obtain ⟨δ, hδ, hClose⟩ := hasIntegral_iff_uniform_mesh.mp hℓ (1 / 3) (by norm_num)
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hMesh δ hδ).exists
    have hFine : mesh (left j).toPrepartition ≤ δ := by
      rw [Real.dist_0_eq_abs] at hj
      exact (le_abs_self _).trans hj.le
    obtain ⟨hL, hR, hSame, hLtag, hRtag, _, _, _, _, hLow, hHigh⟩ := hFamily j
    have hA := hClose (left j) hL hLtag hFine
    have hB := hClose (right j) hR hRtag (hSame ▸ hFine)
    rw [hLow] at hA
    rw [hHigh] at hB
    have hDist := dist_triangle (0 : ℝ) ℓ 1
    rw [dist_comm ℓ 1, show dist (0 : ℝ) 1 = 1 by norm_num [Real.dist_eq]] at hDist
    linarith

private theorem updateEndpoints_eq_on {a b : ℝ} (hab : a < b) (α : ℝ → ℝ) (sa sb : ℝ) :
    EqOn (Function.update (Function.update α a (α a + sa)) b (α b + sb))
      (α + sa • (Ici a).indicator 1 + (-sa) • (Ioi a).indicator 1 + sb • (Ici b).indicator 1)
      (Icc a b) := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    simp [Function.update_of_ne hab.ne, indicator, not_le.mpr hab]
  by_cases hxb : x = b
  · subst x
    simp [indicator, hab.le, hab]
  have hax : a < x := hx.1.lt_of_ne (fun h => hxa h.symm)
  have hxb' : ¬ b ≤ x := not_le.mpr (hx.2.lt_of_ne hxb)
  simp [Function.update_of_ne hxa, Function.update_of_ne hxb, indicator, hx.1, hax, hxb']

private theorem increments_updateEndpoints {a b : ℝ} (hab : a < b) (α : ℝ → ℝ) (sa sb : ℝ)
    {J : Cell} (hJ : J ≤ intervalBox hab) :
    increments (Function.update (Function.update α a (α a + sa)) b (α b + sb)) J - increments α J =
      sb * increments ((Ici b).indicator 1) J - sa * increments ((Ioi a).indicator 1) J := by
  have hlo : a ≤ J.lower 0 := Box.antitone_lower hJ 0
  have hhi : J.upper 0 ≤ b := Box.monotone_upper hJ 0
  have hEnds := J.lower_le_upper 0
  have hClosed : increments ((Ici a).indicator 1) J = 0 := by
    rw [increments_closedStep, if_neg (fun h => (not_lt_of_ge hlo) h.1)]
  have hEq := updateEndpoints_eq_on hab α sa sb
  simp only [increments_apply] at hClosed ⊢
  rw [hEq ⟨hlo, hEnds.trans hhi⟩, hEq ⟨hlo.trans hEnds, hhi⟩]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination sa * hClosed

/-- Changing the two endpoint values alters the first and last weights by
independent increments, including the case where both weights occur in one cell. -/
theorem integralSum_update_endpoints {a b : ℝ} (hab : a < b) (α f : ℝ → ℝ) (sa sb : ℝ)
    {π : TaggedPrepartition (intervalBox hab)} (hπ : π.IsPartition) :
    let β := Function.update (Function.update α a (α a + sa)) b (α b + sb)
    (∀ J ∈ π, increments β J - increments α J =
      sb * increments ((Ici b).indicator 1) J - sa * increments ((Ioi a).indicator 1) J) ∧
    ∃ first ∈ π, ∃ last ∈ π, first.lower 0 = a ∧ last.upper 0 = b ∧
      integralSum (fun z => f (z 0)) (increments β).toSMul π -
        integralSum (fun z => f (z 0)) (increments α).toSMul π =
        sb * f (π.tag last 0) - sa * f (π.tag first 0) := by
  refine ⟨fun J hJ => increments_updateEndpoints hab α sa sb (π.le_of_mem hJ), ?_⟩
  obtain ⟨first, hFirst, hFirstCross, _, hFirstSum⟩ := integralSum_openStep hab le_rfl hab f hπ
  obtain ⟨last, hLast, hLastCross, _, hLastSum⟩ := integralSum_closedStep hab hab le_rfl f hπ
  have hFirstBound : a ≤ first.lower 0 := Box.antitone_lower (π.le_of_mem hFirst) 0
  have hLastBound : last.upper 0 ≤ b := Box.monotone_upper (π.le_of_mem hLast) 0
  refine ⟨first, hFirst, last, hLast, le_antisymm hFirstCross.1 hFirstBound,
    le_antisymm hLastBound hLastCross.2, ?_⟩
  rw [integralSum_congr_on_interval (updateEndpoints_eq_on hab α sa sb)]
  simp only [integralSum_add_smul_integrator, integralSum_closedStep_left, hFirstSum, hLastSum]
  ring

/-- Independent changes `sa` at `a` and `sb` at `b` change the integral by
`sb * f b - sa * f a`. -/
theorem hasIntegral_update_endpoints {a b : ℝ} (hab : a < b) {α f : ℝ → ℝ} {u : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hα : HasIntegral (intervalBox hab) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments α).toSMul u) (sa sb : ℝ) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0))
      (increments (Function.update (Function.update α a (α a + sa)) b (α b + sb))).toSMul
      (u + (sb * f b - sa * f a)) := by
  have hLeft0 := hasIntegral_closedStep_left hab f
  have hLeft := hasIntegral_openStep hab le_rfl hab (hf.continuousWithinAt ⟨le_rfl, hab.le⟩)
  have hRight := hasIntegral_closedStep hab hab le_rfl (hf.continuousWithinAt ⟨hab.le, le_rfl⟩)
  have hSum := hasIntegral_add_smul_integrator
    (hasIntegral_add_smul_integrator (hasIntegral_add_smul_integrator hα hLeft0 sa) hLeft (-sa)) hRight sb
  have hValue : u + sa * 0 + (-sa) * f a + sb * f b = u + (sb * f b - sa * f a) := by ring
  rw [hValue] at hSum
  have hEq := funext (integralSum_congr_on_interval (hab := hab) (updateEndpoints_eq_on hab α sa sb) f)
  rw [HasIntegral, hEq, ← HasIntegral]
  exact hSum

end MathLibrary.Analysis.RiemannStieltjes
