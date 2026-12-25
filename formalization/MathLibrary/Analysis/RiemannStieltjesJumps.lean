import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.RiemannStieltjes

/-!
# Step integrators and interior point changes

The two threshold conventions assign their unit increment to different cells
when the threshold is a cut. Their difference is an interior point change.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open BoxIntegral Darboux Metric Set
open scoped BoxIntegral

/-- Finite Stieltjes sums are linear in their integrator. -/
theorem integralSum_add_smul_integrator {I : Cell} (f : (Fin 1 → ℝ) → ℝ)
    (α β : ℝ → ℝ) (s : ℝ) (π : TaggedPrepartition I) :
    integralSum f (increments (α + s • β)).toSMul π =
      integralSum f (increments α).toSMul π + s * integralSum f (increments β).toSMul π := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, increments_apply,
    Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Stieltjes integrals are linear in their integrator on the domain where
both original integrals exist. -/
theorem hasIntegral_add_smul_integrator {I : Cell} {f : (Fin 1 → ℝ) → ℝ}
    {α β : ℝ → ℝ} {u v : ℝ}
    (hα : HasIntegral I IntegrationParams.Riemann f (increments α).toSMul u)
    (hβ : HasIntegral I IntegrationParams.Riemann f (increments β).toSMul v) (s : ℝ) :
    HasIntegral I IntegrationParams.Riemann f (increments (α + s • β)).toSMul (u + s * v) := by
  have hEq := funext (integralSum_add_smul_integrator (I := I) f α β s)
  rw [HasIntegral, hEq]
  exact hα.tendsto.add (hβ.tendsto.const_mul s)

/-- A nonnegative integrand has a nonnegative Stieltjes integral against a
nondecreasing integrator. -/
theorem hasIntegral_nonneg_of_monotoneOn {I : Cell} {α : ℝ → ℝ} {f : (Fin 1 → ℝ) → ℝ} {u : ℝ}
    (hα : MonotoneOn α (Icc (I.lower 0) (I.upper 0))) (hf : ∀ z ∈ Box.Icc I, 0 ≤ f z)
    (h : HasIntegral I IntegrationParams.Riemann f (increments α).toSMul u) : 0 ≤ u := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds h.tendsto
  filter_upwards with π
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, increments_apply]
  refine Finset.sum_nonneg fun J hJ => mul_nonneg ?_ (hf _ (π.tag_mem_Icc J))
  have hJI := π.le_of_mem hJ
  have hlo := Box.antitone_lower hJI 0
  have hhi := Box.monotone_upper hJI 0
  have hEnds := J.lower_le_upper 0
  exact sub_nonneg.mpr (hα ⟨hlo, hEnds.trans hhi⟩ ⟨hlo.trans hEnds, hhi⟩ hEnds)

/-- The closed step has unit increment exactly when the cell strictly starts
below the threshold and ends at or above it. -/
theorem increments_closedStep (c : ℝ) (J : Cell) :
    increments ((Ici c).indicator 1) J = if J.lower 0 < c ∧ c ≤ J.upper 0 then 1 else 0 := by
  by_cases hlo : c ≤ J.lower 0
  · have hhi := hlo.trans (J.lower_le_upper 0)
    simp [increments_apply, indicator, hlo, hhi, not_lt.mpr hlo]
  · by_cases hhi : c ≤ J.upper 0
    · simp [increments_apply, indicator, hlo, hhi, lt_of_not_ge hlo]
    · simp [increments_apply, indicator, hlo, hhi]

/-- The open step has unit increment exactly when the cell starts at or below
the threshold and strictly ends above it. -/
theorem increments_openStep (c : ℝ) (J : Cell) :
    increments ((Ioi c).indicator 1) J = if J.lower 0 ≤ c ∧ c < J.upper 0 then 1 else 0 := by
  by_cases hlo : c < J.lower 0
  · have hhi := hlo.trans_le (J.lower_le_upper 0)
    simp [increments_apply, indicator, hlo, hhi, not_le.mpr hlo]
  · by_cases hhi : c < J.upper 0
    · simp [increments_apply, indicator, hlo, hhi, le_of_not_gt hlo]
    · simp [increments_apply, indicator, hlo, hhi]

private theorem integralSum_eq_tag_of_unitIncrement {a b : ℝ} {hab : a < b} {α : ℝ → ℝ}
    {π : TaggedPrepartition (intervalBox hab)} (hπ : π.IsPartition)
    (p : Cell → Prop) [DecidablePred p]
    (hWeight : ∀ J, increments α J = if p J then 1 else 0) (hEnds : α b - α a = 1)
    (f : ℝ → ℝ) :
    ∃ J ∈ π, p J ∧ (∀ K ∈ π, K ≠ J → ¬ p K) ∧
      integralSum (fun z => f (z 0)) (increments α).toSMul π = f (π.tag J 0) := by
  let cuts := π.boxes.filter p
  have hCount : (cuts.card : ℝ) = 1 := by
    calc
      _ = ∑ J ∈ cuts, (1 : ℝ) := by simp
      _ = ∑ J ∈ π.boxes, increments α J := by simp [cuts, hWeight]
      _ = α b - α a := (increments α).sum_partition_boxes le_top hπ
      _ = 1 := hEnds
  obtain ⟨J, hUnique⟩ := Finset.card_eq_one.mp (show cuts.card = 1 by exact_mod_cast hCount)
  have hJ : J ∈ cuts := by simp [hUnique]
  obtain ⟨hJπ, hJp⟩ := Finset.mem_filter.mp hJ
  have hOther (K : Cell) (hK : K ∈ π) (hne : K ≠ J) : ¬ p K := by
    intro hp
    have hK' : K ∈ cuts := Finset.mem_filter.mpr ⟨hK, hp⟩
    exact hne (by simpa only [hUnique, Finset.mem_singleton] using hK')
  refine ⟨J, hJπ, hJp, hOther, ?_⟩
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, hWeight]
  rw [Finset.sum_eq_single_of_mem J hJπ]
  · simp [hJp]
  · exact fun K hK hne => by simp [hOther K hK hne]

/-- If `a < c ≤ b`, the closed step contributes the tag of the unique cell
whose left endpoint is below `c` and whose right endpoint is at or above `c`. -/
theorem integralSum_closedStep {a b c : ℝ} (hab : a < b) (hac : a < c) (hcb : c ≤ b)
    (f : ℝ → ℝ) {π : TaggedPrepartition (intervalBox hab)} (hπ : π.IsPartition) :
    ∃ J ∈ π, (J.lower 0 < c ∧ c ≤ J.upper 0) ∧
      (∀ K ∈ π, K ≠ J → ¬ (K.lower 0 < c ∧ c ≤ K.upper 0)) ∧
      integralSum (fun z => f (z 0)) (increments ((Ici c).indicator 1)).toSMul π = f (π.tag J 0) := by
  refine integralSum_eq_tag_of_unitIncrement hπ (fun J => J.lower 0 < c ∧ c ≤ J.upper 0)
    (increments_closedStep c) ?_ f
  simp [indicator, hcb, not_le.mpr hac]

/-- If `a ≤ c < b`, the open step contributes the tag of the unique cell
whose left endpoint is at or below `c` and whose right endpoint is above `c`. -/
theorem integralSum_openStep {a b c : ℝ} (hab : a < b) (hac : a ≤ c) (hcb : c < b)
    (f : ℝ → ℝ) {π : TaggedPrepartition (intervalBox hab)} (hπ : π.IsPartition) :
    ∃ J ∈ π, (J.lower 0 ≤ c ∧ c < J.upper 0) ∧
      (∀ K ∈ π, K ≠ J → ¬ (K.lower 0 ≤ c ∧ c < K.upper 0)) ∧
      integralSum (fun z => f (z 0)) (increments ((Ioi c).indicator 1)).toSMul π = f (π.tag J 0) := by
  refine integralSum_eq_tag_of_unitIncrement hπ (fun J => J.lower 0 ≤ c ∧ c < J.upper 0)
    (increments_openStep c) ?_ f
  simp [indicator, hcb, not_lt.mpr hac]

private theorem dist_tag_le_mesh {a b c : ℝ} {hab : a < b}
    {π : TaggedPrepartition (intervalBox hab)} (hTag : π.IsHenstock)
    {J : Cell} (hJ : J ∈ π) (hc : c ∈ closedCell J) :
    dist (π.tag J 0) c ≤ mesh π.toPrepartition := by
  have ht : π.tag J 0 ∈ closedCell J := ⟨(hTag J hJ).1 0, (hTag J hJ).2 0⟩
  have hDist : dist (π.tag J 0) c ≤ J.upper 0 - J.lower 0 := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [ht.1, hc.2], by linarith [ht.2, hc.1]⟩
  refine hDist.trans ?_
  rw [← endpoint_dist_eq_width]
  exact (mesh_le_iff _ (by unfold mesh; exact NNReal.coe_nonneg _)).mp le_rfl J hJ

private theorem hasIntegral_of_single_cell {a b c : ℝ} {α f : ℝ → ℝ} {hab : a < b}
    (hf : ContinuousWithinAt f (Icc a b) c)
    (hne : ∀ π : TaggedPrepartition (intervalBox hab), π.IsPartition →
      ∃ J ∈ π, c ∈ closedCell J ∧
        integralSum (fun z => f (z 0)) (increments α).toSMul π = f (π.tag J 0)) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments α).toSMul (f c) := by
  refine hasIntegral_iff_uniform_mesh.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hClose⟩ := continuousWithinAt_iff.mp hf ε hε
  refine ⟨δ / 2, half_pos hδ, fun π hπ hTag hMesh => ?_⟩
  obtain ⟨J, hJ, hc, hSum⟩ := hne π hπ
  have ht := π.tag_mem_Icc J
  have hdist := ((dist_tag_le_mesh hTag hJ hc).trans hMesh).trans_lt (half_lt_self hδ)
  rw [hSum]
  exact (hClose ⟨ht.1 0, ht.2 0⟩ hdist).le

/-- The closed threshold contributes `f c`, including a threshold at `b`. -/
theorem hasIntegral_closedStep {a b c : ℝ} (hab : a < b) (hac : a < c) (hcb : c ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Icc a b) c) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments ((Ici c).indicator 1)).toSMul (f c) := by
  refine hasIntegral_of_single_cell hf fun π hπ => ?_
  obtain ⟨J, hJ, hc, _, hSum⟩ := integralSum_closedStep hab hac hcb f hπ
  exact ⟨J, hJ, ⟨hc.1.le, hc.2⟩, hSum⟩

/-- The open threshold contributes `f c`, including a threshold at `a`. -/
theorem hasIntegral_openStep {a b c : ℝ} (hab : a < b) (hac : a ≤ c) (hcb : c < b)
    {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Icc a b) c) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments ((Ioi c).indicator 1)).toSMul (f c) := by
  refine hasIntegral_of_single_cell hf fun π hπ => ?_
  obtain ⟨J, hJ, hc, _, hSum⟩ := integralSum_openStep hab hac hcb f hπ
  exact ⟨J, hJ, ⟨hc.1, hc.2.le⟩, hSum⟩

/-- The closed step at the left endpoint is constant on the closed interval,
so every term has zero weight. -/
theorem integralSum_closedStep_left {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (π : TaggedPrepartition (intervalBox hab)) :
    integralSum (fun z => f (z 0)) (increments ((Ici a).indicator 1)).toSMul π = 0 := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hlo : a ≤ J.lower 0 := Box.antitone_lower (π.le_of_mem hJ) 0
  rw [increments_closedStep, if_neg (fun h => (not_lt_of_ge hlo) h.1), zero_mul]

theorem hasIntegral_closedStep_left {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann
      (fun z => f (z 0)) (increments ((Ici a).indicator 1)).toSMul 0 := by
  refine hasIntegral_iff_uniform_mesh.mpr (fun _ hε => ⟨1, zero_lt_one, fun π _ _ _ => ?_⟩)
  simpa only [integralSum_closedStep_left, dist_self] using hε.le

private theorem update_eq_steps (α : ℝ → ℝ) (c s : ℝ) :
    Function.update α c (α c + s) = α + s • ((Ici c).indicator 1 - (Ioi c).indicator 1) := by
  ext x
  rcases lt_trichotomy x c with h | rfl | h
  · simp [Function.update_of_ne h.ne, indicator, not_le.mpr h, not_lt.mpr h.le]
  · simp [indicator]
  · simp [Function.update_of_ne h.ne', indicator, h.le, h]

private theorem increments_update_sub (α : ℝ → ℝ) (c s : ℝ) (J : Cell) :
    increments (Function.update α c (α c + s)) J - increments α J =
      s * (increments ((Ici c).indicator 1) J - increments ((Ioi c).indicator 1) J) := by
  rw [update_eq_steps]
  simp only [increments_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem integralSum_update_sub {I : Cell} (α f : ℝ → ℝ) (c s : ℝ)
    (π : TaggedPrepartition I) :
    integralSum (fun z => f (z 0)) (increments (Function.update α c (α c + s))).toSMul π -
      integralSum (fun z => f (z 0)) (increments α).toSMul π =
    s * (integralSum (fun z => f (z 0)) (increments ((Ici c).indicator 1)).toSMul π -
      integralSum (fun z => f (z 0)) (increments ((Ioi c).indicator 1)).toSMul π) := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← sub_mul, ← sub_mul, increments_update_sub]
  ring

/-- Changing one interior value affects exactly the two neighboring weights
when the point is a cut, with signs `+s` on the left and `-s` on the right. -/
theorem integralSum_update_interior {a b c : ℝ} (hab : a < b) (hc : c ∈ Ioo a b)
    (α f : ℝ → ℝ) (s : ℝ) {π : TaggedPrepartition (intervalBox hab)} (hπ : π.IsPartition) :
    let P : Partition a b := .ofBoxes hab π.toPrepartition hπ
    let β := Function.update α c (α c + s)
    ∃ L ∈ π, ∃ R ∈ π,
      (L.lower 0 < c ∧ c ≤ L.upper 0) ∧ (R.lower 0 ≤ c ∧ c < R.upper 0) ∧
      (c ∈ P.points → L.upper 0 = c ∧ R.lower 0 = c ∧ L ≠ R ∧
        increments β L - increments α L = s ∧ increments β R - increments α R = -s ∧
          ∀ K ∈ π, K ≠ L → K ≠ R → increments β K = increments α K) ∧
      (c ∉ P.points → L = R ∧ ∀ K ∈ π, increments β K = increments α K) ∧
      (integralSum (fun z => f (z 0)) (increments β).toSMul π -
        integralSum (fun z => f (z 0)) (increments α).toSMul π =
          s * (f (π.tag L 0) - f (π.tag R 0))) := by
  classical
  let P : Partition a b := .ofBoxes hab π.toPrepartition hπ
  have hPoint : c ∈ P.points ↔ ∃ K ∈ π, K.upper 0 = c := by
    simp only [P, Partition.points, Partition.cells, Finset.mem_insert, Finset.mem_image,
      hc.1.ne', false_or]
    rfl
  obtain ⟨L, hL, hLc, hLOnly, hSumL⟩ := integralSum_closedStep hab hc.1 hc.2.le f hπ
  obtain ⟨R, hR, hRc, hROnly, hSumR⟩ := integralSum_openStep hab hc.1.le hc.2 f hπ
  refine ⟨L, hL, R, hR, hLc, hRc, ?_, ?_, ?_⟩
  · intro hCut
    obtain ⟨K, hK, hk⟩ := hPoint.mp hCut
    have hKL : K = L := by
      by_contra hne
      exact hLOnly K hK hne ⟨hk ▸ K.lower_lt_upper 0, hk.ge⟩
    have hLeft : L.upper 0 = c := hKL ▸ hk
    have hLR : L ≠ R := by
      intro h
      exact hRc.2.ne (hLeft.symm.trans (congrArg (fun J : Cell => J.upper 0) h))
    have hRight : R.lower 0 = c :=
      le_antisymm hRc.1 (not_lt.mp fun hlt => hLOnly R hR hLR.symm ⟨hlt, hRc.2.le⟩)
    refine ⟨hLeft, hRight, hLR, ?_, ?_, ?_⟩
    · rw [increments_update_sub, increments_closedStep, increments_openStep, if_pos hLc, hLeft]
      simp
    · rw [increments_update_sub, increments_closedStep, increments_openStep, if_pos hRc, hRight]
      simp
    · intro J hJ hJL hJR
      apply sub_eq_zero.mp
      rw [increments_update_sub, increments_closedStep, increments_openStep,
        if_neg (hLOnly J hJ hJL), if_neg (hROnly J hJ hJR), sub_self, mul_zero]
  · intro hCut
    have hLupper : c < L.upper 0 := hLc.2.lt_of_ne fun h => hCut (hPoint.mpr ⟨L, hL, h.symm⟩)
    have hEq : L = R := by
      by_contra hne
      exact hROnly L hL hne ⟨hLc.1.le, hLupper⟩
    refine ⟨hEq, fun K hK => sub_eq_zero.mp ?_⟩
    rw [increments_update_sub, increments_closedStep, increments_openStep]
    by_cases hKL : K = L
    · subst K
      simp only [hLc, if_true, hLc.1.le, hLupper, and_self, sub_self, mul_zero]
    · have hKR : K ≠ R := hEq ▸ hKL
      rw [if_neg (hLOnly K hK hKL), if_neg (hROnly K hK hKR), sub_self, mul_zero]
  · rw [integralSum_update_sub, hSumL, hSumR]

/-- An interior point change alters the tagged sums by a quantity tending
uniformly to zero over all closed tags and partitions as the mesh tends to zero. -/
theorem integralSum_update_interior_small {a b c : ℝ} (hab : a < b) (hc : c ∈ Ioo a b)
    {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Icc a b) c) (α : ℝ → ℝ) (s : ℝ) :
    ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ π : TaggedPrepartition (intervalBox hab),
      π.IsPartition → π.IsHenstock → mesh π.toPrepartition < δ →
        dist (integralSum (fun z => f (z 0)) (increments (Function.update α c (α c + s))).toSMul π)
          (integralSum (fun z => f (z 0)) (increments α).toSMul π) < ε := by
  intro ε hε
  let η := ε / (2 * (|s| + 1))
  have hDen : 0 < 2 * (|s| + 1) := by linarith [abs_nonneg s]
  have hη : 0 < η := div_pos hε hDen
  obtain ⟨δ, hδ, hClose⟩ := continuousWithinAt_iff.mp hf η hη
  refine ⟨δ, hδ, fun π hπ hTag hMesh => ?_⟩
  obtain ⟨L, hL, R, hR, hLc, hRc, _, _, hSum⟩ := integralSum_update_interior hab hc α f s hπ
  have hTagL := π.tag_mem_Icc L
  have hTagR := π.tag_mem_Icc R
  have hLclose := hClose ⟨hTagL.1 0, hTagL.2 0⟩
    ((dist_tag_le_mesh hTag hL ⟨hLc.1.le, hLc.2⟩).trans_lt hMesh)
  have hRclose := hClose ⟨hTagR.1 0, hTagR.2 0⟩
    ((dist_tag_le_mesh hTag hR ⟨hRc.1, hRc.2.le⟩).trans_lt hMesh)
  have hBudget : η * (2 * (|s| + 1)) = ε := div_mul_cancel₀ _ hDen.ne'
  rw [Real.dist_eq, hSum, abs_mul, ← Real.dist_eq]
  refine (mul_le_mul_of_nonneg_left
    ((dist_triangle_right _ _ (f c)).trans (add_le_add hLclose.le hRclose.le)) (abs_nonneg s)).trans_lt ?_
  nlinarith

/-- Whenever either integral exists, an interior change of the integrator at
one point leaves its value unchanged. -/
theorem hasIntegral_update_interior_iff {a b c : ℝ} (hab : a < b) (hc : c ∈ Ioo a b)
    {f α : ℝ → ℝ} (hf : ContinuousWithinAt f (Icc a b) c) (s u : ℝ) :
    HasIntegral (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0))
        (increments (Function.update α c (α c + s))).toSMul u ↔
      HasIntegral (intervalBox hab) IntegrationParams.Riemann (fun z => f (z 0))
        (increments α).toSMul u := by
  rw [hasIntegral_iff_uniform_mesh, hasIntegral_iff_uniform_mesh]
  constructor <;> intro h ε hε
  · obtain ⟨δ₁, hδ₁, hSmall⟩ := integralSum_update_interior_small hab hc hf α s (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hClose⟩ := h (ε / 2) (half_pos hε)
    refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun π hπ hTag hMesh => ?_⟩
    have hSmall' := hSmall π hπ hTag
      ((hMesh.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))
    have hSmallRev := hSmall'.le
    rw [dist_comm] at hSmallRev
    exact (dist_triangle _ _ _).trans
      ((add_le_add hSmallRev (hClose π hπ hTag (hMesh.trans (min_le_right _ _)))).trans (by linarith))
  · obtain ⟨δ₁, hδ₁, hSmall⟩ := integralSum_update_interior_small hab hc hf α s (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hClose⟩ := h (ε / 2) (half_pos hε)
    refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun π hπ hTag hMesh => ?_⟩
    have hSmall' := hSmall π hπ hTag
      ((hMesh.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁))
    exact (dist_triangle _ _ _).trans
      ((add_le_add hSmall'.le (hClose π hπ hTag (hMesh.trans (min_le_right _ _)))).trans (by linarith))

end MathLibrary.Analysis.RiemannStieltjes
