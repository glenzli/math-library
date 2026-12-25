import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Riemann–Stieltjes sums on a closed real interval

The endpoints of a `Box (Fin 1)` specify the interval. Its cells are disjoint
as half-open boxes, and a `TaggedPrepartition.IsHenstock` tag lies in the
corresponding closed cell. The volume uses the actual values of the integrator
at the endpoints of each cell.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open BoxIntegral Metric Set
open scoped BoxIntegral ENNReal Filter NNReal

/-- The Stieltjes increments of an arbitrary real function are box additive. -/
def increments (α : ℝ → ℝ) : Fin 1 →ᵇᵃ ℝ :=
  BoxAdditiveMap.ofMapSplitAdd (fun J => α (J.upper 0) - α (J.lower 0)) ⊤ (by
    intro J _ i t ht
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [Box.splitLower_def ht, Box.splitUpper_def ht, ← WithBot.some_eq_coe,
      Option.elim', Function.update_self]
    ring)

@[simp]
theorem increments_apply (α : ℝ → ℝ) (J : Box (Fin 1)) :
    increments α J = α (J.upper 0) - α (J.lower 0) :=
  rfl

/-- Over one real coordinate, the two endpoints have distance equal to the
length of the cell. -/
theorem endpoint_dist_eq_width (J : Box (Fin 1)) :
    dist J.lower J.upper = J.upper 0 - J.lower 0 := by
  have h : dist J.lower J.upper = dist (J.lower 0) (J.upper 0) := by
    refine le_antisymm ?_ (dist_le_pi_dist J.lower J.upper 0)
    exact (dist_pi_le_iff dist_nonneg).2 fun i => by simp only [Fin.eq_zero i, le_refl]
  rw [h, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (J.lower_le_upper 0))]

/-- The mesh is the maximum cell width, with value zero for an empty
prepartition. -/
noncomputable def mesh {I : Box (Fin 1)} (π : Prepartition I) : ℝ :=
  ↑(π.boxes.sup (fun J => nndist J.lower J.upper) : ℝ≥0)

theorem mesh_le_iff {I : Box (Fin 1)} (π : Prepartition I) {δ : ℝ} (hδ : 0 ≤ δ) :
    mesh π ≤ δ ↔ ∀ J ∈ π, dist J.lower J.upper ≤ δ := by
  rw [mesh, ← Real.coe_toNNReal δ hδ, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact forall₂_congr fun J _ => by rw [← coe_nndist, NNReal.coe_le_coe]

/-- The Riemann box filter is equivalent to a uniform bound on the mesh of
full partitions with tags in their closed cells. -/
theorem hasIntegral_iff_uniform_mesh {α : ℝ → ℝ} {I : Box (Fin 1)}
    {f : (Fin 1 → ℝ) → ℝ} {ℓ : ℝ} :
    HasIntegral I IntegrationParams.Riemann f (increments α).toSMul ℓ ↔
      ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ π : TaggedPrepartition I,
        π.IsPartition → π.IsHenstock → mesh π.toPrepartition ≤ δ →
          dist (integralSum f (increments α).toSMul π) ℓ ≤ ε := by
  rw [hasIntegral_iff]
  constructor
  · intro h ε hε
    obtain ⟨r, hConst, hClose⟩ := h ε hε
    refine ⟨r 0 0, (r 0 0).property, fun π hπ hTag hMesh => hClose 0 π ?_ hπ⟩
    refine ⟨?_, fun _ => hTag, by simp [IntegrationParams.Riemann],
      by simp [IntegrationParams.Riemann]⟩
    intro J hJ x hx
    refine mem_closedBall.mpr ?_
    rw [hConst 0 rfl]
    exact (Real.dist_le_of_mem_pi_Icc hx (hTag J hJ)).trans
      ((mesh_le_iff _ (r 0 0).property.le).mp hMesh J hJ)
  · intro h ε hε
    obtain ⟨δ, hδ, hClose⟩ := h ε hε
    let radius : Ioi (0 : ℝ) := ⟨δ / 2, half_pos hδ⟩
    refine ⟨fun _ _ => radius, fun _ _ _ => rfl, ?_⟩
    intro c π hπ hPartition
    refine hClose π hPartition (hπ.isHenstock rfl) ((mesh_le_iff _ hδ.le).mpr ?_)
    intro J hJ
    have hLower := mem_closedBall.mp (hπ.isSubordinate J hJ J.lower_mem_Icc)
    have hUpper := mem_closedBall.mp (hπ.isSubordinate J hJ J.upper_mem_Icc)
    have hDist := dist_triangle_right J.lower J.upper (π.tag J)
    change dist J.lower (π.tag J) ≤ δ / 2 at hLower
    change dist J.upper (π.tag J) ≤ δ / 2 at hUpper
    linarith

/-- A bound for the sum of absolute increments over every full partition. -/
def VariationBound (α : ℝ → ℝ) (I : Box (Fin 1)) (V : ℝ) : Prop :=
  ∀ π : Prepartition I, π.IsPartition → ∑ J ∈ π.boxes, |increments α J| ≤ V

private noncomputable def variationVolume (α : ℝ → ℝ) : Fin 1 →ᵇᵃ ℝ≥0∞ :=
  BoxAdditiveMap.ofMapSplitAdd (fun J => eVariationOn α (Icc (J.lower 0) (J.upper 0))) ⊤ (by
    intro J _ i t ht
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [Box.splitLower_def ht, Box.splitUpper_def ht, ← WithBot.some_eq_coe,
      Option.elim', Function.update_self]
    simpa only [Set.univ_inter] using
      eVariationOn.Icc_add_Icc α (s := Set.univ) ht.1.le ht.2.le (Set.mem_univ t))

/-- The usual total variation bounds the sum of absolute increments over the
cells of any one-dimensional box partition. -/
theorem variationBound_of_boundedVariationOn {α : ℝ → ℝ} {I : Box (Fin 1)}
    (hα : BoundedVariationOn α (Icc (I.lower 0) (I.upper 0))) :
    VariationBound α I (eVariationOn α (Icc (I.lower 0) (I.upper 0))).toReal := by
  intro π hπ
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hα, ENNReal.ofReal_sum_of_nonneg (fun J _ => abs_nonneg _)]
  calc
    _ ≤ ∑ J ∈ π.boxes, variationVolume α J := by
      refine Finset.sum_le_sum fun J _ => ?_
      change ENNReal.ofReal |increments α J| ≤ eVariationOn α (Icc (J.lower 0) (J.upper 0))
      rw [increments_apply, ← Real.dist_eq, ← edist_dist]
      exact eVariationOn.edist_le α ⟨J.lower_le_upper 0, le_rfl⟩ ⟨le_rfl, J.lower_le_upper 0⟩
    _ = eVariationOn α (Icc (I.lower 0) (I.upper 0)) :=
      (variationVolume α).sum_partition_boxes le_top hπ

theorem variationBound_of_monotoneOn {α : ℝ → ℝ} {I : Box (Fin 1)}
    (hα : MonotoneOn α (Icc (I.lower 0) (I.upper 0))) :
    VariationBound α I (α (I.upper 0) - α (I.lower 0)) := by
  intro π hπ
  calc
    ∑ J ∈ π.boxes, |increments α J| = ∑ J ∈ π.boxes, increments α J := by
      refine Finset.sum_congr rfl fun J hJ => abs_of_nonneg ?_
      have hJI := π.le_of_mem hJ
      have hLower := Box.antitone_lower hJI 0
      have hUpper := Box.monotone_upper hJI 0
      have hEnds := J.lower_le_upper 0
      rw [increments_apply]
      exact sub_nonneg.mpr (hα ⟨hLower, hEnds.trans hUpper⟩
        ⟨hLower.trans hEnds, hUpper⟩ hEnds)
    _ = α (I.upper 0) - α (I.lower 0) :=
      (increments α).sum_partition_boxes le_top hπ
    _ ≤ α (I.upper 0) - α (I.lower 0) := le_rfl

/-- The difference of two sums is bounded using both oscillation bounds and
the variation of the integrator on their common refinement. -/
theorem dist_integralSum_le_of_oscillation {α : ℝ → ℝ} {I : Box (Fin 1)}
    {f : (Fin 1 → ℝ) → ℝ} {V M₁ M₂ : ℝ} (hV : VariationBound α I V)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {π₁ π₂ : TaggedPrepartition I}
    (hπ₁ : π₁.IsPartition) (hπ₂ : π₂.IsPartition)
    (h₁ : ∀ J ∈ π₁, ∀ x ∈ Box.Icc J, dist (f (π₁.tag J)) (f x) ≤ M₁)
    (h₂ : ∀ J ∈ π₂, ∀ x ∈ Box.Icc J, dist (f (π₂.tag J)) (f x) ≤ M₂) :
    dist (integralSum f (increments α).toSMul π₁)
      (integralSum f (increments α).toSMul π₂) ≤ V * (M₁ + M₂) := by
  -- The oscillation hypotheses already compare the actual tags with every point
  -- of each cell, so a point in each refined cell works for both estimates.
  have refinementBound {π ρ : TaggedPrepartition I} {M : ℝ}
      (h : ∀ J ∈ π, ∀ x ∈ Box.Icc J, dist (f (π.tag J)) (f x) ≤ M)
      {J : Box (Fin 1)} (hJ : J ∈ π.infPrepartition ρ.toPrepartition) :
      dist (f ((π.infPrepartition ρ.toPrepartition).tag J)) (f J.upper) ≤ M := by
    obtain ⟨K, hK, hJK⟩ := (π.toPrepartition.mem_biUnion).1 hJ
    change dist (f (π.tag (π.toPrepartition.biUnionIndex ρ.toPrepartition.restrict J)))
      (f J.upper) ≤ M
    rw [Prepartition.biUnionIndex_of_mem _ hK hJK]
    exact h K hK J.upper (Box.le_iff_Icc.mp ((ρ.toPrepartition.restrict K).le_of_mem hJK)
      J.upper_mem_Icc)
  rw [Real.dist_eq, integralSum_sub_partitions f (increments α).toSMul hπ₁ hπ₂]
  simp only [BoxAdditiveMap.toSMul_apply, smul_eq_mul, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ J ∈ (π₁.toPrepartition ⊓ π₂.toPrepartition).boxes,
        |increments α J| * (M₁ + M₂) := by
      refine Finset.sum_le_sum fun J hJ => ?_
      have hJ₁ : J ∈ π₁.infPrepartition π₂.toPrepartition := hJ
      have hJ₂ := TaggedPrepartition.mem_infPrepartition_comm.mp hJ₁
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.dist_eq]
      exact (dist_triangle_right _ _ (f J.upper)).trans
        (add_le_add (refinementBound h₁ hJ₁) (refinementBound h₂ hJ₂))
    _ = (∑ J ∈ (π₁.toPrepartition ⊓ π₂.toPrepartition).boxes, |increments α J|) *
        (M₁ + M₂) := by rw [Finset.sum_mul]
    _ ≤ V * (M₁ + M₂) :=
      mul_le_mul_of_nonneg_right (hV _ (hπ₁.inf hπ₂)) (add_nonneg hM₁ hM₂)

private theorem exists_radius_of_oscillation {I : Box (Fin 1)} {f : (Fin 1 → ℝ) → ℝ}
    (hf : ContinuousOn f (Box.Icc I)) {m : ℝ} (hm : 0 < m) :
    ∃ radius : Ioi (0 : ℝ), ∀ (π : TaggedPrepartition I), π.IsSubordinate (fun _ => radius) →
      ∀ J ∈ π, ∀ x ∈ Box.Icc J, dist (f (π.tag J)) (f x) ≤ m := by
  obtain ⟨δ, hδ, hUniform⟩ :=
    Metric.uniformContinuousOn_iff.mp (I.isCompact_Icc.uniformContinuousOn_of_continuous hf) m hm
  refine ⟨⟨δ / 2, half_pos hδ⟩, ?_⟩
  intro π hπ J hJ x hx
  have hxδ := Metric.mem_closedBall.mp (hπ J hJ hx)
  change dist x (π.tag J) ≤ δ / 2 at hxδ
  have hdist : dist (π.tag J) x < δ := by rw [dist_comm]; linarith
  exact (hUniform (π.tag J) (π.tag_mem_Icc J) x
    (Box.le_iff_Icc.mp (π.le_of_mem hJ) hx) hdist).le

/-- A continuous integrand has a uniform-mesh Riemann–Stieltjes integral for
any integrator whose variation is bounded. -/
theorem integrable_of_continuousOn_of_variationBound {α : ℝ → ℝ} {I : Box (Fin 1)}
    {f : (Fin 1 → ℝ) → ℝ} {V : ℝ} (hf : ContinuousOn f (Box.Icc I))
    (hV : VariationBound α I V) :
    Integrable I IntegrationParams.Riemann f (increments α).toSMul := by
  refine integrable_iff_cauchy_basis.2 fun ε hε => ?_
  obtain ⟨m, hm, hmε⟩ := exists_pos_mul_lt hε (2 * V)
  obtain ⟨radius, hOscillation⟩ := exists_radius_of_oscillation hf hm
  refine ⟨fun _ _ => radius, fun _ _ _ => rfl, ?_⟩
  intro c₁ c₂ π₁ π₂ hc₁ hπ₁ hc₂ hπ₂
  refine (dist_integralSum_le_of_oscillation hV hm.le hm.le hπ₁ hπ₂
    (hOscillation π₁ hc₁.isSubordinate) (hOscillation π₂ hc₂.isSubordinate)).trans ?_
  calc
    V * (m + m) = 2 * V * m := by ring
    _ ≤ ε := hmε.le

/-- The distance between a fixed tagged sum and the integral has the same
variation-times-oscillation bound as comparison with an arbitrarily fine sum. -/
theorem dist_integralSum_le_of_hasIntegral {α : ℝ → ℝ} {I : Box (Fin 1)}
    {f : (Fin 1 → ℝ) → ℝ} {V M ℓ : ℝ}
    (hf : ContinuousOn f (Box.Icc I)) (hV : VariationBound α I V) (hM : 0 ≤ M)
    (hℓ : HasIntegral I IntegrationParams.Riemann f (increments α).toSMul ℓ)
    {π : TaggedPrepartition I} (hπ : π.IsPartition)
    (hOsc : ∀ J ∈ π, ∀ x ∈ Box.Icc J, dist (f (π.tag J)) (f x) ≤ M) :
    dist (integralSum f (increments α).toSMul π) ℓ ≤ V * M := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨m, hm, hmε⟩ := exists_pos_mul_lt (half_pos (sub_pos.mpr hb)) V
  obtain ⟨radius, hRadius⟩ := exists_radius_of_oscillation hf hm
  obtain ⟨r, _, hClose⟩ := hasIntegral_iff.mp hℓ ((b - V * M) / 2)
    (half_pos (sub_pos.mpr hb))
  obtain ⟨ρ, hρ, hPartition⟩ := IntegrationParams.Riemann.exists_memBaseSet_isPartition I
    (le_rfl : I.distortion ≤ I.distortion) (fun x => min (r I.distortion x) radius)
  have hρr := hρ.isSubordinate.mono fun _ _ => min_le_left _ _
  have hρradius := hρ.isSubordinate.mono fun _ _ => min_le_right _ _
  have hπρ := dist_integralSum_le_of_oscillation hV hM hm.le hπ hPartition
    hOsc (hRadius ρ hρradius)
  have hρℓ := hClose I.distortion ρ
    ⟨hρr, hρ.isHenstock, hρ.distortion_le, hρ.exists_compl⟩ hPartition
  calc
    _ ≤ dist (integralSum f (increments α).toSMul π) (integralSum f (increments α).toSMul ρ) +
        dist (integralSum f (increments α).toSMul ρ) ℓ := dist_triangle _ _ _
    _ ≤ V * (M + m) + (b - V * M) / 2 := add_le_add hπρ hρℓ
    _ ≤ b := by rw [mul_add]; linarith

private theorem abs_integralSum_le {α : ℝ → ℝ} {I : Box (Fin 1)}
    {f : (Fin 1 → ℝ) → ℝ} {V B : ℝ} (hV : VariationBound α I V) (hB : 0 ≤ B)
    (hBound : ∀ x ∈ Box.Icc I, |f x| ≤ B) {π : TaggedPrepartition I} (hπ : π.IsPartition) :
    |integralSum f (increments α).toSMul π| ≤ V * B := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ J ∈ π.boxes, |increments α J| * B := by
      refine Finset.sum_le_sum fun J _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hBound _ (π.tag_mem_Icc J)) (abs_nonneg _)
    _ = (∑ J ∈ π.boxes, |increments α J|) * B := by rw [Finset.sum_mul]
    _ ≤ V * B := mul_le_mul_of_nonneg_right (hV _ hπ) hB

/-- A uniform bound for the integrand gives the corresponding variation-norm
bound for its Riemann–Stieltjes integral. -/
theorem abs_le_of_hasIntegral {α : ℝ → ℝ} {I : Box (Fin 1)}
    {f : (Fin 1 → ℝ) → ℝ} {V B ℓ : ℝ} (hV : VariationBound α I V) (hB : 0 ≤ B)
    (hBound : ∀ x ∈ Box.Icc I, |f x| ≤ B)
    (hℓ : HasIntegral I IntegrationParams.Riemann f (increments α).toSMul ℓ) : |ℓ| ≤ V * B := by
  apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hℓ.tendsto)
  filter_upwards [IntegrationParams.Riemann.eventually_isPartition I] with π hπ
  exact abs_integralSum_le hV hB hBound hπ

/-- The modulus of continuity of the integrand on the ambient closed interval. -/
noncomputable def modulus (f : (Fin 1 → ℝ) → ℝ) (I : Box (Fin 1)) (δ : ℝ) : ℝ :=
  sSup {d | ∃ x ∈ Box.Icc I, ∃ y ∈ Box.Icc I, dist x y ≤ δ ∧ dist (f x) (f y) = d}

/-- The supremum of the absolute value of the integrand on the closed interval. -/
noncomputable def supNorm (f : (Fin 1 → ℝ) → ℝ) (I : Box (Fin 1)) : ℝ :=
  sSup ((fun x => |f x|) '' Box.Icc I)

/-- A continuous integrand and a bounded-variation integrator admit a
Riemann–Stieltjes integral with the modulus-of-continuity and sup-norm bounds. -/
theorem exists_hasIntegral_with_bounds {α : ℝ → ℝ} {I : Box (Fin 1)}
    {f : (Fin 1 → ℝ) → ℝ} (hf : ContinuousOn f (Box.Icc I))
    (hα : BoundedVariationOn α (Icc (I.lower 0) (I.upper 0))) :
    let V := (eVariationOn α (Icc (I.lower 0) (I.upper 0))).toReal
    ∃ ℓ, HasIntegral I IntegrationParams.Riemann f (increments α).toSMul ℓ ∧
      (∀ π : TaggedPrepartition I, π.IsPartition → π.IsHenstock →
        dist ℓ (integralSum f (increments α).toSMul π) ≤ V * modulus f I (mesh π.toPrepartition)) ∧
      |ℓ| ≤ V * supNorm f I := by
  dsimp only
  have hV := variationBound_of_boundedVariationOn hα
  obtain ⟨ℓ, hℓ⟩ := integrable_of_continuousOn_of_variationBound hf hV
  have hNormBdd : BddAbove ((fun x => |f x|) '' Box.Icc I) :=
    (I.isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove
  have hNorm : ∀ x ∈ Box.Icc I, |f x| ≤ supNorm f I :=
    fun x hx => le_csSup hNormBdd (mem_image_of_mem _ hx)
  have hNormPos : 0 ≤ supNorm f I := (abs_nonneg _).trans (hNorm I.upper I.upper_mem_Icc)
  have hModulus (δ : ℝ) {x y : Fin 1 → ℝ} (hx : x ∈ Box.Icc I) (hy : y ∈ Box.Icc I)
      (hxy : dist x y ≤ δ) : dist (f x) (f y) ≤ modulus f I δ := by
    have hBdd : BddAbove {d | ∃ x ∈ Box.Icc I, ∃ y ∈ Box.Icc I,
        dist x y ≤ δ ∧ dist (f x) (f y) = d} := by
      refine ⟨supNorm f I + supNorm f I, ?_⟩
      rintro d ⟨u, hu, v, hv, _, rfl⟩
      have hTriangle := dist_triangle (f u) 0 (f v)
      simp [Real.dist_eq] at hTriangle
      exact hTriangle.trans (add_le_add (hNorm u hu) (hNorm v hv))
    exact le_csSup hBdd ⟨x, hx, y, hy, hxy, rfl⟩
  refine ⟨ℓ, hℓ, ?_, abs_le_of_hasIntegral hV hNormPos hNorm hℓ⟩
  intro π hπ hTag
  have hMeshPos : 0 ≤ mesh π.toPrepartition := NNReal.coe_nonneg _
  have hModulusPos : 0 ≤ modulus f I (mesh π.toPrepartition) := dist_nonneg.trans
    (hModulus _ I.upper_mem_Icc I.upper_mem_Icc (by simpa only [dist_self] using hMeshPos))
  rw [dist_comm]
  refine dist_integralSum_le_of_hasIntegral hf hV hModulusPos hℓ hπ fun J hJ x hx => ?_
  have hJI := Box.le_iff_Icc.mp (π.le_of_mem hJ)
  refine hModulus _ (π.tag_mem_Icc J) (hJI hx) ?_
  exact (Real.dist_le_of_mem_pi_Icc (hTag J hJ) hx).trans
    ((mesh_le_iff _ hMeshPos).mp le_rfl J hJ)

end MathLibrary.Analysis.RiemannStieltjes
