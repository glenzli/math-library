import MathLibrary.Analysis.Darboux
import MathLibrary.Analysis.RiemannStieltjes
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.Monotone

/-!
# Helly–Bray convergence for Riemann–Stieltjes integrals

A single fine partition gives a common approximation to all the integrals.
Convergence is needed at its endpoints and interior division points.
-/

open BoxIntegral Filter Metric Set
open scoped BoxIntegral Topology

namespace MathLibrary.Analysis.RiemannStieltjes

open Darboux (Cell Partition intervalBox)

/-- A relatively dense set of interior points supplies arbitrarily fine
full partitions with tags in the closed cells. -/
theorem exists_fine_tagged_partition_of_dense_interior {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {D : Set ℝ} (hD : D ⊆ Ioo a b) (hDense : Ioo a b ⊆ closure D) :
    ∃ π : TaggedPrepartition (intervalBox hab), π.IsPartition ∧ π.IsHenstock ∧
      mesh π.toPrepartition ≤ δ ∧
      ∀ J ∈ π, J.lower 0 ∈ insert a (insert b D) ∧ J.upper 0 ∈ insert a (insert b D) := by
  classical
  have hCl : Icc a b ⊆ closure D := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal hDense isClosed_closure
  have hCover : Icc a b ⊆ ⋃ d ∈ D, ball d (δ / 2) := by
    intro x hx
    obtain ⟨d, hd, hxd⟩ := Metric.mem_closure_iff.mp (hCl hx) (δ / 2) (half_pos hδ)
    exact mem_iUnion₂.mpr ⟨d, hd, hxd⟩
  obtain ⟨s, hsD, hsFinite, hsCover⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun _ _ => isOpen_ball) hCover
  let nodes : Finset ℝ := insert a (insert b hsFinite.toFinset)
  have hAllowed {x : ℝ} (hx : x ∈ nodes) : x ∈ insert a (insert b D) := by
    simp only [nodes, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_insert_iff] at hx ⊢
    exact hx.imp_right (Or.imp_right (fun h => hsD h))
  have hValid : insert a (insert b D) ⊆ Icc a b :=
    insert_subset_iff.mpr ⟨⟨le_rfl, hab.le⟩, insert_subset_iff.mpr
      ⟨⟨hab.le, le_rfl⟩, hD.trans Ioo_subset_Icc_self⟩⟩
  obtain ⟨P, hP⟩ := Partition.exists_points nodes (by simp [nodes]) (by simp [nodes])
    (fun _ hx => hValid (hAllowed hx))
  cases P with
  | singleton heq => exact (hab.ne heq).elim
  | ofBoxes hAB ρ hρ =>
    let P : Partition a b := .ofBoxes hAB ρ hρ
    let π : TaggedPrepartition (intervalBox hab) :=
      ⟨ρ, fun J => if J ∈ ρ then J.lower else (intervalBox hab).lower, fun J => by
        change (if J ∈ ρ then J.lower else (intervalBox hab).lower) ∈ Box.Icc (intervalBox hab)
        split_ifs with hJ
        · exact Box.le_iff_Icc.mp (ρ.le_of_mem hJ) J.lower_mem_Icc
        · exact (intervalBox hab).lower_mem_Icc⟩
    have hTag : π.IsHenstock := by
      intro J hJ
      change (if J ∈ ρ then J.lower else (intervalBox hab).lower) ∈ Box.Icc J
      rw [if_pos (show J ∈ ρ from hJ)]
      exact J.lower_mem_Icc
    have hCellWidth {J : Cell} (hJ : J ∈ ρ) : dist J.lower J.upper ≤ δ := by
      rw [endpoint_dist_eq_width]
      by_contra! hWide
      let x := (J.lower 0 + J.upper 0) / 2
      have hLo : a ≤ J.lower 0 := Box.antitone_lower (ρ.le_of_mem hJ) 0
      have hHi : J.upper 0 ≤ b := Box.monotone_upper (ρ.le_of_mem hJ) 0
      have hx : x ∈ Icc a b := by
        constructor <;> dsimp only [x] <;> linarith [J.lower_lt_upper 0]
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (hsCover hx)
      have hdNear : |x - d| < δ / 2 := by simpa only [mem_ball, Real.dist_eq] using hxd
      obtain ⟨hl, hu⟩ := abs_lt.mp hdNear
      have hdInside : d ∈ Ioo (J.lower 0) (J.upper 0) := by
        dsimp only [x] at hl hu
        exact ⟨by linarith, by linarith⟩
      have hdNode : d ∈ nodes := by simp [nodes, hd]
      have hdP : d ∈ P.points := hP.symm ▸ hdNode
      exact P.no_point_inside_cell (show J ∈ P.cells from hJ) hdP hdInside
    refine ⟨π, hρ, hTag, (mesh_le_iff _ hδ.le).mpr (fun _ hJ => hCellWidth hJ), ?_⟩
    intro J hJ
    have hJP : J ∈ P.cells := hJ
    exact ⟨hAllowed (hP ▸ P.lower_mem_points hJP), hAllowed (hP ▸ P.upper_mem_points hJP)⟩

/-- Along a fixed finite partition only the increments at its division points
are needed for convergence of the tagged sums. -/
theorem tendsto_integralSum_of_tendsto_nodes {I : Cell} (π : TaggedPrepartition I)
    {β : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {f : (Fin 1 → ℝ) → ℝ}
    (hNodes : ∀ J ∈ π,
      Tendsto (fun n => β n (J.lower 0)) atTop (𝓝 (α (J.lower 0))) ∧
      Tendsto (fun n => β n (J.upper 0)) atTop (𝓝 (α (J.upper 0)))) :
    Tendsto (fun n => integralSum f (increments (β n)).toSMul π) atTop
      (𝓝 (integralSum f (increments α).toSMul π)) := by
  simp only [integralSum, BoxAdditiveMap.toSMul_apply, smul_eq_mul, increments_apply]
  exact tendsto_finset_sum _ fun J hJ =>
    ((hNodes J hJ).2.sub (hNodes J hJ).1).mul tendsto_const_nhds

/-- Helly–Bray convergence with pointwise convergence at the two endpoints
and on a dense subset of the interior. The integrals are those of the
uniform closed-cell tagged Riemann–Stieltjes sums. -/
theorem tendsto_integral_hellyBray {a b : ℝ} (hab : a < b)
    {β : ℕ → ℝ → ℝ} {α f : ℝ → ℝ} {D : Set ℝ}
    (hD : D ⊆ Ioo a b) (hDense : Ioo a b ⊆ closure D)
    (hβ : ∀ n, BoundedVariationOn (β n) (Icc a b))
    (hα : BoundedVariationOn α (Icc a b))
    (hUniform : BddAbove (range fun n => (eVariationOn (β n) (Icc a b)).toReal))
    (ha : Tendsto (fun n => β n a) atTop (𝓝 (α a)))
    (hb : Tendsto (fun n => β n b) atTop (𝓝 (α b)))
    (hPoint : ∀ x ∈ D, Tendsto (fun n => β n x) atTop (𝓝 (α x)))
    (hf : ContinuousOn f (Icc a b)) :
    let I := intervalBox hab
    let F := fun x : Fin 1 → ℝ => f (x 0)
    (∀ n, Integrable I IntegrationParams.Riemann F (increments (β n)).toSMul) ∧
      Integrable I IntegrationParams.Riemann F (increments α).toSMul ∧
      Tendsto (fun n => integral I IntegrationParams.Riemann F (increments (β n)).toSMul)
        atTop (𝓝 (integral I IntegrationParams.Riemann F (increments α).toSMul)) := by
  let I := intervalBox hab
  let F := fun x : Fin 1 → ℝ => f (x 0)
  obtain ⟨W, hW⟩ := hUniform
  let V := max W (eVariationOn α (Icc a b)).toReal
  have hVβ (n : ℕ) : VariationBound (β n) I V := by
    intro π hπ
    exact (((variationBound_of_boundedVariationOn (I := I) (hβ n)) π hπ).trans
      (hW (mem_range_self n))).trans (le_max_left _ _)
  have hVα : VariationBound α I V := by
    intro π hπ
    exact ((variationBound_of_boundedVariationOn (I := I) hα) π hπ).trans (le_max_right _ _)
  have hF : ContinuousOn F (Box.Icc I) :=
    hf.comp (continuous_apply (0 : Fin 1)).continuousOn (by
      intro x hx
      rw [Box.Icc_eq_pi] at hx
      exact hx 0 (mem_univ 0))
  have hIβ (n : ℕ) : Integrable I IntegrationParams.Riemann F (increments (β n)).toSMul :=
    integrable_of_continuousOn_of_variationBound hF (hVβ n)
  have hIα : Integrable I IntegrationParams.Riemann F (increments α).toSMul :=
    integrable_of_continuousOn_of_variationBound hF hVα
  refine ⟨hIβ, hIα, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨m, hm, hSmall⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) V
  obtain ⟨δ, hδ, hUC⟩ :=
    Metric.uniformContinuousOn_iff.mp (I.isCompact_Icc.uniformContinuousOn_of_continuous hF) m hm
  obtain ⟨π, hπ, hTag, hMesh, hNodes⟩ :=
    exists_fine_tagged_partition_of_dense_interior hab (half_pos hδ) hD hDense
  have hOsc (J : Cell) (hJ : J ∈ π) (x : Fin 1 → ℝ) (hx : x ∈ Box.Icc J) :
      dist (F (π.tag J)) (F x) ≤ m := by
    have hDiam := Real.dist_le_of_mem_pi_Icc (hTag J hJ) hx
    have hMeshJ := (mesh_le_iff _ (half_pos hδ).le).mp hMesh J hJ
    have hDist : dist (π.tag J) x < δ := by linarith
    exact (hUC (π.tag J) (π.tag_mem_Icc J) x (Box.le_iff_Icc.mp (π.le_of_mem hJ) hx) hDist).le
  have hAll (x : ℝ) (hx : x ∈ insert a (insert b D)) : Tendsto (fun n => β n x) atTop (𝓝 (α x)) := by
    simp only [Set.mem_insert_iff] at hx
    rcases hx with rfl | rfl | hx
    · exact ha
    · exact hb
    · exact hPoint x hx
  have hSum := tendsto_integralSum_of_tendsto_nodes (f := F) π
    (fun J hJ => ⟨hAll _ (hNodes J hJ).1, hAll _ (hNodes J hJ).2⟩)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hSum (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hErrβ := dist_integralSum_le_of_hasIntegral hF (hVβ n) hm.le (hIβ n).hasIntegral hπ hOsc
  have hErrα := dist_integralSum_le_of_hasIntegral hF hVα hm.le hIα.hasIntegral hπ hOsc
  let ℓn := integral I IntegrationParams.Riemann F (increments (β n)).toSMul
  let ℓ := integral I IntegrationParams.Riemann F (increments α).toSMul
  let Sn := integralSum F (increments (β n)).toSMul π
  let S := integralSum F (increments α).toSMul π
  change dist ℓn ℓ < ε
  calc
    dist ℓn ℓ ≤ dist ℓn Sn + dist Sn ℓ := dist_triangle _ _ _
    _ ≤ dist Sn ℓn + (dist Sn S + dist S ℓ) := by
      rw [dist_comm ℓn Sn]
      exact add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith [hErrβ, hErrα, hN n hn]

/-- The interior continuity points of a real function of bounded variation
are dense in the interval's interior. -/
theorem dense_interior_continuity_points_of_boundedVariationOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Icc a b)) :
    Ioo a b ⊆ closure {x ∈ Ioo a b | ContinuousAt α x} := by
  let bad := {x ∈ Icc a b | ¬ ContinuousWithinAt α (Icc a b) x}
  have hCount : bad.Countable := by
    obtain ⟨p, q, hp, hq, heq⟩ := hα.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    apply (hp.countable_not_continuousWithinAt.union hq.countable_not_continuousWithinAt).mono
    rintro x ⟨hx, hBad⟩
    by_contra h
    have hContP : ContinuousWithinAt p (Icc a b) x := by
      by_contra hn
      exact h (Or.inl ⟨hx, hn⟩)
    have hContQ : ContinuousWithinAt q (Icc a b) x := by
      by_contra hn
      exact h (Or.inr ⟨hx, hn⟩)
    exact hBad (heq.symm ▸ hContP.sub hContQ)
  have hGood : Ioo a b ∩ badᶜ ⊆ {x ∈ Ioo a b | ContinuousAt α x} := by
    rintro x ⟨hInt, hx⟩
    have hCont : ContinuousWithinAt α (Icc a b) x := by
      by_contra h
      exact hx ⟨Ioo_subset_Icc_self hInt, h⟩
    exact ⟨hInt, hCont.continuousAt (Icc_mem_nhds hInt.1 hInt.2)⟩
  exact ((hCount.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo).trans (closure_mono hGood)

/-- The continuity points of the limiting integrator give a permissible
choice of dense interior set. The endpoints are assumed separately. -/
theorem tendsto_integral_hellyBray_at_continuity_points {a b : ℝ} (hab : a < b)
    {β : ℕ → ℝ → ℝ} {α f : ℝ → ℝ}
    (hβ : ∀ n, BoundedVariationOn (β n) (Icc a b))
    (hα : BoundedVariationOn α (Icc a b))
    (hUniform : BddAbove (range fun n => (eVariationOn (β n) (Icc a b)).toReal))
    (ha : Tendsto (fun n => β n a) atTop (𝓝 (α a)))
    (hb : Tendsto (fun n => β n b) atTop (𝓝 (α b)))
    (hPoint : ∀ x ∈ Ioo a b, ContinuousAt α x → Tendsto (fun n => β n x) atTop (𝓝 (α x)))
    (hf : ContinuousOn f (Icc a b)) :
    let I := intervalBox hab
    let F := fun x : Fin 1 → ℝ => f (x 0)
    Tendsto (fun n => integral I IntegrationParams.Riemann F (increments (β n)).toSMul)
      atTop (𝓝 (integral I IntegrationParams.Riemann F (increments α).toSMul)) :=
  (tendsto_integral_hellyBray hab (fun _ hx => hx.1)
    (dense_interior_continuity_points_of_boundedVariationOn hα)
    hβ hα hUniform ha hb (fun x hx => hPoint x hx.1 hx.2) hf).2.2

end MathLibrary.Analysis.RiemannStieltjes
