import MathLibrary.DifferentialGeometry.TangentCurves
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace MathLibrary.DifferentialGeometry.RiemannianDistance
open Set MeasureTheory Manifold Bundle
open scoped Manifold Bundle ContDiff ENNReal Topology
noncomputable section

section QuotientComparison
open MathLibrary.DifferentialGeometry.TangentCurves
open ChartedSpace IsManifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) ∞ M]

/-- The standard manifold tangent space uses the chart at its base point;
this is the actual linear identification with the textbook curve quotient. -/
def nativeTangentEquiv (p : M) : Tangent E p ≃ₗ[ℝ] TangentSpace (𝓘(ℝ,E)) p :=
  coordinateLinearEquiv (chart_mem_maximalAtlas p) (mem_chart_source E p)

/-- Native manifold derivative sends a genuine smooth representative to the
same vector as its curve equivalence class. -/
theorem nativeTangent_velocity {p : M} (γ : Curve E p) :
    (nativeTangentEquiv p (cls γ) : E) =
      (mfderiv 𝓘(ℝ) (𝓘(ℝ,E)) γ.toFun 0 (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)) : E) := by
  have hs := γ.smooth.contMDiffAt (γ.domain_open.mem_nhds γ.zero_mem)
  have hd := hs.mdifferentiableAt (by simp)
  unfold mfderiv
  rw [if_pos hd]
  change deriv (chartAt E p ∘ γ.toFun) 0 =
    fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ) (𝓘(ℝ,E)) (0 : ℝ) γ.toFun)
      (range 𝓘(ℝ)) (extChartAt 𝓘(ℝ) (0 : ℝ) 0) 1
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe,
    Set.range_id, fderivWithin_univ, Function.comp_id, id_eq, fderiv_apply_one_eq_deriv]
  rw [γ.at_zero]
  rfl

end QuotientComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ,E)) 1 M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ,E)) x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ,E)) x)]

/-- The source's actual Riemannian norm, using the native tangent bundle.
No distance structure on M is assumed. -/
def closedSpeed (γ : ℝ → M) (a b t : ℝ) : ℝ :=
  ‖mfderivWithin 𝓘(ℝ) (𝓘(ℝ,E)) γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t)‖

omit [IsManifold (𝓘(ℝ,E)) 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ,E)) x)] in
theorem speed_is_metric_sqrt (γ : ℝ → M) (a b t : ℝ) :
    closedSpeed (E:=E) γ a b t =
      Real.sqrt (inner ℝ (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,E)) γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t))
        (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,E)) γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t))) := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem speed_continuous {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)) 1 γ (Icc a b)) : ContinuousOn (closedSpeed (E:=E) γ a b) (Icc a b) := by
  let sec : ℝ → TangentBundle 𝓘(ℝ) ℝ := fun t => ⟨t,1⟩
  have hsec : Continuous sec := by
    change Continuous ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ∘ (fun t : ℝ => (t,(1:ℝ))))
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hu : UniqueMDiffOn 𝓘(ℝ) (Icc a b) := by
    rw [uniqueMDiffOn_iff_uniqueDiffOn]
    exact uniqueDiffOn_Icc hab
  have hv : ContinuousOn
      (fun t : ℝ => (⟨γ t, mfderivWithin 𝓘(ℝ) (𝓘(ℝ,E)) γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t)⟩ :
        TangentBundle (𝓘(ℝ,E)) M)) (Icc a b) :=
    (hγ.continuousOn_tangentMapWithin le_rfl hu).comp hsec.continuousOn (fun _ ht => ht)
  have H := (hv.inner_bundle hv).sqrt
  simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at H ⊢
  exact H

/-- Real length with the legitimate one-sided endpoint derivatives. -/
def closedLength (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, closedSpeed (E:=E) γ a b t

omit [IsManifold (𝓘(ℝ,E)) 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ,E)) x)] in
theorem closedLength_nonneg (γ : ℝ → M) (a b : ℝ) : 0 ≤ closedLength (E:=E) γ a b :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem closedLength_extended {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)) 1 γ (Icc a b)) :
    ENNReal.ofReal (closedLength (E:=E) γ a b) = pathELength (𝓘(ℝ,E)) γ a b := by
  rw [closedLength, ofReal_integral_eq_lintegral_ofReal
    ((speed_continuous (E:=E) hab hγ).integrableOn_compact isCompact_Icc)
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))]
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  simp only [closedSpeed, ofReal_norm_eq_enorm]

/-- The closed C¹ pieces permit arbitrary distinct derivatives at shared joins.
A zero-duration constant parameter interval is represented by the nil case. -/
inductive FinitePieces (γ : ℝ → M) : ℝ → ℝ → Type
  | nil (a : ℝ) : FinitePieces γ a a
  | cons {a b c : ℝ} (hab : a < b) (smooth : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)) 1 γ (Icc a b))
      (tail : FinitePieces γ b c) : FinitePieces γ a c

def finiteLength {γ : ℝ → M} {a b : ℝ} : FinitePieces (E:=E) γ a b → ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail => closedLength (E:=E) γ a b + finiteLength tail

omit [IsManifold (𝓘(ℝ,E)) 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ,E)) x)] in
theorem finiteLength_nonneg {γ : ℝ → M} {a b : ℝ} (P : FinitePieces (E:=E) γ a b) :
    0 ≤ finiteLength (E:=E) P := by
  induction P with
  | nil => simp [finiteLength]
  | cons hab smooth tail ih => exact add_nonneg (closedLength_nonneg (E:=E) γ _ _) ih

omit [IsManifold (𝓘(ℝ,E)) 1 M] [RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ,E)) x)] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ,E)) x)] in
theorem finitePieces_order {γ : ℝ → M} {a b : ℝ} (P : FinitePieces (E:=E) γ a b) : a ≤ b := by
  induction P with
  | nil => rfl
  | cons hab _ _ ih => exact hab.le.trans ih

theorem finiteLength_extended {γ : ℝ → M} {a b : ℝ} (P : FinitePieces (E:=E) γ a b) :
    ENNReal.ofReal (finiteLength (E:=E) P) = pathELength (𝓘(ℝ,E)) γ a b := by
  induction P with
  | nil => simp [finiteLength]
  | cons hab smooth tail ih =>
      rw [finiteLength, ENNReal.ofReal_add (closedLength_nonneg (E:=E) γ _ _) (finiteLength_nonneg (E:=E) tail),
        closedLength_extended (E:=E) hab smooth, ih, pathELength_add hab.le (finitePieces_order (E:=E) tail)]

/-- The real length does not depend on the chosen finite C¹ partition. -/
theorem finiteLength_partition_independent {γ : ℝ → M} {a b : ℝ}
    (P Q : FinitePieces (E:=E) γ a b) :
    finiteLength (E:=E) P = finiteLength (E:=E) Q := by
  have H := (finiteLength_extended (E:=E) P).trans (finiteLength_extended (E:=E) Q).symm
  exact (ENNReal.toReal_ofReal (finiteLength_nonneg (E:=E) P)).symm.trans
    ((congrArg ENNReal.toReal H).trans (ENNReal.toReal_ofReal (finiteLength_nonneg (E:=E) Q)))

/-- All true finite piecewise C¹ curves, with unrestricted endpoints of the
parameter interval and arbitrary common endpoint values at each join. -/
def lengthSet (p q : M) : Set ℝ :=
  {L | ∃ (γ : ℝ → M) (a b : ℝ) (P : FinitePieces (E:=E) γ a b),
    γ a = p ∧ γ b = q ∧ finiteLength (E:=E) P = L}

omit [IsManifold (𝓘(ℝ,E)) 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ,E)) x)] in
theorem lengthSet_bddBelow (p q : M) : BddBelow (lengthSet (E:=E) p q) :=
  ⟨0, by rintro L ⟨γ,a,b,P,_,_,rfl⟩; exact finiteLength_nonneg (E:=E) P⟩

theorem edist_le_finiteLength {γ : ℝ → M} {a b : ℝ} (P : FinitePieces (E:=E) γ a b) :
    riemannianEDist (𝓘(ℝ,E)) (γ a) (γ b) ≤ ENNReal.ofReal (finiteLength (E:=E) P) := by
  induction P with
  | nil => simp [finiteLength, riemannianEDist_self]
  | cons hab smooth tail ih =>
      rw [finiteLength, ENNReal.ofReal_add (closedLength_nonneg (E:=E) γ _ _) (finiteLength_nonneg (E:=E) tail),
        closedLength_extended (E:=E) hab smooth]
      exact riemannianEDist_triangle.trans (add_le_add
        (riemannianEDist_le_pathELength smooth rfl rfl hab.le) ih)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Reuse Mathlib's construction of the extended metric: its underlying topology
is judgmentally the original topology on the manifold. Hausdorff finite
dimension supplies regularity by local compactness, not by an extra hypothesis. -/
abbrev nativeEMetric : EMetricSpace M := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact EMetricSpace.ofRiemannianMetric (𝓘(ℝ,E)) M

theorem nativeEDist_eq (p q : M) :
    @edist M (nativeEMetric (E:=E) (M:=M)).toEDist p q =
      riemannianEDist (𝓘(ℝ,E)) p q := rfl

variable [PreconnectedSpace M]

theorem riemannianEDist_finite (p q : M) :
    riemannianEDist (𝓘(ℝ,E)) p q ≠ ⊤ := by
  letI : EMetricSpace M := nativeEMetric (E:=E)
  have H : Metric.eball p ⊤ = univ :=
    IsClopen.eq_univ ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
      ⟨p, Metric.mem_eball_self (by simp)⟩
  have hq : q ∈ Metric.eball p ⊤ := H.symm ▸ mem_univ q
  have hq' : edist q p < ⊤ := hq
  rw [edist_comm, nativeEDist_eq] at hq'
  exact hq'.ne

theorem exists_finiteLength_lt (p q : M) (r : ℝ)
    (hr : (riemannianEDist (𝓘(ℝ,E)) p q).toReal < r) :
    ∃ L ∈ lengthSet (E:=E) p q, L < r := by
  have hfin := riemannianEDist_finite (E:=E) p q
  have hr0 : 0 < r := ENNReal.toReal_nonneg.trans_lt hr
  have hlt : riemannianEDist (𝓘(ℝ,E)) p q < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hr0]
    exact hr
  obtain ⟨γ,h0,h1,hγ,hL⟩ := exists_lt_of_riemannianEDist_lt hlt
  let P : FinitePieces (E:=E) γ 0 1 := .cons zero_lt_one hγ (.nil 1)
  refine ⟨finiteLength (E:=E) P, ⟨γ,0,1,P,h0,h1,rfl⟩, ?_⟩
  rw [← finiteLength_extended (E:=E) P, ENNReal.ofReal_lt_ofReal_iff hr0] at hL
  exact hL

theorem lengthSet_nonempty (p q : M) : (lengthSet (E:=E) p q).Nonempty := by
  obtain ⟨L,hL,_⟩ := exists_finiteLength_lt (E:=E) p q ((riemannianEDist (𝓘(ℝ,E)) p q).toReal+1) (by linarith)
  exact ⟨L,hL⟩

/-- Math Workspace anchor: h-76b106fe9258c362
The infimum in the source, over all finite piecewise C¹ paths, equals the
real-valued standard Riemannian extended distance. -/
theorem piecewise_inf_eq (p q : M) :
    sInf (lengthSet (E:=E) p q) = (riemannianEDist (𝓘(ℝ,E)) p q).toReal := by
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨L,hL,hlt⟩ := exists_finiteLength_lt (E:=E) p q r hr
    exact (csInf_le (lengthSet_bddBelow (E:=E) p q) hL).trans_lt hlt
  · apply le_csInf (lengthSet_nonempty (E:=E) p q)
    rintro L ⟨γ,a,b,P,hp,hq,rfl⟩
    have H := edist_le_finiteLength (E:=E) P
    rw [hp,hq] at H
    simpa [ENNReal.toReal_ofReal (finiteLength_nonneg (E:=E) P)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top H

/-- Math Workspace anchor: h-76b106fe9258c362
The finite metric on the original manifold, not on a substitute space. -/
abbrev riemannianMetricSpace : MetricSpace M :=
  letI : EMetricSpace M := nativeEMetric (E:=E)
  EMetricSpace.toMetricSpace (fun p q => riemannianEDist_finite (E:=E) p q)

/-- Math Workspace anchor: h-76b106fe9258c362 -/
theorem actual_distance (p q : M) :
    @dist M (riemannianMetricSpace (E:=E) (M:=M)).toDist p q = sInf (lengthSet (E:=E) p q) :=
  (piecewise_inf_eq (E:=E) p q).symm

/-- Math Workspace anchor: h-76b106fe9258c362
The metric topology is the original manifold topology. -/
theorem same_topology :
    (riemannianMetricSpace (E:=E) (M:=M)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace M) := rfl

end
end MathLibrary.DifferentialGeometry.RiemannianDistance
