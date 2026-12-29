import MathLibrary.DifferentialGeometry.MetricComparison
import MathLibrary.DifferentialGeometry.PowerRayCompleteness
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.DifferentialGeometry.ClosedSubmanifold
open Set Filter MeasureTheory Manifold Bundle Topology
open scoped Manifold Bundle ContDiff ENNReal Topology
open MathLibrary.DifferentialGeometry.RiemannianDistance
open MathLibrary.DifferentialGeometry.MetricComparison
noncomputable section

section General
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) 1 M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold (𝓘(ℝ,F)) 1 N]

/-- Exactly the induced metric relation on actual tangent spaces, through
the genuine derivative of the embedding. Both metrics are given on their
own tangent bundle. -/
def IsInducedMetric (g : MetricData E M) (h : MetricData F N) (e : N → M) : Prop :=
  ∀ (p : N) (v w : TangentSpace (𝓘(ℝ,F)) p),
    h.inner p v w =
      g.inner (e p) (mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,E)) e p v)
        (mfderiv (𝓘(ℝ,F)) (𝓘(ℝ,E)) e p w)

theorem induced_speed (g : MetricData E M) (h : MetricData F N) (e : N → M)
    (he : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,E)) 1 e) (H : IsInducedMetric g h e)
    {γ : ℝ → N} {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,F)) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    speedOf g (e ∘ γ) a b t = speedOf h γ a b t := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have Hc := mfderiv_comp_mfderivWithin t (he.contMDiffAt.mdifferentiableAt one_ne_zero)
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [speed_read,speed_read,Hc]
  exact congrArg Real.sqrt (H _ _ _).symm

theorem induced_closed_length (g : MetricData E M) (h : MetricData F N) (e : N → M)
    (he : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,E)) 1 e) (H : IsInducedMetric g h e)
    {γ : ℝ → N} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,F)) 1 γ (Icc a b)) :
    lengthOf g (e ∘ γ) a b = lengthOf h γ a b := by
  change (∫ t in Icc a b, speedOf g (e ∘ γ) a b t) = ∫ t in Icc a b, speedOf h γ a b t
  exact setIntegral_congr_fun measurableSet_Icc (fun t ht => induced_speed g h e he H hab hγ ht)

/-- Every actual finite-piece C¹ intrinsic path has an ambient path with
exactly the same pieces, no smoothness across a join needed. -/
def mapPieces (e : N → M) (he : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,E)) 1 e)
    {γ : ℝ → N} {a b : ℝ} : FinitePieces (E:=F) γ a b → FinitePieces (E:=E) (e ∘ γ) a b
  | .nil a => .nil a
  | .cons hab smooth tail => .cons hab (he.comp_contMDiffOn smooth) (mapPieces e he tail)

theorem induced_finite_length (g : MetricData E M) (h : MetricData F N) (e : N → M)
    (he : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,E)) 1 e) (H : IsInducedMetric g h e)
    {γ : ℝ → N} {a b : ℝ} (P : FinitePieces (E:=F) γ a b) :
    finiteOf g (mapPieces e he P) = finiteOf h P := by
  induction P with
  | nil => rfl
  | @cons a b d hab smooth tail ih =>
      change lengthOf g (e ∘ γ) a b + finiteOf g (mapPieces e he tail) =
        lengthOf h γ a b + finiteOf h tail
      rw [induced_closed_length g h e he H hab smooth,ih]

variable [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
  [FiniteDimensional ℝ F] [T2Space N] [PreconnectedSpace N]

/-- Math Workspace anchor: h-4fca226d81e9cdbc
 Ambient paths include images of all intrinsic paths, and are allowed
to leave the embedded submanifold. Only the one-sided inequality follows. -/
theorem ambient_distance_le (g : MetricData E M) (h : MetricData F N) (e : N → M)
    (he : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,E)) 1 e) (H : IsInducedMetric g h e)
    (p q : N) : distanceOf g (e p) (e q) ≤ distanceOf h p q := by
  rw [distanceOf_lengthInf,distanceOf_lengthInf]
  have hnon : (lengthsOf h p q).Nonempty :=
    @lengthSet_nonempty F N _ _ _ _ _ (bundleOf h) (continuousBundleOf h) _ _ _ p q
  have gbd : BddBelow (lengthsOf g (e p) (e q)) :=
    @lengthSet_bddBelow E M _ _ _ _ (bundleOf g) (e p) (e q)
  apply le_csInf hnon
  rintro L ⟨γ,a,b,P,hp,hq,rfl⟩
  have hpq : finiteOf h P ∈ lengthsOf g (e p) (e q) :=
    ⟨e ∘ γ,a,b,mapPieces e he P,by simp [hp],by simp [hq],induced_finite_length g h e he H P⟩
  exact csInf_le gbd hpq

/-- The actual intrinsic metric on a closed embedded submanifold with
the induced metric is complete whenever the actual ambient one is complete. -/
theorem closed_submanifold_complete (g : MetricData E M) (h : MetricData F N) (e : N → M)
    (hes : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,E)) 1 e) (he : IsEmbedding e)
    (hc : IsClosed (range e)) (H : IsInducedMetric g h e)
    (hg : @CompleteSpace M (metricOf g).toUniformSpace) :
    @CompleteSpace N (metricOf h).toUniformSpace := by
  apply @Metric.complete_of_cauchySeq_tendsto N (metricOf h).toPseudoMetricSpace
  intro u hu
  have hC : @CauchySeq M ℕ (metricOf g).toUniformSpace _ (e ∘ u) := by
    apply (@Metric.cauchySeq_iff M ℕ (metricOf g).toPseudoMetricSpace _ _ _).2
    intro ε hε
    obtain ⟨k,hk⟩ := (@Metric.cauchySeq_iff N ℕ (metricOf h).toPseudoMetricSpace _ _ _).mp hu ε hε
    exact ⟨k,fun i hi j hj => (ambient_distance_le g h e hes H (u i) (u j)).trans_lt (hk i hi j hj)⟩
  obtain ⟨x,hx⟩ := @cauchySeq_tendsto_of_complete M ℕ (metricOf g).toUniformSpace _ hg _ hC
  change Tendsto (e ∘ u) atTop (@nhds M (metricOf g).toUniformSpace.toTopologicalSpace x) at hx
  rw [metricOf_topology] at hx
  have hm : x ∈ range e := hc.mem_of_tendsto hx (Eventually.of_forall (fun n => mem_range_self (u n)))
  obtain ⟨p,rfl⟩ := hm
  refine ⟨p,?_⟩
  change Tendsto u atTop (@nhds N (metricOf h).toUniformSpace.toTopologicalSpace p)
  rw [metricOf_topology]
  exact he.tendsto_nhds_iff.mpr hx

/-- Math Workspace anchor: h-4fca226d81e9cdbc
 Source specialization: smooth Riemannian metrics and smooth embedding
of the actual finite-dimensional boundaryless manifolds. -/
theorem smooth_closed_submanifold_complete
    (g : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E (fun x : M => TangentSpace (𝓘(ℝ,E)) x))
    (h : ContMDiffRiemannianMetric (𝓘(ℝ,F)) ∞ F (fun x : N => TangentSpace (𝓘(ℝ,F)) x))
    (e : N → M) (hes : ContMDiff (𝓘(ℝ,F)) (𝓘(ℝ,E)) ∞ e)
    (he : IsEmbedding e) (hc : IsClosed (range e))
    (H : IsInducedMetric g.toContinuousRiemannianMetric h.toContinuousRiemannianMetric e)
    (hg : @CompleteSpace M (metricOf g.toContinuousRiemannianMetric).toUniformSpace) :
    @CompleteSpace N (metricOf h.toContinuousRiemannianMetric).toUniformSpace :=
  closed_submanifold_complete _ _ e (hes.of_le (by simp)) he hc H hg

end General

section Counterexample
open MathLibrary.DifferentialGeometry.PowerRayCompleteness
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (positiveRay)
open ChartedSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

instance ray_preconnected : PreconnectedSpace Pos := by
  change PreconnectedSpace (Ioi (0:ℝ))
  exact isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi

/-- The usual straight x-axis, as a genuine linear isometry in ℝ². -/
def axisLI : ℝ →ₗᵢ[ℝ] Plane where
  toLinearMap := {
    toFun := EuclideanSpace.single 0
    map_add' := by
      intro a b
      ext i
      by_cases h : i=0 <;> simp [h]
    map_smul' := by
      intro c a
      ext i
      by_cases h : i=0 <;> simp [h] }
  norm_map' := PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) 0

def positiveAxis (p : Pos) : Plane := axisLI p.val

theorem axis_embedding : IsEmbedding positiveAxis :=
  axisLI.isometry.isEmbedding.comp IsEmbedding.subtypeVal

theorem axis_smooth : ContMDiff 𝓘(ℝ) (𝓘(ℝ,Plane)) ∞ positiveAxis :=
  axisLI.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_subtype_val

theorem axis_coordinates (p : Pos) :
    positiveAxis p 0=p.val ∧ positiveAxis p 1=0 := by
  change (EuclideanSpace.single 0 p.val) 0=p.val ∧ (EuclideanSpace.single 0 p.val) 1=0
  simp

theorem ray_chart_source (p q : Pos) : q ∈ (chartAt ℝ p).source := by
  rw [TopologicalSpace.Opens.chartAt_eq,chartAt_self_eq,OpenPartialHomeomorph.subtypeRestr_def,
    OpenPartialHomeomorph.trans_refl,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
  exact mem_univ _

theorem ray_coord_change (p q : Pos) :
    (tangentBundleCore 𝓘(ℝ) Pos).coordChange (achart ℝ p) (achart ℝ q) p =
      (1 : ℝ →L[ℝ] ℝ) := by
  simp only [tangentBundleCore_coordChange_achart]
  have H : (extChartAt 𝓘(ℝ) q ∘ (extChartAt 𝓘(ℝ) p).symm) =ᶠ[𝓝 p.val] id := by
    filter_upwards [isOpen_Ioi.mem_nhds (show p.val ∈ Ioi (0:ℝ) from p.property)] with x hx
    change ((chartAt ℝ p).symm x).val=x
    exact positive_chart_inv_read p hx
  change fderivWithin ℝ _ (range 𝓘(ℝ)) p.val = _
  rw [ModelWithCorners.range_eq_univ,fderivWithin_univ,H.fderiv_eq,fderiv_id]
  rfl

theorem ray_linearMapAt (p q : Pos) :
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p).continuousLinearMapAt ℝ q =
      (1 : ℝ →L[ℝ] ℝ) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (ray_chart_source p q)]
  exact ray_coord_change q p

theorem ray_symmL (p q : Pos) :
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) p).symmL ℝ q =
      (1 : ℝ →L[ℝ] ℝ) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (ray_chart_source p q)]
  simp only [tangentBundleCore_coordChange_achart]
  have H : (extChartAt 𝓘(ℝ) q ∘ (extChartAt 𝓘(ℝ) p).symm) =ᶠ[𝓝 q.val] id := by
    filter_upwards [isOpen_Ioi.mem_nhds (show q.val ∈ Ioi (0:ℝ) from q.property)] with x hx
    change ((chartAt ℝ p).symm x).val=x
    exact positive_chart_inv_read p hx
  change fderivWithin ℝ _ (range 𝓘(ℝ)) q.val = _
  rw [ModelWithCorners.range_eq_univ,fderivWithin_univ,H.fderiv_eq,fderiv_id]
  rfl

theorem val_derivative (p : Pos) (v : TangentSpace 𝓘(ℝ) p) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : Pos → ℝ) p v = tangentReal v := by
  unfold mfderiv
  rw [if_pos (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n:=1) one_ne_zero)]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have H : ((Subtype.val : Pos → ℝ) ∘ (extChartAt 𝓘(ℝ) p).symm) =ᶠ[𝓝 p.val] id := by
    filter_upwards [isOpen_Ioi.mem_nhds (show p.val ∈ Ioi (0:ℝ) from p.property)] with x hx
    exact positive_chart_inv_read p hx
  change fderiv ℝ ((Subtype.val : Pos → ℝ) ∘ (extChartAt 𝓘(ℝ) p).symm) p.val v = _
  have HF : fderiv ℝ ((Subtype.val : Pos → ℝ) ∘ (extChartAt 𝓘(ℝ) p).symm) p.val = fderiv ℝ id p.val := H.fderiv_eq
  rw [HF,fderiv_id]
  rfl

theorem axis_derivative (p : Pos) (v : TangentSpace 𝓘(ℝ) p) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ,Plane)) positiveAxis p v = axisLI (tangentReal v) := by
  have H := mfderiv_comp p
    (axisLI.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (n:=1) one_ne_zero)
    (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n:=1) one_ne_zero)
  change mfderiv 𝓘(ℝ) (𝓘(ℝ,Plane)) positiveAxis p = _ at H
  rw [H,mfderiv_eq_fderiv,axisLI.toContinuousLinearMap.fderiv]
  change axisLI (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : Pos → ℝ) p v) = _
  rw [val_derivative]

set_option backward.isDefEq.respectTransparency false in
/-- Constant dx² in the actual open half-axis manifold, with true chart
transitions (identity on the positive coordinate domain). -/
def raySmoothMetric : ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun p : Pos => TangentSpace 𝓘(ℝ) p) where
  inner _ := ContinuousLinearMap.mul ℝ ℝ
  symm p v w := by
    change tangentReal v*tangentReal w=tangentReal w*tangentReal v
    ring
  pos p v hv := by
    change 0<tangentReal v*tangentReal v
    exact mul_self_pos.mpr (show tangentReal v≠0 from hv)
  isVonNBounded p := by
    change Bornology.IsVonNBounded ℝ {v : ℝ | v*v<1}
    apply Bornology.IsVonNBounded.subset _ (NormedSpace.isVonNBounded_ball ℝ ℝ 1)
    intro v hv
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    change v*v<1 at hv
    by_contra! hh
    have H := (sq_le_sq₀ zero_le_one (abs_nonneg v)).mpr hh
    rw [sq_abs] at H
    nlinarith
  contMDiff := by
    intro p
    rw [contMDiffAt_section]
    convert (contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℝ)) using 1
    funext q
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,Trivialization.linearMapAt_apply,
      ray_chart_source]
    have H : ((chartAt ℝ q) ∘ (chartAt ℝ p).symm) =ᶠ[𝓝 q.val] id := by
      filter_upwards [isOpen_Ioi.mem_nhds (show q.val ∈ Ioi (0:ℝ) from q.property)] with t ht
      change ((chartAt ℝ p).symm t).val=t
      exact positive_chart_inv_read p ht
    have HF : fderiv ℝ ((chartAt ℝ q) ∘ (chartAt ℝ p).symm) q.val = fderiv ℝ id q.val := H.fderiv_eq
    change ((ContinuousLinearMap.mul ℝ ℝ)
      (fderiv ℝ ((chartAt ℝ q) ∘ (chartAt ℝ p).symm) q.val v))
      (fderiv ℝ ((chartAt ℝ q) ∘ (chartAt ℝ p).symm) q.val w) = v*w
    rw [HF,fderiv_id]
    rfl

def rayData : MetricData ℝ Pos := raySmoothMetric.toContinuousRiemannianMetric

def planeData : MetricData Plane Plane := (riemannianMetricVectorSpace Plane).toContinuousRiemannianMetric

theorem ray_inner (p : Pos) (v w : TangentSpace 𝓘(ℝ) p) :
    rayData.inner p v w = powerInner 0 p v w := by
  change tangentReal v*tangentReal w = _
  unfold powerInner
  simp

def planeVec {p : Plane} (v : TangentSpace (𝓘(ℝ,Plane)) p) : Plane := v

theorem plane_inner (p : Plane) (v w : TangentSpace (𝓘(ℝ,Plane)) p) :
    planeData.inner p v w = inner ℝ (planeVec v) (planeVec w) := rfl

/-- Math Workspace anchor: h-4fca226d81e9cdbc -/
theorem axis_induced : IsInducedMetric planeData rayData positiveAxis := by
  intro p v w
  rw [ray_inner,plane_inner,axis_derivative,axis_derivative]
  change powerInner 0 p v w = inner ℝ (axisLI (tangentReal v)) (axisLI (tangentReal w))
  rw [axisLI.inner_map_map]
  unfold powerInner
  simp
  change tangentReal v*tangentReal w=tangentReal w*tangentReal v
  exact mul_comm _ _


set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient distance is the ordinary Euclidean metric, using
Mathlib's already proven vector-space Riemannian instance. -/
theorem plane_distance (p q : Plane) : distanceOf planeData p q = dist p q := by
  have H := @IsRiemannianManifold.out Plane _ _ Plane _ 𝓘(ℝ,Plane) Plane _ _ _ _
    (instIsRiemannianManifoldModelWithCornersSelfReal (F:=Plane)) p q
  have HH := congrArg ENNReal.toReal H
  rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at HH
  exact HH.symm

theorem plane_complete : @CompleteSpace Plane (metricOf planeData).toUniformSpace := by
  apply @Metric.complete_of_cauchySeq_tendsto Plane (metricOf planeData).toPseudoMetricSpace
  intro u hu
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := (@Metric.cauchySeq_iff Plane ℕ (metricOf planeData).toPseudoMetricSpace _ _ u).mp hu ε he
    refine ⟨N,fun m hm n hn => ?_⟩
    exact (plane_distance (u m) (u n)) ▸ hN m hm n hn
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x,?_⟩
  change Tendsto u atTop (@nhds Plane (metricOf planeData).toUniformSpace.toTopologicalSpace x)
  rw [metricOf_topology]
  exact hx

/-- The true induced constant metric agrees precisely with the α=0 ray
metric already constructed on the same actual geometric space. -/
theorem ray_piece_length {γ : ℝ → Pos} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ (Icc a b)) :
    lengthOf rayData γ a b = pieceLength 0 γ a b := by
  change (∫ t in Icc a b, speedOf rayData γ a b t) = ∫ t in Icc a b, pieceSpeed 0 γ a b t
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  rw [speed_read,ray_inner,actual_pieceSpeed 0 hab hγ ht]

theorem ray_finite_length {γ : ℝ → Pos} {a b : ℝ} (P : FinitePieces (E:=ℝ) γ a b) :
    finiteOf rayData P=powerLength 0 P := by
  induction P with
  | nil => rfl
  | @cons a b d hab smooth tail ih =>
      change lengthOf rayData γ a b+finiteOf rayData tail = pieceLength 0 γ a b+powerLength 0 tail
      rw [ray_piece_length hab smooth,ih]

theorem ray_lengths_set (p q : Pos) : lengthsOf rayData p q = lengthSetRay 0 p q := by
  ext L
  constructor
  · rintro ⟨γ,a,b,P,hp,hq,hL⟩
    exact ⟨γ,a,b,P,hp,hq,(ray_finite_length P).symm.trans hL⟩
  · rintro ⟨γ,a,b,P,hp,hq,hL⟩
    exact ⟨γ,a,b,P,hp,hq,(ray_finite_length P).trans hL⟩

theorem ray_native_distance (p q : Pos) :
    distanceOf rayData p q = |p.val-q.val| := by
  rw [distanceOf_lengthInf,ray_lengths_set]
  change rayDistance 0 p q=_
  rw [rayDistance_formula]
  have H (r : Pos) : coord 0 r = r.val-1 := by
    simp [coord,arc]
  rw [H,H,show q.val-1-(p.val-1)=q.val-p.val by ring,abs_sub_comm]

/-- The half-axis is a genuine smooth embedded manifold: the actual
derivative is injective, not only the topological embedding. -/
theorem axis_immersion (p : Pos) :
    Function.Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ,Plane)) positiveAxis p) := by
  intro v w H
  rw [axis_derivative,axis_derivative] at H
  exact axisLI.injective H

theorem axis_image :
    range positiveAxis = {z : Plane | 0<z 0 ∧ z 1=0} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    change 0 < positiveAxis p 0 ∧ positiveAxis p 1=0
    rw [(axis_coordinates p).1,(axis_coordinates p).2]
    exact ⟨p.property,rfl⟩
  · intro hz
    refine ⟨⟨z 0,hz.1⟩,?_⟩
    ext i
    fin_cases i
    · exact (axis_coordinates ⟨z 0,hz.1⟩).1
    · exact (axis_coordinates ⟨z 0,hz.1⟩).2.trans hz.2.symm

/-- The paired answer uses x_n=1/n for n≥1; n+1 is the same sequence
indexed by ℕ. -/
def raySequence (n : ℕ) : Pos := ⟨1/(n+1:ℝ),by change 0<1/(n+1:ℝ); positivity⟩

theorem ray_sequence_values :
    Tendsto (fun n => (raySequence n).val) atTop (𝓝 (0:ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem axis_sequence_limit :
    Tendsto (positiveAxis ∘ raySequence) atTop (𝓝 (0:Plane)) := by
  have H := axisLI.continuous.continuousAt.tendsto.comp ray_sequence_values
  simpa only [map_zero] using H

/-- Math Workspace anchor: h-4fca226d81e9cdbc -/
theorem axis_not_closed : ¬ IsClosed (range positiveAxis) := by
  intro H
  have hm := H.mem_of_tendsto axis_sequence_limit (Eventually.of_forall (fun n => mem_range_self (raySequence n)))
  rw [axis_image] at hm
  exact (lt_irrefl (0:ℝ)) hm.1

theorem ray_sequence_Cauchy :
    @CauchySeq Pos ℕ (metricOf rayData).toUniformSpace _ raySequence := by
  apply (@Metric.cauchySeq_iff Pos ℕ (metricOf rayData).toPseudoMetricSpace _ _ raySequence).2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ray_sequence_values.cauchySeq ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  change distanceOf rayData (raySequence m) (raySequence n) < ε
  rw [ray_native_distance,← Real.dist_eq]
  exact hN m hm n hn

theorem ray_sequence_no_limit (p : Pos) :
    ¬ Tendsto raySequence atTop (@nhds Pos (metricOf rayData).toUniformSpace.toTopologicalSpace p) := by
  intro H
  rw [metricOf_topology] at H
  have h := continuous_subtype_val.continuousAt.tendsto.comp H
  have hEq : p.val=0 := tendsto_nhds_unique h ray_sequence_values
  exact (ne_of_gt p.property) hEq

/-- Math Workspace anchor: h-4fca226d81e9cdbc -/
theorem ray_incomplete : ¬ @CompleteSpace Pos (metricOf rayData).toUniformSpace := by
  intro h
  obtain ⟨p,hp⟩ := @cauchySeq_tendsto_of_complete Pos ℕ (metricOf rayData).toUniformSpace _ h _ ray_sequence_Cauchy
  exact ray_sequence_no_limit p hp

end Counterexample
end
end MathLibrary.DifferentialGeometry.ClosedSubmanifold
