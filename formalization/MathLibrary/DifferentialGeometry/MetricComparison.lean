import MathLibrary.DifferentialGeometry.RiemannianDistance
import MathLibrary.DifferentialGeometry.WarpedCylinderDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace MathLibrary.DifferentialGeometry.MetricComparison
open Set Filter MeasureTheory Manifold Bundle
open scoped Manifold Bundle ContDiff ENNReal Topology
open MathLibrary.DifferentialGeometry.RiemannianDistance
noncomputable section

section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) 1 M]

/-- Genuine positive fiber metrics on the common tangent bundle. Smooth
Riemannian metrics are included by forgetting smoothness to continuity. -/
abbrev MetricData (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) 1 M] :=
  ContinuousRiemannianMetric E (fun x : M => TangentSpace (𝓘(ℝ,E)) x)

abbrev bundleOf (g : MetricData E M) : RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ,E)) x) :=
  ⟨g.toRiemannianMetric⟩

instance continuousBundleOf (g : MetricData E M) :
    letI := bundleOf g
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace (𝓘(ℝ,E)) x) := by
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ,E)) x) := bundleOf g
  exact ⟨⟨g.inner,g.continuous,fun _ _ _ => rfl⟩⟩

def speedOf (g : MetricData E M) (γ : ℝ → M) (a b t : ℝ) : ℝ :=
  @closedSpeed E M _ _ _ _ (bundleOf g) γ a b t

def lengthOf (g : MetricData E M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  @closedLength E M _ _ _ _ (bundleOf g) γ a b

def finiteOf (g : MetricData E M) {γ : ℝ → M} {a b : ℝ} (P : FinitePieces (E:=E) γ a b) : ℝ :=
  @finiteLength E M _ _ _ _ (bundleOf g) γ a b P

def lengthsOf (g : MetricData E M) (p q : M) : Set ℝ :=
  @lengthSet E M _ _ _ _ (bundleOf g) p q

theorem inner_nonneg (g : MetricData E M) (p : M) (v : TangentSpace (𝓘(ℝ,E)) p) :
    0 ≤ g.inner p v v := by
  rcases eq_or_ne v 0 with rfl|h
  · simp
  · exact (g.pos p v h).le

theorem speed_read (g : MetricData E M) (γ : ℝ → M) (a b t : ℝ) :
    speedOf g γ a b t = Real.sqrt (g.inner (γ t)
      (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,E)) γ (Icc a b) t 1)
      (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,E)) γ (Icc a b) t 1)) :=
  @speed_is_metric_sqrt E M _ _ _ _ (bundleOf g) γ a b t

/-- Comparison is on every actual tangent vector of the common manifold. -/
def Dominates (g h : MetricData E M) (c : ℝ) : Prop :=
  ∀ (p : M) (v : TangentSpace (𝓘(ℝ,E)) p), c*g.inner p v v ≤ h.inner p v v

theorem speed_lower (g h : MetricData E M) {c : ℝ} (hc : 0 < c) (H : Dominates g h c)
    (γ : ℝ → M) (a b t : ℝ) :
    Real.sqrt c * speedOf g γ a b t ≤ speedOf h γ a b t := by
  rw [speed_read,speed_read,← Real.sqrt_mul hc.le]
  exact Real.sqrt_le_sqrt (H (γ t) (mfderivWithin 𝓘(ℝ) (𝓘(ℝ,E)) γ (Icc a b) t 1))


theorem speedOf_continuous (g : MetricData E M) {γ : ℝ → M} {a b : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)) 1 γ (Icc a b)) :
    ContinuousOn (speedOf g γ a b) (Icc a b) :=
  @speed_continuous E M _ _ _ _ _ (bundleOf g) (continuousBundleOf g) γ a b hab hγ

theorem closed_length_lower (g h : MetricData E M) {c : ℝ} (hc : 0<c) (H : Dominates g h c)
    {γ : ℝ → M} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)) 1 γ (Icc a b)) :
    Real.sqrt c * lengthOf g γ a b ≤ lengthOf h γ a b := by
  change Real.sqrt c * (∫ t in Icc a b, speedOf g γ a b t) ≤ ∫ t in Icc a b, speedOf h γ a b t
  rw [← integral_const_mul]
  exact setIntegral_mono_on
    (((speedOf_continuous g hab hγ).integrableOn_compact isCompact_Icc).const_mul _)
    ((speedOf_continuous h hab hγ).integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun t _ => speed_lower g h hc H γ a b t)

theorem finite_length_lower (g h : MetricData E M) {c : ℝ} (hc : 0<c) (H : Dominates g h c)
    {γ : ℝ → M} {a b : ℝ} (P : FinitePieces (E:=E) γ a b) :
    Real.sqrt c * finiteOf g P ≤ finiteOf h P := by
  induction P with
  | nil => simp [finiteOf,finiteLength]
  | @cons a b d hab hγ tail ih =>
      change Real.sqrt c * (lengthOf g γ a b + finiteOf g tail) ≤ lengthOf h γ a b + finiteOf h tail
      rw [mul_add]
      exact add_le_add (closed_length_lower g h hc H hab hγ) ih

variable [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]

abbrev metricOf (g : MetricData E M) : MetricSpace M :=
  @riemannianMetricSpace E M _ _ _ _ _ (bundleOf g) (continuousBundleOf g) _ _ _

def distanceOf (g : MetricData E M) (p q : M) : ℝ := @dist M (metricOf g).toDist p q

theorem distanceOf_lengthInf (g : MetricData E M) (p q : M) :
    distanceOf g p q = sInf (lengthsOf g p q) :=
  @actual_distance E M _ _ _ _ _ (bundleOf g) (continuousBundleOf g) _ _ _ p q

theorem metricOf_topology (g : MetricData E M) :
    (metricOf g).toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) := rfl

/-- Math Workspace anchor: h-5b72407b5eef5025 -/
theorem distance_lower (g h : MetricData E M) {c : ℝ} (hc : 0<c) (H : Dominates g h c)
    (p q : M) : Real.sqrt c * distanceOf g p q ≤ distanceOf h p q := by
  rw [distanceOf_lengthInf,distanceOf_lengthInf]
  have hnon : (lengthsOf h p q).Nonempty :=
    @lengthSet_nonempty E M _ _ _ _ _ (bundleOf h) (continuousBundleOf h) _ _ _ p q
  have gbdd : BddBelow (lengthsOf g p q) :=
    @lengthSet_bddBelow E M _ _ _ _ (bundleOf g) p q
  apply le_csInf hnon
  rintro L ⟨γ,a,b,P,hp,hq,rfl⟩
  have hg : finiteOf g P ∈ lengthsOf g p q := ⟨γ,a,b,P,hp,hq,rfl⟩
  exact (mul_le_mul_of_nonneg_left (csInf_le gbdd hg) (Real.sqrt_nonneg c)).trans
    (finite_length_lower g h hc H P)

/-- The two metrics induce exactly the same manifold topology, so one-sided
control suffices for complete-space inheritance. -/
theorem complete_of_dominates (g h : MetricData E M) {c : ℝ} (hc : 0<c) (H : Dominates g h c)
    (hg : @CompleteSpace M (metricOf g).toUniformSpace) :
    @CompleteSpace M (metricOf h).toUniformSpace := by
  letI : MetricSpace M := metricOf h
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hCG : @CauchySeq M ℕ (metricOf g).toUniformSpace _ u := by
    apply (@Metric.cauchySeq_iff M ℕ (metricOf g).toPseudoMetricSpace _ _ u).2
    intro ε he
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt c*ε) (mul_pos hs he)
    refine ⟨N,?_⟩
    intro m hm n hn
    have bound := (distance_lower g h hc H (u m) (u n)).trans_lt (hN m hm n hn)
    exact lt_of_mul_lt_mul_left bound hs.le
  obtain ⟨a,ha⟩ := @cauchySeq_tendsto_of_complete M ℕ (metricOf g).toUniformSpace _ hg u hCG
  refine ⟨a,?_⟩
  change Tendsto u atTop (@nhds M (metricOf g).toUniformSpace.toTopologicalSpace a) at ha
  change Tendsto u atTop (@nhds M (metricOf h).toUniformSpace.toTopologicalSpace a)
  rw [metricOf_topology] at ha ⊢
  exact ha

/-- Math Workspace anchor: h-5b72407b5eef5025
 The statement in the source, for two actual smooth Riemannian metrics. -/
theorem smooth_complete_of_dominates
    (g h : ContMDiffRiemannianMetric (𝓘(ℝ,E)) ∞ E (fun x : M => TangentSpace (𝓘(ℝ,E)) x))
    {c : ℝ} (hc : 0<c)
    (H : ∀ (p : M) (v : TangentSpace (𝓘(ℝ,E)) p), c*g.inner p v v ≤ h.inner p v v)
    (hg : @CompleteSpace M (metricOf g.toContinuousRiemannianMetric).toUniformSpace) :
    @CompleteSpace M (metricOf h.toContinuousRiemannianMetric).toUniformSpace :=
  complete_of_dominates g.toContinuousRiemannianMetric h.toContinuousRiemannianMetric hc H hg

end General


section Counterexample
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (integral_derivWithin_closed)

def realCoeff (x : ℝ) : ℝ := (1+x^2)⁻¹ ^ 2

theorem realCoeff_pos (x : ℝ) : 0 < realCoeff x := by
  have h : 0 < 1+x^2 := by positivity
  exact sq_pos_of_pos (inv_pos.mpr h)

theorem realCoeff_le_one (x : ℝ) : realCoeff x ≤ 1 := by
  have h : (0:ℝ)<1+x^2 := by positivity
  have H : (1+x^2)⁻¹ ≤ 1 := (inv_le_one₀ h).mpr (by nlinarith [sq_nonneg x])
  have H' : 0 ≤ (1+x^2)⁻¹ := (inv_pos.mpr h).le
  change (1+x^2)⁻¹ ^ 2 ≤ 1
  nlinarith

/-- Real component of the genuine tangent vector in the standard chart. -/
def realVec {x : ℝ} (v : TangentSpace 𝓘(ℝ) x) : ℝ := v

set_option synthInstance.maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The proposed counterexample is a genuine smooth Riemannian metric,
not a separately postulated function on distances. -/
def arctanSmoothMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ) x) where
  inner x := realCoeff x • (ContinuousLinearMap.mul ℝ ℝ)
  symm x v w := by
    change realCoeff x*((realVec v)*(realVec w)) = realCoeff x*((realVec w)*(realVec v))
    rw [mul_comm (realVec v) (realVec w)]
  pos x v hv := by
    change 0 < realCoeff x * ((realVec v)*(realVec v))
    exact mul_pos (realCoeff_pos x) (mul_self_pos.mpr (show (realVec v)≠0 from hv))
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : ℝ | realCoeff x*(v*v)<1}
    apply Bornology.IsVonNBounded.subset _ (NormedSpace.isVonNBounded_ball ℝ ℝ (1+x^2))
    intro v hv
    change realCoeff x*(v*v)<1 at hv
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    have hp : 0<1+x^2 := by positivity
    have H : v*v < (1+x^2)^2 := by
      unfold realCoeff at hv
      rw [inv_pow,inv_mul_eq_div] at hv
      simpa only [one_mul] using (div_lt_iff₀ (sq_pos_of_pos hp)).mp hv
    by_contra! hh
    have := (sq_le_sq₀ hp.le (abs_nonneg v)).mpr hh
    rw [sq_abs] at this
    nlinarith
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hC : ContDiff ℝ ∞ realCoeff := by
      unfold realCoeff
      exact ((contDiff_const.add (contDiff_id.pow 2)).inv (fun y => by positivity)).pow 2
    letI : NormedAddCommGroup (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
    letI : IsBoundedSMul ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := NormedSpace.toIsBoundedSMul
    have H : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ∞
        (fun t : ℝ => realCoeff t • ContinuousLinearMap.mul ℝ ℝ) x :=
      ((hC.smul (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => ContinuousLinearMap.mul ℝ ℝ))).contMDiff).contMDiffAt
    convert H using 1
    funext t
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,Trivialization.linearMapAt_apply,TangentSpace]

def arctanMetric : MetricData ℝ ℝ := arctanSmoothMetric.toContinuousRiemannianMetric

def euclidMetric : MetricData ℝ ℝ := (riemannianMetricVectorSpace ℝ).toContinuousRiemannianMetric

theorem arctan_inner (x : ℝ) (v w : TangentSpace 𝓘(ℝ) x) :
    arctanMetric.inner x v w = realCoeff x * ((realVec v)*(realVec w)) := rfl

theorem euclid_inner (x : ℝ) (v w : TangentSpace 𝓘(ℝ) x) :
    euclidMetric.inner x v w = (realVec v)*(realVec w) := by
  change inner ℝ (realVec v) (realVec w) = (realVec v)*(realVec w)
  change (realVec w)*(realVec v) = (realVec v)*(realVec w)
  exact mul_comm _ _

theorem arctan_at_most_euclid : Dominates arctanMetric euclidMetric 1 := by
  intro x v
  rw [arctan_inner,euclid_inner,one_mul]
  exact (mul_le_mul_of_nonneg_right (realCoeff_le_one x) (mul_self_nonneg (realVec v))).trans_eq (one_mul _)

set_option backward.isDefEq.respectTransparency false in
theorem euclid_distance (p q : ℝ) : distanceOf euclidMetric p q = dist p q := by
  have H := @IsRiemannianManifold.out ℝ _ _ ℝ _ 𝓘(ℝ) ℝ _ _ _ _ (instIsRiemannianManifoldModelWithCornersSelfReal (F:=ℝ)) p q
  have HH := congrArg ENNReal.toReal H
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at HH
  exact HH.symm

theorem euclid_complete : @CompleteSpace ℝ (metricOf euclidMetric).toUniformSpace := by
  apply @Metric.complete_of_cauchySeq_tendsto ℝ (metricOf euclidMetric).toPseudoMetricSpace
  intro u hu
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := (@Metric.cauchySeq_iff ℝ ℕ (metricOf euclidMetric).toPseudoMetricSpace _ _ u).mp hu ε he
    refine ⟨N,fun m hm n hn => ?_⟩
    exact (euclid_distance (u m) (u n)) ▸ hN m hm n hn
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x,?_⟩
  change Tendsto u atTop (@nhds ℝ (metricOf euclidMetric).toUniformSpace.toTopologicalSpace x)
  rw [metricOf_topology]
  exact hx

theorem arctan_pullback (x : ℝ) (v w : TangentSpace 𝓘(ℝ) x) :
    arctanMetric.inner x v w =
      realVec (mfderiv 𝓘(ℝ) 𝓘(ℝ) Real.arctan x v) * realVec (mfderiv 𝓘(ℝ) 𝓘(ℝ) Real.arctan x w) := by
  rw [arctan_inner,mfderiv_eq_fderiv]
  rw [(Real.hasDerivAt_arctan x).hasFDerivAt.fderiv]
  change realCoeff x*((realVec v)*(realVec w)) = (realVec v)*(1/(1+x^2))*((realVec w)*(1/(1+x^2)))
  unfold realCoeff
  rw [one_div]
  ring

theorem arctan_speed (γ : ℝ → ℝ) {a b t : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    speedOf arctanMetric γ a b t = |derivWithin (Real.arctan ∘ γ) (Icc a b) t| := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have H := mfderiv_comp_mfderivWithin t
    ((Real.contDiff_arctan (n:=1)).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [mfderivWithin_eq_fderivWithin] at H
  have H' := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) H
  dsimp only at H'
  rw [fderivWithin_derivWithin] at H'
  change _ = mfderiv 𝓘(ℝ) 𝓘(ℝ) Real.arctan (γ t)
    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) γ (Icc a b) t 1) at H'
  rw [speed_read,arctan_pullback]
  change _ = realVec (mfderiv 𝓘(ℝ) 𝓘(ℝ) Real.arctan (γ t)
    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) γ (Icc a b) t 1)) at H'
  rw [← H',← sq,Real.sqrt_sq_eq_abs]

theorem arctan_length_lower {γ : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ (Icc a b)) :
    |Real.arctan (γ b)-Real.arctan (γ a)| ≤ lengthOf arctanMetric γ a b := by
  have HS := (Real.contDiff_arctan (n:=1)).comp_contDiffOn hγ.contDiffOn
  have H := integral_derivWithin_closed hab HS
  change |(Real.arctan ∘ γ) b-(Real.arctan ∘ γ) a| ≤ ∫ t in Icc a b, speedOf arctanMetric γ a b t
  rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => arctan_speed γ hab hγ ht),← H,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem arctan_finite_lower {γ : ℝ → ℝ} {a b : ℝ} (P : FinitePieces (E:=ℝ) γ a b) :
    |Real.arctan (γ b)-Real.arctan (γ a)| ≤ finiteOf arctanMetric P := by
  induction P with
  | nil => simp [finiteOf,finiteLength]
  | @cons a b d hab hγ tail ih =>
      change _ ≤ lengthOf arctanMetric γ a b + finiteOf arctanMetric tail
      calc
        _ = |(Real.arctan (γ b)-Real.arctan (γ a))+(Real.arctan (γ d)-Real.arctan (γ b))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (arctan_length_lower hab hγ) ih)

def arctanLerp (p q u : ℝ) : ℝ := Real.arctan p+u*(Real.arctan q-Real.arctan p)

theorem arctanLerp_mem (p q : ℝ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    arctanLerp p q u ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have H := (convex_Ioo (𝕜:=ℝ) (-(Real.pi/2)) (Real.pi/2))
      (Real.arctan_mem_Ioo p) (Real.arctan_mem_Ioo q)
      (sub_nonneg.mpr hu.2) hu.1 (show 1-u+u=1 by ring)
  convert H using 1
  simp [arctanLerp,smul_eq_mul]
  ring

def arctanSegment (p q u : ℝ) : ℝ := Real.tan (arctanLerp p q u)

theorem arctanSegment_read (p q : ℝ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    Real.arctan (arctanSegment p q u)=arctanLerp p q u :=
  Real.arctan_tan (arctanLerp_mem p q hu).1 (arctanLerp_mem p q hu).2

theorem arctanSegment_smooth (p q : ℝ) :
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 (arctanSegment p q) (Icc (0:ℝ) 1) := by
  rw [contMDiffOn_iff_contDiffOn]
  have H : ContDiff ℝ 1 (arctanLerp p q) := contDiff_const.add (contDiff_id.mul contDiff_const)
  intro u hu
  exact ((Real.contDiffAt_tan).mpr (Real.cos_pos_of_mem_Ioo (arctanLerp_mem p q hu)).ne').comp_contDiffWithinAt u H.contDiffAt.contDiffWithinAt

theorem arctanSegment_endpoints (p q : ℝ) :
    arctanSegment p q 0=p ∧ arctanSegment p q 1=q := by
  constructor
  · simp [arctanSegment,arctanLerp]
  · have H : arctanLerp p q 1=Real.arctan q := by simp [arctanLerp]
    simp [arctanSegment,H]

theorem arctanSegment_length (p q : ℝ) :
    lengthOf arctanMetric (arctanSegment p q) 0 1 = |Real.arctan q-Real.arctan p| := by
  have H : EqOn (Real.arctan ∘ arctanSegment p q) (arctanLerp p q) (Icc (0:ℝ) 1) :=
    fun _ hu => arctanSegment_read p q hu
  have Hd (u : ℝ) : HasDerivAt (arctanLerp p q) (Real.arctan q-Real.arctan p) u := by
    simpa [arctanLerp] using (hasDerivAt_const u (Real.arctan p)).add
      ((hasDerivAt_id' u).mul_const (Real.arctan q-Real.arctan p))
  have HH : EqOn (speedOf arctanMetric (arctanSegment p q) 0 1)
      (fun _ => |Real.arctan q-Real.arctan p|) (Icc (0:ℝ) 1) := by
    intro u hu
    rw [arctan_speed _ zero_lt_one (arctanSegment_smooth p q) hu,
      derivWithin_congr H (H hu),(Hd u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
  change (∫ t in Icc (0:ℝ) 1, speedOf arctanMetric (arctanSegment p q) 0 1 t) = _
  rw [setIntegral_congr_fun measurableSet_Icc HH,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp

/-- Math Workspace anchor: h-5b72407b5eef5025 -/
theorem arctan_distance (p q : ℝ) :
    distanceOf arctanMetric p q = |Real.arctan q-Real.arctan p| := by
  rw [distanceOf_lengthInf]
  have hm : |Real.arctan q-Real.arctan p| ∈ lengthsOf arctanMetric p q := by
    let P : FinitePieces (E:=ℝ) (arctanSegment p q) 0 1 := .cons zero_lt_one (arctanSegment_smooth p q) (.nil 1)
    refine ⟨arctanSegment p q,0,1,P,(arctanSegment_endpoints p q).1,(arctanSegment_endpoints p q).2,?_⟩
    change lengthOf arctanMetric (arctanSegment p q) 0 1 + 0 = _
    rw [add_zero,arctanSegment_length]
  have HL : ∀ L∈lengthsOf arctanMetric p q, |Real.arctan q-Real.arctan p|≤L := by
    rintro L ⟨γ,a,b,P,hp,hq,rfl⟩
    simpa [hp,hq] using arctan_finite_lower P
  exact le_antisymm (csInf_le ⟨_,HL⟩ hm) (le_csInf ⟨_,hm⟩ HL)

theorem arctan_isometry :
    @Isometry ℝ ℝ (metricOf arctanMetric).toPseudoMetricSpace.toPseudoEMetricSpace inferInstance Real.arctan :=
  @Isometry.of_dist_eq ℝ ℝ (metricOf arctanMetric).toPseudoMetricSpace inferInstance Real.arctan
    (fun p q => by rw [Real.dist_eq,abs_sub_comm,← arctan_distance]; rfl)

theorem arctan_nats_cauchy :
    @CauchySeq ℝ ℕ (metricOf arctanMetric).toUniformSpace _ (fun n => (n:ℝ)) := by
  apply (@Metric.cauchySeq_iff ℝ ℕ (metricOf arctanMetric).toPseudoMetricSpace _ _ _).2
  have H : Tendsto (fun n : ℕ => Real.arctan n) atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp tendsto_natCast_atTop_atTop
  have HC := H.cauchySeq
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp HC ε he
  refine ⟨N,fun m hm n hn => ?_⟩
  change distanceOf arctanMetric m n < ε
  rw [arctan_distance,abs_sub_comm,← Real.dist_eq]
  exact hN m hm n hn

theorem arctan_nats_no_limit (x : ℝ) :
    ¬ Tendsto (fun n : ℕ => (n:ℝ)) atTop (@nhds ℝ (metricOf arctanMetric).toUniformSpace.toTopologicalSpace x) := by
  intro H
  have HC : Tendsto (fun n : ℕ => Real.arctan n) atTop (𝓝 (Real.arctan x)) :=
    (@Isometry.continuous ℝ ℝ (metricOf arctanMetric).toPseudoMetricSpace.toPseudoEMetricSpace inferInstance _ arctan_isometry).continuousAt.tendsto.comp H
  have HD : Tendsto (fun n : ℕ => Real.arctan n) atTop (𝓝 (Real.pi/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp tendsto_natCast_atTop_atTop
  exact (Real.arctan_lt_pi_div_two x).ne (tendsto_nhds_unique HC HD)

/-- Math Workspace anchor: h-5b72407b5eef5025 -/
theorem arctan_incomplete : ¬ @CompleteSpace ℝ (metricOf arctanMetric).toUniformSpace := by
  intro h
  obtain ⟨x,hx⟩ := @cauchySeq_tendsto_of_complete ℝ ℕ (metricOf arctanMetric).toUniformSpace _ h _ arctan_nats_cauchy
  exact arctan_nats_no_limit x hx

end Counterexample
end
end MathLibrary.DifferentialGeometry.MetricComparison
