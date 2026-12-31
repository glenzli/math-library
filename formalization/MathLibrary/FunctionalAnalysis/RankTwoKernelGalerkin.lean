import MathLibrary.FunctionalAnalysis.GalerkinSpectralMatching
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Classical Set Filter Metric MeasureTheory Module End InnerProductSpace
open scoped Topology BigOperators InnerProductSpace ENNReal
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Lebesgue interval measure, with endpoint convention irrelevant to L². -/
def rankTwoUnitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
instance rankTwoUnitMeasure_finite : IsFiniteMeasure rankTwoUnitMeasure := by
  constructor
  simp [rankTwoUnitMeasure,Real.volume_Ioc]
local notation "L2I" => Lp 𝕜 2 rankTwoUnitMeasure

/-- Real-valued linear profile embedded in the actual scalar field. -/
def rankTwoProfile (t : ℝ) : ℝ := t-1/2

theorem rankTwoProfile_memLp : MemLp (fun t : ℝ => (rankTwoProfile t:𝕜)) 2 rankTwoUnitMeasure := by
  apply MemLp.of_bound (C := 1)
  · unfold rankTwoProfile; fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    rw [RCLike.norm_ofReal,abs_le]
    unfold rankTwoProfile
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

def rankTwoIndicator (s : Set ℝ) (hs : MeasurableSet s) : L2I := indicatorConstLp 2 hs (by finiteness) 1

def rankTwoOne : L2I := rankTwoIndicator (Ioc 0 1) measurableSet_Ioc

def rankTwoLinear : L2I := (rankTwoProfile_memLp (𝕜 := 𝕜)).toLp (fun t => (rankTwoProfile t:𝕜))

theorem rankTwoOne_ae : (⇑(rankTwoOne (𝕜 := 𝕜))) =ᵐ[rankTwoUnitMeasure] (fun _ => (1:𝕜)) := by
  have h := indicatorConstLp_coeFn_mem (μ := rankTwoUnitMeasure) (p := 2) (hs := (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))) (hμs := by finiteness) (c := (1:𝕜))
  filter_upwards [h,ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht hi
  exact ht hi

theorem rankTwoLinear_ae : (⇑(rankTwoLinear (𝕜 := 𝕜))) =ᵐ[rankTwoUnitMeasure] (fun t => (rankTwoProfile t:𝕜)) := (rankTwoProfile_memLp (𝕜 := 𝕜)).coeFn_toLp

theorem rankTwo_unit_inner_one : ⟪rankTwoOne (𝕜 := 𝕜),rankTwoOne⟫_𝕜=1 := by
  unfold rankTwoOne rankTwoIndicator
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  simp [rankTwoUnitMeasure,Measure.real,Measure.restrict_apply,measurableSet_Ioc,Real.volume_Ioc]

theorem rankTwo_profile_integral (a b : ℝ) (hab : a≤b) :
    ∫ t in Ioc a b, rankTwoProfile t = (b-a)*((a+b)/2-1/2) := by
  rw [← intervalIntegral.integral_of_le hab]
  unfold rankTwoProfile
  change ∫ x in a..b, id x - 1/2 = _
  rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable a b) (continuous_const.intervalIntegrable a b)]
  simp only [id_eq]
  rw [integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem rankTwo_unit_inner_cross : ⟪rankTwoOne (𝕜 := 𝕜),rankTwoLinear⟫_𝕜=0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ t, (rankTwoProfile t:𝕜) ∂rankTwoUnitMeasure := by
      apply integral_congr_ae
      filter_upwards [rankTwoOne_ae (𝕜 := 𝕜),rankTwoLinear_ae (𝕜 := 𝕜)] with t h1 h2
      rw [h1,h2,RCLike.inner_apply]; simp
    _ = 0 := by rw [integral_ofReal,rankTwoUnitMeasure,rankTwo_profile_integral 0 1 zero_le_one]; norm_num

theorem rankTwo_unit_profile_square_integral : ∫ t in Ioc (0:ℝ) 1, (rankTwoProfile t)^2 = 1/12 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have he : (fun t => (rankTwoProfile t)^2) = fun t : ℝ => t^2-t+1/4 := by funext t; unfold rankTwoProfile; ring
  rw [he]
  change ∫ x in (0:ℝ)..1, id x^2-id x+1/4 = _
  rw [intervalIntegral.integral_add ((continuous_id.pow 2 |>.sub continuous_id).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_sub ((continuous_id.pow 2).intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)]
  simp only [id_eq]
  rw [integral_pow,integral_id,intervalIntegral.integral_const]
  norm_num

theorem rankTwo_unit_inner_linear : ⟪rankTwoLinear (𝕜 := 𝕜),rankTwoLinear⟫_𝕜=(1:𝕜)/12 := by
  rw [L2.inner_def]
  calc
    _ = ∫ t, (((rankTwoProfile t)^2:ℝ):𝕜) ∂rankTwoUnitMeasure := by
      apply integral_congr_ae
      filter_upwards [rankTwoLinear_ae (𝕜 := 𝕜)] with t ht
      rw [ht,RCLike.inner_apply,RCLike.conj_ofReal,← RCLike.ofReal_mul,pow_two]
    _ = _ := by rw [integral_ofReal,rankTwoUnitMeasure,rankTwo_unit_profile_square_integral]; simp only [RCLike.ofReal_div,RCLike.ofReal_one,RCLike.ofReal_ofNat]

theorem rankTwo_unit_norms : ‖rankTwoOne (𝕜 := 𝕜)‖^2=1 ∧ ‖rankTwoLinear (𝕜 := 𝕜)‖^2=1/12 := by
  constructor
  · have h := rankTwo_unit_inner_one (𝕜 := 𝕜)
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_one] at h
    exact RCLike.ofReal_injective h
  · have h := rankTwo_unit_inner_linear (𝕜 := 𝕜)
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
    apply RCLike.ofReal_injective (K := 𝕜)
    simpa only [RCLike.ofReal_div,RCLike.ofReal_one,RCLike.ofReal_ofNat] using h

/-- The general rank-two operator and genuine eigenvalues on its actual space. -/
def rankTwoOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (a b : H) : H →L[𝕜] H := rankOne 𝕜 a a+rankOne 𝕜 b b

theorem rankTwoOp_eigenvalues {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (a b : H)
    (hab : ⟪a,b⟫_𝕜=0) (z : 𝕜) (hz : z≠0) :
    HasEigenvalue (rankTwoOp a b).toLinearMap z ↔ z=((‖a‖^2:ℝ):𝕜) ∨ z=((‖b‖^2:ℝ):𝕜) := by
  have hba : ⟪b,a⟫_𝕜=0 := inner_eq_zero_symm.mp hab
  constructor
  · intro h
    obtain ⟨x,hx,hne⟩ := h.exists_hasEigenvector
    have he : ⟪a,x⟫_𝕜 • a+⟪b,x⟫_𝕜 • b=z • x := by
      simpa [rankTwoOp,rankOne_apply] using mem_eigenspace_iff.mp hx
    have ha := congrArg (fun y : H => ⟪a,y⟫_𝕜) he
    have hb := congrArg (fun y : H => ⟪b,y⟫_𝕜) he
    dsimp only at ha hb
    rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,hab,mul_zero,add_zero,inner_self_eq_norm_sq_to_K] at ha
    rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,hba,mul_zero,zero_add,inner_self_eq_norm_sq_to_K] at hb
    by_cases hax : ⟪a,x⟫_𝕜=0
    · have hbx : ⟪b,x⟫_𝕜≠0 := by
        intro h0; rw [hax,h0,zero_smul,zero_smul,zero_add] at he
        exact hne ((smul_eq_zero.mp he.symm).resolve_left hz)
      right
      apply mul_right_cancel₀ hbx
      rw [RCLike.ofReal_pow,← hb,mul_comm]
    · left
      apply mul_right_cancel₀ hax
      rw [RCLike.ofReal_pow,← ha,mul_comm]
  · rintro (rfl|rfl)
    · have ha : a≠0 := by intro h; simp [h] at hz
      apply hasEigenvalue_of_hasEigenvector (x := a)
      refine ⟨mem_eigenspace_iff.mpr ?_,ha⟩
      simp [rankTwoOp,hba,inner_self_eq_norm_sq_to_K]
    · have hb : b≠0 := by intro h; simp [h] at hz
      apply hasEigenvalue_of_hasEigenvector (x := b)
      refine ⟨mem_eigenspace_iff.mpr ?_,hb⟩
      simp [rankTwoOp,hab,inner_self_eq_norm_sq_to_K]

/-- The actual L² integral operator for K(t,s)=1+u(t)u(s). -/
def rankTwoKernel : L2I →L[𝕜] L2I := rankTwoOp rankTwoOne rankTwoLinear

theorem rankTwoKernel_integral (f : L2I) :
    ⇑(rankTwoKernel f) =ᵐ[rankTwoUnitMeasure] fun t => ∫ s, (1+(rankTwoProfile t:𝕜)*(rankTwoProfile s:𝕜))*f s ∂rankTwoUnitMeasure := by
  have ha : ⟪rankTwoOne (𝕜 := 𝕜),f⟫_𝕜 = ∫ s, f s ∂rankTwoUnitMeasure := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [rankTwoOne_ae (𝕜 := 𝕜)] with s hs
    rw [hs,RCLike.inner_apply]; simp
  have hb : ⟪rankTwoLinear (𝕜 := 𝕜),f⟫_𝕜 = ∫ s, (rankTwoProfile s:𝕜)*f s ∂rankTwoUnitMeasure := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [rankTwoLinear_ae (𝕜 := 𝕜)] with s hs
    rw [hs,RCLike.inner_apply,RCLike.conj_ofReal,mul_comm]
  have hi : Integrable (fun s => (rankTwoProfile s:𝕜)*f s) rankTwoUnitMeasure := by
    refine (L2.integrable_inner (𝕜 := 𝕜) rankTwoLinear f).congr ?_
    filter_upwards [rankTwoLinear_ae (𝕜 := 𝕜)] with s hs
    rw [hs,RCLike.inner_apply,RCLike.conj_ofReal,mul_comm]
  have hf : Integrable (fun s => f s) rankTwoUnitMeasure := (Lp.memLp f).integrable (by norm_num)
  simp only [rankTwoKernel,rankTwoOp,ContinuousLinearMap.add_apply,rankOne_apply]
  change (⇑(⟪rankTwoOne (𝕜 := 𝕜),f⟫_𝕜 • rankTwoOne+⟪rankTwoLinear (𝕜 := 𝕜),f⟫_𝕜 • rankTwoLinear : L2I) : ℝ → 𝕜) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (⟪rankTwoOne (𝕜 := 𝕜),f⟫_𝕜 • (rankTwoOne (𝕜 := 𝕜))) (⟪rankTwoLinear (𝕜 := 𝕜),f⟫_𝕜 • (rankTwoLinear (𝕜 := 𝕜))),
    Lp.coeFn_smul ⟪rankTwoOne (𝕜 := 𝕜),f⟫_𝕜 (rankTwoOne (𝕜 := 𝕜)),Lp.coeFn_smul ⟪rankTwoLinear (𝕜 := 𝕜),f⟫_𝕜 (rankTwoLinear (𝕜 := 𝕜)),rankTwoOne_ae (𝕜 := 𝕜),rankTwoLinear_ae (𝕜 := 𝕜)] with t h0 h1 h2 ha1 hb1
  rw [h0]
  simp only [Pi.add_apply]
  change (⟪rankTwoOne (𝕜 := 𝕜),f⟫_𝕜 • rankTwoOne) t + (⟪rankTwoLinear (𝕜 := 𝕜),f⟫_𝕜 • rankTwoLinear) t = _
  rw [h1,h2]
  change ⟪rankTwoOne (𝕜 := 𝕜),f⟫_𝕜*rankTwoOne t+⟪rankTwoLinear (𝕜 := 𝕜),f⟫_𝕜*rankTwoLinear t = _
  rw [ha1,hb1,ha,hb,mul_one]
  have hfun : (fun s => (1+(rankTwoProfile t:𝕜)*(rankTwoProfile s:𝕜))*f s) = fun s => f s+(rankTwoProfile t:𝕜)*((rankTwoProfile s:𝕜)*f s) := by funext s; ring
  rw [hfun,integral_add hf (hi.const_mul _),integral_const_mul]
  ring

theorem rankTwoKernel_eigenvalues (z : 𝕜) (hz : z≠0) :
    HasEigenvalue (rankTwoKernel (𝕜 := 𝕜)).toLinearMap z ↔ z=1 ∨ z=(1:𝕜)/12 := by
  rw [rankTwoKernel,rankTwoOp_eigenvalues _ _ rankTwo_unit_inner_cross z hz]
  rw [(rankTwo_unit_norms (𝕜 := 𝕜)).1,(rankTwo_unit_norms (𝕜 := 𝕜)).2]
  simp only [RCLike.ofReal_one,RCLike.ofReal_div,RCLike.ofReal_ofNat]

theorem rankTwoKernel_kills_orthogonal (f : L2I) (hf : f ∈ (Submodule.span 𝕜 ({rankTwoOne,rankTwoLinear} : Set L2I))ᗮ) : rankTwoKernel f=0 := by
  have ha := (Submodule.mem_orthogonal _ _).mp hf rankTwoOne (Submodule.subset_span (by simp))
  have hb := (Submodule.mem_orthogonal _ _).mp hf rankTwoLinear (Submodule.subset_span (by simp))
  simp [rankTwoKernel,rankTwoOp,ha,hb]

/-- Actual equal mesh on the interval, half-open convention. -/
def rankTwoCell (m i : ℕ) : Set ℝ := Ioc ((i:ℝ)/m) (((i:ℝ)+1)/m)

theorem rankTwoCell_subset (m i : ℕ) (hm : 0<m) (hi : i<m) : rankTwoCell m i ⊆ Ioc 0 1 := by
  intro t ht
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  refine ⟨lt_of_le_of_lt (by positivity) ht.1,ht.2.trans ?_⟩
  apply (div_le_one hm').mpr
  exact_mod_cast hi

theorem rankTwoCell_measure (m i : ℕ) (hm : 0<m) (hi : i<m) : rankTwoUnitMeasure.real (rankTwoCell m i)=1/(m:ℝ) := by
  unfold Measure.real rankTwoUnitMeasure
  rw [Measure.restrict_eq_self _ (rankTwoCell_subset m i hm hi)]
  unfold rankTwoCell
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))]
  ring

def rankTwoCellIndicator (m i : ℕ) : L2I := rankTwoIndicator (rankTwoCell m i) measurableSet_Ioc

theorem rankTwoCell_inner (m i j : ℕ) (hm : 0<m) (hi : i<m) (hj : j<m) :
    ⟪rankTwoCellIndicator (𝕜 := 𝕜) m i,rankTwoCellIndicator m j⟫_𝕜 = if i=j then ((1/(m:ℝ):ℝ):𝕜) else 0 := by
  unfold rankTwoCellIndicator rankTwoIndicator
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases he : i=j
  · subst j; rw [if_pos rfl,inter_self,rankTwoCell_measure m i hm hi]
  · rw [if_neg he]
    have hd : Disjoint (rankTwoCell m i) (rankTwoCell m j) := by
      unfold rankTwoCell
      rcases lt_or_gt_of_ne he with h|h
      · apply Set.Ioc_disjoint_Ioc_of_le
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast h
      · symm; apply Set.Ioc_disjoint_Ioc_of_le
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast h
    rw [Set.disjoint_iff_inter_eq_empty.mp hd]; simp

theorem rankTwoCell_partition_sum (m : ℕ) (hm : 0<m) : ∑ i ∈ Finset.range m, rankTwoCellIndicator (𝕜 := 𝕜) m i=rankTwoOne := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, rankTwoCellIndicator (𝕜 := 𝕜) m i=rankTwoIndicator (Ioc 0 ((n:ℝ)/m)) measurableSet_Ioc := by
    induction n with
    | zero => simp [rankTwoIndicator,indicatorConstLp_empty]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      unfold rankTwoCellIndicator rankTwoIndicator rankTwoCell
      rw [← indicatorConstLp_disjoint_union measurableSet_Ioc measurableSet_Ioc (by finiteness) (by finiteness) (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
      congr 1
      rw [Set.Ioc_union_Ioc_eq_Ioc (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity)),Nat.cast_succ]
  rw [h]; have hm' : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  simp [rankTwoOne,rankTwoIndicator,hm']

/-- The actual m-dimensional subspace of cell-constant L² functions. -/
def rankTwoMesh (m : ℕ) : Submodule 𝕜 L2I := Submodule.span 𝕜 (range fun i : Fin m => rankTwoCellIndicator m i)
instance rankTwoMesh_finite (m : ℕ) : FiniteDimensional 𝕜 (rankTwoMesh (𝕜 := 𝕜) m) := FiniteDimensional.span_of_finite _ (finite_range _)

theorem rankTwoMesh_cell_mem (m i : ℕ) (hi : i<m) : rankTwoCellIndicator (𝕜 := 𝕜) m i ∈ rankTwoMesh m := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem rankTwoMesh_one_mem (m : ℕ) (hm : 0<m) : rankTwoOne (𝕜 := 𝕜) ∈ rankTwoMesh m := by
  rw [← rankTwoCell_partition_sum m hm]
  exact Submodule.sum_mem _ fun i hi => rankTwoMesh_cell_mem m i (Finset.mem_range.mp hi)

theorem rankTwoMesh_one_projection (m : ℕ) (hm : 0<m) :
    galerkinProjection (rankTwoMesh m) (rankTwoOne (𝕜 := 𝕜)) = rankTwoOne := by
  unfold galerkinProjection
  exact Submodule.starProjection_eq_self_iff.mpr (rankTwoMesh_one_mem m hm)

/-- The source normalized indicators form an actual m-dimensional orthonormal basis. -/
theorem rankTwoMesh_finrank (m : ℕ) (hm : 0<m) : Module.finrank 𝕜 (rankTwoMesh (𝕜 := 𝕜) m)=m := by
  let v : Fin m → L2I := fun i => ((Real.sqrt (m:ℝ):ℝ):𝕜) • rankTwoCellIndicator m i
  have hpos : (0:ℝ)<m := by exact_mod_cast hm
  have hnz : ((Real.sqrt (m:ℝ):ℝ):𝕜)≠0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr hpos)
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪((Real.sqrt (m:ℝ):ℝ):𝕜) • rankTwoCellIndicator m i,((Real.sqrt (m:ℝ):ℝ):𝕜) • rankTwoCellIndicator m j⟫_𝕜 = _
    rw [inner_smul_left,inner_smul_right,RCLike.conj_ofReal,rankTwoCell_inner m i j hm i.isLt j.isLt]
    by_cases he : i=j
    · subst j; simp only [ite_true]; rw [← mul_assoc,← RCLike.ofReal_mul,Real.mul_self_sqrt hpos.le,← RCLike.ofReal_mul]; field_simp; norm_num
    · have hne : (i:ℕ)≠j := fun h => he (Fin.ext h)
      simp [he,hne]
  have hspan : Submodule.span 𝕜 (range v)=rankTwoMesh m := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.smul_mem _ _ (rankTwoMesh_cell_mem m i i.isLt)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have h := Submodule.smul_mem (Submodule.span 𝕜 (range v)) (((Real.sqrt (m:ℝ):ℝ):𝕜)⁻¹) (Submodule.subset_span (mem_range_self i))
      change (((Real.sqrt (m:ℝ):ℝ):𝕜)⁻¹) • (((Real.sqrt (m:ℝ):ℝ):𝕜) • rankTwoCellIndicator m i) ∈ _ at h
      rwa [smul_smul,inv_mul_cancel₀ hnz,one_smul] at h
  rw [← hspan,finrank_span_eq_card hv.linearIndependent,Fintype.card_fin]

def rankTwoMidpoint (m i : ℕ) : ℝ := ((i:ℝ)+1/2)/m-1/2

def rankTwoMeshLinear (m : ℕ) : L2I := ∑ i ∈ Finset.range m, (rankTwoMidpoint m i:𝕜) • rankTwoCellIndicator m i

theorem rankTwoCell_linear_inner (m i : ℕ) (hm : 0<m) (hi : i<m) :
    ⟪rankTwoCellIndicator (𝕜 := 𝕜) m i,rankTwoLinear⟫_𝕜 = ((rankTwoMidpoint m i/m:ℝ):𝕜) := by
  unfold rankTwoCellIndicator rankTwoIndicator
  rw [L2.inner_indicatorConstLp_one]
  have he : (∫ t in rankTwoCell m i, rankTwoLinear (𝕜 := 𝕜) t ∂rankTwoUnitMeasure) = ∫ t in rankTwoCell m i, (rankTwoProfile t:𝕜) ∂rankTwoUnitMeasure := by
    apply integral_congr_ae
    exact ae_mono (Measure.restrict_le_self) (rankTwoLinear_ae (𝕜 := 𝕜))
  rw [he,integral_ofReal,rankTwoUnitMeasure,Measure.restrict_restrict_of_subset (rankTwoCell_subset m i hm hi)]
  unfold rankTwoCell
  rw [rankTwo_profile_integral _ _ (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  norm_cast
  unfold rankTwoMidpoint
  push_cast; ring

theorem rankTwoMeshLinear_projection (m : ℕ) (hm : 0<m) :
    rankTwoMeshLinear (𝕜 := 𝕜) m = galerkinProjection (rankTwoMesh m) rankTwoLinear := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (rankTwoMesh_cell_mem m i (Finset.mem_range.mp hi))
  · intro y hy
    have hle : rankTwoMesh (𝕜 := 𝕜) m ≤ (𝕜 ∙ (rankTwoLinear-rankTwoMeshLinear m))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_left,rankTwoMeshLinear,sum_inner]
      simp_rw [inner_smul_left,RCLike.conj_ofReal]
      have he (j : ℕ) (hj : j ∈ Finset.range m) := rankTwoCell_inner (𝕜 := 𝕜) m j i hm (Finset.mem_range.mp hj) i.isLt
      rw [Finset.sum_congr rfl (fun j hj => by rw [he j hj])]
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_range.mpr i.isLt,if_true]
      rw [← inner_conj_symm,rankTwoCell_linear_inner m i hm i.isLt,RCLike.conj_ofReal]
      push_cast; ring
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hy)

theorem rankTwoMeshLinear_on_cell (m i : ℕ) (hm : 0<m) (hi : i<m) :
    ∀ᵐ t ∂rankTwoUnitMeasure.restrict (rankTwoCell m i), rankTwoMeshLinear (𝕜 := 𝕜) m t=(rankTwoMidpoint m i:𝕜) := by
  classical
  have hsum (s : Finset ℕ) : ⇑(∑ j ∈ s, (rankTwoMidpoint m j:𝕜) • rankTwoCellIndicator (𝕜 := 𝕜) m j) =ᵐ[rankTwoUnitMeasure] fun t => ∑ j ∈ s, (rankTwoMidpoint m j:𝕜)*(rankTwoCell m j).indicator (fun _ => 1) t := by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (E := 𝕜) (p := 2) (μ := rankTwoUnitMeasure))
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add ((rankTwoMidpoint m j:𝕜) • rankTwoCellIndicator (𝕜 := 𝕜) m j) (∑ k ∈ s,(rankTwoMidpoint m k:𝕜) • rankTwoCellIndicator (𝕜 := 𝕜) m k),Lp.coeFn_smul (rankTwoMidpoint m j:𝕜) (rankTwoCellIndicator (𝕜 := 𝕜) m j),ih,indicatorConstLp_coeFn (μ := rankTwoUnitMeasure) (p := 2) (hs := (measurableSet_Ioc : MeasurableSet (rankTwoCell m j))) (hμs := by finiteness) (c := (1:𝕜))] with t h1 h2 h3 h4
      rw [h1]
      simp only [Pi.add_apply]
      change ((rankTwoMidpoint m j:𝕜) • rankTwoCellIndicator m j) t+(∑ k ∈ s,(rankTwoMidpoint m k:𝕜) • rankTwoCellIndicator m k) t = _
      rw [h2,h3]
      change (rankTwoMidpoint m j:𝕜)*rankTwoCellIndicator m j t+_ = _
      change rankTwoCellIndicator (𝕜 := 𝕜) m j t = _ at h4
      rw [h4]
      rfl
  have h : (⇑(rankTwoMeshLinear (𝕜 := 𝕜) m)) =ᵐ[rankTwoUnitMeasure.restrict (rankTwoCell m i)]
      (fun t => ∑ j ∈ Finset.range m, (rankTwoMidpoint m j:𝕜)*(rankTwoCell m j).indicator (fun _ => 1) t) :=
    ae_mono (Measure.restrict_le_self) (hsum (Finset.range m))
  filter_upwards [h,ae_restrict_mem (μ := rankTwoUnitMeasure) (measurableSet_Ioc : MeasurableSet (rankTwoCell m i))] with t ht hti
  rw [ht]
  rw [Finset.sum_eq_single i]
  · simp [hti]
  · intro j hj hne
    have hji := Finset.mem_range.mp hj
    have hnot : t∉rankTwoCell m j := by
      intro hmem
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · have hd : Disjoint (rankTwoCell m j) (rankTwoCell m i) := Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by positivity))
        exact (Set.disjoint_left.mp hd) hmem hti
      · have hd : Disjoint (rankTwoCell m i) (rankTwoCell m j) := Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by positivity))
        exact (Set.disjoint_left.mp hd) hti hmem
    simp [hnot]
  · intro h; exact (h (Finset.mem_range.mpr hi)).elim

/-- Elementary finite midpoint square sum, valid before specializing to m. -/
theorem rankTwo_shifted_square_sum (n : ℕ) (c : ℝ) :
    (∑ i ∈ Finset.range n, ((i:ℝ)+c)^2)=(n:ℝ)*c^2+n*((n:ℝ)-1)*c+n*((n:ℝ)-1)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem rankTwo_midpoint_square_sum (m : ℕ) (hm : 0<m) :
    (1/(m:ℝ))*∑ i ∈ Finset.range m,(rankTwoMidpoint m i)^2 = (1-(1/(m:ℝ))^2)/12 := by
  have hmn : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  have he (i : ℕ) : (rankTwoMidpoint m i)^2 = ((i:ℝ)+(1-m)/2)^2/m^2 := by unfold rankTwoMidpoint; field_simp; ring
  simp_rw [he,div_eq_mul_inv,← Finset.sum_mul,rankTwo_shifted_square_sum]
  field_simp; ring

theorem rankTwoMeshLinear_norm (m : ℕ) (hm : 0<m) : ‖rankTwoMeshLinear (𝕜 := 𝕜) m‖^2=(1-(1/(m:ℝ))^2)/12 := by
  have hh : ⟪rankTwoMeshLinear (𝕜 := 𝕜) m,rankTwoMeshLinear m⟫_𝕜 = ((1/(m:ℝ):ℝ):𝕜)*∑ i ∈ Finset.range m, (((rankTwoMidpoint m i)^2:ℝ):𝕜) := by
    unfold rankTwoMeshLinear
    simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,RCLike.conj_ofReal]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h (j : ℕ) (hj : j ∈ Finset.range m) : ⟪rankTwoCellIndicator (𝕜 := 𝕜) m j,rankTwoCellIndicator m i⟫_𝕜 = if j=i then ((1/(m:ℝ):ℝ):𝕜) else 0 := rankTwoCell_inner m j i hm (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl (fun j hj => by rw [h j hj])]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',hi,if_true]
    push_cast; ring
  rw [← RCLike.ofReal_sum,← RCLike.ofReal_mul,rankTwo_midpoint_square_sum m hm] at hh
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_pow,← inner_self_eq_norm_sq_to_K,hh]

theorem rankTwoMeshLinear_error (m : ℕ) (hm : 0<m) :
    ‖rankTwoLinear (𝕜 := 𝕜)-rankTwoMeshLinear m‖^2=1/(12*(m:ℝ)^2) := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (rankTwoLinear (𝕜 := 𝕜)) (rankTwoMesh m)
  rw [Submodule.starProjection_orthogonal',ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at h
  have hp : (rankTwoMesh m).starProjection (rankTwoLinear (𝕜 := 𝕜)) = rankTwoMeshLinear m := (rankTwoMeshLinear_projection m hm).symm
  rw [hp,(rankTwo_unit_norms (𝕜 := 𝕜)).2,rankTwoMeshLinear_norm m hm] at h
  have hm' : (m:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hm
  field_simp at h ⊢
  nlinarith

theorem rankTwoMeshLinear_mem (m : ℕ) : rankTwoMeshLinear (𝕜 := 𝕜) m ∈ rankTwoMesh m :=
  Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (rankTwoMesh_cell_mem m i (Finset.mem_range.mp hi))

theorem rankTwoMesh_cross (m : ℕ) (hm : 0<m) : ⟪rankTwoOne (𝕜 := 𝕜),rankTwoMeshLinear m⟫_𝕜=0 := by
  rw [rankTwoMeshLinear_projection m hm]
  change ⟪rankTwoOne (𝕜 := 𝕜),(rankTwoMesh m).starProjection rankTwoLinear⟫_𝕜=0
  rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr (rankTwoMesh_one_mem m hm),rankTwo_unit_inner_cross]

/-- Actual finite restriction, precisely rank two (possibly rank one when m=1). -/
theorem rankTwoMesh_operator (m : ℕ) (hm : 0<m) :
    galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh m) =
      (rankTwoOp (⟨rankTwoOne,rankTwoMesh_one_mem m hm⟩ : rankTwoMesh m)
        (⟨rankTwoMeshLinear m,rankTwoMeshLinear_mem m⟩ : rankTwoMesh m)).toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [galerkinFinite_apply]
  simp only [rankTwoKernel,rankTwoOp,ContinuousLinearMap.add_apply,rankOne_apply]
  unfold galerkinProjection
  change (rankTwoMesh (𝕜 := 𝕜) m).starProjection (⟪rankTwoOne,(x:L2I)⟫_𝕜 • rankTwoOne+⟪rankTwoLinear,(x:L2I)⟫_𝕜 • rankTwoLinear) =
    ⟪rankTwoOne,(x:L2I)⟫_𝕜 • rankTwoOne+⟪rankTwoMeshLinear m,(x:L2I)⟫_𝕜 • rankTwoMeshLinear m
  have hp : (rankTwoMesh m).starProjection (rankTwoLinear (𝕜 := 𝕜)) = rankTwoMeshLinear m := (rankTwoMeshLinear_projection m hm).symm
  rw [map_add,map_smul,map_smul,Submodule.starProjection_eq_self_iff.mpr (rankTwoMesh_one_mem m hm),hp]
  have h : ⟪rankTwoMeshLinear m,(x:L2I)⟫_𝕜=⟪rankTwoLinear,(x:L2I)⟫_𝕜 := by
    rw [rankTwoMeshLinear_projection m hm]
    change ⟪(rankTwoMesh m).starProjection rankTwoLinear,(x:L2I)⟫_𝕜=_
    rw [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr x.property]
  rw [h]

theorem rankTwoMesh_eigenvalues (m : ℕ) (hm : 0<m) (z : 𝕜) (hz : z≠0) :
    HasEigenvalue (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh m)) z ↔
      z=1 ∨ z=(((1-(1/(m:ℝ))^2)/12:ℝ):𝕜) := by
  rw [rankTwoMesh_operator m hm]
  have hc : ⟪(⟨rankTwoOne,rankTwoMesh_one_mem m hm⟩ : rankTwoMesh (𝕜 := 𝕜) m),(⟨rankTwoMeshLinear m,rankTwoMeshLinear_mem m⟩ : rankTwoMesh m)⟫_𝕜=0 := rankTwoMesh_cross m hm
  rw [rankTwoOp_eigenvalues _ _ hc z hz]
  change z=((‖rankTwoOne (𝕜 := 𝕜)‖^2:ℝ):𝕜) ∨ z=((‖rankTwoMeshLinear (𝕜 := 𝕜) m‖^2:ℝ):𝕜) ↔ _
  rw [(rankTwo_unit_norms (𝕜 := 𝕜)).1,rankTwoMeshLinear_norm m hm,RCLike.ofReal_one]

theorem rankTwoMesh_second_positive (m : ℕ) (hm : 2≤m) : 0<(1-(1/(m:ℝ))^2)/12 := by
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  have h : 1/(m:ℝ) ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  nlinarith [sq_nonneg (1/(m:ℝ)),mul_nonneg (by positivity : 0 ≤ 1/(m:ℝ)) (sub_nonneg.mpr h)]

theorem rankTwoMesh_second_eigenvalue (m : ℕ) (hm : 2≤m) :
    HasEigenvalue (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh m))
      (((1-(1/(m:ℝ))^2)/12:ℝ):𝕜) := by
  have hpos := rankTwoMesh_second_positive m hm
  have hne : (((1-(1/(m:ℝ))^2)/12:ℝ):𝕜) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact (rankTwoMesh_eigenvalues m (by omega) _ hne).mpr (Or.inr rfl)

theorem rankTwoMesh_one_span : rankTwoMesh (𝕜 := 𝕜) 1=𝕜 ∙ rankTwoOne := by
  have h : rankTwoCellIndicator (𝕜 := 𝕜) 1 0=rankTwoOne := by
    simpa using rankTwoCell_partition_sum (𝕜 := 𝕜) 1 (by norm_num)
  have hr : range (fun i : Fin 1 => rankTwoCellIndicator (𝕜 := 𝕜) 1 i)={rankTwoOne} := by
    ext x; constructor
    · rintro ⟨i,rfl⟩; have hi : i=0 := Subsingleton.elim _ _; subst i; simp [h]
    · rintro rfl; exact ⟨0,h⟩
  unfold rankTwoMesh; rw [hr]

theorem rankTwoMesh_one_exact : Module.finrank 𝕜 (rankTwoMesh (𝕜 := 𝕜) 1)=1 := by
  rw [rankTwoMesh_one_span]
  apply finrank_span_singleton
  intro h; have hh := (rankTwo_unit_norms (𝕜 := 𝕜)).1; simp [h] at hh

theorem rankTwoMesh_one_eigenvalues (z : 𝕜) :
    HasEigenvalue (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh 1)) z ↔ z=1 := by
  by_cases hz : z=0
  · subst z
    suffices h : ¬ HasEigenvalue (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh 1)) (0:𝕜) by simp [h]
    intro he; obtain ⟨x,hx,hne⟩ := he.exists_hasEigenvector
    have h := mem_eigenspace_iff.mp hx
    have hB : rankTwoMeshLinear (𝕜 := 𝕜) 1=0 := by
      apply norm_eq_zero.mp; have h := rankTwoMeshLinear_norm (𝕜 := 𝕜) 1 (by norm_num); have hh : ‖rankTwoMeshLinear (𝕜 := 𝕜) 1‖^2=0 := by simpa using h
      exact sq_eq_zero_iff.mp hh
    have ha : (x:L2I) ∈ 𝕜 ∙ rankTwoOne := by rw [← rankTwoMesh_one_span]; exact x.property
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
    have hx0 : (x:L2I)≠0 := fun h => hne (Subtype.ext h)
    have he0 := congrArg Subtype.val h
    have ha1 : ⟪rankTwoOne (𝕜 := 𝕜),(x:L2I)⟫_𝕜=c := by rw [← hc,inner_smul_right,rankTwo_unit_inner_one,mul_one]
    have heq : (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh 1) x:L2I)=(x:L2I) := by
      rw [rankTwoMesh_operator 1 (by norm_num)]
      change ⟪rankTwoOne,(x:L2I)⟫_𝕜 • rankTwoOne+⟪rankTwoMeshLinear 1,(x:L2I)⟫_𝕜 • rankTwoMeshLinear 1=_
      rw [hB,ha1,smul_zero,add_zero,hc]
    exact hx0 (heq.symm.trans (by simpa using he0))
  · rw [rankTwoMesh_eigenvalues 1 (by norm_num) z hz]
    norm_num [hz]

/-- Original two directions of the actual Lebesgue interval integral operator,
including the m=1 finite matrix boundary.
Math Workspace anchor: h-60675cb2882151a9 两个特征方向的网格计算 -/
theorem rankTwoKernel_galerkin_example (m : ℕ) (hm : 0<m) :
    (∀ z : 𝕜, z≠0 → (HasEigenvalue (rankTwoKernel (𝕜 := 𝕜)).toLinearMap z ↔ z=1 ∨ z=(1:𝕜)/12)) ∧
    ‖rankTwoLinear (𝕜 := 𝕜)-rankTwoMeshLinear m‖^2=1/(12*(m:ℝ)^2) ∧
    ‖rankTwoMeshLinear (𝕜 := 𝕜) m‖^2=(1-(1/(m:ℝ))^2)/12 ∧
    (∀ z : 𝕜, z≠0 → (HasEigenvalue (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh m)) z ↔ z=1 ∨ z=(((1-(1/(m:ℝ))^2)/12:ℝ):𝕜))) ∧
    (∀ z : 𝕜, HasEigenvalue (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh 1)) z ↔ z=1) ∧
    galerkinProjection (rankTwoMesh m) (rankTwoOne (𝕜 := 𝕜)) = rankTwoOne ∧
    (2≤m → 0<(1-(1/(m:ℝ))^2)/12 ∧
      HasEigenvalue (galerkinFinite (rankTwoKernel (𝕜 := 𝕜)) (rankTwoMesh m)) (((1-(1/(m:ℝ))^2)/12:ℝ):𝕜)) :=
  ⟨rankTwoKernel_eigenvalues, rankTwoMeshLinear_error m hm,rankTwoMeshLinear_norm m hm,rankTwoMesh_eigenvalues m hm,rankTwoMesh_one_eigenvalues,rankTwoMesh_one_projection m hm,
    fun h => ⟨rankTwoMesh_second_positive m h,rankTwoMesh_second_eigenvalue m h⟩⟩

end MathLibrary.FunctionalAnalysis
