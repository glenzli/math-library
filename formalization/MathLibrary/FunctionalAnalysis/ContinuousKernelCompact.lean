import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic
import MathLibrary.FunctionalAnalysis.CompactOperatorSequences

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "I" => unitInterval
local notation "C₁" => C(unitInterval, 𝕜)

/-- Actual integral on the interval, not an arbitrary functional. -/
def kernelIntegral : C₁ →L[𝕜] 𝕜 := by
  let L : C₁ →ₗ[𝕜] 𝕜 :=
    { toFun := fun f => ∫ s in (0:ℝ)..1, f (projIcc 0 1 zero_le_one s)
      map_add' := fun f g => by
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable 0 1)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable 0 1)
      map_smul' := fun a f => by
        exact intervalIntegral.integral_smul a (fun s => f (projIcc 0 1 zero_le_one s)) }
  apply L.mkContinuous 1
  intro f
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (fun s _ => f.norm_coe_le_norm (projIcc 0 1 zero_le_one s))

def continuousKernelSlice (K : C(I × I, 𝕜)) (t : I) : C₁ := K.curry t

def continuousKernelValue (K : C(I × I, 𝕜)) (f : C₁) : C₁ :=
  ⟨fun t => kernelIntegral (continuousKernelSlice K t * f),
    kernelIntegral.continuous.comp (K.curry.continuous.mul continuous_const)⟩

/-- Actual continuous-kernel integral operator on C([0,1],𝕜). -/
def continuousKernelOperator (K : C(I × I, 𝕜)) : C₁ →L[𝕜] C₁ := by
  let L : C₁ →ₗ[𝕜] C₁ :=
    { toFun := continuousKernelValue K
      map_add' := fun f g => by ext t; simp [continuousKernelValue,mul_add]
      map_smul' := fun a f => by ext t; simp [continuousKernelValue,mul_smul_comm] }
  refine L.mkContinuous ‖K‖ fun f => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖kernelIntegral (continuousKernelSlice K t * f)‖ ≤ ‖K‖ * ‖f‖
  change ‖∫ s in (0:ℝ)..1, K (t,projIcc 0 1 zero_le_one s) * f (projIcc 0 1 zero_le_one s)‖ ≤ _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (fun s _ => by
    rw [norm_mul]
    exact mul_le_mul (K.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

/-- Math Workspace anchor: h-6f29d088bca6b471 连续核积分算子 -/
theorem continuousKernelOperator_apply (K : C(I × I, 𝕜)) (f : C₁) (t : I) :
    continuousKernelOperator K f t = ∫ s in (0:ℝ)..1,
      K (t,projIcc 0 1 zero_le_one s) * f (projIcc 0 1 zero_le_one s) := rfl

theorem continuousKernelOperator_norm_le (K : C(I × I, 𝕜)) :
    ‖continuousKernelOperator K‖ ≤ ‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro t
  rw [continuousKernelOperator_apply]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (fun s _ => by
    rw [norm_mul]
    exact mul_le_mul (K.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

def kernelModulusSet (K : C(I × I, 𝕜)) (h : ℝ) : Set ℝ :=
  {r | ∃ t u s : I, |(t:ℝ)-(u:ℝ)| ≤ h ∧ r = ‖K (t,s)-K (u,s)‖}

def kernelModulus (K : C(I × I, 𝕜)) (h : ℝ) : ℝ := sSup (kernelModulusSet K h)

theorem kernelModulus_bdd (K : C(I × I, 𝕜)) (h : ℝ) : BddAbove (kernelModulusSet K h) := by
  refine ⟨2 * ‖K‖,?_⟩
  rintro r ⟨t,u,s,_,rfl⟩
  calc
    _ ≤ ‖K (t,s)‖ + ‖K (u,s)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [K.norm_coe_le_norm (t,s),K.norm_coe_le_norm (u,s)]

theorem kernelModulus_bound (K : C(I × I, 𝕜)) {h : ℝ} (t u s : I)
    (ht : |(t:ℝ)-(u:ℝ)| ≤ h) :
    ‖K (t,s)-K (u,s)‖ ≤ kernelModulus K h :=
  le_csSup (kernelModulus_bdd K h) ⟨t,u,s,ht,rfl⟩

theorem kernelModulus_nonneg (K : C(I × I, 𝕜)) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ kernelModulus K h := by
  simpa using kernelModulus_bound K (0:I) 0 0 (by simpa using hh)

theorem kernelModulus_small (K : C(I × I, 𝕜)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ h, 0 ≤ h → h < δ → kernelModulus K h ≤ ε := by
  obtain ⟨δ,hδ,hK⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous K.continuous) ε he
  refine ⟨δ,hδ,fun h hh hlt => ?_⟩
  apply csSup_le
  · exact ⟨0,0,0,0,by simpa using hh,by simp⟩
  · rintro r ⟨t,u,s,htu,rfl⟩
    have hd : dist (t,s) (u,s) < δ := by
      rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)]
      exact lt_of_le_of_lt (by simpa [Subtype.dist_eq,Real.dist_eq] using htu) hlt
    simpa [dist_eq_norm] using (hK hd).le

theorem continuousKernelOscillation (K : C(I × I, 𝕜)) (f : C₁) (t u : I) :
    ‖continuousKernelOperator K f t-continuousKernelOperator K f u‖ ≤
      kernelModulus K |(t:ℝ)-(u:ℝ)| * ‖f‖ := by
  rw [continuousKernelOperator_apply,continuousKernelOperator_apply,← intervalIntegral.integral_sub]
  · simpa only [sub_mul,sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (fun s _ => by
        rw [← sub_mul,norm_mul]
        exact mul_le_mul (kernelModulus_bound K t u _ le_rfl) (f.norm_coe_le_norm _) (norm_nonneg _) (kernelModulus_nonneg K (abs_nonneg _)))
  · exact ((K.continuous.comp (continuous_const.prodMk continuous_projIcc)).mul (f.continuous.comp continuous_projIcc)).intervalIntegrable 0 1
  · exact ((K.continuous.comp (continuous_const.prodMk continuous_projIcc)).mul (f.continuous.comp continuous_projIcc)).intervalIntegrable 0 1

/-- Clamp to [0,1]; adjacent differences give the standard hat weights. -/
def gridClamp (x : ℝ) : ℝ := min 1 (max 0 x)

theorem gridClamp_mono : Monotone gridClamp := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem gridClamp_of_nonpos {x : ℝ} (hx : x ≤ 0) : gridClamp x = 0 := by
  simp [gridClamp,max_eq_left hx]

theorem gridClamp_of_one_le {x : ℝ} (hx : 1 ≤ x) : gridClamp x = 1 := by
  rw [gridClamp,max_eq_right (by linarith),min_eq_left hx]

def gridWeight (m i : ℕ) (t : I) : ℝ :=
  gridClamp ((m:ℝ)*(t:ℝ)-(i:ℝ)+1)-gridClamp ((m:ℝ)*(t:ℝ)-(i:ℝ))

theorem gridWeight_nonneg (m i : ℕ) (t : I) : 0 ≤ gridWeight m i t :=
  sub_nonneg.mpr (gridClamp_mono (by linarith))

theorem gridWeight_sum_aux (m n : ℕ) (t : I) :
    ∑ i ∈ Finset.range n, gridWeight m i t =
      gridClamp ((m:ℝ)*(t:ℝ)+1)-gridClamp ((m:ℝ)*(t:ℝ)-(n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,gridWeight,Nat.cast_succ]
    have he : (m:ℝ)*(t:ℝ)-((n:ℝ)+1)+1 = (m:ℝ)*(t:ℝ)-(n:ℝ) := by ring
    rw [he]
    ring

theorem gridWeight_sum (m : ℕ) (t : I) :
    ∑ i ∈ Finset.range (m+1), gridWeight m i t = 1 := by
  rw [gridWeight_sum_aux,Nat.cast_succ]
  have h₁ : 1 ≤ (m:ℝ)*(t:ℝ)+1 := by linarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) t.property.1]
  have h₂ : (m:ℝ)*(t:ℝ)-((m:ℝ)+1)+1 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  rw [gridClamp_of_one_le h₁,gridClamp_of_nonpos h₂,sub_zero]

def gridNode (m i : ℕ) : I := projIcc 0 1 zero_le_one ((i:ℝ)/(m:ℝ))

theorem gridNode_coe {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    (gridNode m i : ℝ) = (i:ℝ)/(m:ℝ) := by
  unfold gridNode
  rw [projIcc_of_mem zero_le_one]
  exact ⟨by positivity,(div_le_one (by exact_mod_cast hm : (0:ℝ)<m)).mpr (by exact_mod_cast hi)⟩

theorem gridWeight_support {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) (t : I)
    (hw : gridWeight m i t ≠ 0) : |(t:ℝ)-(gridNode m i:ℝ)| ≤ 1/(m:ℝ) := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  rw [gridNode_coe hm hi,abs_le]
  constructor
  · by_contra! h
    have h' : (m:ℝ)*(t:ℝ)-(i:ℝ)+1 ≤ 0 := by
      have h'' := (lt_div_iff₀ hm').mp (show (t:ℝ) < ((i:ℝ)-1)/(m:ℝ) by rw [sub_div]; linarith)
      nlinarith
    apply hw
    unfold gridWeight
    rw [gridClamp_of_nonpos h',gridClamp_of_nonpos (by linarith),sub_self]
  · by_contra! h
    have h' : 1 ≤ (m:ℝ)*(t:ℝ)-(i:ℝ) := by
      have h'' := (div_lt_iff₀ hm').mp (show ((i:ℝ)+1)/(m:ℝ) < (t:ℝ) by rw [add_div]; linarith)
      nlinarith
    apply hw
    unfold gridWeight
    rw [gridClamp_of_one_le h',gridClamp_of_one_le (by linarith),sub_self]

def gridHat (m i : ℕ) : C₁ :=
  ⟨fun t => (gridWeight m i t : 𝕜), by unfold gridWeight gridClamp; fun_prop⟩

def gridInterpolation (m : ℕ) : C₁ →L[𝕜] C₁ :=
  ∑ i ∈ Finset.range (m+1), (ContinuousMap.evalCLM 𝕜 (gridNode m i)).smulRight (gridHat m i)

theorem gridInterpolation_apply (m : ℕ) (f : C₁) (t : I) :
    gridInterpolation m f t = ∑ i ∈ Finset.range (m+1), (gridWeight m i t : 𝕜) * f (gridNode m i) := by
  simp [gridInterpolation,gridHat,ContinuousLinearMap.sum_apply,mul_comm]

theorem gridClamp_middle {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : gridClamp x = x := by
  rw [gridClamp,max_eq_right hx,min_eq_right hy]

/-- The weights are precisely the two linear interpolation coefficients on each cell. -/
theorem gridWeight_on_cell (m k i : ℕ) (t : I)
    (h₀ : (k:ℝ) ≤ (m:ℝ)*(t:ℝ))
    (h₁ : (m:ℝ)*(t:ℝ) ≤ (k:ℝ)+1) :
    gridWeight m i t =
      if i=k then 1-((m:ℝ)*(t:ℝ)-(k:ℝ))
      else if i=k+1 then (m:ℝ)*(t:ℝ)-(k:ℝ) else 0 := by
  by_cases hk : i=k
  · subst i
    rw [if_pos rfl,gridWeight,gridClamp_of_one_le (by linarith),gridClamp_middle (by linarith) (by linarith)]
  · rw [if_neg hk]
    by_cases hs : i=k+1
    · subst i
      rw [if_pos rfl,gridWeight,Nat.cast_succ,gridClamp_of_nonpos (x := (m:ℝ)*(t:ℝ)-((k:ℝ)+1)) (by linarith),
        gridClamp_middle (by linarith) (by linarith),sub_zero]
      ring
    · rw [if_neg hs,gridWeight]
      rcases (show i < k ∨ k+1 < i by omega) with h|h
      · have h' : (i:ℝ)+1 ≤ k := by exact_mod_cast h
        rw [gridClamp_of_one_le (by linarith),gridClamp_of_one_le (by linarith),sub_self]
      · have h' : (k:ℝ)+2 ≤ i := by exact_mod_cast h
        rw [gridClamp_of_nonpos (by linarith),gridClamp_of_nonpos (by linarith),sub_self]

/-- Math Workspace anchor: h-6f29d088bca6b471 连续核积分算子 -/
theorem gridInterpolation_on_cell (m k : ℕ) (hk : k<m) (f : C₁) (t : I)
    (h₀ : (k:ℝ) ≤ (m:ℝ)*(t:ℝ)) (h₁ : (m:ℝ)*(t:ℝ) ≤ (k:ℝ)+1) :
    gridInterpolation m f t =
      ((1-((m:ℝ)*(t:ℝ)-(k:ℝ)) : ℝ):𝕜) * f (gridNode m k) +
      (((m:ℝ)*(t:ℝ)-(k:ℝ) : ℝ):𝕜) * f (gridNode m (k+1)) := by
  classical
  rw [gridInterpolation_apply]
  let S := Finset.range (m+1)
  have hsub : ({k,k+1}:Finset ℕ) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · simp [gridWeight_on_cell m _ _ t h₀ h₁]
  · intro i hi hn
    have hk' : i ≠ k := by intro e; apply hn; simp [e]
    have hs' : i ≠ k+1 := by intro e; apply hn; simp [e]
    simp [gridWeight_on_cell m k i t h₀ h₁,hk',hs']

theorem gridInterpolation_rank (m : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (gridInterpolation (𝕜 := 𝕜) m).toLinearMap) ∧
    Module.finrank 𝕜 (LinearMap.range (gridInterpolation (𝕜 := 𝕜) m).toLinearMap) ≤ m+1 := by
  classical
  let B := (Finset.range (m+1)).image (gridHat (𝕜 := 𝕜) m)
  let V := Submodule.span 𝕜 (B:Set C₁)
  have hV : LinearMap.range (gridInterpolation (𝕜 := 𝕜) m).toLinearMap ≤ V := by
    rintro _ ⟨f,rfl⟩
    change gridInterpolation m f ∈ V
    unfold gridInterpolation
    rw [ContinuousLinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    rw [ContinuousLinearMap.smulRight_apply]
    exact V.smul_mem _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  refine ⟨Submodule.finiteDimensional_of_le hV,(Submodule.finrank_mono hV).trans ?_⟩
  exact (finrank_span_finset_le_card (R := 𝕜) B).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

def continuousKernelApproximation (K : C(I × I, 𝕜)) (m : ℕ) : C₁ →L[𝕜] C₁ :=
  (gridInterpolation m).comp (continuousKernelOperator K)

/-- Interpolating the kernel in its first variable gives the same actual integral operator. -/
def continuousKernelInterpolated (K : C(I × I, 𝕜)) (m : ℕ) : C(I × I, 𝕜) :=
  ∑ i ∈ Finset.range (m+1),
    (⟨fun p => gridHat m i p.1 * K (gridNode m i,p.2), by fun_prop⟩ : C(I × I, 𝕜))

theorem continuousKernelInterpolated_apply (K : C(I × I, 𝕜)) (m : ℕ) (t s : I) :
    continuousKernelInterpolated K m (t,s) =
      ∑ i ∈ Finset.range (m+1), (gridWeight m i t : 𝕜)*K (gridNode m i,s) := by
  simp [continuousKernelInterpolated,gridHat]

/-- Math Workspace anchor: h-6f29d088bca6b471 连续核积分算子 -/
theorem continuousKernelApproximation_eq_integral (K : C(I × I, 𝕜)) (m : ℕ) :
    continuousKernelApproximation K m = continuousKernelOperator (continuousKernelInterpolated K m) := by
  ext f t
  change gridInterpolation m (continuousKernelOperator K f) t = _
  rw [gridInterpolation_apply,continuousKernelOperator_apply]
  simp only [continuousKernelOperator_apply,continuousKernelInterpolated_apply,Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact (intervalIntegral.integral_const_mul _ _).symm
  · intro i hi
    exact (continuous_const.mul ((K.continuous.comp (continuous_const.prodMk continuous_projIcc)).mul
      (f.continuous.comp continuous_projIcc))).intervalIntegrable 0 1

theorem continuousKernelApproximation_rank (K : C(I × I, 𝕜)) (m : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (continuousKernelApproximation K m).toLinearMap) ∧
    Module.finrank 𝕜 (LinearMap.range (continuousKernelApproximation K m).toLinearMap) ≤ m+1 := by
  obtain ⟨hfin,hrank⟩ := gridInterpolation_rank (𝕜 := 𝕜) m
  letI := hfin
  have hr : LinearMap.range (continuousKernelApproximation K m).toLinearMap ≤
      LinearMap.range (gridInterpolation (𝕜 := 𝕜) m).toLinearMap := by
    rintro _ ⟨f,rfl⟩
    exact ⟨continuousKernelOperator K f,rfl⟩
  exact ⟨Submodule.finiteDimensional_of_le hr,(Submodule.finrank_mono hr).trans hrank⟩

/-- Math Workspace anchor: h-6f29d088bca6b471 连续核积分算子 -/
theorem continuousKernelApproximation_error (K : C(I × I, 𝕜)) (m : ℕ) (hm : 0 < m) :
    ‖continuousKernelOperator K-continuousKernelApproximation K m‖ ≤ kernelModulus K (1/(m:ℝ)) := by
  have hω := kernelModulus_nonneg K (show 0 ≤ 1/(m:ℝ) by positivity)
  apply ContinuousLinearMap.opNorm_le_bound _ hω
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg hω (norm_nonneg f))).mpr
  intro t
  let v := continuousKernelOperator K f
  let S := Finset.range (m+1)
  have hsum : ∑ i ∈ S, (gridWeight m i t : 𝕜) = 1 := by
    exact_mod_cast gridWeight_sum m t
  change ‖v t-gridInterpolation m v t‖ ≤ _
  rw [gridInterpolation_apply,← one_mul (v t),← hsum,Finset.sum_mul,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, ‖(gridWeight m i t : 𝕜)*v t-(gridWeight m i t : 𝕜)*v (gridNode m i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, gridWeight m i t * (kernelModulus K (1/(m:ℝ))*‖f‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (gridWeight_nonneg m i t)]
      by_cases hz : gridWeight m i t = 0
      · simp [hz]
      · apply mul_le_mul_of_nonneg_left _ (gridWeight_nonneg m i t)
        have hs := gridWeight_support hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t hz
        rw [continuousKernelOperator_apply,continuousKernelOperator_apply,← intervalIntegral.integral_sub]
        · simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const
            (a := 0) (b := 1) (fun s _ => by
              rw [← sub_mul,norm_mul]
              exact mul_le_mul (kernelModulus_bound K t (gridNode m i) _ hs)
                (f.norm_coe_le_norm _) (norm_nonneg _) hω)
        · exact ((K.continuous.comp (continuous_const.prodMk continuous_projIcc)).mul (f.continuous.comp continuous_projIcc)).intervalIntegrable 0 1
        · exact ((K.continuous.comp (continuous_const.prodMk continuous_projIcc)).mul (f.continuous.comp continuous_projIcc)).intervalIntegrable 0 1
    _ = _ := by rw [← Finset.sum_mul,gridWeight_sum,one_mul]

theorem continuousKernelApproximation_tendsto_norm (K : C(I × I, 𝕜)) :
    Tendsto (fun n : ℕ => ‖continuousKernelApproximation K (n+1)-continuousKernelOperator K‖)
      atTop (𝓝 0) := by
  let F := fun n : ℕ => continuousKernelApproximation K (n+1)
  change Tendsto (fun n => ‖F n-continuousKernelOperator K‖) atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hK⟩ := kernelModulus_small K (show 0 < ε/2 by positivity)
  have hv : Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv δ hδ
  refine ⟨N,fun n hn => ?_⟩
  have hd : 1/((n+1:ℕ):ℝ) < δ := by
    have hn' := hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ 1/((n:ℝ)+1) by positivity)] at hn'
    simpa only [Nat.cast_add,Nat.cast_one] using hn'
  rw [Real.dist_eq,sub_zero]
  change |‖F n-continuousKernelOperator K‖| < ε
  rw [abs_of_nonneg (norm_nonneg (F n-continuousKernelOperator K))]
  have hrev : ‖F n-continuousKernelOperator K‖ = ‖continuousKernelOperator K-F n‖ := by
    rw [← ContinuousLinearMap.opNorm_neg,neg_sub]
  calc
    _ = _ := hrev
    _ ≤ kernelModulus K (1/((n+1:ℕ):ℝ)) := continuousKernelApproximation_error K (n+1) (Nat.succ_pos n)
    _ ≤ ε/2 := hK _ (by positivity) hd
    _ < ε := by linarith

/-- The grid mesh estimate forces norm convergence of the actual finite-rank operators.
Math Workspace anchor: h-6f29d088bca6b471 连续核积分算子的紧性 -/
theorem continuousKernelCompact (K : C(I × I, 𝕜)) :
    IsCompactOperator (continuousKernelOperator K) ∧
    ∀ m : ℕ, 0 < m →
      FiniteDimensional 𝕜 (LinearMap.range (continuousKernelApproximation K m).toLinearMap) ∧
      Module.finrank 𝕜 (LinearMap.range (continuousKernelApproximation K m).toLinearMap) ≤ m+1 ∧
      ‖continuousKernelOperator K-continuousKernelApproximation K m‖ ≤ kernelModulus K (1/(m:ℝ)) := by
  refine ⟨?_,fun m hm => ⟨(continuousKernelApproximation_rank K m).1,(continuousKernelApproximation_rank K m).2,continuousKernelApproximation_error K m hm⟩⟩
  exact (compactOperator_normLimit (continuousKernelOperator K)
      (fun n => continuousKernelApproximation K (n+1)) (continuousKernelApproximation_tendsto_norm K)).2
    (fun n => (continuousKernelApproximation_rank K (n+1)).1)

end MathLibrary.FunctionalAnalysis
