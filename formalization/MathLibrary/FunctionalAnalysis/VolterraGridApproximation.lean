import MathLibrary.FunctionalAnalysis.ContinuousKernelCompact
import MathLibrary.FunctionalAnalysis.Volterra
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 : Type*} [RCLike 𝕜]
local notation "I" => unitInterval
local notation "C₁" => C(I, 𝕜)

/-- Every point belongs to at least one genuine cell, including the last endpoint. -/
theorem grid_cell_exists (m : ℕ) (hm : 0 < m) (t : I) :
    ∃ k : ℕ, k < m ∧ (k:ℝ) ≤ (m:ℝ)*(t:ℝ) ∧ (m:ℝ)*(t:ℝ) ≤ (k:ℝ)+1 := by
  have hx : 0 ≤ (m:ℝ)*(t:ℝ) := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hxm : (m:ℝ)*(t:ℝ) ≤ m := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg m)
  by_cases he : (m:ℝ)*(t:ℝ) = m
  · refine ⟨m-1,by omega,?_,?_⟩
    rw [he,Nat.cast_sub (by omega : 1≤m),Nat.cast_one]; linarith
    rw [he,Nat.cast_sub (by omega : 1≤m),Nat.cast_one]; linarith
  · let k := ⌊(m:ℝ)*(t:ℝ)⌋₊
    exact ⟨k,(Nat.floor_lt hx).2 (lt_of_le_of_ne hxm he),Nat.floor_le hx,(Nat.lt_floor_add_one _).le⟩

theorem gridInterpolation_contraction (m : ℕ) (f : C₁) :
    ‖gridInterpolation m f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  rw [gridInterpolation_apply]
  calc
    _ ≤ ∑ i ∈ Finset.range (m+1), ‖(gridWeight m i t : 𝕜)*f (gridNode m i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m+1), gridWeight m i t * ‖f‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (gridWeight_nonneg m i t)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (gridWeight_nonneg _ _ _)
    _ = _ := by rw [← Finset.sum_mul,gridWeight_sum,one_mul]

def volterraGrid (m : ℕ) : C₁ →L[𝕜] C₁ := (gridInterpolation m).comp (volterra 𝕜)

theorem volterraGrid_rank (m : ℕ) :
    FiniteDimensional 𝕜 (LinearMap.range (volterraGrid (𝕜 := 𝕜) m).toLinearMap) ∧
    Module.finrank 𝕜 (LinearMap.range (volterraGrid (𝕜 := 𝕜) m).toLinearMap) ≤ m+1 := by
  obtain ⟨hfin,hrank⟩ := gridInterpolation_rank (𝕜 := 𝕜) m
  letI := hfin
  have hr : LinearMap.range (volterraGrid (𝕜 := 𝕜) m).toLinearMap ≤
      LinearMap.range (gridInterpolation (𝕜 := 𝕜) m).toLinearMap := by
    rintro _ ⟨f,rfl⟩
    exact ⟨volterra 𝕜 f,rfl⟩
  exact ⟨Submodule.finiteDimensional_of_le hr,(Submodule.finrank_mono hr).trans hrank⟩

/-- Pointwise interpolation error on a genuine cell. -/
theorem volterraGrid_point_error (m : ℕ) (hm : 0<m) (f : C₁) (t : I) :
    ‖volterra 𝕜 f t-volterraGrid m f t‖ ≤ (1/(2*(m:ℝ)))*‖f‖ := by
  obtain ⟨k,hk,hlo,hhi⟩ := grid_cell_exists m hm t
  let θ : ℝ := (m:ℝ)*(t:ℝ)-(k:ℝ)
  have hθ₀ : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ₁ : θ ≤ 1 := by dsimp [θ]; linarith
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  let v := volterra 𝕜 f
  have hinterp := gridInterpolation_on_cell m k hk v t hlo hhi
  change ‖v t-gridInterpolation m v t‖ ≤ _
  rw [hinterp]
  change ‖v t-(((1-θ:ℝ):𝕜)*v (gridNode m k)+(θ:𝕜)*v (gridNode m (k+1)))‖ ≤ _
  have he : v t-(((1-θ:ℝ):𝕜)*v (gridNode m k)+(θ:𝕜)*v (gridNode m (k+1))) =
      ((1-θ:ℝ):𝕜)*(v t-v (gridNode m k))+(θ:𝕜)*(v t-v (gridNode m (k+1))) := by
    push_cast
    ring
  rw [he]
  have ha : |(t:ℝ)-(gridNode m k:ℝ)| = θ/(m:ℝ) := by
    rw [gridNode_coe hm hk.le]
    have hd : (k:ℝ)/(m:ℝ) ≤ (t:ℝ) := (div_le_iff₀ hm').2 (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hd)]
    dsimp [θ]; field_simp
  have hb : |(t:ℝ)-(gridNode m (k+1):ℝ)| = (1-θ)/(m:ℝ) := by
    rw [gridNode_coe hm (Nat.succ_le_of_lt hk)]
    have hd : (t:ℝ) ≤ ((k+1:ℕ):ℝ)/(m:ℝ) := (le_div_iff₀ hm').2 (by push_cast; linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hd)]
    dsimp [θ]; push_cast; field_simp; ring
  calc
    _ ≤ ‖((1-θ:ℝ):𝕜)*(v t-v (gridNode m k))‖ + ‖(θ:𝕜)*(v t-v (gridNode m (k+1)))‖ := norm_add_le _ _
    _ ≤ (1-θ)*(θ/(m:ℝ)*‖f‖)+θ*((1-θ)/(m:ℝ)*‖f‖) := by
      rw [norm_mul,norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg (sub_nonneg.mpr hθ₁),abs_of_nonneg hθ₀]
      have ha' := norm_volterra_sub_apply_le f (gridNode m k) t
      have hb' := norm_volterra_sub_apply_le f (gridNode m (k+1)) t
      rw [ha] at ha'; rw [hb] at hb'
      exact add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left hb' hθ₀)
    _ ≤ _ := by
      have hs : 2*θ*(1-θ) ≤ 1/2 := by nlinarith [sq_nonneg (θ-1/2)]
      calc
        _ = (2*θ*(1-θ)/(m:ℝ))*‖f‖ := by ring
        _ ≤ ((1/2)/(m:ℝ))*‖f‖ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hm'.le) (norm_nonneg _)
        _ = _ := by ring

theorem volterraGrid_error_upper (m : ℕ) (hm : 0<m) :
    ‖volterra 𝕜-volterraGrid (𝕜 := 𝕜) m‖ ≤ 1/(2*(m:ℝ)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  exact volterraGrid_point_error m hm f

/-- Actual piecewise linear test function, constant outside its transition interval. -/
def volterraRampReal (c δ : ℝ) (s : ℝ) : ℝ :=
  max (-1) (min 1 ((c-s)/δ))

theorem continuous_volterraRampReal (c δ : ℝ) : Continuous (volterraRampReal c δ) := by
  unfold volterraRampReal
  fun_prop

theorem volterraRampReal_left {c δ s : ℝ} (hδ : 0<δ) (hs : s ≤ c-δ) :
    volterraRampReal c δ s = 1 := by
  have hs' : 1 ≤ (c-s)/δ := (le_div_iff₀ hδ).2 (by linarith)
  simp [volterraRampReal,min_eq_left hs']

theorem volterraRampReal_right {c δ s : ℝ} (hδ : 0<δ) (hs : c+δ ≤ s) :
    volterraRampReal c δ s = -1 := by
  have hs' : (c-s)/δ ≤ -1 := (div_le_iff₀ hδ).2 (by linarith)
  simp [volterraRampReal,max_eq_left ((min_le_right _ _).trans hs')]

theorem volterraRampReal_middle {c δ s : ℝ} (hδ : 0<δ)
    (hl : c-δ ≤ s) (hr : s ≤ c+δ) :
    volterraRampReal c δ s = (c-s)/δ := by
  have h₁ : -1 ≤ (c-s)/δ := (le_div_iff₀ hδ).2 (by linarith)
  have h₂ : (c-s)/δ ≤ 1 := (div_le_iff₀ hδ).2 (by linarith)
  simp [volterraRampReal,min_eq_right h₂,max_eq_right h₁]

def volterraRamp (c δ : ℝ) : C₁ :=
  ⟨fun s => (volterraRampReal c δ s : 𝕜),by unfold volterraRampReal; fun_prop⟩

theorem volterraRamp_norm {c δ : ℝ} (hδ : 0<δ) (hc : δ<c) :
    ‖volterraRamp (𝕜 := 𝕜) c δ‖ = 1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro s
    change ‖(volterraRampReal c δ s : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal]
    exact abs_le.2 ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · have h := (volterraRamp (𝕜 := 𝕜) c δ).norm_coe_le_norm 0
    change ‖(volterraRampReal c δ 0 : 𝕜)‖ ≤ _ at h
    simpa [volterraRampReal_left hδ (show (0:ℝ)≤c-δ by linarith)] using h

theorem volterraRamp_integral_middle {c δ a b : ℝ} (hδ : 0<δ) (ha : c-δ ≤ a) (hab : a≤b) (hb : b≤c+δ) :
    (∫ s in a..b, volterraRampReal c δ s) = (c*(b-a)-(b^2-a^2)/2)/δ := by
  calc
    _ = ∫ s in a..b, (c-s)/δ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      exact volterraRampReal_middle hδ (ha.trans hs.1) (hs.2.trans hb)
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
        (f := fun _ : ℝ => c) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable a b) (continuous_id.intervalIntegrable a b),
        intervalIntegral.integral_const,smul_eq_mul,integral_id]
      ring

theorem volterraRamp_integrals {c δ : ℝ} (hδ : 0<δ) (hc : δ<c) :
    (∫ s in (0:ℝ)..c, volterraRampReal c δ s) = c-δ/2 ∧
    (∫ s in c..(2*c), volterraRampReal c δ s) = -c+δ/2 := by
  have hcont := continuous_volterraRampReal c δ
  have hleft : (∫ s in (0:ℝ)..(c-δ), volterraRampReal c δ s) = c-δ := by
    calc
      _ = ∫ _ in (0:ℝ)..(c-δ), (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith : (0:ℝ)≤c-δ)] at hs
        exact volterraRampReal_left hδ hs.2
      _ = _ := by simp
  have hright : (∫ s in (c+δ)..(2*c), volterraRampReal c δ s) = -c+δ := by
    calc
      _ = ∫ _ in (c+δ)..(2*c), (-1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (by linarith : c+δ≤2*c)] at hs
        exact volterraRampReal_right hδ hs.1
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (c-δ))
      (hcont.intervalIntegrable (c-δ) c),hleft,
      volterraRamp_integral_middle hδ le_rfl (by linarith) (by linarith)]
    field_simp; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable c (c+δ))
      (hcont.intervalIntegrable (c+δ) (2*c)),hright,
      volterraRamp_integral_middle hδ (by linarith) (by linarith) le_rfl]
    field_simp; ring

theorem volterraRamp_value_eq {c δ : ℝ} (t : I) :
    volterra 𝕜 (volterraRamp c δ) t = ((∫ s in (0:ℝ)..(t:ℝ), volterraRampReal c δ s : ℝ):𝕜) := by
  rw [volterra_apply,← RCLike.intervalIntegral_ofReal]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  change volterraRamp (𝕜 := 𝕜) c δ (projIcc 0 1 zero_le_one s) = _
  rw [projIcc_of_mem zero_le_one ⟨hs.1,hs.2.trans t.property.2⟩]
  rfl

/-- Midpoint error equals exactly c-δ/2 for the original continuous ramp.
Math Workspace anchor: h-d6e22cc29927eec1 Volterra网格误差的解 -/
theorem volterraGrid_ramp_midpoint (m : ℕ) (hm : 0<m) {δ : ℝ}
    (hδ : 0<δ) (hδc : δ<1/(2*(m:ℝ))) :
    let c : ℝ := 1/(2*(m:ℝ))
    let t : I := projIcc 0 1 zero_le_one c
    let f : C₁ := volterraRamp c δ
    (volterra 𝕜-volterraGrid (𝕜 := 𝕜) m) f t = ((c-δ/2:ℝ):𝕜) := by
  let c : ℝ := 1/(2*(m:ℝ))
  let t : I := projIcc 0 1 zero_le_one c
  let f : C₁ := volterraRamp c δ
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hc0 : 0<c := by dsimp [c]; positivity
  have hc1 : 2*c≤1 := by dsimp [c]; rw [show 2*(1/(2*(m:ℝ))) = 1/(m:ℝ) by field_simp]; exact (div_le_one hm').2 hm1
  have htc : (t:ℝ)=c := by unfold t; rw [projIcc_of_mem zero_le_one ⟨hc0.le,by linarith⟩]
  have hnode0 : (gridNode m 0:ℝ)=0 := by rw [gridNode_coe hm (Nat.zero_le m)]; simp
  have hnode1 : (gridNode m 1:ℝ)=2*c := by
    rw [gridNode_coe hm hm]; dsimp [c]; push_cast; field_simp
  have hmc : (m:ℝ)*c=1/2 := by dsimp [c]; field_simp
  obtain ⟨ha,hb⟩ := volterraRamp_integrals hδ hδc
  have htval : volterra 𝕜 f t = ((c-δ/2:ℝ):𝕜) := by
    rw [volterraRamp_value_eq,htc,ha]
  have h0 : volterra 𝕜 f (gridNode m 0)=0 := by rw [volterraRamp_value_eq,hnode0]; simp
  have h1 : volterra 𝕜 f (gridNode m 1)=0 := by
    rw [volterraRamp_value_eq,hnode1,← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_volterraRampReal c δ).intervalIntegrable 0 c)
      ((continuous_volterraRampReal c δ).intervalIntegrable c (2*c)),ha,hb]
    push_cast; ring
  have hi := gridInterpolation_on_cell m 0 hm (volterra 𝕜 f) t (by rw [htc,hmc]; norm_num) (by rw [htc,hmc]; norm_num)
  change volterra 𝕜 f t-gridInterpolation m (volterra 𝕜 f) t = _
  rw [hi,h0,h1,mul_zero,mul_zero,zero_add,sub_zero,htval]

/-- Sharp norm lower bound by arbitrarily thin, continuous ramps. -/
theorem volterraGrid_error_lower (m : ℕ) (hm : 0<m) :
    1/(2*(m:ℝ)) ≤ ‖volterra 𝕜-volterraGrid (𝕜 := 𝕜) m‖ := by
  let c : ℝ := 1/(2*(m:ℝ))
  have hc : 0<c := by dsimp [c]; positivity
  by_contra! hbad
  let B : C₁ →L[𝕜] C₁ := volterra 𝕜-volterraGrid m
  have hbad' : ‖B‖<c := hbad
  let δ := min (c/2) (c-‖B‖)
  have hδ : 0<δ := lt_min (by positivity) (sub_pos.mpr hbad')
  have hδc : δ<c := (min_le_left _ _).trans_lt (by linarith)
  let f : C₁ := volterraRamp c δ
  let t : I := projIcc 0 1 zero_le_one c
  have hv : B f t = ((c-δ/2:ℝ):𝕜) := volterraGrid_ramp_midpoint (𝕜 := 𝕜) m hm hδ hδc
  have hn := (B f).norm_coe_le_norm t
  rw [hv,RCLike.norm_ofReal,abs_of_nonneg (by linarith)] at hn
  have hop := B.le_opNorm f
  rw [show ‖f‖=1 from volterraRamp_norm hδ hδc,mul_one] at hop
  have hd := min_le_right (c/2) (c-‖B‖)
  linarith [hn.trans hop]

/-- Exact operator-norm grid error, with genuine finite rank and compactness.
Math Workspace anchor: h-235bb327146a81a9 Volterra网格误差 -/
theorem volterraGrid_error_exact (m : ℕ) (hm : 0<m) :
    ‖volterra 𝕜-volterraGrid (𝕜 := 𝕜) m‖ = 1/(2*(m:ℝ)) :=
  le_antisymm (volterraGrid_error_upper m hm) (volterraGrid_error_lower m hm)

theorem volterraGrid_tendsto_norm :
    Tendsto (fun n : ℕ => ‖volterraGrid (𝕜 := 𝕜) (n+1)-volterra 𝕜‖) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1/2:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 ((1/2:ℝ)*0)) :=
    tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at h
  apply h.congr
  intro n
  rw [← ContinuousLinearMap.opNorm_neg,neg_sub,volterraGrid_error_exact (n+1) (Nat.succ_pos n)]
  push_cast
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  field_simp

/-- Math Workspace anchor: h-235bb327146a81a9 Volterra网格误差 -/
theorem volterraGrid_compact :
    IsCompactOperator (volterra 𝕜) ∧
    ∀ m : ℕ, 0<m →
      FiniteDimensional 𝕜 (LinearMap.range (volterraGrid (𝕜 := 𝕜) m).toLinearMap) ∧
      ‖volterra 𝕜-volterraGrid (𝕜 := 𝕜) m‖ = 1/(2*(m:ℝ)) := by
  refine ⟨?_,fun m hm => ⟨(volterraGrid_rank m).1,volterraGrid_error_exact m hm⟩⟩
  exact (compactOperator_normLimit (volterra 𝕜) (fun n => volterraGrid (n+1)) volterraGrid_tendsto_norm).2
    (fun n => (volterraGrid_rank (n+1)).1)

end MathLibrary.FunctionalAnalysis
