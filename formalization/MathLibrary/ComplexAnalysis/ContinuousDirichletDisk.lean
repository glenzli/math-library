import MathLibrary.ComplexAnalysis.PoissonIntegralHarmonicity
import MathLibrary.ComplexAnalysis.HarmonicMaximumMinimum
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function InnerProductSpace MeasureTheory
open scoped Topology Classical

noncomputable section

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
def dirichletPoissonInterior (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  poissonAngleIntegral (fun t => g (Complex.exp ((t:ℂ)*I))) z

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
def dirichletPoissonSolution (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ ball (0:ℂ) 1 then dirichletPoissonInterior g z else g z

private theorem angle_sphere (t : ℝ) : Complex.exp ((t:ℂ)*I) ∈ sphere (0:ℂ) 1 := by
  simp

private theorem g_angle_continuous {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    Continuous (fun t : ℝ => g (Complex.exp ((t:ℂ)*I))) := by
  rw [← continuousOn_univ]
  exact hg.comp (by fun_prop) (fun t _ => angle_sphere t)

private theorem poisson_kernel_continuous_sphere {z : ℂ} (hz : z ∈ ball 0 1) :
    ContinuousOn (poissonKernel 0 z) (sphere 0 1) := by
  unfold poissonKernel
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro w hw
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have h : w=z := by linear_combination he
  rw [h] at hw
  have hn : ‖z‖=1 := by simpa [mem_sphere_iff_norm] using hw
  have hn' := mem_ball_zero_iff.mp hz
  linarith

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoissonInterior_harmonic {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 1)) :
    HarmonicOnNhd (dirichletPoissonInterior g) (ball 0 1) :=
  poissonAngleIntegral_harmonic ((g_angle_continuous hg).intervalIntegrable _ _)

private theorem dirichlet_circle_average (g : ℂ → ℝ) (z : ℂ) :
    dirichletPoissonInterior g z=Real.circleAverage (poissonKernel 0 z • g) 0 1 := by
  rw [Real.circleAverage_eq_integral_add (-Real.pi)]
  rw [intervalIntegral.integral_comp_add_right (fun t => (poissonKernel 0 z • g) (circleMap 0 1 t)) (-Real.pi)]
  have hh : 2*Real.pi + (-Real.pi)=Real.pi := by ring
  rw [zero_add,hh]
  unfold dirichletPoissonInterior poissonAngleIntegral
  rw [smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change poissonAngleKernel z t * g (Complex.exp ((t:ℂ)*I)) =
    poissonKernel 0 z (circleMap 0 1 t)*g (circleMap 0 1 t)
  simp [circleMap_zero,poissonAngleKernel,poissonKernel,Complex.norm_exp_ofReal_mul_I]

private theorem dirichlet_circle_mass {z : ℂ} (hz : z ∈ ball 0 1) :
    Real.circleAverage (poissonKernel 0 z) 0 1=1 := by
  have h : HarmonicContOnCl (fun _ : ℂ => (1:ℝ)) (ball 0 1) := harmonicContOnCl_const
  have hh := h.circleAverage_poissonKernel_smul hz
  have heq : poissonKernel 0 z • (fun _ : ℂ => (1:ℝ)) = poissonKernel 0 z := by
    ext w
    simp [smul_eq_mul]
  rwa [heq] at hh

private theorem dirichlet_kernel_pos {z w : ℂ} (hz : z ∈ ball 0 1) (hw : w ∈ sphere 0 1) :
    0 ≤ poissonKernel 0 z w := by
  have hn : ‖w‖=1 := by simpa [mem_sphere_iff_norm] using hw
  have ht := mem_ball_zero_iff.mp hz
  have hsq : ‖z‖^2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1)).mpr ht
  rw [poissonKernel]
  simp only [sub_zero,hn,one_pow]
  exact div_nonneg (sub_nonneg.mpr hsq.le) (sq_nonneg _)

private theorem dirichlet_kernel_bound {z w ξ : ℂ} {δ : ℝ}
    (hz : z ∈ ball 0 1) (hw : w ∈ sphere 0 1) (hd : 0 < δ)
    (hnear : ‖z-ξ‖<δ/2) (hfar : δ ≤ ‖w-ξ‖) :
    poissonKernel 0 z w ≤ (1-‖z‖^2)/(δ/2)^2 := by
  have htri : ‖w-ξ‖ ≤ ‖w-z‖+‖z-ξ‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (w-z) (z-ξ)
  have hden : δ/2 ≤ ‖w-z‖ := by linarith
  have hsq : (δ/2)^2 ≤ ‖w-z‖^2 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hden
  have hn : ‖w‖=1 := by simpa [mem_sphere_iff_norm] using hw
  have ht := mem_ball_zero_iff.mp hz
  have hnum : 0 ≤ 1-‖z‖^2 := by
    have hh := (sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1)).mpr ht
    exact sub_nonneg.mpr (by simpa only [one_pow] using hh.le)
  rw [poissonKernel]
  simp only [sub_zero,hn,one_pow]
  exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos (half_pos hd)) hsq

private theorem dirichlet_error_estimate {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1))
    {M ε δ : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hd : 0 < δ)
    (hbound : ∀ w ∈ sphere (0:ℂ) 1, |g w|≤M)
    (hclose : ∀ w ∈ sphere (0:ℂ) 1, ∀ ξ ∈ sphere (0:ℂ) 1,
      ‖w-ξ‖<δ → |g w-g ξ|<ε/2)
    {z ξ : ℂ} (hz : z ∈ ball 0 1) (hξ : ξ ∈ sphere 0 1) (hnear : ‖z-ξ‖<δ/2) :
    |dirichletPoissonInterior g z-g ξ| ≤ ε/2 + ((1-‖z‖^2)/(δ/2)^2)*(2*M) := by
  let K := poissonKernel 0 z
  let f : ℂ → ℝ := fun w => K w*(g w-g ξ)
  let C : ℝ := ((1-‖z‖^2)/(δ/2)^2)*(2*M)
  have hk : ContinuousOn K (sphere 0 1) := poisson_kernel_continuous_sphere hz
  have hki := hk.circleIntegrable (zero_le_one : (0:ℝ)≤1)
  have hkg : CircleIntegrable (K • g) 0 1 := (hk.smul hg).circleIntegrable zero_le_one
  have hgc : CircleIntegrable (g ξ • K) 0 1 := hki.const_smul
  have hfcont : ContinuousOn f (sphere 0 1) := hk.mul (hg.sub continuousOn_const)
  have hfi : CircleIntegrable (fun w => |f w|) 0 1 := hfcont.abs.circleIntegrable zero_le_one
  have hbc : CircleIntegrable (fun w => ε/2*K w+C) 0 1 :=
    ((continuousOn_const.mul hk).add continuousOn_const).circleIntegrable zero_le_one
  have hnum : 0 ≤ 1-‖z‖^2 := by
    have hh := (sq_lt_sq₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1)).mpr (mem_ball_zero_iff.mp hz)
    exact sub_nonneg.mpr (by simpa only [one_pow] using hh.le)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hnum (sq_nonneg _)) (by positivity)
  have hpoint : ∀ w ∈ sphere (0:ℂ) |(1:ℝ)|, |f w|≤ε/2*K w+C := by
    intro w hw
    have hw' : w ∈ sphere (0:ℂ) 1 := by simpa only [abs_one] using hw
    have hK : 0 ≤ K w := dirichlet_kernel_pos hz hw'
    change |K w*(g w-g ξ)|≤ε/2*K w+C
    rw [abs_mul,abs_of_nonneg hK]
    by_cases hn : ‖w-ξ‖<δ
    · have hh := mul_le_mul_of_nonneg_left (hclose w hw' ξ hξ hn).le hK
      linarith
    · have hb := dirichlet_kernel_bound hz hw' hd hnear (le_of_not_gt hn)
      have hgdiff : |g w-g ξ|≤2*M := by
        have ht := norm_sub_le (g w) (g ξ)
        rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at ht
        linarith [hbound w hw',hbound ξ hξ]
      have hh : K w*|g w-g ξ|≤C :=
        mul_le_mul hb hgdiff (abs_nonneg _) (div_nonneg hnum (sq_nonneg _))
      have hh' : 0 ≤ ε/2*K w := mul_nonneg (by positivity) hK
      linarith
  have hmono := Real.circleAverage_mono hfi hbc hpoint
  have hm : Real.circleAverage K 0 1=1 := dirichlet_circle_mass hz
  have hev : f = K • g - g ξ • K := by
    funext w
    change K w*(g w-g ξ)=K w*g w-g ξ*K w
    ring
  have hdiff : Real.circleAverage f 0 1=dirichletPoissonInterior g z-g ξ := by
    rw [hev,Real.circleAverage_sub hkg hgc,Real.circleAverage_smul,hm,dirichlet_circle_average]
    change Real.circleAverage (K • g) 0 1 - g ξ*1 = Real.circleAverage (K • g) 0 1 - g ξ
    rw [mul_one]
  have hmain : Real.circleAverage (fun w => ε/2*K w+C) 0 1=ε/2+C := by
    change Real.circleAverage ((ε/2) • K + fun _ => C) 0 1=ε/2+C
    rw [Real.circleAverage_add (hki.const_smul (a := ε/2)) (circleIntegrable_const C 0 1),
      Real.circleAverage_smul,hm,smul_eq_mul,mul_one,Real.circleAverage_const]
  calc
    _ = |Real.circleAverage f 0 1| := by rw [hdiff]
    _ ≤ Real.circleAverage (fun w => |f w|) 0 1 := Real.abs_circleAverage_le_circleAverage_abs
    _ ≤ _ := hmono.trans_eq hmain

private theorem dirichlet_numerator_bound {z ξ : ℂ} (hz : z ∈ ball 0 1) (hξ : ξ ∈ sphere 0 1) :
    1-‖z‖^2 ≤ 2*‖z-ξ‖ := by
  have hξn : ‖ξ‖=1 := by simpa [mem_sphere_iff_norm] using hξ
  have hh := norm_sub_norm_le ξ z
  rw [hξn,norm_sub_rev] at hh
  have hzn := mem_ball_zero_iff.mp hz
  calc
    1-‖z‖^2 = (1-‖z‖)*(1+‖z‖) := by ring
    _ ≤ (1-‖z‖)*2 := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hzn.le)
    _ ≤ 2*‖z-ξ‖ := by linarith

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoisson_uniform_boundary {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ∀ ε>0, ∃ η>0, η≤1/2 ∧
      (∀ z ∈ ball (0:ℂ) 1, ∀ ξ ∈ sphere (0:ℂ) 1, dist z ξ<η →
        |dirichletPoissonInterior g z-g ξ|<ε) ∧
      (∀ z ∈ sphere (0:ℂ) 1, ∀ ξ ∈ sphere (0:ℂ) 1, dist z ξ<η →
        |g z-g ξ|<ε) := by
  intro ε hε
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hg
  let M := |B|+1
  have hMp : 0<M := by dsimp [M]; positivity
  have hbound : ∀ w ∈ sphere (0:ℂ) 1, |g w|≤M := by
    intro w hw
    have h := hB w hw
    rw [Real.norm_eq_abs] at h
    dsimp [M]
    linarith [le_abs_self B]
  obtain ⟨δ,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0:ℂ) 1).uniformContinuousOn_of_continuous hg) (ε/2) (half_pos hε)
  let η := min (1/2) (min (δ/2) (ε*(δ/2)^2/(8*M)))
  have hη : 0<η := lt_min (by norm_num) (lt_min (half_pos hd) (div_pos (mul_pos hε (sq_pos_of_pos (half_pos hd))) (by positivity)))
  have hδ : η≤δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε' : η≤ε*(δ/2)^2/(8*M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,min_le_left _ _,?_,?_⟩
  · intro z hz ξ hξ hnear
    have hnear' : ‖z-ξ‖<η := by simpa [dist_eq_norm] using hnear
    have hh := dirichlet_error_estimate hg hMp.le hε hd hbound
      (fun w hw ξ hξ h => by simpa [Real.dist_eq] using hclose w hw ξ hξ (by simpa [dist_eq_norm] using h))
      hz hξ (hnear'.trans_le hδ)
    have hn := dirichlet_numerator_bound hz hξ
    have hsmall : ((1-‖z‖^2)/(δ/2)^2)*(2*M)<ε/2 := by
      have hnear'' := hnear'.trans_le hε'
      have hdist : ‖z-ξ‖*(8*M) < ε*(δ/2)^2 :=
        (lt_div_iff₀ (by positivity : 0<8*M)).mp hnear''
      have hp : 0<(δ/2)^2 := sq_pos_of_pos (half_pos hd)
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hp).mpr
      have hm := mul_le_mul_of_nonneg_right hn (show 0≤2*M by positivity)
      nlinarith
    linarith
  · intro z hz ξ hξ hn
    have hδ' : dist z ξ<δ := (hn.trans_le hδ).trans (by linarith)
    have hh := hclose z hz ξ hξ hδ'
    rw [Real.dist_eq] at hh
    linarith

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoissonSolution_interior {g : ℂ → ℝ} {z : ℂ}
    (hz : z ∈ ball 0 1) : dirichletPoissonSolution g z=dirichletPoissonInterior g z :=
  if_pos hz

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoissonSolution_boundary {g : ℂ → ℝ} {z : ℂ}
    (hz : z ∈ sphere 0 1) : dirichletPoissonSolution g z=g z := by
  have hn : ‖z‖=1 := by simpa [mem_sphere_iff_norm] using hz
  unfold dirichletPoissonSolution
  rw [if_neg (show z ∉ ball (0:ℂ) 1 by rw [mem_ball_zero_iff,hn]; exact lt_irrefl _)]

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoissonSolution_harmonic {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 1)) :
    HarmonicOnNhd (dirichletPoissonSolution g) (ball 0 1) := by
  intro z hz
  have he : dirichletPoissonSolution g =ᶠ[𝓝 z] dirichletPoissonInterior g := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact dirichletPoissonSolution_interior hw
  exact (harmonicAt_congr_nhds he).mpr (dirichletPoissonInterior_harmonic hg z hz)

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoissonSolution_continuous {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 1)) :
    ContinuousOn (dirichletPoissonSolution g) (closedBall 0 1) := by
  intro z hz
  by_cases hi : z ∈ ball (0:ℂ) 1
  · exact (dirichletPoissonSolution_harmonic hg z hi).1.continuousAt.continuousWithinAt
  · have hn : z ∈ sphere (0:ℂ) 1 := by
      rw [mem_closedBall] at hz
      rw [mem_ball,not_lt] at hi
      exact mem_sphere.mpr (le_antisymm hz hi)
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨η,hη,_,hinside,hboundary⟩ := dirichletPoisson_uniform_boundary hg ε hε
    refine ⟨η,hη,?_⟩
    intro w hw hdist
    rw [dirichletPoissonSolution_boundary hn,Real.dist_eq]
    by_cases hwi : w ∈ ball (0:ℂ) 1
    · rw [dirichletPoissonSolution_interior hwi]
      exact hinside w hwi z hn hdist
    · have hws : w ∈ sphere (0:ℂ) 1 := by
        rw [mem_closedBall] at hw
        rw [mem_ball,not_lt] at hwi
        exact mem_sphere.mpr (le_antisymm hw hwi)
      rw [dirichletPoissonSolution_boundary hws]
      exact hboundary w hws z hn hdist

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoisson_uniform_radial {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ∀ ε>0, ∃ η>0, ∀ r : ℝ, r ∈ Ioo (1-η) 1 → ∀ ξ ∈ sphere (0:ℂ) 1,
      |dirichletPoissonInterior g ((r:ℂ)*ξ)-g ξ|<ε := by
  intro ε hε
  obtain ⟨η,hη,hη',hinside,_⟩ := dirichletPoisson_uniform_boundary hg ε hε
  refine ⟨η,hη,?_⟩
  intro r hr ξ hξ
  have hrp : 0<r := by linarith [hr.1]
  have hξn : ‖ξ‖=1 := by simpa [mem_sphere_iff_norm] using hξ
  have hrn : ‖(r:ℂ)*ξ‖=r := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrp,hξn,mul_one]
  have hz : (r:ℂ)*ξ ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by rw [hrn]; exact hr.2)
  apply hinside _ hz ξ hξ
  rw [dist_eq_norm]
  have he : (r:ℂ)*ξ-ξ = ((r-1:ℝ):ℂ)*ξ := by push_cast; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hr.2),hξn,mul_one]
  linarith [hr.1]

/-- Math Workspace anchor: h-4bdedcf815419f6a -/
theorem dirichletPoissonSolution_unique {g u : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 1)) (hu : HarmonicOnNhd u (ball 0 1))
    (huc : ContinuousOn u (closedBall 0 1)) (he : EqOn u g (sphere 0 1)) :
    EqOn u (dirichletPoissonSolution g) (closedBall 0 1) := by
  have hcl : closure (ball (0:ℂ) 1)=closedBall 0 1 := closure_ball _ (by norm_num)
  rw [← hcl]
  apply harmonic_eqOn_closure_of_boundary isOpen_ball (isConnected_ball zero_lt_one) isBounded_ball hu
    (dirichletPoissonSolution_harmonic hg)
  · rw [hcl]; exact huc
  · rw [hcl]; exact dirichletPoissonSolution_continuous hg
  · rw [isOpen_ball.frontier_eq,hcl]
    intro z hz
    have hn : z ∈ sphere (0:ℂ) 1 := by
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz.1) (le_of_not_gt (fun h => hz.2 (mem_ball.mpr h))))
    rw [dirichletPoissonSolution_boundary hn]
    exact he hn

end
end MathLibrary.ComplexAnalysis
