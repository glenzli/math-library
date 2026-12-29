import MathLibrary.Dynamics.FlowStability

open Set Filter Metric
open scoped Topology
namespace MathLibrary.Dynamics
noncomputable section

def weightedField (x : ℝ × ℝ) : ℝ × ℝ := (-x.1-4*x.2,x.1-x.2)
def weightedCurve (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (Real.exp (-t)*(x.1*Real.cos (2*t)-2*x.2*Real.sin (2*t)),
   Real.exp (-t)*(x.1/2*Real.sin (2*t)+x.2*Real.cos (2*t)))

def weightedEnergy (c : ℝ) (x : ℝ × ℝ) : ℝ := x.1^2+c*x.2^2

theorem weightedCurve_zero (x : ℝ × ℝ) : weightedCurve x 0=x := by
  ext <;> simp [weightedCurve]

theorem weighted_curve_velocity (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (weightedCurve x) (weightedField (weightedCurve x t)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have ha : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2:ℝ)
  have hc : HasDerivAt (fun s : ℝ => Real.cos (2*s)) (-Real.sin (2*t)*2) t := ha.cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (2*s)) (Real.cos (2*t)*2) t := ha.sin
  have h1 := he.mul ((hc.const_mul x.1).sub (hs.const_mul (2*x.2)))
  have h2 := he.mul ((hs.const_mul (x.1/2)).add (hc.const_mul x.2))
  have hp : HasDerivAt (weightedCurve x)
      (-Real.exp (-t)*(x.1*Real.cos (2*t)-2*x.2*Real.sin (2*t))+
        Real.exp (-t)*(x.1*(-Real.sin (2*t)*2)-2*x.2*(Real.cos (2*t)*2)),
       -Real.exp (-t)*(x.1/2*Real.sin (2*t)+x.2*Real.cos (2*t))+
        Real.exp (-t)*(x.1/2*(Real.cos (2*t)*2)+x.2*(-Real.sin (2*t)*2))) t := h1.prodMk h2
  convert hp using 1
  apply Prod.ext <;> simp [weightedField,weightedCurve] <;> ring

theorem weighted_curve_translate (x : ℝ × ℝ) (s t : ℝ) :
    weightedCurve (weightedCurve x s) t=weightedCurve x (s+t) := by
  have h : -(s+t) = -s + -t := by ring
  have hh : 2*(s+t) = 2*s+2*t := by ring
  apply Prod.ext <;> simp [weightedCurve,h,hh,Real.exp_add,Real.cos_add,Real.sin_add] <;> ring

def weightedFlow : C1LocalFlow (univ : Set (ℝ × ℝ)) weightedField where
  domain := univ
  curve z := weightedCurve z.1 z.2
  open_domain := isOpen_univ
  smooth := by
    have he : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.exp (-z.2)) :=
      Real.contDiff_exp.comp contDiff_snd.neg
    have h1 : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) := contDiff_fst.comp contDiff_fst
    have h2 : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.2) := contDiff_snd.comp contDiff_fst
    have ha : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => 2*z.2) := contDiff_const.mul contDiff_snd
    have hc := Real.contDiff_cos.comp ha
    have hs := Real.contDiff_sin.comp ha
    exact ((he.mul ((h1.mul hc).sub ((contDiff_const.mul h2).mul hs))).prodMk
      (he.mul (((h1.div_const 2).mul hs).add (h2.mul hc)))).contDiffOn
  range_mem := fun _ _ => mem_univ _
  initial_mem := fun _ _ => mem_univ _
  initial := fun x _ => weightedCurve_zero x
  time_ordConnected := by intro x _; simpa using (ordConnected_univ : OrdConnected (univ : Set ℝ))
  velocity := fun x t _ => weighted_curve_velocity x t
  translate_domain := by intro x s _ t; simp
  translate_value := fun x s t _ _ => weighted_curve_translate x s t

theorem weighted_energy_derivative (c : ℝ) {y : ℝ→ℝ×ℝ} {t : ℝ}
    (hy : HasDerivAt y (weightedField (y t)) t) :
    HasDerivAt (fun s => weightedEnergy c (y s))
      (-2*weightedEnergy c (y t)+(2*c-8)*(y t).1*(y t).2) t := by
  have h1 : HasDerivAt (fun s => (y s).1) (weightedField (y t)).1 t := hy.fst
  have h2 : HasDerivAt (fun s => (y s).2) (weightedField (y t)).2 t := hy.snd
  convert (h1.pow 2).add ((h2.pow 2).const_mul c) using 1
  simp [weightedField,weightedEnergy]
  ring

theorem weighted_energy_unique (c : ℝ) :
    (∀ x : ℝ×ℝ, ∀ t : ℝ,
      HasDerivAt (fun s => weightedEnergy c (weightedCurve x s))
        (-2*weightedEnergy c (weightedCurve x t)) t) ↔ c=4 := by
  constructor
  · intro h
    have hh := (weighted_energy_derivative c (weighted_curve_velocity (1,1) 0)).unique (h (1,1) 0)
    rw [weightedCurve_zero] at hh
    norm_num at hh
    linarith
  · rintro rfl x t
    convert weighted_energy_derivative 4 (weighted_curve_velocity x t) using 1
    ring

theorem weighted_energy_exact (x : ℝ×ℝ) (t : ℝ) :
    weightedEnergy 4 (weightedCurve x t)=Real.exp (-2*t)*weightedEnergy 4 x := by
  have ht : -2*t=(-t)+(-t) := by ring
  rw [ht,Real.exp_add]
  unfold weightedEnergy weightedCurve
  dsimp
  have h := Real.sin_sq_add_cos_sq (2*t)
  calc
    _ = (Real.exp (-t)*Real.exp (-t))*(x.1^2+4*x.2^2)*
        (Real.sin (2*t)^2+Real.cos (2*t)^2) := by ring
    _ = _ := by rw [h,mul_one]

theorem weighted_radius_energy (x : ℝ×ℝ) :
    planarRadius x^2 ≤ weightedEnergy 4 x ∧ weightedEnergy 4 x ≤ 4*planarRadius x^2 := by
  have h : planarRadius x^2=x.1^2+x.2^2 := Real.sq_sqrt (by positivity)
  rw [h]
  unfold weightedEnergy
  constructor <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2]

theorem weighted_radius_bounds (x : ℝ×ℝ) (t : ℝ) :
    (1/2:ℝ)*Real.exp (-t)*planarRadius x ≤ planarRadius (weightedCurve x t) ∧
    planarRadius (weightedCurve x t) ≤ 2*Real.exp (-t)*planarRadius x := by
  have hx := weighted_radius_energy x
  have hy := weighted_radius_energy (weightedCurve x t)
  have h := weighted_energy_exact x t
  have ht : -2*t=(-t)+(-t) := by ring
  rw [ht,Real.exp_add] at h
  have he := Real.exp_pos (-t)
  have hp : 0≤planarRadius x := Real.sqrt_nonneg _
  have hq : 0≤planarRadius (weightedCurve x t) := Real.sqrt_nonneg _
  have hL := mul_le_mul_of_nonneg_left hx.1 (show 0≤Real.exp (-t)*Real.exp (-t) by positivity)
  have hU := mul_le_mul_of_nonneg_left hx.2 (show 0≤Real.exp (-t)*Real.exp (-t) by positivity)
  have hl : ((1/2:ℝ)*Real.exp (-t)*planarRadius x)^2 ≤ planarRadius (weightedCurve x t)^2 := by nlinarith
  have hu : planarRadius (weightedCurve x t)^2 ≤ (2*Real.exp (-t)*planarRadius x)^2 := by nlinarith
  exact ⟨(sq_le_sq₀ (by positivity) hq).mp hl,(sq_le_sq₀ hq (by positivity)).mp hu⟩

theorem weighted_radius_positive (x : ℝ×ℝ) (hx : x≠0) : 0<planarRadius x := by
  apply Real.sqrt_pos.2
  by_contra! h
  have h1 : x.1=0 := by nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  have h2 : x.2=0 := by nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  exact hx (Prod.ext h1 h2)

theorem weighted_radius_squared (x : ℝ×ℝ) : planarRadius x^2=weightedEnergy 1 x := by
  unfold weightedEnergy
  rw [show planarRadius x^2=x.1^2+x.2^2 from Real.sq_sqrt (by positivity),one_mul]

theorem weighted_exponent_sharp (x : ℝ×ℝ) (hx : planarRadius x>0) (γ C : ℝ)
    (hb : ∀ t : ℝ, 0≤t → planarRadius (weightedCurve x t) ≤ C*Real.exp (-γ*t)*planarRadius x) : γ≤1 := by
  by_contra! hg
  let t := (2*|C|+1)/(γ-1)
  have ht : 0<t := div_pos (by positivity) (by linarith)
  have h := (weighted_radius_bounds x t).1.trans (hb t ht.le)
  have h1 : (1/2:ℝ)*Real.exp (-t) ≤ C*Real.exp (-γ*t) :=
    le_of_mul_le_mul_right h hx
  have hh := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (γ*t)).le
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add] at hh
  have h₂ : -t+γ*t=(γ-1)*t := by ring
  rw [h₂,show -γ*t+γ*t=0 by ring,Real.exp_zero,mul_one] at hh
  have hprod : (γ-1)*t=2*|C|+1 := by dsimp [t]; field_simp [show γ-1 ≠ 0 by linarith]
  rw [hprod] at hh
  have hlow := Real.add_one_le_exp (2*|C|+1)
  linarith [le_abs_self C]

theorem weighted_initial_growth (h : ℝ) (hh : h≠0) :
    HasDerivAt (fun t => weightedEnergy 1 (weightedCurve (h,-h) t)) (2*h^2) 0 ∧
      0<2*h^2 := by
  refine ⟨?_,by positivity⟩
  convert weighted_energy_derivative 1 (weighted_curve_velocity (h,-h) 0) using 1
  rw [weightedCurve_zero]
  simp [weightedEnergy]
  ring

/-- Math Workspace anchor: h-844537cf0dcafc95
The genuine complete damped rotation, unique weighted quadratic decay,
sharp exponent and initial Euclidean distance-squared growth. -/
theorem weighted_rotation_exercise :
    (∀ c : ℝ, (∀ x : ℝ×ℝ, ∀ t : ℝ,
      HasDerivAt (fun s => weightedEnergy c (weightedCurve x s))
        (-2*weightedEnergy c (weightedCurve x t)) t) ↔ c=4) ∧
    (∀ x t, (x,t)∈weightedFlow.domain ∧
       weightedEnergy 4 (weightedCurve x t)=Real.exp (-2*t)*weightedEnergy 4 x ∧
       (1/2:ℝ)*Real.exp (-t)*planarRadius x ≤ planarRadius (weightedCurve x t) ∧
       planarRadius (weightedCurve x t) ≤ 2*Real.exp (-t)*planarRadius x) ∧
    (∀ x : ℝ×ℝ, x ≠ 0 → ∀ γ C : ℝ,
      (∀ t : ℝ, 0≤t → planarRadius (weightedCurve x t) ≤ C*Real.exp (-γ*t)*planarRadius x) → γ≤1) ∧
    (∀ h : ℝ, h≠0 → HasDerivAt (fun t => weightedEnergy 1 (weightedCurve (h,-h) t)) (2*h^2) 0 ∧ 0<2*h^2) := by
  refine ⟨weighted_energy_unique,?_,fun x hx => weighted_exponent_sharp x (weighted_radius_positive x hx),weighted_initial_growth⟩
  intro x t
  exact ⟨mem_univ _,weighted_energy_exact x t,weighted_radius_bounds x t⟩
end
end MathLibrary.Dynamics
