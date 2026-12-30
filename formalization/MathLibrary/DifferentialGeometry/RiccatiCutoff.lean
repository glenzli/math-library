import MathLibrary.DifferentialGeometry.SasakiAngle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace MathLibrary.DifferentialGeometry.RiccatiCutoff

noncomputable section

/-- The actual hyperbolic cotangent, in the ordinary real hyperbolic
functions. -/
def coth (x : ℝ) : ℝ := Real.cosh x/Real.sinh x

/-- Math Workspace anchor: h-e4eede590aa09a66
The precise upper bound on the finite-endpoint Riccati slope error in (33.5).
This is the hyperbolic expression from the text, not an assigned error. -/
def slopeBound (a T : ℝ) : ℝ := a*(coth (a*T)-1)

def cutoff (a ε : ℝ) : ℝ := Real.log (1+2*a/ε)/(2*a)

theorem exp_twice_pos {a T : ℝ} (ha : 0<a) (hT : 0<T) :
    0<Real.exp (2*a*T)-1 := by
  have H : Real.exp 0 < Real.exp (2*a*T) :=
    Real.exp_lt_exp.mpr (by positivity)
  rw [Real.exp_zero] at H
  linarith

theorem cutoff_pos {a ε : ℝ} (ha : 0<a) (hε : 0<ε) :
    0<cutoff a ε := by
  unfold cutoff
  apply div_pos
  · apply Real.log_pos
    have H : 0<2*a/ε := by positivity
    linarith
  · positivity

/-- The actual hyperbolic identity used in the paired solution. -/
theorem slopeBound_exp {a T : ℝ} (ha : 0<a) (hT : 0<T) :
    slopeBound a T=2*a/(Real.exp (2*a*T)-1) := by
  have he : Real.exp (a*T)≠0 := (Real.exp_pos _).ne'
  have hD : Real.exp (2*a*T)-1≠0 := (exp_twice_pos ha hT).ne'
  have he2 : Real.exp (2*a*T)=Real.exp (a*T)*Real.exp (a*T) := by
    rw [show 2*a*T=a*T+a*T by ring,Real.exp_add]
  rw [he2] at hD
  have hD2 : -1+Real.exp (a*T)^2≠0 := by
    convert hD using 1; ring
  have hs : Real.exp (a*T)-(Real.exp (a*T))⁻¹≠0 := by
    intro H
    apply hD
    have HH : Real.exp (a*T)*(Real.exp (a*T)-(Real.exp (a*T))⁻¹)=
        Real.exp (a*T)*Real.exp (a*T)-1 := by
      rw [mul_sub,mul_inv_cancel₀ he]
    rw [H,mul_zero] at HH
    exact HH.symm
  rw [slopeBound,coth,Real.cosh_eq,Real.sinh_eq,Real.exp_neg,he2]
  field_simp [he,hD,hs,hD2]
  ring_nf
  field_simp [hD2]
  ring

theorem slopeBound_pos {a T : ℝ} (ha : 0<a) (hT : 0<T) :
    0<slopeBound a T := by
  rw [slopeBound_exp ha hT]
  exact div_pos (by positivity) (exp_twice_pos ha hT)

/-- For the actual comparison bound itself the stated sufficient time is
even the exact threshold. The exercise does not assert that it is necessary
for the individual true Riccati error. -/
theorem bound_iff_cutoff {a ε T : ℝ} (ha : 0<a) (hε : 0<ε) (hT : 0<T) :
    slopeBound a T≤ε ↔ cutoff a ε≤T := by
  have hd := exp_twice_pos ha hT
  have h2 : 0<2*a := by positivity
  have harg : 0<1+2*a/ε := by positivity
  rw [slopeBound_exp ha hT,div_le_iff₀ hd,cutoff,div_le_iff₀ h2]
  constructor
  · intro H
    have hh : 2*a/ε≤Real.exp (2*a*T)-1 :=
      (div_le_iff₀ hε).mpr (by nlinarith)
    have hx : 1+2*a/ε≤Real.exp (2*a*T) := by linarith
    have Hlog := (Real.log_le_iff_le_exp harg).mpr hx
    linarith
  · intro H
    have Hlog : Real.log (1+2*a/ε)≤2*a*T := by linarith
    have hx := (Real.log_le_iff_le_exp harg).mp Hlog
    have hh : 2*a/ε≤Real.exp (2*a*T)-1 := by linarith
    have hh' := (div_le_iff₀ hε).mp hh
    nlinarith

theorem bound_at_cutoff {a ε : ℝ} (ha : 0<a) (hε : 0<ε) :
    slopeBound a (cutoff a ε)=ε := by
  have h2 : 0<2*a := by positivity
  have harg : 0<1+2*a/ε := by positivity
  have hT := cutoff_pos ha hε
  have heq : 2*a*cutoff a ε=Real.log (1+2*a/ε) := by
    unfold cutoff
    field_simp [ne_of_gt h2]
  rw [slopeBound_exp ha hT,heq,Real.exp_log harg]
  have H : 1+2*a/ε-1=2*a/ε := by ring
  rw [H]
  field_simp [ne_of_gt ha,ne_of_gt hε]

/-- Exact logical use of the preceding theorem's bound (33.5). If the finite
and limiting slopes obey that inequality, no assumption about an individual
trajectory or constancy of curvature is added. -/
theorem slope_error {a ε T finite limit : ℝ} (ha : 0<a) (hε : 0<ε)
    (hT : cutoff a ε≤T) (hleft : 0≤limit-finite)
    (hbound : limit-finite≤slopeBound a T) :
    |limit-finite|≤ε := by
  have ht : 0<T := lt_of_lt_of_le (cutoff_pos ha hε) hT
  rw [abs_of_nonneg hleft]
  exact le_trans hbound ((bound_iff_cutoff ha hε ht).mpr hT)

/-- The original estimate is independent of starting unit direction:
arbitrary families of actual finite and limiting Riccati slopes satisfying
(33.5) all meet the prescribed error at this single time and every later
time. -/
theorem direction_uniform {D : Type*} (finite : ℝ→D→ℝ) (limit : D→ℝ)
    {a ε : ℝ} (ha : 0<a) (hε : 0<ε)
    (h33 : ∀ T : ℝ, 0<T → ∀ x : D,
      0≤limit x-finite T x ∧ limit x-finite T x≤slopeBound a T) :
    ∀ T : ℝ, cutoff a ε≤T → ∀ x : D, |limit x-finite T x|≤ε := by
  intro T hT x
  have ht : 0<T := lt_of_lt_of_le (cutoff_pos ha hε) hT
  exact slope_error ha hε hT (h33 T ht x).1 (h33 T ht x).2

end
end MathLibrary.DifferentialGeometry.RiccatiCutoff
