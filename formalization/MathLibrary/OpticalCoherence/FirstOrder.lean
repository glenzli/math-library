import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def cross (μ : Measure Ω) (f g : Ω → ℂ) : ℂ :=
  ∫ x, conj (f x) * g x ∂μ

def intensity (μ : Measure Ω) (f : Ω → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂μ

def phase (φ : ℝ) : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

def combined (f g : Ω → ℂ) (z : ℂ) (x : Ω) : ℂ := f x + z * g x

private theorem scalar_inner (a b : ℂ) : inner ℂ a b = conj a * b := by
  rw [RCLike.inner_apply, mul_comm]

/-- Math Workspace anchor: h-040d7da291dd9a3e。交叉积分的可积性。 -/
theorem cross_integrable {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [scalar_inner, hx, hy]

theorem intensity_integrable {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.1).mp hf

theorem cross_eq_inner {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cross μ f g = inner ℂ (hf.toLp f) (hg.toLp g) := by
  rw [cross, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [scalar_inner, hx, hy]

theorem cross_self (f : Ω → ℂ) : cross μ f f = (intensity μ f : ℂ) := by
  simp_rw [cross, Complex.conj_mul', ← Complex.ofReal_pow, intensity]
  exact integral_complex_ofReal

theorem intensity_eq_norm_sq {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    intensity μ f = ‖hf.toLp f‖ ^ 2 := by
  have h := cross_eq_inner hf hf
  rw [cross_self, inner_self_eq_norm_sq_to_K] at h
  simpa [pow_two, Complex.mul_re] using congrArg Complex.re h

theorem intensity_nonneg (f : Ω → ℂ) : 0 ≤ intensity μ f :=
  integral_nonneg fun _ => sq_nonneg _

theorem intensity_eq_zero_iff {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    intensity μ f = 0 ↔ f =ᵐ[μ] 0 := by
  rw [intensity_eq_norm_sq hf, pow_eq_zero_iff two_ne_zero, norm_eq_zero,
    Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨hf.coeFn_toLp.symm.trans, hf.coeFn_toLp.trans⟩

theorem combined_memLp {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (z : ℂ) :
    MemLp (combined f g z) 2 μ :=
  hf.add (hg.const_smul z)

theorem toLp_combined {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (z : ℂ) :
    (combined_memLp hf hg z).toLp (combined f g z) = hf.toLp f + z • hg.toLp g := by
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  filter_upwards [Lp.coeFn_add (hf.toLp f) (z • hg.toLp g), Lp.coeFn_smul z (hg.toLp g),
    hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy hfx hgx
  simp only [combined, hx, Pi.add_apply, hy, hfx, Pi.smul_apply, hgx, smul_eq_mul]

theorem norm_phase (φ : ℝ) : ‖phase φ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ

theorem combined_intensity {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (z : ℂ) :
    intensity μ (combined f g z) =
      intensity μ f + ‖z‖ ^ 2 * intensity μ g + 2 * (z * cross μ f g).re := by
  have H := cross_eq_inner (combined_memLp hf hg z) (combined_memLp hf hg z)
  rw [cross_self, toLp_combined hf hg z, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    ← cross_eq_inner hf hf, ← cross_eq_inner hf hg, ← cross_eq_inner hg hf,
    ← cross_eq_inner hg hg, cross_self, cross_self] at H
  have hsymm : cross μ g f = conj (cross μ f g) := by
    rw [cross_eq_inner hf hg, cross_eq_inner hg hf, inner_conj_symm]
  have Hz : conj z * (z * (intensity μ g : ℂ)) =
      ((‖z‖ ^ 2 * intensity μ g : ℝ) : ℂ) := by
    rw [← mul_assoc, Complex.conj_mul']; norm_cast
  rw [hsymm, Hz, ← map_mul] at H
  have Hr := congrArg Complex.re H
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at Hr
  linarith

/-- Math Workspace anchor: h-040d7da291dd9a3e。平均强度公式与实际可积性。 -/
theorem mean_fringe {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (φ : ℝ) :
    Integrable (fun x => ‖combined f g (phase φ) x‖ ^ 2) μ ∧
      intensity μ (combined f g (phase φ)) =
        intensity μ f + intensity μ g + 2 * (phase φ * cross μ f g).re := by
  refine ⟨intensity_integrable (combined_memLp hf hg _), ?_⟩
  rw [combined_intensity hf hg, norm_phase]; ring

/-- Math Workspace anchor: h-98f112d643a35140。Cauchy–Schwarz 相干上界。 -/
theorem coherence_bound {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖cross μ f g‖ ^ 2 ≤ intensity μ f * intensity μ g := by
  rw [cross_eq_inner hf hg, intensity_eq_norm_sq hf, intensity_eq_norm_sq hg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

/-- Math Workspace anchor: h-98f112d643a35140。零强度第一臂的退化情形。 -/
theorem cross_zero_of_intensity_zero_left {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hz : intensity μ f = 0) : f =ᵐ[μ] 0 ∧ cross μ f g = 0 := by
  refine ⟨(intensity_eq_zero_iff hf).mp hz, ?_⟩
  have hc := coherence_bound hf hg
  rw [hz, zero_mul] at hc
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (cross μ f g)])

/-- Math Workspace anchor: h-98f112d643a35140。零强度第二臂的退化情形。 -/
theorem cross_zero_of_intensity_zero_right {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hz : intensity μ g = 0) : g =ᵐ[μ] 0 ∧ cross μ f g = 0 := by
  refine ⟨(intensity_eq_zero_iff hg).mp hz, ?_⟩
  have hc := coherence_bound hf hg
  rw [hz, mul_zero] at hc
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (cross μ f g)])

private theorem toLp_eq_smul_iff {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℂ) :
    hg.toLp g = c • hf.toLp f ↔ g =ᵐ[μ] (fun x => c * f x) := by
  have h : (fun x => (c • hf.toLp f) x) =ᶠ[ae μ] fun x => c * f x := by
    filter_upwards [Lp.coeFn_smul c (hf.toLp f), hf.coeFn_toLp] with x hx hfx
    simp only [hx, Pi.smul_apply, hfx, smul_eq_mul]
  constructor
  · intro e
    have he := hg.coeFn_toLp
    rw [e] at he
    exact he.symm.trans h
  · intro e
    exact Lp.ext (hg.coeFn_toLp.trans (e.trans h.symm))

/-- Math Workspace anchor: h-98f112d643a35140。正强度相干上界的等号条件。 -/
theorem coherence_equality_iff {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : 0 < intensity μ f) (h2 : 0 < intensity μ g) :
    ‖cross μ f g‖ ^ 2 = intensity μ f * intensity μ g ↔
      ∃ c : ℂ, c ≠ 0 ∧ g =ᵐ[μ] (fun x => c * f x) := by
  have hx : hf.toLp f ≠ 0 := by
    intro e
    rw [intensity_eq_norm_sq hf, e, norm_zero] at h1
    norm_num at h1
  have hy : hg.toLp g ≠ 0 := by
    intro e
    rw [intensity_eq_norm_sq hg, e, norm_zero] at h2
    norm_num at h2
  rw [cross_eq_inner hf hg, intensity_eq_norm_sq hf, intensity_eq_norm_sq hg,
    ← mul_pow, sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    norm_inner_eq_norm_iff hx hy]
  simp only [toLp_eq_smul_iff hf hg]

/-- Math Workspace anchor: h-98f112d643a35140。确定等号时的复比例。 -/
theorem proportional_coefficient {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h1 : 0 < intensity μ f) {c : ℂ} (h : g =ᵐ[μ] fun x => c * f x) :
    c = cross μ f g / (intensity μ f : ℂ) := by
  rw [cross_eq_inner hf hg, (toLp_eq_smul_iff hf hg c).mpr h, inner_smul_right,
    ← cross_eq_inner hf hf, cross_self]
  have ne : (intensity μ f : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h1)
  exact (mul_div_cancel_right₀ c ne).symm

def fringe (S : ℝ) (γ : ℂ) (φ : ℝ) : ℝ := S + 2 * (phase φ * γ).re

theorem fringe_cos (S : ℝ) (γ : ℂ) (φ : ℝ) :
    fringe S γ φ = S + 2 * ‖γ‖ * Real.cos (φ + γ.arg) := by
  have hre (t : ℝ) : (phase t).re = Real.cos t := by
    simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hp (a b : ℝ) : phase a * phase b = phase (a + b) := by
    rw [phase, phase, phase, ← Complex.exp_add, Complex.ofReal_add, add_mul]
  have hg : γ = (‖γ‖ : ℂ) * phase γ.arg := (Complex.norm_mul_exp_arg_mul_I γ).symm
  rw [fringe, show phase φ * γ = (‖γ‖ : ℂ) * phase (φ + γ.arg) from by
    calc
      _ = phase φ * ((‖γ‖ : ℂ) * phase γ.arg) := congrArg (phase φ * ·) hg
      _ = (‖γ‖ : ℂ) * (phase φ * phase γ.arg) := by ring
      _ = _ := by rw [hp]]
  simp [Complex.mul_re, hre, mul_assoc]

theorem fringe_extrema (S : ℝ) (γ : ℂ) :
    IsGreatest (Set.range (fringe S γ)) (S + 2 * ‖γ‖) ∧
      IsLeast (Set.range (fringe S γ)) (S - 2 * ‖γ‖) := by
  have hn : 0 ≤ 2 * ‖γ‖ := by positivity
  constructor
  · constructor
    · exact ⟨-γ.arg, by simp [fringe_cos]⟩
    · rintro x ⟨φ, rfl⟩
      rw [fringe_cos]
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (φ + γ.arg)) hn]
  · constructor
    · refine ⟨Real.pi - γ.arg, ?_⟩
      rw [fringe_cos, sub_add_cancel, Real.cos_pi]
      ring
    · rintro x ⟨φ, rfl⟩
      rw [fringe_cos]
      nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (φ + γ.arg)) hn]

theorem fringe_extremizer_phases (S : ℝ) (γ : ℂ) (φ : ℝ) :
    (fringe S γ φ = S + 2 * ‖γ‖ ↔
      γ = 0 ∨ ∃ k : ℤ, φ = -γ.arg + (k : ℝ) * (2 * Real.pi)) ∧
    (fringe S γ φ = S - 2 * ‖γ‖ ↔
      γ = 0 ∨ ∃ k : ℤ, φ = Real.pi - γ.arg + (k : ℝ) * (2 * Real.pi)) := by
  by_cases hz : γ = 0
  · simp [hz, fringe]
  · have hn : 0 < ‖γ‖ := norm_pos_iff.mpr hz
    rw [fringe_cos]
    simp only [hz, false_or]
    constructor
    · have he : (S + 2 * ‖γ‖ * Real.cos (φ + γ.arg) = S + 2 * ‖γ‖) ↔
          Real.cos (φ + γ.arg) = 1 := by
        constructor <;> intro h <;> nlinarith
      rw [he, Real.cos_eq_one_iff]
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩
    · have he : (S + 2 * ‖γ‖ * Real.cos (φ + γ.arg) = S - 2 * ‖γ‖) ↔
          Real.cos (φ + γ.arg - Real.pi) = 1 := by
        rw [Real.cos_sub_pi]
        constructor <;> intro h <;> nlinarith
      rw [he, Real.cos_eq_one_iff]
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

def min_intensity (a b : ℝ) (g : ℂ) : ℝ := a + b - 2 * ‖g‖
def max_intensity (a b : ℝ) (g : ℂ) : ℝ := a + b + 2 * ‖g‖

/-- The division is only asserted to describe visibility under the source's positive-denominator
hypothesis. It does not assign physical visibility at zero total intensity. -/
def visibility (a b : ℝ) (g : ℂ) : ℝ :=
  (max_intensity a b g - min_intensity a b g) /
    (max_intensity a b g + min_intensity a b g)

/-- Math Workspace anchor: h-51a43c0c93c35fbb。最暗强度的两项余量。 -/
theorem dark_remainder {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℂ) :
    min_intensity a b g =
      (Real.sqrt a - Real.sqrt b) ^ 2 + 2 * (Real.sqrt (a * b) - ‖g‖) := by
  rw [min_intensity, Real.sqrt_mul ha, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  ring

/-- Math Workspace anchor: h-51a43c0c93c35fbb。可见度的强度和相干分解。 -/
theorem visibility_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℂ) :
    visibility a b g =
      (2 * Real.sqrt (a * b) / (a + b)) * ‖g / (Real.sqrt (a * b) : ℂ)‖ ∧
    2 * Real.sqrt (a * b) / (a + b) ≤ 1 ∧
    (2 * Real.sqrt (a * b) / (a + b) = 1 ↔ a = b) := by
  have hs : 0 < a + b := add_pos ha hb
  have hab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha hb)
  have H : a + b - 2 * Real.sqrt (a * b) = (Real.sqrt a - Real.sqrt b) ^ 2 := by
    rw [Real.sqrt_mul ha.le, sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]; ring
  have hV : visibility a b g = 2 * ‖g‖ / (a + b) := by
    unfold visibility max_intensity min_intensity
    field_simp [ne_of_gt hs]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hab]
    field_simp [ne_of_gt hs, ne_of_gt hab]
  · rw [div_le_iff₀ hs]; nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  · rw [div_eq_iff (ne_of_gt hs), one_mul]
    constructor
    · intro h
      have h2 : Real.sqrt a = Real.sqrt b := by
        have h0 : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by linarith
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    · rintro rfl
      rw [Real.sqrt_mul ha.le]
      nlinarith [Real.sq_sqrt ha.le]

/-- Math Workspace anchor: h-51a43c0c93c35fbb。可见度区间与等号条件。 -/
theorem visibility_bounds_and_equality {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b)
    {g : ℂ} (hc : ‖g‖ ^ 2 ≤ a * b) :
    visibility a b g = 2 * ‖g‖ / (a + b) ∧ 0 ≤ visibility a b g ∧
      visibility a b g ≤ 1 ∧
      (visibility a b g = 1 ↔ min_intensity a b g = 0) ∧
      (min_intensity a b g = 0 ↔
        a = b ∧ 0 < a ∧ 0 < b ∧ ‖g / (Real.sqrt (a * b) : ℂ)‖ = 1) := by
  have hV : visibility a b g = 2 * ‖g‖ / (a + b) := by
    unfold visibility max_intensity min_intensity
    field_simp [ne_of_gt hs]; ring
  have hg : ‖g‖ ≤ Real.sqrt (a * b) := (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha hb)).mpr hc
  have hd := dark_remainder ha hb g
  have hd0 : 0 ≤ min_intensity a b g := by
    rw [hd]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg))
  refine ⟨hV, by rw [hV]; positivity, ?_, ?_, ?_⟩
  · rw [hV, div_le_iff₀ hs, one_mul]
    linarith [show 0 ≤ a + b - 2 * ‖g‖ from hd0]
  · rw [hV, div_eq_iff (ne_of_gt hs), one_mul, min_intensity]; constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by
        have := sq_nonneg (Real.sqrt a - Real.sqrt b)
        linarith [sub_nonneg.mpr hg]
      have hab : Real.sqrt a = Real.sqrt b := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
      have he : a = b := by
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
      have ha' : 0 < a := by linarith
      have hb' : 0 < b := by linarith
      have hp : 0 < Real.sqrt (a * b) := Real.sqrt_pos.2 (mul_pos ha' hb')
      have he' : ‖g‖ = Real.sqrt (a * b) := by linarith
      refine ⟨he, ha', hb', ?_⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, he', div_self (ne_of_gt hp)]
    · rintro ⟨rfl, ha', _, he⟩
      have hp : 0 < Real.sqrt (a * a) := Real.sqrt_pos.2 (mul_pos ha' ha')
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        div_eq_iff (ne_of_gt hp), one_mul] at he
      rw [dark_remainder ha ha, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
        he, sub_self, mul_zero, add_zero]

theorem fringe_re_im (S : ℝ) (g : ℂ) (φ : ℝ) :
    fringe S g φ = S + 2 * g.re * Real.cos φ - 2 * g.im * Real.sin φ := by
  simp [fringe, phase, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Math Workspace anchor: h-60cce9cfcddb413d。三次相位读数和单臂数据不相容。 -/
theorem three_readings {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h0 : intensity μ (combined f g (phase 0)) = 14)
    (hπ : intensity μ (combined f g (phase Real.pi)) = 6)
    (h90 : intensity μ (combined f g (phase (Real.pi / 2))) = 4) :
    intensity μ f + intensity μ g = 10 ∧ cross μ f g = 2 + 3 * Complex.I ∧
      intensity μ (combined f g (phase (3 * Real.pi / 2))) = 16 ∧
      visibility (intensity μ f) (intensity μ g) (cross μ f g) = Real.sqrt 13 / 5 ∧
      ¬ (intensity μ f = 9 ∧ intensity μ g = 1) := by
  have H (φ : ℝ) :
      intensity μ (combined f g (phase φ)) =
        fringe (intensity μ f + intensity μ g) (cross μ f g) φ :=
    (mean_fringe hf hg φ).2
  rw [H, fringe_re_im, Real.cos_zero, Real.sin_zero] at h0
  rw [H, fringe_re_im, Real.cos_pi, Real.sin_pi] at hπ
  rw [H, fringe_re_im, Real.cos_pi_div_two, Real.sin_pi_div_two] at h90
  have hS : intensity μ f + intensity μ g = 10 := by linarith
  have hr : (cross μ f g).re = 2 := by linarith
  have hi : (cross μ f g).im = 3 := by linarith
  have hg' : cross μ f g = 2 + 3 * Complex.I := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hr, hi]
  have hnormsq : ‖cross μ f g‖ ^ 2 = 13 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr, hi]; norm_num
  have hnorm : ‖cross μ f g‖ = Real.sqrt 13 := by
    rw [← hnormsq, Real.sqrt_sq (norm_nonneg _)]
  have hbound := coherence_bound hf hg
  refine ⟨hS, hg', ?_, ?_, ?_⟩
  · rw [H, fringe_re_im, hS, hr, hi, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · have hp : 0 < intensity μ f + intensity μ g := by rw [hS]; norm_num
    rw [(visibility_bounds_and_equality (intensity_nonneg _) (intensity_nonneg _) hp hbound).1,
      hS, hnorm]
    ring
  · rintro ⟨ha, hb⟩
    rw [hnormsq, ha, hb] at hbound
    norm_num at hbound

/-- Math Workspace anchor: h-61a78f2aa1b10dee。实际平均曲线的极值和全部相位。 -/
theorem mean_fringe_extrema {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    let S := intensity μ f + intensity μ g
    let Γ := cross μ f g
    let J (φ : ℝ) := intensity μ (combined f g (phase φ))
    IsGreatest (Set.range J) (S + 2 * ‖Γ‖) ∧ IsLeast (Set.range J) (S - 2 * ‖Γ‖) ∧
      (∀ φ : ℝ, (J φ = S + 2 * ‖Γ‖ ↔ Γ = 0 ∨
        ∃ k : ℤ, φ = -Γ.arg + (k : ℝ) * (2 * Real.pi))) ∧
      (∀ φ : ℝ, (J φ = S - 2 * ‖Γ‖ ↔ Γ = 0 ∨
        ∃ k : ℤ, φ = Real.pi - Γ.arg + (k : ℝ) * (2 * Real.pi))) := by
  have he : (fun φ => intensity μ (combined f g (phase φ))) =
      fringe (intensity μ f + intensity μ g) (cross μ f g) := funext (fun φ => (mean_fringe hf hg φ).2)
  dsimp only
  rw [he]
  refine ⟨(fringe_extrema _ _).1, (fringe_extrema _ _).2, fun φ => ?_, fun φ => ?_⟩
  · rw [congrFun he φ]; exact (fringe_extremizer_phases _ _ φ).1
  · rw [congrFun he φ]; exact (fringe_extremizer_phases _ _ φ).2

end MathLibrary.OpticalCoherence
