import MathLibrary.ComplexAnalysis.PiecewiseC1LineIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Continuous arguments and the winding integral for piecewise smooth closed curves -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter MeasureTheory Real Set intervalIntegral
open scoped Classical Topology

noncomputable section

/-- Math Workspace anchor: h-1c830104f5131276
A continuous real argument of a nonvanishing curve on its closed parameter interval. -/
structure IsContinuousArgumentOn (w : ℝ → ℂ) (a b : ℝ) (θ : ℝ → ℝ) : Prop where
  continuous : ContinuousOn θ (Icc a b)
  avoids_zero : ∀ t ∈ Icc a b, w t ≠ 0
  polar_eq : ∀ t ∈ Icc a b, w t = (‖w t‖ : ℂ) * Complex.exp ((θ t : ℂ) * I)

/-- Math Workspace anchor: h-1c830104f5131276
The endpoint difference of a continuous argument, totalized when there is no argument. -/
def curveArgumentChange (w : ℝ → ℂ) (a b : ℝ) : ℝ :=
  if h : ∃ θ, IsContinuousArgumentOn w a b θ then Classical.choose h b - Classical.choose h a else 0

/-- Math Workspace anchor: h-1c830104f5131276
The net argument change divided by `2 * π`. -/
def curveWindingNumber (w : ℝ → ℂ) (a b : ℝ) : ℝ := curveArgumentChange w a b / (2 * π)

private theorem complex_two_pi_ne_zero : (2 * (π : ℂ)) ≠ 0 :=
  mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)

theorem IsContinuousArgumentOn.sub_eq_initial {w : ℝ → ℂ} {a b : ℝ} {θ φ : ℝ → ℝ}
    (hθ : IsContinuousArgumentOn w a b θ) (hφ : IsContinuousArgumentOn w a b φ) (hab : a ≤ b) :
    EqOn (fun t => θ t - φ t) (fun _ => θ a - φ a) (Icc a b) := by
  let d (t : ℝ) : ℂ := ((θ t - φ t : ℝ) : ℂ) / (2 * π)
  have hd : ContinuousOn d (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn (hθ.continuous.sub hφ.continuous)).div_const _
  have hmap : d '' Icc a b ⊆ range ((↑) : ℤ → ℂ) := by
    rintro _ ⟨t, ht, rfl⟩
    have he : Complex.exp ((θ t : ℂ) * I) = Complex.exp ((φ t : ℂ) * I) :=
      mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr (hθ.avoids_zero t ht))
        ((hθ.polar_eq t ht).symm.trans (hφ.polar_eq t ht))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hnum : ((θ t - φ t : ℝ) : ℂ) * I = (n : ℂ) * (2 * π) * I := by
      push_cast
      linear_combination hn
    exact ⟨n, ((div_eq_iff complex_two_pi_ne_zero).mpr (mul_right_cancel₀ I_ne_zero hnum)).symm⟩
  have hdiscrete : IsTotallyDisconnected (range ((↑) : ℤ → ℂ)) :=
    (Complex.isometry_intCast.isEmbedding.isTotallyDisconnected_range).mpr inferInstance
  have hsub := hdiscrete _ hmap (isPreconnected_Icc.image d hd)
  intro t ht
  have hEq : d t = d a := hsub (mem_image_of_mem d ht) (mem_image_of_mem d ⟨le_rfl, hab⟩)
  exact Complex.ofReal_injective ((div_left_inj' complex_two_pi_ne_zero).mp hEq)

theorem curveArgumentChange_eq {w : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (hab : a ≤ b) (hθ : IsContinuousArgumentOn w a b θ) : curveArgumentChange w a b = θ b - θ a := by
  have h : ∃ φ, IsContinuousArgumentOn w a b φ := ⟨θ, hθ⟩
  rw [curveArgumentChange, dif_pos h]
  have he := (Classical.choose_spec h).sub_eq_initial hθ hab (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  change Classical.choose h b - θ b = Classical.choose h a - θ a at he
  linarith

/-- The integral of the logarithmic velocity from the start of the curve. -/
def curveLogIntegral (w : ℝ → ℂ) (a t : ℝ) : ℂ := ∫ s in a..t, deriv w s / w s

/-- Integrating logarithmic velocity reconstructs the curve after exponentiating. -/
theorem curveLogIntegral_exp {w : ℝ → ℂ} {a b : ℝ} (hw : IsPiecewiseC1CurveOn w a b)
    (hnz : ∀ t ∈ Icc a b, w t ≠ 0) : ContinuousOn (curveLogIntegral w a) (Icc a b) ∧
      ∀ t ∈ Icc a b, w t = w a * Complex.exp (curveLogIntegral w a t) := by
  obtain ⟨hab, ⟨p⟩⟩ := hw
  have hinv : ContinuousOn (fun z : ℂ => z⁻¹) (complexCurveTrace w a b) :=
    continuous_id.continuousOn.inv₀ (fun _ ⟨t, ht, he⟩ => he ▸ hnz t ht)
  have hint : IntervalIntegrable (fun t => deriv w t / w t) volume a b := by
    simpa [div_eq_mul_inv, mul_comm] using (complexLineIntegral_subdivision p hinv).1
  have hL : ContinuousOn (curveLogIntegral w a) (Icc a b) := by
    simpa only [curveLogIntegral, uIcc_of_le hab.le] using
      continuousOn_primitive_interval' hint left_mem_uIcc
  refine ⟨hL, ?_⟩
  let F (t : ℝ) := w t * Complex.exp (-(curveLogIntegral w a t))
  have hF : ContinuousOn F (Icc a b) := p.continuous.mul (Complex.continuous_exp.comp_continuousOn hL.neg)
  have hnode (i : ℕ) (hi : i ≤ p.count) : p.node i ∈ Icc a b := by
    have hlo := p.increasing.monotoneOn (Nat.zero_le p.count) hi (Nat.zero_le i)
    have hhi := p.increasing.monotoneOn hi (mem_Iic.mpr le_rfl) hi
    rw [p.start] at hlo
    rw [p.finish] at hhi
    exact ⟨hlo, hhi⟩
  have hseg (i : ℕ) (hi : i < p.count) : Icc (p.node i) (p.node (i + 1)) ⊆ Icc a b :=
    Icc_subset_Icc (hnode i hi.le).1 (hnode (i + 1) (Nat.succ_le_of_lt hi)).2
  have hpieceDeriv (i : ℕ) (hi : i < p.count) (t : ℝ) (ht : t ∈ Ioo (p.node i) (p.node (i + 1))) :
      HasDerivAt F 0 t := by
    have hcont (x : ℝ) (hx : x ∈ Ioo (p.node i) (p.node (i + 1))) : ContinuousAt (fun s => deriv w s / w s) x := by
      have hcx := (p.smooth i hi).contDiffAt (Icc_mem_nhds hx.1 hx.2)
      exact (hcx.derivWithin (m := 0) (by simp)).continuousAt.div hcx.continuousAt
        (hnz x (hseg i hi (Ioo_subset_Icc_self hx)))
    have ht' : t ∈ Icc a b := hseg i hi (Ioo_subset_Icc_self ht)
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht'.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc_right ht'.2
    have hLt : HasDerivAt (curveLogIntegral w a) (deriv w t / w t) t :=
      integral_hasDerivAt_right (hint.mono_set hsub)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcont t ht) (hcont t ht)
    have hwt := (p.smooth i hi).contDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hwDer := (hwt.differentiableAt (by simp)).hasDerivAt
    convert hwDer.mul hLt.neg.cexp using 1
    field_simp [hnz t ht']
    ring
  have hpiece (i : ℕ) (hi : i < p.count) (t : ℝ) (ht : t ∈ Icc (p.node i) (p.node (i + 1))) :
      F t = F (p.node i) := by
    have hshort : Icc (p.node i) t ⊆ Icc (p.node i) (p.node (i + 1)) := Icc_subset_Icc_right ht.2
    have h := integral_eq_sub_of_hasDerivAt_of_le ht.1 (hF.mono (hshort.trans (hseg i hi)))
      (fun x hx => hpieceDeriv i hi x ⟨hx.1, hx.2.trans_le ht.2⟩)
      (intervalIntegrable_const (c := (0 : ℂ)))
    exact sub_eq_zero.mp (by simpa using h.symm)
  have hprefix (i : ℕ) (hi : i ≤ p.count) (t : ℝ) (ht : t ∈ Icc a (p.node i)) : F t = F a := by
    induction i generalizing t with
    | zero => simpa [p.start] using congrArg F (le_antisymm (p.start ▸ ht.2) ht.1)
    | succ i ih =>
      have hi' : i < p.count := hi
      by_cases hti : t ≤ p.node i
      · exact ih hi'.le t ⟨ht.1, hti⟩
      · exact (hpiece i hi' t ⟨(not_le.mp hti).le, ht.2⟩).trans
          (ih hi'.le _ ⟨(hnode i hi'.le).1, le_rfl⟩)
  intro t ht
  calc
    w t = F t * Complex.exp (curveLogIntegral w a t) := by
      simp [F, Complex.exp_neg, Complex.exp_ne_zero]
    _ = F a * Complex.exp (curveLogIntegral w a t) := by rw [hprefix _ le_rfl t (p.finish.symm ▸ ht)]
    _ = w a * Complex.exp (curveLogIntegral w a t) := by simp [F, curveLogIntegral]

/-- Math Workspace anchor: h-080da942616f8048
Starting with the principal argument at `a` produces a continuous lift on the whole interval. -/
theorem isContinuousArgumentOn_fromLogIntegral {w : ℝ → ℂ} {a b : ℝ} (hw : IsPiecewiseC1CurveOn w a b)
    (hnz : ∀ t ∈ Icc a b, w t ≠ 0) :
    IsContinuousArgumentOn w a b (fun t => Complex.arg (w a) + (curveLogIntegral w a t).im) := by
  obtain ⟨hcont, he⟩ := curveLogIntegral_exp hw hnz
  refine ⟨continuousOn_const.add (Complex.continuous_im.comp_continuousOn hcont), hnz, ?_⟩
  intro t ht
  let L := curveLogIntegral w a t
  have hnorm : ‖w t‖ = ‖w a‖ * Real.exp L.re := by rw [he t ht, norm_mul, Complex.norm_exp]
  have hsplit : Complex.exp L = (Real.exp L.re : ℂ) * Complex.exp ((L.im : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  calc
    w t = w a * Complex.exp L := he t ht
    _ = ((‖w a‖ : ℂ) * Complex.exp (Complex.arg (w a) * I)) *
        ((Real.exp L.re : ℂ) * Complex.exp ((L.im : ℂ) * I)) :=
      congrArg₂ (· * ·) (Complex.norm_mul_exp_arg_mul_I (w a)).symm hsplit
    _ = _ := by
      change _ = (‖w t‖ : ℂ) * Complex.exp (((Complex.arg (w a) + L.im : ℝ) : ℂ) * I)
      rw [hnorm, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring

/-- Math Workspace anchor: h-080da942616f8048
The normalized integral of logarithmic velocity equals the integer winding number. -/
theorem curveWindingNumber_eq_integral {w : ℝ → ℂ} {a b : ℝ} (hw : IsPiecewiseC1CurveOn w a b)
    (hclosed : IsClosedComplexCurveOn w a b) (hnz : ∀ t ∈ Icc a b, w t ≠ 0) :
    ((curveWindingNumber w a b : ℝ) : ℂ) = curveLogIntegral w a b / (2 * π * I) ∧
      ∃ n : ℤ, curveWindingNumber w a b = n := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hw.1.le⟩
  have hb : b ∈ Icc a b := ⟨hw.1.le, le_rfl⟩
  have hexp : Complex.exp (curveLogIntegral w a b) = 1 := by
    apply mul_left_cancel₀ (hnz a ha)
    calc
      _ = w b := ((curveLogIntegral_exp hw hnz).2 b hb).symm
      _ = _ := by simpa only [mul_one] using hclosed.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hΔ : curveArgumentChange w a b = (curveLogIntegral w a b).im := by
    rw [curveArgumentChange_eq hw.1.le (isContinuousArgumentOn_fromLogIntegral hw hnz)]
    simp only [curveLogIntegral, integral_same, Complex.zero_im, add_zero]
    ring
  have him : (curveLogIntegral w a b).im = (n : ℝ) * (2 * π) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hW : curveWindingNumber w a b = n := by
    rw [curveWindingNumber, hΔ, him, mul_div_cancel_right₀ _ (ne_of_gt (by positivity : 0 < 2 * π))]
  exact ⟨by rw [hW, hn, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]; norm_cast, ⟨n, hW⟩⟩

end

end MathLibrary.ComplexAnalysis
