import MathLibrary.NumericalAnalysis.Quadrature.Filon.Grid.Resonance
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Straightening a phase with no stationary point -/

open Complex Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Filon

noncomputable section

/-- The inverse restricted to the image of the closed interval, with its interior derivative. -/
structure PhaseInverse (φ φ₁ ψ : ℝ → ℝ) (a b : ℝ) : Prop where
  image : φ '' Icc a b = uIcc (φ a) (φ b)
  maps : MapsTo ψ (uIcc (φ a) (φ b)) (Icc a b)
  backward : ∀ x ∈ Icc a b, ψ (φ x) = x
  forward : ∀ y ∈ uIcc (φ a) (φ b), φ (ψ y) = y
  continuous : ContinuousOn ψ (uIcc (φ a) (φ b))
  interior : MapsTo ψ (Ioo (min (φ a) (φ b)) (max (φ a) (φ b))) (Ioo a b)
  derivative : ∀ y ∈ Ioo (min (φ a) (φ b)) (max (φ a) (φ b)),
    HasDerivAt ψ (φ₁ (ψ y))⁻¹ y

private theorem phase_has_one_sign {φ₁ : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cont : ContinuousOn φ₁ (Icc a b)) (nonzero : ∀ x ∈ Icc a b, φ₁ x ≠ 0) :
    (∀ x ∈ Icc a b, 0 < φ₁ x) ∨ (∀ x ∈ Icc a b, φ₁ x < 0) := by
  rcases lt_or_gt_of_ne (nonzero a (left_mem_Icc.mpr ab)) with negative | positive
  · right
    intro x hx
    rcases lt_or_gt_of_ne (nonzero x hx) with correct | other
    · exact correct
    have zero_mem : (0 : ℝ) ∈ Icc (φ₁ a) (φ₁ x) := ⟨negative.le, other.le⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx.1
      (cont.mono (Icc_subset_Icc_right hx.2)) zero_mem
    exact False.elim (nonzero y (Icc_subset_Icc_right hx.2 hy) hy0)
  · left
    intro x hx
    rcases lt_or_gt_of_ne (nonzero x hx) with other | correct
    · have zero_mem : (0 : ℝ) ∈ Icc (φ₁ x) (φ₁ a) := ⟨other.le, positive.le⟩
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1
        (cont.mono (Icc_subset_Icc_right hx.2)) zero_mem
      exact False.elim (nonzero y (Icc_subset_Icc_right hx.2 hy) hy0)
    · exact correct

/-- Math Workspace anchor: h-da41904b107a5f0e
The nonvanishing derivative produces a continuous inverse and determines its interior slope. -/
theorem phase_inverse_exists {φ φ₁ φ₂ : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (smooth : C2OnInterval φ φ₁ φ₂ a b) (nonzero : ∀ x ∈ Icc a b, φ₁ x ≠ 0) :
    ∃ ψ, PhaseInverse φ φ₁ ψ a b := by
  classical
  let S := Icc a b
  let T := uIcc (φ a) (φ b)
  have shape : StrictMonoOn φ S ∨ StrictAntiOn φ S := by
    rcases phase_has_one_sign ab.le smooth.continuous_first nonzero with pos | neg
    · left
      apply strictMonoOn_of_deriv_pos (convex_Icc a b) smooth.continuous_f
      intro x hx
      rw [interior_Icc] at hx
      rw [(smooth.deriv_f x hx).deriv]
      exact pos x (Ioo_subset_Icc_self hx)
    · right
      apply strictAntiOn_of_deriv_neg (convex_Icc a b) smooth.continuous_f
      intro x hx
      rw [interior_Icc] at hx
      rw [(smooth.deriv_f x hx).deriv]
      exact neg x (Ioo_subset_Icc_self hx)
  have ha : a ∈ S := left_mem_Icc.mpr ab.le
  have hb : b ∈ S := right_mem_Icc.mpr ab.le
  have onto : T ⊆ φ '' S := by
    exact (intermediate_value_uIcc (by simpa only [uIcc_of_le ab.le] using smooth.continuous_f)).trans
      (by rw [uIcc_of_le ab.le])
  have into : MapsTo φ S T := by
    intro x hx
    change x ∈ Icc a b at hx
    rcases shape with mono | anti
    · change φ x ∈ uIcc (φ a) (φ b)
      rw [uIcc_of_le (mono ha hb ab).le]
      exact ⟨mono.monotoneOn ha hx hx.1, mono.monotoneOn hx hb hx.2⟩
    · change φ x ∈ uIcc (φ a) (φ b)
      rw [uIcc_of_ge (anti ha hb ab).le]
      exact ⟨anti.antitoneOn hx hb hx.2, anti.antitoneOn ha hx hx.1⟩
  let sub : S → T := fun x => ⟨φ x.val, into x.property⟩
  have sub_injective : Function.Injective sub := by
    have inj : InjOn φ S := shape.elim StrictMonoOn.injOn StrictAntiOn.injOn
    exact fun x y eq => Subtype.ext (inj x.property y.property (congrArg Subtype.val eq))
  have sub_surjective : Function.Surjective sub := by
    intro y
    obtain ⟨x, hx, eq⟩ := onto y.property
    exact ⟨⟨x, hx⟩, Subtype.ext eq⟩
  have continuous_sub : Continuous sub :=
    (continuousOn_iff_continuous_restrict.mp smooth.continuous_f).subtype_mk (fun x => into x.property)
  have compact_S : IsCompact S := isCompact_Icc
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact_S
  let equiv₀ : S ≃ T := Equiv.ofBijective sub ⟨sub_injective, sub_surjective⟩
  let equiv : S ≃ₜ T := Continuous.homeoOfEquivCompactToT2 (f := equiv₀) continuous_sub
  let ψ := fun y : ℝ => if h : y ∈ T then (equiv.symm ⟨y, h⟩).val else a
  have on_range (y : ℝ) (hy : y ∈ T) : ψ y = (equiv.symm ⟨y, hy⟩).val := dif_pos hy
  have into_source : MapsTo ψ T S := fun y hy => by
    rw [on_range y hy]
    exact (equiv.symm ⟨y, hy⟩).property
  have forward (y : ℝ) (hy : y ∈ T) : φ (ψ y) = y := by
    rw [on_range y hy]
    exact congrArg Subtype.val (equiv.apply_symm_apply ⟨y, hy⟩)
  have backward (x : ℝ) (hx : x ∈ S) : ψ (φ x) = x := by
    rw [on_range (φ x) (into hx)]
    exact congrArg Subtype.val (equiv.symm_apply_apply ⟨x, hx⟩)
  have continuous_ψ : ContinuousOn ψ T := by
    apply continuousOn_iff_continuous_restrict.mpr
    have h : T.restrict ψ = (fun y : T => (equiv.symm y).val) :=
      funext fun y => on_range y.val y.property
    rw [h]
    exact continuous_subtype_val.comp equiv.symm.continuous
  have interior (y : ℝ) (hy : y ∈ Ioo (min (φ a) (φ b)) (max (φ a) (φ b))) :
      ψ y ∈ Ioo a b := by
    have hyT : y ∈ T := ⟨hy.1.le, hy.2.le⟩
    have ha_ne : y ≠ φ a := fun h => by
      rcases le_total (φ a) (φ b) with o | o
      · exact (by simpa only [h, min_eq_left o] using hy.1 : φ a < φ a).false
      · exact (by simpa only [h, max_eq_left o] using hy.2 : φ a < φ a).false
    have hb_ne : y ≠ φ b := fun h => by
      rcases le_total (φ a) (φ b) with o | o
      · exact (by simpa only [h, max_eq_right o] using hy.2 : φ b < φ b).false
      · exact (by simpa only [h, min_eq_right o] using hy.1 : φ b < φ b).false
    obtain ⟨L,R⟩ := into_source hyT
    exact ⟨lt_of_le_of_ne L (fun h => ha_ne ((forward y hyT).symm.trans (congrArg φ h.symm))),
      lt_of_le_of_ne R (fun h => hb_ne ((forward y hyT).symm.trans (congrArg φ h)))⟩
  refine ⟨ψ, ⟨subset_antisymm into.image_subset onto, into_source, backward, forward, continuous_ψ,
    interior, ?_⟩⟩
  intro y hy
  have hyT : y ∈ T := ⟨hy.1.le, hy.2.le⟩
  have neighborhood : T ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  have cont := (continuous_ψ y hyT).continuousAt neighborhood
  exact HasDerivAt.of_local_left_inverse cont (smooth.deriv_f (ψ y) (interior y hy))
    (nonzero (ψ y) (into_source hyT))
    (eventually_of_mem neighborhood forward)

/-- The real amplitude after the source's signed change of variable. -/
def straightenedAmplitude (f φ₁ ψ : ℝ → ℝ) (y : ℝ) : ℝ := f (ψ y) / φ₁ (ψ y)

/-- Math Workspace anchor: h-da41904b107a5f0e
The exact substitution, including the reversed orientation when the derivative is negative. -/
theorem straighten_phase_integral {f φ φ₁ φ₂ ψ : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (smooth : C2OnInterval φ φ₁ φ₂ a b) (nonzero : ∀ x ∈ Icc a b, φ₁ x ≠ 0)
    (inverse : PhaseInverse φ φ₁ ψ a b) (hf : ContinuousOn f (Icc a b)) (ω : ℝ) :
    (∫ x in a..b, (f x : ℂ) * wave ω (φ x)) =
      oscillatoryIntegral (straightenedAmplitude f φ₁ ψ) ω (φ a) (φ b) := by
  let amplitude := straightenedAmplitude f φ₁ ψ
  let g := fun y : ℝ => (amplitude y : ℂ) * wave ω y
  have amp_cont : ContinuousOn amplitude (uIcc (φ a) (φ b)) :=
    (hf.comp inverse.continuous inverse.maps).div
      (smooth.continuous_first.comp inverse.continuous inverse.maps)
      (fun _ hy => nonzero _ (inverse.maps hy))
  have g_cont : ContinuousOn g (uIcc (φ a) (φ b)) :=
    (Complex.continuous_ofReal.continuousOn.comp amp_cont (mapsTo_univ _ _)).mul
      (wave_continuous ω).continuousOn
  have g_cont_image : ContinuousOn g (φ '' uIcc a b) := by
    rw [uIcc_of_le ab.le, inverse.image]
    exact g_cont
  have hc := intervalIntegral.integral_deriv_smul_comp'' (g := g)
    (by simpa only [uIcc_of_le ab.le] using smooth.continuous_f)
    (fun x hx => (smooth.deriv_f x
      (by simpa only [min_eq_left ab.le, max_eq_right ab.le] using hx)).hasDerivWithinAt)
    (by simpa only [uIcc_of_le ab.le] using smooth.continuous_first) g_cont_image
  change (∫ x in a..b, (f x : ℂ) * wave ω (φ x)) = ∫ y in φ a..φ b, g y
  rw [← hc]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ab.le] at hx
  change (f x : ℂ) * wave ω (φ x) = (φ₁ x : ℂ) * ((amplitude (φ x) : ℂ) * wave ω (φ x))
  rw [← mul_assoc]
  change (f x : ℂ) * wave ω (φ x) =
    (φ₁ x : ℂ) * (Complex.ofReal (f (ψ (φ x)) / φ₁ (ψ (φ x)))) * wave ω (φ x)
  rw [inverse.backward x hx, ← Complex.ofReal_mul, mul_comm (φ₁ x), div_mul_cancel₀ _ (nonzero x hx)]


/-- Math Workspace anchor: h-da41904b107a5f0e
The changed amplitude is C² on the closed image when the original amplitude is C² and the phase is C³. -/
theorem straightened_amplitude_smooth {f first second φ φ₁ φ₂ φ₃ ψ : ℝ → ℝ} {a b : ℝ}
    (sm : C2OnInterval f first second a b) (phase : C2OnInterval φ φ₁ φ₂ a b)
    (third_continuous : ContinuousOn φ₃ (Icc a b))
    (third_derivative : ∀ x ∈ Ioo a b, HasDerivAt φ₂ (φ₃ x) x)
    (nonzero : ∀ x ∈ Icc a b, φ₁ x ≠ 0) (inverse : PhaseInverse φ φ₁ ψ a b) :
    ∃ first' second',
      C2OnInterval (straightenedAmplitude f φ₁ ψ) first' second' (min (φ a) (φ b)) (max (φ a) (φ b)) := by
  let numerator := fun t => first t * φ₁ t - f t * φ₂ t
  let numerator' := fun t => (second t * φ₁ t + first t * φ₂ t) - (first t * φ₂ t + f t * φ₃ t)
  let denominator := fun t => φ₁ t ^ 2
  let denominator' := fun t => 2 * φ₁ t * φ₂ t
  let q₁ := fun t => numerator t / denominator t
  let q₂ := fun t => (numerator' t * denominator t - numerator t * denominator' t) / denominator t ^ 2
  have numerator_cont : ContinuousOn numerator (Icc a b) :=
    (sm.continuous_first.mul phase.continuous_first).sub (sm.continuous_f.mul phase.continuous_second)
  have numerator'_cont : ContinuousOn numerator' (Icc a b) :=
    ((sm.continuous_second.mul phase.continuous_first).add
      (sm.continuous_first.mul phase.continuous_second)).sub
        ((sm.continuous_first.mul phase.continuous_second).add (sm.continuous_f.mul third_continuous))
  have denominator_cont : ContinuousOn denominator (Icc a b) := phase.continuous_first.pow 2
  have denominator'_cont : ContinuousOn denominator' (Icc a b) :=
    (continuousOn_const.mul phase.continuous_first).mul phase.continuous_second
  have denominator_ne (t : ℝ) (ht : t ∈ Icc a b) : denominator t ≠ 0 :=
    pow_ne_zero _ (nonzero t ht)
  have firstDeriv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun x => f x / φ₁ x) (q₁ t) t :=
    (sm.deriv_f t ht).div (phase.deriv_first t ht) (nonzero t (Ioo_subset_Icc_self ht))
  have secondDeriv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt q₁ (q₂ t) t := by
    have num : HasDerivAt numerator (numerator' t) t :=
      ((sm.deriv_first t ht).mul (phase.deriv_first t ht)).sub
        ((sm.deriv_f t ht).mul (third_derivative t ht))
    have den : HasDerivAt denominator (denominator' t) t := by
      simpa [denominator, denominator', mul_comm, mul_left_comm] using (phase.deriv_first t ht).pow 2
    exact num.div den (denominator_ne t (Ioo_subset_Icc_self ht))
  have q₁_cont : ContinuousOn q₁ (Icc a b) := numerator_cont.div denominator_cont denominator_ne
  have q₂_cont : ContinuousOn q₂ (Icc a b) :=
    ((numerator'_cont.mul denominator_cont).sub (numerator_cont.mul denominator'_cont)).div
      (denominator_cont.pow 2) (fun t ht => pow_ne_zero _ (denominator_ne t ht))
  let g₁ := fun t => q₁ t / φ₁ t
  let g₂ := fun t => ((q₂ t * φ₁ t - q₁ t * φ₂ t) / φ₁ t ^ 2) / φ₁ t
  have g₁_cont : ContinuousOn g₁ (Icc a b) := q₁_cont.div phase.continuous_first nonzero
  have g₂_cont : ContinuousOn g₂ (Icc a b) :=
    (((q₂_cont.mul phase.continuous_first).sub (q₁_cont.mul phase.continuous_second)).div
      (phase.continuous_first.pow 2) (fun t ht => pow_ne_zero _ (nonzero t ht))).div
        phase.continuous_first nonzero
  refine ⟨g₁ ∘ ψ, g₂ ∘ ψ, ⟨?_, g₁_cont.comp inverse.continuous inverse.maps,
    g₂_cont.comp inverse.continuous inverse.maps, ?_, ?_⟩⟩
  · exact (sm.continuous_f.div phase.continuous_first nonzero).comp inverse.continuous inverse.maps
  · intro y hy
    have chain := (firstDeriv (ψ y) (inverse.interior hy)).comp y (inverse.derivative y hy)
    simpa only [Function.comp_def, straightenedAmplitude, g₁, div_eq_mul_inv] using chain
  · intro y hy
    have inside := inverse.interior hy
    have numerator_deriv := secondDeriv (ψ y) inside
    have denominator_deriv := phase.deriv_first (ψ y) inside
    have dq := numerator_deriv.div denominator_deriv (nonzero (ψ y) (Ioo_subset_Icc_self inside))
    have chain := dq.comp y (inverse.derivative y hy)
    simpa only [g₁, g₂, Function.comp_def, div_eq_mul_inv] using chain

/-- Math Workspace anchor: h-da41904b107a5f0e
Section 15.3 supplies the actual oriented integral and a twice continuously differentiable amplitude. -/
theorem nonstationary_phase_straightening {f first second φ φ₁ φ₂ φ₃ : ℝ → ℝ} {a b : ℝ}
    (ab : a < b) (sm : C2OnInterval f first second a b) (phase : C2OnInterval φ φ₁ φ₂ a b)
    (third_continuous : ContinuousOn φ₃ (Icc a b))
    (third_derivative : ∀ x ∈ Ioo a b, HasDerivAt φ₂ (φ₃ x) x)
    (nonzero : ∀ x ∈ Icc a b, φ₁ x ≠ 0) :
    ∃ ψ g₁ g₂, PhaseInverse φ φ₁ ψ a b ∧
      C2OnInterval (straightenedAmplitude f φ₁ ψ) g₁ g₂ (min (φ a) (φ b)) (max (φ a) (φ b)) ∧
      ∀ ω : ℝ, (∫ x in a..b, (f x : ℂ) * wave ω (φ x)) =
        oscillatoryIntegral (straightenedAmplitude f φ₁ ψ) ω (φ a) (φ b) := by
  obtain ⟨ψ, inverse⟩ := phase_inverse_exists ab phase nonzero
  obtain ⟨g₁, g₂, h⟩ := straightened_amplitude_smooth sm phase third_continuous third_derivative nonzero inverse
  exact ⟨ψ, g₁, g₂, inverse, h, straighten_phase_integral ab phase nonzero inverse sm.continuous_f⟩

/-- Math Workspace anchor: h-18d1a2ec3619a567
The logarithmic exercise straightens exactly to a constant amplitude on the unit interval. -/
theorem logarithmic_filon_exercise_transform (ω : ℝ) :
    (∫ x in (0 : ℝ)..Real.exp 1 - 1, wave ω (Real.log (1 + x)) / (Complex.ofReal (1 + x))) =
      (∫ y in (0 : ℝ)..1, wave ω y) := by
  let b := Real.exp 1 - 1
  let φ := fun x : ℝ => Real.log (1 + x)
  let φ₁ := fun x : ℝ => (1 + x)⁻¹
  have bp : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have base (x : ℝ) (hx : x ∈ uIcc 0 b) : 0 < 1 + x := by
    rw [uIcc_of_le bp.le] at hx
    linarith [hx.1]
  have φ_cont : ContinuousOn φ (uIcc 0 b) :=
    (continuousOn_const.add continuous_id.continuousOn).log (fun x hx => (base x hx).ne')
  have deriv (x : ℝ) (hx : x ∈ uIcc 0 b) : HasDerivAt φ (φ₁ x) x := by
    have compos := (Real.hasDerivAt_log (base x hx).ne').comp x ((hasDerivAt_id x).const_add 1)
    convert compos using 1
    simp [φ₁, add_comm]
  have deriv_cont : ContinuousOn φ₁ (uIcc 0 b) :=
    (continuousOn_const.add continuous_id.continuousOn).inv₀ (fun x hx => (base x hx).ne')
  have change_var := intervalIntegral.integral_deriv_smul_comp' deriv deriv_cont (wave_continuous ω).continuousOn
  have lower : φ 0 = 0 := by simp [φ]
  have upper : φ b = 1 := by
    have h : 1 + b = Real.exp 1 := by dsimp [b]; ring
    simp only [φ, h, Real.log_exp]
  rw [lower, upper] at change_var
  change (∫ x in (0 : ℝ)..b, wave ω (φ x) / Complex.ofReal (1 + x)) = _
  rw [← change_var]
  apply intervalIntegral.integral_congr
  intro x _
  change wave ω (φ x) / Complex.ofReal (1 + x) =
    Complex.ofReal ((1 + x)⁻¹) * wave ω (φ x)
  rw [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- Math Workspace anchor: h-c5cafeb3fcf69c52
One Filon panel is exact after the substitution, with the source's two frequency branches. -/
theorem logarithmic_filon_exercise (ω : ℝ) :
    let J := ∫ x in (0 : ℝ)..Real.exp 1 - 1, wave ω (Real.log (1 + x)) / Complex.ofReal (1 + x)
    J = filonPanel (fun _ => 1) ω 0 1 ∧
      J = if ω = 0 then 1 else (Complex.exp ((ω : ℂ) * I) - 1) / ((ω : ℂ) * I) := by
  dsimp
  rw [logarithmic_filon_exercise_transform, constant_filon_panel]
  simp only [oscillatoryIntegral, Complex.ofReal_one, one_mul]
  refine ⟨trivial, ?_⟩
  by_cases hz : ω = 0
  · subst ω
    simp [intervalIntegral.integral_const]
  · rw [if_neg hz, integral_wave hz]
    simp [wave_eq_exp]


end
end MathLibrary.NumericalAnalysis.Quadrature.Filon
