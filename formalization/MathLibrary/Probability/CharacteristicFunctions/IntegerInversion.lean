import MathLibrary.Probability.CharacteristicFunctions.CharacteristicLaws
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Set
open scoped BigOperators ENNReal Real Topology

namespace MathLibrary.Probability.CharacteristicFunctions

/-- The unit phase corresponding to an integer reading. -/
noncomputable def integerPhase (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((↑(t * (k : ℝ)) : ℂ) * I)

theorem integerPhase_add (j k : ℤ) (t : ℝ) :
    integerPhase (j + k) t = integerPhase j t * integerPhase k t := by
  simp only [integerPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- On a full period each nonzero integer frequency integrates to zero. -/
theorem integerPhase_period_integral (k : ℤ) :
    (∫ t in -π..π, integerPhase k t) = if k = 0 then (2 : ℂ) * π else 0 := by
  by_cases hk : k = 0
  · rw [if_pos hk, hk]
    have hZero : integerPhase 0 = fun _ ↦ (1:ℂ) := by
      funext t
      simp [integerPhase]
    rw [hZero,intervalIntegral.integral_const]
    change (↑(π - -π) : ℂ) * 1 = _
    push_cast
    ring
  · rw [if_neg hk]
    let c : ℂ := (k : ℂ) * I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    have hF : integerPhase k = fun t : ℝ ↦ Complex.exp (c * t) := by
      funext t
      simp only [integerPhase,c]
      congr 1
      push_cast
      ring
    have hend : Complex.exp (c * π) = Complex.exp (c * (-π)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨k,?_⟩
      dsimp only [c]
      ring
    rw [hF,integral_exp_mul_complex hc]
    push_cast
    rw [hend,sub_self,zero_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A readout of finite integer range has the characteristic polynomial of its actual atoms. -/
theorem charFun_integer_finite_range {X : Ω → ℤ} (hX : Measurable X)
    (hRange : (range X).Finite) (t : ℝ) :
    charFun (μ.map (fun w ↦ (X w : ℝ))) t =
      ∑ j ∈ hRange.toFinset, (μ.real (X ⁻¹' {j}) : ℂ) * integerPhase j t := by
  classical
  let s := hRange.toFinset
  have hIndicator (w : Ω) : integerPhase (X w) t =
      ∑ j ∈ s, (X ⁻¹' {j}).indicator (fun _ ↦ integerPhase j t) w := by
    have hw : X w ∈ s := hRange.mem_toFinset.mpr (mem_range_self _)
    rw [Finset.sum_eq_single_of_mem (X w) hw]
    · simp
    · intro j hj hne
      exact indicator_of_notMem (by simpa only [mem_preimage,mem_singleton_iff] using hne.symm) _
  have hmeas : Measurable (fun w ↦ (X w : ℝ)) := by fun_prop
  have hSimple : (fun w ↦ Complex.exp ((↑(t * (X w : ℝ)) : ℂ) * I)) =
       fun w ↦ ∑ j ∈ s, (X ⁻¹' {j}).indicator (fun _ ↦ integerPhase j t) w := by
    funext w
    exact hIndicator w
  rw [charFun_map_integral hmeas.aemeasurable,hSimple,integral_finset_sum]
  · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    rw [integral_indicator_const _ (hX (measurableSet_singleton _))]
    rfl
  · intro j hj
    exact (integrable_const _).indicator (hX (measurableSet_singleton _))

/-- Fourier inversion recovers every integer atom, including those outside the finite range. -/
theorem finite_integer_inversion {X : Ω → ℤ} (hX : Measurable X) (hRange : (range X).Finite) (k : ℤ) :
    (μ.real (X ⁻¹' {k}) : ℂ) =
      (1 / (2 * π : ℂ)) * (∫ t in -π..π,
        integerPhase (-k) t * charFun (μ.map (fun w ↦ (X w : ℝ))) t) := by
  classical
  let s := hRange.toFinset
  have hc (t : ℝ) :
      integerPhase (-k) t * charFun (μ.map (fun w ↦ (X w : ℝ))) t =
        ∑ j ∈ s, (μ.real (X ⁻¹' {j}) : ℂ) * integerPhase (j-k) t := by
    rw [charFun_integer_finite_range hX hRange,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    rw [sub_eq_add_neg,integerPhase_add]
    ring
  simp_rw [hc]
  have hInt (j : ℤ) : IntervalIntegrable
      (fun t ↦ (μ.real (X ⁻¹' {j}) : ℂ) * integerPhase (j-k) t) volume (-π) π := by
    have hCont : Continuous (fun t ↦ (μ.real (X ⁻¹' {j}) : ℂ) * integerPhase (j-k) t) := by
      unfold integerPhase
      fun_prop
    exact hCont.intervalIntegrable _ _
  rw [intervalIntegral.integral_finset_sum (fun j _ ↦ hInt j)]
  have hKernel (j : ℤ) :
      (∫ t in -π..π, (μ.real (X ⁻¹' {j}) : ℂ) * integerPhase (j-k) t) =
        (μ.real (X ⁻¹' {j}) : ℂ) * (if j-k = 0 then (2:ℂ)*π else 0) := by
    calc
      _ = (μ.real (X ⁻¹' {j}) : ℂ) * (∫ t in -π..π, integerPhase (j-k) t) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := by rw [integerPhase_period_integral]
  simp_rw [hKernel]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single_of_mem k hk]
    · rw [sub_self,if_pos rfl]
      field_simp [Real.pi_ne_zero]
    · intro j hj hne
      rw [if_neg (sub_ne_zero.mpr hne),mul_zero]
  · have hEmpty : X ⁻¹' ({k} : Set ℤ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hk (hRange.mem_toFinset.mpr ⟨w,hw⟩)
    rw [hEmpty,measureReal_empty,Complex.ofReal_zero,Finset.sum_eq_zero,mul_zero]
    intro j hj
    have hne : j ≠ k := fun he ↦ hk (he ▸ hj)
    rw [if_neg (sub_ne_zero.mpr hne),mul_zero]

/-- The law of the index of one fair six-sided die. -/
noncomputable def dieInputLaw : Measure (Fin 6) :=
  (PMF.uniformOfFintype (Fin 6)).toMeasure

instance dieInputLaw_probability : IsProbabilityMeasure dieInputLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype (Fin 6)).toMeasure)

noncomputable def fairDiceLaw : Measure (Fin 6 × Fin 6) := dieInputLaw.prod dieInputLaw

instance fairDiceLaw_probability : IsProbabilityMeasure fairDiceLaw :=
  inferInstanceAs (IsProbabilityMeasure (dieInputLaw.prod dieInputLaw))

def dieReading (i : Fin 6) : ℤ := (i.val : ℤ) + 1

theorem dieReading_charFun (t : ℝ) :
    charFun (dieInputLaw.map (fun i ↦ (dieReading i : ℝ))) t =
      ∑ i : Fin 6, (1/6 : ℂ) * integerPhase (dieReading i) t := by
  unfold dieInputLaw
  rw [charFun_finite_readout]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hmass : ((PMF.uniformOfFintype (Fin 6)) i).toReal = 1/6 := by
    rw [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv]
    norm_num
  rw [hmass]
  simp [integerPhase]

/-- Independence on the product law gives the characteristic function of the actual sum. -/
theorem fairDice_sum_charFun (t : ℝ) :
    charFun (fairDiceLaw.map (fun a ↦ ((dieReading a.1 + dieReading a.2 : ℤ) : ℝ))) t =
      (∑ i : Fin 6, (1/6 : ℂ) * integerPhase (dieReading i) t) *
        ∑ j : Fin 6, (1/6 : ℂ) * integerPhase (dieReading j) t := by
  let X : Fin 6 → ℝ := fun i ↦ dieReading i
  let X₁ : Fin 6 × Fin 6 → ℝ := X ∘ Prod.fst
  let X₂ : Fin 6 × Fin 6 → ℝ := X ∘ Prod.snd
  have hm : Measurable X := Measurable.of_discrete
  have h₁ : Measurable X₁ := hm.comp measurable_fst
  have h₂ : Measurable X₂ := hm.comp measurable_snd
  have hIndep : IndepFun X₁ X₂ fairDiceLaw := indepFun_prod hm hm
  have hLaw₁ : fairDiceLaw.map X₁ = dieInputLaw.map X := by
    change (dieInputLaw.prod dieInputLaw).map (X ∘ Prod.fst) = _
    rw [← Measure.map_map hm measurable_fst, Measure.map_fst_prod,measure_univ,one_smul]
  have hLaw₂ : fairDiceLaw.map X₂ = dieInputLaw.map X := by
    change (dieInputLaw.prod dieInputLaw).map (X ∘ Prod.snd) = _
    rw [← Measure.map_map hm measurable_snd, Measure.map_snd_prod,measure_univ,one_smul]
  have hSum : (fun a : Fin 6 × Fin 6 ↦ ((dieReading a.1 + dieReading a.2 : ℤ) : ℝ)) =
      fun a ↦ X₁ a + X₂ a := by
    ext a
    exact Int.cast_add _ _
  rw [hSum,congrFun (hIndep.charFun_map_fun_add_eq_mul h₁.aemeasurable h₂.aemeasurable) t,
    Pi.mul_apply,hLaw₁,hLaw₂,dieReading_charFun]

/-- Inversion of the characteristic product keeps exactly the six records with total seven. -/
theorem fairDice_sum_seven_by_inversion :
    fairDiceLaw.real {a : Fin 6 × Fin 6 | dieReading a.1 + dieReading a.2 = 7} = 1/6 := by
  classical
  let X (a : Fin 6 × Fin 6) : ℤ := dieReading a.1 + dieReading a.2
  let W (a : Fin 6 × Fin 6) (t : ℝ) := (1/36 : ℂ) * integerPhase (X a - 7) t
  let s := (Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun a ↦ X a - 7 = 0)
  have hCard : s.card = 6 := by decide
  have hInv := finite_integer_inversion (μ := fairDiceLaw) (X := X)
    Measurable.of_discrete (Set.finite_range X) 7
  have hProduct (t : ℝ) : integerPhase (-7) t *
      charFun (fairDiceLaw.map (fun a ↦ (X a : ℝ))) t = ∑ a, W a t := by
    change integerPhase (-7) t *
      charFun (fairDiceLaw.map (fun a ↦ ((dieReading a.1 + dieReading a.2 : ℤ) : ℝ))) t = _
    rw [fairDice_sum_charFun,Fintype.sum_mul_sum,Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
    dsimp only [W,X]
    rw [sub_eq_add_neg,integerPhase_add,integerPhase_add]
    ring
  simp_rw [hProduct] at hInv
  have hCont (a : Fin 6 × Fin 6) : Continuous (W a) := by
    unfold W integerPhase
    fun_prop
  rw [intervalIntegral.integral_finset_sum (fun a _ ↦ (hCont a).intervalIntegrable _ _)] at hInv
  have hKernel (a : Fin 6 × Fin 6) :
      (∫ t in -π..π, W a t) =
        (1/36 : ℂ) * (if X a - 7 = 0 then (2:ℂ)*π else 0) := by
    calc
      _ = (1/36 : ℂ) * (∫ t in -π..π, integerPhase (X a-7) t) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := by rw [integerPhase_period_integral]
  simp_rw [hKernel,mul_ite,mul_zero] at hInv
  rw [← Finset.sum_filter] at hInv
  change (fairDiceLaw.real {a | X a = 7} : ℂ) =
    (1 / (2*π : ℂ)) * ∑ a ∈ s, (1/36 : ℂ) * ((2:ℂ)*π) at hInv
  rw [Finset.sum_const,hCard,nsmul_eq_mul] at hInv
  norm_num only [Nat.cast_ofNat] at hInv
  have hValue : (1 / (2*π : ℂ)) * (6 * ((1/36 : ℂ) * ((2:ℂ)*π))) = (1/6 : ℂ) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hValue] at hInv
  change fairDiceLaw.real {a | X a = 7} = (1/6 : ℝ)
  apply Complex.ofReal_injective
  push_cast
  exact hInv

end MathLibrary.Probability.CharacteristicFunctions
