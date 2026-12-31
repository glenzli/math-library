-- Corollary 16.5 and Exercise 16.4: exact CFC square root and absolute value.
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

set_option autoImplicit false
noncomputable section
open Set CFC
open scoped Topology InnerProductSpace ComplexOrder
namespace MathLibrary.FunctionalAnalysis
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
local notation "Op" => H →L[ℂ] H

/-- The textbook positivity is the actual Hilbert Loewner order. No stronger
strict positivity or injectivity is imposed. Corollary 16.5 is exact standard
square-root reuse and is checked by an anonymous instance. -/
example (A:Op) (hA:A.IsPositive) :
    ((∃! B:Op,B.IsPositive ∧ B^2=A) ∧
    (cfc Real.sqrt A).IsPositive ∧ (cfc Real.sqrt A)^2=A ∧
    cfc Real.sqrt A=cfc (fun z:ℂ=>((Real.sqrt z.re:ℝ):ℂ)) A) := by
  have ha : 0≤A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr hA
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have he : CFC.sqrt A=cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ A ha]
    apply cfc_congr
    intro x hx
    change (↑(NNReal.sqrt x.toNNReal):ℝ)=Real.sqrt x
    rw [Real.coe_sqrt,x.coe_toNNReal (spectrum_nonneg_of_nonneg ha hx)]
  have hpos : (CFC.sqrt A).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg A)
  have hs : (CFC.sqrt A)^2=A := CFC.sq_sqrt A ha
  refine ⟨⟨CFC.sqrt A,⟨hpos,hs⟩,?_⟩,?_,?_, cfc_real_eq_complex Real.sqrt hsa⟩
  · intro B hB
    exact (CFC.sqrt_unique (a:=A) (b:=B) (by simpa only [pow_two] using hB.2)
      ((ContinuousLinearMap.nonneg_iff_isPositive B).mpr hB.1)).symm
  · rw [←he]
    exact hpos
  · rw [←he]
    exact hs

omit [Nontrivial H] in
/-- The exercise's absolute value function in the real functional calculus is
precisely the actual CFC absolute value, not a new independently defined norm. -/
theorem selfadjoint_absolute_value_source_16_4 (A:Op) (hA:IsSelfAdjoint A) :
    (cfc (fun t:ℝ=>|t|) A).IsPositive ∧
    (cfc (fun t:ℝ=>|t|) A)^2=A^2 ∧
    cfc (fun t:ℝ=>|t|) A=CFC.sqrt (A^2) ∧
    ‖cfc (fun t:ℝ=>|t|) A‖=‖A‖ ∧
    (A^2).IsPositive := by
  have he : cfc (fun t:ℝ=>|t|) A=CFC.abs A := by
    simpa only [Real.norm_eq_abs] using (CFC.abs_eq_cfc_norm A hA).symm
  have hsq : (A^2).IsPositive := by
    apply (ContinuousLinearMap.nonneg_iff_isPositive _).mp
    simpa only [hA.star_eq,←pow_two] using star_mul_self_nonneg A
  rw [he]
  refine ⟨(ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.abs_nonneg A),
    ?_,?_,CFC.norm_abs,hsq⟩
  · rw [CFC.abs_sq,hA.star_eq,pow_two]
  · rw [CFC.abs,hA.star_eq,pow_two]

/-- The original one-dimensional counterexample, actual -identity on ℂ. -/
theorem selfadjoint_absolute_value_spectral_counterexample :
    let A : ℂ →L[ℂ] ℂ := -1
    IsSelfAdjoint A ∧
    cfc (fun t:ℝ=>|t|) A=(1:ℂ→L[ℂ] ℂ) ∧
    spectrum ℂ A={(-1:ℂ)} ∧
    spectrum ℂ (cfc (fun t:ℝ=>|t|) A)={(1:ℂ)} ∧
    spectrum ℂ (cfc (fun t:ℝ=>|t|) A)≠spectrum ℂ A := by
  dsimp
  have ha : IsSelfAdjoint (-1:ℂ→L[ℂ] ℂ) := by
    change star (-(1:ℂ→L[ℂ] ℂ)) = -(1:ℂ→L[ℂ] ℂ)
    rw [star_neg (R:=(ℂ→L[ℂ] ℂ)),star_one]
  have he : cfc (fun t:ℝ=>|t|) (-1:ℂ→L[ℂ] ℂ)=1 := by
    have he' := CFC.abs_eq_cfc_norm (-1:ℂ→L[ℂ] ℂ) ha
    simp only [Real.norm_eq_abs] at he'
    rw [←he',CFC.abs_neg,CFC.abs_one]
  have hminus : spectrum ℂ (-1:ℂ→L[ℂ] ℂ)={(-1:ℂ)} := by
    simpa only [map_neg,map_one] using
      (spectrum.scalar_eq (A:=ℂ→L[ℂ] ℂ) (-1:ℂ))
  refine ⟨ha,he,hminus,?_,?_⟩
  · rw [he,spectrum.one_eq]
  · rw [he,spectrum.one_eq,hminus]
    intro h
    have hh : (1:ℂ)∈({(-1:ℂ)}:Set ℂ) := by rw [←h]; exact rfl
    rw [Set.mem_singleton_iff] at hh
    norm_num at hh

end MathLibrary.FunctionalAnalysis
