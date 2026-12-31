-- Candidate Ex18.1: genuine weighted l2 form space, exact operator, resolvent and counterexample.
import MathLibrary.FunctionalAnalysis.ClosedFormRepresentation
import MathLibrary.FunctionalAnalysis.DiagonalGraphClosure
import MathLibrary.FunctionalAnalysis.L2DiagonalWeakNull
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
local notation "ℓ₂" => lp (fun _ : ℕ=>ℂ) 2
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Natural indices start at 1; the Lean coordinate j is the mathematical n=j+1. -/
def weightedFormWeight (j:ℕ):ℝ:=1+naturalDiagonalCoeff j

def weightedFormScale (j:ℕ):ℝ:=Real.sqrt (weightedFormWeight j)

theorem weightedFormScale_pos (j:ℕ):0<weightedFormScale j:=Real.sqrt_pos.mpr (by unfold weightedFormWeight naturalDiagonalCoeff; positivity)
theorem weightedFormScale_sq (j:ℕ):(weightedFormScale j)^2=weightedFormWeight j:=Real.sq_sqrt (by unfold weightedFormWeight naturalDiagonalCoeff; positivity)

def weightedFormCoeff (j:ℕ):ℂ:=((weightedFormScale j)⁻¹:ℝ)

theorem weightedFormCoeff_bound (j:ℕ):‖weightedFormCoeff j‖≤1 := by
  rw [weightedFormCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (weightedFormScale_pos j))]
  apply inv_le_one_of_one_le₀
  have h:=weightedFormScale_sq j
  have h' : 1≤weightedFormWeight j:=by unfold weightedFormWeight naturalDiagonalCoeff; linarith [Nat.cast_nonneg (α:=ℝ) j]
  nlinarith [weightedFormScale_pos j]

def weightedFormInclusion : ℓ₂ →L[ℂ] ℓ₂:=l2DiagonalOperator weightedFormCoeff 1 weightedFormCoeff_bound
local notation "J" => weightedFormInclusion

theorem weightedFormInclusion_apply (v:ℓ₂) (j:ℕ):J v j=weightedFormCoeff j*v j:=l2DiagonalOperator_apply _ _ _ _ _

theorem weightedFormInclusion_norm : ‖J‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  exact (l2DiagonalValue_norm_le weightedFormCoeff 1 weightedFormCoeff_bound v)

theorem weightedFormInclusion_injective : Function.Injective J := by
  intro x y h
  apply lp.ext
  funext j
  have hh:=congrArg (fun v:ℓ₂=>v j) h
  change J x j=J y j at hh
  rw [weightedFormInclusion_apply,weightedFormInclusion_apply] at hh
  apply mul_left_cancel₀ _ hh
  unfold weightedFormCoeff
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (weightedFormScale_pos j)))

theorem weightedFormInclusion_inner_symmetric : (J).IsSymmetric := by
  intro x y
  change ⟪J x,y⟫=⟪x,J y⟫
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  rw [weightedFormInclusion_apply,weightedFormInclusion_apply,RCLike.inner_apply,RCLike.inner_apply]
  simp only [map_mul,weightedFormCoeff,Complex.conj_ofReal]
  ring

theorem weightedFormInclusion_adjoint : (J).adjoint=J:=ContinuousLinearMap.isSelfAdjoint_iff'.mp
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr weightedFormInclusion_inner_symmetric)

theorem weightedFormInclusion_dense : DenseRange J := by
  have h:=closedForm_adjoint_dense J weightedFormInclusion_injective
  rwa [weightedFormInclusion_adjoint] at h

theorem weightedForm_coordinate_inverse (v:ℓ₂) (j:ℕ): (weightedFormScale j:ℂ)*J v j=v j := by
  rw [weightedFormInclusion_apply,weightedFormCoeff,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt (weightedFormScale_pos j)),Complex.ofReal_one,one_mul]

theorem weightedForm_weighted_square (v:ℓ₂) (j:ℕ):weightedFormWeight j*‖J v j‖^2=‖v j‖^2 := by
  have h:=congrArg (fun z:ℂ=>‖z‖^2) (weightedForm_coordinate_inverse v j)
  change ‖(weightedFormScale j:ℂ)*J v j‖^2=‖v j‖^2 at h
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weightedFormScale_pos j),weightedFormScale_sq] at h
  exact h

/-- Exact weighted l2 set, not a finite truncation: multiplication by sqrt(n+1)
provides the complete form space through the explicit inverse of the inclusion. -/
theorem weightedForm_domain_eq_range (u:ℓ₂):
    u∈range J ↔ Summable (fun j:ℕ=>naturalDiagonalCoeff j*‖u j‖^2) := by
  constructor
  · rintro ⟨v,rfl⟩
    have h : Summable (fun j:ℕ=>weightedFormWeight j*‖J v j‖^2) :=
      (l2SquaredCoordinates_summable v).congr fun j=>(weightedForm_weighted_square v j).symm
    apply Summable.of_nonneg_of_le (fun j=>by unfold naturalDiagonalCoeff; positivity) _ h
    intro j
    unfold weightedFormWeight
    nlinarith [sq_nonneg ‖J v j‖]
  · intro h
    have hw : Summable (fun j:ℕ=>weightedFormWeight j*‖u j‖^2):=by
      convert (l2SquaredCoordinates_summable u).add h using 1
      funext j
      unfold weightedFormWeight
      ring
    let v:ℓ₂:=⟨fun j=>(weightedFormScale j:ℂ)*u j,memℓp_gen (by
      convert hw using 1
      funext j
      rw [ENNReal.toReal_ofNat,Real.rpow_two,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weightedFormScale_pos j),weightedFormScale_sq])⟩
    refine ⟨v,?_⟩
    apply lp.ext
    funext j
    rw [weightedFormInclusion_apply,weightedFormCoeff]
    change (((weightedFormScale j)⁻¹:ℝ):ℂ)*((weightedFormScale j:ℂ)*u j)=u j
    rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ (ne_of_gt (weightedFormScale_pos j)),Complex.ofReal_one,one_mul]

theorem weightedForm_norm_identity (v:ℓ₂): ‖v‖^2=∑' j:ℕ,weightedFormWeight j*‖J v j‖^2 := by
  rw [l2Norm_sq_eq_tsum]
  exact tsum_congr fun j=>(weightedForm_weighted_square v j).symm

/-- The actual transported closed form equals the original coordinate energy.
Conventions are conjugate first-linear, as in the other Hilbert modules. -/
theorem weightedForm_value (v u:ℓ₂):
    closedFormValue J v u=∑' j:ℕ,(naturalDiagonalCoeff j:ℂ)*⟪J v j,J u j⟫ := by
  rw [closedFormValue,lp.inner_eq_tsum,lp.inner_eq_tsum,←Summable.tsum_sub (lp.summable_inner v u) (lp.summable_inner (J v) (J u))]
  apply tsum_congr
  intro j
  have hv:=weightedForm_coordinate_inverse v j
  have hu:=weightedForm_coordinate_inverse u j
  have hinner : ⟪v j,u j⟫=(weightedFormWeight j:ℂ)*⟪J v j,J u j⟫ := by
    calc
      ⟪v j,u j⟫=⟪(weightedFormScale j:ℂ) • J v j,(weightedFormScale j:ℂ) • J u j⟫ :=
        congrArg₂ (inner ℂ) hv.symm hu.symm
      _ = _ := by
        rw [inner_smul_left,inner_smul_right,starRingEnd_apply,Complex.star_def,Complex.conj_ofReal,←mul_assoc,←Complex.ofReal_mul,←pow_two,weightedFormScale_sq]
  rw [hinner]
  unfold weightedFormWeight
  push_cast
  ring

theorem weightedForm_resolvent_apply (f:ℓ₂) (j:ℕ):
    closedFormResolvent J f j=(((weightedFormWeight j)⁻¹:ℝ):ℂ)*f j := by
  change J ((J).adjoint f) j=_
  rw [weightedFormInclusion_adjoint,weightedFormInclusion_apply,weightedFormInclusion_apply,weightedFormCoeff,←mul_assoc,←Complex.ofReal_mul,←mul_inv,←pow_two,weightedFormScale_sq]
  try rfl

/-- The actual operator of this closed form is exactly the maximal n-diagonal
already built for Ex17.2, including both domain directions. -/
theorem weightedForm_operator_eq_maximal :
    closedFormOperator J weightedFormInclusion_injective weightedFormInclusion_dense=naturalMaximalDiagonal := by
  let A:=closedFormOperator J weightedFormInclusion_injective weightedFormInclusion_dense
  let T:=closedFormResolvent J
  have h:=closedFormOperator_properties J weightedFormInclusion_injective weightedFormInclusion_dense weightedFormInclusion_norm
  have hforward (f:ℓ₂):∃ x:A.domain,(x:ℓ₂)=T f ∧ A x+(x:ℓ₂)=f := h.2.2.2.2.2.1 f
  have hback (x:A.domain):T (A x+(x:ℓ₂))=(x:ℓ₂):=h.2.2.2.2.2.2 x
  apply LinearPMap.eq_of_eq_graph
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,hfx⟩:=A.mem_graph_iff.mp hp
    apply (naturalDiagonal_graph_characterization p).mpr
    intro j
    have hh:=congrArg (fun z:ℓ₂=>z j) (hback x)
    change closedFormResolvent J (A x+(x:ℓ₂)) j=(x:ℓ₂) j at hh
    rw [weightedForm_resolvent_apply] at hh
    change (((weightedFormWeight j)⁻¹:ℝ):ℂ)*(A x j+(x:ℓ₂) j)=(x:ℓ₂) j at hh
    have hw:weightedFormWeight j≠0:=by unfold weightedFormWeight naturalDiagonalCoeff; positivity
    have hh' := congrArg (fun z:ℂ=>(weightedFormWeight j:ℂ)*z) hh
    change (weightedFormWeight j:ℂ)*((((weightedFormWeight j)⁻¹:ℝ):ℂ)*(A x j+(x:ℓ₂) j))=(weightedFormWeight j:ℂ)*(x:ℓ₂) j at hh'
    rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hw,Complex.ofReal_one,one_mul] at hh'
    rw [←hx,←hfx]
    unfold weightedFormWeight at hh'
    push_cast at hh'
    linear_combination hh'
  · intro hp
    obtain ⟨x,hx,hfx⟩:=naturalMaximalDiagonal.mem_graph_iff.mp hp
    let f:=naturalMaximalDiagonal x+(x:ℓ₂)
    obtain ⟨y,hy,hAy⟩:=hforward f
    have hyx:(y:ℓ₂)=(x:ℓ₂) := by
      rw [hy]
      apply lp.ext
      funext j
      change closedFormResolvent J f j=(x:ℓ₂) j
      rw [weightedForm_resolvent_apply]
      change (((weightedFormWeight j)⁻¹:ℝ):ℂ)*((naturalDiagonalCoeff j:ℂ)*(x:ℓ₂) j+(x:ℓ₂) j)=(x:ℓ₂) j
      have hw:weightedFormWeight j≠0:=by unfold weightedFormWeight naturalDiagonalCoeff; positivity
      have he:(naturalDiagonalCoeff j:ℂ)*(x:ℓ₂) j+(x:ℓ₂) j=(weightedFormWeight j:ℂ)*(x:ℓ₂) j:=by unfold weightedFormWeight; push_cast; ring
      rw [he,←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ hw,Complex.ofReal_one,one_mul]
    rw [hyx] at hAy
    have hyA:A y=naturalMaximalDiagonal x:=add_right_cancel hAy
    exact A.mem_graph_iff.mpr ⟨y,hyx.trans hx,hyA.trans hfx⟩

theorem weightedForm_n_pos (j:ℕ):0<naturalDiagonalCoeff j:=by unfold naturalDiagonalCoeff; positivity

theorem weightedForm_counter_sq (j:ℕ):
    ‖(((naturalDiagonalCoeff j)^(-5/4:ℝ):ℝ):ℂ)‖^2=(naturalDiagonalCoeff j)^(-5/2:ℝ) := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (weightedForm_n_pos j).le _),←Real.rpow_natCast,←Real.rpow_mul (weightedForm_n_pos j).le]
  congr 1; norm_num

/-- Explicit source vector n^(-5/4). -/
def weightedFormCounterexample : ℓ₂ := by
  refine ⟨fun j=>(((naturalDiagonalCoeff j)^(-5/4:ℝ):ℝ):ℂ),memℓp_gen ?_⟩
  have h0:Summable (fun j:ℕ=>(j:ℝ)^(-5/2:ℝ)):=Real.summable_nat_rpow.mpr (by norm_num)
  have h:Summable (fun j:ℕ=>(naturalDiagonalCoeff j)^(-5/2:ℝ)):=by
    simpa only [naturalDiagonalCoeff,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  convert h using 1
  funext j
  rw [ENNReal.toReal_ofNat,Real.rpow_two,weightedForm_counter_sq]

theorem weightedFormCounterexample_in_form : weightedFormCounterexample∈range J := by
  apply (weightedForm_domain_eq_range _).mpr
  have h0:Summable (fun j:ℕ=>(j:ℝ)^(-3/2:ℝ)):=Real.summable_nat_rpow.mpr (by norm_num)
  have h:Summable (fun j:ℕ=>(naturalDiagonalCoeff j)^(-3/2:ℝ)):=by
    simpa only [naturalDiagonalCoeff,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  convert h using 1
  funext j
  change naturalDiagonalCoeff j*‖(((naturalDiagonalCoeff j)^(-5/4:ℝ):ℝ):ℂ)‖^2=_
  rw [weightedForm_counter_sq]
  calc
    _=(naturalDiagonalCoeff j)^(1+(-5/2:ℝ)) := by rw [Real.rpow_add (weightedForm_n_pos j),Real.rpow_one]
    _=_:=by norm_num

theorem weightedFormCounterexample_not_operator : weightedFormCounterexample∉naturalMaximalDiagonal.domain := by
  intro h
  change Memℓp (fun j=>(naturalDiagonalCoeff j:ℂ)*weightedFormCounterexample j) 2 at h
  have hs:=h.summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  have hbad:Summable (fun j:ℕ=>(naturalDiagonalCoeff j)^(-1/2:ℝ)):=by
    convert hs using 1
    funext j
    change _=‖(naturalDiagonalCoeff j:ℂ)*(((naturalDiagonalCoeff j)^(-5/4:ℝ):ℝ):ℂ)‖ ^ (2:ℝ)
    rw [Real.rpow_two,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weightedForm_n_pos j).le,weightedForm_counter_sq]
    symm
    calc
      _=(naturalDiagonalCoeff j)^(2+(-5/2:ℝ)) := by rw [Real.rpow_add (weightedForm_n_pos j),Real.rpow_two]
      _=_:=by norm_num
  have hh:Summable (fun j:ℕ=>(j:ℝ)^(-1/2:ℝ)) := (summable_nat_add_iff 1).mp (by simpa only [naturalDiagonalCoeff,Nat.cast_add,Nat.cast_one] using hbad)
  have hf:=Real.summable_nat_rpow.mp hh
  norm_num at hf
theorem weightedForm_source_exercise_18_1 :
    Function.Injective J ∧ DenseRange J ∧ ‖J‖≤1 ∧
    (∀ u:ℓ₂,u∈range J ↔ Summable (fun j:ℕ=>naturalDiagonalCoeff j*‖u j‖^2)) ∧
    (∀ v:ℓ₂,‖v‖^2=∑' j:ℕ,weightedFormWeight j*‖J v j‖^2) ∧
    (∀ v u:ℓ₂,closedFormValue J v u=∑' j:ℕ,(naturalDiagonalCoeff j:ℂ)*⟪J v j,J u j⟫) ∧
    closedFormOperator J weightedFormInclusion_injective weightedFormInclusion_dense=naturalMaximalDiagonal ∧
    (∀ f:ℓ₂,∀ j:ℕ,closedFormResolvent J f j=(((weightedFormWeight j)⁻¹:ℝ):ℂ)*f j) ∧
    weightedFormCounterexample∈range J ∧ weightedFormCounterexample∉naturalMaximalDiagonal.domain :=
  ⟨weightedFormInclusion_injective,weightedFormInclusion_dense,weightedFormInclusion_norm,weightedForm_domain_eq_range,
    weightedForm_norm_identity,weightedForm_value,weightedForm_operator_eq_maximal,weightedForm_resolvent_apply,
    weightedFormCounterexample_in_form,weightedFormCounterexample_not_operator⟩
end MathLibrary.FunctionalAnalysis
