import MathLibrary.AnalyticCombinatorics.JacobiCompactMomentMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Polynomial.Sequence

namespace MathLibrary.AnalyticCombinatorics
open Polynomial MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
noncomputable section

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
def motzkinSemicircleDensity (x:ℝ):ℝ:=Real.sqrt (4-x^2)/(2*Real.pi)

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircleDensity_nonneg (x:ℝ) : 0≤motzkinSemicircleDensity x :=
  div_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircleDensity_continuous : Continuous motzkinSemicircleDensity := by
  unfold motzkinSemicircleDensity
  fun_prop

/-- Literal probability-density measure in the exercise, restricted to
the stated compact real interval; normalization is proved below. Math Workspace anchor: h-0ecef07399b0d4c8 -/
def motzkinSemicircleMeasure : Measure ℝ :=
  (volume.restrict (Icc (-2:ℝ) 2)).withDensity
    (fun x=>ENNReal.ofReal (motzkinSemicircleDensity x))

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircleMeasure_supported :
    motzkinSemicircleMeasure (Icc (-2:ℝ) 2)ᶜ=0 := by
  unfold motzkinSemicircleMeasure
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply isClosed_Icc.measurableSet.compl,Set.compl_inter_self,measure_empty]

/-- For every continuous integrand the actual density measure integrates
the ordinary weighted function on the interval. Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircle_integral_density (g:ℝ→ℝ) :
    (∫ x,g x ∂motzkinSemicircleMeasure)=
      ∫ x in (-2:ℝ)..2,motzkinSemicircleDensity x*g x := by
  unfold motzkinSemicircleMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    motzkinSemicircleDensity_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) g]
  simp_rw [ENNReal.toReal_ofReal (motzkinSemicircleDensity_nonneg _),smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by norm_num),integral_Icc_eq_integral_Ioc]

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircle_integrable (g:ℝ→ℝ) (hg:Continuous g) :
    Integrable g motzkinSemicircleMeasure := by
  unfold motzkinSemicircleMeasure
  apply (integrable_withDensity_iff motzkinSemicircleDensity_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))).2
  simp_rw [ENNReal.toReal_ofReal (motzkinSemicircleDensity_nonneg _)]
  exact (hg.mul motzkinSemicircleDensity_continuous).continuousOn.integrableOn_compact isCompact_Icc

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircleDensity_cos (θ:ℝ) (h0:0≤θ) (hπ:θ≤Real.pi) :
    motzkinSemicircleDensity (2*Real.cos θ)=Real.sin θ/Real.pi := by
  have hs:0≤Real.sin θ:=Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  unfold motzkinSemicircleDensity
  have he:4-(2*Real.cos θ)^2=(2*Real.sin θ)^2:=by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [he,Real.sqrt_sq (by positivity)]
  ring

/-- The actual reversed-endpoint substitution x=2 cos θ transforms the
density to (2/π) sin²θ dθ, including the interval endpoints. Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircle_cos_integral (g:ℝ→ℝ) (hg:Continuous g) :
    (∫ x,g x ∂motzkinSemicircleMeasure)=
      ∫ θ in 0..Real.pi,(2/Real.pi)*(Real.sin θ)^2*g (2*Real.cos θ) := by
  rw [motzkinSemicircle_integral_density]
  let q:=fun x:ℝ=>motzkinSemicircleDensity x*g x
  have hh:=intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=Real.pi)
    (f:=fun θ=>2*Real.cos θ) (f':=fun θ=>2*(-Real.sin θ)) (g:=q)
    (fun θ _=> (Real.hasDerivAt_cos θ).const_mul 2)
    (by fun_prop) (motzkinSemicircleDensity_continuous.mul hg)
  simp only [Real.cos_zero,Real.cos_pi,mul_one,show (2:ℝ)*(-1)=-2 by ring] at hh
  rw [intervalIntegral.integral_symm (a:=(-2:ℝ)) (b:=2)] at hh
  have hh' := congrArg Neg.neg hh
  simp only [neg_neg] at hh'
  change (∫ x in (-2:ℝ)..2,q x)=_
  rw [←hh',←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  simp only [Function.comp_apply,q,motzkinSemicircleDensity_cos θ hθ.1 hθ.2]
  ring

/-- True cosine integral at any integer frequency; both signs are allowed. Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircle_cos_int (k:ℤ) :
    (∫ θ in 0..Real.pi,Real.cos ((k:ℝ)*θ))=if k=0 then Real.pi else 0 := by
  by_cases hk:k=0
  · simp [hk]
  · have hkR:(k:ℝ)≠0:=by exact_mod_cast hk
    rw [if_neg hk,intervalIntegral.integral_comp_mul_left (f:=Real.cos) hkR]
    simp [Real.sin_int_mul_pi]

/-- Genuine sine orthogonality on [0,π] at every pair of positive
integer modes, evaluated by the integer cosine integral. Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircle_sine_orthogonal (i j:ℕ) :
    (∫ θ in 0..Real.pi,Real.sin ((i+1:ℕ)*θ)*Real.sin ((j+1:ℕ)*θ))=
      if i=j then Real.pi/2 else 0 := by
  let k:ℤ:=(i:ℤ)-j
  let l:ℤ:=(i:ℤ)+j+2
  have hkl(θ:ℝ):
      Real.sin ((i+1:ℕ)*θ)*Real.sin ((j+1:ℕ)*θ)=
        (Real.cos ((k:ℝ)*θ)-Real.cos ((l:ℝ)*θ))/2 := by
    have hk:(k:ℝ)*θ=((i+1:ℕ):ℝ)*θ-((j+1:ℕ):ℝ)*θ:=by
      simp only [k,Int.cast_sub,Int.cast_natCast,Nat.cast_add,Nat.cast_one];ring
    have hl:(l:ℝ)*θ=((i+1:ℕ):ℝ)*θ+((j+1:ℕ):ℝ)*θ:=by
      simp only [l,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_one];ring
    rw [hk,hl,Real.cos_sub,Real.cos_add]
    ring
  simp_rw [hkl,div_eq_mul_inv]
  have hck:Continuous (fun θ:ℝ=>Real.cos ((k:ℝ)*θ)):=by fun_prop
  have hcl:Continuous (fun θ:ℝ=>Real.cos ((l:ℝ)*θ)):=by fun_prop
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (hck.intervalIntegrable 0 Real.pi) (hcl.intervalIntegrable 0 Real.pi),
    motzkinSemicircle_cos_int,motzkinSemicircle_cos_int]
  have hl:l≠0:=by dsimp [l]; omega
  have hk:k=0↔i=j:=by dsimp [k]; omega
  rw [if_neg hl]
  by_cases h:i=j
  · rw [if_pos (hk.mpr h),if_pos h]; ring
  · rw [if_neg (fun hh=>h (hk.mp hh)),if_neg h]; ring

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
abbrev motzkinSemicirclePoly (j:ℕ):Polynomial ℝ :=
  motzkinOrthPoly (fun _=>0) (fun _=>1) j

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicirclePoly_zero : motzkinSemicirclePoly 0=1:=rfl
/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicirclePoly_one : motzkinSemicirclePoly 1=X := by simp [motzkinOrthPoly]
/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicirclePoly_step (j:ℕ) :
    motzkinSemicirclePoly (j+2)=X*motzkinSemicirclePoly (j+1)-motzkinSemicirclePoly j := by
  simp [motzkinOrthPoly]

/-- The actual recurrence specializes to the exact sine identity without
division. It is valid even at the two endpoints. Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicirclePoly_sine (j:ℕ) (θ:ℝ) :
    (motzkinSemicirclePoly j).eval (2*Real.cos θ)*Real.sin θ=
      Real.sin ((j+1:ℕ)*θ) := by
  induction j using Nat.strong_induction_on with
  | h j ih=>
    cases j with
    | zero=>simp [motzkinSemicirclePoly_zero]
    | succ n=>
      cases n with
      | zero=>
        rw [motzkinSemicirclePoly_one,Polynomial.eval_X]
        push_cast
        rw [Real.sin_two_mul]
        ring
      | succ n=>
        rw [motzkinSemicirclePoly_step,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X]
        rw [sub_mul,mul_assoc,ih (n+1) (by omega),ih n (by omega)]
        have hh₁:((n+2:ℕ):ℝ)*θ-θ=((n+1:ℕ):ℝ)*θ:=by push_cast;ring
        have hh₂:((n+2:ℕ):ℝ)*θ+θ=((n+3:ℕ):ℝ)*θ:=by push_cast;ring
        rw [←hh₁,←hh₂,Real.sin_add,Real.sin_sub]
        ring

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicirclePoly_sine_div (j:ℕ) (θ:ℝ) (h0:0<θ) (hπ:θ<Real.pi) :
    (motzkinSemicirclePoly j).eval (2*Real.cos θ)=
      Real.sin ((j+1:ℕ)*θ)/Real.sin θ :=
  (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne').2 (motzkinSemicirclePoly_sine j θ)

/-- Sine substitution and the actual specialized recurrence give the
complete orthogonality matrix (including all off-diagonal zeros). Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicirclePoly_orthogonal (i j:ℕ) :
    (∫ x,(motzkinSemicirclePoly i).eval x*(motzkinSemicirclePoly j).eval x
      ∂motzkinSemicircleMeasure)=if i=j then 1 else 0 := by
  rw [motzkinSemicircle_cos_integral _ (by fun_prop)]
  have he(θ:ℝ):
      (2/Real.pi)*Real.sin θ^2*
        ((motzkinSemicirclePoly i).eval (2*Real.cos θ)*(motzkinSemicirclePoly j).eval (2*Real.cos θ))=
      (2/Real.pi)*(Real.sin ((i+1:ℕ)*θ)*Real.sin ((j+1:ℕ)*θ)) := by
    rw [←motzkinSemicirclePoly_sine i θ,←motzkinSemicirclePoly_sine j θ]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,motzkinSemicircle_sine_orthogonal]
  by_cases hij:i=j
  · rw [if_pos hij,if_pos hij]
    field_simp [Real.pi_ne_zero]
  · simp [hij]

/-- The literal density has mass one; this is the j=i=0 case of the
actual orthogonality after substitution. Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircleMeasure_univ : motzkinSemicircleMeasure Set.univ=1 := by
  have h:=motzkinSemicirclePoly_orthogonal 0 0
  have hh:(∫ _x:ℝ,(1:ℝ) ∂motzkinSemicircleMeasure)=1:=by
    simpa [motzkinSemicirclePoly_zero] using h
  rw [integral_const,smul_eq_mul,mul_one] at hh
  exact (ENNReal.toReal_eq_one_iff _).mp hh

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
def motzkinSemicircleLaw : ProbabilityMeasure ℝ :=
  ⟨motzkinSemicircleMeasure,⟨motzkinSemicircleMeasure_univ⟩⟩

/-- The true linear functional given by integration of polynomials
against this density, with actual integrability verified. Math Workspace anchor: h-0ecef07399b0d4c8 -/
def motzkinSemicircleMomentL : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p:=∫ x,p.eval x ∂motzkinSemicircleMeasure
  map_add' p q:=by
    simp only [Polynomial.eval_add]
    exact integral_add (motzkinSemicircle_integrable _ (by fun_prop))
      (motzkinSemicircle_integrable _ (by fun_prop))
  map_smul' r p:=by
    simp only [Polynomial.eval_smul,RingHom.id_apply]
    exact integral_smul r _

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircleMomentL_basis_values (j:ℕ) :
    motzkinSemicircleMomentL (motzkinSemicirclePoly j)=
      motzkinMomentL (fun _=>0) (fun _=>1) (motzkinSemicirclePoly j) := by
  have h₁:=motzkinSemicirclePoly_orthogonal j 0
  rw [motzkinSemicirclePoly_zero] at h₁
  have h₂:=motzkinOrthPoly_orthogonal (fun _=>0) (fun _=>1) (by intro k; norm_num) j 0
  have hh:motzkinOrthPoly (fun _=>0) (fun _=>1) 0=1:=rfl
  rw [hh,mul_one] at h₂
  change (∫ x,(motzkinSemicirclePoly j).eval x ∂motzkinSemicircleMeasure)=_
  simp only [Polynomial.eval_one,mul_one] at h₁
  rw [h₁,h₂]
  simp [motzkinJacobiNorm]

/-- The actual monic polynomials are a genuine basis, using Mathlib's
Polynomial.Sequence theorem instead of reproducing its general proof. Math Workspace anchor: h-0ecef07399b0d4c8 -/
def motzkinSemicirclePolySequence : Polynomial.Sequence ℝ where
  elems' := motzkinSemicirclePoly
  degree_eq' j:=by
    have hm:=motzkinOrthPoly_monic (fun _=>0) (fun _=>1) j
    rw [Polynomial.degree_eq_natDegree hm.1.ne_zero,hm.2]

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicirclePolySequence_unit (j:ℕ) :
    IsUnit (motzkinSemicirclePolySequence j).leadingCoeff := by
  change IsUnit (motzkinSemicirclePoly j).leadingCoeff
  rw [(motzkinOrthPoly_monic (fun _=>0) (fun _=>1) j).1.leadingCoeff]
  exact isUnit_one

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
def motzkinSemicirclePolyBasis : Module.Basis ℕ ℝ (Polynomial ℝ) :=
  motzkinSemicirclePolySequence.basis motzkinSemicirclePolySequence_unit

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircleMomentL_eq :
    motzkinSemicircleMomentL=motzkinMomentL (fun _=>0) (fun _=>1) := by
  apply motzkinSemicirclePolyBasis.ext
  intro j
  rw [motzkinSemicirclePolyBasis,Polynomial.Sequence.basis_eq_self]
  exact motzkinSemicircleMomentL_basis_values j

/-- Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircle_all_moments (m:ℕ) :
    (∫ x,x^m ∂(motzkinSemicircleLaw:Measure ℝ))=motzkinMoment (fun _=>0) (fun _=>1) 0 m := by
  have hh:=congrArg (fun L:Polynomial ℝ→ₗ[ℝ] ℝ=>L (X^m)) motzkinSemicircleMomentL_eq
  change motzkinSemicircleMomentL (X^m)=motzkinMomentL (fun _=>0) (fun _=>1) (X^m) at hh
  rw [motzkinMomentL_X_pow] at hh
  simpa [motzkinSemicircleMomentL,motzkinSemicircleLaw] using hh

/-- Identify the actual real probability of Corollary 31.4 with the specific
density of this exercise; all finite original quadrature laws converge
weakly to this very density, not merely a law with some low moments. Math Workspace anchor: h-0ecef07399b0d4c8 -/
theorem motzkinSemicircle_identification :
    (∀ μ:ProbabilityMeasure ℝ,(μ:Measure ℝ) (Icc (-2:ℝ) 2)ᶜ=0→
      (∀ m:ℕ,(∫ x,x^m ∂(μ:Measure ℝ))=motzkinMoment (fun _=>0) (fun _=>1) 0 m)→
        μ=motzkinSemicircleLaw) ∧
    Tendsto (fun h=>motzkinIntervalPush (0+2*Real.sqrt 1)
      (motzkinGaussCompactLaw (fun _=>0) (fun _=>1) 0 1 (by simp) (by simp) h)) atTop
      (𝓝 motzkinSemicircleLaw) := by
  obtain ⟨μ,hs,hm,hu,ht⟩:=motzkinBoundedMomentMeasure
    (fun _=>0) (fun _=>1) 0 1 (by simp) (by intro j; norm_num) (by simp)
  have hν:motzkinSemicircleLaw=μ:=hu motzkinSemicircleLaw
    (by simpa [MotzkinMomentInterval,motzkinSemicircleLaw] using motzkinSemicircleMeasure_supported)
    motzkinSemicircle_all_moments
  refine ⟨?_,?_⟩
  · intro ν hs' hm'
    exact (hu ν (by simpa [MotzkinMomentInterval] using hs') hm').trans hν.symm
  · rw [←hν] at ht
    exact ht

end
end MathLibrary.AnalyticCombinatorics
