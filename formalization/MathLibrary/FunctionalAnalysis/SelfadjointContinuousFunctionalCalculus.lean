-- Candidate Theorem 16.4: actual continuous spectral functions and polynomial limit characterization.
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ContinuousSqrt

set_option autoImplicit false
noncomputable section
open Set Filter Polynomial
open scoped Topology ComplexOrder
namespace MathLibrary.FunctionalAnalysis
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
local notation "Op" => H →L[ℂ] H

omit [Nontrivial H] in
/-- On a true selfadjoint spectrum, the usual complex polynomial restrictions
already form a star-closed subalgebra: conjugation of coefficients suffices.
This is the bridge from Mathlib's exact star Stone–Weierstrass theorem. -/
theorem selfadjointSpectralPolynomials_star_closed (A:Op) (hA:IsSelfAdjoint A) :
    ∀ f∈polynomialFunctions (spectrum ℂ A),
      star f∈polynomialFunctions (spectrum ℂ A) := by
  intro f hf
  change f∈(polynomialFunctions (spectrum ℂ A):Set (ContinuousMap (spectrum ℂ A) ℂ)) at hf
  change star f∈(polynomialFunctions (spectrum ℂ A):Set (ContinuousMap (spectrum ℂ A) ℂ))
  rw [polynomialFunctions_coe] at hf ⊢
  obtain ⟨q,rfl⟩:=hf
  refine ⟨q.map (starRingEnd ℂ),?_⟩
  ext x
  change (q.map (starRingEnd ℂ)).eval (x:ℂ)=star (q.eval (x:ℂ))
  have hreal : starRingEnd ℂ (x:ℂ)=(x:ℂ) := by
    exact Complex.conj_eq_iff_im.mpr (hA.im_eq_zero_of_mem_spectrum x.property)
  have hm:=Polynomial.eval_map_apply (p:=q) (starRingEnd ℂ) (x:ℂ)
  rw [hreal] at hm
  exact hm

omit [Nontrivial H] in
theorem selfadjointSpectralPolynomials_dense (A:Op) (hA:IsSelfAdjoint A) :
    (polynomialFunctions (spectrum ℂ A)).topologicalClosure=⊤ := by
  let P:=polynomialFunctions (spectrum ℂ A)
  have hs : star P≤P := by
    intro f hf
    have hsf : star f∈P := (P.mem_star_iff f).mp hf
    simpa only [star_star] using selfadjointSpectralPolynomials_star_closed A hA (star f) hsf
  have he : P.starClosure.toSubalgebra=P := by
    rw [Subalgebra.starClosure_toSubalgebra,sup_eq_left.mpr hs]
  have ht:=polynomialFunctions.starClosure_topologicalClosure (spectrum ℂ A)
  change P.starClosure.topologicalClosure=⊤ at ht
  have hh:=congrArg (fun S:StarSubalgebra ℂ (ContinuousMap (spectrum ℂ A) ℂ)=>S.toSubalgebra) ht
  change P.starClosure.topologicalClosure.toSubalgebra=(⊤ : StarSubalgebra ℂ (ContinuousMap (spectrum ℂ A) ℂ)).toSubalgebra at hh
  rw [StarSubalgebra.topologicalClosure_toSubalgebra_comm,he] at hh
  rw [StarSubalgebra.top_toSubalgebra] at hh
  exact hh

omit [Nontrivial H] in
/-- Every actual continuous function on the spectrum has a complex
polynomial sequence converging in its uniform norm topology. -/
theorem selfadjointSpectralPolynomials_sequence (A:Op) (hA:IsSelfAdjoint A)
    (f:ContinuousMap (spectrum ℂ A) ℂ) :
    ∃ p:ℕ→Polynomial ℂ,Tendsto (fun n=>Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n))
      atTop (𝓝 f) := by
  let P:=polynomialFunctions (spectrum ℂ A)
  have hf : f∈closure (P:Set (ContinuousMap (spectrum ℂ A) ℂ)) := by
    change f∈P.topologicalClosure
    rw [selfadjointSpectralPolynomials_dense A hA]
    exact Algebra.mem_top
  obtain ⟨u,hu,ht⟩:=mem_closure_iff_seq_limit.mp hf
  have he (n:ℕ) : ∃ p:Polynomial ℂ,
      Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) p=u n := by
    have hh:=hu n
    change u n∈(P:Set (ContinuousMap (spectrum ℂ A) ℂ)) at hh
    change u n∈(polynomialFunctions (spectrum ℂ A):Set (ContinuousMap (spectrum ℂ A) ℂ)) at hh
    rw [polynomialFunctions_coe] at hh
    exact hh
  choose p hp using he
  refine ⟨p,?_⟩
  have heq : (fun n=>Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n))=u := funext hp
  rw [heq]
  exact ht

omit [Nontrivial H] in
/-- Exact Mathlib continuous functional calculus agrees with the original
actual polynomial evaluation, for every polynomial. -/
theorem selfadjointCFC_polynomial (A:Op) (hA:IsSelfAdjoint A) (p:Polynomial ℂ) :
    cfcHom hA.isStarNormal (Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) p)=Polynomial.aeval A p := by
  rw [←cfc_polynomial p A hA.isStarNormal,cfc_apply p.eval A hA.isStarNormal p.continuousOn]
  try rfl

omit [Nontrivial H] in
theorem selfadjointCFC_polynomial_limit (A:Op) (hA:IsSelfAdjoint A)
    (f:ContinuousMap (spectrum ℂ A) ℂ) (p:ℕ→Polynomial ℂ)
    (hp:Tendsto (fun n=>Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n)) atTop (𝓝 f)) :
    Tendsto (fun n=>Polynomial.aeval A (p n)) atTop (𝓝 (cfcHom hA.isStarNormal f)) := by
  have h:=((cfcHom_continuous hA.isStarNormal).tendsto f).comp hp
  have he : (fun n=>cfcHom hA.isStarNormal (Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n)))=
      fun n=>Polynomial.aeval A (p n) := funext (fun n=>selfadjointCFC_polynomial A hA (p n))
  change Tendsto (fun n=>cfcHom hA.isStarNormal (Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n)))
    atTop (𝓝 (cfcHom hA.isStarNormal f)) at h
  rw [he] at h
  exact h

omit [Nontrivial H] in
/-- Existence and actual uniqueness of the value determined by every
uniform polynomial approximation sequence, not vacuous uniqueness. -/
theorem selfadjointCFC_limit_unique (A:Op) (hA:IsSelfAdjoint A)
    (f:ContinuousMap (spectrum ℂ A) ℂ) :
    ∃! B:Op,∀ p:ℕ→Polynomial ℂ,
      Tendsto (fun n=>Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n)) atTop (𝓝 f) →
      Tendsto (fun n=>Polynomial.aeval A (p n)) atTop (𝓝 B) := by
  refine ⟨cfcHom hA.isStarNormal f,selfadjointCFC_polynomial_limit A hA f,?_⟩
  intro B hB
  obtain ⟨p,hp⟩:=selfadjointSpectralPolynomials_sequence A hA f
  exact tendsto_nhds_unique (hB p hp) (selfadjointCFC_polynomial_limit A hA f p hp)

omit [Nontrivial H] in
theorem selfadjointCFC_real_positivity (A:Op) (hA:IsSelfAdjoint A)
    (f:ContinuousMap (spectrum ℂ A) ℂ) (hf:∀ x,(f x).im=0) :
    IsSelfAdjoint (cfcHom hA.isStarNormal f) ∧
      ((cfcHom hA.isStarNormal f).IsPositive ↔ ∀ x,0≤(f x).re) := by
  let φ:ContinuousMap (spectrum ℂ A) ℂ→⋆ₐ[ℂ] Op:=cfcHom hA.isStarNormal
  have hstar : star f=f := by
    ext x
    rw [ContinuousMap.star_apply]
    exact Complex.conj_eq_iff_im.mpr (hf x)
  refine ⟨?_,?_⟩
  · change star (φ f)=φ f
    rw [←map_star,hstar]
  · rw [←ContinuousLinearMap.nonneg_iff_isPositive,cfcHom_nonneg_iff hA.isStarNormal]
    constructor
    · intro h x
      exact (Complex.nonneg_iff.mp (h x)).1
    · intro h x
      exact Complex.nonneg_iff.mpr ⟨h x,(hf x).symm⟩

omit [Nontrivial H] in
/-- Complete original Theorem 16.4: actual C(K;ℂ), unique polynomial limits,
every algebra/star rule, attained uniform norm, full spectral mapping,
real-valued selfadjointness and positivity iff original pointwise condition. -/
theorem selfadjointCFC_source_16_4 (A:Op) (hA:IsSelfAdjoint A) :
    let φ:ContinuousMap (spectrum ℂ A) ℂ→⋆ₐ[ℂ] Op:=cfcHom hA.isStarNormal
    (∀ p:Polynomial ℂ,φ (Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) p)=Polynomial.aeval A p) ∧
    (∀ f:ContinuousMap (spectrum ℂ A) ℂ,∃ p:ℕ→Polynomial ℂ,
      Tendsto (fun n=>Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n)) atTop (𝓝 f)) ∧
    (∀ (f:ContinuousMap (spectrum ℂ A) ℂ) (p:ℕ→Polynomial ℂ),
      Tendsto (fun n=>Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n)) atTop (𝓝 f) →
      Tendsto (fun n=>Polynomial.aeval A (p n)) atTop (𝓝 (φ f))) ∧
    (∀ f:ContinuousMap (spectrum ℂ A) ℂ,∃! B:Op,∀ p:ℕ→Polynomial ℂ,
      Tendsto (fun n=>Polynomial.toContinuousMapOnAlgHom (spectrum ℂ A) (p n)) atTop (𝓝 f) →
      Tendsto (fun n=>Polynomial.aeval A (p n)) atTop (𝓝 B)) ∧
    (∀ (f g:ContinuousMap (spectrum ℂ A) ℂ),φ (f+g)=φ f+φ g) ∧
    (∀ (c:ℂ) (f:ContinuousMap (spectrum ℂ A) ℂ),φ (c•f)=c•φ f) ∧
    (∀ (f g:ContinuousMap (spectrum ℂ A) ℂ),φ (f*g)=φ f*φ g) ∧
    φ 1=1 ∧
    (∀ f:ContinuousMap (spectrum ℂ A) ℂ,φ (star f)=star (φ f)) ∧
    (∀ f:ContinuousMap (spectrum ℂ A) ℂ,‖φ f‖=‖f‖) ∧
    (∀ f:ContinuousMap (spectrum ℂ A) ℂ,spectrum ℂ (φ f)=range f) ∧
    (∀ f:ContinuousMap (spectrum ℂ A) ℂ,(∀ x,(f x).im=0)→
      IsSelfAdjoint (φ f) ∧ ((φ f).IsPositive↔∀ x,0≤(f x).re)) := by
  dsimp only
  let φ:ContinuousMap (spectrum ℂ A) ℂ→⋆ₐ[ℂ] Op:=cfcHom hA.isStarNormal
  exact ⟨selfadjointCFC_polynomial A hA,selfadjointSpectralPolynomials_sequence A hA,
    selfadjointCFC_polynomial_limit A hA,selfadjointCFC_limit_unique A hA,
    map_add φ,fun c f=>map_smul φ c f,map_mul φ,map_one φ,map_star φ,
    fun f=>norm_cfcHom A f hA.isStarNormal,
    cfcHom_map_spectrum hA.isStarNormal,selfadjointCFC_real_positivity A hA⟩
end MathLibrary.FunctionalAnalysis
