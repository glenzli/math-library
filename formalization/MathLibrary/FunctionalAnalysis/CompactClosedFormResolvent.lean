-- Candidate Ex18.5: actual compact form inclusion, actual bounded resolvent,
-- complete orthogonal eigenbasis and exactly related partial-operator eigenvalues.
import MathLibrary.FunctionalAnalysis.ClosedFormRepresentation
import MathLibrary.FunctionalAnalysis.OrderedCompactSpectralDecomposition

set_option autoImplicit false
noncomputable section
open Set Filter Module End
open scoped Topology BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The actual H-resolvent is the compact inclusion composed with the bounded form lift. -/
theorem closedForm_resolvent_compact (J:V →L[ℂ] H) (hc:IsCompactOperator J) :
    IsCompactOperator (closedFormResolvent J) := hc.comp_clm J.adjoint

/-- A nonzero eigenvector of the actual resolvent yields an element of the actual
partial operator domain with reciprocal shifted eigenvalue. -/
theorem closedForm_resolvent_eigen_to_operator (J:V →L[ℂ] H) (hi:Function.Injective J)
    (hd:DenseRange J) (hJ:‖J‖≤1) (e:H) (μ:ℂ) (hm:μ≠0)
    (he:closedFormResolvent J e=μ • e) :
    ∃ x:(closedFormOperator J hi hd).domain,(x:H)=e ∧
      closedFormOperator J hi hd x=(μ⁻¹-1) • e := by
  let A:=closedFormOperator J hi hd
  let T:=closedFormResolvent J
  have h:=closedFormOperator_properties J hi hd hJ
  have hob := h.2.2.2.2.2.1
  obtain ⟨x,hx,hAx⟩:=hob (μ⁻¹ • e)
  have hx' : (x:H)=e := by
    change (x:H)=T (μ⁻¹ • e) at hx
    rw [map_smul,he,smul_smul,inv_mul_cancel₀ hm,one_smul] at hx
    exact hx
  refine ⟨x,hx',?_⟩
  rw [hx'] at hAx
  rw [sub_smul,one_smul]
  exact eq_sub_of_add_eq hAx

/-- Conversely every actual partial-operator eigenvector gives a nonzero resolvent eigenvalue. -/
theorem closedForm_operator_eigen_to_resolvent (J:V →L[ℂ] H) (hi:Function.Injective J)
    (hd:DenseRange J) (hJ:‖J‖≤1) (x:(closedFormOperator J hi hd).domain)
    (hx:(x:H)≠0) (lam:ℂ) (he:closedFormOperator J hi hd x=lam • (x:H)) :
    lam+1≠0 ∧ closedFormResolvent J (x:H)=(lam+1)⁻¹ • (x:H) := by
  let T:=closedFormResolvent J
  have h:= (closedFormOperator_properties J hi hd hJ).2.2.2.2.2.2 x
  have he' : closedFormOperator J hi hd x+(x:H)=(lam+1) • (x:H) := by rw [he,add_smul,one_smul]
  rw [he'] at h
  change T ((lam+1) • (x:H))=(x:H) at h
  have hz : lam+1≠0 := by
    intro hz
    rw [hz,zero_smul,map_zero] at h
    exact hx h.symm
  refine ⟨hz,?_⟩
  rw [map_smul] at h
  calc
    T (x:H)=(lam+1)⁻¹ • ((lam+1) • T (x:H)) := by rw [smul_smul,inv_mul_cancel₀ hz,one_smul]
    _=(lam+1)⁻¹ • (x:H) := by rw [h]

/-- Injectivity and positivity eliminate zero-padding in the ordered spectral
list when the actual Hilbert space is infinite-dimensional. -/
theorem compact_positive_injective_spectral_basis (T:H →L[ℂ] H)
    (hc:IsCompactOperator T) (hs:T.IsSymmetric) (hi:Function.Injective T)
    (hp:∀ f:H,0≤(⟪f,T f⟫).re) (hinf:¬FiniteDimensional ℂ H) :
    (∀ n,0<spectralValue T hc hs n) ∧
    Orthonormal ℂ (spectralVector T hc hs) ∧ Dense (Submodule.span ℂ (range (spectralVector T hc hs)):Set H) ∧
    Tendsto (spectralValue T hc hs) atTop (𝓝 0) := by
  classical
  let e:=spectralVector T hc hs
  let μ:=spectralValue T hc hs
  let K:=Submodule.span ℂ (range e)
  have hker : LinearMap.ker T.toLinearMap=⊥:=LinearMap.ker_eq_bot.mpr hi
  have hK : K.topologicalClosure=⊤ := by
    have h:=spectral_kernel_eq_orthogonal T hc hs
    change K.topologicalClosure.orthogonal=LinearMap.ker T.toLinearMap at h
    rw [hker] at h
    exact Submodule.orthogonal_eq_bot_iff.mp h
  have hd : Dense (K:Set H) := Submodule.dense_iff_topologicalClosure_eq_top.mpr hK
  have hn (n:ℕ) : μ n≠0 := by
    intro hz
    let L:=Submodule.span ℂ ((Finset.range n).image e:Set H)
    letI : FiniteDimensional ℂ L:=FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
    have hle:K≤L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj:j<n
      · exact Submodule.subset_span (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)
      · have hμ:=spectral_active_prefix T hc hs n j (Nat.le_of_not_gt hj) hz
        have he0 : e j=0 := (spectral_vector_zero_or_unit T hc hs j).1 hμ
        rw [he0]
        exact L.zero_mem
    have htop : (⊤:Submodule ℂ H)≤L := by
      rw [←hK]
      exact K.topologicalClosure_minimal hle L.closed_of_finiteDimensional
    have hLt:L=⊤ := top_le_iff.mp htop
    exact hinf (FiniteDimensional.of_surjective L.subtype (fun x=>⟨⟨x,by rw [hLt]; trivial⟩,rfl⟩))
  have hnorm (n:ℕ) : ‖e n‖=1 := (spectral_vector_zero_or_unit T hc hs n).2 (hn n)
  have hμ (n:ℕ) : 0<μ n := by
    have h:=hp (e n)
    have hE : T (e n)=(μ n:ℂ) • e n:=spectral_vector_eigen_original T hc hs n
    rw [hE,inner_smul_right,Complex.mul_re] at h
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    have hdiag : (⟪e n,e n⟫).re=‖e n‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    rw [hdiag,hnorm] at h
    norm_num at h
    exact lt_of_le_of_ne h (Ne.symm (hn n))
  have hon:Orthonormal ℂ e := (spectral_active_orthonormal T hc hs).comp
    (f:=fun n:ℕ=>(⟨n,hn n⟩:{j:ℕ // spectralValue T hc hs j≠0}))
    (fun n m h=>congrArg Subtype.val h)
  exact ⟨hμ,hon,hd,spectral_values_tendsto_zero T hc hs⟩

/-- Full paired exercise: complete true spectral sequence for the actual compact
resolvent, strict positive eigenvalues tending to zero, all and only the
reciprocal shifted eigenvalues of the original partial selfadjoint operator. -/
theorem compact_closedForm_source_exercise_18_5 (J:V →L[ℂ] H) (hi:Function.Injective J)
    (hd:DenseRange J) (hJ:‖J‖≤1) (hc:IsCompactOperator J) (hinf:¬FiniteDimensional ℂ H) :
    IsCompactOperator (closedFormResolvent J) ∧
    ∃ e:ℕ→H,∃ μ:ℕ→ℝ,Orthonormal ℂ e ∧ Dense (Submodule.span ℂ (range e):Set H) ∧
      (∀ n,0<μ n) ∧ Tendsto μ atTop (𝓝 0) ∧
      (∀ n,closedFormResolvent J (e n)=(μ n:ℂ) • e n ∧
        ∃ x:(closedFormOperator J hi hd).domain,(x:H)=e n ∧ closedFormOperator J hi hd x=((μ n:ℂ)⁻¹-1) • e n) ∧
      (∀ lam:ℂ,(∃ x:(closedFormOperator J hi hd).domain,(x:H)≠0 ∧ closedFormOperator J hi hd x=lam • (x:H)) ↔
        ∃ n,lam=(μ n:ℂ)⁻¹-1) := by
  let T:=closedFormResolvent J
  have hcomp:=closedForm_resolvent_compact J hc
  have hself:=closedForm_resolvent_selfadjoint_positive J
  have hs:T.IsSymmetric:=ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself.1
  let e:=spectralVector T hcomp hs
  let μ:=spectralValue T hcomp hs
  obtain ⟨hμ,hon,hdense,hlim⟩:=compact_positive_injective_spectral_basis T hcomp hs (closedForm_resolvent_injective J hi hd) hself.2 hinf
  have he (n:ℕ):T (e n)=(μ n:ℂ) • e n:=spectral_vector_eigen_original T hcomp hs n
  refine ⟨hcomp,e,μ,hon,hdense,hμ,hlim,?_,?_⟩
  · intro n
    exact ⟨he n,closedForm_resolvent_eigen_to_operator J hi hd hJ (e n) (μ n:ℂ) (by exact_mod_cast (ne_of_gt (hμ n))) (he n)⟩
  · intro lam
    constructor
    · rintro ⟨x,hx,hA⟩
      obtain ⟨hlam,hR⟩:=closedForm_operator_eigen_to_resolvent J hi hd hJ x hx lam hA
      have heig:HasEigenvalue T.toLinearMap (lam+1)⁻¹:=hasEigenvalue_of_hasEigenvector
        (x:=(x:H)) ⟨mem_eigenspace_iff.mpr hR,hx⟩
      obtain ⟨n,hn⟩:=(spectral_all_eigenvalues T hcomp hs (lam+1)⁻¹ (inv_ne_zero hlam)).mp heig
      refine ⟨n,?_⟩
      change (μ n:ℂ)=(lam+1)⁻¹ at hn
      rw [hn,inv_inv,add_sub_cancel_right]
    · rintro ⟨n,rfl⟩
      obtain ⟨x,hx,hA⟩:=closedForm_resolvent_eigen_to_operator J hi hd hJ (e n) (μ n:ℂ) (by exact_mod_cast ne_of_gt (hμ n)) (he n)
      refine ⟨x,?_,?_⟩
      · rw [hx]
        exact hon.ne_zero n
      · rw [hx]
        exact hA
end MathLibrary.FunctionalAnalysis
