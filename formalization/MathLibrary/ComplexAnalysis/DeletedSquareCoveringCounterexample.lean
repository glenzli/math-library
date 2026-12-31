import MathLibrary.ComplexAnalysis.HolomorphicLocalInverse
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace MathLibrary.ComplexAnalysis
open Complex Set Metric Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
def deletedSquareDomain : Set ℂ := {z | z≠0 ∧ z≠1}

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
noncomputable def deletedSquareMap (z : deletedSquareDomain) : ({0}ᶜ : Set ℂ) :=
  ⟨(z:ℂ)^2,pow_ne_zero 2 z.property.1⟩

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
theorem deleted_square_surjective : Function.Surjective deletedSquareMap := by
  intro y
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (y:ℂ) (n:=2) (by norm_num)
  have h0 : w≠0 := by
    intro he
    subst w
    have hy : (y:ℂ)≠0 := y.property
    simp at hw
    exact hy hw.symm
  by_cases h1 : w=1
  · refine ⟨⟨-w,neg_ne_zero.mpr h0,?_⟩,?_⟩
    · rw [h1]; norm_num
    · apply Subtype.ext
      change (-w)^2=(y:ℂ)
      rw [neg_sq,hw]
  · exact ⟨⟨w,h0,h1⟩,Subtype.ext hw⟩

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
theorem deleted_square_holomorphic_local_inverse (a : deletedSquareDomain) :
    ∃ U V : Set ℂ,∃ g : ℂ→ℂ,
      IsOpen U ∧ IsOpen V ∧ (a:ℂ)∈U ∧ (a:ℂ)^2∈V ∧
      U⊆deletedSquareDomain ∧ V⊆({0}ᶜ : Set ℂ) ∧
      BijOn (fun z : ℂ=>z^2) U V ∧ MapsTo g V U ∧ InvOn g (fun z : ℂ=>z^2) U V ∧
      DifferentiableOn ℂ g V := by
  have ho : IsOpen deletedSquareDomain :=
    (isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set ℂ)).inter (isClosed_singleton.isOpen_compl : IsOpen ({1}ᶜ : Set ℂ))
  have hd : DifferentiableOn ℂ (fun z : ℂ=>z^2) deletedSquareDomain :=
    (differentiable_id.fun_pow 2).differentiableOn
  have hder : deriv (fun z : ℂ=>z^2) (a:ℂ)≠0 := by
    rw [(hasDerivAt_pow 2 (a:ℂ)).deriv]
    simpa using mul_ne_zero (by norm_num : (2:ℂ)≠0) a.property.1
  obtain ⟨U,V,g,hU,hV,ha,hfa,hsub,hbij,hmap,hinv,hg,_⟩ :=
    holomorphic_local_inverse_of_deriv_ne_zero ho a.property hd hder
  refine ⟨U,V,g,hU,hV,ha,hfa,hsub,?_,hbij,hmap,hinv,hg⟩
  intro y hy
  have hn : (g y)≠0 := (hsub (hmap hy)).1
  rw [←hinv.2 hy]
  exact pow_ne_zero 2 hn

private noncomputable def deletedSquareDenominator (t : I) : ℂ := 2-((t:ℝ):ℂ)

private theorem denominator_ne (t : I) : deletedSquareDenominator t≠0 := by
  intro he
  have h:=congrArg Complex.re he
  simp [deletedSquareDenominator] at h
  linarith [t.property.2]

private theorem denominator_cont : Continuous deletedSquareDenominator := by
  unfold deletedSquareDenominator
  fun_prop

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
noncomputable def deletedSquarePath (t : I) : ({0}ᶜ : Set ℂ) :=
  ⟨deletedSquareDenominator t^2,pow_ne_zero 2 (denominator_ne t)⟩

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
theorem deleted_square_path_continuous : Continuous deletedSquarePath :=
  (denominator_cont.pow 2).subtype_mk _

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
theorem deleted_square_no_complete_lift
    (u : I→deletedSquareDomain) (hc : Continuous u)
    (h0 : (u 0:ℂ)=2) (hproj : ∀ t,deletedSquareMap (u t)=deletedSquarePath t) : False := by
  let q : I→ℂ := fun t=>(u t:ℂ)/deletedSquareDenominator t
  have hq : Continuous q := (continuous_subtype_val.comp hc).div denominator_cont denominator_ne
  have hsq (t : I) : q t ^2=1 := by
    have hp : (u t:ℂ)^2=deletedSquareDenominator t^2 := congrArg Subtype.val (hproj t)
    change ((u t:ℂ)/deletedSquareDenominator t)^2=1
    rw [div_pow,hp,div_self (pow_ne_zero 2 (denominator_ne t))]
  have hset : MapsTo q univ ({1,-1} : Set ℂ) := by
    intro t _
    have h : q t ^2=(1:ℂ)^2 := by simpa using hsq t
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh|hh
    · exact Or.inl hh
    · exact Or.inr hh
  have hd : IsDiscrete ({1,-1}:Set ℂ) := ((Set.finite_singleton (-1:ℂ)).insert (1:ℂ)).isDiscrete
  have heq := isPreconnected_univ.constant_of_mapsTo hd hq.continuousOn hset (mem_univ (1:I)) (mem_univ (0:I))
  have hq0 : q 0=1 := by simp [q,h0,deletedSquareDenominator]
  have hq1 : q 1=(u 1:ℂ) := by norm_num [q,deletedSquareDenominator]
  exact (u 1).property.2 (hq1.symm.trans (heq.trans hq0))

/-- Math Workspace anchor: h-4ec8b7249f83889f -/
theorem deleted_square_not_covering : ¬ IsCoveringMap deletedSquareMap := by
  intro hc
  let γ : C(I,({0}ᶜ : Set ℂ)) := ⟨deletedSquarePath,deleted_square_path_continuous⟩
  let e : deletedSquareDomain := ⟨2,by constructor <;> norm_num⟩
  have he : γ 0=deletedSquareMap e := by
    apply Subtype.ext
    simp [γ,e,deletedSquarePath,deletedSquareMap,deletedSquareDenominator]
  obtain ⟨Γ,hΓ,hΓ0⟩ := hc.exists_path_lifts γ e he
  apply deleted_square_no_complete_lift Γ Γ.continuous
  · rw [hΓ0]
  · intro t
    exact congrFun hΓ t

end MathLibrary.ComplexAnalysis
