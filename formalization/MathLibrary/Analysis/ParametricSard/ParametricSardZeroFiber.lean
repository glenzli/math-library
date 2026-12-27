import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse

open Set
open scoped ContDiff ENat Topology

namespace MathLibrary.Analysis.ParametricSard

variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A regular zero has an actual smooth parametrization from an open subset
of its derivative's kernel. At every point of this chart, the range of the
parametrization's derivative is the kernel of the original derivative there.

Math Workspace anchor: h-cb08f36b45a94744
-/
theorem exists_smooth_zeroFiber_parametrization {Ω : Set X} (hΩ : IsOpen Ω)
    {f : X → G} (hf : ContDiffOn ℝ ∞ f Ω) {a : X} (ha : a ∈ Ω) (hZero : f a = 0)
    (hSurj : Function.Surjective (fderiv ℝ f a)) :
    ∃ (W : Set X) (V : Set (fderiv ℝ f a).ker) (ψ : (fderiv ℝ f a).ker → X),
      IsOpen W ∧ a ∈ W ∧ W ⊆ Ω ∧ IsOpen V ∧ 0 ∈ V ∧ ψ 0 = a ∧
        ContDiffOn ℝ ∞ ψ V ∧ ψ '' V = {x ∈ W | f x = 0} ∧
        ∀ y ∈ V, (fderiv ℝ ψ y).range = (fderiv ℝ f (ψ y)).ker := by
  letI hCompleteG : CompleteSpace G := FiniteDimensional.complete ℝ G
  let D := fderiv ℝ f a
  letI hCompleteKer : CompleteSpace ↥D.ker := D.isComplete_ker.completeSpace_coe
  have hDTop : D.range = ⊤ := D.range_eq_top_of_surjective hSurj
  obtain ⟨S, hS⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hSurj
  have hComp : D.ker.ClosedComplemented := D.closedComplemented_ker_of_rightInverse S hS
  have hStrict : HasStrictFDerivAt f D a :=
    (hf.contDiffAt (hΩ.mem_nhds ha)).hasStrictFDerivAt (by simp)
  let φ := hStrict.implicitFunctionDataOfComplemented f D hDTop hComp
  let e₀ := hStrict.implicitToOpenPartialHomeomorphOfComplemented f D hDTop hComp
  have hForward : ContDiffOn ℝ ∞ (e₀ : X → G × D.ker) Ω := by
    change ContDiffOn ℝ ∞ (fun x => (f x, (Classical.choose hComp) (x - a))) Ω
    exact hf.prodMk ((Classical.choose hComp).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn
  let R := range ((↑) : (X ≃L[ℝ] G × D.ker) → X →L[ℝ] G × D.ker)
  let W₀ := Ω ∩ fderiv ℝ (e₀ : X → G × D.ker) ⁻¹' R
  have hW₀ : IsOpen W₀ := ContinuousOn.isOpen_inter_preimage
    (hForward.continuousOn_fderiv_of_isOpen hΩ (by simp)) hΩ ContinuousLinearEquiv.isOpen
  have haW₀ : a ∈ W₀ := by
    refine ⟨ha, ?_⟩
    exact @ImplicitFunctionData.isInvertible_fderiv_prodFun ℝ inferInstance
      X inferInstance inferInstance inferInstance G inferInstance inferInstance hCompleteG
      ↥D.ker inferInstance inferInstance hCompleteKer φ
  let e := e₀.restrOpen W₀ hW₀
  have hSource : e.source = e₀.source ∩ W₀ := e₀.restrOpen_source W₀ hW₀
  have hSourceW₀ : e.source ⊆ W₀ := by rw [hSource]; exact inter_subset_right
  have hSourceΩ : e.source ⊆ Ω := fun _ hx => (hSourceW₀ hx).1
  have haSource : a ∈ e.source := by
    rw [hSource]
    exact ⟨hStrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hDTop hComp, haW₀⟩
  have hAtBase : e a = (0, (0 : D.ker)) := by
    change e₀ a = _
    simpa only [hZero] using
      hStrict.implicitToOpenPartialHomeomorphOfComplemented_self hDTop hComp
  have hFirst (x : X) : (e x).1 = f x :=
    hStrict.implicitToOpenPartialHomeomorphOfComplemented_fst hDTop hComp x
  have hForwardDerivative {z : G × D.ker} (hz : z ∈ e.target) :
      ∃ A : X ≃L[ℝ] G × D.ker,
        HasFDerivAt e (A : X →L[ℝ] G × D.ker) (e.symm z) := by
    have hx := e.map_target hz
    obtain ⟨A, hA⟩ := (hSourceW₀ hx).2
    have hDiff := (hForward.contDiffAt (hΩ.mem_nhds (hSourceΩ hx))).differentiableAt (by simp)
    exact ⟨A, hA.symm ▸ hDiff.hasFDerivAt⟩
  have hInverseSmooth : ContDiffOn ℝ ∞ (e.symm : G × D.ker → X) e.target := by
    intro z hz
    obtain ⟨A, hA⟩ := hForwardDerivative hz
    have hAt := hForward.contDiffAt (hΩ.mem_nhds (hSourceΩ (e.map_target hz)))
    exact (e.contDiffAt_symm hz hA hAt).contDiffWithinAt
  let J (y : D.ker) := ((0 : G), y)
  let V := J ⁻¹' e.target
  let ψ (y : D.ker) := e.symm (J y)
  have hJ : ContDiff ℝ ∞ J := contDiff_const.prodMk contDiff_id
  have hV : IsOpen V := e.open_target.preimage hJ.continuous
  have h0V : 0 ∈ V := by
    change (0, (0 : D.ker)) ∈ e.target
    rw [← hAtBase]
    exact e.map_source haSource
  have hψ0 : ψ 0 = a := by
    change e.symm (0, (0 : D.ker)) = a
    rw [← hAtBase, e.left_inv haSource]
  refine ⟨e.source, V, ψ, e.open_source, haSource, hSourceΩ, hV, h0V, hψ0,
    hInverseSmooth.comp hJ.contDiffOn (fun _ hy => hy), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_target hy, ?_⟩
      rw [← hFirst (ψ y)]
      exact congrArg Prod.fst (e.right_inv hy)
    · intro hx
      have hPair : J (e x).2 = e x := Prod.ext ((hFirst x).trans hx.2).symm rfl
      refine ⟨(e x).2, ?_, ?_⟩
      · change J (e x).2 ∈ e.target
        rw [hPair]
        exact e.map_source hx.1
      · change e.symm (J (e x).2) = x
        rw [hPair, e.left_inv hx.1]
  · intro y hy
    obtain ⟨A, hA⟩ := hForwardDerivative (show J y ∈ e.target from hy)
    have hJDeriv : HasFDerivAt J (ContinuousLinearMap.inr ℝ G D.ker) y :=
      hasFDerivAt_prodMk_right (0 : G) y
    have hψDeriv : HasFDerivAt ψ ((A.symm : G × D.ker →L[ℝ] X).comp
        (ContinuousLinearMap.inr ℝ G D.ker)) y := (e.hasFDerivAt_symm hy hA).comp y hJDeriv
    have hFirstDeriv : HasFDerivAt f ((ContinuousLinearMap.fst ℝ G D.ker).comp
        (A : X →L[ℝ] G × D.ker)) (ψ y) := by
      rw [← funext hFirst]
      exact hA.fst
    change (fderiv ℝ ψ y).range = (fderiv ℝ f (ψ y)).ker
    rw [hψDeriv.fderiv, hFirstDeriv.fderiv]
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      change (A (A.symm (0, w))).1 = 0
      rw [A.apply_symm_apply]
    · intro hv
      change (A v).1 = 0 at hv
      refine ⟨(A v).2, ?_⟩
      change A.symm (0, (A v).2) = v
      have hPair : ((0 : G), (A v).2) = A v := Prod.ext hv.symm rfl
      rw [hPair, A.symm_apply_apply]

end MathLibrary.Analysis.ParametricSard
