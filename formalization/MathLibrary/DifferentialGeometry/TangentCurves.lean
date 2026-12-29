import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Module.TransferInstance

/-! The tangent space as a quotient of actual smooth interval curves. -/
namespace MathLibrary.DifferentialGeometry.TangentCurves
open Set Filter Manifold ChartedSpace IsManifold
open scoped Topology ContDiff

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A representative has its own genuine open interval of definition.
Outside that interval, the total Lean function is immaterial. -/
structure Curve (p : M) where
  domain : Set ℝ
  domain_open : IsOpen domain
  domain_interval : OrdConnected domain
  zero_mem : (0 : ℝ) ∈ domain
  toFun : ℝ → M
  at_zero : toFun 0 = p
  smooth : ContMDiffOn (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) ∞ toFun domain

variable {E}
variable {E' E'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
variable {N P : Type*} [TopologicalSpace N] [ChartedSpace E' N]
  [TopologicalSpace P] [ChartedSpace E'' P]
variable [IsManifold (𝓘(ℝ,E)) ∞ M] [IsManifold (𝓘(ℝ,E')) ∞ N]
  [IsManifold (𝓘(ℝ,E'')) ∞ P]

noncomputable def velocity {p : M} (e : OpenPartialHomeomorph M E) (γ : Curve E p) : E :=
  deriv (e ∘ γ.toFun) 0

omit [IsManifold (𝓘(ℝ,E)) ∞ M] in
private theorem smoothAt_zero {p : M} (γ : Curve E p) :
    ContMDiffAt (𝓘(ℝ,ℝ)) (𝓘(ℝ,E)) ∞ γ.toFun 0 :=
  γ.smooth.contMDiffAt (γ.domain_open.mem_nhds γ.zero_mem)

private theorem has_velocity {p : M} (γ : Curve E p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) :
    HasDerivAt (e ∘ γ.toFun) (velocity e γ) 0 := by
  have h := (contMDiffAt_of_mem_maximalAtlas he hp).comp_of_eq
    (smoothAt_zero γ) γ.at_zero
  exact (h.contDiffAt.differentiableAt (by simp)).hasDerivAt

/-- Composition actually preserves the smooth representative and its parameter interval. -/
def mapCurve {p : M} (F : M → N)
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F) (γ : Curve E p) :
    Curve E' (F p) where
  domain := γ.domain
  domain_open := γ.domain_open
  domain_interval := γ.domain_interval
  zero_mem := γ.zero_mem
  toFun := F ∘ γ.toFun
  at_zero := congrArg F γ.at_zero
  smooth := hF.comp_contMDiffOn γ.smooth

private theorem velocity_formula {p : M} (γ : Curve E p) {F : M → N}
    (hF : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F p)
    {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N E'}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (he' : e' ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N) (hq : F p ∈ e'.source) :
    deriv (e' ∘ F ∘ γ.toFun) 0 =
      fderiv ℝ (e' ∘ F ∘ e.symm) (e p) (velocity e γ) := by
  have hx := e.map_source hp
  have hinv := contMDiffAt_symm_of_mem_maximalAtlas he hx
  have hF' := hF.comp_of_eq hinv (e.left_inv hp)
  have hcoord := (contMDiffAt_of_mem_maximalAtlas he' hq).comp_of_eq hF' (by
    simp [Function.comp_apply, e.left_inv hp])
  have hd := hcoord.contDiffAt.differentiableAt (by simp)
  have hchain := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (has_velocity γ he hp) (by
    simp [γ.at_zero])
  have hout : ∀ᶠ t in 𝓝 0, γ.toFun t ∈ e.source :=
    (smoothAt_zero γ).continuousAt (by
      rw [γ.at_zero]
      exact e.open_source.mem_nhds hp)
  have heq : (e' ∘ F ∘ γ.toFun) =ᶠ[𝓝 0] ((e' ∘ (F ∘ e.symm)) ∘ (e ∘ γ.toFun)) := by
    filter_upwards [hout] with t ht
    simp [Function.comp_apply, e.left_inv ht]
  exact (hchain.congr_of_eventuallyEq heq).deriv

/-- Math Workspace anchor: h-2a9d0cd46829fb83
Transition of actual representative velocities by the derivative of the chart change. -/
theorem velocity_switch {p : M} (γ : Curve E p) {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (he' : e' ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp' : p ∈ e'.source) :
    velocity e' γ = fderiv ℝ (e' ∘ e.symm) (e p) (velocity e γ) := by
  simpa [velocity] using velocity_formula γ (F := id)
    (contMDiffAt_id (I := 𝓘(ℝ,E)) (x := p)) he hp he' hp'

/-- Math Workspace anchor: h-2a9d0cd46829fb83
The equality criterion for curves holds in one chart exactly when it holds in another. -/
theorem velocity_eq_iff {p : M} (γ δ : Curve E p) {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (he' : e' ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp' : p ∈ e'.source) :
    velocity e γ = velocity e δ ↔ velocity e' γ = velocity e' δ := by
  constructor
  · intro h
    rw [velocity_switch γ he hp he' hp', velocity_switch δ he hp he' hp', h]
  · intro h
    rw [velocity_switch γ he' hp' he hp, velocity_switch δ he' hp' he hp, h]

/-- Every vector in a chart is the derivative of an actual local straight-line
representative, using smoothness of the inverse chart on its open range. -/
private theorem exists_velocity {p : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) (a : E) :
    ∃ γ : Curve E p, velocity e γ = a := by
  let L : ℝ → E := fun t => e p + t • a
  have hL0 : L 0 = e p := by simp [L]
  have hL : ContDiff ℝ ∞ L := by
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have htarget : L ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    hL.continuous.continuousAt (by rw [hL0]; exact e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp htarget
  have hsub' : Ioo (-ε) ε ⊆ L ⁻¹' e.target := by
    simpa [Real.ball_eq_Ioo] using hsub
  let γ : Curve E p :=
    { domain := Ioo (-ε) ε
      domain_open := isOpen_Ioo
      domain_interval := ordConnected_Ioo
      zero_mem := ⟨neg_neg_of_pos hε,hε⟩
      toFun := e.symm ∘ L
      at_zero := by simp [hL0, e.left_inv hp]
      smooth := (contMDiffOn_symm_of_mem_maximalAtlas he).comp
        hL.contMDiff.contMDiffOn hsub' }
  refine ⟨γ, ?_⟩
  have hline : HasDerivAt L a 0 := by
    simpa [L] using (hasDerivAt_const_add_iff (e p)).mpr
      ((hasDerivAt_id (0 : ℝ)).smul_const a)
  have heq : (e ∘ γ.toFun) =ᶠ[𝓝 0] L := by
    filter_upwards [htarget] with t ht
    exact e.right_inv ht
  exact (hline.congr_of_eventuallyEq heq).deriv

variable (E)
def curveSetoid (p : M) : Setoid (Curve E p) where
  r γ δ := velocity (chartAt E p) γ = velocity (chartAt E p) δ
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Actual quotient, not the model vector space used for efficient coordinates. -/
def Tangent (p : M) := Quotient (curveSetoid E p)

variable {E}
def cls {p : M} (γ : Curve E p) : Tangent E p := Quotient.mk _ γ

/-- Math Workspace anchor: h-2a9d0cd46829fb83
This quotient realizes the coordinate-independent relation, for every genuine chart. -/
theorem cls_eq_iff {p : M} (γ δ : Curve E p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) :
    cls γ = cls δ ↔ velocity e γ = velocity e δ := by
  change Quotient.mk (curveSetoid E p) γ = Quotient.mk (curveSetoid E p) δ ↔ _
  constructor
  · intro h
    exact (velocity_eq_iff γ δ (chart_mem_maximalAtlas p) (mem_chart_source E p) he hp).mp
      (Quotient.exact h)
  · intro h
    exact Quotient.sound ((velocity_eq_iff γ δ (chart_mem_maximalAtlas p)
      (mem_chart_source E p) he hp).mpr h)

/-- Math Workspace anchor: h-2a9d0cd46829fb83
The textbook definition uses existence of one compatible chart through the point.
The concrete quotient has exactly that equivalence relation. -/
theorem cls_eq_iff_exists_chart {p : M} (γ δ : Curve E p) :
    cls γ = cls δ ↔ ∃ e : OpenPartialHomeomorph M E,
      e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M ∧ p ∈ e.source ∧ velocity e γ = velocity e δ := by
  constructor
  · intro h
    exact ⟨chartAt E p,chart_mem_maximalAtlas p,mem_chart_source E p,
      (cls_eq_iff γ δ (chart_mem_maximalAtlas p) (mem_chart_source E p)).mp h⟩
  · rintro ⟨e,he,hp,h⟩
    exact (cls_eq_iff γ δ he hp).mpr h

noncomputable def coordinate {p : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) : Tangent E p → E :=
  Quotient.lift (velocity e) fun γ δ h =>
    (velocity_eq_iff γ δ (chart_mem_maximalAtlas p) (mem_chart_source E p) he hp).mp h

/-- Math Workspace anchor: h-2a9d0cd46829fb83
Every chart induces a bijection from the curve quotient onto its complete vector model. -/
theorem coordinate_bijective {p : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) :
    Function.Bijective (coordinate he hp) := by
  constructor
  · intro v w
    refine Quotient.inductionOn₂ v w ?_
    intro γ δ h
    exact (cls_eq_iff γ δ he hp).mpr h
  · intro a
    obtain ⟨γ, hγ⟩ := exists_velocity he hp a
    exact ⟨cls γ, hγ⟩

noncomputable def coordinateEquiv {p : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) : Tangent E p ≃ E :=
  Equiv.ofBijective (coordinate he hp) (coordinate_bijective he hp)

noncomputable def baseEquiv (p : M) : Tangent E p ≃ E :=
  coordinateEquiv (chart_mem_maximalAtlas p) (mem_chart_source E p)

noncomputable instance (p : M) : AddCommGroup (Tangent E p) := (baseEquiv p).addCommGroup
noncomputable instance (p : M) : Module ℝ (Tangent E p) := (baseEquiv p).module ℝ

private theorem coordinate_switch {p : M} {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (he' : e' ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp' : p ∈ e'.source) (v : Tangent E p) :
    coordinate he' hp' v = fderiv ℝ (e' ∘ e.symm) (e p) (coordinate he hp v) := by
  exact Quotient.inductionOn v fun γ => velocity_switch γ he hp he' hp'

/-- Math Workspace anchor: h-2a9d0cd46829fb83
The transported vector-space operations make every coordinate equivalence linear. -/
noncomputable def coordinateLinearEquiv {p : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source) : Tangent E p ≃ₗ[ℝ] E where
  toEquiv := coordinateEquiv he hp
  map_add' v w := by
    change coordinate he hp (v + w) = coordinate he hp v + coordinate he hp w
    simp only [coordinate_switch (chart_mem_maximalAtlas p) (mem_chart_source E p) he hp]
    let D := fderiv ℝ (e ∘ (chartAt E p).symm) (chartAt E p p)
    change D (baseEquiv p (v + w)) = D (baseEquiv p v) + D (baseEquiv p w)
    rw [show baseEquiv p (v + w) = baseEquiv p v + baseEquiv p w by
      change baseEquiv p ((baseEquiv p).symm (baseEquiv p v + baseEquiv p w)) = _
      exact (baseEquiv p).apply_symm_apply _]
    exact map_add D _ _
  map_smul' r v := by
    change coordinate he hp (r • v) = r • coordinate he hp v
    simp only [coordinate_switch (chart_mem_maximalAtlas p) (mem_chart_source E p) he hp]
    let D := fderiv ℝ (e ∘ (chartAt E p).symm) (chartAt E p p)
    change D (baseEquiv p (r • v)) = r • D (baseEquiv p v)
    rw [show baseEquiv p (r • v) = r • baseEquiv p v by
      change baseEquiv p ((baseEquiv p).symm (r • baseEquiv p v)) = _
      exact (baseEquiv p).apply_symm_apply _]
    exact map_smul D _ _

def constCurve (p : M) : Curve E p where
  domain := univ
  domain_open := isOpen_univ
  domain_interval := ordConnected_univ
  zero_mem := mem_univ _
  toFun := fun _ => p
  at_zero := rfl
  smooth := contMDiff_const.contMDiffOn

/-- Math Workspace anchor: h-2a9d0cd46829fb83
The zero tangent is represented by the actual constant curve. -/
theorem constant_class_zero (p : M) : cls (constCurve (E := E) p) = 0 := by
  let C := coordinateLinearEquiv (chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p)
    (mem_chart_source E p)
  apply C.injective
  rw [C.map_zero]
  change deriv (fun _ : ℝ => chartAt E p p) 0 = 0
  exact (hasDerivAt_const 0 (chartAt E p p)).deriv

/-- Math Workspace anchor: h-2a9d0cd46829fb83
Any alternative vector-space operations compatible with a chart are exactly
the constructed zero, addition and scalar multiplication; the group and module
axioms determine the remaining operations. -/
theorem operations_unique {p : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (z : Tangent E p) (a : Tangent E p → Tangent E p → Tangent E p)
    (s : ℝ → Tangent E p → Tangent E p)
    (hz : coordinate he hp z = 0)
    (ha : ∀ v w, coordinate he hp (a v w) = coordinate he hp v + coordinate he hp w)
    (hs : ∀ r v, coordinate he hp (s r v) = r • coordinate he hp v) :
    z = 0 ∧ (∀ v w, a v w = v + w) ∧ (∀ r v, s r v = r • v) := by
  let C := coordinateLinearEquiv he hp
  exact ⟨C.injective (hz.trans C.map_zero.symm),
    fun v w => C.injective ((ha v w).trans (C.map_add v w).symm),
    fun r v => C.injective ((hs r v).trans (C.map_smul r v).symm)⟩

/-- Math Workspace anchor: h-2a9d0cd46829fb83
The chart transition derivatives are genuine mutually inverse linear maps. -/
theorem transition_derivatives_inverse {p : M} {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (he' : e' ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp' : p ∈ e'.source) :
    Function.LeftInverse (fderiv ℝ (e ∘ e'.symm) (e' p))
      (fderiv ℝ (e' ∘ e.symm) (e p)) ∧
    Function.RightInverse (fderiv ℝ (e ∘ e'.symm) (e' p))
      (fderiv ℝ (e' ∘ e.symm) (e p)) := by
  constructor
  · intro a
    obtain ⟨γ,hγ⟩ := exists_velocity he hp a
    rw [← hγ, ← velocity_switch γ he hp he' hp', ← velocity_switch γ he' hp' he hp]
  · intro a
    obtain ⟨γ,hγ⟩ := exists_velocity he' hp' a
    rw [← hγ, ← velocity_switch γ he' hp' he hp, ← velocity_switch γ he hp he' hp']

/-- The differential is induced by composition of the actual representatives. -/
noncomputable def curveDifferential {p : M} (F : M → N)
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F) :
    Tangent E p → Tangent E' (F p) :=
  Quotient.lift (fun γ => cls (mapCurve F hF γ)) (by
    intro γ δ h
    have he := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p
    have he' := chart_mem_maximalAtlas (I := 𝓘(ℝ,E')) (n := ∞) (F p)
    apply (cls_eq_iff (mapCurve F hF γ) (mapCurve F hF δ) he'
      (mem_chart_source E' (F p))).mpr
    change deriv ((chartAt E' (F p)) ∘ F ∘ γ.toFun) 0 =
      deriv ((chartAt E' (F p)) ∘ F ∘ δ.toFun) 0
    rw [velocity_formula γ (hF p) he (mem_chart_source E p) he' (mem_chart_source E' (F p)),
      velocity_formula δ (hF p) he (mem_chart_source E p) he' (mem_chart_source E' (F p))]
    exact congrArg _ h)

/-- Math Workspace anchor: h-f690254232fe9370
In arbitrary source/target charts, the differential acts by the actual
Fréchet derivative of the coordinate representation. -/
theorem differential_coordinate_formula {p : M} {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N E'}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (he' : e' ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N) (hq : F p ∈ e'.source)
    (v : Tangent E p) :
    coordinate he' hq (curveDifferential F hF v) =
      fderiv ℝ (e' ∘ F ∘ e.symm) (e p) (coordinate he hp v) := by
  exact Quotient.inductionOn v fun γ =>
    velocity_formula γ (hF p) he hp he' hq

/-- Math Workspace anchor: h-f690254232fe9370
The quotient-induced map is linear for the compatible tangent structures. -/
noncomputable def differential {p : M} (F : M → N)
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F) :
    Tangent E p →ₗ[ℝ] Tangent E' (F p) where
  toFun := curveDifferential F hF
  map_add' v w := by
    let e := chartAt E p
    let e' := chartAt E' (F p)
    have he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M := chart_mem_maximalAtlas p
    have hp : p ∈ e.source := mem_chart_source E p
    have he' : e' ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N := chart_mem_maximalAtlas (F p)
    have hq : F p ∈ e'.source := mem_chart_source E' (F p)
    let C := coordinateLinearEquiv he hp
    let C' := coordinateLinearEquiv he' hq
    apply C'.injective
    change coordinate he' hq (curveDifferential F hF (v + w)) =
      C' (curveDifferential F hF v + curveDifferential F hF w)
    rw [C'.map_add]
    change _ = coordinate he' hq (curveDifferential F hF v) +
      coordinate he' hq (curveDifferential F hF w)
    simp only [differential_coordinate_formula hF he hp he' hq]
    let D := fderiv ℝ (e' ∘ F ∘ e.symm) (e p)
    change D (C (v + w)) = D (C v) + D (C w)
    rw [C.map_add, map_add]
  map_smul' r v := by
    let e := chartAt E p
    let e' := chartAt E' (F p)
    have he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M := chart_mem_maximalAtlas p
    have hp : p ∈ e.source := mem_chart_source E p
    have he' : e' ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N := chart_mem_maximalAtlas (F p)
    have hq : F p ∈ e'.source := mem_chart_source E' (F p)
    let C := coordinateLinearEquiv he hp
    let C' := coordinateLinearEquiv he' hq
    apply C'.injective
    change coordinate he' hq (curveDifferential F hF (r • v)) =
      C' (r • curveDifferential F hF v)
    rw [C'.map_smul]
    change _ = r • coordinate he' hq (curveDifferential F hF v)
    simp only [differential_coordinate_formula hF he hp he' hq]
    let D := fderiv ℝ (e' ∘ F ∘ e.symm) (e p)
    change D (C (r • v)) = r • D (C v)
    rw [C.map_smul, map_smul]

/-- Math Workspace anchor: h-f690254232fe9370
The linear differential on an actual representative is its composed curve class. -/
theorem differential_on_class {p : M} {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F) (γ : Curve E p) :
    differential F hF (cls γ) = cls (mapCurve F hF γ) := rfl

/-- Math Workspace anchor: h-f690254232fe9370
The linear differential has the stated coordinate formula. -/
theorem differential_linear_coordinate_formula {p : M} {F : M → N}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N E'}
    (he : e ∈ maximalAtlas (𝓘(ℝ,E)) ∞ M) (hp : p ∈ e.source)
    (he' : e' ∈ maximalAtlas (𝓘(ℝ,E')) ∞ N) (hq : F p ∈ e'.source)
    (v : Tangent E p) :
    coordinateLinearEquiv he' hq (differential F hF v) =
      fderiv ℝ (e' ∘ F ∘ e.symm) (e p) (coordinateLinearEquiv he hp v) :=
  differential_coordinate_formula hF he hp he' hq v

/-- Math Workspace anchor: h-f690254232fe9370
The linear differential of a composite equals the composite of linear differentials,
because they send each actual representative to precisely the same composed curve. -/
theorem differential_chain {p : M} {F : M → N} {G : N → P}
    (hF : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F)
    (hG : ContMDiff (𝓘(ℝ,E')) (𝓘(ℝ,E'')) ∞ G) :
    differential (p := p) (G ∘ F) (hG.comp hF) =
      (differential (p := F p) G hG).comp (differential (p := p) F hF) := by
  ext v
  exact Quotient.inductionOn v fun _ => rfl

/-- Math Workspace anchor: h-f690254232fe9370
The identity sends all representatives to themselves. -/
theorem differential_id (p : M) :
    differential (p := p) (id : M → M) (contMDiff_id (I := 𝓘(ℝ,E))) = LinearMap.id := by
  ext v
  exact Quotient.inductionOn v fun _ => rfl

end MathLibrary.DifferentialGeometry.TangentCurves
