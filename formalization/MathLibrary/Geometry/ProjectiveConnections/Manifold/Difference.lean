import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Projective changes of Mathlib tangent-bundle connections

The argument order of Mathlib's covariant derivative is section, base point, and
direction. The same order is used by the bilinear correction in `addOneForm`.
-/

open Bundle FiberBundle NormedSpace
open scoped Manifold ContDiff Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The projective correction as a genuine continuous bilinear map on each tangent fiber. -/
noncomputable def projectiveCorrection (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x := by
  change E →L[ℝ] E →L[ℝ] E
  let first := ContinuousLinearMap.smulRightL ℝ E E (show E →L[ℝ] ℝ from α x)
  exact first + first.flip

theorem projectiveCorrection_apply (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) (w u : TangentSpace I x) :
    projectiveCorrection α x w u = α x u • w + α x w • u :=
  rfl

theorem projectiveCorrection_symmetric (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) (w u : TangentSpace I x) :
    projectiveCorrection α x w u = projectiveCorrection α x u w := by
  rw [projectiveCorrection_apply, projectiveCorrection_apply, add_comm]

variable [IsManifold I ∞ M]

/-- The changed connection has Mathlib's bundled additivity and Leibniz properties. -/
noncomputable def projectivelyChanged (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (projectiveCorrection α)

theorem projectivelyChanged_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (Y : ∀ x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    projectivelyChanged cov α Y x u = cov Y x u + (α x u • Y x + α x (Y x) • u) := by
  change cov Y x u + projectiveCorrection α x (Y x) u = _
  rw [projectiveCorrection_apply]

/-- The covector field as a section of the bundle of maps from tangent fibers into the
trivial real line bundle. -/
def covectorSection (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TotalSpace (E →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) :=
  ⟨x, α x⟩

/-- The projective correction of a smooth section is smooth as a section of the
endomorphism bundle. -/
theorem projectiveCorrection_contMDiff
    {α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ} {Y : ∀ x : M, TangentSpace I x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, projectiveCorrection α x (Y x)⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))) := by
  intro x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let a (y : M) : E →L[ℝ] ℝ := ContinuousLinearMap.inCoordinates E
    (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ) x y x y (α y)
  let b (y : M) : E := (e ⟨y, Y y⟩).2
  have ha : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ a x :=
    ((contMDiffAt_hom_bundle (covectorSection α)).1 (hα x)).2
  have hb : ContMDiffAt I 𝓘(ℝ, E) ∞ b x :=
    (contMDiffAt_totalSpace.1 (hY x)).2
  have hRankOneModel :
      ContDiff ℝ ∞ (fun p : (E →L[ℝ] ℝ) × E => p.1.smulRight p.2) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := E)).contDiff
  have hRankOne := hRankOneModel.comp_contMDiffAt (ha.prodMk_space hb)
  have hId : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun _ : M => ContinuousLinearMap.id ℝ E) x := contMDiffAt_const
  have hCoordinate := hRankOne.add ((ha.clm_apply hb).smul hId)
  refine hCoordinate.congr_of_eventuallyEq ?_
  have hnear : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' x)
  filter_upwards [hnear] with y hy
  ext u
  change e.continuousLinearMapAt ℝ y
      (projectiveCorrection α y (Y y) (e.symmL ℝ y u)) =
    a y u • b y + a y (b y) • u
  have ha_apply (z : E) : a y z = α y (e.symmL ℝ y z) := by
    simp only [a, e, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivial.fiberBundle_trivializationAt', Trivialization.continuousLinearMapAt_apply,
      Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  have hb_apply : e.continuousLinearMapAt ℝ y (Y y) = b y := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
    simp [hy, b]
  have hvalue : α y (Y y) = a y (b y) := by
    rw [ha_apply, ← hb_apply, e.symmL_continuousLinearMapAt hy]
  rw [projectiveCorrection_apply, map_add, map_smul, map_smul, hb_apply, hvalue,
    ← ha_apply u, e.continuousLinearMapAt_symmL hy]

/-- Adding a smooth projective covector to a smooth tangent-bundle connection preserves
Mathlib's smooth covariant-derivative property. -/
theorem projectivelyChanged_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α)) :
    CovariantDerivative.ContMDiffCovariantDerivative (projectivelyChanged cov α) ∞ := by
  constructor
  constructor
  intro Y hY
  exact (hcov.contMDiff.contMDiff hY).add_section
    (projectiveCorrection_contMDiff hα (contMDiffOn_univ.mp hY)).contMDiffOn

section Tensor

variable [FiniteDimensional ℝ E]

/-- The actual difference tensor can be evaluated on any vector by extending that vector
to a section differentiable at the point. -/
theorem difference_apply_extend
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (w : TangentSpace I x) :
    cov.difference cov' x w = cov (extend E w) x - cov' (extend E w) x := by
  unfold CovariantDerivative.difference
  simpa only [extend_apply_self] using (IsCovariantDerivativeOn.difference_apply
    cov.isCovariantDerivativeOnUniv cov'.isCovariantDerivativeOnUniv (x := x)
    (σ := extend E w) (by simp) (mdifferentiableAt_extend I E w))

/--
Math Workspace anchor: #h-def04ef431b0895c

The difference of the two actual bundled tangent connections is exactly
the symmetric projective correction as a tensor. -/
theorem projectivelyChanged_difference
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
    (projectivelyChanged cov α).difference cov = projectiveCorrection α := by
  ext x w u
  rw [difference_apply_extend]
  simp only [ContinuousLinearMap.sub_apply, projectivelyChanged_apply, extend_apply_self,
    projectiveCorrection_apply]
  abel

/-- The connection difference applied twice to the actual manifold derivative of a real
curve. This evaluates the tensor on its velocity. -/
theorem projective_difference_on_curve_velocity
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (γ : ℝ → M) (t : ℝ) :
    let v := mfderiv (𝓘(ℝ, ℝ)) I γ t (show TangentSpace (𝓘(ℝ, ℝ)) t from (1 : ℝ))
    (projectivelyChanged cov α).difference cov (γ t) v v = (2 * α (γ t) v) • v := by
  dsimp only
  rw [projectivelyChanged_difference, projectiveCorrection_apply, two_mul, add_smul]

end Tensor

section Torsion

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/--
Math Workspace anchor: #h-1cb6c838b94cf616

The change in torsion of arbitrary tangent-bundle connections is the antisymmetric part
of their actual tensor difference. -/
theorem torsion_sub_eq_alternating_difference
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u w : TangentSpace I x) :
    cov.torsion x u w - cov'.torsion x u w =
      cov.difference cov' x w u - cov.difference cov' x u w := by
  rw [cov.torsion_apply_eq_extend u w, cov'.torsion_apply_eq_extend u w,
    difference_apply_extend cov cov' x w, difference_apply_extend cov cov' x u]
  simp only [extend_apply_self, ContinuousLinearMap.sub_apply]
  abel

/-- Connections with equal torsion have a symmetric pointwise difference tensor. -/
theorem difference_symmetric_of_equal_torsion
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (ht : cov.torsion = cov'.torsion) (x : M) (u w : TangentSpace I x) :
    cov.difference cov' x w u = cov.difference cov' x u w := by
  apply sub_eq_zero.mp
  rw [← torsion_sub_eq_alternating_difference, ht, sub_self]

/-- A projective change preserves the full torsion tensor of the tangent-bundle connection. -/
theorem projectivelyChanged_torsion
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
    (projectivelyChanged cov α).torsion = cov.torsion := by
  ext x u w
  apply sub_eq_zero.mp
  rw [torsion_sub_eq_alternating_difference, projectivelyChanged_difference,
    projectiveCorrection_symmetric α x w u, sub_self]

end Torsion

end MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference
