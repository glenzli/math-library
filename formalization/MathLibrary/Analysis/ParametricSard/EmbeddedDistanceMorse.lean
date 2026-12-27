import MathLibrary.Analysis.ParametricSard.EmbeddedDistanceCriticalSet
import MathLibrary.Analysis.ParametricSard.DistanceParametricMorseLocal

namespace MathLibrary.Analysis.ParametricSard

open InnerProductSpace Set MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {p : ℕ} {D B : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D] [FiniteDimensional ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {M : Set Space[p]}

/-- Generic half-squared distance on a compact embedded set has finitely many
critical points, each with an invertible Hessian in a chart containing it. -/
theorem ae_embeddedDistance_finite_and_local_nondegenerate (hp : 0 < p)
    (hM : IsCompact M)
    (hAtlas : ∀ q : M, ∃ C : SmoothEmbeddedChart M D B, q.val ∈ C.coordinates.source) :
    ∀ᵐ b : Space[p],
      (embeddedDistanceCriticalSet M D B b).Finite ∧
      ∀ q ∈ embeddedDistanceCriticalSet M D B b,
        ∃ C : SmoothEmbeddedChart M D B, q.val ∈ C.coordinates.source ∧
          ∃ H : D ≃L[ℝ] D, ∀ v : Fin 2 → D,
            iteratedFDeriv ℝ 2 (fun y => (1 / 2 : ℝ) * ‖C.parametrization y - b‖ ^ 2)
              (C.parameters q) v = inner ℝ (H (v 0)) (v 1) := by
  classical
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hM
  let O : SmoothEmbeddedChart M D B → Set Space[p] := fun C => C.coordinates.source
  have hCoverAll : M ⊆ ⋃ C, O C := by
    intro x hx
    obtain ⟨C, hC⟩ := hAtlas ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨C, hC⟩
  obtain ⟨cover, hCover⟩ := hM.elim_finite_subcover O (fun C => C.coordinates.open_source) hCoverAll
  have hChart (q : M) : ∃ C : cover, q.val ∈ C.val.coordinates.source := by
    obtain ⟨C, hC⟩ := mem_iUnion.mp (hCover q.property)
    obtain ⟨hMember, hq⟩ := mem_iUnion.mp hC
    exact ⟨⟨C, hMember⟩, hq⟩
  have hGood : ∀ᵐ b : Space[p], ∀ C : cover, ∀ x ∈ C.val.parameterDomain,
      gradient (fun y => (1 / 2 : ℝ) * ‖C.val.parametrization y - b‖ ^ 2) x = 0 →
        Function.Surjective
          (fderiv ℝ (gradient (fun y => (1 / 2 : ℝ) * ‖C.val.parametrization y - b‖ ^ 2)) x) :=
    ae_all_iff.mpr fun C => ae_distance_gradient_surjective_on_immersed_patch hp
      C.val.parameterDomain_open C.val.contDiffOn_parametrization
      (fun _ hx => C.val.injective_fderiv_parametrization hx)
  filter_upwards [hGood] with b hb
  let S := embeddedDistanceCriticalSet M D B b
  have hLoc q (hq : q ∈ S) : ∃ C : cover, q.val ∈ C.val.coordinates.source ∧
      Function.Surjective (fderiv ℝ
        (gradient (fun y => (1 / 2 : ℝ) * ‖C.val.parametrization y - b‖ ^ 2))
        (C.val.parameters q)) := by
    obtain ⟨C, hC⟩ := hChart q
    exact ⟨C, hC, hb C _ (C.val.parameters_mem ⟨q.property, hC⟩) (hq C.val hC)⟩
  refine ⟨?_, ?_⟩
  · have hCompact : IsCompact S :=
      isCompact_univ.of_isClosed_subset (isClosed_embeddedDistanceCriticalSet b) (subset_univ S)
    apply hCompact.finite
    apply isDiscrete_iff_forall_exists_isOpen.mpr
    intro q hq
    obtain ⟨C, hC, hSurj⟩ := hLoc q hq
    obtain ⟨W, hW, hqW, hUnique⟩ := exists_open_unique_distance_gradient_zero
      C.val.parameterDomain_open C.val.contDiffOn_parametrization
      (C.val.parameters_mem ⟨q.property, hC⟩) (hq C.val hC) hSurj
    let O : Set M := Subtype.val ⁻¹' C.val.coordinates.source
    let r : M → D := fun x => C.val.parameters x.val
    have hO : IsOpen O := C.val.coordinates.open_source.preimage continuous_subtype_val
    have hr : ContinuousOn r O :=
      C.val.contDiffOn_parameters.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
    refine ⟨O ∩ r ⁻¹' W, hr.isOpen_inter_preimage hO hW, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨hxC, hxW⟩, hxS⟩
      have hSame := hUnique _ hxW (hxS C.val hxC)
      refine mem_singleton_iff.mpr (Subtype.ext ?_)
      calc
        x.val = C.val.parametrization (C.val.parameters x) :=
          (C.val.parametrization_parameters ⟨x.property, hxC⟩).symm
        _ = C.val.parametrization (C.val.parameters q) := congrArg C.val.parametrization hSame
        _ = q.val := C.val.parametrization_parameters ⟨q.property, hC⟩
    · rintro rfl
      exact ⟨⟨hC, hqW⟩, hq⟩
  · intro q hq
    obtain ⟨C, hC, hSurj⟩ := hLoc q hq
    obtain ⟨H, -, hH⟩ := exists_continuousLinearEquiv_distance_hessian_of_surjective
      C.val.parameterDomain_open C.val.contDiffOn_parametrization
      (C.val.parameters_mem ⟨q.property, hC⟩) b hSurj
    exact ⟨C.val, hC, H, hH⟩

end MathLibrary.Analysis.ParametricSard
