import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recognizing the projective difference tensor

A symmetric bilinear map is of projective form exactly when it takes each
diagonal pair into the span of its argument. The covector is recovered from
the trace of the endomorphism obtained by fixing the first input.
-/

namespace MathLibrary.Geometry.ProjectiveConnections

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The symmetric bilinear map determined by a projective covector. -/
def projectiveForm (α : V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  let first : V →ₗ[ℝ] V →ₗ[ℝ] V := α.smulRight LinearMap.id
  first + first.flip

@[simp] theorem projectiveForm_apply (α : V →ₗ[ℝ] ℝ) (v w : V) :
    projectiveForm α v w = α v • w + α w • v :=
  rfl

section FiniteDimensional
variable [FiniteDimensional ℝ V]

private theorem exists_projective_form (A : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (symmetric : ∀ v w : V, A v w = A w v)
    (diagonal : ∀ v : V, v ≠ 0 → ∃ c : ℝ, A v v = c • v) :
    ∃ α : V →ₗ[ℝ] ℝ, A = projectiveForm α := by
  classical
  let b := Module.finBasis ℝ V
  have diagonal_all (v : V) : ∃ c : ℝ, A v v = c • v := by
    by_cases h : v = 0
    · subst v
      exact ⟨0, by simp⟩
    · exact diagonal v h
  choose d hd using fun i => diagonal_all (b i)
  let α := b.constr ℝ (fun i => d i / 2)
  have hα (i : Fin (Module.finrank ℝ V)) : α (b i) = d i / 2 :=
    b.constr_basis ℝ _ i
  refine ⟨α, b.ext ?_⟩
  intro i
  apply b.ext
  intro j
  rw [projectiveForm_apply, hα, hα]
  by_cases hij : i = j
  · subst j
    rw [hd, ← add_smul]
    congr 1
    ring
  · obtain ⟨p, hp⟩ := diagonal_all (b i + b j)
    obtain ⟨m, hm⟩ := diagonal_all (b i - b j)
    have plus_vector :
        d i • b i + A (b i) (b j) + (A (b i) (b j) + d j • b j) = p • (b i + b j) := by
      simpa only [map_add, LinearMap.add_apply, hd, symmetric (b j) (b i)] using hp
    have minus_vector :
        d i • b i - A (b i) (b j) - (A (b i) (b j) - d j • b j) = m • (b i - b j) := by
      simpa only [map_sub, LinearMap.sub_apply, hd, symmetric (b j) (b i)] using hm
    have plus_coord (k : Fin (Module.finrank ℝ V)) :
        d i * b.coord k (b i) + b.coord k (A (b i) (b j)) +
          (b.coord k (A (b i) (b j)) + d j * b.coord k (b j)) =
          p * (b.coord k (b i) + b.coord k (b j)) := by
      simpa only [map_add, map_smul, smul_eq_mul] using congrArg (b.coord k) plus_vector
    have minus_coord (k : Fin (Module.finrank ℝ V)) :
        d i * b.coord k (b i) - b.coord k (A (b i) (b j)) -
          (b.coord k (A (b i) (b j)) - d j * b.coord k (b j)) =
          m * (b.coord k (b i) - b.coord k (b j)) := by
      simpa only [map_sub, map_smul, smul_eq_mul] using congrArg (b.coord k) minus_vector
    have pi := plus_coord i
    have pj := plus_coord j
    have mi := minus_coord i
    have mj := minus_coord j
    simp [Module.Basis.coord_apply, hij, Ne.symm hij]
      at pi pj mi mj
    have hp_value : p = d i + d j := by linarith
    apply b.repr.injective
    ext k
    change b.coord k (A (b i) (b j)) = b.coord k ((d i / 2) • b j + (d j / 2) • b i)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hp_at_k := plus_coord k
    rw [hp_value] at hp_at_k
    by_cases hik : i = k
    · subst k
      simp [Module.Basis.coord_apply, Ne.symm hij] at hp_at_k ⊢
      linarith
    · by_cases hjk : j = k
      · subst k
        simp [Module.Basis.coord_apply, hij] at hp_at_k ⊢
        linarith
      · simp [Module.Basis.coord_apply, hik, hjk] at hp_at_k ⊢
        linarith

/--
Math Workspace anchor: #h-6f5ff42135a90de6

The trace of the endomorphism given by a fixed first argument recovers the
covector with the factor dim(V) + 1.
-/
theorem projective_covector_eq_trace (A : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (α : V →ₗ[ℝ] ℝ) (form : ∀ v w, A v w = α v • w + α w • v) (v : V) :
    α v = LinearMap.trace ℝ V (A v) / ((Module.finrank ℝ V : ℝ) + 1) := by
  have h : A v = α v • LinearMap.id + α.smulRight v := by
    apply LinearMap.ext
    intro w
    exact form v w
  rw [h, map_add, map_smul, smul_eq_mul, LinearMap.trace_id, LinearMap.trace_smulRight]
  apply (eq_div_iff (by positivity : (Module.finrank ℝ V : ℝ) + 1 ≠ 0)).mpr
  ring

/--
Math Workspace anchor: #h-6f5ff42135a90de6

A symmetric bilinear map with collinear diagonal values has a unique
projective covector. The reverse implication follows by setting both
arguments equal.
-/
theorem projective_bilinear_iff (A : V →ₗ[ℝ] V →ₗ[ℝ] V)
    (symmetric : ∀ v w : V, A v w = A w v) :
    (∀ v : V, v ≠ 0 → ∃ c : ℝ, A v v = c • v) ↔
      ∃! α : V →ₗ[ℝ] ℝ, ∀ v w, A v w = α v • w + α w • v := by
  constructor
  · intro diagonal
    obtain ⟨α, h⟩ := exists_projective_form A symmetric diagonal
    have form (v w : V) : A v w = α v • w + α w • v := by rw [h, projectiveForm_apply]
    refine ⟨α, form, ?_⟩
    intro β hβ
    apply LinearMap.ext
    intro v
    rw [projective_covector_eq_trace A β hβ v, projective_covector_eq_trace A α form v]
  · rintro ⟨α, form, _⟩ v _
    exact ⟨α v + α v, by rw [form, add_smul]⟩

end FiniteDimensional
end MathLibrary.Geometry.ProjectiveConnections
