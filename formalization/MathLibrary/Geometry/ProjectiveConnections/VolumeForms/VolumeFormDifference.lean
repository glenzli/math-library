import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference
import Mathlib.LinearAlgebra.Determinant

/-!
# The connection difference on a top-degree form

At a point and in a fixed direction, the difference endomorphism acts through the
negative sum of the substitutions into the individual slots. The common scalar
derivative term in the two Leibniz formulas cancels.
-/

namespace MathLibrary.Geometry.ProjectiveConnections

open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section Slots

variable {ι : Type*} [DecidableEq ι]

private def slotReplacement (T : V →ₗ[ℝ] V) (μ : V [⋀^ι]→ₗ[ℝ] ℝ) (i : ι) :
    MultilinearMap ℝ (fun _ : ι => V) ℝ :=
  μ.toMultilinearMap.compLinearMap (Function.update (fun _ => LinearMap.id) i T)

private theorem slotReplacement_apply (T : V →ₗ[ℝ] V) (μ : V [⋀^ι]→ₗ[ℝ] ℝ)
    (i : ι) (v : ι → V) :
    slotReplacement T μ i v = μ (Function.update v i (T (v i))) := by
  change μ (fun j => Function.update (fun _ => LinearMap.id) i T j (v j)) = _
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]

variable [Fintype ι]

/-- The negative sum of substitutions of the connection difference into each slot. -/
def inducedDifference (T : V →ₗ[ℝ] V) (μ : V [⋀^ι]→ₗ[ℝ] ℝ) : V [⋀^ι]→ₗ[ℝ] ℝ where
  toMultilinearMap := -(∑ i, slotReplacement T μ i)
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    change (-(∑ k, slotReplacement T μ k) : MultilinearMap ℝ (fun _ : ι => V) ℝ) v = 0
    simp only [MultilinearMap.neg_apply, MultilinearMap.sum_apply, slotReplacement_apply,
      neg_eq_zero]
    have hother (k : ι) (_ : k ∈ Finset.univ) (hk : k ∉ ({i, j} : Finset ι)) :
        μ (Function.update v k (T (v k))) = 0 := by
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      exact μ.map_eq_zero_of_eq _
        (by simpa only [Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm] using hv)
        hij
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset ι)) hother, Finset.sum_pair hij]
    have hswap :
        Function.update v i (T (v i)) ∘ Equiv.swap i j = Function.update v j (T (v j)) := by
      funext k
      change Function.update v i (T (v i)) (Equiv.swap i j k) =
        Function.update v j (T (v j)) k
      by_cases hki : k = i
      · subst k
        rw [Equiv.swap_apply_left, Function.update_of_ne hij.symm, Function.update_of_ne hij]
        exact hv.symm
      · by_cases hkj : k = j
        · subst k
          rw [Equiv.swap_apply_right]
          simp only [Function.update_self, hv]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hki,
            Function.update_of_ne hkj]
    rw [← hswap, μ.map_swap _ hij, add_neg_cancel]

theorem inducedDifference_apply (T : V →ₗ[ℝ] V) (μ : V [⋀^ι]→ₗ[ℝ] ℝ) (v : ι → V) :
    inducedDifference T μ v = -∑ i, μ (Function.update v i (T (v i))) := by
  change (-(∑ k, slotReplacement T μ k) : MultilinearMap ℝ (fun _ : ι => V) ℝ) v = _
  simp only [MultilinearMap.neg_apply, MultilinearMap.sum_apply, slotReplacement_apply]

/-- Subtract the two pointwise Leibniz expressions for the covariant derivatives of a form.
The two scalar directional derivatives have the same value `d`. In the second connection the
slot derivatives change from `old i` to `old i + T (v i)`. -/
theorem inducedDifference_from_leibniz (T : V →ₗ[ℝ] V) (μ : V [⋀^ι]→ₗ[ℝ] ℝ)
    (v old : ι → V) (d : ℝ) :
    (d - ∑ i, μ (Function.update v i (old i + T (v i)))) -
        (d - ∑ i, μ (Function.update v i (old i))) = inducedDifference T μ v := by
  rw [inducedDifference_apply]
  simp only [μ.map_update_add, Finset.sum_add_distrib]
  ring

private theorem volume_update_basis (b : Module.Basis ι ℝ V)
    (μ : V [⋀^ι]→ₗ[ℝ] ℝ) (i : ι) (w : V) :
    μ (Function.update (⇑b) i w) = b.repr w i * μ b := by
  have h := μ.map_update_sum Finset.univ i (fun j => b.repr w j • b j) (⇑b)
  rw [b.sum_repr] at h
  rw [h, Finset.sum_eq_single i]
  · rw [μ.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro j _ hji
    rw [μ.map_update_smul, μ.map_update_self _ hji.symm, smul_zero]
  · simp

end Slots

/-- The space of real alternating forms of degree equal to the finite dimension. -/
abbrev VolumeForm (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V [⋀^Fin (Module.finrank ℝ V)]→ₗ[ℝ] ℝ

variable [FiniteDimensional ℝ V]

/-- Only the diagonal coefficients of the substitution endomorphism contribute on a basis. -/
theorem inducedDifference_eq_neg_trace_smul (T : V →ₗ[ℝ] V) (μ : VolumeForm V) :
    inducedDifference T μ = (-LinearMap.trace ℝ V T) • μ := by
  let b := Module.finBasis ℝ V
  have hb : inducedDifference T μ b = (-LinearMap.trace ℝ V T) * μ b := by
    rw [inducedDifference_apply]
    simp_rw [volume_update_basis b μ]
    rw [← Finset.sum_mul, neg_mul, LinearMap.trace_eq_matrix_trace ℝ b T]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  have hz : (inducedDifference T μ - (-LinearMap.trace ℝ V T) • μ) b = 0 := by
    rw [AlternatingMap.sub_apply, AlternatingMap.smul_apply, smul_eq_mul, hb, sub_self]
  exact sub_eq_zero.mp ((AlternatingMap.map_basis_eq_zero_iff b _).mp hz)

/-- Math Workspace anchor: #h-a87aa9323f87ddcc The connection difference on a top-degree form of a
projective pair is multiplication by the negative trace of its difference endomorphism. -/
theorem inducedDifference_eq_dim_smul (A : V →ₗ[ℝ] V →ₗ[ℝ] V) (α : V →ₗ[ℝ] ℝ)
    (form : ∀ x y, A x y = α x • y + α y • x) (μ : VolumeForm V) (x : V) :
    inducedDifference (A x) μ = (-((Module.finrank ℝ V : ℝ) + 1) * α x) • μ := by
  have hn : ((Module.finrank ℝ V : ℝ) + 1) ≠ 0 := by positivity
  have htrace := (eq_div_iff hn).mp (projective_covector_eq_trace A α form x)
  rw [inducedDifference_eq_neg_trace_smul, ← htrace]
  congr 1
  ring

/-- If the same nonzero top-degree form is parallel for both connections, their induced
connection difference vanishes in every direction. This forces both the projective covector
and the connection difference tensor to vanish at the point. -/
theorem projective_difference_zero_of_parallel_volume
    (A : V →ₗ[ℝ] V →ₗ[ℝ] V) (α : V →ₗ[ℝ] ℝ)
    (form : ∀ x y, A x y = α x • y + α y • x) (μ : VolumeForm V) (hμ : μ ≠ 0)
    (hparallel : ∀ x, inducedDifference (A x) μ = 0) : α = 0 ∧ A = 0 := by
  let b := Module.finBasis ℝ V
  have hμb : μ b ≠ 0 := (AlternatingMap.map_basis_ne_zero_iff b μ).mpr hμ
  have hn : ((Module.finrank ℝ V : ℝ) + 1) ≠ 0 := by positivity
  have hα : α = 0 := by
    apply LinearMap.ext
    intro x
    have hx := hparallel x
    rw [inducedDifference_eq_dim_smul A α form μ x] at hx
    have hev := congrArg (fun f : VolumeForm V => f b) hx
    change (-((Module.finrank ℝ V : ℝ) + 1) * α x) * μ b = 0 at hev
    have hc := (mul_eq_zero.mp hev).resolve_right hμb
    exact (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr hn)
  refine ⟨hα, ?_⟩
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp [form, hα]

end MathLibrary.Geometry.ProjectiveConnections
