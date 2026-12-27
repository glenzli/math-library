import MathLibrary.Combinatorics.Singer.QuotientIntersection.TraceCosets
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

namespace MathLibrary.Combinatorics.Singer

open Algebra QuotientIntersection
open scoped Pointwise

noncomputable section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The trace-zero hyperplane after multiplication by a unit. -/
def translated_trace_kernel (a : Lˣ) : Submodule K L :=
  (Algebra.traceForm K L (a : L)⁻¹).ker

theorem translated_trace_kernel_eq_map (a : Lˣ) :
    translated_trace_kernel K L a =
      (Algebra.trace K L).ker.map (LinearMap.mul K L (a : L)) := by
  ext x
  simp only [translated_trace_kernel, LinearMap.mem_ker, Algebra.traceForm_apply, Submodule.mem_map]
  have a_ne : (a : L) ≠ 0 := a.ne_zero
  constructor
  · intro hx
    refine ⟨(a : L)⁻¹ * x, LinearMap.mem_ker.mpr hx, ?_⟩
    change (a : L) * ((a : L)⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ a_ne, one_mul]
  · rintro ⟨y, hy, rfl⟩
    change Algebra.trace K L ((a : L)⁻¹ * ((a : L) * y)) = 0
    rw [← mul_assoc, inv_mul_cancel₀ a_ne, one_mul]
    exact LinearMap.mem_ker.mp hy

/-- The translated block consists exactly of the classes of nonzero vectors of the
translated trace kernel. -/
theorem unit_class_mem_translated_kernel_block_iff (a x : Lˣ) :
    unit_class K L x ∈ unit_class K L a • trace_zero_cosets K L ↔
      (x : L) ∈ translated_trace_kernel K L a := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← map_inv, ← map_mul]
  simp only [unit_class_mem_trace_zero_cosets_iff, Units.val_mul, Units.val_inv_eq_inv_val,
    translated_trace_kernel, LinearMap.mem_ker, Algebra.traceForm_apply]

/-- Unit multiplication preserves the dimension of the trace kernel. -/
theorem translated_trace_kernel_finrank [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (degree : Module.finrank K L = 3) (a : Lˣ) :
    Module.finrank K (translated_trace_kernel K L a) = 2 := by
  have bijective : Function.Bijective (LinearMap.mul K L (a : L)) :=
    ⟨mul_right_injective₀ a.ne_zero, fun x => ⟨(a : L)⁻¹ * x, by
      change (a : L) * ((a : L)⁻¹ * x) = x
      rw [← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]⟩⟩
  let e := LinearEquiv.ofBijective (LinearMap.mul K L (a : L)) bijective
  rw [translated_trace_kernel_eq_map]
  change Module.finrank K ((Algebra.trace K L).ker.map e.toLinearMap) = 2
  rw [LinearEquiv.finrank_map_eq]
  exact trace_kernel_finrank K L degree

/-- Every two-dimensional subspace in a separable cubic extension is the translate
of the trace kernel by a unit. -/
theorem exists_trace_kernel_translate [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (degree : Module.finrank K L = 3) (W : Submodule K L) (dimension : Module.finrank K W = 2) :
    ∃ a : Lˣ, W = translated_trace_kernel K L a := by
  have quotient_dimension := W.finrank_quotient_add_finrank
  have quotient_is_line : Module.finrank K (L ⧸ W) = Module.finrank K K := by
    rw [Module.finrank_self]
    omega
  let e : (L ⧸ W) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ quotient_is_line
  let f := e.toLinearMap.comp W.mkQ
  have hker : f.ker = W := by
    change (e.toLinearMap.comp W.mkQ).ker = W
    rw [LinearEquiv.ker_comp, W.ker_mkQ]
  have hsurj : Function.Surjective f := e.surjective.comp W.mkQ_surjective
  let trace_dual := (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
  obtain ⟨b, hb⟩ := trace_dual.surjective f
  change Algebra.traceForm K L b = f at hb
  have b_ne : b ≠ 0 := by
    intro b_zero
    obtain ⟨x, hx⟩ := hsurj 1
    have eq := DFunLike.congr_fun hb x
    simp [b_zero, hx] at eq
  let a : Lˣ := (Units.mk0 b b_ne)⁻¹
  have a_inv : (a : L)⁻¹ = b := by simp [a]
  refine ⟨a, ?_⟩
  rw [translated_trace_kernel, a_inv, hb, hker]

/-- Every two-dimensional subspace determines one of the translated trace-zero blocks. -/
theorem exists_block_of_hyperplane [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (degree : Module.finrank K L = 3) (W : Submodule K L) (dimension : Module.finrank K W = 2) :
    ∃ a : Lˣ, ∀ x : Lˣ,
      unit_class K L x ∈ unit_class K L a • trace_zero_cosets K L ↔ (x : L) ∈ W := by
  obtain ⟨a, eq⟩ := exists_trace_kernel_translate K L degree W dimension
  exact ⟨a, fun x => eq ▸ unit_class_mem_translated_kernel_block_iff K L a x⟩

/-- The two-dimensional subspaces are precisely the unit translates of the trace kernel. -/
theorem two_dimensional_iff_trace_kernel_translate [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (degree : Module.finrank K L = 3) (W : Submodule K L) :
    Module.finrank K W = 2 ↔ ∃ a : Lˣ, W = translated_trace_kernel K L a := by
  constructor
  · exact exists_trace_kernel_translate K L degree W
  · rintro ⟨a, rfl⟩
    exact translated_trace_kernel_finrank K L degree a

end

end MathLibrary.Combinatorics.Singer
