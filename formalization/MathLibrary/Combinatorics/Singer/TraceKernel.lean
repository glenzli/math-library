import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Trace.Basic

/-!
# Two trace equations in a cubic extension

The trace form is Mathlib's bilinear form. An element outside the base field yields a
second independent covector. The common kernel in degree three is then a line.
-/

open scoped BigOperators

namespace MathLibrary.Combinatorics.Singer

private theorem prod_surjective_of_independent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f g : V →ₗ[K] K}
    (h : LinearIndependent K ![f, g]) :
    Function.Surjective (f.prod g) := by
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro ell hell
  have coordinates (p : K × K) : p = p.1 • (1, 0) + p.2 • (0, 1) := by
    ext <;> simp [smul_eq_mul]
  have hsum : ell (1, 0) • f + ell (0, 1) • g = 0 := by
    ext x
    have hz : ell (f x, g x) = 0 := DFunLike.congr_fun hell x
    have hsplit : ell (f x, g x) = f x • ell (1, 0) + g x • ell (0, 1) := by
      simpa only [map_add, map_smul] using congrArg ell (coordinates (f x, g x))
    change ell (1, 0) • f x + ell (0, 1) • g x = 0
    simpa only [smul_eq_mul, mul_comm] using hsplit.symm.trans hz
  have hcoeff := Fintype.linearIndependent_iff.mp h ![ell (1, 0), ell (0, 1)]
    (by simpa [Fin.sum_univ_two] using hsum)
  have hfst : ell (1, 0) = 0 := by simpa using hcoeff 0
  have hsnd : ell (0, 1) = 0 := by simpa using hcoeff 1
  apply LinearMap.ext
  intro p
  change ell p = 0
  simpa only [map_add, map_smul, hfst, hsnd, smul_zero, add_zero] using
    congrArg ell (coordinates p)

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- An element outside the image of the base field yields a trace covector independent of
the original trace, using the nondegenerate trace form of the separable extension. -/
theorem trace_inverse_covectors_independent (a : L)
    (ha : a ∉ Set.range (algebraMap K L)) :
    LinearIndependent K ![Algebra.trace K L, Algebra.traceForm K L a⁻¹] := by
  have ha₀ : a ≠ 0 := by
    intro hz
    exact ha ⟨0, by simp [hz]⟩
  have hinj : Function.Injective (Algebra.traceForm K L) :=
    LinearMap.ker_eq_bot.mp (traceForm_nondegenerate K L).ker_eq_bot
  have htrace : Algebra.traceForm K L 1 = Algebra.trace K L := by
    ext x
    simp [Algebra.traceForm_apply]
  rw [linearIndependent_fin2]
  change Algebra.traceForm K L a⁻¹ ≠ 0 ∧
    ∀ c : K, c • Algebra.traceForm K L a⁻¹ ≠ Algebra.trace K L
  constructor
  · intro hzero
    have hinv : a⁻¹ = 0 := hinj (by rw [hzero, map_zero])
    exact inv_ne_zero ha₀ hinv
  · intro c hc
    have hscale : c • a⁻¹ = 1 := hinj (by rw [map_smul, hc, htrace])
    apply ha
    refine ⟨c, ?_⟩
    simpa [Algebra.smul_def, mul_assoc, inv_mul_cancel₀ ha₀] using
      congrArg (fun z : L => z * a) hscale

/-- In degree three the trace-zero subspace has dimension two. -/
theorem trace_kernel_finrank (hdegree : Module.finrank K L = 3) :
    Module.finrank K (Algebra.trace K L).ker = 2 := by
  have hr := (Algebra.trace K L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L), finrank_top,
    Module.finrank_self, hdegree] at hr
  omega

/-- In a cubic separable extension, the common zero space of the two independent trace
covectors is one-dimensional. The second covector evaluates at `a⁻¹ * x`. -/
theorem common_trace_kernel_finrank (hdegree : Module.finrank K L = 3) (a : L)
    (ha : a ∉ Set.range (algebraMap K L)) :
    Module.finrank K
      ((Algebra.trace K L).ker ⊓ (Algebra.traceForm K L a⁻¹).ker : Submodule K L) = 1 := by
  let f := (Algebra.trace K L).prod (Algebra.traceForm K L a⁻¹)
  have hsurj : Function.Surjective f :=
    prod_surjective_of_independent (trace_inverse_covectors_independent K L a ha)
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
    hdegree] at hr
  change 1 + 1 + Module.finrank K ((Algebra.trace K L).prod (Algebra.traceForm K L a⁻¹)).ker = 3 at hr
  rw [LinearMap.ker_prod] at hr
  omega

end MathLibrary.Combinatorics.Singer
