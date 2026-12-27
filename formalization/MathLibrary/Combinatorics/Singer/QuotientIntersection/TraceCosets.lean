import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.QuotientGroup.Defs
import MathLibrary.Combinatorics.Singer.TraceKernel

open scoped Pointwise

namespace MathLibrary.Combinatorics.Singer.QuotientIntersection

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The subgroup of units of the extension coming from base-field units. -/
def base_units : Subgroup Lˣ :=
  (Units.map (algebraMap K L).toMonoidHom).range

/-- The multiplicative group of the extension modulo the embedded base units. -/
abbrev SingerQuotient := Lˣ ⧸ base_units K L

/-- The quotient homomorphism sending a nonzero element to its base-unit coset. -/
def unit_class : Lˣ →* SingerQuotient K L :=
  QuotientGroup.mk' (base_units K L)

/-- The cosets represented by nonzero elements of trace zero. -/
def trace_zero_cosets : Set (SingerQuotient K L) :=
  unit_class K L '' {x : Lˣ | Algebra.trace K L (x : L) = 0}

/-- Equality of unit cosets is exactly rescaling by a nonzero base-field scalar. -/
theorem unit_class_eq_iff_scalar (x y : Lˣ) :
    unit_class K L x = unit_class K L y ↔ ∃ c : Kˣ, (y : L) = (c : K) • (x : L) := by
  rw [unit_class, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨z, ⟨c, rfl⟩, h⟩
    refine ⟨c, ?_⟩
    have hval := congrArg (fun u : Lˣ ↦ (u : L)) h.symm
    change (y : L) = (x : L) * algebraMap K L (c : K) at hval
    simpa only [Algebra.smul_def, mul_comm] using hval
  · rintro ⟨c, h⟩
    refine ⟨Units.map (algebraMap K L).toMonoidHom c, ⟨c, rfl⟩, ?_⟩
    apply Units.ext
    change (x : L) * algebraMap K L (c : K) = (y : L)
    simpa only [Algebra.smul_def, mul_comm] using h.symm

/-- A unit represents the identity class exactly when it belongs to the base field. -/
theorem unit_class_eq_one_iff (a : Lˣ) :
    unit_class K L a = 1 ↔ (a : L) ∈ Set.range (algebraMap K L) := by
  change (a : SingerQuotient K L) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨(c : K), congrArg (fun u : Lˣ ↦ (u : L)) h⟩
  · rintro ⟨c, h⟩
    have hc : c ≠ 0 := by
      intro hzero
      exact a.ne_zero (by rw [← h, hzero, map_zero])
    refine ⟨Units.mk0 c hc, ?_⟩
    exact Units.ext h

/-- Membership in the trace-zero set can be tested on any representative. -/
theorem unit_class_mem_trace_zero_cosets_iff (x : Lˣ) :
    unit_class K L x ∈ trace_zero_cosets K L ↔ Algebra.trace K L (x : L) = 0 := by
  constructor
  · rintro ⟨y, hy, hclass⟩
    obtain ⟨c, hscale⟩ := (unit_class_eq_iff_scalar K L y x).mp hclass
    change Algebra.trace K L (y : L) = 0 at hy
    rw [hscale, map_smul, hy, smul_zero]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Membership in the trace-zero set and its translate by the class of a
is equivalent to the two trace equations on the representative x. -/
theorem unit_class_mem_inter_translate_iff (a x : Lˣ) :
    unit_class K L x ∈ trace_zero_cosets K L ∩ unit_class K L a • trace_zero_cosets K L ↔
    Algebra.trace K L (x : L) = 0 ∧
      Algebra.trace K L ((a : L)⁻¹ * (x : L)) = 0 := by
  rw [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← map_inv, ← map_mul]
  simp only [unit_class_mem_trace_zero_cosets_iff, Units.val_mul, Units.val_inv_eq_inv_val]

/-- In a separable cubic extension, the trace-zero cosets and their translate by
any nonidentity class meet in exactly one coset. -/
theorem trace_zero_cosets_inter_translate_ncard [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hdegree : Module.finrank K L = 3) (g : SingerQuotient K L) (hg : g ≠ 1) :
    (trace_zero_cosets K L ∩ g • trace_zero_cosets K L).ncard = 1 := by
  have hsurj : Function.Surjective (unit_class K L) :=
    QuotientGroup.mk'_surjective (base_units K L)
  obtain ⟨a, rfl⟩ := hsurj g
  have ha : (a : L) ∉ Set.range (algebraMap K L) :=
    fun h ↦ hg ((unit_class_eq_one_iff K L a).mpr h)
  let W : Submodule K L := (Algebra.trace K L).ker ⊓ (Algebra.traceForm K L (a : L)⁻¹).ker
  have hW : Module.finrank K W = 1 := common_trace_kernel_finrank K L hdegree (a : L) ha
  have hW_iff (x : L) : x ∈ W ↔
      Algebra.trace K L x = 0 ∧ Algebra.trace K L ((a : L)⁻¹ * x) = 0 := by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, Algebra.traceForm_apply]
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp hW
  let u := Units.mk0 (v : L) (fun hz ↦ hv (Subtype.ext hz))
  have hu : unit_class K L u ∈
      trace_zero_cosets K L ∩ unit_class K L a • trace_zero_cosets K L :=
    (unit_class_mem_inter_translate_iff K L a u).mpr ((hW_iff _).mp v.property)
  refine Set.ncard_eq_one.mpr ⟨unit_class K L u,
    Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hu)⟩
  intro z hz
  obtain ⟨x, rfl⟩ := hsurj z
  let w : W := ⟨(x : L), (hW_iff _).mpr ((unit_class_mem_inter_translate_iff K L a x).mp hz)⟩
  obtain ⟨c, hc⟩ := hspan w
  have hscale : c • (v : L) = (x : L) := congrArg (fun t : W ↦ (t : L)) hc
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by simpa only [zero_smul] using hscale.symm)
  exact Set.mem_singleton_iff.mpr
    (((unit_class_eq_iff_scalar K L u x).mpr ⟨Units.mk0 c hc₀, hscale.symm⟩).symm)

end MathLibrary.Combinatorics.Singer.QuotientIntersection
