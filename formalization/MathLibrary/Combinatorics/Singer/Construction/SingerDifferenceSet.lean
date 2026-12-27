import MathLibrary.Combinatorics.Singer.ProjectiveCount.KernelDirections
import MathLibrary.Combinatorics.Singer.QuotientIntersection.TraceCosets
import MathLibrary.Combinatorics.Singer.CyclicCoordinates.UnitQuotient
import MathLibrary.Combinatorics.DifferenceSets.Operations.ComplementRelabel
import Mathlib.FieldTheory.Finite.Trace

namespace MathLibrary.Combinatorics.Singer

open scoped Pointwise
open DifferenceSets QuotientIntersection

noncomputable section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The projective count and the intersection count use the same trace-zero cosets. -/
theorem trace_kernel_support_eq_trace_zero_cosets :
    trace_kernel_support K L = trace_zero_cosets K L := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    let unit := Units.mk0 x.val.val (fun h => x.property (Subtype.ext h))
    exact (unit_class_mem_trace_zero_cosets_iff K L unit).mpr (LinearMap.mem_ker.mp x.val.property)
  · rintro ⟨unit, hu, rfl⟩
    let x : NonzeroTraceKernel K L :=
      ⟨⟨unit, LinearMap.mem_ker.mpr hu⟩, fun h => unit.ne_zero (congrArg Subtype.val h)⟩
    refine ⟨x, ?_⟩
    change unit_class K L (Units.mk0 _ _) = unit_class K L unit
    congr 1
    exact Units.ext rfl

variable [Finite L]

local instance : DecidableEq (Additive (SingerQuotient K L)) := Classical.decEq _

/-- Regard the finite set of trace-zero cosets as a subset of the additive quotient group. -/
def additive_trace_support : Finset (Additive (SingerQuotient K L)) :=
  (Set.toFinite (trace_zero_cosets K L : Set (Additive (SingerQuotient K L)))).toFinset

@[simp]
theorem coe_additive_trace_support :
    (additive_trace_support K L : Set (Additive (SingerQuotient K L))) = trace_zero_cosets K L :=
  Set.Finite.coe_toFinset _

/-- The trace-zero cosets form a difference set in the quotient written additively. -/
theorem quotient_trace_is_difference_set [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) :
    IsDifferenceSet (additive_trace_support K L) (Nat.card K + 1) 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← Set.ncard_coe_finset, coe_additive_trace_support, ← trace_kernel_support_eq_trace_zero_cosets]
    exact (trace_kernel_support_card K L degree).2
  · intro t ht
    have translate :
        ((t +ᵥ additive_trace_support K L : Finset (Additive (SingerQuotient K L))) :
          Set (Additive (SingerQuotient K L))) =
        Additive.toMul t • trace_zero_cosets K L := by
      rw [Finset.coe_vadd_finset, coe_additive_trace_support]
      rfl
    rw [difference_count_eq_card_inter, ← Set.ncard_coe_finset, Finset.coe_inter,
      coe_additive_trace_support, translate]
    exact trace_zero_cosets_inter_translate_ncard K L degree (Additive.toMul t) ht

/-- Pull the trace-zero support back along its cyclic labeling. -/
def indexed_trace_support {v : ℕ}
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) : Finset (ZMod v) :=
  affine_relabel (additive_trace_support K L) coordinates.symm 0

theorem mem_indexed_trace_support {v : ℕ}
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (i : ZMod v) :
    i ∈ indexed_trace_support K L coordinates ↔ Additive.toMul (coordinates i) ∈ trace_zero_cosets K L := by
  rw [indexed_trace_support, affine_relabel, Finset.mem_map_equiv]
  have relation : ((coordinates.symm.toEquiv.trans (Equiv.addRight 0)).symm i) = coordinates i := by
    simp
  rw [relation, ← Finset.mem_coe, coe_additive_trace_support]
  rfl

/-- In a cubic extension, the trace condition is the vanishing of the three Frobenius terms. -/
theorem trace_eq_zero_iff_power_sum [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (x : L) :
    Algebra.trace K L x = 0 ↔ x + x ^ Nat.card K + x ^ (Nat.card K ^ 2) = 0 := by
  have formula : algebraMap K L (Algebra.trace K L x) = x + x ^ Nat.card K + x ^ (Nat.card K ^ 2) := by
    simpa [degree, Finset.sum_range_succ] using FiniteField.algebraMap_trace_eq_sum_pow K L x
  rw [← formula]
  simp

/-- The cyclic residue labels of the trace-zero cosets, using the chosen generator. -/
def singer_difference_set [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (γ : Lˣ) (generator : ∀ u, u ∈ Subgroup.zpowers γ) :
    Finset (ZMod (Nat.card K ^ 2 + Nat.card K + 1)) :=
  indexed_trace_support K L (unit_quotient_coordinates K L degree γ generator).toAdditive

/-- Singer's cyclic difference set has q+1 points and every nonzero difference occurs once. -/
theorem singer_is_difference_set [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (γ : Lˣ) (generator : ∀ u, u ∈ Subgroup.zpowers γ) :
    IsDifferenceSet (singer_difference_set K L degree γ generator) (Nat.card K + 1) 1 :=
  is_difference_set_affine_relabel (quotient_trace_is_difference_set K L degree)
    (unit_quotient_coordinates K L degree γ generator).toAdditive.symm 0

/-- An integer label belongs to the singer set exactly when its generator power has trace zero. -/
theorem mem_singer_difference_set_intCast [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (γ : Lˣ) (generator : ∀ u, u ∈ Subgroup.zpowers γ) (i : ℤ) :
    (i : ZMod (Nat.card K ^ 2 + Nat.card K + 1)) ∈ singer_difference_set K L degree γ generator ↔
      Algebra.trace K L ((γ ^ i : Lˣ) : L) = 0 := by
  rw [singer_difference_set, mem_indexed_trace_support]
  change unit_quotient_coordinates K L degree γ generator (Multiplicative.ofAdd (i : ZMod _)) ∈
    trace_zero_cosets K L ↔ _
  rw [unit_quotient_coordinates_intCast]
  exact unit_class_mem_trace_zero_cosets_iff K L (γ ^ i)

end

end MathLibrary.Combinatorics.Singer
