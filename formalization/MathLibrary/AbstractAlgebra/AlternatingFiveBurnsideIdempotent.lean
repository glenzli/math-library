import MathLibrary.AbstractAlgebra.BurnsideIdempotents

/-!
# The top-supported integral idempotent for the alternating group A₅

The perfectness of the actual alternating group on five letters and the
integral classification select its top perfect conjugacy class.
-/

open scoped Classical Pointwise
open MathLibrary.AbstractAlgebra.BurnsideIdempotents
open MathLibrary.AbstractAlgebra.BurnsideMarkCriterion
open MathLibrary.AbstractAlgebra.PerfectResidual

namespace MathLibrary.AbstractAlgebra.AlternatingFiveBurnsideIdempotent

abbrev A5 := alternatingGroup (Fin 5)

/-- The perfect conjugacy class of the full subgroup of A₅. -/
def topPerfectClass : PerfectClass A5 :=
  ⟨classOf ⊤, ⊤, Group.IsPerfect.top_iff.mpr alternating_five_perfect, rfl⟩

/-- The integral Burnside element indexed by the singleton top perfect class. -/
noncomputable def topIdempotent : BurnsideRing A5 := ofPerfectClasses {topPerfectClass}

private theorem ambient_residual_top : ambientResidual (⊤ : Subgroup A5) = ⊤ := by
  letI : Group.IsPerfect (⊤ : Subgroup A5) := Group.IsPerfect.top_iff.mpr alternating_five_perfect
  rw [ambientResidual, residual_eq_top_of_perfect, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private theorem residual_class_mem_top_iff (H : Subgroup A5) :
    residualClass H ∈ ({topPerfectClass} : Set (PerfectClass A5)) ↔ H = ⊤ := by
  constructor
  · intro h
    have hc : classOf (ambientResidual H) = classOf (⊤ : Subgroup A5) :=
      congrArg Subtype.val (Set.mem_singleton_iff.mp h)
    obtain ⟨g, hg⟩ := exists_conj_of_class_eq hc
    have hn : (⊤ : Subgroup A5).Normal := inferInstance
    have hr : ambientResidual H = ⊤ := hg.symm.trans (hn.conjAct g)
    have hle : ambientResidual H ≤ H := Subgroup.map_subtype_le _
    exact top_unique (hr.symm.le.trans hle)
  · rintro rfl
    apply Set.mem_singleton_iff.mpr
    exact Subtype.ext (congrArg classOf ambient_residual_top)

/-- Math Workspace anchor: h-8a44efd7f6fa266f

The mark is one at the whole group and zero at every proper subgroup. -/
theorem mark_top_idempotent (H : Subgroup A5) :
    mark topIdempotent H = if H = ⊤ then 1 else 0 := by
  rw [topIdempotent, mark_of_perfect_classes]
  by_cases h : H = ⊤
  · rw [if_pos ((residual_class_mem_top_iff H).mpr h), if_pos h]
  · rw [if_neg (fun hx => h ((residual_class_mem_top_iff H).mp hx)), if_neg h]

/-- Math Workspace anchor: h-8a44efd7f6fa266f

The top-supported integral idempotent of the actual A₅ is primitive. -/
theorem top_idempotent_primitive : Primitive topIdempotent := by
  refine (primitive_iff_unique_class topIdempotent).mpr ⟨topPerfectClass, rfl, ?_⟩
  intro i hi
  exact Set.singleton_eq_singleton_iff.mp (of_perfect_classes_injective hi.symm)

/-- Math Workspace anchor: h-8a44efd7f6fa266f

The specified mark vector is realized by a unique integral primitive idempotent. -/
theorem exists_unique_top_supported_primitive :
    ∃! e : BurnsideRing A5, Primitive e ∧
      ∀ H : Subgroup A5, mark e H = if H = ⊤ then 1 else 0 := by
  refine ⟨topIdempotent, ⟨top_idempotent_primitive, mark_top_idempotent⟩, ?_⟩
  intro e he
  exact ext_marks (fun H => (he.2 H).trans (mark_top_idempotent H).symm)

end MathLibrary.AbstractAlgebra.AlternatingFiveBurnsideIdempotent
