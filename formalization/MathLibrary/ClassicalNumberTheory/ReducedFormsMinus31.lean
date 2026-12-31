import MathLibrary.ClassicalNumberTheory.ReducedBinaryFormBound
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.IntervalCases

namespace MathLibrary.ClassicalNumberTheory
open NumberField
open scoped Matrix

/-- Actual primitive reduced integer binary forms of discriminant D.
Math Workspace anchor: h-d27753101f9c8a4e -/
def PrimitiveReducedForms (D : ℤ) :=
  {t : ℤ×ℤ×ℤ // quadraticReducedBoundary t.1 t.2.1 t.2.2 ∧
    t.2.1^2-4*t.1*t.2.2=D ∧ Int.gcd (Int.gcd t.1 t.2.1 : ℤ) t.2.2=1}

/-- Exhaustive examination via the actual first coefficient bound and
integer discriminant equation; no presumed list of forms.
Math Workspace anchor: h-d27753101f9c8a4e -/
theorem reduced_forms_minus31_list (a b c : ℤ) :
    (quadraticReducedBoundary a b c ∧ b^2-4*a*c= -31 ∧
      Int.gcd (Int.gcd a b : ℤ) c=1) ↔
    ((a=1 ∧ b=1 ∧ c=8) ∨ (a=2 ∧ b=1 ∧ c=4) ∨ (a=2 ∧ b= -1 ∧ c=4)) := by
  constructor
  · rintro ⟨hr,hD,_⟩
    have hd := (reduced_binary_form_bound a b c hr).1
    rw [hD] at hd
    have ha1 := (reduced_binary_form_bound a b c hr).2.1
    have ha3 : a≤3 := by
      by_contra! h
      have h4 : 4≤a := by omega
      have hh : 16≤a^2 := by nlinarith [sq_nonneg (a-4)]
      omega
    obtain ⟨ha,hb,hc,hs⟩ := hr
    obtain ⟨hbl,hbu⟩ := abs_le.mp hb
    interval_cases a <;> interval_cases b
    all_goals norm_num at hD
    all_goals norm_num at hs
    all_goals norm_num
    all_goals omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> (unfold quadraticReducedBoundary; decide)

/-- The actual set of reduced forms has exactly three elements.
Math Workspace anchor: h-d27753101f9c8a4e -/
theorem reduced_forms_minus31_card : Nat.card (PrimitiveReducedForms (-31))=3 := by
  let f : Fin 3 → PrimitiveReducedForms (-31) :=
    ![⟨(1,1,8),by unfold quadraticReducedBoundary; decide⟩,⟨(2,1,4),by unfold quadraticReducedBoundary; decide⟩,⟨(2,-1,4),by unfold quadraticReducedBoundary; decide⟩]
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exfalso
    all_goals
      have hv := congrArg (fun t : PrimitiveReducedForms (-31) => t.1) h
      norm_num [f,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at hv
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a,b,c⟩,h⟩
    have h' : quadraticReducedBoundary a b c ∧ b^2-4*a*c= -31 ∧
      Int.gcd (Int.gcd a b : ℤ) c=1 := h
    rcases (reduced_forms_minus31_list a b c).mp h' with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨0,Subtype.ext rfl⟩
    · exact ⟨1,Subtype.ext rfl⟩
    · exact ⟨2,Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)]
  simp

/-- As in the source answer, the class number follows from the already
stated preceding ideal-class/reduced-form correspondence, not from a
calculation of ideal multiplication. The correspondence itself remains
an explicit prerequisite, not claimed as newly proved here.
Math Workspace anchor: h-d27753101f9c8a4e -/
theorem class_number_minus31_from_reduced_forms (K : Type) [Field K] [NumberField K]
    (hD : discr K= -31)
    (e : ClassGroup (𝓞 K) ≃ PrimitiveReducedForms (discr K)) :
    classNumber K=3 := by
  have e' : ClassGroup (𝓞 K) ≃ PrimitiveReducedForms (-31) := hD ▸ e
  rw [NumberField.classNumber,← Nat.card_eq_fintype_card,
    Nat.card_congr e',reduced_forms_minus31_card]

end MathLibrary.ClassicalNumberTheory
