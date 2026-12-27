import MathLibrary.ModelTheory.CountableSaturation

/-!
# Finite label sets and their ultrapower

Every finite list of required labels belongs to a finite set. Taking larger
finite initial segments produces a single ultrapower element with every label.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

private inductive LabelRelation : ℕ → Type
  | label (j : ℕ) : LabelRelation 1

private def labelLanguage : Language := ⟨fun _ => Empty, LabelRelation⟩

private local instance : labelLanguage.Structure (Finset ℕ) where
  funMap {_} f _ := Empty.elim f
  RelMap | .label j => fun x => j ∈ x 0

private def asksForLabel {α : Type} (j : ℕ) : labelLanguage.BoundedFormula α 1 :=
  Relations.boundedFormula₁ (L := labelLanguage) (.label j) (.var (Sum.inr 0))

private theorem originally_has_label {α : Type} (j : ℕ) (v : α → Finset ℕ)
    (x : Fin 1 → Finset ℕ) : (asksForLabel j).Realize v x ↔ j ∈ x 0 :=
  Iff.rfl

/-- Math Workspace anchor: h-58dc2533190a4667 (Failure of saturation of the finite-label model).
The countable family of unary label requirements has no realization in the finite-set model. -/
theorem finite_labels_not_countablySaturated :
    ¬ CountablySaturated labelLanguage (Finset ℕ) := by
  classical
  intro sat
  let p := Set.range (asksForLabel (α := Finset ℕ))
  have finite (Γ : Finset p) : ∃ x : Fin 1 → Finset ℕ, ∀ φ ∈ Γ, φ.val.Realize id x := by
    have indexes (φ : p) : ∃ j : ℕ, asksForLabel j = φ.val := φ.property
    choose labelFor eq using indexes
    refine ⟨fun _ => Γ.image labelFor, fun φ hφ => ?_⟩
    rw [← eq φ, originally_has_label]
    exact Finset.mem_image_of_mem labelFor hφ
  obtain ⟨x, hx⟩ := sat 1 p (Set.countable_range _) finite
  obtain ⟨j, missing⟩ := (x 0).exists_notMem
  exact missing ((originally_has_label j id x).mp (hx _ ⟨j,rfl⟩))

private abbrev LabelProduct (U : Ultrafilter ℕ) := (U : Filter ℕ).Product (fun _ => Finset ℕ)

private theorem product_has_label {U : Ultrafilter ℕ}
    (j : ℕ) (s : ℕ → Finset ℕ) :
    (asksForLabel (α := Empty) j).Realize default (fun _ => (↑s : LabelProduct U)) ↔
      ∀ᶠ i : ℕ in U, j ∈ s i := by
  let φ : labelLanguage.BoundedFormula Empty 1 := asksForLabel j
  have transferred := Ultraproduct.boundedFormula_realize_cast
    (M := fun _ : ℕ => Finset ℕ) (u := U) φ default (fun _ => s)
  rw [Unique.eq_default (fun a : Empty => (↑((default : Empty → ℕ → Finset ℕ) a) : LabelProduct U))]
    at transferred
  exact transferred

/-- Math Workspace anchor: h-58dc2533190a4667 (An element with every label).
The sequence of finite initial segments gives an element with every label, outside the diagonal copy. -/
theorem label_ultrapower_has_all_labels_new_element {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ x : LabelProduct U, (∀ j, (asksForLabel (α := Empty) j).Realize default (fun _ => x)) ∧
      ∀ a : Finset ℕ, x ≠ (↑(fun _ : ℕ => a) : LabelProduct U) := by
  let initial (i : ℕ) := Finset.range (i+1)
  have present (j : ℕ) :
      (asksForLabel (α := Empty) j).Realize default (fun _ => (↑initial : LabelProduct U)) := by
    apply (product_has_label j initial).mpr
    apply hU
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop j] with i hi
    exact Finset.mem_range.mpr (lt_of_le_of_lt hi (Nat.lt_succ_self i))
  refine ⟨↑initial, present, fun a equal => ?_⟩
  obtain ⟨j, absent⟩ := a.exists_notMem
  have old := present j
  rw [equal] at old
  exact absent (eventually_const.mp ((product_has_label j (fun _ => a)).mp old))

end MathLibrary.ModelTheory
