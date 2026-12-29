import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential generating functions of actual labelled structures

The cardinalities below are of dependent types of structures on given finite
label sets, rather than sequences assigned by a formal convolution.
-/

namespace MathLibrary.AnalyticCombinatorics

open Finset BigOperators

/-- A finite-valued labelled class with coherent transport by bijections.
Only finite label types are used in the transport and finiteness conditions. -/
structure LabelledClass where
  obj : Type → Type
  finite : ∀ (α : Type) [Finite α], Finite (obj α)
  relabel : ∀ {α β : Type} [Finite α] [Finite β], α ≃ β → obj α ≃ obj β
  relabel_refl : ∀ (α : Type) [Finite α], relabel (Equiv.refl α) = Equiv.refl (obj α)
  relabel_trans : ∀ {α β γ : Type} [Finite α] [Finite β] [Finite γ]
    (e : α ≃ β) (f : β ≃ γ), relabel (e.trans f) = (relabel e).trans (relabel f)

noncomputable def LabelledClass.count (A : LabelledClass) (n : ℕ) : ℕ :=
  Nat.card (A.obj (Fin n))

/-- Math Workspace anchor: h-9af77c44fc06aab3 -/
theorem LabelledClass.count_eq (A : LabelledClass) (α : Type) [Fintype α] :
    Nat.card (A.obj α) = A.count (Fintype.card α) := by
  exact Nat.card_congr (A.relabel (Fintype.equivFin α))

/-- Factorial-normalized formal generating series over characteristic zero. -/
noncomputable def countEGF (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / (n.factorial : ℚ)

/-- Math Workspace anchor: h-9af77c44fc06aab3 -/
@[simp] theorem countEGF_coeff (a : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (countEGF a) = (a n : ℚ) / (n.factorial : ℚ) :=
  PowerSeries.coeff_mk _ _

noncomputable def LabelledClass.egf (A : LabelledClass) : PowerSeries ℚ :=
  countEGF A.count

/-- Math Workspace anchor: h-9af77c44fc06aab3 -/
theorem LabelledClass.egf_coeff_recover (A : LabelledClass) (α : Type) [Fintype α] :
    (Nat.card (A.obj α) : ℚ) =
      ((Fintype.card α).factorial : ℚ) * PowerSeries.coeff (Fintype.card α) A.egf := by
  rw [A.count_eq, LabelledClass.egf, countEGF_coeff]
  have h : ((Fintype.card α).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Choose the labels in the left part; the complement is exactly the right
part.  The two local structures are distinct coordinates of a dependent pair. -/
def OrderedLabelledProduct (A B : LabelledClass) (α : Type) [Fintype α]
    [DecidableEq α] : Type :=
  Σ s : Finset α, A.obj (↥s) × B.obj (↥sᶜ)

/-- Math Workspace anchor: h-bf4a4afda4e0904a -/
theorem orderedLabelledProduct_finite (A B : LabelledClass) (α : Type) [Fintype α]
    [DecidableEq α] : Finite (OrderedLabelledProduct A B α) := by
  letI (s : Finset α) : Finite (A.obj (↥s)) := A.finite _
  letI (s : Finset α) : Finite (B.obj (↥sᶜ)) := B.finite _
  change Finite (Σ s : Finset α, A.obj (↥s) × B.obj (↥sᶜ))
  infer_instance

/-- Math Workspace anchor: h-bf4a4afda4e0904a -/
theorem orderedLabelledProduct_card (A B : LabelledClass) (α : Type) [Fintype α]
    [DecidableEq α] :
    Nat.card (OrderedLabelledProduct A B α) =
      ∑ k ∈ range (Fintype.card α + 1),
        (Fintype.card α).choose k * A.count k * B.count (Fintype.card α - k) := by
  classical
  letI (s : Finset α) : Finite (A.obj (↥s)) := A.finite _
  letI (s : Finset α) : Finite (B.obj (↥sᶜ)) := B.finite _
  letI (s : Finset α) : Fintype (A.obj (↥s)) := Fintype.ofFinite _
  letI (s : Finset α) : Fintype (B.obj (↥sᶜ)) := Fintype.ofFinite _
  change Nat.card (Σ s : Finset α, A.obj (↥s) × B.obj (↥sᶜ)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, A.count_eq, B.count_eq,
    Fintype.card_coe, Finset.card_compl]
  simp only [Nat.card_eq_fintype_card]
  rw [← Finset.sum_fiberwise_of_maps_to' (g := Finset.card)
    (s := (univ : Finset (Finset α))) (t := range (Fintype.card α + 1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))
    (fun k => A.count k * B.count (Fintype.card α - k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, nsmul_eq_mul]
  have hf : (univ : Finset (Finset α)).filter (fun s => s.card = k) = (univ : Finset α).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [hf, Finset.card_powersetCard, Finset.card_univ, mul_assoc]
  rfl

noncomputable def labelledProductCount (A B : LabelledClass) (n : ℕ) : ℕ :=
  Nat.card (OrderedLabelledProduct A B (Fin n))

/-- Math Workspace anchor: h-bf4a4afda4e0904a -/
theorem labelledProductCount_eq (A B : LabelledClass) (n : ℕ) :
    labelledProductCount A B n =
      ∑ k ∈ range (n + 1), n.choose k * A.count k * B.count (n - k) := by
  simpa only [labelledProductCount, Fintype.card_fin] using
    orderedLabelledProduct_card A B (Fin n)

/-- Math Workspace anchor: h-bf4a4afda4e0904a -/
theorem countEGF_binomial_product (a b : ℕ → ℕ) :
    countEGF (fun n => ∑ k ∈ range (n + 1), n.choose k * a k * b (n-k)) =
      countEGF a * countEGF b := by
  apply PowerSeries.ext
  intro n
  simp only [countEGF_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum, Nat.cast_mul]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk' : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk : ((n-k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n-k))
  field_simp
  linear_combination (a k : ℚ) * (b (n-k) : ℚ) * hchoose

/-- Math Workspace anchor: h-bf4a4afda4e0904a -/
theorem orderedLabelledProduct_egf (A B : LabelledClass) :
    countEGF (labelledProductCount A B) = A.egf * B.egf := by
  have h : labelledProductCount A B =
      fun n => ∑ k ∈ range (n + 1), n.choose k * A.count k * B.count (n-k) :=
    funext (labelledProductCount_eq A B)
  rw [h]
  exact countEGF_binomial_product _ _

end MathLibrary.AnalyticCombinatorics
