import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Order.Filter.Cofinite

/-!
# Ultraproducts of the growing finite intervals

Truncated representatives embed the naturals in the dependent product.
The midpoint has arbitrarily large finite sets of points on either side.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace MathLibrary.ModelTheory

private abbrev Intervals (i : ℕ) := Fin (i+1)
private abbrev IntervalProduct (U : Ultrafilter ℕ) := (U : Filter ℕ).Product Intervals

private theorem eventually_ge_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (n : ℕ) :
    ∀ᶠ i : ℕ in U, n ≤ i := by
  apply hU
  rw [Nat.cofinite_eq_atTop]
  exact eventually_ge_atTop n

private def truncated (n : ℕ) (i : ℕ) : Intervals i :=
  ⟨min n i, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Distinct naturals give distinct truncated representative classes. -/
def growingFiniteUltraproductEmbedding {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) : ℕ ↪ IntervalProduct U where
  toFun n := ((truncated n) : IntervalProduct U)
  inj' := by
    intro a b equal
    have eventuallyEqual : ∀ᶠ i : ℕ in U, truncated a i = truncated b i :=
      Quotient.exact' equal
    have tail : ∀ᶠ i : ℕ in U, a ≤ i ∧ b ≤ i :=
      (eventually_ge_of_le_cofinite hU a).and (eventually_ge_of_le_cofinite hU b)
    have agreement := (eventuallyEqual.and tail).mono fun i ⟨eq, ha, hb⟩ => by
      simpa [truncated, min_eq_left ha, min_eq_left hb] using congrArg Fin.val eq
    exact eventually_const.mp agreement

/-- Math Workspace anchor: h-52b3d4de34adc97e (Infinite product of the finite intervals).
The growing finite intervals have finite coordinates and an infinite ultraproduct. -/
theorem infinite_growing_finite_ultraproduct {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) : Infinite (IntervalProduct U) :=
  Infinite.of_injective _ (growingFiniteUltraproductEmbedding hU).injective

private local instance (i : ℕ) : Language.empty.Structure (Intervals i) := emptyStructure

/-- Math Workspace anchor: h-52b3d4de34adc97e (The finite lower-bound sentences).
Every fixed finite-cardinality lower-bound sentence transfers from a tail. -/
theorem finite_cardinality_sentences_hold_in_growing_ultraproduct {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (k : ℕ) :
    IntervalProduct U ⊨ Sentence.cardGe Language.empty k := by
  apply (Ultraproduct.sentence_realize (M := Intervals) (u := U) _).mpr
  filter_upwards [eventually_ge_of_le_cofinite hU (k-1)] with i enough
  apply (Sentence.realize_cardGe Language.empty k).mpr
  rw [Cardinal.mk_fintype, Fintype.card_fin]
  exact_mod_cast (show k ≤ i+1 by omega)

private local instance (i : ℕ) : Language.graph.Structure (Intervals i) where
  RelMap | .adj => fun x => x 0 < x 1

private def intervalProductLt {U : Ultrafilter ℕ} (a b : IntervalProduct U) : Prop :=
  RelMap (L := Language.graph) adj ![a,b]

private theorem intervalProductLt_on_representatives {U : Ultrafilter ℕ}
    (a b : ∀ i, Intervals i) :
    intervalProductLt (U := U) (↑a) (↑b) ↔ ∀ᶠ i : ℕ in U, a i < b i := by
  let pair : Fin 2 → ∀ i, Intervals i := ![a,b]
  have quotient := relMap_quotient_mk' ((U : Filter ℕ).productSetoid Intervals) adj pair
  simpa [intervalProductLt, pair, Ultraproduct.setoidPrestructure] using quotient

private def lowerEndpoint (i : ℕ) : Intervals i := 0
private def upperEndpoint (i : ℕ) : Intervals i := Fin.last i
private def midpoint (i : ℕ) : Intervals i := ⟨i/2, by omega⟩

/-- Math Workspace anchor: h-5ebb1809b2162591 (Endpoint classes).
The classes of the zero and last vertices are the two endpoints. -/
theorem growing_finite_ultraproduct_endpoints (U : Ultrafilter ℕ) :
    (∀ a : IntervalProduct U, a = (↑lowerEndpoint : IntervalProduct U) ∨
      intervalProductLt (U := U) (↑lowerEndpoint) a) ∧
    (∀ a : IntervalProduct U, a = (↑upperEndpoint : IntervalProduct U) ∨
      intervalProductLt (U := U) a (↑upperEndpoint)) := by
  constructor
  · intro a
    induction a using Quotient.inductionOn with
    | _ f =>
      rcases Ultrafilter.eventually_or.mp
        (Eventually.of_forall (f := (U : Filter ℕ)) (fun i =>
          (eq_or_lt_of_le (Fin.zero_le (f i))).imp Eq.symm id)) with same | greater
      · exact Or.inl (Quotient.sound' same)
      · exact Or.inr ((intervalProductLt_on_representatives lowerEndpoint f).mpr greater)
  · intro a
    induction a using Quotient.inductionOn with
    | _ f =>
      rcases Ultrafilter.eventually_or.mp
        (Eventually.of_forall (f := (U : Filter ℕ)) (fun i => eq_or_lt_of_le (Fin.le_last (f i)))) with same | less
      · exact Or.inl (Quotient.sound' same)
      · exact Or.inr ((intervalProductLt_on_representatives f upperEndpoint).mpr less)

/-- Math Workspace anchor: h-5ebb1809b2162591 (Arbitrarily many distinct points).
The same midpoint class works for every number of distinct witnesses above and below. -/
theorem midpoint_arbitrarily_many_on_both_sides {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (k : ℕ) :
    (∃ lo : Fin k ↪ IntervalProduct U, ∀ j, intervalProductLt (lo j) (↑midpoint)) ∧
      (∃ hi : Fin k ↪ IntervalProduct U, ∀ j, intervalProductLt (↑midpoint) (hi j)) := by
  let below (j : Fin k) (i : ℕ) := truncated j.val i
  let above (j : Fin k) (i : ℕ) := truncated (i/2 + 1 + j.val) i
  refine ⟨⟨(Fin.valEmbedding.trans (growingFiniteUltraproductEmbedding hU)), ?_⟩,
    ⟨⟨fun j => (above j : IntervalProduct U), ?_⟩, ?_⟩⟩
  · intro j
    apply (intervalProductLt_on_representatives (below j) midpoint).mpr
    filter_upwards [eventually_ge_of_le_cofinite hU (2*k)] with i hn
    have hj := j.isLt
    change min j.val i < i/2
    omega
  · intro a b equal
    have agree : ∀ᶠ i : ℕ in U, above a i = above b i := Quotient.exact' equal
    have eventually_same : ∀ᶠ _i : ℕ in U, a = b := by
      filter_upwards [agree, eventually_ge_of_le_cofinite hU (2*k)] with i eq hn
      have ha := a.isLt
      have hb := b.isLt
      have values := congrArg Fin.val eq
      change min (i/2+1+a.val) i = min (i/2+1+b.val) i at values
      apply Fin.ext
      omega
    exact eventually_const.mp eventually_same
  · intro j
    apply (intervalProductLt_on_representatives midpoint (above j)).mpr
    filter_upwards [eventually_ge_of_le_cofinite hU (2*k)] with i hn
    have hj := j.isLt
    change i/2 < min (i/2+1+j.val) i
    omega

/-- Math Workspace anchor: h-5ebb1809b2162591 (The strict inequalities at the midpoint).
The midpoint sits strictly between the prescribed endpoints. -/
theorem growing_finite_ultraproduct_midpoint_interior {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) :
    intervalProductLt (U := U) (↑lowerEndpoint) (↑midpoint) ∧
      intervalProductLt (U := U) (↑midpoint) (↑upperEndpoint) := by
  refine ⟨(intervalProductLt_on_representatives lowerEndpoint midpoint).mpr ?_,
    (intervalProductLt_on_representatives midpoint upperEndpoint).mpr ?_⟩
  · filter_upwards [eventually_ge_of_le_cofinite hU 2] with i hi
    change 0 < i/2
    omega
  · filter_upwards [eventually_ge_of_le_cofinite hU 2] with i hi
    change i/2 < i
    omega

end MathLibrary.ModelTheory
