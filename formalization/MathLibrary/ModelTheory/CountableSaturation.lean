import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Countable saturation from a decreasing sequence of large sets

The variables occupy finitely many slots. Parameters are free variables whose
values are fixed by the identity assignment, so the formula family can use
arbitrary parameters from the given model.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v w z

/-- Every countable finitely satisfiable family with parameters in this structure
has a simultaneous realization in this structure. -/
def CountablySaturated (L : Language.{u,v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (k : ℕ) (p : Set (L.BoundedFormula M k)), p.Countable →
    (∀ Γ : Finset p, ∃ b : Fin k → M, ∀ φ ∈ Γ, φ.val.Realize id b) →
    ∃ b : Fin k → M, ∀ φ ∈ p, φ.Realize id b

private theorem countablySaturated_of_sequences {L : Language.{u,v}} {M : Type w} [L.Structure M]
    (realizeSequence : ∀ (k : ℕ) (φ : ℕ → L.BoundedFormula M k),
      (∀ n : ℕ, ∃ b : Fin k → M, ∀ j < n, (φ j).Realize id b) →
      ∃ b : Fin k → M, ∀ j, (φ j).Realize id b) :
    CountablySaturated L M := by
  classical
  intro k p countable finite
  by_cases empty : p = ∅
  · obtain ⟨b, _⟩ := finite ∅
    exact ⟨b, by simp [empty]⟩
  · letI : Nonempty p := (Set.nonempty_iff_ne_empty.mpr empty).to_subtype
    letI : Countable p := countable
    obtain ⟨φ, onto⟩ := exists_surjective_nat p
    obtain ⟨b, hb⟩ := realizeSequence k (fun j => (φ j).val) (fun n => by
      obtain ⟨b, enough⟩ := finite ((Finset.range n).image φ)
      exact ⟨b, fun j hj => enough (φ j) (Finset.mem_image_of_mem φ (Finset.mem_range.mpr hj))⟩)
    refine ⟨b, fun ψ hψ => ?_⟩
    obtain ⟨j, identifies⟩ := onto ⟨ψ,hψ⟩
    have equation : (φ j).val = ψ := congrArg (fun item : p => item.val) identifies
    simpa only [equation] using hb j

/-- A descending family of large sets starts at the whole domain and has empty intersection. -/
def HasDescendingLargeSets {I : Type z} (U : Ultrafilter I) : Prop :=
  ∃ K : ℕ → Set I, K 0 = Set.univ ∧ Antitone K ∧
    (∀ n, K n ∈ U) ∧ ∀ i : I, ∃ n, i ∉ K n

private theorem realize_sequence_in_ultraproduct {L : Language.{u,v}} {I : Type z}
    (M : I → Type w) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    {U : Ultrafilter I} (descending : HasDescendingLargeSets U)
    (k : ℕ) (φ : ℕ → L.BoundedFormula ((U : Filter I).Product M) k)
    (prefixRealized : ∀ n : ℕ, ∃ b : Fin k → (U : Filter I).Product M,
      ∀ j < n, (φ j).Realize id b) :
    ∃ b : Fin k → (U : Filter I).Product M, ∀ j, (φ j).Realize id b := by
  classical
  obtain ⟨K, K_zero, K_anti, K_large, K_empty⟩ := descending
  let P := (U : Filter I).Product M
  let rep (a : P) : ∀ i, M i := Quotient.out a
  have rep_eq (a : P) : (↑(rep a) : P) = a := Quotient.out_eq' a
  let fits (n : ℕ) (i : I) := ∃ b : Fin k → M i, ∀ j < n, (φ j).Realize (fun a => rep a i) b
  have fits_large (n : ℕ) : ∀ᶠ i in U, fits n i := by
    obtain ⟨b, hb⟩ := prefixRealized n
    have each (j : Fin n) :
        ∀ᶠ i in U, (φ j.val).Realize (fun a => rep a i) (fun t => rep (b t) i) := by
      apply (Ultraproduct.boundedFormula_realize_cast (M := M) (u := U)
        (φ j.val) rep (fun t => rep (b t))).mp
      simpa only [rep_eq] using hb j.val j.isLt
    filter_upwards [eventually_all.mpr each] with i all
    exact ⟨fun t => rep (b t) i, fun j hj => all ⟨j,hj⟩⟩
  let good (n : ℕ) (i : I) := i ∈ K n ∧ fits n i
  have good_zero (i : I) : good 0 i := by
    refine ⟨by simp [K_zero], fun _ => Classical.choice (inferInstance : Nonempty (M i)), ?_⟩
    intro j impossible
    omega
  have good_anti {a b : ℕ} (order : a ≤ b) {i : I} (h : good b i) : good a i :=
    ⟨K_anti order h.1, h.2.imp fun x hx j hj => hx j (hj.trans_le order)⟩
  have missing (i : I) : ∃ n, ¬ good n i :=
    (K_empty i).imp fun _ fails h => fails h.1
  let firstMissing (i : I) := Nat.find (missing i)
  have fails (i : I) : ¬ good (firstMissing i) i := Nat.find_spec (missing i)
  have positive (i : I) : 0 < firstMissing i := by
    by_contra! nonpositive
    exact fails i ((Nat.eq_zero_of_le_zero nonpositive).symm ▸ good_zero i)
  let lastGood (i : I) := firstMissing i - 1
  have canMatch (i : I) : good (lastGood i) i := by
    have before : lastGood i < Nat.find (missing i) := by
      have := positive i
      change firstMissing i - 1 < firstMissing i
      omega
    exact Classical.not_not.mp (Nat.find_min (missing i) before)
  choose witnesses witnessGood using fun i => (canMatch i).2
  let b (t : Fin k) : P := (↑(fun i => witnesses i t) : P)
  refine ⟨b, fun j => ?_⟩
  have requires : (φ j).Realize id b ↔
      ∀ᶠ i in U, (φ j).Realize (fun a => rep a i) (witnesses i) := by
    simpa only [rep_eq, b, id] using
      (Ultraproduct.boundedFormula_realize_cast (M := M) (u := U)
        (φ j) rep (fun t i => witnesses i t))
  apply requires.mpr
  have both : ∀ᶠ i in U, good (j+1) i :=
    (show ∀ᶠ i in U, i ∈ K (j+1) from K_large (j+1)).and (fits_large (j+1))
  filter_upwards [both] with i hi
  have earlier : j+1 < firstMissing i := by
    by_contra! backwards
    exact fails i (good_anti backwards hi)
  exact witnessGood i j (show j < lastGood i by dsimp [lastGood]; omega)

/-- Math Workspace anchor: h-9637b12af9ee71a6 (The arbitrary index set).
Countably incomplete ultrafilters yield countably saturated ultraproducts
for families of formulas with any fixed finite number of free variable slots. -/
theorem ultraproduct_countablySaturated_of_descending_large_sets
    {L : Language.{u,v}} {I : Type z} (M : I → Type w) [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] {U : Ultrafilter I} (descending : HasDescendingLargeSets U) :
    CountablySaturated L ((U : Filter I).Product M) :=
  countablySaturated_of_sequences (realize_sequence_in_ultraproduct M descending)

/-- On the naturals, the tails witness the required countable incompleteness. -/
theorem nat_ultrafilter_has_descending_large_sets {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) : HasDescendingLargeSets U := by
  refine ⟨fun n => {i | n ≤ i}, by simp, ?_, ?_, ?_⟩
  · intro a b le i hi
    exact le.trans hi
  · intro n
    apply hU
    rw [Nat.cofinite_eq_atTop]
    exact eventually_ge_atTop n
  · exact fun i => ⟨i+1, Nat.not_succ_le_self i⟩

/-- Math Workspace anchor: h-5dd6f3268463ce25 (The nonprincipal case).
A nonprincipal ultrafilter on the naturals gives a countably saturated ultraproduct. -/
theorem nat_ultraproduct_countablySaturated
    {L : Language.{u,v}} (M : ℕ → Type w) [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] {U : Ultrafilter ℕ} (nonprincipal : ∀ i : ℕ, U ≠ pure i) :
    CountablySaturated L ((U : Filter ℕ).Product M) := by
  apply ultraproduct_countablySaturated_of_descending_large_sets M
  apply nat_ultrafilter_has_descending_large_sets
  rcases U.le_cofinite_or_eq_pure with large | ⟨i, equal⟩
  · exact large
  · exact (nonprincipal i equal).elim

/-- Math Workspace anchor: h-9637b12af9ee71a6 (The excluded principal case).
Every large set in a principal ultrafilter contains its distinguished point. -/
theorem principal_ultrafilter_has_no_descending_large_sets {I : Type z} (i₀ : I) :
    ¬ HasDescendingLargeSets (pure i₀) := by
  rintro ⟨K, _, _, large, exhausted⟩
  obtain ⟨n, absent⟩ := exhausted i₀
  exact absent (Ultrafilter.mem_pure.mp (large n))

private def avoidParameter {L : Language.{u,v}} {M : Type w} (a : M) :
    L.BoundedFormula M 1 :=
  (BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl a))).not

/-- Math Workspace anchor: h-34f1329e76d5fbf2 (Uncountability).
An infinite countably saturated structure has an uncountable carrier. -/
theorem uncountable_of_infinite_countablySaturated {L : Language.{u,v}} {M : Type w}
    [L.Structure M] [Infinite M] (sat : CountablySaturated L M) : ¬ Countable M := by
  classical
  intro countable
  letI := countable
  let p := Set.range (avoidParameter (L := L) : M → L.BoundedFormula M 1)
  have finite (Γ : Finset p) : ∃ b : Fin 1 → M, ∀ φ ∈ Γ, φ.val.Realize id b := by
    have names (φ : p) : ∃ a : M, avoidParameter a = φ.val := φ.property
    choose namesFor equality using names
    obtain ⟨b, hb⟩ := (Γ.image namesFor).exists_notMem
    refine ⟨fun _ => b, fun φ hφ => ?_⟩
    rw [← equality φ]
    change ¬ b = namesFor φ
    intro equal
    exact hb (equal.symm ▸ Finset.mem_image_of_mem namesFor hφ)
  obtain ⟨b, realizes⟩ := sat 1 p (Set.countable_range _) finite
  have avoidsSelf := realizes (avoidParameter (b 0)) ⟨b 0,rfl⟩
  exact avoidsSelf rfl

end MathLibrary.ModelTheory
