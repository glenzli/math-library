import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith

/-!
# Cofinite and nonprincipal ultrafilters

An infinite set can be made large while retaining the cofinite filter.
The singleton parity example shows where negation fails for a reduced product.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace MathLibrary.ModelTheory

private def squares : Set ℕ := Set.range fun n : ℕ => n ^ 2

private theorem strictMono_square : StrictMono (fun n : ℕ => n ^ 2) := by
  intro a b hab
  exact (sq_lt_sq₀ (Nat.zero_le a) (Nat.zero_le b)).mpr hab

private theorem exists_cofinite_extension_with {s : Set ℕ} (hs : s.Infinite) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧ s ∈ U := by
  letI : NeBot ((cofinite : Filter ℕ) ⊓ 𝓟 s) := hs.cofinite_inf_principal_neBot
  obtain ⟨U, hU⟩ := exists_ultrafilter_le (cofinite ⊓ 𝓟 s)
  exact ⟨U, hU.trans inf_le_left, le_principal_iff.mp (hU.trans inf_le_right)⟩

/-- Math Workspace anchor: h-a428ed72d0237d07 (The cofinite filter).
A nonprincipal ultrafilter on the naturals contains all cofinite sets. -/
theorem nat_ultrafilter_nonprincipal_iff_le_cofinite (U : Ultrafilter ℕ) :
    (∀ n : ℕ, U ≠ pure n) ↔ (U : Filter ℕ) ≤ cofinite := by
  constructor
  · intro notPrincipal
    rcases U.le_cofinite_or_eq_pure with h | ⟨n, h⟩
    · exact h
    · exact (notPrincipal n h).elim
  · intro h n equal
    have mem : ({n} : Set ℕ)ᶜ ∈ (U : Filter ℕ) :=
      h (Set.finite_singleton n).compl_mem_cofinite
    simp [equal] at mem

/-- Math Workspace anchor: h-a428ed72d0237d07 (The squares and their complement).
Either the squares or their complement can independently be made large
in an ultrafilter extending the cofinite filter. -/
theorem squares_and_complement_can_each_be_large :
    (∃ U : Ultrafilter ℕ, (∀ n : ℕ, U ≠ pure n) ∧ squares ∈ U) ∧
      (∃ U : Ultrafilter ℕ, (∀ n : ℕ, U ≠ pure n) ∧ squaresᶜ ∈ U) := by
  have squareInfinite : squares.Infinite := Set.infinite_range_of_injective strictMono_square.injective
  let between (n : ℕ) := (n+1)^2+1
  have betweenInjective : Function.Injective between := by
    intro a b equal
    exact Nat.succ_injective (strictMono_square.injective (Nat.add_right_cancel equal))
  have gapSubset : Set.range between ⊆ squaresᶜ := by
    rintro _ ⟨n, rfl⟩ ⟨a, ha⟩
    change a^2 = (n+1)^2+1 at ha
    rcases le_or_gt a (n+1) with le | gt
    · have bound := strictMono_square.monotone le
      change a^2 ≤ (n+1)^2 at bound
      omega
    · have bound := strictMono_square.monotone (show n+2 ≤ a by omega)
      change (n+2)^2 ≤ a^2 at bound
      nlinarith
  have build {s : Set ℕ} (infinite : s.Infinite) :
      ∃ U : Ultrafilter ℕ, (∀ n : ℕ, U ≠ pure n) ∧ s ∈ U := by
    obtain ⟨U, hU, hs⟩ := exists_cofinite_extension_with infinite
    exact ⟨U, (nat_ultrafilter_nonprincipal_iff_le_cofinite U).mpr hU, hs⟩
  exact ⟨build squareInfinite, build ((Set.infinite_range_of_injective betweenInjective).mono gapSubset)⟩

private noncomputable def squaresUpTo (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (· ∈ squares)

/-- Math Workspace anchor: h-a428ed72d0237d07 (Asymptotic proportion).
The proportion of squares below n tends to zero, in a denominator-free form. -/
theorem squares_have_zero_density (k n : ℕ) (hk : 0 < k) (hn : (2*k)^2 ≤ n) :
    k * (squaresUpTo n).card ≤ n+1 := by
  classical
  let s := Nat.sqrt n
  have squareCount : (squaresUpTo n).card = s+1 := by
    have description :
        squaresUpTo n = (Finset.range (s+1)).image (fun a : ℕ => a^2) := by
      ext a
      simp only [squaresUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
        squares, Set.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨le, b, rfl⟩
        exact ⟨b, Nat.le_sqrt'.mpr le, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨Nat.le_sqrt'.mp hb, b, rfl⟩
    rw [description, Finset.card_image_of_injective _ strictMono_square.injective, Finset.card_range]
  have enough : 2*k ≤ s := Nat.le_sqrt'.mpr hn
  have pos : 1 ≤ s := by omega
  rw [squareCount]
  calc
    k*(s+1) ≤ k*(s+s) := Nat.mul_le_mul_left _ (Nat.add_le_add_left pos _)
    _ = (2*k)*s := by rw [Nat.mul_add, Nat.mul_comm 2 k, Nat.mul_succ, Nat.mul_one, Nat.add_mul]
    _ ≤ s*s := Nat.mul_le_mul_right _ enough
    _ ≤ n := Nat.sqrt_le n
    _ ≤ n+1 := Nat.le_succ n

private theorem neither_parity_is_cofinite :
    ¬ (∀ᶠ i : ℕ in cofinite, Even i) ∧ ¬ (∀ᶠ i : ℕ in cofinite, ¬ Even i) := by
  rw [Nat.cofinite_eq_atTop]
  constructor
  · intro even
    obtain ⟨a, ha⟩ := eventually_atTop.mp even
    have absurdEven : Even (2*a+1) := ha _ (by omega)
    obtain ⟨b, hb⟩ := absurdEven
    omega
  · intro odd
    obtain ⟨a, ha⟩ := eventually_atTop.mp odd
    exact ha (2*a) (by omega) ⟨a, by omega⟩

private def parityLanguage : Language := ⟨fun _ => Empty, fun n => PLift (n = 1)⟩

private def parityPredicate : parityLanguage.Formula Unit :=
  Relations.formula₁ (L := parityLanguage) ⟨rfl⟩ (Term.var ())

private def CoordinateSingleton (_i : ℕ) := Unit
private def parityRepresentative (i : ℕ) : CoordinateSingleton i := ()

private abbrev ParityQuotient := (cofinite : Filter ℕ).Product CoordinateSingleton

private local instance parityCoordinateStructure (i : ℕ) : parityLanguage.Structure (CoordinateSingleton i) where
  funMap {_} f _ := Empty.elim f
  RelMap {_} _ _ := Even i

private local instance parityPrestructure :
    parityLanguage.Prestructure ((cofinite : Filter ℕ).productSetoid CoordinateSingleton) where
  toStructure :=
    { funMap := fun {_} f _ => Empty.elim f
      RelMap := fun {_} _ _ => ∀ᶠ i : ℕ in cofinite, Even i }
  fun_equiv := fun {_ f} => Empty.elim f
  rel_equiv := fun _ _ _ => rfl

private local instance : parityLanguage.Structure ParityQuotient := Language.quotientStructure

private theorem realize_parity_of_representative :
    parityPredicate.Realize (fun _ => (↑parityRepresentative : ParityQuotient)) ↔
      ∀ᶠ i : ℕ in cofinite, Even i := by
  change RelMap (L := parityLanguage) (⟨rfl⟩ : parityLanguage.Relations 1)
    (fun _ => (↑parityRepresentative : ParityQuotient)) ↔ _
  exact relMap_quotient_mk' (L := parityLanguage) ((cofinite : Filter ℕ).productSetoid CoordinateSingleton)
    (⟨rfl⟩ : parityLanguage.Relations 1) (fun _ => parityRepresentative)

/-- Math Workspace anchor: h-d355979556f82caf (Reduced-product negation).
Each factor is a singleton. Negation is true in the reduced product
even though the set of indices where the negation holds is not cofinite. -/
theorem parity_singleton_reduced_product_negation :
    (∀ a : ParityQuotient, Formula.Realize (∼parityPredicate) (fun _ => a)) ∧
      ¬ (∀ᶠ i : ℕ in cofinite,
          Formula.Realize (∼parityPredicate) (fun _ => parityRepresentative i)) := by
  let point := (↑parityRepresentative : ParityQuotient)
  have unique (a : ParityQuotient) : a = point := by
    induction a using Quotient.inductionOn with
    | _ representative =>
      exact Quotient.sound' (Eventually.of_forall fun i =>
        (show representative i = parityRepresentative i from Subsingleton.elim (α := Unit) _ _))
  constructor
  · intro a
    rw [unique a, Formula.realize_not]
    exact fun hp => neither_parity_is_cofinite.1 (realize_parity_of_representative.mp hp)
  · exact neither_parity_is_cofinite.2

end MathLibrary.ModelTheory
