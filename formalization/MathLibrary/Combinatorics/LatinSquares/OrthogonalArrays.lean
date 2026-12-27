import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace MathLibrary.Combinatorics.LatinSquares

/-- A square is Latin if each fixed row and each fixed column enumerates the symbols bijectively. -/
def IsLatinSquare {S : Type*} (L : S × S → S) : Prop :=
  (∀ x, Function.Bijective (fun y ↦ L (x, y))) ∧
    (∀ y, Function.Bijective (fun x ↦ L (x, y)))

/-- A family of Latin squares is mutually orthogonal when each pair of distinct squares
enumerates the ordered symbol pairs bijectively. -/
def IsMutuallyOrthogonal {I S : Type*} (L : I → S × S → S) : Prop :=
  (∀ i, IsLatinSquare (L i)) ∧
    (∀ i j, i ≠ j → Function.Bijective (fun p ↦ (L i p, L j p)))

/-- The strength-two, index-one condition on an array. Whenever two distinct columns
are selected, their ordered pairs enumerate the symbol pairs bijectively. -/
def IsOrthogonalArray {R C S : Type*} (A : R → C → S) : Prop :=
  ∀ i j, i ≠ j → Function.Bijective (fun r ↦ (A r i, A r j))

/-- Use `false` and `true` as the row and column addresses, then append each square's symbol. -/
def array_of_squares {I S : Type*} (L : I → S × S → S) :
    S × S → Sum Bool I → S := fun p column ↦
  match column with
  | .inl false => p.1
  | .inl true => p.2
  | .inr i => L i p

private theorem bijective_with_first_iff {X Y Z : Type*} (f : X × Y → Z) :
    Function.Bijective (fun p ↦ (p.1, f p)) ↔
      ∀ x, Function.Bijective (fun y ↦ f (x, y)) := by
  constructor
  · intro h x
    constructor
    · intro y y' heq
      have hp : (x, y) = (x, y') := h.1 (Prod.ext rfl heq)
      exact congrArg Prod.snd hp
    · intro z
      obtain ⟨⟨x', y⟩, hp⟩ := h.2 (x, z)
      have hx : x' = x := congrArg Prod.fst hp
      subst x'
      exact ⟨y, congrArg Prod.snd hp⟩
  · intro h
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ hp
      have hx : x = x' := congrArg Prod.fst hp
      subst x'
      have hy : y = y' := (h x).1 (congrArg Prod.snd hp)
      exact Prod.ext rfl hy
    · rintro ⟨x, z⟩
      obtain ⟨y, hp⟩ := (h x).2 z
      exact ⟨(x, y), Prod.ext rfl hp⟩

/-- The array with its first two columns equal to the cell addresses is orthogonal
exactly when its symbol columns are a mutually orthogonal family of Latin squares. -/
theorem array_of_squares_is_orthogonal_iff {I S : Type*} (L : I → S × S → S) :
    IsOrthogonalArray (array_of_squares L) ↔ IsMutuallyOrthogonal L := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      constructor
      · exact (bijective_with_first_iff (L i)).mp (h (.inl false) (.inr i) (by simp))
      · apply (bijective_with_first_iff (fun p ↦ L i p.swap)).mp
        exact (h (.inl true) (.inr i) (by simp)).comp (Equiv.prodComm S S).bijective
    · intro i j hij
      exact h (.inr i) (.inr j) (by simpa using hij)
  · intro h left right hne
    rcases left with a | i <;> rcases right with b | j
    · cases a <;> cases b
      · exact (hne rfl).elim
      · exact Function.bijective_id
      · exact (Equiv.prodComm S S).bijective
      · exact (hne rfl).elim
    · cases a
      · exact (bijective_with_first_iff (L j)).mpr (h.1 j).1
      · have hp := (bijective_with_first_iff (fun p ↦ L j p.swap)).mpr (h.1 j).2
        exact hp.comp (Equiv.prodComm S S).bijective
    · cases b
      · exact (Equiv.prodComm S S).bijective.comp
          ((bijective_with_first_iff (L i)).mpr (h.1 i).1)
      · have hp := (bijective_with_first_iff (fun p ↦ L i p.swap)).mpr (h.1 i).2
        exact (Equiv.prodComm S S).bijective.comp (hp.comp (Equiv.prodComm S S).bijective)
    · exact h.2 i j (fun hij ↦ hne (congrArg Sum.inr hij))

/-- Relabeling rows by a bijection preserves the array condition in both directions. -/
theorem orthogonal_array_reindex_rows_iff {R R' C S : Type*} (A : R → C → S) (e : R' ≃ R) :
    IsOrthogonalArray (fun r ↦ A (e r)) ↔ IsOrthogonalArray A := by
  constructor
  · intro h i j hij
    have heq : (fun r : R' ↦ (A (e r) i, A (e r) j)) ∘ e.symm =
        (fun r : R ↦ (A r i, A r j)) := by
      funext r
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [← heq]
    exact (h i j hij).comp e.symm.bijective
  · intro h i j hij
    exact (h i j hij).comp e.bijective

/-- The two address columns induce a bijection between the original rows and the cells. -/
noncomputable def address_equiv {R I S : Type*} (A : R → Sum Bool I → S)
    (hA : IsOrthogonalArray A) : R ≃ S × S :=
  Equiv.ofBijective (fun r ↦ (A r (.inl false), A r (.inl true)))
    (hA (.inl false) (.inl true) (by simp))

/-- Read the symbol columns after indexing the rows by their two addresses. -/
noncomputable def squares_of_array {R I S : Type*} (A : R → Sum Bool I → S)
    (hA : IsOrthogonalArray A) : I → S × S → S :=
  fun i p ↦ A ((address_equiv A hA).symm p) (.inr i)

/-- Rebuilding the array from the extracted squares keeps every entry, after the
original rows are reindexed by their addresses. -/
theorem array_of_squares_of_array {R I S : Type*} (A : R → Sum Bool I → S)
    (hA : IsOrthogonalArray A) (p : S × S) (column : Sum Bool I) :
    array_of_squares (squares_of_array A hA) p column =
      A ((address_equiv A hA).symm p) column := by
  have hp := (address_equiv A hA).apply_symm_apply p
  rcases column with b | i
  · cases b
    · exact (congrArg Prod.fst hp).symm
    · exact (congrArg Prod.snd hp).symm
  · rfl

/-- Extracting the symbol columns of an orthogonal array yields mutually orthogonal Latin squares. -/
theorem squares_of_array_are_mutually_orthogonal {R I S : Type*} (A : R → Sum Bool I → S)
    (hA : IsOrthogonalArray A) : IsMutuallyOrthogonal (squares_of_array A hA) := by
  apply (array_of_squares_is_orthogonal_iff _).mp
  intro i j hij
  simpa only [array_of_squares_of_array] using
    ((orthogonal_array_reindex_rows_iff A (address_equiv A hA).symm).mpr hA) i j hij

/-- Extracting the squares from their own array recovers the original family. -/
theorem squares_of_array_of_squares {I S : Type*} (L : I → S × S → S)
    (hL : IsMutuallyOrthogonal L) :
    squares_of_array (array_of_squares L) ((array_of_squares_is_orthogonal_iff L).mpr hL) = L := by
  let hA := (array_of_squares_is_orthogonal_iff L).mpr hL
  funext i p
  exact congrArg (L i) ((address_equiv (array_of_squares L) hA).apply_symm_apply p)

/-- With at least two symbols and two columns, an orthogonal array with `n` symbols
has at most `n + 1` columns. At that bound each distinct pair of rows agrees at
exactly one column. -/
theorem orthogonal_array_column_bound {R C S : Type*} [Fintype R] [Fintype C] [Fintype S]
    (A : R → C → S) (hA : IsOrthogonalArray A)
    (hC : 2 ≤ Fintype.card C) (hS : 2 ≤ Fintype.card S) :
    Fintype.card C ≤ Fintype.card S + 1 ∧
      (Fintype.card C = Fintype.card S + 1 →
        ∀ r r₀ : R, r ≠ r₀ → ∃! c, A r c = A r₀ c) := by
  classical
  let n := Fintype.card S
  have hn : 2 ≤ n := hS
  have hCpos : 1 < Fintype.card C := by omega
  obtain ⟨c, d, hcd⟩ := (Fintype.one_lt_card_iff_nontrivial.mp hCpos).exists_pair_ne
  have hsize : Fintype.card R = n * n := by
    simpa only [Fintype.card_prod] using Fintype.card_of_bijective (hA c d hcd)
  have hrows : Nonempty R := Fintype.card_pos_iff.mp (by
    rw [hsize]
    exact Nat.mul_pos (by omega) (by omega))
  have harea : Fintype.card R - 1 = (n + 1) * (n - 1) := by
    have hpred : n - 1 + 1 = n := by omega
    have hmul : n * (n - 1) + n = n * n := by
      calc
        n * (n - 1) + n = n * (n - 1 + 1) := by simp only [Nat.mul_add, Nat.mul_one]
        _ = n * n := by rw [hpred]
    rw [hsize, Nat.add_mul, Nat.one_mul]
    omega
  have at_row (r₀ : R) : Fintype.card C ≤ n + 1 ∧
      (Fintype.card C = n + 1 → ∀ r : R, r ≠ r₀ → ∃! c, A r c = A r₀ c) := by
    let Matches (c : C) := {r : R // r ≠ r₀ ∧ A r c = A r₀ c}
    have hcount (c : C) : Fintype.card (Matches c) = n - 1 := by
      obtain ⟨d, hdc⟩ := Fintype.exists_ne_of_one_lt_card hCpos c
      have hpair := hA c d hdc.symm
      let values : Matches c → {s : S // s ≠ A r₀ d} :=
        fun r ↦ ⟨A r.val d, fun hd ↦ r.property.1 (hpair.1 (Prod.ext r.property.2 hd))⟩
      have hvalues : Function.Bijective values := by
        constructor
        · intro v w h
          apply Subtype.ext
          exact hpair.1 (Prod.ext (v.property.2.trans w.property.2.symm)
            (congrArg Subtype.val h))
        · intro s
          obtain ⟨r, h⟩ := hpair.2 (A r₀ c, s.val)
          have hfirst : A r c = A r₀ c := congrArg Prod.fst h
          have hsecond : A r d = s.val := congrArg Prod.snd h
          have hne : r ≠ r₀ := by
            rintro rfl
            exact s.property hsecond.symm
          exact ⟨⟨r, hne, hfirst⟩, Subtype.ext hsecond⟩
      calc
        Fintype.card (Matches c) = Fintype.card {s : S // s ≠ A r₀ d} :=
          Fintype.card_of_bijective hvalues
        _ = n - 1 := by
          rw [Fintype.card_subtype_compl (fun s : S ↦ s = A r₀ d), Fintype.card_subtype_eq]
    let forget_column : (Σ c, Matches c) → {r : R // r ≠ r₀} :=
      fun p ↦ ⟨p.2.val, p.2.property.1⟩
    have hforget : Function.Injective forget_column := by
      rintro ⟨i, v⟩ ⟨j, w⟩ h
      have hrow : v.val = w.val := congrArg Subtype.val h
      have hcolumn : i = j := by
        by_contra hij
        have hj : A v.val j = A r₀ j := hrow ▸ w.property.2
        exact v.property.1 ((hA i j hij).1 (Prod.ext v.property.2 hj))
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hrow)
    have hdom : Fintype.card (Σ c, Matches c) = Fintype.card C * (n - 1) := by
      simp only [Fintype.card_sigma, hcount, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    have hcod : Fintype.card {r : R // r ≠ r₀} = (n + 1) * (n - 1) := by
      rw [Fintype.card_subtype_compl (fun r : R ↦ r = r₀), Fintype.card_subtype_eq, harea]
    constructor
    · have h := Fintype.card_le_of_injective forget_column hforget
      rw [hdom, hcod] at h
      exact Nat.le_of_mul_le_mul_right h (by omega)
    · intro heq r hr
      have honto := ((Fintype.bijective_iff_injective_and_card forget_column).mpr
        ⟨hforget, by rw [hdom, hcod, heq]⟩).2
      obtain ⟨p, hp⟩ := honto ⟨r, hr⟩
      have hrow : p.2.val = r := congrArg Subtype.val hp
      have hmatch : A r p.1 = A r₀ p.1 := hrow ▸ p.2.property.2
      refine ⟨p.1, hmatch, ?_⟩
      intro d hd
      let q : Σ c, Matches c := ⟨d, ⟨r, hr, hd⟩⟩
      have hq : forget_column q = ⟨r, hr⟩ := rfl
      exact congrArg Sigma.fst (hforget (hq.trans hp.symm))
  constructor
  · obtain ⟨r₀⟩ := hrows
    exact (at_row r₀).1
  · intro heq r r₀ hr
    exact (at_row r₀).2 heq r hr

/-- At order `n ≥ 2` there are at most `n - 1` mutually orthogonal Latin squares. -/
theorem mutually_orthogonal_card_le {I S : Type*} [Fintype I] [Fintype S]
    (L : I → S × S → S) (hL : IsMutuallyOrthogonal L) (hS : 2 ≤ Fintype.card S) :
    Fintype.card I ≤ Fintype.card S - 1 := by
  have hC : 2 ≤ Fintype.card (Sum Bool I) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hbound := (orthogonal_array_column_bound (array_of_squares L)
    ((array_of_squares_is_orthogonal_iff L).mpr hL) hC hS).1
  rw [Fintype.card_sum, Fintype.card_bool] at hbound
  omega

end MathLibrary.Combinatorics.LatinSquares
