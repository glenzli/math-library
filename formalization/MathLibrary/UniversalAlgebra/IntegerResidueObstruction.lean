import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace MathLibrary.UniversalAlgebra.IntegerResidueObstruction

open scoped BigOperators

/-- Math Workspace anchor: h-e802604fd6f91805 evenPartial. -/
def evenPartial (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, (2 : ℤ) ^ (2*j)

/-- Math Workspace anchor: h-e802604fd6f91805 residue. -/
def residue (n : ℕ) : ℤ :=
  evenPartial ((n+1)/2)

/-- Math Workspace anchor: h-e802604fd6f91805 residue_original_index. -/
theorem residue_original_index (n : ℕ) :
    residue n = ∑ j ∈ (Finset.range n).filter (fun j => 2*j < n), (2 : ℤ) ^ (2*j) := by
  have hs : (Finset.range n).filter (fun j => 2*j < n) = Finset.range ((n+1)/2) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hs]
  rfl

/-- Math Workspace anchor: h-e802604fd6f91805 even_partial_succ. -/
theorem even_partial_succ (m : ℕ) :
    evenPartial (m+1) = evenPartial m + (2 : ℤ) ^ (2*m) := by
  unfold evenPartial
  rw [Finset.sum_range_succ]

/-- Math Workspace anchor: h-e802604fd6f91805 partial_difference_dvd. -/
theorem partial_difference_dvd (n a b : ℕ) (hab : a ≤ b) (hna : n ≤ 2*a) :
    (2 : ℤ)^n ∣ evenPartial b - evenPartial a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [even_partial_succ]
    have he : evenPartial b + (2:ℤ)^(2*b) - evenPartial a =
        (evenPartial b - evenPartial a) + (2:ℤ)^(2*b) := by ring
    rw [he]
    exact dvd_add ih (pow_dvd_pow _ (by omega))

/-- Math Workspace anchor: h-e802604fd6f91805 residue_compatible. -/
theorem residue_compatible {n m : ℕ} (hnm : n ≤ m) :
    residue n ≡ residue m [ZMOD ((2:ℤ)^n)] := by
  apply Int.modEq_of_dvd
  unfold residue
  exact partial_difference_dvd n _ _ (by omega) (by omega)

/-- Math Workspace anchor: h-e802604fd6f91805 quotientResidue. -/
def quotientResidue (n : ℕ) : ZMod (2^n) :=
  (residue n : ZMod (2^n))

/-- Math Workspace anchor: h-e802604fd6f91805 later_representative_matches. -/
theorem later_representative_matches {n m : ℕ} (hnm : n ≤ m) :
    (residue m : ZMod (2^n)) = quotientResidue n := by
  unfold quotientResidue
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  simpa only [Int.natCast_pow] using (residue_compatible hnm).symm

/-- Math Workspace anchor: h-e802604fd6f91805 finite_residue_family_has_representative. -/
theorem finite_residue_family_has_representative (D : Finset ℕ) :
    ∃ a : ℤ, ∀ n ∈ D, (a : ZMod (2^n)) = quotientResidue n := by
  let m := D.sup id
  refine ⟨residue m,?_⟩
  intro n hn
  have h : n ≤ m := Finset.le_sup (f:=id) hn
  exact later_representative_matches h

/-- Math Workspace anchor: h-e802604fd6f91805 even_residue_partial. -/
theorem even_residue_partial (m : ℕ) : residue (2*m) = evenPartial m := by
  unfold residue
  congr 1
  omega

/-- Math Workspace anchor: h-e802604fd6f91805 three_even_partial_add_one. -/
theorem three_even_partial_add_one (m : ℕ) :
    3 * evenPartial m + 1 = (4:ℤ)^m := by
  induction m with
  | zero => simp [evenPartial]
  | succ m ih =>
    rw [even_partial_succ,show (2:ℤ)^(2*m) = (4:ℤ)^m by rw [pow_mul]; norm_num]
    calc
      3 * (evenPartial m + (4:ℤ)^m) + 1 =
          (3 * evenPartial m + 1) + 3 * (4:ℤ)^m := by ring
      _ = (4:ℤ)^(m+1) := by rw [ih,pow_succ]; ring

/-- Math Workspace anchor: h-e802604fd6f91805 three_even_residue_add_one. -/
theorem three_even_residue_add_one (m : ℕ) :
    3 * residue (2*m) + 1 = (4:ℤ)^m := by
  rw [even_residue_partial,three_even_partial_add_one]

/-- Math Workspace anchor: h-e802604fd6f91805 even_residue_geometric_formula. -/
theorem even_residue_geometric_formula (m : ℕ) :
    residue (2*m) = ((4:ℤ)^m-1)/3 := by
  have h := three_even_residue_add_one m
  omega

/-- Math Workspace anchor: h-e802604fd6f91805 realizer_for_even_gives_dvd. -/
theorem realizer_for_even_gives_dvd (a : ℤ) (m : ℕ)
    (h : (a : ZMod (2^(2*m))) = quotientResidue (2*m)) :
    (4:ℤ)^m ∣ 3*a+1 := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a (residue (2*m)) (2^(2*m))).mp h
  have hn : (↑((2:ℕ)^(2*m)) : ℤ) = (4:ℤ)^m := by
    push_cast
    rw [pow_mul]
    norm_num
  rw [hn] at hd
  have hm : (4:ℤ)^m ∣ 3 * (residue (2*m)-a) := dvd_mul_of_dvd_right hd 3
  have he : 3 * a + 1 = (4:ℤ)^m - 3 * (residue (2*m)-a) := by
    rw [← three_even_residue_add_one m]
    ring
  rw [he]
  exact dvd_sub (dvd_refl _) hm

/-- Math Workspace anchor: h-e802604fd6f91805 no_integer_divisible_by_all_four_powers. -/
theorem no_integer_divisible_by_all_four_powers {a : ℤ}
    (h : ∀ m : ℕ, 0 < m → (4:ℤ)^m ∣ a) : a = 0 := by
  by_contra ha
  let m := a.natAbs + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hd : (4:ℕ)^m ∣ a.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.2
    simpa only [Int.natCast_pow] using h m hm
  have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hle := Nat.le_of_dvd hpos hd
  have hlt : m < (4:ℕ)^m := Nat.lt_pow_self (by decide : 1 < 4)
  have hlt' : a.natAbs < (4:ℕ)^m := (Nat.lt_succ_self a.natAbs).trans hlt
  exact (Nat.not_lt_of_ge hle) hlt'

/-- Math Workspace anchor: h-e802604fd6f91805 infinite_residue_family_no_integer. -/
theorem infinite_residue_family_no_integer :
    ¬ ∃ a : ℤ, ∀ n : ℕ, 0 < n → (a : ZMod (2^n)) = quotientResidue n := by
  rintro ⟨a,h⟩
  have hd : ∀ m : ℕ, 0 < m → (4:ℤ)^m ∣ 3*a+1 := by
    intro m hm
    exact realizer_for_even_gives_dvd a m (h (2*m) (by omega))
  have he := no_integer_divisible_by_all_four_powers hd
  omega

/-- Math Workspace anchor: h-e802604fd6f91805 finite_but_not_infinite_congruence_gluing. -/
theorem finite_but_not_infinite_congruence_gluing :
    (∀ D : Finset ℕ, ∃ a : ℤ, ∀ n ∈ D, (a : ZMod (2^n)) = quotientResidue n) ∧
    ¬ ∃ a : ℤ, ∀ n : ℕ, 0 < n → (a : ZMod (2^n)) = quotientResidue n :=
  ⟨finite_residue_family_has_representative,infinite_residue_family_no_integer⟩

end MathLibrary.UniversalAlgebra.IntegerResidueObstruction
