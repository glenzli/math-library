import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform end effects for a finite window in a periodic resistance chain -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- The resistance of a window of consecutive unit edges starting at `p`. -/
def discreteResistance (r : ℤ → ℝ) (p : ℤ) (length : ℕ) : ℝ :=
  ∑ i ∈ Finset.range length, r (p + (i : ℤ))

/-- Resistances add when an oriented chain is cut into two adjacent windows. -/
private theorem discreteResistance_add (r : ℤ → ℝ) (p : ℤ) (a b : ℕ) :
    discreteResistance r p (a + b) =
      discreteResistance r p a + discreteResistance r (p + (a : ℤ)) b := by
  simp [discreteResistance, Finset.sum_range_add, Nat.cast_add, add_assoc]

private theorem discreteResistance_period {r : ℤ → ℝ} {n : ℕ}
    (hperiod : Function.Periodic r (n : ℤ)) (p : ℤ) :
    discreteResistance r p n = discreteResistance r 0 n := by
  have hshift : Function.Periodic (fun s => discreteResistance r s n) (1 : ℤ) := by
    intro s
    have hleft : discreteResistance r s (1 + n) =
        r s + discreteResistance r (s + 1) n := by
      simpa [discreteResistance] using discreteResistance_add r s 1 n
    have hright : discreteResistance r s (n + 1) =
        discreteResistance r s n + r (s + n) := by
      simpa [discreteResistance] using discreteResistance_add r s n 1
    rw [Nat.add_comm 1 n] at hleft
    rw [hperiod s] at hright
    linarith
  simpa [zsmul_eq_mul] using (hshift.zsmul p) 0

private theorem discreteResistance_whole {r : ℤ → ℝ} {n : ℕ}
    (hperiod : Function.Periodic r (n : ℤ)) (p : ℤ) (q : ℕ) :
    discreteResistance r p (q * n) = (q : ℝ) * discreteResistance r 0 n := by
  induction q with
  | zero => simp [discreteResistance]
  | succ q ih =>
    rw [Nat.succ_mul, discreteResistance_add, ih,
      discreteResistance_period hperiod (p + ((q * n : ℕ) : ℤ))]
    push_cast
    ring

private theorem resistance_mean_bounds {r : ℤ → ℝ} {m M : ℝ}
    (hbounds : ∀ i : ℤ, m ≤ r i ∧ r i ≤ M) (p : ℤ) {k : ℕ} (hk : 0 < k) :
    m ≤ discreteResistance r p k / (k : ℝ) ∧ discreteResistance r p k / (k : ℝ) ≤ M := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(le_div_iff₀ hk').mpr ?_, (div_le_iff₀ hk').mpr ?_⟩
  · simpa [discreteResistance, nsmul_eq_mul, mul_comm m] using
      Finset.sum_le_sum (s := Finset.range k) (fun i _ => (hbounds (p + i)).1)
  · simpa [discreteResistance, nsmul_eq_mul, mul_comm M] using
      Finset.sum_le_sum (s := Finset.range k) (fun i _ => (hbounds (p + i)).2)

/-- Exercise 3.2. The truncated conductance is determined by common current
and total drop. The explicit error bound holds for every starting edge, and
it vanishes on a whole number of periods.
Math Workspace anchor: h-e228706d5fbc60e9 -/
theorem truncated_periodic_conductivity (n : ℕ) (hn : 0 < n) (r : ℤ → ℝ)
    (hperiod : Function.Periodic r (n : ℤ)) (m M : ℝ) (hm : 0 < m)
    (hbounds : ∀ i : ℤ, m ≤ r i ∧ r i ≤ M) (p : ℤ) (k : ℕ) (hk : 0 < k) :
    let ρ := discreteResistance r 0 n / (n : ℝ)
    let s := discreteResistance r p k / (k : ℝ)
    let H := ρ⁻¹
    let A := s⁻¹
    (∀ ξ J : ℝ, J * discreteResistance r p k = (k : ℝ) * ξ ↔ J = A * ξ) ∧
    A⁻¹ = s ∧
    |A - H| ≤ (((n - 1 : ℕ) : ℝ) * (M - m) / m ^ 2) / (k : ℝ) ∧
    (k % n = 0 → A = H) := by
  let ρ := discreteResistance r 0 n / (n : ℝ)
  let s := discreteResistance r p k / (k : ℝ)
  let q := k / n
  let t := k % n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hρm : m ≤ ρ := (resistance_mean_bounds hbounds 0 hn).1
  have hρM : ρ ≤ M := (resistance_mean_bounds hbounds 0 hn).2
  have hsm : m ≤ s := (resistance_mean_bounds hbounds p hk).1
  have hρ : 0 < ρ := hm.trans_le hρm
  have hs : 0 < s := hm.trans_le hsm
  have hkdecomp : k = q * n + t := by simpa [q, t, Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div k n).symm
  have hcast : (k : ℝ) = (q : ℝ) * n + t := by exact_mod_cast hkdecomp
  have hscale : discreteResistance r 0 n = (n : ℝ) * ρ := by
    change _ = (n : ℝ) * (discreteResistance r 0 n / (n : ℝ))
    rw [mul_div_cancel₀ _ hn'.ne']
  have hsplit : discreteResistance r p k =
      (q : ℝ) * discreteResistance r 0 n + discreteResistance r (p + ((q * n : ℕ) : ℤ)) t := by
    conv_lhs => rw [hkdecomp]
    rw [discreteResistance_add, discreteResistance_whole hperiod]
  have hremainder :
      discreteResistance r p k - (k : ℝ) * ρ =
        ∑ i ∈ Finset.range t, (r (p + ((q * n : ℕ) : ℤ) + (i : ℤ)) - ρ) := by
    rw [hsplit, hscale, hcast, Finset.sum_sub_distrib]
    simp [discreteResistance, nsmul_eq_mul]
    ring
  have hterm (i : ℕ) :
      |r (p + ((q * n : ℕ) : ℤ) + (i : ℤ)) - ρ| ≤ M - m := by
    have hi := hbounds (p + ((q * n : ℕ) : ℤ) + (i : ℤ))
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hremBound : |discreteResistance r p k - (k : ℝ) * ρ| ≤ (t : ℝ) * (M - m) := by
    rw [hremainder]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [nsmul_eq_mul, mul_sub] using Finset.sum_le_sum (s := Finset.range t) (fun i _ => hterm i)
  have hsDiff : s - ρ = (discreteResistance r p k - (k : ℝ) * ρ) / (k : ℝ) := by
    dsimp [s]
    field_simp [hk'.ne']
  have hresScale : discreteResistance r p k = (k : ℝ) * s := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hk'.ne']
  change (∀ ξ J : ℝ, J * discreteResistance r p k = (k : ℝ) * ξ ↔ J = s⁻¹ * ξ) ∧
    (s⁻¹)⁻¹ = s ∧ |s⁻¹ - ρ⁻¹| ≤ (((n - 1 : ℕ) : ℝ) * (M - m) / m ^ 2) / (k : ℝ) ∧
    (k % n = 0 → s⁻¹ = ρ⁻¹)
  refine ⟨?_, inv_inv s, ?_, ?_⟩
  · intro ξ J
    rw [hresScale, mul_left_comm J, mul_right_inj' hk'.ne']
    constructor
    · intro h
      calc
        J = (s⁻¹ * s) * J := by rw [inv_mul_cancel₀ hs.ne', one_mul]
        _ = s⁻¹ * (J * s) := by ring
        _ = _ := by rw [h]
    · rintro rfl
      rw [mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]
  · have ht : t ≤ n - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt k hn)
    have ht' : (t : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast ht
    have hMm : 0 ≤ M - m := sub_nonneg.mpr ((hbounds 0).1.trans (hbounds 0).2)
    have hprod : m ^ 2 ≤ s * ρ := by rw [pow_two]; exact mul_le_mul hsm hρm hm.le hs.le
    have hInv : s⁻¹ - ρ⁻¹ = (ρ - s) / (s * ρ) := by
      field_simp [hs.ne', hρ.ne']
    rw [hInv, abs_div, abs_of_pos (mul_pos hs hρ), abs_sub_comm, hsDiff, abs_div, abs_of_pos hk']
    calc
      _ = |discreteResistance r p k - (k : ℝ) * ρ| / (s * ρ) / (k : ℝ) := by ring
      _ ≤ ((t : ℝ) * (M - m)) / (s * ρ) / (k : ℝ) :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hremBound (mul_pos hs hρ).le) hk'.le
      _ ≤ ((t : ℝ) * (M - m)) / m ^ 2 / (k : ℝ) :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (mul_nonneg (by positivity) hMm) (sq_pos_of_pos hm) hprod) hk'.le
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hMm) (sq_nonneg m)) hk'.le
  · intro hmod
    have habs : |discreteResistance r p k - (k : ℝ) * ρ| ≤ 0 := by
      simpa [t, hmod] using hremBound
    have hzero := abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    have heq : s = ρ := (div_eq_iff hk'.ne').mpr (by
      simpa [mul_comm] using sub_eq_zero.mp hzero)
    rw [heq]

end

end MathLibrary.MathematicalHomogenization
