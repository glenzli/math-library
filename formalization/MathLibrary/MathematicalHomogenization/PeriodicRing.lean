import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite periodic cell corrector

The indices of both nodes and oriented edges are cyclic. Taking the size as
`n + 1` includes the one-edge ring, with no positivity condition on an index.
-/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalHomogenization

noncomputable section

variable {n : ℕ}

/-- The potential drop on the oriented edge from `i` to the next node. -/
def ringDrop (ξ : ℝ) (φ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ξ + φ i - φ (finRotate (n + 1) i)

/-- Ohm's law on the oriented edges of the cell. -/
def ringCurrent (a : Fin (n + 1) → ℝ) (ξ : ℝ) (φ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  a i * ringDrop ξ φ i

/-- The cell dissipation normalized by the number of edges. -/
def ringEnergy (a : Fin (n + 1) → ℝ) (ξ : ℝ) (φ : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, a i * ringDrop ξ φ i ^ 2) / (n + 1 : ℝ)

/-- The reciprocal of the mean resistance of the cell. -/
def ringHarmonic (a : Fin (n + 1) → ℝ) : ℝ :=
  ((∑ i, (a i)⁻¹) / (n + 1 : ℝ))⁻¹

/-- A zero-mean periodic array minimizing the cell dissipation. -/
def IsRingCorrector (a : Fin (n + 1) → ℝ) (ξ : ℝ) (φ : Fin (n + 1) → ℝ) : Prop :=
  (∑ i, φ i) = 0 ∧
    ∀ ψ : Fin (n + 1) → ℝ, (∑ i, ψ i) = 0 → ringEnergy a ξ φ ≤ ringEnergy a ξ ψ

/-- Over a full cycle, the telescoping correction leaves the imposed total drop. -/
theorem sum_ringDrop (ξ : ℝ) (φ : Fin (n + 1) → ℝ) :
    ∑ i, ringDrop ξ φ i = (n + 1 : ℝ) * ξ := by
  simp only [ringDrop, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [Equiv.sum_comp (finRotate (n + 1)) φ]
  ring

private theorem constant_of_rotate {f : Fin (n + 1) → ℝ}
    (h : ∀ i, f (finRotate (n + 1) i) = f i) (i : Fin (n + 1)) : f i = f 0 := by
  have hiterate (k : ℕ) : ∀ j, f ((finRotate (n + 1))^[k] j) = f j := by
    induction k with
    | zero => intro j; rfl
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply', h, ih]
  calc
    f i = f (finCycle i 0) := by simp
    _ = f 0 := by rw [finCycle_eq_finRotate_iterate]; exact hiterate i.val 0

/-- The edge drops uniquely determine a zero-mean potential correction. -/
theorem eq_of_ringDrop_eq (ξ : ℝ) {φ ψ : Fin (n + 1) → ℝ}
    (hφ : (∑ i, φ i) = 0) (hψ : (∑ i, ψ i) = 0)
    (h : ∀ i, ringDrop ξ φ i = ringDrop ξ ψ i) : φ = ψ := by
  let offset := fun i => φ i - ψ i
  have hrotate (i : Fin (n + 1)) : offset (finRotate (n + 1) i) = offset i := by
    have hi := h i
    unfold ringDrop at hi
    dsimp [offset]
    linarith
  have hconst := constant_of_rotate hrotate
  have hsum : ∑ i, offset i = 0 := by
    simp [offset, Finset.sum_sub_distrib, hφ, hψ]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hzero := (mul_eq_zero.mp hsum).resolve_left hn
  funext i
  exact sub_eq_zero.mp ((hconst i).trans hzero)

/-- Every array with the prescribed total edge drop has a zero-mean potential correction. -/
theorem exists_ringDrop (ξ : ℝ) (d : Fin (n + 1) → ℝ)
    (hd : ∑ i, d i = (n + 1 : ℝ) * ξ) :
    ∃ φ : Fin (n + 1) → ℝ, (∑ i, φ i) = 0 ∧ ∀ i, ringDrop ξ φ i = d i := by
  let step : ℕ → ℝ := fun j => if hj : j < n + 1 then ξ - d ⟨j, hj⟩ else 0
  let primitive : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, step j
  have htotal : primitive (n + 1) = 0 := by
    unfold primitive
    rw [Finset.sum_range]
    simp [step, Finset.sum_sub_distrib, nsmul_eq_mul, hd]
  have hprefix (i : Fin (n + 1)) :
      primitive (finRotate (n + 1) i).val = primitive i.val + (ξ - d i) := by
    by_cases hi : i = Fin.last n
    · have hs : primitive (n + 1) = primitive n + (ξ - d (Fin.last n)) := by
        unfold primitive
        rw [Finset.sum_range_succ]
        simp [step, Fin.last]
      simpa [hi, finRotate_last, primitive] using htotal.symm.trans hs
    · rw [coe_finRotate_of_ne_last hi]
      unfold primitive
      rw [Finset.sum_range_succ]
      simp [step, i.isLt]
  let mean := (∑ i : Fin (n + 1), primitive i.val) / (n + 1 : ℝ)
  refine ⟨fun i => primitive i.val - mean, ?_, ?_⟩
  · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mean]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hn, sub_self]
  · intro i
    simp only [ringDrop, hprefix]
    ring

private theorem ring_energy_gap {a : Fin (n + 1) → ℝ} {ξ J : ℝ}
    {φ : Fin (n + 1) → ℝ} (hJ : ∀ i, ringCurrent a ξ φ i = J)
    (ψ : Fin (n + 1) → ℝ) :
    ringEnergy a ξ ψ - ringEnergy a ξ φ =
      (∑ i, a i * (ringDrop ξ ψ i - ringDrop ξ φ i) ^ 2) / (n + 1 : ℝ) := by
  have hsum : ∑ i, (ringDrop ξ ψ i - ringDrop ξ φ i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_ringDrop, sum_ringDrop, sub_self]
  have hexpand (i : Fin (n + 1)) :
      a i * ringDrop ξ ψ i ^ 2 - a i * ringDrop ξ φ i ^ 2 =
        a i * (ringDrop ξ ψ i - ringDrop ξ φ i) ^ 2 +
          2 * J * (ringDrop ξ ψ i - ringDrop ξ φ i) := by
    rw [← hJ i, ringCurrent]
    ring
  unfold ringEnergy
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]

/-- Constant current is sufficient for a minimum with nonnegative conductances. -/
theorem min_of_constant_current {a : Fin (n + 1) → ℝ} {ξ J : ℝ}
    {φ : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hφ : ∑ i, φ i = 0)
    (hJ : ∀ i, ringCurrent a ξ φ i = J) : IsRingCorrector a ξ φ := by
  refine ⟨hφ, fun ψ _ => sub_nonneg.mp ?_⟩
  rw [ring_energy_gap hJ]
  exact div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))) (by positivity)

/-- Proposition 3.2. The ring minimizer is unique, is characterized by node
conservation, and has current and energy determined by the harmonic mean.
Math Workspace anchor: h-73207d767c13b10e -/
theorem periodic_ring_corrector (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) (ξ : ℝ) :
    (∃! φ, IsRingCorrector a ξ φ) ∧
    (∀ φ : Fin (n + 1) → ℝ, (∑ i, φ i) = 0 →
      (IsRingCorrector a ξ φ ↔
        ∀ i, ringCurrent a ξ φ ((finRotate (n + 1)).symm i) = ringCurrent a ξ φ i)) ∧
    (∀ φ, IsRingCorrector a ξ φ →
      (∀ i, ringCurrent a ξ φ i = ringHarmonic a * ξ) ∧
      ringEnergy a ξ φ = ringHarmonic a * ξ ^ 2) := by
  let R := ∑ i, (a i)⁻¹
  have hR : 0 < R := Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  let J := ringHarmonic a * ξ
  have hJR : J * R = (n + 1 : ℝ) * ξ := by
    change (R / (n + 1 : ℝ))⁻¹ * ξ * R = _
    rw [inv_div, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hR)]
  let d := fun i => J / a i
  have hd : ∑ i, d i = (n + 1 : ℝ) * ξ := by
    simp only [d, div_eq_mul_inv, ← Finset.mul_sum]
    exact hJR
  obtain ⟨φ, hφ, hdrop⟩ := exists_ringDrop ξ d hd
  have hJ (i : Fin (n + 1)) : ringCurrent a ξ φ i = J := by
    rw [ringCurrent, hdrop]
    exact mul_div_cancel₀ J (ne_of_gt (ha i))
  have hmin := min_of_constant_current (fun i => (ha i).le) hφ hJ
  have hunique (ψ : Fin (n + 1) → ℝ) (hψ : IsRingCorrector a ξ ψ) : ψ = φ := by
    have heq := le_antisymm (hψ.2 φ hφ) (hmin.2 ψ hψ.1)
    have hsum : ∑ i, a i * (ringDrop ξ ψ i - ringDrop ξ φ i) ^ 2 = 0 := by
      have he := ring_energy_gap hJ ψ
      rw [heq, sub_self] at he
      exact (div_eq_zero_iff.mp he.symm).resolve_right hn
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => mul_nonneg (ha i).le (sq_nonneg _))).mp hsum
    apply eq_of_ringDrop_eq ξ hψ.1 hφ
    intro i
    have hz := hterms i (Finset.mem_univ i)
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (ha i))))
  refine ⟨⟨φ, hmin, hunique⟩, ?_, ?_⟩
  · intro ψ hψ
    constructor
    · intro h i
      rw [hunique ψ h, hJ, hJ]
    · intro h
      have hrotate (i : Fin (n + 1)) :
          ringCurrent a ξ ψ (finRotate (n + 1) i) = ringCurrent a ξ ψ i := by
        simpa only [Equiv.symm_apply_apply] using (h (finRotate (n + 1) i)).symm
      exact min_of_constant_current (fun i => (ha i).le) hψ (constant_of_rotate hrotate)
  · intro ψ hψ
    rw [hunique ψ hψ]
    refine ⟨hJ, ?_⟩
    have hpower (i : Fin (n + 1)) :
        a i * ringDrop ξ φ i ^ 2 = J * ringDrop ξ φ i := by
      rw [← hJ i, ringCurrent, pow_two, mul_assoc]
    rw [ringEnergy]
    simp_rw [hpower]
    rw [← Finset.mul_sum, sum_ringDrop]
    dsimp [J]
    field_simp

/-- Example 3.3. The exact zero-mean three-edge corrector and the nonconserving
uniform-drop trial.
Math Workspace anchor: h-e711709feaf2be8f -/
theorem three_edge_ring :
    let a : Fin 3 → ℝ := ![2, 3, 6]
    let phi : Fin 3 → ℝ := ![1 / 3, -1 / 6, -1 / 6]
    (∑ i, (a i)⁻¹) = 1 ∧
    IsRingCorrector a 1 phi ∧
    (∀ ψ, IsRingCorrector a 1 ψ → ψ = phi) ∧
    (fun i => ringCurrent a 1 phi i) = ![3, 3, 3] ∧
    (fun i => ringDrop 1 phi i) = ![3 / 2, 1, 1 / 2] ∧
    (fun i => ringCurrent a 1 0 i) = ![2, 3, 6] ∧
    ¬ IsRingCorrector a 1 0 := by
  let a : Fin 3 → ℝ := ![2, 3, 6]
  let φ : Fin 3 → ℝ := ![1 / 3, -1 / 6, -1 / 6]
  change (∑ i, (a i)⁻¹) = 1 ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have ha (i : Fin 3) : 0 < a i := by fin_cases i <;> norm_num [a]
  have hφ : ∑ i, φ i = 0 := by norm_num [φ, Fin.sum_univ_succ]
  have hdrop : (fun i => ringDrop 1 φ i) = ![3 / 2, 1, 1 / 2] := by
    funext i
    fin_cases i <;> norm_num [ringDrop, φ, finRotate_succ_apply, Fin.add_def]
  have hcurrent : (fun i => ringCurrent a 1 φ i) = ![3, 3, 3] := by
    funext i
    have hi := congrFun hdrop i
    change ringDrop 1 φ i = _ at hi
    rw [ringCurrent, hi]
    fin_cases i <;> norm_num [a]
  have hmin : IsRingCorrector a 1 φ :=
    min_of_constant_current (fun i => (ha i).le) hφ (by
      intro i
      have hi := congrFun hcurrent i
      fin_cases i <;> simpa using hi)
  obtain ⟨⟨u, _, hu'⟩, _, _⟩ := periodic_ring_corrector a ha 1
  have hunique (ψ : Fin 3 → ℝ) (hψ : IsRingCorrector a 1 ψ) : ψ = φ :=
    (hu' ψ hψ).trans (hu' φ hmin).symm
  have htrial : (fun i => ringCurrent a 1 0 i) = ![2, 3, 6] := by
    funext i
    fin_cases i <;> norm_num [a, ringCurrent, ringDrop]
  refine ⟨by norm_num [a, Fin.sum_univ_succ], hmin, hunique, hcurrent, hdrop, htrial, ?_⟩
  intro h
  have hz := congrFun (hunique _ h) 0
  norm_num [φ] at hz


/-- Exercise 3.1. A negative imposed drop reverses the constant current
while preserving the minimum-energy coefficient.
Math Workspace anchor: h-c52b9103ff1c88d2 -/
theorem reversed_four_edge_ring :
    let a : Fin 4 → ℝ := ![1, 2, 2, 4]
    let φ : Fin 4 → ℝ := ![-1 / 2, 5 / 18, 1 / 6, 1 / 18]
    (∑ i, (a i)⁻¹) = 9 / 4 ∧ ringHarmonic a = 16 / 9 ∧
    IsRingCorrector a (-1) φ ∧
    (∀ ψ, IsRingCorrector a (-1) ψ → ψ = φ) ∧
    (∀ i, ringCurrent a (-1) φ i = -16 / 9) ∧
    (fun i => ringDrop (-1) φ i) = ![-16 / 9, -8 / 9, -8 / 9, -4 / 9] ∧
    (∑ i, ringDrop (-1) φ i) = -4 ∧ ringEnergy a (-1) φ = 16 / 9 := by
  let a : Fin 4 → ℝ := ![1, 2, 2, 4]
  let φ : Fin 4 → ℝ := ![-1 / 2, 5 / 18, 1 / 6, 1 / 18]
  change (∑ i, (a i)⁻¹) = 9 / 4 ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have ha (i : Fin 4) : 0 < a i := by fin_cases i <;> norm_num [a]
  have hφ : ∑ i, φ i = 0 := by norm_num [φ, Fin.sum_univ_succ]
  have hdrop : (fun i => ringDrop (-1) φ i) = ![-16 / 9, -8 / 9, -8 / 9, -4 / 9] := by
    funext i
    fin_cases i <;> norm_num [ringDrop, φ, finRotate_succ_apply, Fin.add_def]
  have hcurrent (i : Fin 4) : ringCurrent a (-1) φ i = -16 / 9 := by
    have hi := congrFun hdrop i
    change ringDrop (-1) φ i = _ at hi
    rw [ringCurrent, hi]
    fin_cases i <;> norm_num [a]
  have hmin := min_of_constant_current (fun i => (ha i).le) hφ hcurrent
  obtain ⟨⟨u, _, hu⟩, _, hvalue⟩ := periodic_ring_corrector a ha (-1)
  have hH : ringHarmonic a = 16 / 9 := by norm_num [ringHarmonic, a, Fin.sum_univ_succ]
  refine ⟨by norm_num [a, Fin.sum_univ_succ], hH, hmin,
    fun ψ hψ => (hu ψ hψ).trans (hu φ hmin).symm, hcurrent, hdrop, ?_, ?_⟩
  · rw [sum_ringDrop]
    norm_num
  · rw [(hvalue φ hmin).2, hH]
    norm_num

/-- Counterexample 3.4. Two open edges admit distinct zero-mean correctors
with the same, identically zero, current.
Math Workspace anchor: h-3044c088ff448a1b -/
theorem ring_with_open_edges :
    let a : Fin 3 → ℝ := ![1, 0, 0]
    ∃ φ : ℝ → Fin 3 → ℝ, Function.Injective φ ∧
      ∀ t, IsRingCorrector a 1 (φ t) ∧
        (fun i => ringDrop 1 (φ t) i) = ![0, t, 3 - t] ∧
        (∀ i, ringCurrent a 1 (φ t) i = 0) ∧ ringEnergy a 1 (φ t) = 0 := by
  let a : Fin 3 → ℝ := ![1, 0, 0]
  let φ (t : ℝ) : Fin 3 → ℝ := ![(t - 3) / 3, t / 3, (3 - 2 * t) / 3]
  have hmean (t : ℝ) : ∑ i, φ t i = 0 := by
    simp [φ, Fin.sum_univ_succ]
    ring
  have hdrop (t : ℝ) : (fun i => ringDrop 1 (φ t) i) = ![0, t, 3 - t] := by
    funext i
    fin_cases i <;> norm_num [ringDrop, φ, finRotate_succ_apply, Fin.add_def] <;> ring
  have hJ (t : ℝ) (i : Fin 3) : ringCurrent a 1 (φ t) i = 0 := by
    have hi := congrFun (hdrop t) i
    change ringDrop 1 (φ t) i = _ at hi
    rw [ringCurrent, hi]
    fin_cases i <;> norm_num [a]
  have ha (i : Fin 3) : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  refine ⟨φ, ?_, fun t => ⟨min_of_constant_current ha (hmean t) (hJ t), hdrop t, hJ t, ?_⟩⟩
  · intro s t h
    have he := congrFun h (1 : Fin 3)
    change s / 3 = t / 3 at he
    linarith
  · have hi (i : Fin 3) : ringDrop 1 (φ t) i = ![0, t, 3 - t] i := congrFun (hdrop t) i
    unfold ringEnergy
    simp_rw [hi]
    norm_num [a, Fin.sum_univ_succ]

end

end MathLibrary.MathematicalHomogenization
