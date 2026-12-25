import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear systems and elimination

Elementary row operations act on a family of rows. The same action applies to
the coefficient matrix and to the right-hand side.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.LinearSystems

open Matrix

/-- The elementary row operations in 「初等行变换保持解集」.
Scalings use nonzero scalars. Swaps and row additions use distinct row indices. -/
inductive RowOperation (K ι : Type*) [Zero K] where
  | swap (i j : ι) (hij : i ≠ j)
  | scale (i : ι) (c : K) (hc : c ≠ 0)
  | add (i j : ι) (c : K) (hij : i ≠ j)

namespace RowOperation

variable {K ι V W : Type*} [Field K] [DecidableEq ι]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Apply an operation to a family of rows, or to the entries of a right-hand side. -/
def apply_rows (op : RowOperation K ι) (rows : ι → V) : ι → V :=
  match op with
  | .swap i j _ => rows ∘ Equiv.swap i j
  | .scale i c _ => Function.update rows i (c • rows i)
  | .add i j c _ => Function.update rows i (rows i + c • rows j)

/-- Swap again, scale by the reciprocal, or subtract the multiple of the other row. -/
def inverse : RowOperation K ι → RowOperation K ι
  | .swap i j hij => .swap i j hij
  | .scale i c hc => .scale i c⁻¹ (inv_ne_zero hc)
  | .add i j c hij => .add i j (-c) hij

theorem inverse_apply_rows (op : RowOperation K ι) (rows : ι → V) :
    op.inverse.apply_rows (op.apply_rows rows) = rows := by
  funext i
  cases op with
  | swap j k => simp [inverse, apply_rows, Function.comp_def]
  | scale j c hc =>
    by_cases hij : i = j
    · subst i
      simp [inverse, apply_rows, smul_smul, hc]
    · simp [inverse, apply_rows, Function.update_of_ne hij]
  | add j k c hjk =>
    by_cases hij : i = j
    · subst i
      simp [inverse, apply_rows, Function.update_of_ne hjk.symm, add_assoc]
    · simp [inverse, apply_rows, Function.update_of_ne hij]

theorem apply_rows_injective (op : RowOperation K ι) :
    Function.Injective (op.apply_rows : (ι → V) → ι → V) := by
  have h : Function.LeftInverse (op.inverse.apply_rows : (ι → V) → ι → V) op.apply_rows :=
    op.inverse_apply_rows
  exact h.injective

theorem apply_rows_map (op : RowOperation K ι) (f : V →ₗ[K] W) (rows : ι → V) :
    f ∘ op.apply_rows rows = op.apply_rows (f ∘ rows) := by
  funext i
  cases op with
  | swap => rfl
  | scale j =>
    by_cases hij : i = j
    · subst i
      simp [apply_rows]
    · simp [apply_rows, Function.update_of_ne hij]
  | add j =>
    by_cases hij : i = j
    · subst i
      simp [apply_rows]
    · simp [apply_rows, Function.update_of_ne hij]

@[simp]
theorem apply_rows_zero (op : RowOperation K ι) : op.apply_rows (0 : ι → V) = 0 := by
  funext i
  cases op <;> simp [apply_rows]

end RowOperation

section RowOperations

variable {K ι V W ν : Type*} [Field K] [DecidableEq ι]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Carry out a list of elementary row operations from left to right. -/
def apply_row_operations (ops : List (RowOperation K ι)) (rows : ι → V) : ι → V :=
  ops.foldl (fun rows op => op.apply_rows rows) rows

@[simp]
theorem apply_row_operations_nil (rows : ι → V) :
    apply_row_operations ([] : List (RowOperation K ι)) rows = rows :=
  rfl

@[simp]
theorem apply_row_operations_cons (op : RowOperation K ι) (ops : List (RowOperation K ι))
    (rows : ι → V) :
    apply_row_operations (op :: ops) rows = apply_row_operations ops (op.apply_rows rows) :=
  rfl

theorem apply_row_operations_append (ops next : List (RowOperation K ι)) (rows : ι → V) :
    apply_row_operations (ops ++ next) rows =
      apply_row_operations next (apply_row_operations ops rows) :=
  List.foldl_append

theorem apply_row_operations_map (ops : List (RowOperation K ι)) (f : V →ₗ[K] W)
    (rows : ι → V) :
    f ∘ apply_row_operations ops rows = apply_row_operations ops (f ∘ rows) := by
  induction ops generalizing rows with
  | nil => rfl
  | cons op ops ih =>
    rw [apply_row_operations_cons, apply_row_operations_cons, ih, RowOperation.apply_rows_map]

@[simp]
theorem apply_row_operations_zero (ops : List (RowOperation K ι)) :
    apply_row_operations ops (0 : ι → V) = 0 := by
  induction ops <;> simp_all

theorem RowOperation.apply_rows_mulVec [Fintype ν] (op : RowOperation K ι)
    (A : Matrix ι ν K) (x : ν → K) :
    op.apply_rows A *ᵥ x = op.apply_rows (A *ᵥ x) := by
  cases op with
  | swap => rfl
  | scale i c hc =>
    change A.updateRow i (c • A i) *ᵥ x = _
    rw [Matrix.updateRow_mulVec, smul_dotProduct]
    rfl
  | add i j c hij =>
    change A.updateRow i (A i + c • A j) *ᵥ x = _
    rw [Matrix.updateRow_mulVec, add_dotProduct, smul_dotProduct]
    rfl

/-- 「初等行变换保持解集」 for a single operation, applied to both sides. -/
theorem RowOperation.preserve_solution [Fintype ν] (op : RowOperation K ι)
    (A : Matrix ι ν K) (b : ι → K) (x : ν → K) :
    op.apply_rows A *ᵥ x = op.apply_rows b ↔ A *ᵥ x = b := by
  rw [op.apply_rows_mulVec]
  exact op.apply_rows_injective.eq_iff

/-- 「初等行变换保持解集」 for any finite list of operations, including the empty list. -/
theorem preserve_solution_of_row_operations [Fintype ν] (ops : List (RowOperation K ι))
    (A : Matrix ι ν K) (b : ι → K) (x : ν → K) :
    apply_row_operations ops A *ᵥ x = apply_row_operations ops b ↔ A *ᵥ x = b := by
  induction ops generalizing A b with
  | nil => rfl
  | cons op ops ih =>
    rw [apply_row_operations_cons, apply_row_operations_cons, ih, op.preserve_solution]

end RowOperations

section Echelon

variable {K : Type*} {m n : ℕ}


/-- The augmented matrix has the coefficient columns followed by the right-hand side. -/
def augment (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    Matrix (Fin m) (Fin (n + 1)) K :=
  fun i => Fin.snoc (A i) (b i)

@[simp]
theorem augment_castSucc (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (i : Fin m) (j : Fin n) : augment A b i j.castSucc = A i j :=
  Fin.snoc_castSucc ..

@[simp]
theorem augment_last (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (i : Fin m) :
    augment A b i (Fin.last n) = b i :=
  Fin.snoc_last ..

variable [Field K]

/-- The pivot in a row is its first nonzero entry. -/
def IsPivot (A : Matrix (Fin m) (Fin n) K) (i : Fin m) (p : Fin n) : Prop :=
  A i p ≠ 0 ∧ ∀ j < p, A i j = 0

/-- 「阶梯形」. Every row above a pivot row has a pivot in a strictly earlier column.
This places zero rows below all nonzero rows. -/
def IsRowEchelon (A : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ ⦃i k : Fin m⦄ ⦃p : Fin n⦄, i < k → IsPivot A k p →
    ∃ q, q < p ∧ IsPivot A i q

private theorem exists_leftmost_nonzero (A : Matrix (Fin m) (Fin n) K)
    (hA : ∃ i j, A i j ≠ 0) :
    ∃ p i, A i p ≠ 0 ∧ ∀ q < p, ∀ r, A r q = 0 := by
  classical
  let cols : Finset (Fin n) := Finset.univ.filter (fun j => ∃ i, A i j ≠ 0)
  obtain ⟨i, j, hij⟩ := hA
  have hj : j ∈ cols := by simpa [cols] using ⟨i, hij⟩
  let p := cols.min' ⟨j, hj⟩
  have hp : p ∈ cols := cols.min'_mem _
  obtain ⟨k, hk⟩ : ∃ r, A r p ≠ 0 := by simpa [cols] using hp
  refine ⟨p, k, hk, fun q hqp r => ?_⟩
  by_contra hr
  have hq : q ∈ cols := by simpa [cols] using ⟨r, hr⟩
  exact (not_le_of_gt hqp) (cols.min'_le q hq)

private theorem exists_pivot_le (A : Matrix (Fin m) (Fin n) K)
    {i : Fin m} {j : Fin n} (h : A i j ≠ 0) :
    ∃ p, p ≤ j ∧ IsPivot A i p := by
  classical
  let cols : Finset (Fin n) := Finset.univ.filter (fun k => A i k ≠ 0)
  have hj : j ∈ cols := by simpa [cols]
  let p := cols.min' ⟨j, hj⟩
  have hp : p ∈ cols := cols.min'_mem _
  refine ⟨p, cols.min'_le j hj, by simpa [cols] using hp, fun q hqp => ?_⟩
  by_contra hq
  exact (not_le_of_gt hqp) (cols.min'_le q (by simpa [cols] using hq))

/-- A row has at most one pivot column. -/
theorem pivot_unique_in_row (A : Matrix (Fin m) (Fin n) K) {i : Fin m} {p q : Fin n}
    (hp : IsPivot A i p) (hq : IsPivot A i q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact (hp.1 (hq.2 _ h)).elim
  · exact h
  · exact (hq.1 (hp.2 _ h)).elim

theorem is_row_echelon_iff (A : Matrix (Fin m) (Fin n) K) :
    IsRowEchelon A ↔
      ∀ ⦃i k : Fin m⦄ ⦃p : Fin n⦄, i < k → A k p ≠ 0 → ∃ q, q < p ∧ A i q ≠ 0 := by
  constructor
  · intro h i k p hik hp
    obtain ⟨p', hp', hpiv⟩ := exists_pivot_le A hp
    obtain ⟨q, hq, hqi⟩ := h hik hpiv
    exact ⟨q, hq.trans_le hp', hqi.1⟩
  · intro h i k p hik hp
    obtain ⟨q, hq, hqi⟩ := h hik hp.1
    obtain ⟨q', hq', hqiv⟩ := exists_pivot_le A hqi
    exact ⟨q', hq'.trans_lt hq, hqiv⟩

private def RowOperation.on_successors : RowOperation K (Fin m) → RowOperation K (Fin (m + 1))
  | .swap i j hij => .swap i.succ j.succ (fun h => hij (Fin.succ_injective m h))
  | .scale i c hc => .scale i.succ c hc
  | .add i j c hij => .add i.succ j.succ c (fun h => hij (Fin.succ_injective m h))

private theorem RowOperation.on_successors_zero {V : Type*} [AddCommGroup V] [Module K V]
    (op : RowOperation K (Fin m)) (rows : Fin (m + 1) → V) :
    op.on_successors.apply_rows rows 0 = rows 0 := by
  cases op with
  | swap i j =>
    simp [on_successors, apply_rows, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne,
      (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
  | scale i =>
    simp [on_successors, apply_rows, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  | add i =>
    simp [on_successors, apply_rows, Function.update_of_ne (Fin.succ_ne_zero i).symm]

private theorem RowOperation.on_successors_succ {V : Type*} [AddCommGroup V] [Module K V]
    (op : RowOperation K (Fin m)) (rows : Fin (m + 1) → V) (i : Fin m) :
    op.on_successors.apply_rows rows i.succ = op.apply_rows (fun j => rows j.succ) i := by
  cases op with
  | swap j k =>
    simp [on_successors, apply_rows, Function.comp_apply, (Fin.succ_injective m).swap_apply]
  | scale j =>
    by_cases h : i = j
    · subst i
      simp [on_successors, apply_rows]
    · have hs : i.succ ≠ j.succ := fun hij => h (Fin.succ_injective m hij)
      simp [on_successors, apply_rows, Function.update_of_ne h, Function.update_of_ne hs]
  | add j =>
    by_cases h : i = j
    · subst i
      simp [on_successors, apply_rows]
    · have hs : i.succ ≠ j.succ := fun hij => h (Fin.succ_injective m hij)
      simp [on_successors, apply_rows, Function.update_of_ne h, Function.update_of_ne hs]

private theorem apply_successor_operations {V : Type*} [AddCommGroup V] [Module K V]
    (ops : List (RowOperation K (Fin m))) (rows : Fin (m + 1) → V) :
    let out := apply_row_operations (ops.map RowOperation.on_successors) rows
    out 0 = rows 0 ∧ (fun i : Fin m => out i.succ) = apply_row_operations ops (fun i => rows i.succ) := by
  induction ops generalizing rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    simp only [List.map_cons, apply_row_operations_cons]
    obtain ⟨h0, hs⟩ := ih (op.on_successors.apply_rows rows)
    exact ⟨h0.trans (op.on_successors_zero rows),
      hs.trans (congrArg (apply_row_operations ops) (funext (op.on_successors_succ rows)))⟩

private def clear_pivot_operations (indices : List (Fin m)) (c : Fin m → K) :
    List (RowOperation K (Fin (m + 1))) :=
  indices.map fun i => .add i.succ 0 (c i) (Fin.succ_ne_zero i)

private theorem clear_pivot_rows (indices : List (Fin m)) (hn : indices.Nodup)
    (c : Fin m → K) (A : Matrix (Fin (m + 1)) (Fin n) K) :
    let out := apply_row_operations (clear_pivot_operations indices c) A
    out 0 = A 0 ∧
      ∀ i : Fin m, out i.succ = if i ∈ indices then A i.succ + c i • A 0 else A i.succ := by
  induction indices generalizing A with
  | nil => simp [clear_pivot_operations]
  | cons j indices ih =>
    let op : RowOperation K (Fin (m + 1)) := .add j.succ 0 (c j) (Fin.succ_ne_zero j)
    have h0 : op.apply_rows A 0 = A 0 := by
      simp [op, RowOperation.apply_rows, Function.update_of_ne (Fin.succ_ne_zero j).symm]
    obtain ⟨hhead, htail⟩ := ih (List.nodup_cons.mp hn).2 (op.apply_rows A)
    refine ⟨hhead.trans h0, fun i => ?_⟩
    change apply_row_operations (clear_pivot_operations indices c) (op.apply_rows A) i.succ = _
    rw [htail, h0]
    by_cases hij : i = j
    · subst i
      simp [op, RowOperation.apply_rows, (List.nodup_cons.mp hn).1]
    · simp [op, RowOperation.apply_rows, hij]

/-- 「阶梯化及其终止」. Construct a finite sequence of elementary operations by choosing
the leftmost nonzero column, clearing it below its pivot, then recursing on fewer rows. -/
theorem exists_row_echelon (A : Matrix (Fin m) (Fin n) K) :
    ∃ ops : List (RowOperation K (Fin m)), IsRowEchelon (apply_row_operations ops A) := by
  classical
  induction m with
  | zero =>
    exact ⟨[], fun {i} => Fin.elim0 i⟩
  | succ m ih =>
    by_cases hA : ∃ i j, A i j ≠ 0
    · obtain ⟨p, r, hrp, hleft⟩ := exists_leftmost_nonzero A hA
      let swaps : List (RowOperation K (Fin (m + 1))) :=
        if h : (0 : Fin (m + 1)) ≠ r then [.swap 0 r h] else []
      let B : Matrix (Fin (m + 1)) (Fin n) K := fun i => A (Equiv.swap 0 r i)
      have hB : apply_row_operations swaps A = B := by
        by_cases h : (0 : Fin (m + 1)) = r
        · simp [swaps, B, ← h]
        · simp [swaps, B, h, RowOperation.apply_rows, Function.comp_def]
      have hp : B 0 p ≠ 0 := by simpa [B] using hrp
      have hBleft (j : Fin n) (hj : j < p) (i : Fin (m + 1)) : B i j = 0 :=
        hleft j hj _
      let c : Fin m → K := fun i => -(B i.succ p / B 0 p)
      let clear := clear_pivot_operations (List.finRange m) c
      let C := apply_row_operations clear B
      have hC0 : C 0 = B 0 :=
        (clear_pivot_rows (List.finRange m) (List.nodup_finRange m) c B).1
      have hCtail (i : Fin m) : C i.succ = B i.succ + c i • B 0 := by
        simpa only [C, clear, List.mem_finRange, if_pos] using
          (clear_pivot_rows (List.finRange m) (List.nodup_finRange m) c B).2 i
      have hCzero (j : Fin n) (hj : j ≤ p) (i : Fin m) : C i.succ j = 0 := by
        rw [hCtail]
        change B i.succ j + c i * B 0 j = 0
        rcases lt_or_eq_of_le hj with hj | rfl
        · rw [hBleft j hj _, hBleft j hj _, mul_zero, add_zero]
        · simp [c, neg_mul, div_mul_cancel₀ _ hp]
      let Ctail : Matrix (Fin m) (Fin n) K := fun i => C i.succ
      obtain ⟨ops, he⟩ := ih Ctail
      refine ⟨swaps ++ (clear ++ ops.map RowOperation.on_successors), ?_⟩
      rw [apply_row_operations_append, apply_row_operations_append, hB]
      change IsRowEchelon (apply_row_operations (ops.map RowOperation.on_successors) C)
      let D := apply_row_operations (ops.map RowOperation.on_successors) C
      have hD0 : D 0 = C 0 := (apply_successor_operations ops C).1
      have hDtail : (fun i : Fin m => D i.succ) = apply_row_operations ops Ctail :=
        (apply_successor_operations ops C).2
      have hDzero (j : Fin n) (hj : j ≤ p) (i : Fin m) : D i.succ j = 0 := by
        let eval : (Fin n → K) →ₗ[K] K := LinearMap.proj j
        have hz : eval ∘ Ctail = 0 := funext (hCzero j hj)
        have happly := congrFun (apply_row_operations_map ops eval Ctail) i
        rw [hz, apply_row_operations_zero] at happly
        exact (congrFun (congrFun hDtail i) j).trans happly
      rw [is_row_echelon_iff] at he ⊢
      intro i k j hik hkj
      change D k j ≠ 0 at hkj
      change ∃ q, q < j ∧ D i q ≠ 0
      refine Fin.cases ?_ (fun k' => ?_) k hik hkj
      · intro h
        exact (not_lt_of_ge (Fin.zero_le _) h).elim
      · intro hik hkj
        refine Fin.cases ?_ (fun i' => ?_) i hik
        · intro _
          have hpj : p < j := lt_of_not_ge (fun hj => hkj (hDzero j hj k'))
          exact ⟨p, hpj, by rwa [hD0, hC0]⟩
        · intro h
          have hk' : (apply_row_operations ops Ctail) k' j ≠ 0 := by
            rw [← hDtail]
            exact hkj
          obtain ⟨q, hq, hne⟩ := he (Fin.succ_lt_succ_iff.mp h) hk'
          rw [← hDtail] at hne
          exact ⟨q, hq, hne⟩
    · refine ⟨[], ?_⟩
      rw [apply_row_operations_nil, is_row_echelon_iff]
      exact fun {_ k j} _ hk => (hA ⟨k, j, hk⟩).elim

theorem apply_row_operations_augment (ops : List (RowOperation K (Fin m)))
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    apply_row_operations ops (augment A b) =
      augment (apply_row_operations ops A) (apply_row_operations ops b) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · let eval : (Fin (n + 1) → K) →ₗ[K] K := LinearMap.proj (Fin.last n)
    have h := congrFun (apply_row_operations_map ops eval (augment A b)) i
    have heval : eval ∘ augment A b = b := funext (augment_last A b)
    simpa only [heval, Function.comp_apply, LinearMap.proj_apply, augment_last, eval] using h
  · let evalAug : (Fin (n + 1) → K) →ₗ[K] K := LinearMap.proj k.castSucc
    let evalCoeff : (Fin n → K) →ₗ[K] K := LinearMap.proj k
    have heval : evalAug ∘ augment A b = evalCoeff ∘ A := funext fun i => augment_castSucc A b i k
    have hAug := congrFun (apply_row_operations_map ops evalAug (augment A b)) i
    have hCoeff := congrFun (apply_row_operations_map ops evalCoeff A) i
    rw [heval] at hAug
    simpa only [Function.comp_apply, LinearMap.proj_apply, augment_castSucc, evalAug, evalCoeff]
      using hAug.trans hCoeff.symm

/-- 「阶梯化及其终止」 for an augmented system, with solution preservation. -/
theorem exists_augmented_row_echelon (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    ∃ ops : List (RowOperation K (Fin m)),
      IsRowEchelon (augment (apply_row_operations ops A) (apply_row_operations ops b)) ∧
        ∀ x, apply_row_operations ops A *ᵥ x = apply_row_operations ops b ↔ A *ᵥ x = b := by
  obtain ⟨ops, h⟩ := exists_row_echelon (augment A b)
  rw [apply_row_operations_augment] at h
  exact ⟨ops, h, preserve_solution_of_row_operations ops A b⟩

theorem IsRowEchelon.coefficient_matrix {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    (h : IsRowEchelon (augment A b)) : IsRowEchelon A := by
  rw [is_row_echelon_iff] at h ⊢
  intro i k p hik hp
  obtain ⟨q, hq, hqi⟩ := h hik (p := p.castSucc) (by simpa only [augment_castSucc])
  refine Fin.lastCases ?_ (fun q' => ?_) q hq hqi
  · intro hq
    exact (not_lt_of_ge (Fin.le_last _) hq).elim
  · intro hq hqi
    exact ⟨q', Fin.castSucc_lt_castSucc_iff.mp hq, by simpa only [augment_castSucc] using hqi⟩

private theorem pivot_row_eq {A : Matrix (Fin m) (Fin n) K} (he : IsRowEchelon A)
    {i k : Fin m} {p : Fin n} (hi : IsPivot A i p) (hk : IsPivot A k p) :
    i = k := by
  rcases lt_trichotomy i k with hik | hik | hki
  · obtain ⟨q, hq, hqi⟩ := he hik hk
    exact (hqi.1 (hi.2 q hq)).elim
  · exact hik
  · obtain ⟨q, hq, hqk⟩ := he hki hi
    exact (hqk.1 (hk.2 q hq)).elim

/-- A contradiction row has all coefficients zero and a nonzero right-hand side. -/
def HasContradictionRow (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) : Prop :=
  ∃ i, A i = 0 ∧ b i ≠ 0

theorem has_contradiction_row_iff_last_pivot (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    HasContradictionRow A b ↔ ∃ i, IsPivot (augment A b) i (Fin.last n) := by
  constructor
  · rintro ⟨i, hA, hb⟩
    refine ⟨i, by simpa only [augment_last], fun j hj => ?_⟩
    refine Fin.lastCases ?_ (fun k _ => ?_) j hj
    · exact fun h => (lt_irrefl _ h).elim
    · simp [hA]
  · rintro ⟨i, h⟩
    exact ⟨i, funext fun j => by
      simpa only [augment_castSucc, Pi.zero_apply] using h.2 j.castSucc (Fin.castSucc_lt_last j),
      by simpa only [augment_last] using h.1⟩

theorem no_contradiction_row_of_solution {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {x : Fin n → K} (hx : A *ᵥ x = b) : ¬ HasContradictionRow A b := by
  rintro ⟨i, hi, hb⟩
  have h := congrFun hx i
  change A i ⬝ᵥ x = b i at h
  rw [hi, zero_dotProduct] at h
  exact hb h.symm

/-- A free column of the coefficient matrix is a column without a pivot. -/
abbrev FreeColumn (A : Matrix (Fin m) (Fin n) K) :=
  {j : Fin n // ∀ i, ¬ IsPivot A i j}

noncomputable instance (A : Matrix (Fin m) (Fin n) K) : Fintype (FreeColumn A) :=
  Fintype.ofFinite {j : Fin n // ∀ i, ¬ IsPivot A i j}

/-- 「矛盾行与自由变量」. Specify a free coordinate directly. At a pivot coordinate solve
its row equation using only coordinates strictly to its right. -/
noncomputable def back_substitute (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (t : FreeColumn A → K) (p : Fin n) : K := by
  classical
  exact if h : ∃ i, IsPivot A i p then
    let i := h.choose
    (b i - ∑ j : {j : Fin n // p < j}, A i j.val * back_substitute A b t j.val) / A i p
  else
    t ⟨p, fun i hi => h ⟨i, hi⟩⟩
termination_by n - p.val
decreasing_by
  have h := j.property
  change p.val < j.val.val at h
  omega

theorem back_substitute_free (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (t : FreeColumn A → K) (j : FreeColumn A) : back_substitute A b t j.val = t j := by
  rw [back_substitute]
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact (j.property i hi).elim
  · rfl

theorem back_substitute_pivot {A : Matrix (Fin m) (Fin n) K} (he : IsRowEchelon A)
    (b : Fin m → K) (t : FreeColumn A → K) {i : Fin m} {p : Fin n} (hi : IsPivot A i p) :
    back_substitute A b t p =
      (b i - ∑ j : {j : Fin n // p < j}, A i j.val * back_substitute A b t j.val) / A i p := by
  rw [back_substitute]
  split
  · rename_i h
    rw [pivot_row_eq he h.choose_spec hi]
  · rename_i h
    exact (h ⟨i, hi⟩).elim

theorem mulVec_apply_at_pivot {A : Matrix (Fin m) (Fin n) K}
    (x : Fin n → K) {i : Fin m} {p : Fin n} (hi : IsPivot A i p) :
    (A *ᵥ x) i = A i p * x p + ∑ j : {j : Fin n // p < j}, A i j.val * x j.val := by
  classical
  let right := (Finset.univ : Finset (Fin n)).filter (fun j => p < j)
  have hsum : (∑ j ∈ right, A i j * x j) =
      ∑ j : {j : Fin n // p < j}, A i j.val * x j.val :=
    Finset.sum_subtype right (fun j => by simp [right]) _
  change (∑ j, A i j * x j) = _
  rw [← hsum, ← Finset.sum_insert (f := fun j => A i j * x j) (by simp [right] : p ∉ right)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
  have hj' : j < p := lt_of_le_of_ne (le_of_not_gt fun h => hj (by simp [right, h]))
    (fun h => hj (by simp [h]))
  rw [hi.2 j hj', zero_mul]

theorem back_substitute_solves {A : Matrix (Fin m) (Fin n) K} (he : IsRowEchelon A)
    {b : Fin m → K} (hb : ¬ HasContradictionRow A b) (t : FreeColumn A → K) :
    A *ᵥ back_substitute A b t = b := by
  classical
  funext i
  by_cases h : ∃ p, A i p ≠ 0
  · obtain ⟨p, hp⟩ := h
    obtain ⟨q, _, hq⟩ := exists_pivot_le A hp
    rw [mulVec_apply_at_pivot _ hq]
    conv_lhs => enter [1, 2]; rw [back_substitute_pivot he b t hq]
    rw [mul_comm (A i q), div_mul_cancel₀ _ hq.1, sub_add_cancel]
  · have hA : A i = 0 := funext fun p => by
      by_contra hne
      exact h ⟨p, hne⟩
    change A i ⬝ᵥ back_substitute A b t = b i
    rw [hA, zero_dotProduct]
    by_contra hne
    exact hb ⟨i, hA, Ne.symm hne⟩

theorem eq_back_substitute_of_solution {A : Matrix (Fin m) (Fin n) K} (he : IsRowEchelon A)
    {b : Fin m → K} {x : Fin n → K} (hx : A *ᵥ x = b)
    {t : FreeColumn A → K} (ht : ∀ j, x j.val = t j) :
    x = back_substitute A b t := by
  classical
  funext p
  induction p using (measure fun p : Fin n => n - p.val).wf.induction with
  | h p ih =>
    by_cases h : ∃ i, IsPivot A i p
    · obtain ⟨i, hi⟩ := h
      have hrow := congrFun hx i
      rw [mulVec_apply_at_pivot _ hi] at hrow
      have htail :
          (∑ j : {j : Fin n // p < j}, A i j.val * x j.val) =
          ∑ j : {j : Fin n // p < j}, A i j.val * back_substitute A b t j.val := by
        apply Finset.sum_congr rfl
        intro j _
        have hj : n - j.val.val < n - p.val := by
          have hlt : p.val < j.val.val := j.property
          have hbound := j.val.isLt
          omega
        rw [ih j.val hj]
      rw [back_substitute_pivot he b t hi, ← htail, ← hrow, add_sub_cancel_right,
        mul_comm (A i p),
        mul_div_cancel_right₀ _ hi.1]
    · let j : FreeColumn A := ⟨p, fun i hi => h ⟨i, hi⟩⟩
      exact (ht j).trans (back_substitute_free A b t j).symm

/-- 「矛盾行与自由变量」. With no contradiction row, every choice of the free coordinates
extends to exactly one solution. -/
theorem exists_unique_solution_with_free_coordinates
    {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K} (he : IsRowEchelon (augment A b))
    (hb : ¬ HasContradictionRow A b) (t : FreeColumn A → K) :
    ∃! x : Fin n → K, A *ᵥ x = b ∧ ∀ j, x j.val = t j :=
  ⟨back_substitute A b t, ⟨back_substitute_solves he.coefficient_matrix hb t,
    back_substitute_free A b t⟩,
    fun _ hx => eq_back_substitute_of_solution he.coefficient_matrix hx.1 hx.2⟩

/-- 「矛盾行与自由变量」. Inconsistency of an augmented echelon system is equivalent
to a contradiction row. -/
theorem no_solution_iff_contradiction_row {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    (he : IsRowEchelon (augment A b)) :
    (¬ ∃ x, A *ᵥ x = b) ↔ HasContradictionRow A b := by
  classical
  constructor
  · intro h
    by_contra hb
    exact h ⟨back_substitute A b (fun _ => 0), back_substitute_solves he.coefficient_matrix hb _⟩
  · rintro hb ⟨x, hx⟩
    exact no_contradiction_row_of_solution hx hb

theorem unique_solution_of_no_free_columns
    {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K} (he : IsRowEchelon (augment A b))
    (hb : ¬ HasContradictionRow A b) [IsEmpty (FreeColumn A)] : ∃! x, A *ᵥ x = b := by
  simpa using exists_unique_solution_with_free_coordinates he hb (fun j => isEmptyElim j)

theorem infinite_solutions_of_free_column [Infinite K]
    {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K} (he : IsRowEchelon (augment A b))
    (hb : ¬ HasContradictionRow A b) (j : FreeColumn A) :
    {x | A *ᵥ x = b}.Infinite := by
  let family (s : K) := back_substitute A b (fun _ => s)
  have hinj : Function.Injective family := by
    intro s t h
    have hs := congrFun h j.val
    simpa only [family, back_substitute_free] using hs
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨s, rfl⟩
  exact back_substitute_solves he.coefficient_matrix hb _

end Echelon

section Parametrization

variable {K : Type*} [Field K] {m n : ℕ}

/-- The free-coordinate exercise and its solution (ch01-ex04, ch01-ex04-answer).
Run the same operations on the original and homogeneous systems. Back substitution
with zero free data constructs the particular solution, and with single-coordinate
free data constructs each homogeneous direction. -/
theorem solutions_from_free_coordinates
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (ops : List (RowOperation K (Fin m)))
    (he : IsRowEchelon (augment (apply_row_operations ops A) (apply_row_operations ops b)))
    (hb : ∃ x, A *ᵥ x = b) :
    let reduced := apply_row_operations ops A
    let rhs := apply_row_operations ops b
    let p := back_substitute reduced rhs (fun _ => 0)
    let v := fun j : FreeColumn reduced => back_substitute reduced 0 (Pi.single j 1)
    A *ᵥ p = b ∧
      (∀ j, A *ᵥ v j = 0) ∧
      (∀ t : FreeColumn reduced → K,
        A *ᵥ (p + ∑ j, t j • v j) = b ∧ ∀ j, (p + ∑ j, t j • v j) j.val = t j) ∧
      ∀ x, A *ᵥ x = b → ∃! t : FreeColumn reduced → K, x = p + ∑ j, t j • v j := by
  classical
  intro reduced rhs p v
  have hA : IsRowEchelon reduced := he.coefficient_matrix
  obtain ⟨x, hx⟩ := hb
  have h_rhs : ¬ HasContradictionRow reduced rhs :=
    no_contradiction_row_of_solution ((preserve_solution_of_row_operations ops A b x).mpr hx)
  have h_zero : ¬ HasContradictionRow reduced 0 := by
    rintro ⟨_, _, h⟩
    exact h rfl
  have hp : A *ᵥ p = b := (preserve_solution_of_row_operations ops A b p).mp
    (back_substitute_solves hA h_rhs _)
  have hv (j : FreeColumn reduced) : A *ᵥ v j = 0 := by
    apply (preserve_solution_of_row_operations ops A 0 (v j)).mp
    rw [apply_row_operations_zero]
    exact back_substitute_solves hA h_zero _
  have hFamily (t : FreeColumn reduced → K) :
      A *ᵥ (p + ∑ j, t j • v j) = b ∧
      ∀ j, (p + ∑ j, t j • v j) j.val = t j := by
    constructor
    · let f := A.mulVecLin
      change f (p + ∑ j, t j • v j) = b
      rw [map_add, map_sum]
      simp_rw [map_smul]
      simp [f, hp, hv]
    · intro j
      have hp_at : p j.val = 0 := back_substitute_free reduced rhs (fun _ => 0) j
      have hv_at (k : FreeColumn reduced) : v k j.val = (Pi.single k (1 : K) : FreeColumn reduced → K) j :=
        back_substitute_free reduced 0 (Pi.single k 1) j
      simp [Finset.sum_apply, hp_at, hv_at, Pi.single_apply, smul_eq_mul, mul_ite]
  refine ⟨hp, hv, hFamily, fun x hx => ?_⟩
  let t : FreeColumn reduced → K := fun j => x j.val
  refine ⟨t, ?_, fun s hs => ?_⟩
  · have h_x := (preserve_solution_of_row_operations ops A b x).mpr hx
    have h_sum := (preserve_solution_of_row_operations ops A b _).mpr (hFamily t).1
    exact (eq_back_substitute_of_solution hA h_x (t := t) (fun _ => rfl)).trans
      (eq_back_substitute_of_solution hA h_sum (hFamily t).2).symm
  · funext j
    exact ((hFamily s).2 j).symm.trans (congrFun hs j.val).symm

end Parametrization

section Examples

private def device_matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, -1; 2, 4, 1; -1, -2, 2]

private def device_first_operations : List (RowOperation ℝ (Fin 3)) :=
  [.add 1 0 (-2) (by decide), .add 2 0 1 (by decide)]

private noncomputable def device_last_operation : RowOperation ℝ (Fin 3) :=
  .add 2 1 (-(1 / 3)) (by decide)

private def device_intermediate : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, -1; 0, 0, 3; 0, 0, 1]

private def device_reduced : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, -1; 0, 0, 3; 0, 0, 0]

/-- The first two row operations in 「三项读数，一项自由调节」 and
「只改一个目标，就可能无解」, with either value of the third target. -/
theorem device_first_elimination (d : ℝ) :
    apply_row_operations device_first_operations device_matrix = device_intermediate ∧
    apply_row_operations device_first_operations (![1, 8, d] : Fin 3 → ℝ) = ![1, 6, d + 1] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [device_first_operations, device_matrix, device_intermediate,
        RowOperation.apply_rows, Function.update_apply, Fin.ext_iff, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_two]
  · funext i
    fin_cases i <;>
      norm_num [device_first_operations, RowOperation.apply_rows, Function.update_apply, Fin.ext_iff,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two]

/-- The last elimination step in the two device examples. The last augmented
entry is zero for the first target and one for the changed target. -/
theorem device_last_elimination (d : ℝ) :
    device_last_operation.apply_rows device_intermediate = device_reduced ∧
    device_last_operation.apply_rows (![1, 6, d + 1] : Fin 3 → ℝ) = ![1, 6, d - 1] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [device_last_operation, device_intermediate, device_reduced,
        RowOperation.apply_rows, Function.update_apply, Fin.ext_iff, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_two]
  · funext i
    fin_cases i <;>
      norm_num [device_last_operation, RowOperation.apply_rows, Function.update_apply, Fin.ext_iff,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two]
    all_goals ring

/-- The first and third columns of the device's coefficient echelon form contain pivots. -/
theorem device_echelon_pivots :
    IsPivot device_reduced 0 0 ∧ IsPivot device_reduced 1 2 := by
  norm_num [IsPivot, device_reduced, Fin.forall_fin_succ, Fin.lt_def, Matrix.cons_val_two]

private theorem device_solution_reduction (d : ℝ) (x : Fin 3 → ℝ) :
    device_matrix *ᵥ x = ![1, 8, d] ↔ device_reduced *ᵥ x = ![1, 6, d - 1] := by
  have h₁ := preserve_solution_of_row_operations device_first_operations device_matrix ![1, 8, d] x
  rw [(device_first_elimination d).1, (device_first_elimination d).2] at h₁
  have h₂ := device_last_operation.preserve_solution device_intermediate ![1, 6, d + 1] x
  rw [(device_last_elimination d).1, (device_last_elimination d).2] at h₂
  exact h₁.symm.trans h₂.symm

private theorem device_reduced_apply (x : Fin 3 → ℝ) :
    device_reduced *ᵥ x = ![x 0 + 2 * x 1 - x 2, 3 * x 2, 0] := by
  funext i
  fin_cases i <;> norm_num [device_reduced, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals ring

/-- 「三项读数，一项自由调节」. The middle coordinate is the free parameter. -/
theorem device_target_solutions (x : Fin 3 → ℝ) :
    device_matrix *ᵥ x = ![1, 8, 1] ↔ x = ![3 - 2 * x 1, x 1, 2] := by
  rw [device_solution_reduction, device_reduced_apply]
  constructor
  · intro h
    have h₀ : x 0 + 2 * x 1 - x 2 = 1 := by simpa using congrFun h (0 : Fin 3)
    have h₂ : 3 * x 2 = 6 := by simpa using congrFun h (1 : Fin 3)
    funext i
    fin_cases i <;> simp <;> linarith
  · intro h
    have h₀ : x 0 = 3 - 2 * x 1 := by simpa using congrFun h (0 : Fin 3)
    have h₂ : x 2 = 2 := by simpa using congrFun h (2 : Fin 3)
    funext i
    fin_cases i <;> simp [h₀, h₂]
    all_goals ring

/-- 「只改一个目标，就可能无解」. The last row forces zero to equal one. -/
theorem device_changed_target_has_no_solution :
    ¬ ∃ x : Fin 3 → ℝ, device_matrix *ᵥ x = ![1, 8, 2] := by
  rintro ⟨x, hx⟩
  rw [device_solution_reduction, device_reduced_apply] at hx
  have h := congrFun hx (2 : Fin 3)
  change (0 : ℝ) = 2 - 1 at h
  norm_num at h

/-- The device's homogeneous solutions are exactly the multiples of its compensation vector. -/
theorem device_homogeneous_solutions (x : Fin 3 → ℝ) :
    device_matrix *ᵥ x = 0 ↔ x = x 1 • ![-2, 1, 0] := by
  have h₁ := preserve_solution_of_row_operations device_first_operations device_matrix 0 x
  rw [(device_first_elimination 0).1, apply_row_operations_zero] at h₁
  have h₂ := device_last_operation.preserve_solution device_intermediate 0 x
  rw [(device_last_elimination 0).1, RowOperation.apply_rows_zero] at h₂
  rw [← h₁, ← h₂, device_reduced_apply]
  constructor
  · intro h
    have h₀ : x 0 + 2 * x 1 - x 2 = 0 := by simpa using congrFun h (0 : Fin 3)
    have h₂ : 3 * x 2 = 0 := by simpa using congrFun h (1 : Fin 3)
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> linarith
  · intro h
    have h₀ : x 0 = x 1 * (-2) := by simpa [smul_eq_mul] using congrFun h (0 : Fin 3)
    have h₂ : x 2 = 0 := by simpa using congrFun h (2 : Fin 3)
    funext i
    fin_cases i <;> simp [h₀, h₂]
    all_goals ring

private def four_column_matrix : Matrix (Fin 3) (Fin 4) ℝ :=
  !![0, 0, 1, -1; 0, 2, 1, 1; 0, 4, 1, 3]

private def four_column_operations : List (RowOperation ℝ (Fin 3)) :=
  [.swap 0 1 (by decide), .add 2 0 (-2) (by decide), .add 2 1 1 (by decide)]

private def four_column_reduced : Matrix (Fin 3) (Fin 4) ℝ :=
  !![0, 2, 1, 1; 0, 0, 1, -1; 0, 0, 0, 0]

/-- The column combination in the four-column system (ch01-ex01, ch01-ex01-answer). -/
theorem four_column_rhs :
    four_column_matrix *ᵥ ![2, 0, 3, 1] =
        (3 : ℝ) • four_column_matrixᵀ 2 + four_column_matrixᵀ 3 ∧
      four_column_matrix *ᵥ ![2, 0, 3, 1] = ![2, 4, 6] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [four_column_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three]

/-- The row swap and two row additions in the solution of the four-column system
(ch01-ex01-answer). -/
theorem four_column_elimination :
    apply_row_operations four_column_operations four_column_matrix = four_column_reduced ∧
    apply_row_operations four_column_operations (![2, 4, 6] : Fin 3 → ℝ) = ![4, 2, 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [four_column_operations, four_column_matrix, four_column_reduced,
        RowOperation.apply_rows, Function.comp_apply, Equiv.swap_apply_def, Function.update_apply,
        Fin.ext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two]
  · funext i
    fin_cases i <;>
      norm_num [four_column_operations, RowOperation.apply_rows, Function.comp_apply,
        Equiv.swap_apply_def, Function.update_apply, Fin.ext_iff, Matrix.cons_val_two]

/-- The second and third columns contain the pivots of the four-column exercise
(ch01-ex01-answer). -/
theorem four_column_echelon_pivots :
    IsPivot four_column_reduced 0 1 ∧ IsPivot four_column_reduced 1 2 := by
  norm_num [IsPivot, four_column_reduced, Fin.forall_fin_succ, Fin.lt_def,
    Matrix.cons_val_two, Matrix.cons_val_three]

private theorem four_column_reduced_apply (x : Fin 4 → ℝ) :
    four_column_reduced *ᵥ x = ![2 * x 1 + x 2 + x 3, x 2 - x 3, 0] := by
  have hlast : (2 : Fin 3).succ = (3 : Fin 4) := by decide
  funext i
  fin_cases i <;>
    norm_num [four_column_reduced, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hlast] <;> ring

/-- All solutions of the four-column exercise. The first and last coordinates are
the free parameters (ch01-ex01, ch01-ex01-answer). -/
theorem four_column_solutions (x : Fin 4 → ℝ) :
    four_column_matrix *ᵥ x = four_column_matrix *ᵥ ![2, 0, 3, 1] ↔
      x = ![x 0, 1 - x 3, 2 + x 3, x 3] := by
  have h := preserve_solution_of_row_operations four_column_operations four_column_matrix ![2, 4, 6] x
  rw [four_column_elimination.1, four_column_elimination.2] at h
  rw [four_column_rhs.2, ← h, four_column_reduced_apply]
  constructor
  · intro h
    have h₁ : 2 * x 1 + x 2 + x 3 = 4 := by simpa using congrFun h (0 : Fin 3)
    have h₂ : x 2 - x 3 = 2 := by simpa using congrFun h (1 : Fin 3)
    funext i
    fin_cases i <;> simp <;> linarith
  · intro h
    have h₁ : x 1 = 1 - x 3 := by simpa using congrFun h (1 : Fin 4)
    have h₂ : x 2 = 2 + x 3 := by simpa using congrFun h (2 : Fin 4)
    funext i
    fin_cases i <;> simp [h₁, h₂]
    all_goals ring

/-- A single row scaling by zero can add a solution, and scaling only the coefficients
can remove an old solution. These are the two boundary examples after
「初等行变换保持解集」. -/
theorem row_scaling_requires_nonzero_and_both_sides :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let twice : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let b : Fin 1 → ℝ := ![1]
    (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 0 = 0 ∧
      A *ᵥ 0 ≠ b ∧ A *ᵥ ![1] = b ∧ twice *ᵥ ![1] ≠ b := by
  intro A twice b
  refine ⟨by simp, fun h => ?_, ?_, fun h => ?_⟩
  · have hh := congrFun h (0 : Fin 1)
    norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh
  · funext i
    fin_cases i
    norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · have hh := congrFun h (0 : Fin 1)
    norm_num [twice, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hh

end Examples

section ParameterExercise

private def parameter_matrix (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 2, 2 + lam]

private def parameter_solutions (lam mu : ℝ) : Set (Fin 2 → ℝ) :=
  {x | parameter_matrix lam *ᵥ x = ![2, 4 + mu]}

/-- Subtract twice the first row before considering the parameter cases
(ch01-ex02, ch01-ex02-answer). -/
theorem parameter_system_reduced (lam mu : ℝ) (x : Fin 2 → ℝ) :
    x ∈ parameter_solutions lam mu ↔ x 0 + x 1 = 2 ∧ lam * x 1 = mu := by
  let op : RowOperation ℝ (Fin 2) := .add 1 0 (-2) (by decide)
  have hA : op.apply_rows (parameter_matrix lam) = !![1, 1; 0, lam] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [op, RowOperation.apply_rows, Function.update_apply, Fin.ext_iff,
        parameter_matrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb : op.apply_rows (![2, 4 + mu] : Fin 2 → ℝ) = ![2, mu] := by
    funext i
    fin_cases i <;> norm_num [op, RowOperation.apply_rows, Function.update_apply, Fin.ext_iff]
  change parameter_matrix lam *ᵥ x = ![2, 4 + mu] ↔ _
  rw [← op.preserve_solution, hA, hb]
  constructor
  · intro h
    exact ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h (0 : Fin 2),
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun h (1 : Fin 2)⟩
  · rintro ⟨h₀, h₁⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h₀, h₁]

/-- For a nonzero coefficient parameter the solution is unique (ch01-ex02, ch01-ex02-answer). -/
theorem parameter_system_unique {lam : ℝ} (mu : ℝ) (hlam : lam ≠ 0) :
    parameter_solutions lam mu = {![2 - mu / lam, mu / lam]} := by
  ext x
  rw [parameter_system_reduced, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h₀, h₁⟩
    have hx₁ : x 1 = mu / lam := (eq_div_iff hlam).2 (by rwa [mul_comm])
    funext i
    fin_cases i <;> simp <;> linarith
  · intro h
    have hx₀ : x 0 = 2 - mu / lam := by simpa using congrFun h (0 : Fin 2)
    have hx₁ : x 1 = mu / lam := by simpa using congrFun h (1 : Fin 2)
    rw [hx₀, hx₁, sub_add_cancel, mul_comm lam, div_mul_cancel₀ _ hlam]
    exact ⟨rfl, rfl⟩

/-- If the coefficient parameter vanishes and the target parameter is nonzero,
there is no solution (ch01-ex02, ch01-ex02-answer). -/
theorem parameter_system_empty {mu : ℝ} (hmu : mu ≠ 0) :
    parameter_solutions 0 mu = ∅ := by
  ext x
  rw [parameter_system_reduced, zero_mul]
  simp [Ne.symm hmu]

/-- If both parameters vanish, the solution set is an infinite affine line
(ch01-ex02, ch01-ex02-answer). -/
theorem parameter_system_infinite :
    parameter_solutions 0 0 = Set.range (fun t : ℝ => ![2 - t, t]) ∧
      (parameter_solutions 0 0).Infinite := by
  have heq : parameter_solutions 0 0 = Set.range (fun t : ℝ => ![2 - t, t]) := by
    ext x
    rw [parameter_system_reduced, zero_mul]
    constructor
    · rintro ⟨h, _⟩
      refine ⟨x 1, ?_⟩
      funext i
      fin_cases i <;> simp
      all_goals linarith
    · rintro ⟨t, rfl⟩
      simp
  refine ⟨heq, ?_⟩
  rw [heq]
  letI : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k : ℝ)) Nat.cast_injective
  apply Set.infinite_range_of_injective
  intro s t h
  simpa using congrFun h (1 : Fin 2)

end ParameterExercise

section ColumnSwapExercise

private def swap_first_columns (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap 0 1

/-- After swapping the first two columns while keeping the right-hand side,
the new solution set is the image of the old one under coordinate swapping
(ch01-ex03, ch01-ex03-answer). -/
theorem column_swap_solution_set {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 2)) ℝ)
    (b : Fin m → ℝ) :
    {x | A.submatrix id (swap_first_columns n) *ᵥ x = b} =
      (fun x => x ∘ swap_first_columns n) '' {x | A *ᵥ x = b} := by
  let swap := swap_first_columns n
  have hswap (x : Fin (n + 2) → ℝ) : (x ∘ swap) ∘ swap = x := by
    funext j
    simp [swap, swap_first_columns, Function.comp_apply]
  have hmatrix (x : Fin (n + 2) → ℝ) : A.submatrix id swap *ᵥ x = A *ᵥ (x ∘ swap) := by
    simpa [swap, swap_first_columns] using Matrix.submatrix_mulVec_equiv A x id swap
  ext x
  constructor
  · intro hx
    refine ⟨x ∘ swap, ?_, hswap x⟩
    change A.submatrix id swap *ᵥ x = b at hx
    rw [hmatrix] at hx
    exact hx
  · rintro ⟨y, hy, rfl⟩
    change A.submatrix id swap *ᵥ (y ∘ swap) = b
    rw [hmatrix, hswap]
    exact hy

/-- The vector (1, 0) solves the original system and fails after swapping its columns
(ch01-ex03, ch01-ex03-answer). -/
theorem column_swap_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let x : Fin 2 → ℝ := ![1, 0]
    let b : Fin 1 → ℝ := ![1]
    A *ᵥ x = b ∧ A.submatrix id (swap_first_columns 0) *ᵥ x ≠ b := by
  intro A x b
  constructor
  · funext i
    fin_cases i
    norm_num [A, x, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro h
    have hh := congrFun h (0 : Fin 1)
    norm_num [A, x, b, swap_first_columns, Equiv.swap_apply_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] at hh

end ColumnSwapExercise

section AffineLineExercise

private def line_point (s : ℝ) : Fin 3 → ℝ := ![1 + s, 2 * s, -1 + s]

private def line_matrix : Matrix (Fin 2) (Fin 3) ℝ :=
  !![2, -1, 0; -1, 0, 1]

/-- The two equations given in the answer have the required affine line as their
entire solution set (ch01-ex05, ch01-ex05-answer). -/
theorem two_equations_cut_out_line :
    {x | line_matrix *ᵥ x = ![2, -2]} = Set.range line_point := by
  ext x
  change line_matrix *ᵥ x = ![2, -2] ↔ ∃ s, line_point s = x
  constructor
  · intro hx
    have h₀ : 2 * x 0 - x 1 = 2 := by
      have h := congrFun hx (0 : Fin 2)
      norm_num [line_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    have h₁ : x 2 - x 0 = -2 := by
      have h := congrFun hx (1 : Fin 2)
      norm_num [line_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    refine ⟨x 0 - 1, ?_⟩
    funext i
    fin_cases i <;> simp [line_point] <;> linarith
  · rintro ⟨t, rfl⟩
    funext i
    fin_cases i <;>
      norm_num [line_matrix, line_point, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- One linear equation in three coordinates cannot have the specified solution set
(ch01-ex05, ch01-ex05-answer). A nonzero homogeneous direction with vanishing third
coordinate produces two distinct solutions of any equation through the base point. -/
theorem no_single_equation_cuts_out_line (a : Fin 3 → ℝ) (b : ℝ) :
    {x | a ⬝ᵥ x = b} ≠ Set.range line_point := by
  intro h
  let p := line_point 0
  have hp : p ∈ Set.range line_point := ⟨0, rfl⟩
  have hpb : a ⬝ᵥ p = b := by rwa [← h] at hp
  have hdir : ∃ z : Fin 3 → ℝ, a ⬝ᵥ z = 0 ∧ z 2 = 0 ∧ z ≠ 0 := by
    by_cases h₀ : a 0 = 0
    · refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_succ, h₀], by simp, ?_⟩
      intro hzero
      have hcon := congrFun hzero (0 : Fin 3)
      norm_num at hcon
    · refine ⟨![a 1, -a 0, 0], ?_, by simp, ?_⟩
      · simp [dotProduct, Fin.sum_univ_succ]
        ring
      · intro hzero
        have hcon := congrFun hzero (1 : Fin 3)
        exact h₀ (by simpa using hcon)
  obtain ⟨z, hz, hz₂, hne⟩ := hdir
  have hsum : p + z ∈ {x | a ⬝ᵥ x = b} := by
    change a ⬝ᵥ (p + z) = b
    rw [dotProduct_add, hpb, hz, add_zero]
  rw [h] at hsum
  obtain ⟨s, hs⟩ := hsum
  have h₂ := congrFun hs (2 : Fin 3)
  have hs₀ : s = 0 := by simpa [line_point, p, hz₂] using h₂
  subst s
  exact hne (add_left_cancel (show p + z = p + 0 by simpa only [add_zero] using hs.symm))

end AffineLineExercise

end MathLibrary.LinearAlgebra.LinearSystems
