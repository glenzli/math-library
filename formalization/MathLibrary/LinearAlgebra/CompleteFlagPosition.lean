import MathLibrary.LinearAlgebra.CommonAdaptedBasis

namespace MathLibrary.LinearAlgebra.Bifiltration

open Module

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private theorem prefix_card_step {A : Type*} [Fintype A] {n : ℕ} (grade : A → Fin n)
    (select : A → Prop) [DecidablePred select] (a : Fin n) :
    ((Finset.univ.filter fun x => (grade x).val < a.val + 1 ∧ select x).card : ℤ) -
      ((Finset.univ.filter fun x => (grade x).val < a.val ∧ select x).card : ℤ) =
        ((Finset.univ.filter fun x => grade x = a ∧ select x).card : ℤ) := by
  classical
  let upper := Finset.univ.filter fun x => (grade x).val < a.val + 1 ∧ select x
  let lower := Finset.univ.filter fun x => (grade x).val < a.val ∧ select x
  let fiber := Finset.univ.filter fun x => grade x = a ∧ select x
  have hSubset : lower ⊆ upper := by
    intro x
    simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun ⟨hx, hp⟩ => ⟨Nat.lt_succ_of_lt hx, hp⟩
  have hDiff : upper \ lower = fiber := by
    ext x
    simp only [upper, lower, fiber, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      ← Fin.val_eq_val]
    constructor
    · rintro ⟨⟨hx, hp⟩, hnot⟩
      have hge : ¬ (grade x).val < a.val := fun h => hnot ⟨h, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨heq, hp⟩
      exact ⟨⟨by omega, hp⟩, fun h => by omega⟩
  change (upper.card : ℤ) - (lower.card : ℤ) = (fiber.card : ℤ)
  rw [← hDiff, Finset.card_sdiff_of_subset hSubset, Nat.cast_sub (Finset.card_mono hSubset)]

private theorem bijective_of_prefix_card {A : Type*} [Fintype A] {n : ℕ} (grade : A → Fin n)
    (hCard : ∀ i : Fin (n + 1),
      (Finset.univ.filter fun x => (grade x).val < i.val).card = i.val) :
    Function.Bijective grade := by
  let fiber (a : Fin n) := Finset.univ.filter fun x => grade x = a
  have hOne (a : Fin n) : (fiber a).card = 1 := by
    have h := prefix_card_step grade (fun _ => True) a
    simp only [and_true] at h
    have hl : (Finset.univ.filter fun x => (grade x).val < a.val).card = a.val :=
      hCard a.castSucc
    have hu : (Finset.univ.filter fun x => (grade x).val < a.val + 1).card = a.val + 1 :=
      hCard a.succ
    rw [hl, hu] at h
    change _ = ((fiber a).card : ℤ) at h
    omega
  choose pick hpick using fun a => Finset.card_eq_one.mp (hOne a)
  have hFiber (x : A) (a : Fin n) : grade x = a ↔ x = pick a := by
    have h := Finset.ext_iff.mp (hpick a) x
    simpa only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using h
  exact ⟨fun x y h => ((hFiber x (grade y)).mp h).trans ((hFiber y (grade y)).mp rfl).symm,
    fun a => ⟨pick a, (hFiber _ a).mpr rfl⟩⟩

private theorem finrank_span_basis_filter {A : Type*} [Fintype A] (C : Basis A K V)
    (P : A → Prop) [DecidablePred P] :
    finrank K (Submodule.span K (C '' {x | P x})) = (Finset.univ.filter P).card := by
  have hRange : Set.range (C ∘ (Subtype.val : {x // P x} → A)) = C '' {x | P x} := by
    rw [Set.range_comp, Subtype.range_coe_subtype]
  have hIndependent := C.linearIndependent.comp (Subtype.val : {x // P x} → A)
    Subtype.val_injective
  rw [← hRange, finrank_span_eq_card hIndependent, Fintype.card_subtype]

/-- Math Workspace anchor: h-f04e3486e0c977cc
The number of rows in a prefix whose permutation images are in the given column prefix. -/
def permutation_prefix_card {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun a : Fin n => a.val < i.val ∧ (π a).val < j.val).card

private theorem permutation_row_step {n : ℕ} (π : Equiv.Perm (Fin n))
    (a : Fin n) (j : Fin (n + 1)) :
    (permutation_prefix_card π a.succ j : ℤ) - permutation_prefix_card π a.castSucc j =
      if (π a).val < j.val then 1 else 0 := by
  have h := prefix_card_step (fun x : Fin n => x) (fun x => (π x).val < j.val) a
  change (permutation_prefix_card π a.succ j : ℤ) - permutation_prefix_card π a.castSucc j =
    ((Finset.univ.filter fun x : Fin n => x = a ∧ (π x).val < j.val).card : ℤ) at h
  rw [h]
  by_cases hp : (π a).val < j.val
  · rw [if_pos hp]
    have hFilter : (Finset.univ.filter fun x : Fin n => x = a ∧ (π x).val < j.val) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨And.left, fun hx => ⟨hx, hx.symm ▸ hp⟩⟩
    rw [hFilter, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg hp]
    have hFilter : (Finset.univ.filter fun x : Fin n => x = a ∧ (π x).val < j.val) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩
      exact hp hx
    rw [hFilter, Finset.card_empty, Nat.cast_zero]

private theorem permutation_cell_difference {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    (permutation_prefix_card π a.succ b.succ : ℤ) -
      permutation_prefix_card π a.castSucc b.succ - permutation_prefix_card π a.succ b.castSucc +
        permutation_prefix_card π a.castSucc b.castSucc =
      if π a = b then 1 else 0 := by
  have hu := permutation_row_step π a b.succ
  have hl := permutation_row_step π a b.castSucc
  simp only [Fin.val_succ] at hu
  simp only [Fin.val_castSucc] at hl
  by_cases heq : π a = b
  · have hVal := congrArg Fin.val heq
    have hUpper : (π a).val < b.val + 1 := by omega
    have hLower : ¬ (π a).val < b.val := by omega
    rw [if_pos heq]
    rw [if_pos hUpper] at hu
    rw [if_neg hLower] at hl
    omega
  · have hVal : (π a).val ≠ b.val := fun h => heq (Fin.ext h)
    rw [if_neg heq]
    by_cases hLower : (π a).val < b.val
    · have hUpper : (π a).val < b.val + 1 := by omega
      rw [if_pos hUpper] at hu
      rw [if_pos hLower] at hl
      omega
    · have hUpper : ¬ (π a).val < b.val + 1 := by omega
      rw [if_neg hUpper] at hu
      rw [if_neg hLower] at hl
      omega

/-- Math Workspace anchor: h-f04e3486e0c977cc
All rectangle prefix counts determine the permutation. -/
theorem perm_eq_of_prefix_cards {n : ℕ} {π τ : Equiv.Perm (Fin n)}
    (h : ∀ i j, permutation_prefix_card π i j = permutation_prefix_card τ i j) : π = τ := by
  apply Equiv.ext
  intro a
  have hDiff := permutation_cell_difference π a (τ a)
  rw [h, h, h, h, permutation_cell_difference, if_pos rfl] at hDiff
  by_contra hne
  rw [if_neg hne] at hDiff
  omega

/-- Math Workspace anchor: h-f04e3486e0c977cc
The relative position of complete flags is the unique permutation from first-flag rows
to second-flag columns whose prefix counts give the intersection dimensions. Its cell
indicators are the four-term dimension differences of the flags. -/
theorem exists_unique_complete_flag_position [FiniteDimensional K V] {n : ℕ}
    (F G : Fin (n + 1) →o Submodule K V)
    (hF₀ : F 0 = ⊥) (hG₀ : G 0 = ⊥) (hF₁ : F (Fin.last n) = ⊤) (hG₁ : G (Fin.last n) = ⊤)
    (hDimF : ∀ i, finrank K (F i) = i.val) (hDimG : ∀ j, finrank K (G j) = j.val) :
    ∃! π : Equiv.Perm (Fin n),
      (∀ i j, finrank K ↥(F i ⊓ G j) = permutation_prefix_card π i j) ∧
      (∀ a b, cell_dimension_difference (F a.castSucc) (F a.succ) (G b.castSucc) (G b.succ) =
        if π a = b then 1 else 0) := by
  classical
  obtain ⟨E, _, _, _, hBases⟩ := exists_common_adapted_basis F G hF₀ hG₀ hF₁ hG₁
  obtain ⟨C, _, hFSpan, hGSpan⟩ := hBases (fun p => Module.finBasis K (E p))
  let BasisIndex := (p : Fin n × Fin n) × Fin (finrank K (E p))
  let row (x : BasisIndex) := x.1.1
  let col (x : BasisIndex) := x.1.2
  have hRow (i : Fin (n + 1)) :
      (Finset.univ.filter fun x : BasisIndex => (row x).val < i.val).card = i.val :=
    (finrank_span_basis_filter C (fun x => (row x).val < i.val)).symm.trans
      ((congrArg (fun P : Submodule K V => finrank K P) (hFSpan i)).trans (hDimF i))
  have hCol (j : Fin (n + 1)) :
      (Finset.univ.filter fun x : BasisIndex => (col x).val < j.val).card = j.val :=
    (finrank_span_basis_filter C (fun x => (col x).val < j.val)).symm.trans
      ((congrArg (fun P : Submodule K V => finrank K P) (hGSpan j)).trans (hDimG j))
  -- Each basis vector has a unique row and column, and each row and column has one vector.
  let rowEquiv := Equiv.ofBijective row (bijective_of_prefix_card row hRow)
  let colEquiv := Equiv.ofBijective col (bijective_of_prefix_card col hCol)
  let π := rowEquiv.symm.trans colEquiv
  have hPi (x : BasisIndex) : π (row x) = col x := by
    change colEquiv (rowEquiv.symm (rowEquiv x)) = colEquiv x
    rw [rowEquiv.symm_apply_apply]
  have hSpan (i j : Fin (n + 1)) :
      Submodule.span K (C '' {x | (row x).val < i.val ∧ (col x).val < j.val}) = F i ⊓ G j := by
    rw [← hFSpan i, ← hGSpan j]
    ext v
    simp only [Submodule.mem_inf, Module.Basis.mem_span_image]
    exact ⟨fun h => ⟨fun _ hx => (h hx).1, fun _ hx => (h hx).2⟩,
      fun ⟨h₁, h₂⟩ _ hx => ⟨h₁ hx, h₂ hx⟩⟩
  have hRank (i j : Fin (n + 1)) : finrank K ↥(F i ⊓ G j) = permutation_prefix_card π i j := by
    rw [← hSpan i j, finrank_span_basis_filter, permutation_prefix_card]
    exact Finset.card_equiv rowEquiv (fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (row x).val < i.val ∧ (col x).val < j.val ↔
        (row x).val < i.val ∧ (π (row x)).val < j.val
      rw [hPi])
  refine ⟨π, ⟨hRank, ?_⟩, ?_⟩
  · intro a b
    unfold cell_dimension_difference
    rw [hRank, hRank, hRank, hRank, permutation_cell_difference]
  · intro τ hτ
    exact perm_eq_of_prefix_cards fun i j => (hτ.1 i j).symm.trans (hRank i j)


end MathLibrary.LinearAlgebra.Bifiltration
