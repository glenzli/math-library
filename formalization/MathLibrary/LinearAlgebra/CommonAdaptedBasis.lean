import MathLibrary.LinearAlgebra.BifiltrationIntersections
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.CompactlyGenerated.Basic

namespace MathLibrary.LinearAlgebra.Bifiltration

open Module

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private theorem exists_cell_complement [FiniteDimensional K V] (F₀ F₁ G₀ G₁ : Submodule K V)
    (hF : F₀ ≤ F₁) (hG : G₀ ≤ G₁) :
    ∃ E : Submodule K V, E ≤ F₁ ⊓ G₁ ∧
      Disjoint E ((F₀ ⊓ G₁) ⊔ (F₁ ⊓ G₀)) ∧
      (F₀ ⊓ G₁) ⊔ (F₁ ⊓ G₀) ⊔ E = F₁ ⊓ G₁ ∧
      (finrank K E : ℤ) = cell_dimension_difference F₀ F₁ G₀ G₁ := by
  let upper := F₁ ⊓ G₁
  let lower := (F₀ ⊓ G₁) ⊔ (F₁ ⊓ G₀)
  let denom := lower.comap upper.subtype
  have hLower : lower ≤ upper := sup_le (inf_le_inf hF le_rfl) (inf_le_inf le_rfl hG)
  have hMap : denom.map upper.subtype = lower := by
    rw [show denom = lower.comap upper.subtype from rfl, Submodule.map_comap_subtype,
      inf_eq_right.mpr hLower]
  obtain ⟨localComplement, hCompl⟩ := Submodule.exists_isCompl denom
  refine ⟨localComplement.map upper.subtype, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
  · change Disjoint (localComplement.map upper.subtype) lower
    rw [← hMap]
    exact Submodule.disjoint_map Subtype.val_injective hCompl.symm.disjoint
  · change lower ⊔ localComplement.map upper.subtype = upper
    rw [← hMap, ← Submodule.map_sup, hCompl.sup_eq_top, Submodule.map_subtype_top]
  · change (finrank K (localComplement.map upper.subtype) : ℤ) = _
    rw [← (Submodule.equivSubtypeMap upper localComplement).finrank_eq]
    have hquot := (Submodule.quotientEquivOfIsCompl denom localComplement hCompl).finrank_eq
    change finrank K (CellQuotient F₀ F₁ G₀ G₁) = finrank K localComplement at hquot
    rw [← hquot]
    exact (cell_quotient_dimension F₀ F₁ G₀ G₁ hF hG).2.symm

private theorem rectangle_span (F G : ℕ →o Submodule K V)
    (hF : F 0 = ⊥) (hG : G 0 = ⊥) (E : ℕ × ℕ → Submodule K V)
    (hLe : ∀ p, E p ≤ F (p.1 + 1) ⊓ G (p.2 + 1))
    (hSup : ∀ a b,
      (F a ⊓ G (b + 1)) ⊔ (F (a + 1) ⊓ G b) ⊔ E (a, b) = F (a + 1) ⊓ G (b + 1)) :
    ∀ i j, (⨆ (p : ℕ × ℕ) (_ : p.1 < i ∧ p.2 < j), E p) = F i ⊓ G j := by
  intro i
  induction i with
  | zero => intro j; simp [hF]
  | succ i hi =>
    intro j
    induction j with
    | zero => simp [hG]
    | succ j hj =>
      apply le_antisymm
      · exact iSup_le fun p => iSup_le fun hp =>
          (hLe p).trans (inf_le_inf
            (F.monotone (Nat.succ_le_of_lt hp.1)) (G.monotone (Nat.succ_le_of_lt hp.2)))
      · rw [← hSup i j, ← hi (j + 1), ← hj]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact iSup_le fun p => iSup_le fun hp =>
            le_iSup₂_of_le p ⟨Nat.lt_succ_of_lt hp.1, hp.2⟩ le_rfl
        · exact iSup_le fun p => iSup_le fun hp =>
            le_iSup₂_of_le p ⟨hp.1, Nat.lt_succ_of_lt hp.2⟩ le_rfl
        · exact le_iSup₂_of_le (i, j) ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩ le_rfl

private theorem cells_independent (F G : ℕ →o Submodule K V) (E : ℕ × ℕ → Submodule K V)
    (hLe : ∀ p, E p ≤ F (p.1 + 1) ⊓ G (p.2 + 1))
    (hDisjoint : ∀ p, Disjoint (E p)
      ((F p.1 ⊓ G (p.2 + 1)) ⊔ (F (p.1 + 1) ⊓ G p.2))) :
    iSupIndep E := by
  let orderedCell : (ℕ ×ₗ ℕ) → Submodule K V := fun p => E (ofLex p)
  have hOrdered : iSupIndep orderedCell := by
    rw [iSupIndep_iff_supIndep]
    intro cells
    classical
    induction cells using Finset.induction_on_max with
    | empty => exact Finset.supIndep_empty _
    | insert p cells hLt ih =>
      refine ih.insert ?_
      let a := (ofLex p).1
      let b := (ofLex p).2
      have hEarlier : cells.sup orderedCell ≤ (F (a + 1) ⊓ G b) ⊔ F a := by
        refine Finset.sup_le fun q hq => ?_
        rcases (Prod.Lex.lt_iff).1 (hLt q hq) with h | ⟨hfirst, hsecond⟩
        · exact (hLe (ofLex q)).trans
            (inf_le_left.trans ((F.monotone (Nat.succ_le_of_lt h)).trans le_sup_right))
        · exact (hLe (ofLex q)).trans ((inf_le_inf
            (F.monotone (by omega)) (G.monotone (Nat.succ_le_of_lt hsecond))).trans le_sup_left)
      refine Disjoint.mono_right hEarlier ?_
      -- Modularity restricts the earlier rows to the current column.
      have hCut : (F (a + 1) ⊓ G b) ≤ G (b + 1) :=
        inf_le_right.trans (G.monotone (Nat.le_succ b))
      have hDisj : Disjoint (orderedCell p) (((F (a + 1) ⊓ G b) ⊔ F a) ⊓ G (b + 1)) := by
        rw [sup_inf_assoc_of_le _ hCut, sup_comm]
        exact hDisjoint (ofLex p)
      rw [disjoint_iff] at hDisj ⊢
      refine bot_unique (le_trans ?_ hDisj.le)
      exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans ((hLe _).trans inf_le_right)))
  exact hOrdered.comp toLex.injective

private def extend_filtration {n : ℕ} (F : Fin (n + 1) →o Submodule K V) :
    ℕ →o Submodule K V where
  toFun i := F ⟨min i n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  monotone' := fun _ _ h => F.monotone (min_le_min h le_rfl)

private theorem extend_filtration_apply {n : ℕ} (F : Fin (n + 1) →o Submodule K V)
    (i : Fin (n + 1)) : extend_filtration F i.val = F i :=
  congrArg F (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

private theorem span_collected_basis {P : Type*} {I : P → Type*}
    {E : P → Submodule K V} (b : ∀ p, Basis (I p) K (E p)) (C : Basis (Sigma I) K V)
    (hC : ∀ p a, C ⟨p, a⟩ = (b p a : V)) (predicate : P → Prop) :
    Submodule.span K (C '' {z | predicate z.1}) =
      ⨆ (p : P) (_ : predicate p), E p := by
  have hUnion : C '' {z | predicate z.1} =
      ⋃ (p : P) (_ : predicate p), Set.range (fun a => (b p a : V)) := by
    ext x
    constructor
    · rintro ⟨⟨p, a⟩, hp, rfl⟩
      exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, ⟨a, (hC p a).symm⟩⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨p, hp⟩
      rcases Set.mem_iUnion.mp hp with ⟨ht, a, rfl⟩
      exact ⟨⟨p, a⟩, ht, hC p a⟩
  have hSpan (p : P) : Submodule.span K (Set.range (fun a => (b p a : V))) = E p := by
    rw [show Set.range (fun a => (b p a : V)) = (E p).subtype '' Set.range (b p) from
      Set.range_comp _ _, ← Submodule.map_span, (b p).span_eq, Submodule.map_subtype_top]
  rw [hUnion, Submodule.span_iUnion₂]
  simp only [hSpan]

/-- Math Workspace anchor: h-fd257917b3447bd1
Finite increasing filtrations have an independent family of cell complements. Every rectangle
spans the corresponding intersection, and the cell dimensions are the alternating dimension
differences. Collecting any bases of the cells gives a basis adapted to both filtrations. -/
theorem exists_common_adapted_basis [FiniteDimensional K V] {r s : ℕ}
    (F : Fin (r + 1) →o Submodule K V) (G : Fin (s + 1) →o Submodule K V)
    (hF₀ : F 0 = ⊥) (hG₀ : G 0 = ⊥) (hF₁ : F (Fin.last r) = ⊤) (hG₁ : G (Fin.last s) = ⊤) :
    ∃ E : Fin r × Fin s → Submodule K V,
      (∀ p, E p ≤ F p.1.succ ⊓ G p.2.succ ∧
        Disjoint (E p)
          ((F p.1.castSucc ⊓ G p.2.succ) ⊔ (F p.1.succ ⊓ G p.2.castSucc)) ∧
        (F p.1.castSucc ⊓ G p.2.succ) ⊔ (F p.1.succ ⊓ G p.2.castSucc) ⊔ E p =
          F p.1.succ ⊓ G p.2.succ ∧
        (finrank K (E p) : ℤ) =
          cell_dimension_difference (F p.1.castSucc) (F p.1.succ) (G p.2.castSucc) (G p.2.succ)) ∧
      iSupIndep E ∧
      (∀ i j, (⨆ (p : Fin r × Fin s) (_ : p.1.val < i.val ∧ p.2.val < j.val), E p) =
        F i ⊓ G j) ∧
      ∀ {I : Fin r × Fin s → Type*} (b : ∀ p, Basis (I p) K (E p)),
        ∃ C : Basis (Sigma I) K V,
          (∀ p a, C ⟨p, a⟩ = (b p a : V)) ∧
          (∀ i, Submodule.span K (C '' {z | z.1.1.val < i.val}) = F i) ∧
          (∀ j, Submodule.span K (C '' {z | z.1.2.val < j.val}) = G j) := by
  let F' := extend_filtration F
  let G' := extend_filtration G
  have hF'₀ : F' 0 = ⊥ := (extend_filtration_apply F 0).trans hF₀
  have hG'₀ : G' 0 = ⊥ := (extend_filtration_apply G 0).trans hG₀
  have hCells (p : ℕ × ℕ) := exists_cell_complement (F' p.1) (F' (p.1 + 1))
    (G' p.2) (G' (p.2 + 1)) (F'.monotone (Nat.le_succ _)) (G'.monotone (Nat.le_succ _))
  choose E' hLe hDisjoint hSup hDim using hCells
  let cell_index : Fin r × Fin s → ℕ × ℕ := fun p => (p.1.val, p.2.val)
  let E : Fin r × Fin s → Submodule K V := E' ∘ cell_index
  have hInj : Function.Injective cell_index := fun p q h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hIndependent : iSupIndep E := (cells_independent F' G' E' hLe hDisjoint).comp hInj
  have hSpan := rectangle_span F' G' hF'₀ hG'₀ E' hLe (fun a b => hSup (a, b))
  have hRectangle (i : Fin (r + 1)) (j : Fin (s + 1)) :
      (⨆ (p : Fin r × Fin s) (_ : p.1.val < i.val ∧ p.2.val < j.val), E p) = F i ⊓ G j := by
    rw [← extend_filtration_apply F i, ← extend_filtration_apply G j, ← hSpan i.val j.val]
    apply le_antisymm
    · exact iSup_le fun p => iSup_le fun hp => le_iSup₂_of_le (cell_index p) hp le_rfl
    · refine iSup_le fun ⟨a, b⟩ => iSup_le fun hp => ?_
      exact le_iSup₂_of_le
        (⟨a, hp.1.trans_le (Nat.le_of_lt_succ i.isLt)⟩,
         ⟨b, hp.2.trans_le (Nat.le_of_lt_succ j.isLt)⟩) hp le_rfl
  refine ⟨E, ?_, hIndependent, hRectangle, ?_⟩
  · intro p
    have hFₗ : F' p.1.val = F p.1.castSucc := extend_filtration_apply F p.1.castSucc
    have hFᵤ : F' (p.1.val + 1) = F p.1.succ := extend_filtration_apply F p.1.succ
    have hGₗ : G' p.2.val = G p.2.castSucc := extend_filtration_apply G p.2.castSucc
    have hGᵤ : G' (p.2.val + 1) = G p.2.succ := extend_filtration_apply G p.2.succ
    have hCellLe := hLe (cell_index p)
    have hCellDisjoint := hDisjoint (cell_index p)
    have hCellSup := hSup (cell_index p)
    have hCellDim := hDim (cell_index p)
    change E p ≤ F' (p.1.val + 1) ⊓ G' (p.2.val + 1) at hCellLe
    change Disjoint (E p)
      ((F' p.1.val ⊓ G' (p.2.val + 1)) ⊔ (F' (p.1.val + 1) ⊓ G' p.2.val)) at hCellDisjoint
    change (F' p.1.val ⊓ G' (p.2.val + 1)) ⊔ (F' (p.1.val + 1) ⊓ G' p.2.val) ⊔ E p =
      F' (p.1.val + 1) ⊓ G' (p.2.val + 1) at hCellSup
    change (finrank K (E p) : ℤ) = cell_dimension_difference
      (F' p.1.val) (F' (p.1.val + 1)) (G' p.2.val) (G' (p.2.val + 1)) at hCellDim
    exact ⟨by simpa only [hFᵤ, hGᵤ] using hCellLe,
      by simpa only [hFₗ, hFᵤ, hGₗ, hGᵤ] using hCellDisjoint,
      by simpa only [hFₗ, hFᵤ, hGₗ, hGᵤ] using hCellSup,
      by simpa only [hFₗ, hFᵤ, hGₗ, hGᵤ] using hCellDim⟩
  · intro I b
    classical
    have hAll (p : Fin r × Fin s) : p.1.val < r ∧ p.2.val < s := ⟨p.1.isLt, p.2.isLt⟩
    have hTotal : iSup E = ⊤ := by
      simpa only [Fin.val_last, hAll, and_self, iSup_pos, hF₁, hG₁, inf_idem] using
        hRectangle (Fin.last r) (Fin.last s)
    have hInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndependent hTotal
    let C := hInternal.collectedBasis b
    have hC (p : Fin r × Fin s) (a : I p) : C ⟨p, a⟩ = (b p a : V) := by
      exact congrFun (hInternal.collectedBasis_coe b) ⟨p, a⟩
    refine ⟨C, hC, ?_, ?_⟩
    · intro i
      rw [span_collected_basis b C hC (fun p => p.1.val < i.val)]
      simpa only [Fin.val_last, Fin.is_lt, and_true, hG₁, inf_top_eq] using
        hRectangle i (Fin.last s)
    · intro j
      rw [span_collected_basis b C hC (fun p => p.2.val < j.val)]
      simpa only [Fin.val_last, Fin.is_lt, true_and, hF₁, top_inf_eq] using
        hRectangle (Fin.last r) j

end MathLibrary.LinearAlgebra.Bifiltration
