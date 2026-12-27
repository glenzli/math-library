import MathLibrary.LinearAlgebra.CommonAdaptedBasis

namespace MathLibrary.LinearAlgebra.Bifiltration

open Module

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Math Workspace anchor: h-eb84bdd8cfa791e2
Two finite bifiltrations with the same lengths are isomorphic through a single linear
equivalence preserving both families of layers exactly when their signed cell dimensions agree. -/
theorem exists_equiv_map_bifiltrations_iff [FiniteDimensional K V] [FiniteDimensional K W]
    {r s : ℕ}
    (F : Fin (r + 1) →o Submodule K V) (G : Fin (s + 1) →o Submodule K V)
    (F' : Fin (r + 1) →o Submodule K W) (G' : Fin (s + 1) →o Submodule K W)
    (hF₀ : F 0 = ⊥) (hG₀ : G 0 = ⊥) (hF₁ : F (Fin.last r) = ⊤) (hG₁ : G (Fin.last s) = ⊤)
    (hF'₀ : F' 0 = ⊥) (hG'₀ : G' 0 = ⊥)
    (hF'₁ : F' (Fin.last r) = ⊤) (hG'₁ : G' (Fin.last s) = ⊤) :
    (∃ e : V ≃ₗ[K] W, (∀ i, (F i).map e.toLinearMap = F' i) ∧
      (∀ j, (G j).map e.toLinearMap = G' j)) ↔
      ∀ (a : Fin r) (b : Fin s), cell_dimension_difference (F a.castSucc) (F a.succ) (G b.castSucc) (G b.succ) =
        cell_dimension_difference (F' a.castSucc) (F' a.succ) (G' b.castSucc) (G' b.succ) := by
  constructor
  · rintro ⟨e, hF, hG⟩ a b
    have hInter (i : Fin (r + 1)) (j : Fin (s + 1)) :
        finrank K ↥(F i ⊓ G j) = finrank K ↥(F' i ⊓ G' j) := by
      have h := e.finrank_map_eq (F i ⊓ G j)
      rw [Submodule.map_inf e.toLinearMap e.injective, hF, hG] at h
      exact h.symm
    unfold cell_dimension_difference
    rw [hInter, hInter, hInter, hInter]
  · intro hTable
    obtain ⟨E, hE, _, _, hBases⟩ := exists_common_adapted_basis F G hF₀ hG₀ hF₁ hG₁
    obtain ⟨E', hE', _, _, hBases'⟩ := exists_common_adapted_basis F' G' hF'₀ hG'₀ hF'₁ hG'₁
    obtain ⟨C, _, hCF, hCG⟩ := hBases (fun p => Module.finBasis K (E p))
    obtain ⟨C', _, hCF', hCG'⟩ := hBases' (fun p => Module.finBasis K (E' p))
    have hDim (p : Fin r × Fin s) : finrank K (E p) = finrank K (E' p) :=
      Int.ofNat.inj (((hE p).2.2.2.trans (hTable p.1 p.2)).trans (hE' p).2.2.2.symm)
    -- Match the cell bases without changing their row or column.
    let indexEquiv : ((p : Fin r × Fin s) × Fin (finrank K (E p))) ≃
        ((p : Fin r × Fin s) × Fin (finrank K (E' p))) :=
      Equiv.sigmaCongrRight (fun p => finCongr (hDim p))
    let e := C.equiv C' indexEquiv
    have hMap (select : Fin r × Fin s → Prop) :
        (Submodule.span K (C '' {z | select z.1})).map e.toLinearMap =
          Submodule.span K (C' '' {z | select z.1}) := by
      rw [Submodule.map_span, Set.image_image]
      apply congrArg (Submodule.span K)
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨indexEquiv z, hz, (C.equiv_apply z C' indexEquiv).symm⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨indexEquiv.symm z, hz, ?_⟩
        change e (C (indexEquiv.symm z)) = C' z
        simp only [e, Basis.equiv_apply, Equiv.apply_symm_apply]
    refine ⟨e, ?_, ?_⟩
    · intro i
      rw [← hCF i, ← hCF' i]
      exact hMap (fun p => p.1.val < i.val)
    · intro j
      rw [← hCG j, ← hCG' j]
      exact hMap (fun p => p.2.val < j.val)

end MathLibrary.LinearAlgebra.Bifiltration
