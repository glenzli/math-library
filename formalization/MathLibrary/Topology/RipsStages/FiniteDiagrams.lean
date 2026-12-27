import MathLibrary.Topology.RipsStages.CriticalLevels
import MathLibrary.Topology.SimplicialNormalization.RipsPersistence

/-!
# Finite factorization of the actual Rips persistence diagram
-/

open CategoryTheory

namespace MathLibrary.Topology.RipsStages

open SimplicialPrism SimplicialNormalization

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (d : V → V → ℝ)

noncomputable section

private def chainInclusion {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) :
    orientedComplex K ⟶ orientedComplex L :=
  oriented_chain_map id (fun σ hs => by simpa using h hs)

/-- The chain diagram using only the finite ordered ranks of the critical levels. -/
def finiteRipsChains : Fin (critical_levels d).card ⥤ ChainComplex (ModuleCat ℤ) ℕ where
  obj j := orientedComplex (finite_stages d j)
  map {j l} h := chainInclusion ((finite_stages d).monotone (leOfHom h))
  map_id _ := oriented_chain_map_id _
  map_comp _ _ := by
    unfold chainInclusion
    rw [oriented_chain_map_comp]
    rfl

omit [DecidableEq V] in
private theorem stage_faces (r : ℝ) : finite_stages d (stage_index d r) = Rips.rips d r :=
  (congrFun (rips_factors_through_finite_stages d) r).symm

/-- Inclusions in both directions between the two representations use the identity vertex map. -/
private def finiteToReal :
    (stage_index d).toFunctor ⋙ finiteRipsChains d ⟶ ripsChains d where
  app r := chainInclusion (le_of_eq (stage_faces d r))
  naturality _ _ _ := by
    dsimp [finiteRipsChains, ripsChains, chainInclusion]
    rw [oriented_chain_map_comp, oriented_chain_map_comp]

private def realToFinite :
    ripsChains d ⟶ (stage_index d).toFunctor ⋙ finiteRipsChains d where
  app r := chainInclusion (le_of_eq (stage_faces d r).symm)
  naturality _ _ _ := by
    dsimp [finiteRipsChains, ripsChains, chainInclusion]
    rw [oriented_chain_map_comp, oriented_chain_map_comp]

omit [Fintype V] in
private theorem chainInclusion_comp_eq_id {K L : PreAbstractSimplicialComplex V} (h : K = L) :
    chainInclusion (le_of_eq h) ≫ chainInclusion (le_of_eq h.symm) = 𝟙 (orientedComplex K) := by
  subst L
  simp [chainInclusion, oriented_chain_map_id]

/-- The real-indexed Rips chain diagram is naturally the pullback of the finite diagram.

Math Workspace anchor: h-153721933f4b7ad2 -/
def finiteRipsChainsIso :
    (stage_index d).toFunctor ⋙ finiteRipsChains d ≅ ripsChains d := by
  refine ⟨finiteToReal d, realToFinite d, ?_, ?_⟩
  · apply NatTrans.ext
    funext r
    exact chainInclusion_comp_eq_id (stage_faces d r)
  · apply NatTrans.ext
    funext r
    exact chainInclusion_comp_eq_id (stage_faces d r).symm

/-- Ordinary homology of the finite Rips stages over the coefficient field. -/
def finiteRipsHomology (F : Type u) [Field F] (k : ℕ) :
    Fin (critical_levels d).card ⥤ ModuleCat F :=
  finiteRipsChains d ⋙ (coefficients F).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) k

/-- Real-parameter persistent homology factors naturally through the finite stages.

Math Workspace anchor: h-153721933f4b7ad2 -/
def finiteRipsHomologyIso (F : Type u) [Field F] (k : ℕ) :
    (stage_index d).toFunctor ⋙ finiteRipsHomology d F k ≅ ripsHomology d F k :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (finiteRipsChainsIso d) _

omit [Fintype V] in
private theorem bottom_has_no_ordinary_faces (k : ℕ) :
    orientedFaceChains (⊥ : PreAbstractSimplicialComplex V) (k + 1) = ⊥ := by
  apply le_antisymm _ bot_le
  apply (AddSubgroup.closure_le _).2
  rintro c ⟨xs, length, support, rfl⟩
  rcases support with empty_word | impossible_face
  · simp [empty_word] at length
  · exact (show False from impossible_face).elim

/-- The artificial initial level has zero ordinary chains, including in degree zero.

Math Workspace anchor: h-153721933f4b7ad2 -/
theorem initialRipsChains_isZero (k : ℕ) :
    Limits.IsZero (((ripsChains d).obj (initial_level d)).X k) := by
  change Limits.IsZero (ModuleCat.of ℤ (orientedFaceChains (Rips.rips d (initial_level d)) (k + 1)))
  rw [rips_initial_level, bottom_has_no_ordinary_faces]
  exact ModuleCat.isZero_of_subsingleton _

/-- The artificial initial stage precedes every ordinary homology birth.

Math Workspace anchor: h-153721933f4b7ad2 -/
theorem initialRipsHomology_isZero (F : Type u) [Field F] (k : ℕ) :
    Limits.IsZero ((ripsHomology d F k).obj (initial_level d)) := by
  let coeff := coefficients F
  let C := (coeff.mapHomologicalComplex (ComplexShape.down ℕ)).obj ((ripsChains d).obj (initial_level d))
  change Limits.IsZero (C.homology k)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (coeff.map_isZero (initialRipsChains_isZero d k))

end

end MathLibrary.Topology.RipsStages
