import MathLibrary.Topology.PersistenceStability.SquareRipsStages
import MathLibrary.Topology.PersistenceStability.TrivialSimplicialH1
import MathLibrary.Topology.PersistenceStability.SquareRipsBottleneck
import MathLibrary.Topology.PersistenceStability.RipsStability

/-!
# The single actual H1 interval in the Rips filtration of a square
-/

open CategoryTheory
open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability RipsStages SimplicialPrism SimplicialNormalization

noncomputable section

variable (F : Type) [Field F]

private theorem rank_zero_of_map_eq_zero {P : ℝ ⥤ ModuleCat F} {r s : ℝ} (h : r ≤ s)
    (vanishes : P.map (homOfLE h) = 0) : persistenceRank P (homOfLE h) = 0 := by
  unfold persistenceRank
  rw [vanishes]
  change (Module.finrank F (LinearMap.range (0 : P.obj r →ₗ[F] P.obj s)) : ℤ) = 0
  have no_image : LinearMap.range (0 : P.obj r →ₗ[F] P.obj s) = ⊥ := LinearMap.range_zero
  rw [no_image, finrank_bot]
  rfl

private theorem rank_zero_of_source {P : ℝ ⥤ ModuleCat F} {r s : ℝ} (h : r ≤ s)
    (zero : Limits.IsZero (P.obj r)) : persistenceRank P (homOfLE h) = 0 :=
  rank_zero_of_map_eq_zero F h (zero.eq_of_src _ _)

private theorem rank_zero_of_target {P : ℝ ⥤ ModuleCat F} {r s : ℝ} (h : r ≤ s)
    (zero : Limits.IsZero (P.obj s)) : persistenceRank P (homOfLE h) = 0 :=
  rank_zero_of_map_eq_zero F h (zero.eq_of_tgt _ _)

private theorem inclusion_iso_of_eq {K L : PreAbstractSimplicialComplex (Fin 4)}
    (same : K = L) (simplicial : ∀ σ ∈ K.faces, σ.image id ∈ L.faces) :
    IsIso (oriented_chain_map id simplicial) := by
  subst L
  rw [oriented_chain_map_id]
  infer_instance

private theorem h1_before_side_isZero {c r : ℝ} (hc : 0 < c) (before : r < c) :
    Limits.IsZero ((ripsHomology (squareDist c) F 1).obj r) := by
  change Limits.IsZero ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (orientedComplex (Rips.rips (squareDist c) r))).homology 1)
  apply oriented_h1_isZero_of_vertex_faces
  intro σ hs
  exact square_rips_faces_before_side c r hc before σ hs

private theorem h1_after_diagonal_isZero {c r : ℝ} (hc : 0 < c) (after : c * Real.sqrt 2 ≤ r) :
    Limits.IsZero ((ripsHomology (squareDist c) F 1).obj r) := by
  change Limits.IsZero ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (orientedComplex (Rips.rips (squareDist c) r))).homology 1)
  rw [square_rips_eq_full c r hc after]
  exact oriented_h1_isZero_top (V := Fin 4) (F := F)

private theorem h1_middle_rank {c r s : ℝ} (hc : 0 < c) (order : r ≤ s)
    (started : c ≤ r) (unfinished : s < c * Real.sqrt 2) :
    persistenceRank (ripsHomology (squareDist c) F 1) (homOfLE order) = 1 := by
  let d := squareDist c
  have sameR := square_rips_eq_cycle c r hc started (order.trans_lt unfinished)
  have sameS := square_rips_eq_cycle c s hc (started.trans order) unfinished
  haveI chain := inclusion_iso_of_eq (sameR.trans sameS.symm)
    (fun σ hs => by simpa using Rips.rips_mono d order hs)
  haveI chain_map : IsIso ((ripsChains d).map (homOfLE order)) := chain
  let coefficientsAndHomology := (coefficients F).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) 1
  haveI homology_map : IsIso ((ripsHomology d F 1).map (homOfLE order)) := by
    change IsIso (coefficientsAndHomology.map ((ripsChains d).map (homOfLE order)))
    infer_instance
  have onto : Function.Surjective ((ripsHomology d F 1).map (homOfLE order)).hom :=
    ((ConcreteCategory.isIso_iff_bijective _).mp homology_map).2
  unfold persistenceRank
  rw [LinearMap.range_eq_top.mpr onto, finrank_top]
  have dimension : Module.finrank F ((ripsHomology d F 1).obj s) = 1 := by
    change Module.finrank F ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orientedComplex (Rips.rips d s))).homology 1) = 1
    rw [sameS]
    exact squareCycle_homology_one_finrank F
  exact_mod_cast dimension

/-- The only nonzero map ranks occur when both thresholds lie in the four-cycle stage.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_rips_h1_rank (c : ℝ) (hc : 0 < c) {r s : ℝ} (order : r ≤ s) :
    persistenceRank (ripsHomology (squareDist c) F 1) (homOfLE order) =
      if c ≤ r ∧ s < c * Real.sqrt 2 then 1 else 0 := by
  by_cases started : c ≤ r
  · by_cases unfinished : s < c * Real.sqrt 2
    · simpa only [started, unfinished, and_self, if_true] using h1_middle_rank F hc order started unfinished
    · simp only [unfinished, and_false, if_false]
      exact rank_zero_of_target F order (h1_after_diagonal_isZero F hc (le_of_not_gt unfinished))
  · simp only [started, false_and, if_false]
    exact rank_zero_of_source F order (h1_before_side_isZero F hc (lt_of_not_ge started))

private theorem square_interval_coordinates_match (c : ℝ) (hc : 0 < c) :
    HasMatching (intervalAt (birth := fun _ : Unit => c)
      (death := fun _ => ((c * Real.sqrt 2 : ℝ) : WithTop ℝ)))
      (square_interval_barcode c hc) 0 := by
  have nonempty : (c : WithTop ℝ) < ((c * Real.sqrt 2 : ℝ) : WithTop ℝ) :=
    WithTop.coe_lt_coe.mpr (by simpa using mul_lt_mul_of_pos_left sqrt_two_gt_one hc)
  let pairing : PartialMatching
      (NonemptyLabels (fun _ : Unit => c) (fun _ => ((c * Real.sqrt 2 : ℝ) : WithTop ℝ))) Unit :=
    { pairs := fun _ _ => True
      left_unique := by
        intro i j _ _ _
        exact Subtype.ext (Subsingleton.elim i.val j.val)
      right_unique := by
        intro _ j k _ _
        exact Subsingleton.elim j k }
  refine ⟨pairing, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j _
    have same : intervalAt i = square_interval_barcode c hc j := by cases j; rfl
    rw [same]
    simp [Interval.pairCost, square_interval_barcode, -WithTop.coe_mul]
  · intro i absent
    exact (absent ⟨(), trivial⟩).elim
  · intro j absent
    exact (absent ⟨⟨(), nonempty⟩, trivial⟩).elim

/-- Every legitimate reduction of the actual Rips filtration has the single nonempty H1 interval.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem square_rips_h1_barcode_matching_zero (c : ℝ) (hc : 0 < c)
    (output : (ripsFilteredBoundary (squareDist c) F).Reduction) :
    HasMatching (rips_barcode output 1) (square_interval_barcode c hc) 0 := by
  let birth (_ : Unit) : ℝ := c
  let death (_ : Unit) : WithTop ℝ := (c * Real.sqrt 2 : ℝ)
  have ranks (r s : ℝ) (h : r ≤ s) :
      realRankCount (intervalBirth output 1) (intervalDeath output 1) r s =
        realRankCount birth death r s := by
    have computed := (ripsInterval_rank output 1 h).trans (square_rips_h1_rank F c hc h)
    apply Int.ofNat_inj.mp
    rw [computed]
    change (if c ≤ r ∧ s < c * Real.sqrt 2 then (1 : ℤ) else 0) =
      ((Finset.univ.filter (fun i : Unit => birth i ≤ r ∧ (s : WithTop ℝ) < death i)).card : ℤ)
    by_cases alive : c ≤ r ∧ s < c * Real.sqrt 2
    · simp [birth, death, alive, -WithTop.coe_mul]
    · simp [birth, death, alive, -WithTop.coe_mul]
  obtain ⟨finite, infinite⟩ := real_rank_determines_multiplicities
    (intervalBirth output 1) (intervalDeath output 1) birth death ranks
  have matched := zero_budget_of_equal_multiplicities
    (intervalBirth output 1) (intervalDeath output 1) birth death finite infinite
  simpa only [zero_add] using matched.trans (square_interval_coordinates_match c hc)

end

end MathLibrary.Topology.Persistence.Stability
