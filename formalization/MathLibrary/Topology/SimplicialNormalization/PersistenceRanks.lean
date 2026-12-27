import MathLibrary.Topology.SimplicialNormalization.RipsPersistence
import MathLibrary.Topology.Persistence.IntervalRanks

/-!
# Persistence ranks and endpoint multiplicities under a natural isomorphism
-/

open CategoryTheory

namespace MathLibrary.Topology.SimplicialNormalization

universe u

variable {F : Type u} [Field F]

/-- The rank of an actual structure map between two thresholds. -/
noncomputable def persistenceRank (P : ℝ ⥤ ModuleCat F) {r s : ℝ} (step : r ⟶ s) : ℤ :=
  Module.finrank F (P.map step).hom.range

/-- Naturality identifies the images of the two structure maps by a linear equivalence.

Math Workspace anchor: h-131012baeea6a006 -/
theorem persistenceRank_of_iso {P Q : ℝ ⥤ ModuleCat F} (e : P ≅ Q)
    {r s : ℝ} (step : r ⟶ s) : persistenceRank P step = persistenceRank Q step := by
  have first : Function.Bijective (e.app r).hom.hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have second : Function.Bijective (e.app s).hom.hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  let target := LinearEquiv.ofBijective (e.app s).hom.hom second
  have comm : (target : P.obj s →ₗ[F] Q.obj s).comp (P.map step).hom =
      (Q.map step).hom.comp (e.app r).hom.hom :=
    congrArg ModuleCat.Hom.hom (e.hom.naturality step)
  have images : (P.map step).hom.range.map target.toLinearMap = (Q.map step).hom.range := by
    rw [← LinearMap.range_comp, comm, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr first.2, Submodule.map_top]
  exact congrArg Int.ofNat (target.ofSubmodules _ _ images).finrank_eq

/-- Replacing a finite vertex set by any surjective pullback preserves all Rips map ranks.

Math Workspace anchor: h-131012baeea6a006 -/
theorem pullback_rips_persistenceRank {V W : Type u} [Finite V] [DecidableEq V] [DecidableEq W]
    (d : W → W → ℝ) {p : V → W} (hp : Function.Surjective p) (k : ℕ) {r s : ℝ} (step : r ⟶ s) :
    persistenceRank (ripsHomology (Rips.pullback d p) F k) step =
      persistenceRank (ripsHomology d F k) step :=
  persistenceRank_of_iso (finite_surjective_rips_homology_iso d hp F k) step

/-- Interval presentations of naturally isomorphic diagrams have the same nonempty endpoint
multiplicities on a sampling that contains all finite deaths and starts before all births.

Math Workspace anchor: h-131012baeea6a006 -/
theorem sampled_interval_multiplicities_of_iso {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : ℝ ⥤ ModuleCat F} (e : P ≅ Q) (time : ℕ → ℝ) (monotone_time : Monotone time)
    (birth : ι → ℕ) (death : ι → WithTop ℕ) (birth' : κ → ℕ) (death' : κ → WithTop ℕ)
    (last : ℕ) (hend : ∀ i, death i ≠ ⊤ → death i ≤ (last : WithTop ℕ))
    (hend' : ∀ i, death' i ≠ ⊤ → death' i ≤ (last : WithTop ℕ))
    (rank_left : ∀ r s (ordered : r ≤ s), s ≤ last →
      Persistence.rank_count birth death r s = persistenceRank P (homOfLE (monotone_time ordered)))
    (rank_right : ∀ r s (ordered : r ≤ s), s ≤ last →
      Persistence.rank_count birth' death' r s = persistenceRank Q (homOfLE (monotone_time ordered))) :
    (∀ r s, 0 < r → r < s → s ≤ last →
      Persistence.finite_multiplicity birth death r s = Persistence.finite_multiplicity birth' death' r s) ∧
    (∀ r, 0 < r → r ≤ last →
      Persistence.infinite_multiplicity birth death r = Persistence.infinite_multiplicity birth' death' r) := by
  apply Persistence.rank_profile_determines_multiplicities birth death birth' death' last hend hend'
  intro r s ordered in_sample
  rw [rank_left r s ordered in_sample, rank_right r s ordered in_sample]
  exact persistenceRank_of_iso e _

private theorem finite_multiplicity_zero {ι : Type*} [Fintype ι]
    (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ)
    (none : ∀ i, ¬(birth i = r ∧ death i = (s : WithTop ℕ))) :
    Persistence.finite_multiplicity birth death r s = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (none i)]

private theorem infinite_multiplicity_zero {ι : Type*} [Fintype ι]
    (birth : ι → ℕ) (death : ι → WithTop ℕ) (r : ℕ)
    (none : ∀ i, ¬(birth i = r ∧ death i = ⊤)) :
    Persistence.infinite_multiplicity birth death r = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (none i)]

/-- When the sampled range contains the endpoint data, all multiplicities of nonempty
intervals agree, including the automatically zero multiplicities outside that range.

Math Workspace anchor: h-131012baeea6a006 -/
theorem interval_multiplicities_of_complete_sample {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : ℝ ⥤ ModuleCat F} (e : P ≅ Q) (time : ℕ → ℝ) (monotone_time : Monotone time)
    (birth : ι → ℕ) (death : ι → WithTop ℕ) (birth' : κ → ℕ) (death' : κ → WithTop ℕ)
    (last : ℕ) (hbirth : ∀ i, 0 < birth i ∧ birth i ≤ last)
    (hbirth' : ∀ i, 0 < birth' i ∧ birth' i ≤ last)
    (hend : ∀ i, death i ≠ ⊤ → death i ≤ (last : WithTop ℕ))
    (hend' : ∀ i, death' i ≠ ⊤ → death' i ≤ (last : WithTop ℕ))
    (rank_left : ∀ r s (ordered : r ≤ s), s ≤ last →
      Persistence.rank_count birth death r s = persistenceRank P (homOfLE (monotone_time ordered)))
    (rank_right : ∀ r s (ordered : r ≤ s), s ≤ last →
      Persistence.rank_count birth' death' r s = persistenceRank Q (homOfLE (monotone_time ordered))) :
    (∀ r s, r < s →
      Persistence.finite_multiplicity birth death r s = Persistence.finite_multiplicity birth' death' r s) ∧
    (∀ r, Persistence.infinite_multiplicity birth death r = Persistence.infinite_multiplicity birth' death' r) := by
  obtain ⟨finite, infinite⟩ := sampled_interval_multiplicities_of_iso e time monotone_time
    birth death birth' death' last hend hend' rank_left rank_right
  constructor
  · intro r s hrs
    by_cases positive : 0 < r
    · by_cases within : s ≤ last
      · exact finite r s positive hrs within
      · have no_death (d : WithTop ℕ) (h : d ≠ ⊤ → d ≤ (last : WithTop ℕ)) :
            d ≠ (s : WithTop ℕ) := by
          intro end_eq
          have finite : (s : WithTop ℕ) ≠ ⊤ := by simp
          have bound := h (fun top_eq => finite (end_eq.symm.trans top_eq))
          rw [end_eq] at bound
          exact within (by exact_mod_cast bound)
        have absent_left (i : ι) : ¬(birth i = r ∧ death i = (s : WithTop ℕ)) :=
          fun h => no_death (death i) (hend i) h.2
        have absent_right (i : κ) : ¬(birth' i = r ∧ death' i = (s : WithTop ℕ)) :=
          fun h => no_death (death' i) (hend' i) h.2
        rw [finite_multiplicity_zero birth death r s absent_left,
          finite_multiplicity_zero birth' death' r s absent_right]
    · have no_birth (b : ℕ) (h : 0 < b) : b ≠ r := fun he => positive (he ▸ h)
      have absent_left (i : ι) : ¬(birth i = r ∧ death i = (s : WithTop ℕ)) :=
        fun h => no_birth (birth i) (hbirth i).1 h.1
      have absent_right (i : κ) : ¬(birth' i = r ∧ death' i = (s : WithTop ℕ)) :=
        fun h => no_birth (birth' i) (hbirth' i).1 h.1
      rw [finite_multiplicity_zero birth death r s absent_left,
        finite_multiplicity_zero birth' death' r s absent_right]
  · intro r
    by_cases within : 0 < r ∧ r ≤ last
    · exact infinite r within.1 within.2
    · rw [infinite_multiplicity_zero birth death r (fun i h => within (h.1 ▸ hbirth i)),
        infinite_multiplicity_zero birth' death' r (fun i h => within (h.1 ▸ hbirth' i))]

end MathLibrary.Topology.SimplicialNormalization
