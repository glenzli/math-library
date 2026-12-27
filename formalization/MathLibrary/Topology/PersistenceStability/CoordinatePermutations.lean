import MathLibrary.Topology.PersistenceStability.RealFilteredHomology

/-!
# A change of enumeration of a real filtered boundary
-/

open CategoryTheory
open scoped Matrix

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals

variable {F : Type*} [Field F] {n : ℕ}

noncomputable section

/-- A second enumeration reads each coordinate at its position in the first. -/
structure CoordinateChange (C D : FilteredBoundary F n) (f g : Fin n → ℝ) where
  sourceIndex : Fin n ≃ Fin n
  degree_eq : ∀ i, D.degree i = C.degree (sourceIndex i)
  boundary_eq : ∀ i j, D.boundary i j = C.boundary (sourceIndex i) (sourceIndex j)
  grade_eq : ∀ i, g i = f (sourceIndex i)

namespace CoordinateChange

variable {C D : FilteredBoundary F n} {f g : Fin n → ℝ}
variable (coordinates : CoordinateChange C D f g)

def symm : CoordinateChange D C g f where
  sourceIndex := coordinates.sourceIndex.symm
  degree_eq i := by
    simpa only [Equiv.apply_symm_apply] using (coordinates.degree_eq (coordinates.sourceIndex.symm i)).symm
  boundary_eq i j := by
    simpa only [Equiv.apply_symm_apply] using
      (coordinates.boundary_eq (coordinates.sourceIndex.symm i) (coordinates.sourceIndex.symm j)).symm
  grade_eq i := by
    simpa only [Equiv.apply_symm_apply] using (coordinates.grade_eq (coordinates.sourceIndex.symm i)).symm

def permute : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  LinearEquiv.funCongrLeft F F coordinates.sourceIndex

@[simp] theorem permute_apply (v : Fin n → F) (i : Fin n) :
    coordinates.permute v i = v (coordinates.sourceIndex i) := rfl

private theorem permute_mem (orderF : Monotone f) (orderG : Monotone g)
    (k : ℕ) (t : ℝ) {v : Fin n → F} (mem : v ∈ (regrade C f orderF).chains k (gradeRank f t)) :
    coordinates.permute v ∈ (regrade D g orderG).chains k (gradeRank g t) := by
  rw [mem_regrade_chains_iff] at mem ⊢
  constructor
  · intro i h
    rw [coordinates.degree_eq] at h
    exact mem.1 _ h
  · intro i h
    rw [coordinates.grade_eq] at h
    exact mem.2 _ h

/-- Permutation restricts to each actual filtered chain subspace. -/
def chainsEquiv (orderF : Monotone f) (orderG : Monotone g) (k : ℕ) (t : ℝ) :
    (regrade C f orderF).chains k (gradeRank f t) ≃ₗ[F] (regrade D g orderG).chains k (gradeRank g t) :=
  coordinates.permute.ofSubmodules _ _ (by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact coordinates.permute_mem orderF orderG k t hx
    · intro hv
      refine ⟨coordinates.symm.permute v, coordinates.symm.permute_mem orderG orderF k t hv, ?_⟩
      funext i
      change v (coordinates.sourceIndex.symm (coordinates.sourceIndex i)) = v i
      rw [Equiv.symm_apply_apply])

@[simp] theorem chainsEquiv_val (orderF : Monotone f) (orderG : Monotone g)
    (k : ℕ) (t : ℝ) (x : (regrade C f orderF).chains k (gradeRank f t)) :
    (coordinates.chainsEquiv orderF orderG k t x).val = coordinates.permute x.val := rfl

/-- The permutation intertwines multiplication by the two matrices. -/
theorem mulVec_permute (v : Fin n → F) :
    D.boundary *ᵥ coordinates.permute v = coordinates.permute (C.boundary *ᵥ v) := by
  funext i
  change (∑ j, D.boundary i j * v (coordinates.sourceIndex j)) =
    ∑ j, C.boundary (coordinates.sourceIndex i) j * v j
  simp_rw [coordinates.boundary_eq]
  exact Equiv.sum_comp coordinates.sourceIndex (fun j => C.boundary (coordinates.sourceIndex i) j * v j)

private def chainIsoAt (orderF : Monotone f) (orderG : Monotone g) (t : ℝ) :
    (realFilteredChains C f orderF).obj t ≅ (realFilteredChains D g orderG).obj t := by
  refine HomologicalComplex.Hom.isoOfComponents (fun k => (coordinates.chainsEquiv orderF orderG k t).toModuleIso) ?_
  intro i j relation
  change j + 1 = i at relation
  subst i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (((regrade D g orderG).matrix_chain_complex (gradeRank g t)).d (j + 1) j
      (coordinates.chainsEquiv orderF orderG (j + 1) t x)).val =
    (coordinates.chainsEquiv orderF orderG j t
      (((regrade C f orderF).matrix_chain_complex (gradeRank f t)).d (j + 1) j x)).val
  simp only [FilteredBoundary.matrix_chain_complex_d_val, chainsEquiv_val]
  exact coordinates.mulVec_permute x.val

/-- Changing the enumeration preserves the chain diagram and all inclusions.

Math Workspace anchor: h-68d75661e2e39544 -/
def chainIso (orderF : Monotone f) (orderG : Monotone g) :
    realFilteredChains C f orderF ≅ realFilteredChains D g orderG :=
  NatIso.ofComponents (coordinates.chainIsoAt orderF orderG) (by
    intro r s h
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have leF : gradeRank f r ≤ gradeRank f s := gradeRank_mono f (leOfHom h)
    have leG : gradeRank g r ≤ gradeRank g s := gradeRank_mono g (leOfHom h)
    change (coordinates.chainsEquiv orderF orderG k s
        (((regrade C f orderF).matrix_chain_transition _ _ leF).f k x)).val =
      (((regrade D g orderG).matrix_chain_transition _ _ leG).f k
        (coordinates.chainsEquiv orderF orderG k r x)).val
    simp only [chainsEquiv_val, FilteredBoundary.matrix_chain_transition_f_val])

/-- The resulting natural comparison of the actual ordinary persistence modules.

Math Workspace anchor: h-68d75661e2e39544 -/
def homologyIso (orderF : Monotone f) (orderG : Monotone g) (k : ℕ) :
    realFilteredHomology C f orderF k ≅ realFilteredHomology D g orderG k :=
  Functor.isoWhiskerRight (coordinates.chainIso orderF orderG) _

end CoordinateChange

end

end MathLibrary.Topology.Persistence.Stability
