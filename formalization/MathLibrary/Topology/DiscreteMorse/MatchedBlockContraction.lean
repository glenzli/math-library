import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Integral quotient contraction for a paired boundary block

The underlying module can be the direct sum of the degrees of a chain complex.
This module checks the differential and homotopy identities on that module.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.DiscreteMorse

variable {R M Q : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

section

variable (d : M →ₗ[R] M) (P : Submodule R M) (q : M →ₗ[R] Q) (B : P ≃ₗ[R] Q)

/-- The subcomplex spanned by matched upper cells and their actual boundaries.

Math Workspace anchor: h-327d3e48821dddc5 -/
def matchedBoundarySubmodule : Submodule R M := P ⊔ P.map d

/-- Project the lower coordinates and invert the actual matched block.

Math Workspace anchor: h-327d3e48821dddc5 -/
def matchedHomotopy : M →ₗ[R] M := P.subtype.comp (B.symm.toLinearMap.comp q)

/-- The chain projection associated to the matched block homotopy.

Math Workspace anchor: h-327d3e48821dddc5 -/
def matchedProjector : M →ₗ[R] M :=
  LinearMap.id - d.comp (matchedHomotopy P q B) - (matchedHomotopy P q B).comp d

theorem matchedHomotopy_on_paired (q_zero : ∀ p : P, q p = 0) (p : P) :
    matchedHomotopy P q B p = 0 := by
  simp [matchedHomotopy, q_zero]

theorem matchedHomotopy_on_boundary (matched_block : ∀ p : P, q (d p) = B p) (p : P) :
    matchedHomotopy P q B (d p) = p := by
  change (B.symm (q (d p)) : P).val = p.val
  rw [matched_block, B.symm_apply_apply]

/-- Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedProjector_commutes (square_zero : ∀ x, d (d x) = 0) (x : M) :
    d (matchedProjector d P q B x) = matchedProjector d P q B (d x) := by
  change d (x - d (matchedHomotopy P q B x) - matchedHomotopy P q B (d x)) =
    d x - d (matchedHomotopy P q B (d x)) - matchedHomotopy P q B (d (d x))
  simp [map_sub, square_zero]

/-- Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedProjector_homotopy_identity (x : M) :
    matchedProjector d P q B x + d (matchedHomotopy P q B x) + matchedHomotopy P q B (d x) = x := by
  change (x - d (matchedHomotopy P q B x) - matchedHomotopy P q B (d x)) +
    d (matchedHomotopy P q B x) + matchedHomotopy P q B (d x) = x
  abel

/-- The chain projection annihilates both generators and boundaries of the matched pairs.

Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedProjector_kills_matched (square_zero : ∀ x, d (d x) = 0)
    (q_zero : ∀ p : P, q p = 0) (matched_block : ∀ p : P, q (d p) = B p) :
    matchedBoundarySubmodule d P ≤ LinearMap.ker (matchedProjector d P q B) := by
  apply sup_le
  · intro x mem
    rw [LinearMap.mem_ker]
    let p : P := ⟨x, mem⟩
    change (p : M) - d (matchedHomotopy P q B p) - matchedHomotopy P q B (d p) = 0
    rw [matchedHomotopy_on_paired P q B q_zero, map_zero, sub_zero,
      matchedHomotopy_on_boundary d P q B matched_block, sub_self]
  · intro x mem
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp mem
    rw [LinearMap.mem_ker]
    let p : P := ⟨y, hy⟩
    change d (p : M) - d (matchedHomotopy P q B (d p)) - matchedHomotopy P q B (d (d p)) = 0
    rw [matchedHomotopy_on_boundary d P q B matched_block, square_zero, map_zero, sub_self, sub_zero]

/-- The quotient differential is induced by the original differential.

Math Workspace anchor: h-327d3e48821dddc5 -/
def matchedQuotientDifferential (square_zero : ∀ x, d (d x) = 0) :
    M ⧸ matchedBoundarySubmodule d P →ₗ[R] M ⧸ matchedBoundarySubmodule d P :=
  (matchedBoundarySubmodule d P).mapQ (matchedBoundarySubmodule d P) d (by
    apply sup_le
    · intro x mem
      exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x, mem, rfl⟩)
    · intro x mem
      obtain ⟨p, member, rfl⟩ := Submodule.mem_map.mp mem
      change d (d p) ∈ matchedBoundarySubmodule d P
      rw [square_zero]
      exact Submodule.zero_mem _)

/-- The differential on the actual quotient still squares to zero.

Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedQuotientDifferential_square (square_zero : ∀ x, d (d x) = 0)
    (x : M ⧸ matchedBoundarySubmodule d P) :
    matchedQuotientDifferential d P square_zero (matchedQuotientDifferential d P square_zero x) = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (matchedBoundarySubmodule d P) x
  change (matchedBoundarySubmodule d P).mkQ (d (d y)) = 0
  rw [square_zero, map_zero]

/-- The original differential and matched quotient projection intertwine.

Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedQuotient_projection_chain (square_zero : ∀ x, d (d x) = 0) (x : M) :
    matchedQuotientDifferential d P square_zero ((matchedBoundarySubmodule d P).mkQ x) =
      (matchedBoundarySubmodule d P).mkQ (d x) :=
  rfl

/-- On the matched submodule the displayed homotopy contracts the identity.

Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedBoundarySubmodule_contracted (square_zero : ∀ x, d (d x) = 0)
    (q_zero : ∀ p : P, q p = 0) (matched_block : ∀ p : P, q (d p) = B p)
    (x : matchedBoundarySubmodule d P) :
    d (matchedHomotopy P q B x) + matchedHomotopy P q B (d x) = x := by
  have zero := LinearMap.mem_ker.mp
    (matchedProjector_kills_matched d P q B square_zero q_zero matched_block x.property)
  simpa only [zero, zero_add] using matchedProjector_homotopy_identity d P q B x.val

/-- The actual lift from the matched quotient factors the chain projection.

Math Workspace anchor: h-327d3e48821dddc5 -/
def matchedQuotientInclusion (square_zero : ∀ x, d (d x) = 0)
    (q_zero : ∀ p : P, q p = 0) (matched_block : ∀ p : P, q (d p) = B p) :
    M ⧸ matchedBoundarySubmodule d P →ₗ[R] M :=
  (matchedBoundarySubmodule d P).liftQ (matchedProjector d P q B)
    (matchedProjector_kills_matched d P q B square_zero q_zero matched_block)

private theorem projector_modulo_matched (x : M) :
    (matchedBoundarySubmodule d P).mkQ (matchedProjector d P q B x) =
      (matchedBoundarySubmodule d P).mkQ x := by
  apply (Submodule.Quotient.eq _).mpr
  change (x - d (matchedHomotopy P q B x) - matchedHomotopy P q B (d x)) - x ∈
    matchedBoundarySubmodule d P
  have h_mem (y : M) : matchedHomotopy P q B y ∈ P := (B.symm (q y)).property
  have dh_mem : d (matchedHomotopy P q B x) ∈ P.map d :=
    Submodule.mem_map.mpr ⟨_, h_mem x, rfl⟩
  have equal : (x - d (matchedHomotopy P q B x) - matchedHomotopy P q B (d x)) - x =
      -d (matchedHomotopy P q B x) - matchedHomotopy P q B (d x) := by abel
  rw [equal]
  exact (matchedBoundarySubmodule d P).sub_mem
    ((matchedBoundarySubmodule d P).neg_mem (Submodule.mem_sup_right dh_mem))
    (Submodule.mem_sup_left (h_mem (d x)))

/-- The quotient projection followed by its lift is the chain projection.

Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedQuotient_inclusion_projection (square_zero : ∀ x, d (d x) = 0)
    (q_zero : ∀ p : P, q p = 0) (matched_block : ∀ p : P, q (d p) = B p) :
    (matchedQuotientInclusion d P q B square_zero q_zero matched_block).comp
      (matchedBoundarySubmodule d P).mkQ = matchedProjector d P q B :=
  Submodule.liftQ_mkQ _ _ _

/-- The lift followed by the quotient projection is the identity on the actual quotient.

Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedQuotient_projection_inclusion (square_zero : ∀ x, d (d x) = 0)
    (q_zero : ∀ p : P, q p = 0) (matched_block : ∀ p : P, q (d p) = B p)
    (x : M ⧸ matchedBoundarySubmodule d P) :
    (matchedBoundarySubmodule d P).mkQ
      (matchedQuotientInclusion d P q B square_zero q_zero matched_block x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (matchedBoundarySubmodule d P) x
  exact projector_modulo_matched d P q B y

/-- The lift intertwines the quotient differential with the original differential.

Math Workspace anchor: h-327d3e48821dddc5 -/
theorem matchedQuotient_inclusion_chain (square_zero : ∀ x, d (d x) = 0)
    (q_zero : ∀ p : P, q p = 0) (matched_block : ∀ p : P, q (d p) = B p)
    (x : M ⧸ matchedBoundarySubmodule d P) :
    d (matchedQuotientInclusion d P q B square_zero q_zero matched_block x) =
      matchedQuotientInclusion d P q B square_zero q_zero matched_block
        (matchedQuotientDifferential d P square_zero x) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (matchedBoundarySubmodule d P) x
  exact matchedProjector_commutes d P q B square_zero y

end

end MathLibrary.Topology.DiscreteMorse
