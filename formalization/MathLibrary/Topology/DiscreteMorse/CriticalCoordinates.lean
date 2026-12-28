import MathLibrary.Topology.DiscreteMorse.MatchedBlockContraction

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.DiscreteMorse

variable {R M Q E : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [AddCommGroup E] [Module R E]

variable (d : M →ₗ[R] M) (P : Submodule R M) (q : M →ₗ[R] Q) (B : P ≃ₗ[R] Q)
  (c : M →ₗ[R] E) (j : E →ₗ[R] M)

private def removeMatchedCoordinates : M →ₗ[R] M :=
  LinearMap.id - d.comp (matchedHomotopy P q B)

/-- The coordinates of a class after eliminating its matched lower coordinates.

Math Workspace anchor: h-6e7dad943d1cd877 -/
def quotientCriticalCoordinates (q_zero : ∀ p : P, q p = 0)
    (c_zero : ∀ p : P, c p = 0) (matched_block : ∀ p : P, q (d p) = B p) :
    M ⧸ matchedBoundarySubmodule d P →ₗ[R] E :=
  (matchedBoundarySubmodule d P).liftQ (c.comp (removeMatchedCoordinates d P q B)) (by
    apply sup_le
    · intro x mem
      rw [LinearMap.mem_ker]
      let p : P := ⟨x, mem⟩
      change c ((p : M) - d (matchedHomotopy P q B p)) = 0
      rw [matchedHomotopy_on_paired P q B q_zero, map_zero, sub_zero, c_zero]
    · intro x mem
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp mem
      rw [LinearMap.mem_ker]
      let paired : P := ⟨p, hp⟩
      change c (d (paired : M) - d (matchedHomotopy P q B (d paired))) = 0
      rw [matchedHomotopy_on_boundary d P q B matched_block, sub_self, map_zero])

/-- Critical representatives give a linear equivalence with the actual matched quotient.
The splitting is expressed by the coordinate projections and their common kernel.

Math Workspace anchor: h-6e7dad943d1cd877 -/
def criticalCoordinatesEquiv (q_zero : ∀ p : P, q p = 0)
    (c_zero : ∀ p : P, c p = 0) (matched_block : ∀ p : P, q (d p) = B p)
    (q_critical : ∀ e, q (j e) = 0) (c_critical : ∀ e, c (j e) = e)
    (common_kernel : ∀ x, q x = 0 → c x = 0 → x ∈ P) :
    E ≃ₗ[R] M ⧸ matchedBoundarySubmodule d P where
  toLinearMap := (matchedBoundarySubmodule d P).mkQ.comp j
  invFun := quotientCriticalCoordinates d P q B c q_zero c_zero matched_block
  left_inv e := by
    change c (j e - d (matchedHomotopy P q B (j e))) = e
    simp [matchedHomotopy, q_critical, c_critical]
  right_inv z := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (matchedBoundarySubmodule d P) z
    let h := matchedHomotopy P q B
    let y := x - d (h x)
    change (matchedBoundarySubmodule d P).mkQ (j (c y)) =
      (matchedBoundarySubmodule d P).mkQ x
    have q_dh : q (d (h x)) = q x := by
      change q (d (B.symm (q x) : P)) = q x
      rw [matched_block, B.apply_symm_apply]
    have q_y : q y = 0 := by
      simp [y, q_dh]
    have in_p : y - j (c y) ∈ P := by
      apply common_kernel
      · simp [q_y, q_critical]
      · simp [c_critical]
    have in_dp : d (h x) ∈ P.map d :=
      Submodule.mem_map.mpr ⟨_, (B.symm (q x)).property, rfl⟩
    symm
    apply (Submodule.Quotient.eq _).mpr
    have sum_eq : x - j (c y) = (y - j (c y)) + d (h x) := by
      dsimp [y]
      abel
    rw [sum_eq]
    exact (matchedBoundarySubmodule d P).add_mem
      (Submodule.mem_sup_left in_p) (Submodule.mem_sup_right in_dp)

/-- In critical coordinates, the induced differential is the Schur-complement expression.

Math Workspace anchor: h-6e7dad943d1cd877 -/
theorem criticalCoordinates_differential (square_zero : ∀ x, d (d x) = 0)
    (q_zero : ∀ p : P, q p = 0) (c_zero : ∀ p : P, c p = 0)
    (matched_block : ∀ p : P, q (d p) = B p)
    (q_critical : ∀ e, q (j e) = 0) (c_critical : ∀ e, c (j e) = e)
    (common_kernel : ∀ x, q x = 0 → c x = 0 → x ∈ P) (e : E) :
    let coordinates := criticalCoordinatesEquiv d P q B c j
      q_zero c_zero matched_block q_critical c_critical common_kernel
    coordinates.symm (matchedQuotientDifferential d P square_zero (coordinates e)) =
      c (d (j e)) - c (d (matchedHomotopy P q B (d (j e)))) := by
  change c (d (j e) - d (matchedHomotopy P q B (d (j e)))) = _
  exact map_sub c _ _

end MathLibrary.Topology.DiscreteMorse
