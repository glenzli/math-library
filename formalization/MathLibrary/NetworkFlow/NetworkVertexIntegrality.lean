import MathLibrary.NetworkFlow.CostCertificates
import MathLibrary.NetworkFlow.IncidenceUnimodularity
import MathLibrary.NetworkFlow.IntegralPolyhedronVertices

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Network V E)

/-- Integer balance, upper-bound and lower-bound entries in the order B, -B, I, -I.

Math Workspace anchor: h-8bebecb5ade0613b -/
def boundedIncidenceRhs (lower upper : E → ℤ) (supply : V → ℤ) :
    ((V ⊕ V) ⊕ (E ⊕ E)) → ℤ :=
  Sum.elim (Sum.elim supply (-supply)) (Sum.elim upper (-lower))

/-- The block inequalities encode precisely the original vertex balances and every arc bound.

Math Workspace anchor: h-8bebecb5ade0613b -/
theorem mem_bounded_incidence_feasibleSet_iff (lower upper : E → ℤ) (supply : V → ℤ)
    (f : E → ℝ) :
    f ∈ InequalityPolyhedron.feasibleSet G.boundedIncidenceMatrix
      (boundedIncidenceRhs lower upper supply) ↔
    G.FeasibleDemandFlow (fun e => (lower e : ℝ)) (fun e => (upper e : ℝ))
      (fun v => (supply v : ℝ)) f := by
  have hbalance (v : V) :
      (G.boundedIncidenceMatrix.map (Int.castRingHom ℝ)).mulVec f (.inl (.inl v)) =
        G.divergence f v :=
    congrFun (G.incidenceMatrix_mulVec_eq_divergence f) v
  have hbalanceNeg (v : V) :
      (G.boundedIncidenceMatrix.map (Int.castRingHom ℝ)).mulVec f (.inl (.inr v)) =
        -G.divergence f v := by
    rw [← hbalance]
    simp [Matrix.mulVec, dotProduct, boundedIncidenceMatrix, Finset.sum_neg_distrib]
  have hub (e : E) :
      (G.boundedIncidenceMatrix.map (Int.castRingHom ℝ)).mulVec f (.inr (.inl e)) = f e := by
    change (∑ j, (Int.castRingHom ℝ) ((1 : Matrix E E ℤ) e j) * f j) = f e
    simp [Matrix.one_apply, ite_mul]
  have hlb (e : E) :
      (G.boundedIncidenceMatrix.map (Int.castRingHom ℝ)).mulVec f (.inr (.inr e)) = -f e := by
    change (∑ j, (Int.castRingHom ℝ) (-((1 : Matrix E E ℤ) e j)) * f j) = -f e
    simp [Matrix.one_apply, ite_mul, Finset.sum_neg_distrib]
  simp only [InequalityPolyhedron.feasibleSet, Set.mem_setOf_eq, FeasibleDemandFlow]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro e
      have hlo := h (.inr (.inr e))
      have hhi := h (.inr (.inl e))
      rw [hlb] at hlo
      rw [hub] at hhi
      exact ⟨by simpa [boundedIncidenceRhs] using hlo, by simpa [boundedIncidenceRhs] using hhi⟩
    · intro v
      have hp := h (.inl (.inl v))
      have hn := h (.inl (.inr v))
      rw [hbalance] at hp
      rw [hbalanceNeg] at hn
      exact le_antisymm (by simpa [boundedIncidenceRhs] using hp)
        (by simpa [boundedIncidenceRhs] using hn)
  · intro ⟨hc, hb⟩ i
    cases i with
    | inl branch =>
      cases branch with
      | inl v =>
        rw [hbalance]
        simp [boundedIncidenceRhs, hb v]
      | inr v =>
        rw [hbalanceNeg]
        simp [boundedIncidenceRhs, hb v]
    | inr branch =>
      cases branch with
      | inl e =>
        rw [hub]
        exact (hc e).2
      | inr e =>
        rw [hlb]
        simpa [boundedIncidenceRhs] using neg_le_neg (hc e).1

/-- Every vertex of the actual bounded flow polytope with integer data is an integer flow.

Math Workspace anchor: h-8bebecb5ade0613b -/
theorem bounded_flow_vertex_integral [Fintype V] (lower upper : E → ℤ) (supply : V → ℤ) {f : E → ℝ}
    (hf : f ∈ ({x | G.FeasibleDemandFlow (fun e => (lower e : ℝ)) (fun e => (upper e : ℝ))
      (fun v => (supply v : ℝ)) x}).extremePoints ℝ) :
    ∃ z : E → ℤ, ∀ e, (z e : ℝ) = f e := by
  have hset :
      InequalityPolyhedron.feasibleSet G.boundedIncidenceMatrix
        (boundedIncidenceRhs lower upper supply) =
      {x | G.FeasibleDemandFlow (fun e => (lower e : ℝ)) (fun e => (upper e : ℝ))
        (fun v => (supply v : ℝ)) x} := by
    ext x
    exact G.mem_bounded_incidence_feasibleSet_iff lower upper supply x
  exact InequalityPolyhedron.extreme_point_integral G.boundedIncidenceMatrix
    (boundedIncidenceRhs lower upper supply) G.boundedIncidenceMatrix_isTotallyUnimodular (hset ▸ hf)

end MathLibrary.NetworkFlow.Network
