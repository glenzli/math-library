import MathLibrary.NetworkFlow.FiniteNetwork
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*}

/-- The column for an arc contributes one unit at its tail and minus one at its head.

Math Workspace anchor: h-6afcad85902387a9 -/
def incidenceMatrix [DecidableEq V] (G : Network V E) : Matrix V E ℤ :=
  fun v e => (if G.tail e = v then 1 else 0) - (if G.head e = v then 1 else 0)

private theorem sum_vertex_indicator {k : ℕ} {f : Fin k → V}
    (hf : f.Injective) [DecidableEq V] (v : V) :
    (∑ i, (if v = f i then 1 else 0 : ℤ)) = if v ∈ Set.range f then 1 else 0 := by
  classical
  by_cases hv : v ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hv
    simp [hf.eq_iff]
  · rw [if_neg hv]
    exact Finset.sum_eq_zero fun i _ => if_neg fun h => hv ⟨i, h.symm⟩

private theorem incidence_column [DecidableEq V] (G : Network V E) {k : ℕ}
    {f : Fin k → V} (hf : f.Injective) (e : E) :
    (∑ i, G.incidenceMatrix (f i) e) = 0 ∨
      ∃ (i : Fin k) (s : SignType), (fun j => G.incidenceMatrix (f j) e) =
        Pi.single i (s : ℤ) := by
  classical
  have hsum : (∑ i, G.incidenceMatrix (f i) e) =
      (if G.tail e ∈ Set.range f then 1 else 0) -
        (if G.head e ∈ Set.range f then 1 else 0) := by
    simp only [incidenceMatrix, Finset.sum_sub_distrib, sum_vertex_indicator hf]
  by_cases ht : G.tail e ∈ Set.range f <;> by_cases hh : G.head e ∈ Set.range f
  · left; simp [hsum, ht, hh]
  · right
    obtain ⟨i, hi⟩ := ht
    refine ⟨i, 1, ?_⟩
    funext j
    have hj : G.head e ≠ f j := fun h => hh ⟨j, h.symm⟩
    simp [incidenceMatrix, ← hi, hf.eq_iff, hj, Pi.single_apply, eq_comm]
  · right
    obtain ⟨i, hi⟩ := hh
    refine ⟨i, -1, ?_⟩
    funext j
    have hj : G.tail e ≠ f j := fun h => ht ⟨j, h.symm⟩
    simp only [incidenceMatrix, ← hi, hf.eq_iff, hj, if_false, zero_sub,
      Pi.single_apply, SignType.coe_neg, SignType.coe_one, eq_comm]
    split <;> rfl
  · left; simp [hsum, ht, hh]

/-- Every square minor of the directed incidence matrix has determinant zero or a unit sign.

Math Workspace anchor: h-6afcad85902387a9 -/
theorem incidenceMatrix_isTotallyUnimodular [DecidableEq V] (G : Network V E) :
    G.incidenceMatrix.IsTotallyUnimodular := by
  classical
  intro k
  induction k with
  | zero =>
    intro f g _ _
    exact ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    let M := G.incidenceMatrix.submatrix f g
    change M.det ∈ Set.range SignType.cast
    by_cases hzero : ∀ j, (∑ i, M i j) = 0
    · have hrows : ∑ i, M i = 0 := by
        funext j
        simpa using hzero j
      have hdependent : ¬ LinearIndependent ℤ M := by
        intro hi
        have h := Fintype.linearIndependent_iff.mp hi (fun _ => 1) (by simpa using hrows) 0
        exact one_ne_zero h
      exact ⟨0, (Matrix.det_eq_zero_of_not_linearIndependent_rows hdependent).symm⟩
    · push Not at hzero
      obtain ⟨j, hj⟩ := hzero
      obtain ⟨i, s, hs⟩ := (G.incidence_column hf (g j)).resolve_left hj
      have hcol (a : Fin (k + 1)) : M a j = (Pi.single i (s : ℤ) : Fin (k + 1) → ℤ) a :=
        congrFun hs a
      rw [Matrix.det_succ_column, Fintype.sum_eq_single i]
      · rw [hcol, Pi.single_eq_same]
        change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
        refine mul_mem (mul_mem (pow_mem ?_ _) ⟨s, rfl⟩) ?_
        · exact ⟨-1, by simp⟩
        · exact ih (f ∘ i.succAbove) (g ∘ j.succAbove)
            (hf.comp (Fin.succAbove_right_injective))
            (hg.comp (Fin.succAbove_right_injective))
      · intro a ha
        simp [hcol, ha]

private theorem signed_rows_isTotallyUnimodular {R S C : Type*} (A : Matrix R C ℤ)
    (hA : A.IsTotallyUnimodular) (row : S → R) (sign : S → SignType) :
    Matrix.IsTotallyUnimodular (fun i j => (sign i : ℤ) * A (row i) j : Matrix S C ℤ) := by
  classical
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  have hmatrix :
      Matrix.submatrix (fun i j => (sign i : ℤ) * A (row i) j : Matrix S C ℤ) f g =
        Matrix.diagonal (fun i => (sign (f i) : ℤ)) * A.submatrix (row ∘ f) g := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal]
  change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
  refine mul_mem ?_ (hA k (row ∘ f) g)
  refine ⟨∏ i, sign (f i), ?_⟩
  change SignType.castHom.toMonoidHom (∏ i, sign (f i)) = _
  rw [map_prod]
  rfl

/-- The coefficient rows for divergence equalities and lower and upper arc bounds.

Math Workspace anchor: h-6afcad85902387a9 -/
def boundedIncidenceMatrix [DecidableEq V] [DecidableEq E] (G : Network V E) :
    Matrix ((V ⊕ V) ⊕ (E ⊕ E)) E ℤ :=
  Matrix.fromRows (Matrix.fromRows G.incidenceMatrix (-G.incidenceMatrix))
    (Matrix.fromRows 1 (-1))

/-- Casting the incidence matrix to the reals gives exactly the network's divergence map.

Math Workspace anchor: h-6afcad85902387a9 -/
theorem incidenceMatrix_mulVec_eq_divergence [DecidableEq V] [Fintype E]
    (G : Network V E) (f : E → ℝ) :
    (G.incidenceMatrix.map (Int.castRingHom ℝ)).mulVec f = G.divergence f := by
  funext v
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, incidenceMatrix,
    divergence, outflow, inflow, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;> simp [ht, hh]

/-- All minors of the complete coefficient matrix with rows B, -B, I and -I are unimodular.

Math Workspace anchor: h-6afcad85902387a9 -/
theorem boundedIncidenceMatrix_isTotallyUnimodular [DecidableEq V] [DecidableEq E]
    (G : Network V E) : G.boundedIncidenceMatrix.IsTotallyUnimodular := by
  have hrows : (Matrix.fromRows G.incidenceMatrix (-G.incidenceMatrix)).IsTotallyUnimodular := by
    convert signed_rows_isTotallyUnimodular G.incidenceMatrix
      G.incidenceMatrix_isTotallyUnimodular (Sum.elim id id)
      (Sum.elim (fun _ => 1) (fun _ => -1)) using 1
    ext i j
    cases i <;> simp
  apply hrows.fromRows_unitlike
  intro _ i
  cases i with
  | inl e =>
    refine ⟨e, 1, ?_⟩
    funext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  | inr e =>
    refine ⟨e, -1, ?_⟩
    funext j
    change (-((1 : Matrix E E ℤ) e j)) = (Pi.single e ((-1 : SignType) : ℤ) : E → ℤ) j
    simp only [Matrix.one_apply, Pi.single_apply, SignType.coe_neg, SignType.coe_one, eq_comm]
    split <;> rfl

end MathLibrary.NetworkFlow.Network
