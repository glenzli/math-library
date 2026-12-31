import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory
open MeasureTheory Set
open scoped BigOperators

/-- The actual half-open unit cube as a subset of d-dimensional real coordinate space.
Math Workspace anchor: h-e93e81eb26d45ab3 -/
def halfOpenUnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Ico (0:ℝ) 1)

/-- The actual standard integer lattice embedded coordinatewise.
Math Workspace anchor: h-e93e81eb26d45ab3 -/
def standardIntegerLattice (d : ℕ) : Set (Fin d → ℝ) :=
  {u | ∃ k : Fin d → ℤ, ∀ i, u i=(k i:ℝ)}

/-- Real Lebesgue volume equals one, the absolute determinant of the actual
identity generator matrix. The counterexample is bounded and measurable.
Math Workspace anchor: h-e93e81eb26d45ab3 -/
theorem unit_cube_volume_covolume (d : ℕ) :
    volume (halfOpenUnitCube d)=1 ∧
    |(1:Matrix (Fin d) (Fin d) ℝ).det|=1 ∧
    MeasurableSet (halfOpenUnitCube d) ∧ Bornology.IsBounded (halfOpenUnitCube d) := by
  refine ⟨?_,by simp,?_,?_⟩
  · unfold halfOpenUnitCube
    rw [Real.volume_pi_Ico]
    simp
  · exact MeasurableSet.univ_pi fun _=>measurableSet_Ico
  · have hcompact : IsCompact (Set.pi (Set.univ : Set (Fin d)) (fun _=>Icc (0:ℝ) 1)) :=
      isCompact_univ_pi fun _=>isCompact_Icc
    apply hcompact.isBounded.subset
    intro x hx i hi
    exact ⟨(hx i hi).1,(hx i hi).2.le⟩

/-- Distinct points in the true half-open cube cannot differ by any standard
integer lattice vector: every integer coordinate difference lies in (-1,1).
Math Workspace anchor: h-e93e81eb26d45ab3 -/
theorem half_open_unit_cube_difference (d : ℕ) (x y : Fin d → ℝ)
    (hx : x∈halfOpenUnitCube d) (hy : y∈halfOpenUnitCube d) :
    x-y∈standardIntegerLattice d ↔ x=y := by
  constructor
  · rintro ⟨k,hk⟩
    funext i
    have hxi := hx i (mem_univ i)
    have hyi := hy i (mem_univ i)
    have hl : (-1:ℝ)<(k i:ℝ) := by
      have h := hk i
      change x i-y i=(k i:ℝ) at h
      linarith [hxi.1,hxi.2,hyi.1,hyi.2]
    have hu : (k i:ℝ)<1 := by
      have h := hk i
      change x i-y i=(k i:ℝ) at h
      linarith [hxi.1,hxi.2,hyi.1,hyi.2]
    have hl' : (-1:ℤ)<k i := by exact_mod_cast hl
    have hu' : k i<1 := by exact_mod_cast hu
    have hk0 : k i=0 := by omega
    have h := hk i
    change x i-y i=(k i:ℝ) at h
    rw [hk0,Int.cast_zero] at h
    linarith
  · intro h
    subst y
    exact ⟨0,fun i=>by simp⟩

/-- At every point of the half-open unit cube the actual set of translation
witnesses is exactly the zero integer vector, hence its multiplicity is one.
Math Workspace anchor: h-e93e81eb26d45ab3 -/
theorem half_open_cube_translation_multiplicity (d : ℕ) (y : Fin d → ℝ)
    (hy : y∈halfOpenUnitCube d) :
    let S := {k : Fin d → ℤ | (fun i => y i+(k i:ℝ))∈halfOpenUnitCube d}
    S={0} ∧ S.ncard=1 := by
  dsimp only
  let S : Set (Fin d→ℤ) := {k | (fun i=>y i+(k i:ℝ))∈halfOpenUnitCube d}
  have hS : S={0} := by
    ext k
    constructor
    · intro hk
      let x : Fin d→ℝ := fun i=>y i+(k i:ℝ)
      have hx : x∈halfOpenUnitCube d := hk
      have hd : x-y∈standardIntegerLattice d := ⟨k,fun i=>by dsimp [x]; ring⟩
      have hxy := (half_open_unit_cube_difference d x y hx hy).mp hd
      apply mem_singleton_iff.mpr
      funext i
      have he := congrFun hxy i
      change y i+(k i:ℝ)=y i at he
      have hi : (k i:ℝ)=0 := by linarith
      exact_mod_cast hi
    · intro hk
      have hk0 : k=0 := mem_singleton_iff.mp hk
      subst k
      simpa [S] using hy
  change S={0} ∧ S.ncard=1
  exact ⟨hS,by rw [hS]; simp⟩

end MathLibrary.ClassicalNumberTheory
