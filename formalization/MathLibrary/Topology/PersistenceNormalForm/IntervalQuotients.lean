import MathLibrary.Topology.Persistence.IntervalRanks
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Homology quotients of paired interval blocks

In a fixed homology degree, the adapted basis leaves one coordinate for
each birth, and a boundary for each death that has entered the filtration.
-/

namespace MathLibrary.Topology.Persistence

variable {ι K : Type*} [Field K]

abbrev Born (birth : ι → ℕ) (t : ℕ) :=
  {i // birth i ≤ t}

abbrev Dead (death : ι → WithTop ℕ) (t : ℕ) :=
  {i // death i ≤ (t : WithTop ℕ)}

noncomputable section

/-- The normalized boundary at a threshold inserts a death coefficient
in the corresponding birth coordinate. -/
def paired_boundary (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) :
    (Dead death t → K) →ₗ[K] (Born birth t → K) := by
  classical
  exact
    { toFun := fun v i => if h : death i.1 ≤ (t : WithTop ℕ) then v ⟨i.1, h⟩ else 0
      map_add' := fun v w => by
        funext i
        by_cases h : death i.1 ≤ (t : WithTop ℕ) <;> simp [h]
      map_smul' := fun a v => by
        funext i
        by_cases h : death i.1 ≤ (t : WithTop ℕ) <;> simp [h] }

/-- Read the birth coordinates whose matching deaths are still absent. -/
def restrict_alive (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) :
    (Born birth t → K) →ₗ[K] Slice K birth death t where
  toFun v i := v ⟨i.1, i.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Math Workspace anchor: h-330615c100765273
The boundaries equal the kernel of restriction to the active intervals. -/
theorem range_paired_boundary (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) :
    (paired_boundary (K := K) birth death t).range = (restrict_alive birth death t).ker := by
  classical
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    change restrict_alive birth death t (paired_boundary (K := K) birth death t w) = 0
    funext i
    have h : ¬death i.1 ≤ (t : WithTop ℕ) := not_le_of_gt i.2.2
    simp [restrict_alive, paired_boundary, h]
  · intro hv
    refine ⟨fun i => if h : birth i.1 ≤ t then v ⟨i.1, h⟩ else 0, ?_⟩
    funext i
    by_cases h : death i.1 ≤ (t : WithTop ℕ)
    · simp [paired_boundary, h, i.2]
    · have ha : alive birth death t i.1 := ⟨i.2, lt_of_not_ge h⟩
      have hv0 : restrict_alive birth death t v = 0 := hv
      have hz : v i = 0 := congrFun hv0 ⟨i.1, ha⟩
      simp [paired_boundary, h, hz]

private def scale_death_coordinates (death : ι → WithTop ℕ) (t : ℕ) (weight : ι → K) :
    (Dead death t → K) →ₗ[K] (Dead death t → K) where
  toFun v i := weight i.1 * v i
  map_add' v w := by
    funext i
    exact mul_add (weight i.1) (v i) (w i)
  map_smul' a v := by
    funext i
    change weight i.1 * (a * v i) = a * (weight i.1 * v i)
    rw [← mul_assoc, mul_comm (weight i.1) a, mul_assoc]

/-- Math Workspace anchor: h-330615c100765273
Nonzero coefficients of the paired boundaries give the same boundary
subspace as coefficients one. -/
theorem weighted_paired_boundary_range (birth : ι → ℕ) (death : ι → WithTop ℕ)
    (t : ℕ) (weight : ι → K) (nonzero : ∀ i, weight i ≠ 0) :
    ((paired_boundary birth death t).comp (scale_death_coordinates death t weight)).range =
      (paired_boundary (K := K) birth death t).range := by
  have hsurj : Function.Surjective (scale_death_coordinates death t weight) := by
    intro v
    refine ⟨fun i => (weight i.1)⁻¹ * v i, ?_⟩
    funext i
    change weight i.1 * ((weight i.1)⁻¹ * v i) = v i
    rw [← mul_assoc, mul_inv_cancel₀ (nonzero i.1), one_mul]
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]

theorem restrict_alive_surjective (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) :
    Function.Surjective (restrict_alive (K := K) birth death t) := by
  classical
  intro v
  refine ⟨fun i => if h : (t : WithTop ℕ) < death i.1 then v ⟨i.1, i.2, h⟩ else 0, ?_⟩
  funext i
  simp [restrict_alive, i.2.2]

abbrev PairedHomology (K : Type*) [Field K] (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) :=
  ((Born birth t → K) ⧸ (paired_boundary (K := K) birth death t).range)

/-- Math Workspace anchor: h-330615c100765273
Quotienting the birth coordinates by the entered boundaries gives
exactly the active interval coordinates. -/
def paired_homology_equiv (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ) :
    PairedHomology K birth death t ≃ₗ[K] Slice K birth death t :=
  (Submodule.quotEquivOfEq _ _ (range_paired_boundary birth death t)).trans
    ((restrict_alive birth death t).quotKerEquivOfSurjective
      (restrict_alive_surjective birth death t))

@[simp] theorem paired_homology_equiv_mk (birth : ι → ℕ) (death : ι → WithTop ℕ) (t : ℕ)
    (v : Born birth t → K) :
    paired_homology_equiv (K := K) birth death t (Submodule.Quotient.mk v) =
      restrict_alive birth death t v := by
  simp [paired_homology_equiv]

/-- Increasing the threshold extends birth coordinates by zero. -/
def birth_transition (birth : ι → ℕ) (r s : ℕ) :
    (Born birth r → K) →ₗ[K] (Born birth s → K) := by
  classical
  exact
    { toFun := fun v i => if h : birth i.1 ≤ r then v ⟨i.1, h⟩ else 0
      map_add' := fun v w => by
        funext i
        by_cases h : birth i.1 ≤ r <;> simp [h]
      map_smul' := fun a v => by
        funext i
        by_cases h : birth i.1 ≤ r <;> simp [h] }

theorem restrict_alive_natural (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) (hrs : r ≤ s) :
    (restrict_alive (K := K) birth death s).comp (birth_transition birth r s) =
      (transition birth death r s).comp (restrict_alive birth death r) := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  have hd : (r : WithTop ℕ) < death i.1 :=
    lt_of_le_of_lt (by exact_mod_cast hrs) i.2.2
  by_cases hb : birth i.1 ≤ r
  · have ha : alive birth death r i.1 := ⟨hb, hd⟩
    simp [restrict_alive, transition, birth_transition, hb, ha]
  · have ha : ¬alive birth death r i.1 := fun h => hb h.1
    simp [restrict_alive, transition, birth_transition, hb, ha]

private theorem birth_transition_maps_boundaries (birth : ι → ℕ) (death : ι → WithTop ℕ)
    (r s : ℕ) (hrs : r ≤ s) :
    (paired_boundary (K := K) birth death r).range ≤
      Submodule.comap (birth_transition birth r s) (paired_boundary birth death s).range := by
  intro v hv
  have h0 : restrict_alive (K := K) birth death r v = 0 := by
    rw [range_paired_boundary] at hv
    exact hv
  have hz : restrict_alive (K := K) birth death s (birth_transition birth r s v) = 0 := by
    calc
      _ = transition birth death r s (restrict_alive birth death r v) :=
        DFunLike.congr_fun (restrict_alive_natural birth death r s hrs) v
      _ = 0 := by rw [h0, map_zero]
  have hmem : birth_transition (K := K) birth r s v ∈
      (restrict_alive birth death s).ker := LinearMap.mem_ker.mpr hz
  rw [← range_paired_boundary] at hmem
  exact hmem

/-- Math Workspace anchor: h-330615c100765273
The filtration map descends to the quotient by the entered boundaries. -/
def paired_homology_transition (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ)
    (hrs : r ≤ s) : PairedHomology K birth death r →ₗ[K] PairedHomology K birth death s := by
  let p : Submodule K (Born birth r → K) := (paired_boundary (K := K) birth death r).range
  let q : Submodule K (Born birth s → K) := (paired_boundary (K := K) birth death s).range
  let f : (Born birth r → K) →ₗ[K] (Born birth s → K) := birth_transition (K := K) birth r s
  have h : p ≤ Submodule.comap f q := birth_transition_maps_boundaries (K := K) birth death r s hrs
  change (Born birth r → K) ⧸ p →ₗ[K] (Born birth s → K) ⧸ q
  exact Submodule.mapQ p q f h

@[simp] theorem paired_homology_transition_mk (birth : ι → ℕ) (death : ι → WithTop ℕ)
    (r s : ℕ) (hrs : r ≤ s) (v : Born birth r → K) :
    paired_homology_transition (K := K) birth death r s hrs (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (birth_transition birth r s v) := rfl

/-- Math Workspace anchor: h-330615c100765273
The quotient isomorphisms intertwine the induced maps on homology
with the interval structure maps. -/
theorem paired_homology_natural (birth : ι → ℕ) (death : ι → WithTop ℕ) (r s : ℕ) (hrs : r ≤ s)
    (x : PairedHomology K birth death r) :
    paired_homology_equiv (K := K) birth death s
      (paired_homology_transition (K := K) birth death r s hrs x) =
      transition birth death r s (paired_homology_equiv (K := K) birth death r x) := by
  refine Submodule.Quotient.induction_on _ x fun v => ?_
  rw [paired_homology_transition_mk, paired_homology_equiv_mk, paired_homology_equiv_mk]
  exact DFunLike.congr_fun (restrict_alive_natural birth death r s hrs) v

/-- Math Workspace anchor: h-330615c100765273
An interval with equal endpoints supplies no active coordinate at any threshold. -/
theorem equal_endpoints_never_alive (birth : ι → ℕ) (death : ι → WithTop ℕ)
    (i : ι) (t : ℕ) (h : death i = (birth i : WithTop ℕ)) :
    ¬alive birth death t i := by
  intro ha
  have hb : (birth i : WithTop ℕ) ≤ (t : WithTop ℕ) := by exact_mod_cast ha.1
  exact not_lt_of_ge hb (h ▸ ha.2)

end

end MathLibrary.Topology.Persistence
