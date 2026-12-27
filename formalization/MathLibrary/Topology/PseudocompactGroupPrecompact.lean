import MathLibrary.Topology.PseudocompactGDelta
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Completely regular pseudocompact topological groups are precompact
-/

open Set Filter Topology TopologicalSpace Function
open scoped Pointwise

namespace MathLibrary.Topology.PseudocompactGroupPrecompact

open PseudocompactGDelta

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem left_cover [CompletelyRegularSpace G] (hp : Pseudocompact G)
    {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    ∃ F : Finset G, ∀ g : G, ∃ a ∈ F, a⁻¹ * g ∈ U := by
  classical
  by_contra h
  push Not at h
  choose next hnext using h
  let S : ℕ → Finset G := Nat.rec ∅ (fun _ s => insert (next s) s)
  let x (n : ℕ) := next (S n)
  have hSm : Monotone S := monotone_nat_of_le_succ fun n => Finset.subset_insert (next (S n)) (S n)
  have hxmem (i : ℕ) : x i ∈ S (i+1) := Finset.mem_insert_self _ _
  have hsep (i j : ℕ) (hij : i < j) : (x i)⁻¹ * x j ∉ U :=
    hnext (S j) (x i) (hSm (Nat.succ_le_of_lt hij) (hxmem i))
  obtain ⟨W, hWo, hW1, hWW⟩ := exists_open_nhds_one_mul_subset (ho.mem_nhds h1)
  obtain ⟨P, hPo, hP1, hPP⟩ := exists_open_nhds_one_mul_subset (hWo.mem_nhds hW1)
  let V : Set G := P ∩ P⁻¹
  have hVo : IsOpen V := hPo.inter hPo.inv
  have hV1 : (1 : G) ∈ V := ⟨hP1, by simpa using hP1⟩
  have hVinv {z : G} (hz : z ∈ V) : z⁻¹ ∈ V := by
    exact ⟨Set.mem_inv.mp hz.2, Set.mem_inv.mpr (by simpa using hz.1)⟩
  have hVV : V * V ⊆ W := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hPP (Set.mul_mem_mul ha.1 hb.1)
  let N (g : G) : Set G := {y | g⁻¹ * y ∈ V}
  have hNo (g : G) : IsOpen (N g) :=
    hVo.preimage (continuous_const_mul g⁻¹)
  have hNg (g : G) : g ∈ N g := by simpa [N] using hV1
  have hmatch (g a : G) (ha : (N a ∩ N g).Nonempty) :
      a⁻¹ * g ∈ W ∧ g⁻¹ * a ∈ W := by
    obtain ⟨y, hyA, hyG⟩ := ha
    change a⁻¹ * y ∈ V at hyA
    change g⁻¹ * y ∈ V at hyG
    constructor
    · have hm := hVV (Set.mul_mem_mul hyA (hVinv hyG))
      rwa [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc y y⁻¹, mul_inv_cancel, one_mul] at hm
    · have hm := hVV (Set.mul_mem_mul hyG (hVinv hyA))
      rwa [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc y y⁻¹, mul_inv_cancel, one_mul] at hm
  have hlf : LocallyFinite (fun i => N (x i)) := by
    intro g
    refine ⟨N g, (hNo g).mem_nhds (hNg g), ?_⟩
    apply Set.Subsingleton.finite
    intro i hi j hj
    have no_lt (i j : ℕ) (hi : (N (x i) ∩ N g).Nonempty)
        (hj : (N (x j) ∩ N g).Nonempty) (hij : i < j) : False := by
      have hwi := (hmatch g (x i) hi).1
      have hwj := (hmatch g (x j) hj).2
      have hu := hWW (Set.mul_mem_mul hwi hwj)
      rw [mul_assoc, ← mul_assoc g g⁻¹, mul_inv_cancel, one_mul] at hu
      exact hsep i j hij hu
    rcases lt_trichotomy i j with hij | he | hji
    · exact (no_lt i j hi hj hij).elim
    · exact he
    · exact (no_lt j i hj hi hji).elim
  obtain ⟨b, hbcont, hbzero, hbone⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen (1 : G) V hVo hV1
  let f (n : ℕ) (y : G) : ℝ := ((n : ℝ) + 1) * (1 - (b ((x n)⁻¹ * y) : ℝ))
  have hfcont (n : ℕ) : Continuous (f n) :=
    continuous_const.mul (continuous_const.sub
      (continuous_subtype_val.comp (hbcont.comp (continuous_const_mul (x n)⁻¹))))
  have hfnn (n : ℕ) (y : G) : 0 ≤ f n y := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (b ((x n)⁻¹ * y)).2.2
  have hfN (n : ℕ) : support (f n) ⊆ N (x n) := by
    intro y hy
    by_contra hnot
    change (x n)⁻¹ * y ∉ V at hnot
    have he := hbone hnot
    exact hy (by simp [f, he])
  have hflf : LocallyFinite (fun n => support (f n)) := hlf.subset hfN
  let T : G → ℝ := fun y => ∑ᶠ n, f n y
  have hT : Continuous T := continuous_finsum hfcont hflf
  obtain ⟨M, hM⟩ := hp T hT
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hfs : (support (fun j => f j (x n))).Finite := hflf.point_finite (x n)
  have hlarge : f n (x n) ≤ T (x n) := single_le_finsum n hfs (fun j => hfnn j (x n))
  have hpoint : f n (x n) = (n : ℝ) + 1 := by simp [f, hbzero]
  have hbound : T (x n) ≤ M := (le_abs_self _).trans (hM (x n))
  rw [hpoint] at hlarge
  linarith

/-- Math Workspace anchor: h-5c54762f9cbe2a0b
A completely regular pseudocompact topological group is precompact:
every open identity neighborhood has finite left and right translate covers.
No commutativity or separate Hausdorff assumption is needed. -/
theorem pseudocompact_group_precompact [CompletelyRegularSpace G] (hp : Pseudocompact G)
    {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    (∃ F : Finset G, (F : Set G) * U = univ) ∧
    (∃ H : Finset G, U * (H : Set G) = univ) := by
  classical
  obtain ⟨F, hF⟩ := left_cover hp ho h1
  obtain ⟨H, hH⟩ := left_cover hp ho.inv (by simpa using h1)
  constructor
  · refine ⟨F, eq_univ_iff_forall.mpr fun g => ?_⟩
    obtain ⟨a, ha, hU⟩ := hF g
    exact ⟨a, ha, a⁻¹ * g, hU, by simp⟩
  · refine ⟨H.image Inv.inv, eq_univ_iff_forall.mpr fun g => ?_⟩
    obtain ⟨a, ha, hUi⟩ := hH g⁻¹
    have hU : g * a ∈ U := by
      have hh := Set.mem_inv.mp hUi
      simpa [mul_inv_rev] using hh
    exact ⟨g * a, hU, a⁻¹, Finset.mem_image_of_mem _ ha, by simp⟩

end MathLibrary.Topology.PseudocompactGroupPrecompact
