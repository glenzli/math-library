import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.Pi

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/--
The extended-real supremum of a linear functional on a set.
Math Workspace anchor: h-03819e69d889a66c
-/
def supportValue (S : Set E) (f : E →ₗ[ℝ] ℝ) : EReal :=
  sSup ((fun x => (f x : EReal)) '' S)

/--
The coordinate functional with direction `u` in the real coordinate space.
Math Workspace anchor: h-03819e69d889a66c
-/
def directionalEvaluation {d : ℕ} (u : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, u i • LinearMap.proj i

/--
The coordinate functional has the dot-product values from the definition.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem directionalEvaluation_apply {d : ℕ} (u x : Fin d → ℝ) :
    directionalEvaluation u x = ∑ i, u i * x i := by
  simp [directionalEvaluation, smul_eq_mul]

/--
A nonzero direction gives a nonzero coordinate functional.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem directionalEvaluation_eq_zero_iff {d : ℕ} (u : Fin d → ℝ) :
    directionalEvaluation u = 0 ↔ u = 0 := by
  classical
  constructor
  · intro h
    funext i
    have hi := LinearMap.congr_fun h (Pi.single i 1)
    simpa [directionalEvaluation_apply, Pi.single_apply, mul_ite, eq_comm] using hi
  · rintro rfl
    ext x
    simp [directionalEvaluation_apply]

/--
Each value on the set is below the support value.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem le_supportValue {S : Set E} {x : E} (f : E →ₗ[ℝ] ℝ) (hx : x ∈ S) :
    (f x : EReal) ≤ supportValue S f :=
  le_sSup ⟨x, hx, rfl⟩

/--
On a nonempty set the support value is real or positive infinity.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem supportValue_ne_bot {S : Set E} (hS : S.Nonempty) (f : E →ₗ[ℝ] ℝ) :
    supportValue S f ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hS
  exact ((EReal.bot_lt_coe (f x)).trans_le (le_supportValue f hx)).ne'

/--
A real number bounds the support value exactly when it bounds the functional on the set.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem supportValue_le_coe_iff {S : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} :
    supportValue S f ≤ (c : EReal) ↔ ∀ x ∈ S, f x ≤ c := by
  constructor
  · intro h x hx
    exact EReal.coe_le_coe_iff.mp ((le_supportValue f hx).trans h)
  · intro h
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe (h x hx)

/--
An attained upper bound gives the support value.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem supportValue_eq_of_isGreatest {S : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ}
    (h : IsGreatest (f '' S) c) : supportValue S f = (c : EReal) := by
  refine le_antisymm (supportValue_le_coe_iff.mpr fun x hx => h.2 ⟨x, hx, rfl⟩) ?_
  obtain ⟨x, hx, rfl⟩ := h.1
  exact le_supportValue f hx

/--
The zero direction has support value zero on a nonempty set.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem supportValue_zero {S : Set E} (hS : S.Nonempty) : supportValue S (0 : E →ₗ[ℝ] ℝ) = 0 := by
  obtain ⟨x, hx⟩ := hS
  refine le_antisymm (supportValue_le_coe_iff.mpr ?_) ?_
  · simp
  · exact le_supportValue (0 : E →ₗ[ℝ] ℝ) hx

/--
The level `f = c` supports `S` when its direction is nonzero and it attains the support value.
Math Workspace anchor: h-03819e69d889a66c
-/
def IsSupportingHyperplane (S : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  f ≠ 0 ∧ supportValue S f = (c : EReal) ∧ (S ∩ {x | f x = c}).Nonempty

/--
A supporting level meets the set and bounds it on the indicated side.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem supportingHyperplane_side {S : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ}
    (h : IsSupportingHyperplane S f c) :
    S ⊆ {x | f x ≤ c} ∧ (S ∩ {x | f x = c}).Nonempty :=
  ⟨fun x hx => supportValue_le_coe_iff.mp h.2.1.le x hx, h.2.2⟩

/--
The zero functional cannot define a supporting hyperplane.
Math Workspace anchor: h-03819e69d889a66c
-/
theorem not_supportingHyperplane_zero (S : Set E) (c : ℝ) :
    ¬ IsSupportingHyperplane S (0 : E →ₗ[ℝ] ℝ) c := fun h => h.1 rfl

/--
Taking the convex hull preserves the extended-real support value.
Math Workspace anchor: h-1c25380f8ee8ac70
-/
theorem supportValue_convexHull {S : Set E} (hS : S.Nonempty) (f : E →ₗ[ℝ] ℝ) :
    supportValue (convexHull ℝ S) f = supportValue S f := by
  refine le_antisymm ?_ ?_
  · by_cases htop : supportValue S f = ⊤
    · rw [htop]
      exact le_top
    · let c := (supportValue S f).toReal
      have hc : (c : EReal) = supportValue S f := EReal.coe_toReal htop (supportValue_ne_bot hS f)
      have hub := supportValue_le_coe_iff.mp hc.ge
      rw [← hc]
      exact supportValue_le_coe_iff.mpr (convexHull_min (fun x hx => hub x hx)
        ((convex_Iic c).linear_preimage f))
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_supportValue f (subset_convexHull ℝ S hx)

/--
A continuous linear functional on a nonempty compact set has a finite attained support value.
Math Workspace anchor: h-1c25380f8ee8ac70
-/
theorem supportValue_compact [TopologicalSpace E] {S : Set E} (hS : S.Nonempty)
    (hcompact : IsCompact S) {f : E →ₗ[ℝ] ℝ} (hf : Continuous f) :
    ∃ x ∈ S, supportValue S f = (f x : EReal) ∧ ∀ y ∈ S, f y ≤ f x := by
  obtain ⟨c, hc⟩ := (hcompact.image hf).exists_isGreatest (hS.image f)
  obtain ⟨x, hx, rfl⟩ := hc.1
  exact ⟨x, hx, supportValue_eq_of_isGreatest hc, fun y hy => hc.2 ⟨y, hy, rfl⟩⟩

/--
Points of the hull attaining an upper bound are generated by points attaining it in the set.
Math Workspace anchor: h-1c25380f8ee8ac70
-/
theorem convexHull_level_eq {S : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ}
    (hc : ∀ x ∈ S, f x ≤ c) :
    {x ∈ convexHull ℝ S | f x = c} = convexHull ℝ {x ∈ S | f x = c} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxc⟩
    obtain ⟨ι, _, z, w, hz, _, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hgap (i : ι) : 0 ≤ w i * (c - f (z i)) :=
      mul_nonneg (hw i).le (sub_nonneg.mpr (hc _ (hz (mem_range_self i))))
    have hvalue : ∑ i, w i * f (z i) = c := by
      calc
        _ = f (∑ i, w i • z i) := by simp [map_sum, smul_eq_mul]
        _ = c := (congrArg f hx).trans hxc
    have hzero : ∑ i, w i * (c - f (z i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hsum, one_mul, hvalue, sub_self]
    refine mem_convexHull_of_exists_fintype w z (fun i => (hw i).le) hsum ?_ hx
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hgap j)).mp hzero i
      (Finset.mem_univ i)
    exact ⟨hz (mem_range_self i), (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')).symm⟩
  · intro x hx
    refine ⟨convexHull_mono (fun _ h => h.1) hx, ?_⟩
    exact convexHull_min (fun _ h => h.2) ((convex_singleton c).linear_preimage f) hx

/--
For a nonempty finite family, the support value is the maximum of the vertex evaluations.
Math Workspace anchor: h-1c25380f8ee8ac70
-/
theorem supportValue_finite_family {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → E)
    (f : E →ₗ[ℝ] ℝ) :
    let c := Finset.univ.sup' Finset.univ_nonempty (fun i => f (v i))
    supportValue (convexHull ℝ (range v)) f = (c : EReal) ∧
      {x ∈ convexHull ℝ (range v) | f x = c} = convexHull ℝ {x ∈ range v | f x = c} := by
  dsimp only
  let c := Finset.univ.sup' Finset.univ_nonempty (fun i => f (v i))
  have hc : ∀ x ∈ range v, f x ≤ c := by
    rintro _ ⟨i, rfl⟩
    exact Finset.le_sup' (fun j => f (v j)) (Finset.mem_univ i)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => f (v j))
  have hgreatest : IsGreatest (f '' range v) c := by
    refine ⟨⟨v i, mem_range_self i, hi.symm⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hc x hx
  exact ⟨(supportValue_convexHull ⟨v i, mem_range_self i⟩ f).trans
    (supportValue_eq_of_isGreatest hgreatest), convexHull_level_eq hc⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
