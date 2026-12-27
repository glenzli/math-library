import MathLibrary.Topology.PseudocompactGDelta
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Regular closed subspaces of pseudocompact spaces
-/

open Set Filter Topology TopologicalSpace Function
open MathLibrary.Topology.PseudocompactGDelta

namespace MathLibrary.Topology.PseudocompactRegularClosed

/-- Math Workspace anchor: h-b59d341d63fb7824
The closure of an open subset of a completely regular pseudocompact space
is pseudocompact in its actual subspace topology. -/
theorem pseudocompact_closure_of_isOpen {X : Type*}
    [TopologicalSpace X] [CompletelyRegularSpace X] (hp : Pseudocompact X)
    {U : Set X} (hU : IsOpen U) :
    Pseudocompact (↥(closure U)) := by
  classical
  intro f hf
  by_contra h
  push Not at h
  let V (n : ℕ) : Set (closure U) := {x | (n : ℝ) < |f x|}
  have hVopen (n : ℕ) : IsOpen (V n) :=
    isOpen_lt continuous_const hf.abs
  have hVne (n : ℕ) : (V n).Nonempty := h n
  have hO (n : ℕ) : ∃ O : Set X, IsOpen O ∧
      (Subtype.val : (↥(closure U)) → X) ⁻¹' O = V n :=
    isOpen_induced_iff.mp (hVopen n)
  choose O hOo hOeq using hO
  let W (n : ℕ) : Set X := O n ∩ U
  have hWopen (n : ℕ) : IsOpen (W n) := (hOo n).inter hU
  have hWne (n : ℕ) : (W n).Nonempty := by
    obtain ⟨x, hx⟩ := hVne n
    have hxO : x.val ∈ O n := by
      change x ∈ Subtype.val ⁻¹' O n
      rwa [hOeq n]
    exact mem_closure_iff.mp x.property (O n) (hOo n) hxO
  have hWlf : LocallyFinite W := by
    intro x
    by_cases hx : x ∈ closure U
    · let z : (↥(closure U)) := ⟨x, hx⟩
      let T : Set (closure U) := {y | |f y| < |f z| + 1}
      have hTo : IsOpen T := isOpen_lt hf.abs continuous_const
      obtain ⟨P, hPo, hPeq⟩ := isOpen_induced_iff.mp hTo
      have hzT : z ∈ T := by
        change |f z| < |f z| + 1
        linarith
      have hxP : x ∈ P := by
        change z ∈ Subtype.val ⁻¹' P
        rwa [hPeq]
      obtain ⟨N, hN⟩ := exists_nat_gt (|f z| + 1)
      refine ⟨P, hPo.mem_nhds hxP, (Set.finite_Iio N).subset ?_⟩
      intro n hn
      obtain ⟨y, hyW, hyP⟩ := hn
      have hyU : y ∈ U := hyW.2
      let w : (↥(closure U)) := ⟨y, subset_closure hyU⟩
      have hwT : w ∈ T := by
        rw [← hPeq]
        exact hyP
      have hwV : w ∈ V n := by
        rw [← hOeq n]
        exact hyW.1
      change |f w| < |f z| + 1 at hwT
      change (n : ℝ) < |f w| at hwV
      change n < N
      exact_mod_cast (show (n : ℝ) < (N : ℝ) by linarith)
    · refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx, ?_⟩
      have he : {n | (W n ∩ (closure U)ᶜ).Nonempty} = ∅ := by
        ext n
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨y, hyW, hycl⟩
        exact hycl (subset_closure hyW.2)
      rw [he]
      exact finite_empty
  choose x hx using hWne
  have hbump (n : ℕ) :=
    CompletelyRegularSpace.completely_regular_isOpen (x n) (W n) (hWopen n) (hx n)
  choose g hgcont hgzero hgone using hbump
  let b (n : ℕ) (y : X) : ℝ := ((n : ℝ) + 1) * (1 - (g n y : ℝ))
  have hbcont (n : ℕ) : Continuous (b n) :=
    continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp (hgcont n)))
  have hbnn (n : ℕ) (y : X) : 0 ≤ b n y := by
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (g n y).2.2
  have hbW (n : ℕ) : support (b n) ⊆ W n := by
    intro y hy
    by_contra hnot
    exact hy (by simp [b, hgone n hnot])
  have hblf : LocallyFinite (fun n => support (b n)) := hWlf.subset hbW
  let B : X → ℝ := fun y => ∑ᶠ n, b n y
  have hB : Continuous B := continuous_finsum hbcont hblf
  obtain ⟨M, hM⟩ := hp B hB
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hbs : (support (fun j => b j (x n))).Finite := hblf.point_finite (x n)
  have hlarge : b n (x n) ≤ B (x n) :=
    single_le_finsum n hbs (fun j => hbnn j (x n))
  have hpoint : b n (x n) = (n : ℝ) + 1 := by simp [b, hgzero n]
  have hbound : B (x n) ≤ M := (le_abs_self _).trans (hM (x n))
  rw [hpoint] at hlarge
  linarith

/-- Math Workspace anchor: h-b59d341d63fb7824
In particular any regular closed subset, expressed by closure of its
interior, is pseudocompact in the subspace topology. -/
theorem pseudocompact_of_regularClosed {X : Type*}
    [TopologicalSpace X] [CompletelyRegularSpace X] (hp : Pseudocompact X)
    {F : Set X} (hF : closure (interior F) = F) : Pseudocompact (↥F) := by
  rw [← hF]
  exact pseudocompact_closure_of_isOpen hp isOpen_interior

end MathLibrary.Topology.PseudocompactRegularClosed
