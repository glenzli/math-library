import MathLibrary.Analysis.SmoothSard.SardFlatHigherTaylor

open Set

namespace MathLibrary.Analysis

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The critical points of a mapping in a domain, expressed by failure of surjectivity of
the derivative. In the Euclidean target this is precisely rank less than its dimension. -/
def sardCriticalSet (F : E → G) (U : Set E) : Set E :=
  {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}

/-- The first flat set consists of exactly the points of the domain with zero derivative. -/
theorem sardFlatSet_one_eq (F : E → G) (U : Set E) :
    sardFlatSet F U 1 = {x ∈ U | fderiv ℝ F x = 0} := by
  ext x
  constructor
  · rintro ⟨hx, hJet⟩
    refine ⟨hx, ContinuousLinearMap.ext (fun v ↦ ?_)⟩
    rw [← iteratedFDeriv_one_apply (m := fun _ ↦ v), hJet 1 Nat.one_pos le_rfl]
    rfl
  · rintro ⟨hx, hDF⟩
    refine ⟨hx, fun j hj hj₁ ↦ ?_⟩
    obtain rfl : j = 1 := by omega
    ext1 v
    rw [iteratedFDeriv_one_apply, hDF]
    rfl

theorem sardFlatSet_antitone (F : E → G) (U : Set E) : Antitone (sardFlatSet F U) :=
  fun _ _ h _ hx ↦ ⟨hx.1, fun j hj hj' ↦ hx.2 j hj (hj'.trans h)⟩

/-- Every positive-order flat stratum consists of critical points when the target
is nontrivial. -/
theorem sardFlatSet_subset_critical [Nontrivial G] (F : E → G) (U : Set E)
    {j : ℕ} (hj : 0 < j) : sardFlatSet F U j ⊆ sardCriticalSet F U := by
  intro x hx
  have hx₁ : x ∈ sardFlatSet F U 1 :=
    sardFlatSet_antitone F U (Nat.succ_le_of_lt hj) hx
  rw [sardFlatSet_one_eq] at hx₁
  refine ⟨hx₁.1, ?_⟩
  rw [hx₁.2]
  intro h
  obtain ⟨y, hy⟩ := exists_ne (0 : G)
  obtain ⟨_, hEq⟩ := h y
  exact hy (by simpa using hEq.symm)

/-- The critical set is the union of its nonzero-derivative part, the strict flat
strata for orders 1 through `k - 1`, and its last flat set.

Math Workspace anchor: h-caf2cb3bba55a910
-/
theorem sardCriticalSet_decomposition [Nontrivial G] (F : E → G) (U : Set E)
    {k : ℕ} (hk : 0 < k) :
    sardCriticalSet F U =
      ((sardCriticalSet F U ∩ {x | fderiv ℝ F x ≠ 0}) ∪
        (⋃ j : Fin (k - 1), sardFlatSet F U (j.val + 1) \ sardFlatSet F U (j.val + 2))) ∪
      sardFlatSet F U k := by
  classical
  ext x
  constructor
  · intro hx
    by_cases hDF : fderiv ℝ F x = 0
    · have hx₁ : x ∈ sardFlatSet F U 1 := by rw [sardFlatSet_one_eq]; exact ⟨hx.1, hDF⟩
      by_cases hxk : x ∈ sardFlatSet F U k
      · exact Or.inr hxk
      · have hk₁ : 1 < k := by
          by_contra! h
          obtain rfl : k = 1 := by omega
          exact hxk hx₁
        have hExit : ∃ j : ℕ, 1 < j ∧ x ∉ sardFlatSet F U j := ⟨k, hk₁, hxk⟩
        let t := Nat.find hExit
        have ht : 1 < t ∧ x ∉ sardFlatSet F U t := Nat.find_spec hExit
        have htk : t ≤ k := Nat.find_min' hExit ⟨hk₁, hxk⟩
        have hPrev : x ∈ sardFlatSet F U (t - 1) := by
          by_cases ht₂ : t = 2
          · simpa [ht₂] using hx₁
          · by_contra hNot
            have hMin : t ≤ t - 1 := Nat.find_min' hExit ⟨by omega, hNot⟩
            omega
        let j : Fin (k - 1) := ⟨t - 2, by omega⟩
        refine Or.inl (Or.inr (mem_iUnion.2 ⟨j, ?_⟩))
        change x ∈ sardFlatSet F U (t - 2 + 1) \ sardFlatSet F U (t - 2 + 2)
        rw [show t - 2 + 1 = t - 1 by omega, show t - 2 + 2 = t by omega]
        exact ⟨hPrev, ht.2⟩
    · exact Or.inl (Or.inl ⟨hx, hDF⟩)
  · rintro ((hPositive | hStrict) | hLast)
    · exact hPositive.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hStrict
      exact sardFlatSet_subset_critical F U (Nat.zero_lt_succ j.val) hj.1
    · exact sardFlatSet_subset_critical F U hk hLast

end MathLibrary.Analysis
