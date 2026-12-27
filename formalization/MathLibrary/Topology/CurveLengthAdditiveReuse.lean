import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Mathlib reuse: abstract metric curve length is additive on adjacent intervals

The extended variation on an interval is the supremum of its finite
path sums. Existing Mathlib theorems give both the strict finite
partition formulation and additivity, including infinite length.
-/

open Set
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

-- The exact extended-nonnegative-real additivity, with both endpoints allowed.
example (γ : ℝ → X) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    eVariationOn γ (Icc a b) =
      eVariationOn γ (Icc a c) + eVariationOn γ (Icc c b) := by
  simpa only [univ_inter] using
    (eVariationOn.Icc_add_Icc γ (s := univ) hac hcb (mem_univ c)).symm

-- The zero-length singleton convention.
example (γ : ℝ → X) (a : ℝ) : eVariationOn γ (Icc a a) = 0 := by
  rw [Icc_self, eVariationOn.subsingleton γ subsingleton_singleton]

-- Strict finite increasing points give the same supremum.
example (γ : ℝ → X) (a b : ℝ) :
    eVariationOn γ (Icc a b) =
      ⨆ p : (n : ℕ) × { u : ℕ → ℝ // StrictMonoOn u (Iic n) ∧
        ∀ i ∈ Iic n, u i ∈ Icc a b },
        ∑ i ∈ Finset.range p.1, edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)) :=
  eVariationOn.eVariationOn_eq_strictMonoOn γ (Icc a b)

-- The textbook's exact finite STRICT endpoint partitions, not just points
-- in the interval. The usual zero-length singleton case is also included.
example (γ : ℝ → X) {a b : ℝ} (hab : a ≤ b) :
    eVariationOn γ (Icc a b) =
      ⨆ p : (n : ℕ) × {u : ℕ → ℝ // StrictMonoOn u (Iic n) ∧
        (∀ i ∈ Iic n, u i ∈ Icc a b) ∧ u 0 = a ∧ u n = b},
        ∑ i ∈ Finset.range p.1, edist (γ (p.2.1 (i + 1))) (γ (p.2.1 i)) := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n,u,hu,hmem⟩
    let l : ℕ := if u 0 = a then 0 else 1
    let r : ℕ := if u n = b then 0 else 1
    have hl : l ≤ 1 := by simp [l]; split <;> omega
    have hr : r ≤ 1 := by simp [r]; split <;> omega
    have hla (h : 0 < l) : a < u 0 := by
      have h0 := (hmem 0 (by simp)).1
      by_contra! h
      have he : u 0 = a := le_antisymm h h0
      simp [l,he] at ‹0 < l›
    have hrb (h : 0 < r) : u n < b := by
      have hn := (hmem n (by simp)).2
      by_contra! h
      have he : u n = b := le_antisymm hn h
      simp [r,he] at ‹0 < r›
    let v : ℕ → ℝ := fun i => if i < l then a else if i ≤ l+n then u (i-l) else b
    have hv : StrictMonoOn v (Iic (l+n+r)) := by
      intro i hi j hj hij
      dsimp [v]
      by_cases hi0 : i < l
      · rw [if_pos hi0]
        have hj0 : ¬ j < l := by omega
        rw [if_neg hj0]
        split
        · exact (hla (by omega)).trans_le (hu.monotoneOn (by simp) (by simp; omega) (by omega))
        · exact (hla (by omega)).trans_le (hmem 0 (by simp)).2
      · rw [if_neg hi0, if_neg (show ¬ j < l by omega)]
        by_cases hj' : j ≤ l+n
        · rw [if_pos (show i ≤ l+n by omega), if_pos hj']
          exact hu (by simp; omega) (by simp; omega) (by omega)
        · have hjbound : j ≤ l+n+r := hj
          have hile : i ≤ l+n := by omega
          rw [if_neg hj', if_pos hile]
          have hrpos : 0 < r := by omega
          exact (hu.monotoneOn (by simp; omega) (by simp) (by omega)).trans_lt (hrb hrpos)
    have hvmem (i : ℕ) (hi : i ∈ Iic (l+n+r)) : v i ∈ Icc a b := by
      dsimp [v]
      split
      · exact ⟨le_rfl,hab⟩
      · split
        · apply hmem; simp; omega
        · exact ⟨hab,le_rfl⟩
    have hv0 : v 0 = a := by
      by_cases he : u 0 = a <;> simp [v,l,he]
    have hvlast : v (l+n+r) = b := by
      by_cases he : u n = b
      · simp [v,r,he]
      · simp [v,r,he,show ¬ l+n+1 < l by omega]
    refine le_iSup_of_le ⟨l+n+r, v, hv, hvmem, hv0, hvlast⟩ ?_
    have hsum :
        (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) =
        ∑ i ∈ Finset.range n, edist (γ (v (l + i + 1))) (γ (v (l + i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp [v, show ¬ l+i+1 < l by omega, show ¬ l+i < l by omega,
        show l+i+1 ≤ l+n by omega, show l+i ≤ l+n by omega,
        show l+i+1-l = i+1 by omega]
    rw [hsum]
    change (∑ i ∈ Finset.range n, edist (γ (v (l+i+1))) (γ (v (l+i)))) ≤
      ∑ i ∈ Finset.range (l+n+r), edist (γ (v (i+1))) (γ (v i))
    rw [Finset.sum_range_add, Finset.sum_range_add]
    exact le_trans le_add_self le_self_add
  · apply iSup_le
    rintro ⟨n,u,hu,hmem,_,_⟩
    exact le_iSup_of_le ⟨n,u,hu,hmem⟩ le_rfl

-- These finite extended-distance sums are exactly the ordinary real
-- metric sums inserted in the extended nonnegative reals.
example (γ : ℝ → X) (u : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, dist (γ (u i)) (γ (u (i + 1)))) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply Finset.sum_congr rfl
  intro i _
  rw [edist_dist, dist_comm]

-- A curve defined only on the closed interval has a harmless ambient
-- extension agreeing on every actual parameter, with the same splitting.
example {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (γ : Icc a b → X) :
    ∃ f : ℝ → X, (∀ t : Icc a b, f t = γ t) ∧
      eVariationOn f (Icc a b) =
        eVariationOn f (Icc a c) + eVariationOn f (Icc c b) := by
  classical
  let f (x : ℝ) := if hx : x ∈ Icc a b then γ ⟨x, hx⟩ else γ ⟨a, le_rfl, hac.trans hcb⟩
  refine ⟨f, fun t => ?_, ?_⟩
  · dsimp only [f]
    rw [dif_pos t.property]
  · simpa only [univ_inter] using
      (eVariationOn.Icc_add_Icc f (s := univ) hac hcb (mem_univ c)).symm
