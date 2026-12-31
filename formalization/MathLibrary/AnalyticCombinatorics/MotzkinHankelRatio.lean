import MathLibrary.AnalyticCombinatorics.MotzkinHankelOrthogonality

namespace MathLibrary.AnalyticCombinatorics
open Matrix Finset
open scoped BigOperators
noncomputable section

/-- The actual Hankel determinant is the product of genuine squared norms,
including the empty determinant. This form is equivalent to (30.7). Math Workspace anchor: h-b856d1d3766e6321 -/
theorem motzkinHankel_det_normProduct (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (N:ℕ) :
    (motzkinHankel a b N).det=∏ j∈range N,motzkinJacobiNorm b j := by
  cases N with
  | zero=>simp
  | succ h=>
    rw [motzkinHankel_det a b hb (h+1),motzkinJacobiNorm_prod b h]
    simp [Nat.succ_sub_succ_eq_sub]

/-- Actual Hankel determinants are positive, so the quotient in the
textbook is defined for every n≥1, including the n=1 endpoint. Math Workspace anchor: h-b856d1d3766e6321 -/
theorem motzkinHankel_det_pos (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (n:ℕ) : 0<(motzkinHankel a b n).det := by
  rw [motzkinHankel_det_normProduct a b hb n]
  exact Finset.prod_pos fun j _=>motzkinJacobiNorm_pos b hb j

/-- Math Workspace anchor: h-b856d1d3766e6321 -/
theorem motzkinHankel_det_succ (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (n:ℕ) :
    (motzkinHankel a b (n+1)).det=
      (motzkinHankel a b n).det*motzkinJacobiNorm b n := by
  rw [motzkinHankel_det_normProduct a b hb (n+1),
    motzkinHankel_det_normProduct a b hb n,Finset.prod_range_succ]

/-- The recurrence weights are recovered from the actual Hankel
determinants by the exact ratio in the independent paragraph after
Theorem 30.3. No measure representation has been assumed. Math Workspace anchor: h-b856d1d3766e6321 -/
theorem motzkinHankel_weight_ratio (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (n:ℕ) (hn:1≤n) :
    b n=(motzkinHankel a b (n+1)).det*
      (motzkinHankel a b (n-1)).det/((motzkinHankel a b n).det)^2 := by
  cases n with
  | zero=>omega
  | succ k=>
    change b (k+1)=(motzkinHankel a b (k+2)).det*
      (motzkinHankel a b k).det/((motzkinHankel a b (k+1)).det)^2
    have hne:((motzkinHankel a b (k+1)).det)^2≠0 :=
      pow_ne_zero _ (motzkinHankel_det_pos a b hb (k+1)).ne'
    apply (eq_div_iff hne).2
    rw [motzkinHankel_det_succ a b hb (k+1),motzkinJacobiNorm_succ b k,
      motzkinHankel_det_succ a b hb k]
    ring

end
end MathLibrary.AnalyticCombinatorics
