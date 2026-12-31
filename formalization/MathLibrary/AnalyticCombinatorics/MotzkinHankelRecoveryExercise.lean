import MathLibrary.AnalyticCombinatorics.MotzkinHankelRatio

namespace MathLibrary.AnalyticCombinatorics
open Matrix Finset
open scoped BigOperators
noncomputable section

/-- Recover the three actual descending-step weights from the actual
successive Hankel determinants stipulated by Exercise 31.4. Math Workspace anchor: h-30ca5e09f01d7c8a -/
theorem motzkinHankelRecovery_values (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1))
    (h0:(motzkinHankel a b 0).det=1)
    (h1:(motzkinHankel a b 1).det=1)
    (h2:(motzkinHankel a b 2).det=2)
    (h3:(motzkinHankel a b 3).det=12)
    (h4:(motzkinHankel a b 4).det=360) :
    b 1=2 ∧ b 2=3 ∧ b 3=5 := by
  constructor
  · calc
      b 1=(motzkinHankel a b 2).det*(motzkinHankel a b 0).det/
          ((motzkinHankel a b 1).det)^2 :=
        motzkinHankel_weight_ratio a b hb 1 (by omega)
      _=2:=by rw [h2,h0,h1]; norm_num
  constructor
  · calc
      b 2=(motzkinHankel a b 3).det*(motzkinHankel a b 1).det/
          ((motzkinHankel a b 2).det)^2 :=
        motzkinHankel_weight_ratio a b hb 2 (by omega)
      _=3:=by rw [h3,h1,h2]; norm_num
  · calc
      b 3=(motzkinHankel a b 4).det*(motzkinHankel a b 2).det/
          ((motzkinHankel a b 3).det)^2 :=
        motzkinHankel_weight_ratio a b hb 3 (by omega)
      _=5:=by rw [h4,h2,h3]; norm_num

/-- The actual four-by-four determinant has exactly the product expression
used as the independent check in the original solution. Math Workspace anchor: h-30ca5e09f01d7c8a -/
theorem motzkinHankelRecovery_det4 (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) :
    (motzkinHankel a b 4).det=b 1^3*b 2^2*b 3 := by
  rw [motzkinHankel_det a b hb 4]
  norm_num [Finset.prod_range_succ]

/-- Math Workspace anchor: h-30ca5e09f01d7c8a -/
theorem motzkinHankelRecovery_check4 (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (h1:b 1=2) (h2:b 2=3) (h3:b 3=5) :
    (motzkinHankel a b 4).det=360 := by
  rw [motzkinHankelRecovery_det4 a b hb,h1,h2,h3]
  norm_num

/-- Every actual Hankel determinant, not just the first four, is
independent of all horizontal weights when the descent weights are fixed. Math Workspace anchor: h-30ca5e09f01d7c8a -/
theorem motzkinHankelRecovery_independent_a (a a' b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (n:ℕ) :
    (motzkinHankel a b n).det=(motzkinHankel a' b n).det := by
  rw [motzkinHankel_det a b hb n,motzkinHankel_det a' b hb n]

/-- The actual first path moment changes by exactly the constant horizontal
shift, even though every genuine determinant stays fixed. Math Workspace anchor: h-30ca5e09f01d7c8a -/
theorem motzkinHankelRecovery_shift_mu1 (a b:ℕ→ℝ) (c:ℝ) :
    motzkinMoment (fun h=>a h+c) b 0 1=motzkinMoment a b 0 1+c := by
  rw [motzkinMoment_one,motzkinMoment_one]

/-- Math Workspace anchor: h-30ca5e09f01d7c8a -/
theorem motzkinHankelRecovery_shift (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) (c:ℝ) :
    (∀ n:ℕ,(motzkinHankel (fun h=>a h+c) b n).det=(motzkinHankel a b n).det) ∧
      motzkinMoment (fun h=>a h+c) b 0 1=motzkinMoment a b 0 1+c := by
  exact ⟨fun n=>motzkinHankelRecovery_independent_a _ _ b hb n,
    motzkinHankelRecovery_shift_mu1 a b c⟩

/-- Explicit counterexample to determining the horizontal weights from
even the whole determinant sequence, with different actual first moments. Math Workspace anchor: h-30ca5e09f01d7c8a -/
theorem motzkinHankelRecovery_nonidentifiable (a b:ℕ→ℝ)
    (hb:∀ k:ℕ,0<b (k+1)) :
    ∃ a':ℕ→ℝ,a'≠a ∧
      (∀ n:ℕ,(motzkinHankel a' b n).det=(motzkinHankel a b n).det) ∧
      motzkinMoment a' b 0 1≠motzkinMoment a b 0 1 := by
  refine ⟨fun h=>a h+1,?_,(motzkinHankelRecovery_shift a b hb 1).1,?_⟩
  · intro he
    have h:=congrFun he 0
    change a 0+1=a 0 at h
    linarith
  · rw [(motzkinHankelRecovery_shift a b hb 1).2]
    intro he
    linarith

end
end MathLibrary.AnalyticCombinatorics
