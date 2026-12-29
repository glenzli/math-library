import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Adaptive.Remainders

/-! # Certified adaptive Simpson bisection -/

open Set MeasureTheory intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

noncomputable section

/-- A leaf is accepted only if its verified local error fits its share of the total budget. -/
def simpsonAccept (B : ℝ → ℝ → ℝ) (τ H a b : ℝ) : Prop :=
  (b - a) ^ 5 * B a b / 46080 ≤ τ * (b - a) / H

/-- Exact binary recursion with a depth bound; failure signals that more depth is needed. -/
def simpsonBisect (B : ℝ → ℝ → ℝ) (τ H : ℝ) : ℕ → ℝ → ℝ → Option (List (ℝ × ℝ))
  | 0, a, b => open Classical in
    if simpsonAccept B τ H a b then some [(a,b)] else none
  | k + 1, a, b => open Classical in
    if simpsonAccept B τ H a b then some [(a,b)]
    else do
      let left ← simpsonBisect B τ H k a (panelMidpoint a b)
      let right ← simpsonBisect B τ H k (panelMidpoint a b) b
      pure (left ++ right)

/-- A certificate records the adjacent subdivision and the successful local test of every leaf. -/
inductive SimpsonPartition (accept : ℝ → ℝ → Prop) : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | leaf {a b : ℝ} (ordered : a < b) (accepted : accept a b) :
      SimpsonPartition accept a b [(a,b)]
  | branch {a b : ℝ} {left right : List (ℝ × ℝ)} (ordered : a < b)
      (hl : SimpsonPartition accept a (panelMidpoint a b) left)
      (hr : SimpsonPartition accept (panelMidpoint a b) b right) :
      SimpsonPartition accept a b (left ++ right)

/-- Each returned leaf is evaluated by the two half-panel Simpson rule. -/
def simpsonLeafSum (f : ℝ → ℝ) (leaves : List (ℝ × ℝ)) : ℝ :=
  (leaves.map (fun i => simpsonTwo f i.1 i.2)).sum

/-- Math Workspace anchor: h-acbb6952a175460d
All returned leaves pass the acceptance predicate separately. -/
theorem SimpsonPartition.leaf_accepted {accept : ℝ → ℝ → Prop} {a b : ℝ} {leaves : List (ℝ × ℝ)}
    (partition : SimpsonPartition accept a b leaves) {leaf : ℝ × ℝ} (member : leaf ∈ leaves) :
    accept leaf.1 leaf.2 := by
  induction partition with
  | leaf _ accepted =>
    have eq := List.mem_singleton.mp member
    subst leaf
    exact accepted
  | branch _ _ _ left right =>
    rcases List.mem_append.mp member with h | h
    · exact left h
    · exact right h

/-- Math Workspace anchor: h-acbb6952a175460d
With a zero upper bound the initial interval is accepted immediately. -/
theorem simpson_bisection_zero_bound {a b τ : ℝ} (hab : a < b) (τpos : 0 < τ)
    (B : ℝ → ℝ → ℝ) (upper : B a b ≤ 0) :
    simpsonBisect B τ (b - a) 0 a b = some [(a,b)] := by
  have width := sub_pos.mpr hab
  have accept : simpsonAccept B τ (b - a) a b :=
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) upper)
      (by norm_num)).trans (by positivity)
  simp [simpsonBisect, accept]

/-- A finite uniform bound implies the depth budget needed for termination. -/
private theorem sufficient_depth (B : ℝ → ℝ → ℝ) {τ H M rootA rootB : ℝ}
    (Hp : 0 < H) (Bupper : ∀ l r, rootA ≤ l → r ≤ rootB → l < r → B l r ≤ M)
    (k : ℕ) {a b : ℝ} (lo : rootA ≤ a) (hi : b ≤ rootB) (order : a < b)
    (scaled : (b - a)^4 * (H * M) ≤ (16 : ℝ)^k * (46080 * τ)) :
    ∃ leaves, simpsonBisect B τ H k a b = some leaves ∧ SimpsonPartition (simpsonAccept B τ H) a b leaves := by
  classical
  induction k generalizing a b with
  | zero =>
    have positive : 0 < b - a := sub_pos.mpr order
    have smaller := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Bupper a b lo hi order) Hp.le) (pow_nonneg positive.le 4)
    have core := smaller.trans scaled
    rw [pow_zero, one_mul] at core
    have accepted : simpsonAccept B τ H a b := by
      unfold simpsonAccept
      apply (le_div_iff₀ Hp).mpr
      have h := mul_le_mul_of_nonneg_right core positive.le
      nlinarith only [h]
    exact ⟨[(a,b)], by simp [simpsonBisect, accepted], .leaf order accepted⟩
  | succ k ih =>
    by_cases accepted : simpsonAccept B τ H a b
    · exact ⟨[(a,b)], by simp [simpsonBisect, accepted], .leaf order accepted⟩
    · let m := panelMidpoint a b
      have am : a < m := by unfold m panelMidpoint; linarith
      have mb : m < b := by unfold m panelMidpoint; linarith
      have half_l : m - a = (b - a) / 2 := by unfold m panelMidpoint; ring
      have half_r : b - m = (b - a) / 2 := by unfold m panelMidpoint; ring
      have half_threshold : ((b - a) / 2) ^ 4 * (H * M) ≤ (16 : ℝ)^k * (46080 * τ) := by
        rw [pow_succ (16 : ℝ) k] at scaled
        rw [div_pow]
        norm_num only [show (2 : ℝ)^4 = 16 by norm_num]
        nlinarith only [scaled]
      obtain ⟨left, ll, lp⟩ := ih lo (mb.le.trans hi) am (by rwa [half_l])
      obtain ⟨right, rl, rp⟩ := ih (lo.trans am.le) hi mb (by rwa [half_r])
      refine ⟨left ++ right, ?_, .branch order lp rp⟩
      simp [simpsonBisect, accepted, ← show m = panelMidpoint a b from rfl, ll, rl]

private theorem partition_error {f : ℝ → ℝ} {a b τ : ℝ}
    (smooth : ContDiffOn ℝ 4 f (Icc a b)) (B : ℝ → ℝ → ℝ)
    (reliable : ∀ l r, a ≤ l → r ≤ b → l < r → ∀ x ∈ Icc l r,
      |iteratedDerivWithin 4 f (Icc l r) x| ≤ B l r) {l r : ℝ} {leaves : List (ℝ × ℝ)}
    (part : SimpsonPartition (simpsonAccept B τ (b - a)) l r leaves) (lo : a ≤ l) (hi : r ≤ b) :
    (leaves.map (fun i => i.2 - i.1)).sum = r - l ∧
    |(∫ x in l..r, f x) - simpsonLeafSum f leaves| ≤ τ * (r - l) / (b - a) := by
  induction part with
  | leaf order accept =>
    rename_i l r
    have local_smooth := smooth.mono (Icc_subset_Icc lo hi)
    have fine := (simpson_coarse_fine_bounds order (c4_of_contDiffOn order local_smooth)
      (reliable l r lo hi order)).2
    rw [div_mul_eq_mul_div] at fine
    exact ⟨by simp, by simpa [simpsonLeafSum] using fine.trans accept⟩
  | branch order first second ih₁ ih₂ =>
    rename_i l r left right
    let m := panelMidpoint l r
    have lm : l ≤ m := by unfold m panelMidpoint; linarith
    have mr : m ≤ r := by unfold m panelMidpoint; linarith
    obtain ⟨width₁, error₁⟩ := ih₁ lo (mr.trans hi)
    obtain ⟨width₂, error₂⟩ := ih₂ (lo.trans lm) hi
    have local_cont := smooth.continuousOn.mono (Icc_subset_Icc lo hi)
    have i₁ : IntervalIntegrable f volume l m :=
      (local_cont.mono (Icc_subset_Icc le_rfl mr)).intervalIntegrable_of_Icc lm
    have i₂ : IntervalIntegrable f volume m r :=
      (local_cont.mono (Icc_subset_Icc lm le_rfl)).intervalIntegrable_of_Icc mr
    have joinIntegral := integral_add_adjacent_intervals i₁ i₂
    have joinSum : simpsonLeafSum f (left ++ right) =
        simpsonLeafSum f left + simpsonLeafSum f right := by
      simp only [simpsonLeafSum, List.map_append, List.sum_append]
    constructor
    · rw [List.map_append, List.sum_append, width₁, width₂]
      ring
    · rw [← joinIntegral, joinSum]
      calc
        _ = |((∫ x in l..m, f x) - simpsonLeafSum f left) +
            ((∫ x in m..r, f x) - simpsonLeafSum f right)| := by congr 1; ring
        _ ≤ |(∫ x in l..m, f x) - simpsonLeafSum f left| +
            |(∫ x in m..r, f x) - simpsonLeafSum f right| := abs_add_le _ _
        _ ≤ τ * (m - l) / (b - a) + τ * (r - m) / (b - a) := add_le_add error₁ error₂
        _ = _ := by ring

/-- Math Workspace anchor: h-acbb6952a175460d
Proposition 19.2: the actual procedure terminates with certified leaves and the total error bound. -/
theorem simpson_bisection_certificate {f : ℝ → ℝ} {a b τ M : ℝ}
    (hab : a < b) (τpos : 0 < τ) (smooth : ContDiffOn ℝ 4 f (Icc a b))
    (B : ℝ → ℝ → ℝ)
    (reliable : ∀ l r, a ≤ l → r ≤ b → l < r → ∀ x ∈ Icc l r,
      |iteratedDerivWithin 4 f (Icc l r) x| ≤ B l r)
    (upper : ∀ l r, a ≤ l → r ≤ b → l < r → B l r ≤ M) :
    ∃ depth leaves, simpsonBisect B τ (b - a) depth a b = some leaves ∧
      SimpsonPartition (simpsonAccept B τ (b - a)) a b leaves ∧
      (leaves.map (fun i => i.2 - i.1)).sum = b - a ∧
      |(∫ x in a..b, f x) - simpsonLeafSum f leaves| ≤ τ := by
  have Hpos := sub_pos.mpr hab
  have scale : 0 < 46080 * τ := by positivity
  obtain ⟨k, enough⟩ := pow_unbounded_of_one_lt
    (((b - a)^4 * ((b - a) * M)) / (46080 * τ)) (by norm_num : (1 : ℝ) < 16)
  obtain ⟨leaves, recorded, formed⟩ :=
    sufficient_depth B Hpos upper k le_rfl le_rfl hab ((div_lt_iff₀ scale).mp enough).le
  obtain ⟨length_total, err⟩ := partition_error smooth B reliable formed le_rfl le_rfl
  refine ⟨k, leaves, recorded, formed, length_total, err.trans_eq ?_⟩
  exact mul_div_cancel_right₀ τ Hpos.ne'

end
end MathLibrary.NumericalAnalysis.Quadrature.Simpson
