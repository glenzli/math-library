import MathLibrary.ApproximationTheory.WeightedRankOneLatticeApproximateChoice

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseOne
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeGreedy
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_partition {d N : ℕ} (u : lFrequency d) (z : ℤ) :
    lDualNonzero N (Fin.snoc u z)=lCBCZeroDual N u z ∪ lCBCNewDual N u z ∧
    Disjoint (lCBCZeroDual N u z) (lCBCNewDual N u z) := by
  constructor
  · ext k
    by_cases hk : k (Fin.last d)=0 <;> simp [lCBCZeroDual,lCBCNewDual,hk]
  · rw [Set.disjoint_left]
    intro k hk hl
    exact ((l_cbc_new_mem N u z k).mp hl).1 ((l_cbc_zero_mem N u z k).mp hk).2

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_zero_reduces {d N : ℕ} (s γ : Fin (d+1) → ℝ) (u : lFrequency d) (z : ℤ) :
    (∑' k : ↥(lCBCZeroDual N u z),lWeightedInvWeight s γ k.val)=
      lWeightedDetMass (Fin.init s) (Fin.init γ) N u := l_cbc_zero_mass s γ N u z

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_error_split {d N : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (hN : 0<N) (u : lFrequency d) (z : ℤ)
    (θ : lTorus (d+1)) (θ' : lTorus d) :
    lWeightedEDet s γ N (Fin.snoc u z) θ ^ 2=
      (lCBCError (Fin.init s) (Fin.init γ) N u θ')^2+lCBCDelta s γ N u z := by
  have H := l_cbc_squared_risk_split hs hg hN u z θ θ'
  have h : lCBCSquaredRisk s γ N (Fin.snoc u z) θ=lWeightedEDet s γ N (Fin.snoc u z) θ ^ 2 := by simp [lCBCSquaredRisk]
  rw [h,←l_cbc_error_square] at H
  exact H

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_nonzero_iff_last (k : lFrequency 1) : k≠0 ↔ k (Fin.last 0)≠0 := by
  constructor
  · intro h hz
    apply h
    funext i
    refine Fin.lastCases ?_ (fun j=>Fin.elim0 j) i
    exact hz
  · intro h hz
    apply h
    rw [hz,Pi.zero_apply]

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_first_dual {p : ℕ} [Fact p.Prime] (u : lFrequency 0) (a : lCBCChoice p) (k : lFrequency 1) :
    k∈lDualNonzero p (Fin.snoc u (lCBCInt a)) ↔ k (Fin.last 0)≠0 ∧ (p:ℤ)∣k (Fin.last 0) := by
  have H : k∈lDualNonzero p (Fin.snoc u (lCBCInt a)) ↔ k∈lCBCNewDual p u (lCBCInt a) := by
    constructor
    · intro hk
      exact ⟨hk,(l_cbc_ex1_nonzero_iff_last k).mp hk.2⟩
    · intro hk
      exact hk.1
  exact H.trans (l_cbc_first_mem u a k)

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_first_delta {p : ℕ} [hp : Fact p.Prime] {s γ : Fin 1 → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (u : lFrequency 0) (a : lCBCChoice p) :
    lCBCDelta s γ p u (lCBCInt a)=
      2*γ (Fin.last 0)*(p:ℝ)^(-(2*s (Fin.last 0)))*(riemannZeta ((2*s (Fin.last 0):ℝ):ℂ)).re := by
  let U := lCBCLastMask (d:=0) {m : ℤ | m≠0 ∧ (p:ℤ)∣m}
  have hU : lCBCNewDual p u (lCBCInt a)=U := by
    ext k
    exact l_cbc_first_mem u a k
  have hs1 : ∀ i,1/2<s i*(1:ℝ) := fun i=>by simpa only [mul_one] using hs i
  have hM := l_cbc_mask_div_exact (d:=0) (p:=p) (s:=s) (γ:=γ) (lam:=1) hp.out.pos hg hs1
  unfold lCBCDelta
  rw [hU,tsum_subtype U (lWeightedInvWeight s γ)]
  have hI : (∑' k : lFrequency 1,U.indicator (lWeightedInvWeight s γ) k)=
      (p:ℝ)^(-(2*s (Fin.last 0)))*lCBCA (s (Fin.last 0)) (γ (Fin.last 0)) 1 := by
    have hW : lCBCFracWeight s γ 1=lWeightedInvWeight s γ := by
      funext k
      exact Real.rpow_one _
    rw [hW] at hM
    simpa [U] using hM
  rw [hI,lCBCA,Real.rpow_one,mul_one]
  ring

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_first_square {p : ℕ} [hp : Fact p.Prime] {s γ : Fin 1 → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (u : lFrequency 0) (a : lCBCChoice p) (θ : lTorus 1) :
    lWeightedEDet s γ p (Fin.snoc u (lCBCInt a)) θ ^ 2=
      2*γ (Fin.last 0)*(p:ℝ)^(-(2*s (Fin.last 0)))*(riemannZeta ((2*s (Fin.last 0):ℝ):ℂ)).re := by
  have H := l_cbc_ex1_error_split hs hg hp.out.pos u (lCBCInt a) θ (0:lTorus 0)
  have h : lCBCError (Fin.init s) (Fin.init γ) p u (0:lTorus 0)=0 := by simp [lCBCError]
  have hzero : (lCBCError (Fin.init s) (Fin.init γ) p u (0:lTorus 0))^2=0 :=
    (congrArg (fun x : ℝ=>x^2) h).trans (by norm_num)
  have hsum : (lCBCError (Fin.init s) (Fin.init γ) p u (0:lTorus 0))^2+lCBCDelta s γ p u (lCBCInt a)=
      lCBCDelta s γ p u (lCBCInt a) :=
    (congrArg (fun x : ℝ=>x+lCBCDelta s γ p u (lCBCInt a)) hzero).trans (zero_add _)
  exact H.trans (hsum.trans (l_cbc_ex1_first_delta hs hg u a))

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_first_equal {p : ℕ} [Fact p.Prime] {s γ : Fin 1 → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (u : lFrequency 0) (a b : lCBCChoice p) (θ : lTorus 1) :
    lWeightedEDet s γ p (Fin.snoc u (lCBCInt a)) θ ^ 2=
      lWeightedEDet s γ p (Fin.snoc u (lCBCInt b)) θ ^ 2 :=
  (l_cbc_ex1_first_square hs hg u a θ).trans (l_cbc_ex1_first_square hs hg u b θ).symm

/-- Math Workspace anchor: h-ceb7d2cfc481633c -/
theorem l_cbc_ex1_first_one {p : ℕ} [Fact p.Prime] {s γ : Fin 1 → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (u : lFrequency 0) (θ : lTorus 1) :
    lCBCInt (lCBCMinimumChoice (p:=p) s γ u)=1 ∧
    (∀ a : lCBCChoice p,lWeightedEDet s γ p (Fin.snoc u 1) θ ^ 2=
      lWeightedEDet s γ p (Fin.snoc u (lCBCInt a)) θ ^ 2) ∧
    (∀ a : lCBCChoice p,lCBCDelta s γ p u 1=lCBCDelta s γ p u (lCBCInt a)) := by
  have h := l_cbc_choice_first_one (p:=p) s γ u
  refine ⟨h,?_,?_⟩
  · intro a
    rw [←h]
    exact l_cbc_ex1_first_equal hs hg u (lCBCMinimumChoice (p:=p) s γ u) a θ
  · intro a
    rw [←h]
    exact l_cbc_first_delta_equal s γ u (lCBCMinimumChoice (p:=p) s γ u) a

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseOne
