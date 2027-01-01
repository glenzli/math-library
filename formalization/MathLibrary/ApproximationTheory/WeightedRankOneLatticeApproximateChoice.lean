import MathLibrary.ApproximationTheory.WeightedRankOneLatticeDimensionBound

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeApproximateChoice
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeGreedy
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
def lCBCApproxVector {d p : ℕ} (a : Fin d → lCBCChoice p) : lFrequency d := fun i=>lCBCInt (a i)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_vector_snoc {d p : ℕ} (a : Fin (d+1) → lCBCChoice p) :
    Fin.snoc (lCBCApproxVector (Fin.init a)) (lCBCInt (a (Fin.last d)))=lCBCApproxVector a := by
  exact Fin.snoc_init_self (lCBCApproxVector a)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
def lCBCApproxValid (p : ℕ) [Fact p.Prime] : (d : ℕ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (Fin d → lCBCChoice p) → (Fin d → ℝ) → Prop
  | 0,_,_,_,_ => True
  | d+1,s,γ,a,η =>
    lCBCApproxValid p d (Fin.init s) (Fin.init γ) (Fin.init a) (Fin.init η) ∧
    0≤η (Fin.last d) ∧
    let u := lCBCApproxVector (Fin.init a)
    lCBCDelta s γ p u (lCBCInt (a (Fin.last d)))≤
      lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))+η (Fin.last d)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_valid_nonneg {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin d → ℝ)
    (a : Fin d → lCBCChoice p) (η : Fin d → ℝ) (hv : lCBCApproxValid p d s γ a η) :
    ∀ i,0≤η i := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    rw [lCBCApproxValid] at hv
    intro i
    refine Fin.lastCases hv.2.1 (fun j=>?_) i
    exact ih (Fin.init s) (Fin.init γ) (Fin.init a) (Fin.init η) hv.1 j

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_min_iff {d p : ℕ} [Fact p.Prime] (s γ : Fin (d+1) → ℝ) (u : lFrequency d)
    (a : lCBCChoice p) (η : ℝ) :
    lCBCDelta s γ p u (lCBCInt a)≤lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))+η ↔
      ∀ y : lCBCChoice p,lCBCDelta s γ p u (lCBCInt a)≤lCBCDelta s γ p u (lCBCInt y)+η := by
  constructor
  · intro h y
    exact h.trans (add_le_add (l_cbc_choice_minimum s γ u y) le_rfl)
  · intro h
    exact h (lCBCMinimumChoice (p:=p) s γ u)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_fractional_min {d p : ℕ} [Fact p.Prime] (s : Fin (d+1) → ℝ) {γ : Fin (d+1) → ℝ}
    (hg : ∀ i,0<γ i) {lam η : ℝ} (hl : 0<lam) (h1 : lam≤1) (he : 0≤η) (u : lFrequency d)
    (a : lCBCChoice p) (ha : lCBCDelta s γ p u (lCBCInt a)≤
       lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))+η) :
    (lCBCDelta s γ p u (lCBCInt a))^lam≤
       (lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u)))^lam+η^lam := by
  have hm := l_cbc_delta_nonneg s hg p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))
  exact (Real.rpow_le_rpow (l_cbc_delta_nonneg s hg p u (lCBCInt a)) ha hl.le).trans
    (Real.rpow_add_le_add_rpow hm he hl.le h1)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_fractional_mean {d p : ℕ} [Fact p.Prime] (s : Fin (d+1) → ℝ) {γ : Fin (d+1) → ℝ}
    (hg : ∀ i,0<γ i) {lam η : ℝ} (hl : 0<lam) (h1 : lam≤1) (he : 0≤η) (u : lFrequency d)
    (a : lCBCChoice p) (ha : lCBCDelta s γ p u (lCBCInt a)≤
       lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))+η) :
    (lCBCDelta s γ p u (lCBCInt a))^lam≤
      lCBCMean (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam)+η^lam := by
  exact (l_cbc_approx_fractional_min s hg hl h1 he u a ha).trans
    (add_le_add (l_cbc_choice_frac_le_mean (p:=p) s hg hl u) le_rfl)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_step {d p : ℕ} [hp : Fact p.Prime] {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam η : ℝ} (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (he : 0≤η) (u : lFrequency d) (a : lCBCChoice p)
    (ha : lCBCDelta s γ p u (lCBCInt a)≤
       lCBCDelta s γ p u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))+η)
    (θ : lTorus (d+1)) (θ' : lTorus d) :
    (lCBCError s γ p (Fin.snoc u (lCBCInt a)) θ)^(2*lam)≤
      (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+
       (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*lCBCProd (Fin.init s) (Fin.init γ) lam+η^lam := by
  have H := l_cbc_mean_delta_chain (p:=p) hs hg hsm hl h1 u
  have hM : (lCBCDelta s γ p u (lCBCInt a))^lam≤
      (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*lCBCProd (Fin.init s) (Fin.init γ) lam+η^lam :=
    (l_cbc_approx_fractional_mean s hg hl h1 he u a ha).trans (add_le_add (H.1.trans H.2) le_rfl)
  calc
    _ ≤ (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+(lCBCDelta s γ p u (lCBCInt a))^lam :=
      l_cbc_fractional_recurrence hs hg hp.out.pos hl h1 u _ θ θ'
    _ ≤ (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)+
      ((2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*lCBCProd (Fin.init s) (Fin.init γ) lam+η^lam) := add_le_add le_rfl hM
    _ = _ := by ring

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
def lCBCApproxBudget {d : ℕ} (η : Fin d → ℝ) (lam : ℝ) : ℝ := ∑ i, (η i)^lam

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_budget_split {d : ℕ} (η : Fin (d+1) → ℝ) (lam : ℝ) :
    lCBCApproxBudget η lam=lCBCApproxBudget (Fin.init η) lam+(η (Fin.last d))^lam := by
  exact Fin.sum_univ_castSucc (fun i : Fin (d+1)=>(η i)^lam)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_budget_nonneg {d : ℕ} (η : Fin d → ℝ) (lam : ℝ) (hη : ∀ i,0≤η i) :
    0≤lCBCApproxBudget η lam := Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (hη i) _)

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_accumulated {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin d → ℝ)
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (a : Fin d → lCBCChoice p) (η : Fin d → ℝ)
    (hv : lCBCApproxValid p d s γ a η) (θ : lTorus d) :
    (lCBCError s γ p (lCBCApproxVector a) θ)^(2*lam)≤
      (2/((p:ℝ)-1))*(lCBCProd s γ lam-1)+lCBCApproxBudget η lam := by
  induction d with
  | zero =>
    have h : 2*lam≠0 := (mul_pos (by norm_num) hl).ne'
    simp [lCBCError,lCBCProd,lCBCApproxBudget,Real.zero_rpow h]
  | succ d ih =>
    rw [lCBCApproxValid] at hv
    let u := lCBCApproxVector (Fin.init a)
    let t : lTorus d := 0
    have hP := ih (Fin.init s) (Fin.init γ) (fun i=>hs i.castSucc) (fun i=>hg i.castSucc)
      (fun i=>hsm i.castSucc) (Fin.init a) (Fin.init η) hv.1 t
    have hstep := l_cbc_approx_step hs hg hsm hl h1 hv.2.1 u (a (Fin.last d)) hv.2.2 θ t
    have hV : Fin.snoc (α:=fun _ : Fin (d+1)=>ℤ) u (lCBCInt (a (Fin.last d)))=lCBCApproxVector a := l_cbc_approx_vector_snoc a
    rw [hV] at hstep
    calc
      _ ≤ (lCBCError (Fin.init s) (Fin.init γ) p u t)^(2*lam)+
        (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*lCBCProd (Fin.init s) (Fin.init γ) lam+
          (η (Fin.last d))^lam := hstep
      _ ≤ ((2/((p:ℝ)-1))*(lCBCProd (Fin.init s) (Fin.init γ) lam-1)+lCBCApproxBudget (Fin.init η) lam)+
        (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*lCBCProd (Fin.init s) (Fin.init γ) lam+
          (η (Fin.last d))^lam := add_le_add (add_le_add hP le_rfl) le_rfl
      _ = _ := by rw [l_cbc_prod_split,l_cbc_approx_budget_split]; ring

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_original {d p : ℕ} [Fact p.Prime] (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) (a : Fin d → lCBCChoice p) (η : Fin d → ℝ) (hv : lCBCApproxValid p d s γ a η)
    (θ : lTorus d) :
    (lWeightedEDet s γ p (lCBCApproxVector a) θ)^(2*lam)≤
      (2/((p:ℝ)-1))*((∏ i,(1+lCBCA (s i) (γ i) lam))-1)+∑ i,(η i)^lam := by
  obtain ⟨h0,hsm⟩:=l_cbc_fractional_smooth hd hs hl
  have H := l_cbc_approx_accumulated (p:=p) d s γ hs hg hsm h0 h1 a η hv θ
  simpa only [lCBCError,if_neg hd.ne',lCBCProd,lCBCApproxBudget] using H

/-- Math Workspace anchor: h-e32f6c8729bea1ba -/
theorem l_cbc_approx_rate {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) (a : Fin d → lCBCChoice p) (η : Fin d → ℝ) (hv : lCBCApproxValid p d s γ a η)
    {C : ℝ} (hC : 0≤C) (hb : lCBCApproxBudget η lam≤C/(p:ℝ)) (θ : lTorus d) :
    lWeightedEDet s γ p (lCBCApproxVector a) θ≤
      (4*(lCBCProd s γ lam-1)+C)^(1/(2*lam))*(p:ℝ)^(-(1/(2*lam))) := by
  obtain ⟨h0,hsm⟩:=l_cbc_fractional_smooth hd hs hl
  have hp1 : (2:ℝ)≤p := by exact_mod_cast hp.out.two_le
  have hp0 : 0<(p:ℝ)-1 := by linarith
  have hbase : 0≤lCBCProd s γ lam-1 := sub_nonneg.mpr (l_cbc_prod_ge_one hg hsm)
  have hx : 2/((p:ℝ)-1)≤4/(p:ℝ) := (div_le_div_iff₀ hp0 (by linarith)).mpr (by linarith)
  have hB : 0≤4*(lCBCProd s γ lam-1)+C := add_nonneg (mul_nonneg (by norm_num) hbase) hC
  have hE := l_cbc_error_nonneg hs hg hp.out.pos (lCBCApproxVector a) θ
  have hpower : (lCBCError s γ p (lCBCApproxVector a) θ)^(2*lam)≤
      (4*(lCBCProd s γ lam-1)+C)*(p:ℝ)⁻¹ := by
    calc
      _ ≤ (2/((p:ℝ)-1))*(lCBCProd s γ lam-1)+lCBCApproxBudget η lam :=
        l_cbc_approx_accumulated (p:=p) d s γ hs hg hsm h0 h1 a η hv θ
      _ ≤ (4/(p:ℝ))*(lCBCProd s γ lam-1)+C/(p:ℝ) := add_le_add (mul_le_mul_of_nonneg_right hx hbase) hb
      _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv]; ring
  have H := (Real.le_rpow_inv_iff_of_pos hE (mul_nonneg hB (inv_nonneg.mpr (Nat.cast_nonneg p)))
    (mul_pos (by norm_num) h0)).2 hpower
  have H' : lCBCError s γ p (lCBCApproxVector a) θ≤
      ((4*(lCBCProd s γ lam-1)+C)*(p:ℝ)⁻¹)^(1/(2*lam)) := by
    simpa only [one_div] using H
  rw [Real.mul_rpow hB (inv_nonneg.mpr (Nat.cast_nonneg p)),←Real.rpow_neg_eq_inv_rpow] at H'
  simpa only [lCBCError,if_neg hd.ne'] using H'

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeApproximateChoice
