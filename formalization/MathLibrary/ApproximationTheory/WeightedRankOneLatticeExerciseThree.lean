import MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseTwo

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseThree
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeGreedy
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeApproximateChoice
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
def lCBCEx3Greedy (p : ℕ) [Fact p.Prime] : (d : ℕ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (Fin d → lCBCChoice p) → Prop
  | 0,_,_,_ => True
  | d+1,s,γ,a =>
    lCBCEx3Greedy p d (Fin.init s) (Fin.init γ) (Fin.init a) ∧
    let u := lCBCApproxVector (Fin.init a)
    ∀ y : lCBCChoice p,lCBCDelta s γ p u (lCBCInt (a (Fin.last d)))≤lCBCDelta s γ p u (lCBCInt y)

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_greedy_exists {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin d → ℝ) :
    ∃ a : Fin d → lCBCChoice p,lCBCEx3Greedy p d s γ a := by
  induction d with
  | zero => exact ⟨fun i=>Fin.elim0 i,True.intro⟩
  | succ d ih =>
    obtain ⟨a,ha⟩:=ih (Fin.init s) (Fin.init γ)
    let u := lCBCApproxVector a
    let m := lCBCMinimumChoice (p:=p) s γ u
    refine ⟨Fin.snoc (α:=fun _ : Fin (d+1)=>lCBCChoice p) a m,?_⟩
    rw [lCBCEx3Greedy,Fin.init_snoc,Fin.snoc_last]
    exact ⟨ha,fun y=>l_cbc_choice_minimum s γ u y⟩

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_greedy_iff_zero_budget {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin d → ℝ)
    (a : Fin d → lCBCChoice p) :
    lCBCEx3Greedy p d s γ a ↔ lCBCApproxValid p d s γ a (fun _=>0) := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [lCBCEx3Greedy,lCBCApproxValid]
    let u := lCBCApproxVector (Fin.init a)
    have hm := ih (Fin.init s) (Fin.init γ) (Fin.init a)
    constructor
    · rintro ⟨hpre,hmin⟩
      refine ⟨hm.mp hpre,le_rfl,?_⟩
      simpa only [add_zero] using hmin (lCBCMinimumChoice (p:=p) s γ u)
    · rintro ⟨hpre,_,hmin⟩
      refine ⟨hm.mpr hpre,?_⟩
      change ∀ y : lCBCChoice p,lCBCDelta s γ p u (lCBCInt (a (Fin.last d)))≤lCBCDelta s γ p u (lCBCInt y)
      intro y
      have H := (l_cbc_approx_min_iff s γ u (a (Fin.last d)) 0).mp hmin y
      exact H.trans_eq (add_zero _)

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_minimum_fractional {d p : ℕ} [Fact p.Prime] {s γ : Fin (d+1) → ℝ}
    (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 0<lam) (u : lFrequency d) (a : lCBCChoice p)
    (hmin : ∀ y : lCBCChoice p,lCBCDelta s γ p u (lCBCInt a)≤lCBCDelta s γ p u (lCBCInt y)) :
    ∀ y : lCBCChoice p,(lCBCDelta s γ p u (lCBCInt a))^lam≤(lCBCDelta s γ p u (lCBCInt y))^lam := by
  intro y
  exact Real.rpow_le_rpow (l_cbc_delta_nonneg s hg p u (lCBCInt a)) (hmin y) hl.le

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_step {d p : ℕ} [hp : Fact p.Prime] {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (u : lFrequency d) (a : lCBCChoice p)
    (hmin : ∀ y : lCBCChoice p,lCBCDelta s γ p u (lCBCInt a)≤lCBCDelta s γ p u (lCBCInt y))
    (θ : lTorus (d+1)) (θ' : lTorus d) :
    (lCBCError s γ p (Fin.snoc u (lCBCInt a)) θ)^(2*lam)-
      (lCBCError (Fin.init s) (Fin.init γ) p u θ')^(2*lam)≤(lCBCDelta s γ p u (lCBCInt a))^lam ∧
    (lCBCDelta s γ p u (lCBCInt a))^lam≤
      (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*lCBCProd (Fin.init s) (Fin.init γ) lam := by
  have H := l_cbc_fractional_recurrence hs hg hp.out.pos hl h1 u (lCBCInt a) θ θ'
  have hA := l_cbc_mean_dominates (fun z : lCBCChoice p=>(lCBCDelta s γ p u (lCBCInt z))^lam) a
    (l_cbc_ex3_minimum_fractional hg hl u a hmin)
  have hB := l_cbc_mean_delta_chain (p:=p) hs hg hsm hl h1 u
  exact ⟨by linarith only [H],hA.trans (hB.1.trans hB.2)⟩

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_telescope (x : ℕ → ℝ) (d : ℕ) :
    (∑ i ∈ Finset.range d,x i*(∏ j ∈ Finset.range i,(1+x j)))=
      (∏ i ∈ Finset.range d,(1+x i))-1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ,ih,Finset.prod_range_succ]; ring

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
def lCBCEx3MassSeq {d : ℕ} (s γ : Fin d → ℝ) (lam : ℝ) (i : ℕ) : ℝ :=
  if h : i<d then lCBCA (s ⟨i,h⟩) (γ ⟨i,h⟩) lam else 0

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_mass_seq_exact {d : ℕ} (s γ : Fin d → ℝ) (lam : ℝ) (i : Fin d) :
    lCBCEx3MassSeq s γ lam i.val=lCBCA (s i) (γ i) lam := by
  unfold lCBCEx3MassSeq
  exact dif_pos i.isLt

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_actual_product {d : ℕ} (s γ : Fin d → ℝ) (lam : ℝ) :
    (∏ i ∈ Finset.range d,(1+lCBCEx3MassSeq s γ lam i))=lCBCProd s γ lam := by
  rw [←Fin.prod_univ_eq_prod_range (fun i=>1+lCBCEx3MassSeq s γ lam i) d]
  unfold lCBCProd
  exact Finset.prod_congr rfl (fun i _=>congrArg (fun x : ℝ=>1+x) (l_cbc_ex3_mass_seq_exact s γ lam i))

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_actual_telescope {d : ℕ} (s γ : Fin d → ℝ) (lam : ℝ) :
    (∑ i ∈ Finset.range d,lCBCEx3MassSeq s γ lam i*(∏ j ∈ Finset.range i,(1+lCBCEx3MassSeq s γ lam j)))=
      lCBCProd s γ lam-1 := by
  calc
    _ = (∏ i ∈ Finset.range d,(1+lCBCEx3MassSeq s γ lam i))-1 := l_cbc_ex3_telescope (lCBCEx3MassSeq s γ lam) d
    _ = _ := congrArg (fun x : ℝ=>x-1) (l_cbc_ex3_actual_product s γ lam)

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_accumulated {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin d → ℝ)
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (a : Fin d → lCBCChoice p) (ha : lCBCEx3Greedy p d s γ a) (θ : lTorus d) :
    (lCBCError s γ p (lCBCApproxVector a) θ)^(2*lam)≤(2/((p:ℝ)-1))*(lCBCProd s γ lam-1) := by
  have hv := (l_cbc_ex3_greedy_iff_zero_budget d s γ a).mp ha
  have H := l_cbc_approx_accumulated d s γ hs hg hsm hl h1 a (fun _=>0) hv θ
  have hz : lCBCApproxBudget (fun _ : Fin d=>(0:ℝ)) lam=0 := by simp [lCBCApproxBudget,Real.zero_rpow hl.ne']
  calc
    _ ≤ (2/((p:ℝ)-1))*(lCBCProd s γ lam-1)+lCBCApproxBudget (fun _ : Fin d=>0) lam := H
    _ = _ := (congrArg (fun x : ℝ=>(2/((p:ℝ)-1))*(lCBCProd s γ lam-1)+x) hz).trans (add_zero _)

/-- Math Workspace anchor: h-7a680b3fdfac062b -/
theorem l_cbc_ex3_box {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) (a : Fin d → lCBCChoice p) (ha : lCBCEx3Greedy p d s γ a) (θ : lTorus d) :
    lWeightedEDet s γ p (lCBCApproxVector a) θ≤
      ((2/((p:ℝ)-1))*((∏ i,(1+lCBCA (s i) (γ i) lam))-1))^(1/(2*lam)) := by
  obtain ⟨h0,hsm⟩:=l_cbc_fractional_smooth hd hs hl
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have h2 : 0<2*lam := mul_pos (by norm_num) h0
  have hB : 0≤(2/((p:ℝ)-1))*(lCBCProd s γ lam-1) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (sub_nonneg.mpr (l_cbc_prod_ge_one hg hsm))
  have hE := l_cbc_error_nonneg hs hg hp.out.pos (lCBCApproxVector a) θ
  have H := (Real.le_rpow_inv_iff_of_pos hE hB h2).2 (l_cbc_ex3_accumulated d s γ hs hg hsm h0 h1 a ha θ)
  simpa only [one_div,lCBCError,if_neg hd.ne',lCBCProd] using H

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseThree
