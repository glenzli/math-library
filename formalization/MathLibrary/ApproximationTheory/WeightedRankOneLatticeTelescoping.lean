import MathLibrary.ApproximationTheory.WeightedRankOneLatticeGreedy

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeGreedy
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-530d62f41dc54215 -/
def lCBCVector (p : ℕ) [Fact p.Prime] : (d : ℕ) → (Fin d → ℝ) → (Fin d → ℝ) → lFrequency d
  | 0,_,_ => 0
  | d+1,s,γ =>
    let u := lCBCVector p d (Fin.init s) (Fin.init γ)
    Fin.snoc u (lCBCInt (lCBCMinimumChoice (p:=p) s γ u))

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_vector_init {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin (d+1) → ℝ) :
    Fin.init (lCBCVector p (d+1) s γ)=lCBCVector p d (Fin.init s) (Fin.init γ) := by
  rw [lCBCVector]
  exact Fin.init_snoc (α:=fun _ : Fin (d+1)=>ℤ) _ _

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_vector_last {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin (d+1) → ℝ) :
    lCBCVector p (d+1) s γ (Fin.last d)=
      lCBCInt (lCBCMinimumChoice (p:=p) s γ (lCBCVector p d (Fin.init s) (Fin.init γ))) := by
  rw [lCBCVector,Fin.snoc_last]

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_vector_first_one {p : ℕ} [Fact p.Prime] (s γ : Fin 1 → ℝ) :
    lCBCVector p 1 s γ 0=1 := by
  have H := l_cbc_vector_last (p:=p) 0 s γ
  rw [l_cbc_choice_first_one] at H
  exact H

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_vector_candidates {p : ℕ} [Fact p.Prime] (d : ℕ) (s γ : Fin d → ℝ) :
    ∀ i : Fin d,∃ z : lCBCChoice p,lCBCVector p d s γ i=lCBCInt z := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact ⟨lCBCMinimumChoice (p:=p) s γ (lCBCVector p d (Fin.init s) (Fin.init γ)),l_cbc_vector_last d s γ⟩
    · obtain ⟨z,hz⟩:=ih (Fin.init s) (Fin.init γ) j
      refine ⟨z,?_⟩
      have H := congrFun (l_cbc_vector_init (p:=p) d s γ) j
      exact H.trans hz

/-- Math Workspace anchor: h-530d62f41dc54215 -/
def lCBCStepCandidates {d p : ℕ} [Fact p.Prime] (u : lFrequency d) : Finset (lFrequency (d+1)) :=
  Finset.univ.image (fun z : lCBCChoice p=>Fin.snoc u (lCBCInt z))

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_step_candidate_injective {d p : ℕ} [Fact p.Prime] (u : lFrequency d) :
    Function.Injective (fun z : lCBCChoice p=>Fin.snoc (α:=fun _ : Fin (d+1)=>ℤ) u (lCBCInt z)) := by
  intro a b h
  have H : lCBCInt a=lCBCInt b := by simpa only [Fin.snoc_last] using congrFun h (Fin.last d)
  apply Subtype.ext
  calc
    a.val = (lCBCInt a:ZMod p) := (l_cbc_choice_cast a).symm
    _ = (lCBCInt b:ZMod p) := congrArg (fun m : ℤ=>(m:ZMod p)) H
    _ = b.val := l_cbc_choice_cast b

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_step_candidates_card {d p : ℕ} [Fact p.Prime] (u : lFrequency d) :
    (lCBCStepCandidates (p:=p) u).card=p-1 := by
  unfold lCBCStepCandidates
  rw [Finset.card_image_of_injective _ (l_cbc_step_candidate_injective (p:=p) u),Finset.card_univ,l_cbc_choice_card]

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_candidate_search_sizes (d p : ℕ) [Fact p.Prime] :
    (∑ _i : Fin d,Fintype.card (lCBCChoice p))=d*(p-1) ∧
      Fintype.card (Fin d → lCBCChoice p)=(p-1)^d := by
  constructor
  · simp
  · rw [Fintype.card_fun,Fintype.card_fin,l_cbc_choice_card]

/-- Math Workspace anchor: h-530d62f41dc54215 -/
def lCBCProd {d : ℕ} (s γ : Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∏ i,(1+lCBCA (s i) (γ i) lam)

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_prod_split {d : ℕ} (s γ : Fin (d+1) → ℝ) (lam : ℝ) :
    lCBCProd s γ lam=lCBCProd (Fin.init s) (Fin.init γ) lam*
      (1+lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam) := by
  simp only [lCBCProd,Fin.prod_univ_castSucc,Fin.init]

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_increment_telescope {d : ℕ} (s γ : Fin (d+1) → ℝ) (lam : ℝ) :
    lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*lCBCProd (Fin.init s) (Fin.init γ) lam=
      lCBCProd s γ lam-lCBCProd (Fin.init s) (Fin.init γ) lam := by
  rw [l_cbc_prod_split]
  ring

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_prod_ge_one {d : ℕ} {s γ : Fin d → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hsm : ∀ i,1/2<s i*lam) : 1≤lCBCProd s γ lam := by
  calc
    1 = ∏ _i : Fin d,(1:ℝ) := by simp
    _ ≤ lCBCProd s γ lam := Finset.prod_le_prod (fun _ _=>zero_le_one)
      (fun i _=>by linarith [l_cbc_A_nonneg (hg i) (hsm i)])

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_accumulated {p : ℕ} [hp : Fact p.Prime] (d : ℕ) (s γ : Fin d → ℝ)
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (θ : lTorus d) :
    (lCBCError s γ p (lCBCVector p d s γ) θ)^(2*lam)≤(2/((p:ℝ)-1))*(lCBCProd s γ lam-1) := by
  induction d with
  | zero =>
    have h : 2*lam≠0 := (mul_pos (by norm_num) hl).ne'
    simp [lCBCError,lCBCProd,Real.zero_rpow h]
  | succ d ih =>
    let u := lCBCVector p d (Fin.init s) (Fin.init γ)
    let t : lTorus d := 0
    have hstep := l_cbc_greedy_recurrence (p:=p) hs hg hsm hl h1 u θ t
    have hpre := ih (Fin.init s) (Fin.init γ) (fun i=>hs i.castSucc) (fun i=>hg i.castSucc)
      (fun i=>hsm i.castSucc) t
    have hP : (lCBCError (Fin.init s) (Fin.init γ) p u t)^(2*lam)≤
        (2/((p:ℝ)-1))*(lCBCProd (Fin.init s) (Fin.init γ) lam-1) := hpre
    have he : (∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam))=
        lCBCProd (Fin.init s) (Fin.init γ) lam := rfl
    calc
      _ ≤ (lCBCError (Fin.init s) (Fin.init γ) p u t)^(2*lam)+
          (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*
            (∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam)) := by
        rw [lCBCVector]
        exact hstep.1.trans hstep.2
      _ ≤ (2/((p:ℝ)-1))*(lCBCProd (Fin.init s) (Fin.init γ) lam-1)+
          (2/((p:ℝ)-1))*lCBCA (s (Fin.last d)) (γ (Fin.last d)) lam*
            (∏ i : Fin d,(1+lCBCA (s i.castSucc) (γ i.castSucc) lam)) := add_le_add hP le_rfl
      _ = _ := by rw [he,l_cbc_prod_split]; ring

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_box {p : ℕ} [hp : Fact p.Prime] (d : ℕ) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hsm : ∀ i,1/2<s i*lam)
    (hl : 0<lam) (h1 : lam≤1) (θ : lTorus d) :
    lCBCError s γ p (lCBCVector p d s γ) θ≤
      ((2/((p:ℝ)-1))*(lCBCProd s γ lam-1))^(1/(2*lam)) := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have h2 : 0<2*lam := mul_pos (by norm_num) hl
  have hB : 0≤(2/((p:ℝ)-1))*(lCBCProd s γ lam-1) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (sub_nonneg.mpr (l_cbc_prod_ge_one hg hsm))
  have hE := l_cbc_error_nonneg hs hg hp.out.pos (lCBCVector p d s γ) θ
  have H := (Real.le_rpow_inv_iff_of_pos hE hB h2).2
    (l_cbc_accumulated (p:=p) d s γ hs hg hsm hl h1 θ)
  simpa only [one_div] using H

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_box_original {d p : ℕ} [Fact p.Prime] (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) (θ : lTorus d) :
    ∀ lam : ℝ,1/(2*lPrimeMinSmooth hd s)<lam → lam≤1 →
      lWeightedEDet s γ p (lCBCVector p d s γ) θ≤
        ((2/((p:ℝ)-1))*((∏ i,(1+lCBCA (s i) (γ i) lam))-1))^(1/(2*lam)) := by
  intro lam hl h1
  obtain ⟨h0,hsm⟩:=l_cbc_fractional_smooth hd hs hl
  have H := l_cbc_box (p:=p) d hs hg hsm h0 h1 θ
  simpa only [lCBCError,if_neg hd.ne',lCBCProd] using H

/-- Math Workspace anchor: h-530d62f41dc54215 -/
theorem l_cbc_fixed_dimension_rate {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) (θ : lTorus d) :
    lWeightedEDet s γ p (lCBCVector p d s γ) θ≤
      (4*(lCBCProd s γ lam-1))^(1/(2*lam))*(p:ℝ)^(-(1/(2*lam))) := by
  obtain ⟨h0,hsm⟩:=l_cbc_fractional_smooth hd hs hl
  have hp1 : (2:ℝ)≤p := by exact_mod_cast hp.out.two_le
  have hp0 : 0<(p:ℝ)-1 := by linarith
  have hbase : 0≤lCBCProd s γ lam-1 := sub_nonneg.mpr (l_cbc_prod_ge_one hg hsm)
  have hx : 2/((p:ℝ)-1)≤4/(p:ℝ) := (div_le_div_iff₀ hp0 (by linarith)).mpr (by linarith)
  have he : (4/(p:ℝ))*(lCBCProd s γ lam-1)=(4*(lCBCProd s γ lam-1))*(p:ℝ)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  calc
    _ ≤ ((2/((p:ℝ)-1))*(lCBCProd s γ lam-1))^(1/(2*lam)) := l_cbc_box_original hd hs hg θ lam hl h1
    _ ≤ ((4/(p:ℝ))*(lCBCProd s γ lam-1))^(1/(2*lam)) :=
      Real.rpow_le_rpow (mul_nonneg (div_nonneg (by norm_num) hp0.le) hbase) (mul_le_mul_of_nonneg_right hx hbase)
        (div_nonneg (by norm_num) (mul_nonneg (by norm_num) h0.le))
    _ = _ := by rw [he,Real.mul_rpow (mul_nonneg (by norm_num) hbase) (inv_nonneg.mpr (Nat.cast_nonneg _)),Real.rpow_neg_eq_inv_rpow]

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping
