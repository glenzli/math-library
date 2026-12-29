import MathLibrary.AnalyticCombinatorics.PruferThresholdDependence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter Asymptotics
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-df5595251c46590c -/
def thresholdP (n k : ℕ) : ℚ :=
  if h : 2≤n then uniformTreeProb n (fun T => k≤T.val.degree (⟨0,by omega⟩ : Fin n)-1) else 0

/-- Math Workspace anchor: h-df5595251c46590c -/
def pointP (n k : ℕ) : ℚ :=
  if h : 2≤n then uniformTreeProb n (fun T => T.val.degree (⟨0,by omega⟩ : Fin n)-1=k) else 0

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdP_actual (n : ℕ) (hn : 2≤n) (k : ℕ) (i : Fin n) :
    uniformTreeProb n (fun T => k≤T.val.degree i-1)=thresholdP n k := by
  rw [thresholdP,dif_pos hn]
  exact singleDegree_relabel_event n i ⟨0,by omega⟩ {d | k≤d-1}

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem pointP_actual (n : ℕ) (hn : 2≤n) (k : ℕ) (i : Fin n) :
    uniformTreeProb n (fun T => T.val.degree i-1=k)=pointP n k := by
  rw [pointP,dif_pos hn]
  exact singleDegree_relabel_event n i ⟨0,by omega⟩ {d | d-1=k}

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem uniformTreeProb_nonneg (n : ℕ) (P : LabelledTree (Fin n)→Prop) :
    0≤uniformTreeProb n P := by unfold uniformTreeProb; positivity

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem uniformTreeProb_mono (n : ℕ) (P Q : LabelledTree (Fin n)→Prop)
    (h : ∀ T,P T→Q T) : uniformTreeProb n P≤uniformTreeProb n Q := by
  rw [←uniformTreeExpect_indicator,←uniformTreeExpect_indicator]
  apply finiteUniformMean_mono
  intro T
  by_cases hp : P T
  · simp [hp,h T hp]
  · by_cases hq : Q T <;> simp [hp,hq]

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem uniformTreeProb_compl (n : ℕ) (hn : 2≤n) (P : LabelledTree (Fin n)→Prop) :
    uniformTreeProb n (fun T => ¬P T)=1-uniformTreeProb n P := by
  haveI : Nonempty (LabelledTree (Fin n)) :=
    ⟨(pruferBijection n hn).symm (fun _ => ⟨0,by omega⟩)⟩
  rw [←uniformTreeExpect_indicator,←uniformTreeExpect_indicator]
  change finiteUniformMean (fun T : LabelledTree (Fin n) => if ¬P T then 1 else 0)=
    1-finiteUniformMean (fun T : LabelledTree (Fin n) => if P T then 1 else 0)
  have he : (fun T : LabelledTree (Fin n) => if ¬P T then (1:ℚ) else 0) =
      fun T => 1+(-1)*(if P T then 1 else 0) := by
    funext T
    by_cases hp : P T <;> simp [hp]
  rw [he,finiteUniformMean_add,finiteUniformMean_const,finiteUniformMean_const_mul]
  ring

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem pointP_le_thresholdP (n k : ℕ) (hn : 2≤n) : pointP n k≤thresholdP n k := by
  rw [←pointP_actual n hn k ⟨0,by omega⟩,←thresholdP_actual n hn k ⟨0,by omega⟩]
  exact uniformTreeProb_mono n _ _ (fun T h => h.ge)

/-- Math Workspace anchor: h-df5595251c46590c -/
def thresholdIndicator (n k : ℕ) (i : Fin n) (T : LabelledTree (Fin n)) : ℚ :=
  if k≤T.val.degree i-1 then 1 else 0

/-- Math Workspace anchor: h-df5595251c46590c -/
def thresholdCount (n k : ℕ) (T : LabelledTree (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => k≤T.val.degree i-1)).card

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdCount_indicator_sum (n k : ℕ) (T : LabelledTree (Fin n)) :
    (thresholdCount n k T:ℚ)=∑ i : Fin n,thresholdIndicator n k i T := by
  unfold thresholdCount thresholdIndicator
  rw [sum_boole]

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdIndicator_mean (n k : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeExpect n (thresholdIndicator n k i)=thresholdP n k :=
  (uniformTreeExpect_indicator n _).trans (thresholdP_actual n hn k i)

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdIndicator_cov_diag (n k : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeCov n (thresholdIndicator n k i) (thresholdIndicator n k i) =
      thresholdP n k*(1-thresholdP n k) := by
  have hs (T : LabelledTree (Fin n)) : thresholdIndicator n k i T*thresholdIndicator n k i T=
      thresholdIndicator n k i T := by unfold thresholdIndicator; split <;> norm_num
  unfold uniformTreeCov finiteUniformCov
  simp_rw [hs]
  change uniformTreeExpect n _ - uniformTreeExpect n _*uniformTreeExpect n _=_
  rw [thresholdIndicator_mean n k hn i]
  ring

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdIndicator_cov_off (n k : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j) :
    uniformTreeCov n (thresholdIndicator n k i) (thresholdIndicator n k j)≤0 := by
  have he : (fun T => thresholdIndicator n k i T*thresholdIndicator n k j T)=
      fun T => if k≤T.val.degree i-1 ∧ k≤T.val.degree j-1 then 1 else 0 := by
    funext T
    by_cases hi : k≤T.val.degree i-1 <;> by_cases hj : k≤T.val.degree j-1 <;>
      simp [thresholdIndicator,hi,hj]
  unfold uniformTreeCov finiteUniformCov
  rw [he]
  change uniformTreeExpect n _ - uniformTreeExpect n _*uniformTreeExpect n _≤0
  rw [uniformTreeExpect_indicator,thresholdIndicator_mean n k hn i,thresholdIndicator_mean n k hn j]
  have h := distinctTree_threshold_negative n hn i j hij k k
  rw [thresholdP_actual n hn k i,thresholdP_actual n hn k j] at h
  exact sub_nonpos.mpr h

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdCount_mean (n k : ℕ) (hn : 2≤n) :
    uniformTreeExpect n (fun T => (thresholdCount n k T:ℚ))=(n:ℚ)*thresholdP n k := by
  unfold uniformTreeExpect
  simp_rw [thresholdCount_indicator_sum]
  rw [finiteUniformMean_sum]
  have h (i : Fin n) : finiteUniformMean (thresholdIndicator n k i)=thresholdP n k :=
    thresholdIndicator_mean n k hn i
  simp_rw [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Math Workspace anchor: h-df5595251c46590c -/
def thresholdVariance (n k : ℕ) : ℚ :=
  uniformTreeCov n (fun T => (thresholdCount n k T:ℚ)) (fun T => (thresholdCount n k T:ℚ))

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdVariance_bound (n k : ℕ) (hn : 2≤n) :
    thresholdVariance n k≤(n:ℚ)*thresholdP n k := by
  have he : (fun T : LabelledTree (Fin n) => (thresholdCount n k T:ℚ)) =
      fun T => ∑ i,thresholdIndicator n k i T := funext (thresholdCount_indicator_sum n k)
  unfold thresholdVariance
  rw [he]
  unfold uniformTreeCov
  rw [finiteUniformCov_sum_left]
  simp_rw [finiteUniformCov_sum_right]
  change (∑ i : Fin n,∑ j : Fin n,uniformTreeCov n _ _)≤_
  have h (i j : Fin n) : uniformTreeCov n (thresholdIndicator n k i) (thresholdIndicator n k j)≤
      if i=j then thresholdP n k else 0 := by
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl,thresholdIndicator_cov_diag n k hn i]
      nlinarith [sq_nonneg (thresholdP n k)]
    · rw [if_neg hij]
      exact thresholdIndicator_cov_off n k hn i j hij
  calc
    _ ≤ ∑ i : Fin n,∑ j : Fin n,if i=j then thresholdP n k else 0 :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))
    _ = _ := by simp_rw [sum_ite_eq,Finset.mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Math Workspace anchor: h-df5595251c46590c -/
def thresholdMean (n k : ℕ) : ℚ := (n:ℚ)*thresholdP n k

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdVariance_centered (n k : ℕ) (hn : 2≤n) :
    thresholdVariance n k=uniformTreeExpect n (fun T => ((thresholdCount n k T:ℚ)-thresholdMean n k)^2) := by
  haveI : Nonempty (LabelledTree (Fin n)) :=
    ⟨(pruferBijection n hn).symm (fun _ => ⟨0,by omega⟩)⟩
  let f : LabelledTree (Fin n)→ℚ := fun T => thresholdCount n k T
  let μ := thresholdMean n k
  have hm : finiteUniformMean f=μ := thresholdCount_mean n k hn
  have he : (fun T : LabelledTree (Fin n) => (f T-μ)^2)=
      fun T => f T*f T+(-2*μ)*f T+μ^2 := by funext T; ring
  change finiteUniformCov f f=finiteUniformMean (fun T => (f T-μ)^2)
  rw [he,finiteUniformMean_add,finiteUniformMean_add,finiteUniformMean_const_mul,
    finiteUniformMean_const,finiteUniformCov,hm]
  ring

/-- Math Workspace anchor: h-df5595251c46590c -/
def thresholdNone (n k : ℕ) : ℚ := uniformTreeProb n (fun T => thresholdCount n k T=0)

/-- Math Workspace anchor: h-df5595251c46590c -/
def thresholdSome (n k : ℕ) : ℚ := uniformTreeProb n (fun T => ∃ i : Fin n,k≤T.val.degree i-1)

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdNone_bound (n k : ℕ) (hn : 2≤n) (hμ : 0<thresholdMean n k) :
    thresholdNone n k≤1/thresholdMean n k := by
  let μ := thresholdMean n k
  have h : finiteUniformMean (fun T : LabelledTree (Fin n) =>
      μ^2*(if thresholdCount n k T=0 then 1 else 0))≤
      finiteUniformMean (fun T => ((thresholdCount n k T:ℚ)-μ)^2) := by
    apply finiteUniformMean_mono
    intro T
    by_cases hT : thresholdCount n k T=0
    · simp [hT]
    · simp [hT,sq_nonneg]
  rw [finiteUniformMean_const_mul] at h
  change μ^2*uniformTreeExpect n _≤uniformTreeExpect n _ at h
  rw [uniformTreeExpect_indicator,←thresholdVariance_centered n k hn] at h
  have hv := thresholdVariance_bound n k hn
  change thresholdVariance n k≤μ at hv
  have hh : μ^2*thresholdNone n k≤μ := h.trans hv
  change thresholdNone n k≤1/μ
  apply (le_div_iff₀ hμ).mpr
  have hμ2 : 0<μ := hμ
  have h' : μ*(thresholdNone n k*μ)≤μ*1 := by nlinarith only [hh]
  exact le_of_mul_le_mul_left h' hμ2

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdSome_compl (n k : ℕ) (hn : 2≤n) :
    thresholdSome n k=1-thresholdNone n k := by
  have he : (fun T : LabelledTree (Fin n) => ∃ i : Fin n,k≤T.val.degree i-1)=
      fun T => ¬thresholdCount n k T=0 := by
    funext T
    apply propext
    unfold thresholdCount
    change (∃ i : Fin n,k≤T.val.degree i-1) ↔ (univ.filter (fun i : Fin n => k≤T.val.degree i-1)).card≠0
    rw [←Nat.pos_iff_ne_zero,card_pos]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,(mem_filter.mp hi).2⟩
  unfold thresholdSome thresholdNone
  rw [he,uniformTreeProb_compl n hn]

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem countMinusOne_mean (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeExpect n (fun T => (T.val.degree i-1:ℕ))=((n-2:ℕ):ℚ)/(n:ℚ) := by
  haveI : Nonempty (LabelledTree (Fin n)) :=
    ⟨(pruferBijection n hn).symm (fun _ => ⟨0,by omega⟩)⟩
  have h := actualTreeDegree_mean n hn i
  have he : actualTreeDegree n i = fun T => 1+((T.val.degree i-1:ℕ):ℚ) := by
    funext T
    unfold actualTreeDegree
    rw [Nat.cast_sub (prufer_actualDegree_pos n hn T i)]
    push_cast
    ring
  rw [he] at h
  change finiteUniformMean (fun T : LabelledTree (Fin n) => 1+((T.val.degree i-1:ℕ):ℚ))=_ at h
  rw [finiteUniformMean_add,finiteUniformMean_const] at h
  change finiteUniformMean (fun T : LabelledTree (Fin n) => ((T.val.degree i-1:ℕ):ℚ))=_
  linarith

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdP_markov (n k : ℕ) (hn : 2≤n) (hk : 0<k) :
    thresholdP n k≤1/(k:ℚ) := by
  let i : Fin n := ⟨0,by omega⟩
  have h : finiteUniformMean (fun T : LabelledTree (Fin n) => (k:ℚ)*thresholdIndicator n k i T)≤
      finiteUniformMean (fun T : LabelledTree (Fin n) => ((T.val.degree i-1:ℕ):ℚ)) := by
    apply finiteUniformMean_mono
    intro T
    unfold thresholdIndicator
    split
    · simpa using (show (k:ℚ)≤((T.val.degree i-1:ℕ):ℚ) by exact_mod_cast ‹k≤T.val.degree i-1›)
    · simp
  rw [finiteUniformMean_const_mul] at h
  change (k:ℚ)*uniformTreeExpect n (thresholdIndicator n k i)≤uniformTreeExpect n _ at h
  rw [thresholdIndicator_mean n k hn i,countMinusOne_mean n hn i] at h
  have hn0 : 0<(n:ℚ) := by exact_mod_cast (show 0<n by omega)
  have hk0 : 0<(k:ℚ) := by exact_mod_cast hk
  have hle : ((n-2:ℕ):ℚ)/(n:ℚ)≤1 := (div_le_one hn0).mpr (by exact_mod_cast Nat.sub_le n 2)
  apply (le_div_iff₀ hk0).mpr
  rw [mul_comm]
  exact h.trans hle


/- The single-box asymptotics, with variable threshold. The factorial is factored
out exactly, and the falling product and residual power are controlled directly. -/
/-- Math Workspace anchor: h-df5595251c46590c -/
theorem pointP_factorial_identity (n k : ℕ) (hn : 2≤n) :
    (pointP n k:ℝ)*(k.factorial:ℝ)=
      ((n-2).descFactorial k:ℝ)/(n:ℝ)^k*(1-1/(n:ℝ))^(n-2-k) := by
  rw [←pointP_actual n hn k ⟨0,by omega⟩,degreeMinusOne_distribution n hn _ k]
  push_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_pow,one_pow]
  ring

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem fallingProduct_identity (n k : ℕ) (hn : 2≤n) (hk : k≤n-2) :
    ((n-2).descFactorial k:ℝ)/(n:ℝ)^k =
      ∏ j∈range k, (1-(2+(j:ℝ))/(n:ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  rw [show (n:ℝ)^k=(∏ _j∈range k,(n:ℝ)) by simp,←Finset.prod_div_distrib]
  have hn0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j≤n-2),Nat.cast_sub hn]
  push_cast
  field_simp
  ring

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem fallingProduct_bounds (n k : ℕ) (hn : 2≤n) (hk : k≤n-2) :
    1-(k:ℝ)*((k:ℝ)+2)/(n:ℝ)≤((n-2).descFactorial k:ℝ)/(n:ℝ)^k ∧
    ((n-2).descFactorial k:ℝ)/(n:ℝ)^k≤1 := by
  rw [fallingProduct_identity n k hn hk]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hk' : (k:ℝ)+2≤(n:ℝ) := by exact_mod_cast (show k+2≤n by omega)
  have hbase : 0≤1-((k:ℝ)+2)/(n:ℝ) := sub_nonneg.mpr ((div_le_one hn0).mpr hk')
  have hlow : (1-((k:ℝ)+2)/(n:ℝ))^k≤∏ j∈range k,(1-(2+(j:ℝ))/(n:ℝ)) := by
    rw [←show (∏ _j∈range k,(1-((k:ℝ)+2)/(n:ℝ)))=(1-((k:ℝ)+2)/(n:ℝ))^k by simp]
    apply Finset.prod_le_prod (fun _ _ => hbase)
    intro j hj
    have hj' : (j:ℝ)≤k := by exact_mod_cast (mem_range.mp hj).le
    linarith [div_le_div_of_nonneg_right (show 2+(j:ℝ)≤(k:ℝ)+2 by linarith) hn0.le]
  have H := one_add_mul_le_pow (a:=-(((k:ℝ)+2)/(n:ℝ))) (by linarith : -2≤-(((k:ℝ)+2)/(n:ℝ))) k
  have hlow' : 1-(k:ℝ)*((k:ℝ)+2)/(n:ℝ)≤(1-((k:ℝ)+2)/(n:ℝ))^k := by
    convert H using 1; ring
  refine ⟨hlow'.trans hlow,?_⟩
  calc
    _ ≤ ∏ _j∈range k,(1:ℝ) := by
      apply Finset.prod_le_prod
      · intro j hj
        have hj' : (j:ℝ)+2≤(n:ℝ) := by exact_mod_cast (show j+2≤n by have := mem_range.mp hj; omega)
        exact sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
      · intro j _
        have hpos : 0≤(2+(j:ℝ))/(n:ℝ) := by positivity
        linarith
    _ = 1 := by simp

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem residualPower_bounds (n k : ℕ) (hn : 2≤n) (hk : k≤n-2) :
    0≤(1-1/(n:ℝ))^(n-2-k)-(1-1/(n:ℝ))^(n-2) ∧
    (1-1/(n:ℝ))^(n-2-k)-(1-1/(n:ℝ))^(n-2)≤(k:ℝ)/n := by
  let A : ℝ := 1-1/(n:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hA0 : 0≤A := sub_nonneg.mpr ((div_le_one hn0).mpr hn1)
  have hA1 : A≤1 := by dsimp [A]; linarith [show 0≤1/(n:ℝ) by positivity]
  have hAk : A^k≤1 := by exact pow_le_one₀ hA0 hA1
  have hc := (leafPower_difference_bounds hA0 hA1 k).2
  simp only [one_pow] at hc
  have hh : 1-A^k≤(k:ℝ)/n := by
    dsimp [A] at hc
    convert hc using 1; ring
  change 0≤A^(n-2-k)-A^(n-2) ∧ A^(n-2-k)-A^(n-2)≤(k:ℝ)/n
  rw [←pow_sub_mul_pow A hk] 
  have he : A^(n-2-k)-A^(n-2-k)*A^k=A^(n-2-k)*(1-A^k) := by ring
  rw [he]
  exact ⟨mul_nonneg (pow_nonneg hA0 _) (sub_nonneg.mpr hAk),
    (mul_le_of_le_one_left (sub_nonneg.mpr hAk) (pow_le_one₀ hA0 hA1)).trans hh⟩

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem rarePoint_limit_general (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop,k n≤n-2)
    (hk1 : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hk2 : Tendsto (fun n => (k n:ℝ)^2/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (pointP n (k n):ℝ)*((k n).factorial:ℝ)) atTop (𝓝 (Real.exp (-1))) := by
  have hErr := hk2.add (hk1.const_mul (2:ℝ))
  simp only [mul_zero,add_zero] at hErr
  have hB : Tendsto (fun n => 1-(k n:ℝ)*((k n:ℝ)+2)/(n:ℝ)) atTop (𝓝 1) := by
    have h := hErr.const_sub 1
    simp only [sub_zero] at h
    apply h.congr
    intro n
    ring
  have hprod : Tendsto (fun n : ℕ => ((n-2).descFactorial (k n):ℝ)/(n:ℝ)^(k n)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hB tendsto_const_nhds
      ((hk.and (eventually_ge_atTop (2:ℕ))).mono (fun n h => (fallingProduct_bounds n (k n) h.2 h.1).1))
      ((hk.and (eventually_ge_atTop (2:ℕ))).mono (fun n h => (fallingProduct_bounds n (k n) h.2 h.1).2))
  have hD : Tendsto (fun n : ℕ => (1-1/(n:ℝ))^(n-2-k n)-(1-1/(n:ℝ))^(n-2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk1
      ((hk.and (eventually_ge_atTop (2:ℕ))).mono (fun n h => (residualPower_bounds n (k n) h.2 h.1).1))
      ((hk.and (eventually_ge_atTop (2:ℕ))).mono (fun n h => (residualPower_bounds n (k n) h.2 h.1).2))
  have hfull : Tendsto (fun n : ℕ => (1-1/(n:ℝ))^(n-2)) atTop (𝓝 (Real.exp (-1))) := by
    simpa using jointResidualPower_limit 1 2
  have hres : Tendsto (fun n : ℕ => (1-1/(n:ℝ))^(n-2-k n)) atTop (𝓝 (Real.exp (-1))) := by
    have h := hD.add hfull
    simp only [zero_add] at h
    exact h.congr (fun n => sub_add_cancel _ _)
  have h := hprod.mul hres
  simp only [one_mul] at h
  exact h.congr' ((hk.and (eventually_ge_atTop (2:ℕ))).mono
    (fun n h => (pointP_factorial_identity n (k n) h.2).symm))


/-- Math Workspace anchor: h-df5595251c46590c -/
def sqrtLogThreshold (n : ℕ) : ℕ := ⌊Real.sqrt (Real.log (n:ℝ))⌋₊

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_floor (n : ℕ) :
    (sqrtLogThreshold n:ℝ)≤Real.sqrt (Real.log (n:ℝ)) :=
  Nat.floor_le (Real.sqrt_nonneg _)

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_sq (n : ℕ) : (sqrtLogThreshold n:ℝ)^2≤Real.log (n:ℝ) := by
  have h := sqrtLogThreshold_floor n
  have h0 : 0≤(sqrtLogThreshold n:ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt (Real.log_natCast_nonneg n)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (Real.sqrt_nonneg (Real.log (n:ℝ))) h0)]

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_atTop : Tendsto sqrtLogThreshold atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem logNat_div_nat_limit :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_sq_div_limit :
    Tendsto (fun n => (sqrtLogThreshold n:ℝ)^2/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds logNat_div_nat_limit
    (fun _ => by positivity)
    (fun n => div_le_div_of_nonneg_right (sqrtLogThreshold_sq n) (Nat.cast_nonneg n))

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_div_sqrt_limit :
    Tendsto (fun n : ℕ => (sqrtLogThreshold n:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp sqrtLogThreshold_sq_div_limit
  simp only [Real.sqrt_zero] at h
  refine h.congr (fun n => ?_)
  change Real.sqrt ((sqrtLogThreshold n:ℝ)^2/(n:ℝ))=(sqrtLogThreshold n:ℝ)/Real.sqrt (n:ℝ)
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _ : 0≤(sqrtLogThreshold n:ℝ))]

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_div_limit :
    Tendsto (fun n => (sqrtLogThreshold n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have h (n : ℕ) : (sqrtLogThreshold n:ℝ)≤(sqrtLogThreshold n:ℝ)^2 := by
    by_cases hz : sqrtLogThreshold n=0
    · simp [hz]
    · have h1 : (1:ℝ)≤sqrtLogThreshold n := by exact_mod_cast (show 1≤sqrtLogThreshold n by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤(sqrtLogThreshold n:ℝ) by positivity)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sqrtLogThreshold_sq_div_limit
    (fun _ => by positivity) (fun n => div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg n))

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_eventually_valid : ∀ᶠ n in atTop,sqrtLogThreshold n≤n-2 := by
  filter_upwards [sqrtLogThreshold_div_limit.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    eventually_ge_atTop (4:ℕ)] with n hk hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h2 : (sqrtLogThreshold n:ℝ)/(n:ℝ)<1/2 := hk
  have h3 := (div_lt_iff₀ hn0).mp h2
  have hcast : ((2*sqrtLogThreshold n:ℕ):ℝ)<(n:ℝ) := by push_cast; linarith
  have hnat : 2*sqrtLogThreshold n<n := by exact_mod_cast hcast
  omega

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_point_limit :
    Tendsto (fun n => (pointP n (sqrtLogThreshold n):ℝ)*((sqrtLogThreshold n).factorial:ℝ))
      atTop (𝓝 (Real.exp (-1))) :=
  rarePoint_limit_general sqrtLogThreshold sqrtLogThreshold_eventually_valid
    sqrtLogThreshold_div_limit sqrtLogThreshold_sq_div_limit

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem logFactorial_upper (k : ℕ) : Real.log (k.factorial:ℝ)≤(k:ℝ)*Real.log (k:ℝ) := by
  have h : (k.factorial:ℝ)≤(k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hp : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  simpa [Real.log_pow] using Real.log_le_log hp h

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_logFactorial_limit :
    Tendsto (fun n => Real.log ((sqrtLogThreshold n).factorial:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have hlog := logNat_div_nat_limit.comp sqrtLogThreshold_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (Eventually.of_forall (fun n => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))) ?_
  filter_upwards [sqrtLogThreshold_atTop.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with n hk hn
  have hk0 : 0<(sqrtLogThreshold n:ℝ) := by exact_mod_cast (show 0<sqrtLogThreshold n by omega)
  have hlogn : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hlogk : 0≤Real.log (sqrtLogThreshold n:ℝ) := Real.log_natCast_nonneg _
  change Real.log ((sqrtLogThreshold n).factorial:ℝ)/Real.log (n:ℝ)≤
    Real.log (sqrtLogThreshold n:ℝ)/(sqrtLogThreshold n:ℝ)
  refine (div_le_div_of_nonneg_right (logFactorial_upper (sqrtLogThreshold n)) hlogn.le).trans ?_
  apply (div_le_div_iff₀ hlogn hk0).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr (sqrtLogThreshold_sq n)) hlogk]

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem factorialRatio_atTop_of_log (k : ℕ→ℕ) (L : ℝ) (hL : L<1)
    (h : Tendsto (fun n => Real.log ((k n).factorial:ℝ)/Real.log (n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)/((k n).factorial:ℝ)) atTop atTop := by
  let r : ℝ := (1-L)/2
  have hr : 0<r := by dsimp [r]; linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall : Tendsto (fun n : ℕ => Real.exp (Real.log (n:ℝ)*r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hlog.atTop_mul_const hr)
  refine tendsto_atTop_mono' atTop ?_ hsmall
  filter_upwards [h.eventually (gt_mem_nhds (show L<1-r by dsimp [r]; linarith)),eventually_ge_atTop (2:ℕ)]
    with n hn hn2
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hlf : 0<((k n).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hln : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hh : Real.log ((k n).factorial:ℝ)/Real.log (n:ℝ)<1-r := hn
  have hb := (div_lt_iff₀ hln).mp hh
  have he : Real.exp (Real.log ((n:ℝ)/((k n).factorial:ℝ)))=(n:ℝ)/((k n).factorial:ℝ) :=
    Real.exp_log (div_pos hn0 hlf)
  rw [←he,Real.exp_le_exp,Real.log_div hn0.ne' hlf.ne']
  linarith

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_factorialRatio_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)/((sqrtLogThreshold n).factorial:ℝ)) atTop atTop :=
  factorialRatio_atTop_of_log sqrtLogThreshold 0 (by norm_num) sqrtLogThreshold_logFactorial_limit

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdMean_atTop_general (k : ℕ→ℕ)
    (hpoint : Tendsto (fun n => (pointP n (k n):ℝ)*((k n).factorial:ℝ)) atTop (𝓝 (Real.exp (-1))))
    (hfac : Tendsto (fun n : ℕ => (n:ℝ)/((k n).factorial:ℝ)) atTop atTop) :
    Tendsto (fun n => (thresholdMean n (k n):ℝ)) atTop atTop := by
  have h := hfac.atTop_mul_pos (Real.exp_pos _) hpoint
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hp : (pointP n (k n):ℝ)≤(thresholdP n (k n):ℝ) := by exact_mod_cast pointP_le_thresholdP n (k n) hn
  have hf : ((k n).factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero (k n))
  have he : (n:ℝ)/((k n).factorial:ℝ)*((pointP n (k n):ℝ)*((k n).factorial:ℝ)) =
      (n:ℝ)*(pointP n (k n):ℝ) := by field_simp
  rw [he,thresholdMean,Rat.cast_mul,Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdNone_limit_general (k : ℕ→ℕ)
    (hmean : Tendsto (fun n => (thresholdMean n (k n):ℝ)) atTop atTop) :
    Tendsto (fun n => (thresholdNone n (k n):ℝ)) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp hmean
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      (Eventually.of_forall (fun n => by exact_mod_cast uniformTreeProb_nonneg n (fun T => thresholdCount n (k n) T=0))) ?_
  filter_upwards [hmean.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with n hμ hn
  have hμ0 : 0<thresholdMean n (k n) := by
    have : (0:ℝ)<(thresholdMean n (k n):ℝ) := by linarith
    exact_mod_cast this
  have h := thresholdNone_bound n (k n) hn hμ0
  simpa [one_div] using (show (thresholdNone n (k n):ℝ)≤((1/thresholdMean n (k n):ℚ):ℝ) by exact_mod_cast h)

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem thresholdSome_limit_general (k : ℕ→ℕ)
    (hmean : Tendsto (fun n => (thresholdMean n (k n):ℝ)) atTop atTop) :
    Tendsto (fun n => (thresholdSome n (k n):ℝ)) atTop (𝓝 1) := by
  have h := (thresholdNone_limit_general k hmean).const_sub 1
  simp only [sub_zero] at h
  refine h.congr' ((eventually_ge_atTop (2:ℕ)).mono fun n hn => ?_)
  change 1-(thresholdNone n (k n):ℝ)=(thresholdSome n (k n):ℝ)
  rw [thresholdSome_compl n (k n) hn]
  push_cast
  rfl

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_mean_atTop :
    Tendsto (fun n => (thresholdMean n (sqrtLogThreshold n):ℝ)) atTop atTop :=
  thresholdMean_atTop_general sqrtLogThreshold sqrtLogThreshold_point_limit sqrtLogThreshold_factorialRatio_atTop

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_single_limit :
    Tendsto (fun n => (thresholdP n (sqrtLogThreshold n):ℝ)) atTop (𝓝 0) := by
  have hK : Tendsto (fun n => (sqrtLogThreshold n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp sqrtLogThreshold_atTop
  have hi := tendsto_inv_atTop_zero.comp hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [←thresholdP_actual n hn (sqrtLogThreshold n) ⟨0,by omega⟩]
    exact_mod_cast uniformTreeProb_nonneg n _
  · filter_upwards [eventually_ge_atTop (2:ℕ),sqrtLogThreshold_atTop.eventually_ge_atTop 1] with n hn hk
    have h := thresholdP_markov n (sqrtLogThreshold n) hn (by omega)
    simpa [one_div] using (show (thresholdP n (sqrtLogThreshold n):ℝ)≤((1/(sqrtLogThreshold n:ℚ)):ℝ) by exact_mod_cast h)

/-- Math Workspace anchor: h-df5595251c46590c -/
theorem sqrtLogThreshold_some_limit :
    Tendsto (fun n => (thresholdSome n (sqrtLogThreshold n):ℝ)) atTop (𝓝 1) :=
  thresholdSome_limit_general sqrtLogThreshold sqrtLogThreshold_mean_atTop

end
end MathLibrary.AnalyticCombinatorics
