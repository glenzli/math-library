import MathLibrary.AnalyticCombinatorics.PruferLeafVariance

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter Asymptotics
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-dc0962d15c45065e -/
def fourWord (T : LabelledTree (Fin 4)) : Fin 2 → Fin 4 :=
  pruferBijection 4 (by omega) T

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourWord_leaf_iff (T : LabelledTree (Fin 4)) (i : Fin 4) :
    T.val.degree i=1 ↔ fourWord T 0≠i ∧ fourWord T 1≠i := by
  have h := pruferBijection_occurrences 4 (by omega) T i
  change (univ.filter (fun k : Fin 2 => fourWord T k=i)).card=T.val.degree i-1 at h
  have hp := prufer_actualDegree_pos 4 (by omega) T i
  have he : T.val.degree i=1 ↔ (univ.filter (fun k : Fin 2 => fourWord T k=i)).card=0 := by omega
  rw [he,card_eq_zero,filter_eq_empty_iff]
  simp [Fin.forall_fin_two]
  
/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourWord_leaf_count (T : LabelledTree (Fin 4)) :
    actualLeafCount 4 T = if fourWord T 0=fourWord T 1 then 3 else 2 := by
  unfold actualLeafCount
  by_cases h : fourWord T 0=fourWord T 1
  · rw [if_pos h]
    have he : univ.filter (fun i : Fin 4 => T.val.degree i=1) =
        univ.erase (fourWord T 0) := by
      ext i
      simp [fourWord_leaf_iff,←h,ne_comm]
    rw [he,card_erase_of_mem (Finset.mem_univ _)]
    simp
  · rw [if_neg h]
    have he : univ.filter (fun i : Fin 4 => T.val.degree i=1) =
        (univ.erase (fourWord T 0)).erase (fourWord T 1) := by
      ext i
      simp [fourWord_leaf_iff,ne_comm,and_comm]
    rw [he,card_erase_of_mem (by simpa using Ne.symm h),card_erase_of_mem (Finset.mem_univ _)]
    simp

/-- Math Workspace anchor: h-dc0962d15c45065e -/
def fourEqualWordsEquiv : {f : Fin 2→Fin 4 // f 0=f 1} ≃ Fin 4 where
  toFun f := f.val 0
  invFun i := ⟨fun _ => i,rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact f.property
  right_inv _ := rfl

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourWords_count : Nat.card (Fin 2→Fin 4)=16 := by
  rw [finiteWord_card]
  norm_num

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourEqualWords_count : Nat.card {f : Fin 2→Fin 4 // f 0=f 1}=4 := by
  rw [Nat.card_congr fourEqualWordsEquiv]
  simp

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourUnequalWords_count : Nat.card {f : Fin 2→Fin 4 // f 0≠f 1}=12 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have h := fourEqualWords_count
  rw [Nat.card_eq_fintype_card] at h
  rw [h]
  simp

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourLeaves_three_count :
    Nat.card {T : LabelledTree (Fin 4) // actualLeafCount 4 T=3}=4 := by
  let e : LabelledTree (Fin 4) ≃ (Fin 2→Fin 4) := pruferBijection 4 (by omega)
  have he (T : LabelledTree (Fin 4)) : actualLeafCount 4 T=3 ↔ e T 0=e T 1 := by
    change actualLeafCount 4 T=3 ↔ fourWord T 0=fourWord T 1
    rw [fourWord_leaf_count]
    split <;> simp_all
  let E : {T : LabelledTree (Fin 4) // actualLeafCount 4 T=3} ≃ {f : Fin 2→Fin 4 // f 0=f 1} := Equiv.subtypeEquiv e he
  rw [Nat.card_congr E]
  exact fourEqualWords_count

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourLeaves_two_count :
    Nat.card {T : LabelledTree (Fin 4) // actualLeafCount 4 T=2}=12 := by
  let e : LabelledTree (Fin 4) ≃ (Fin 2→Fin 4) := pruferBijection 4 (by omega)
  have he (T : LabelledTree (Fin 4)) : actualLeafCount 4 T=2 ↔ e T 0≠e T 1 := by
    change actualLeafCount 4 T=2 ↔ fourWord T 0≠fourWord T 1
    rw [fourWord_leaf_count]
    split <;> simp_all
  let E : {T : LabelledTree (Fin 4) // actualLeafCount 4 T=2} ≃ {f : Fin 2→Fin 4 // f 0≠f 1} := Equiv.subtypeEquiv e he
  rw [Nat.card_congr E]
  exact fourUnequalWords_count

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourLeaves_distribution (k : ℕ) :
    uniformTreeProb 4 (fun T => actualLeafCount 4 T=k) =
      if k=3 then 1/4 else if k=2 then 3/4 else 0 := by
  unfold uniformTreeProb
  rw [cayley_unrooted 4 (by omega)]
  by_cases h3 : k=3
  · subst k
    rw [fourLeaves_three_count]
    norm_num
  · rw [if_neg h3]
    by_cases h2 : k=2
    · subst k
      rw [fourLeaves_two_count]
      norm_num
    · rw [if_neg h2]
      haveI : IsEmpty {T : LabelledTree (Fin 4) // actualLeafCount 4 T=k} := ⟨fun T => by
        have h := T.property
        rw [fourWord_leaf_count] at h
        split at h <;> omega⟩
      simp

/-- Math Workspace anchor: h-dc0962d15c45065e -/
def fourLeafBernoulli (T : LabelledTree (Fin 4)) : ℚ :=
  if actualLeafCount 4 T=3 then 1 else 0

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourLeafBernoulli_mean : uniformTreeExpect 4 fourLeafBernoulli=1/4 := by
  unfold fourLeafBernoulli
  rw [uniformTreeExpect_indicator,fourLeaves_distribution]
  norm_num

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourLeafBernoulli_count (T : LabelledTree (Fin 4)) :
    (actualLeafCount 4 T:ℚ)=2+fourLeafBernoulli T := by
  unfold fourLeafBernoulli
  rw [fourWord_leaf_count]
  split <;> norm_num

/-- Math Workspace anchor: h-dc0962d15c45065e -/
theorem fourLeaves_mean_variance :
    uniformTreeExpect 4 (fun T => (actualLeafCount 4 T:ℚ))=9/4 ∧
      actualLeafVariance 4=3/16 := by
  haveI : Nonempty (LabelledTree (Fin 4)) :=
    ⟨(pruferBijection 4 (by omega)).symm (fun _ => 0)⟩
  have he : (fun T : LabelledTree (Fin 4) => (actualLeafCount 4 T:ℚ)) =
      fun T => 2+fourLeafBernoulli T := funext fourLeafBernoulli_count
  have hm : finiteUniformMean fourLeafBernoulli=1/4 := fourLeafBernoulli_mean
  constructor
  · unfold uniformTreeExpect
    rw [he,finiteUniformMean_add,finiteUniformMean_const,hm]
    norm_num
  · have he' : (fun T : LabelledTree (Fin 4) => 2+fourLeafBernoulli T) =
        fun T => 1+(1+fourLeafBernoulli T) := by funext T; ring
    unfold actualLeafVariance uniformTreeCov
    rw [he,he',finiteUniformCov_shift_one,finiteUniformCov_shift_one]
    unfold finiteUniformCov
    have hs (T : LabelledTree (Fin 4)) : fourLeafBernoulli T*fourLeafBernoulli T=fourLeafBernoulli T := by
      unfold fourLeafBernoulli
      split <;> norm_num
    simp_rw [hs]
    rw [hm]
    norm_num


/- Statistics on the actual finite class, not a sequence of independently manufactured
degree variables. For valid n the two probabilities refer to different labels. -/
/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeTwoP (n : ℕ) : ℚ :=
  if h : 2≤n then uniformTreeProb n (fun T => T.val.degree (⟨0,by omega⟩ : Fin n)=2) else 0

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeTwoQ (n : ℕ) : ℚ :=
  if h : 2≤n then uniformTreeProb n (fun T => T.val.degree (⟨0,by omega⟩ : Fin n)=2 ∧
    T.val.degree (⟨1,by omega⟩ : Fin n)=2) else 0

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwo_probability (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeProb n (fun T => T.val.degree i=2)=degreeTwoP n := by
  rw [degreeTwoP,dif_pos hn]
  simpa using singleDegree_relabel_event n i (⟨0,by omega⟩ : Fin n) ({2}:Set ℕ)

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoPair_probability (n : ℕ) (hn : 2≤n) (i j : Fin n) (hij : i≠j) :
    uniformTreeProb n (fun T => T.val.degree i=2 ∧ T.val.degree j=2)=degreeTwoQ n := by
  rw [degreeTwoQ,dif_pos hn]
  exact degreePair_probability_relabel hij (show (⟨0,by omega⟩ : Fin n)≠⟨1,by omega⟩ by
    intro h; have := congrArg Fin.val h; simp at this) 2 2

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoP_limit : Tendsto (fun n => (degreeTwoP n:ℝ)) atTop (𝓝 (Real.exp (-1))) := by
  refine (singleDegree_two_limit 0).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [singleDegreeEvent,dif_pos ⟨hn,by omega⟩,degreeTwoP,dif_pos hn]
  rfl

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoQ_joint (n : ℕ) (hn : 2≤n) :
    (degreeTwoQ n:ℝ)=jointTreeMass n 2 (fun _ => 1) := by
  rw [degreeTwoQ,dif_pos hn,jointTreeMass,dif_pos ⟨hn,hn⟩]
  congr 1
  congr 1
  funext T
  apply propext
  rw [funext_iff,Fin.forall_fin_two]
  change T.val.degree (⟨0,by omega⟩ : Fin n)=2 ∧
    T.val.degree (⟨1,by omega⟩ : Fin n)=2 ↔
    T.val.degree (⟨0,by omega⟩ : Fin n)-1=1 ∧ T.val.degree (⟨1,by omega⟩ : Fin n)-1=1
  omega

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoQ_limit : Tendsto (fun n => (degreeTwoQ n:ℝ)) atTop (𝓝 (Real.exp (-2))) := by
  have h := jointTreeMass_pointwise 2 (fun _ => 1)
  rw [jointPoissonMass_formula] at h
  have he : Real.exp (-(2:ℕ):ℝ)/(∏ i : Fin 2,((1:ℕ).factorial:ℝ))=Real.exp (-2) := by norm_num
  rw [he] at h
  exact h.congr' ((eventually_ge_atTop (2:ℕ)).mono (fun n hn => (degreeTwoQ_joint n hn).symm))

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeTwoIndicator (n : ℕ) (i : Fin n) (T : LabelledTree (Fin n)) : ℚ :=
  if T.val.degree i=2 then 1 else 0

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeTwoCount (n : ℕ) (T : LabelledTree (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => T.val.degree i=2)).card

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeAtLeastThreeCount (n : ℕ) (T : LabelledTree (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => 3≤T.val.degree i)).card

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoCount_indicator_sum (n : ℕ) (T : LabelledTree (Fin n)) :
    (degreeTwoCount n T:ℚ)=∑ i : Fin n,degreeTwoIndicator n i T := by
  unfold degreeTwoCount degreeTwoIndicator
  rw [sum_boole]

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoIndicator_mean (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeExpect n (degreeTwoIndicator n i)=degreeTwoP n :=
  (uniformTreeExpect_indicator n _).trans (degreeTwo_probability n hn i)

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoIndicator_cov (n : ℕ) (hn : 2≤n) (i j : Fin n) :
    uniformTreeCov n (degreeTwoIndicator n i) (degreeTwoIndicator n j) =
      if i=j then degreeTwoP n*(1-degreeTwoP n) else degreeTwoQ n-(degreeTwoP n)^2 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    have hs (T : LabelledTree (Fin n)) : degreeTwoIndicator n i T*degreeTwoIndicator n i T=degreeTwoIndicator n i T := by
      unfold degreeTwoIndicator; split <;> norm_num
    unfold uniformTreeCov finiteUniformCov
    simp_rw [hs]
    change uniformTreeExpect n _ - uniformTreeExpect n _*uniformTreeExpect n _=_
    rw [degreeTwoIndicator_mean n hn i]
    ring
  · rw [if_neg h]
    have he : (fun T : LabelledTree (Fin n) => degreeTwoIndicator n i T*degreeTwoIndicator n j T) =
        fun T => if T.val.degree i=2 ∧ T.val.degree j=2 then 1 else 0 := by
      funext T
      by_cases hi : T.val.degree i=2 <;> by_cases hj : T.val.degree j=2 <;> simp [degreeTwoIndicator,hi,hj]
    unfold uniformTreeCov finiteUniformCov
    rw [he]
    change uniformTreeExpect n _ - uniformTreeExpect n _*uniformTreeExpect n _=_
    rw [uniformTreeExpect_indicator,degreeTwoPair_probability n hn i j h,
      degreeTwoIndicator_mean n hn i,degreeTwoIndicator_mean n hn j]
    ring

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoCount_mean (n : ℕ) (hn : 2≤n) :
    uniformTreeExpect n (fun T => (degreeTwoCount n T:ℚ))=(n:ℚ)*degreeTwoP n := by
  unfold uniformTreeExpect
  simp_rw [degreeTwoCount_indicator_sum]
  rw [finiteUniformMean_sum]
  have h (i : Fin n) : finiteUniformMean (degreeTwoIndicator n i)=degreeTwoP n :=
    degreeTwoIndicator_mean n hn i
  simp_rw [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeTwoCountVariance (n : ℕ) : ℚ :=
  uniformTreeCov n (fun T => (degreeTwoCount n T:ℚ)) (fun T => (degreeTwoCount n T:ℚ))

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoCountVariance_formula (n : ℕ) (hn : 2≤n) :
    degreeTwoCountVariance n=(n:ℚ)*degreeTwoP n*(1-degreeTwoP n)+
      (n:ℚ)*(n-1)*(degreeTwoQ n-(degreeTwoP n)^2) := by
  have he : (fun T : LabelledTree (Fin n) => (degreeTwoCount n T:ℚ)) =
      fun T => ∑ i,degreeTwoIndicator n i T := funext (degreeTwoCount_indicator_sum n)
  unfold degreeTwoCountVariance
  rw [he]
  unfold uniformTreeCov
  rw [finiteUniformCov_sum_left]
  simp_rw [finiteUniformCov_sum_right]
  change (∑ i : Fin n,∑ j : Fin n,uniformTreeCov n _ _)=_
  simp_rw [degreeTwoIndicator_cov n hn]
  let A := degreeTwoP n*(1-degreeTwoP n)
  let B := degreeTwoQ n-(degreeTwoP n)^2
  have hinner (i : Fin n) : (∑ j : Fin n,if i=j then A else B)=A+((n:ℚ)-1)*B := by
    have he (j : Fin n) : (if i=j then A else B)=B+(if i=j then A-B else 0) := by split <;> ring
    simp_rw [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum_ite_eq]
    simp
    ring
  change (∑ i : Fin n,∑ j : Fin n,if i=j then A else B)=
    (n:ℚ)*degreeTwoP n*(1-degreeTwoP n)+(n:ℚ)*(n-1)*B
  simp_rw [hinner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [A,B]
  ring

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeTwoFraction (n : ℕ) (T : LabelledTree (Fin n)) : ℝ := (degreeTwoCount n T:ℝ)/n

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeAtLeastThreeFraction (n : ℕ) (T : LabelledTree (Fin n)) : ℝ :=
  (degreeAtLeastThreeCount n T:ℝ)/n

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoCount_mean_real (n : ℕ) (hn : 2≤n) :
    realUniformTreeMean n (fun T => (degreeTwoCount n T:ℝ))=(n:ℝ)*(degreeTwoP n:ℝ) := by
  have h := realUniformTreeMean_cast n (fun T => (degreeTwoCount n T:ℚ))
  rw [degreeTwoCount_mean n hn] at h
  push_cast at h
  exact h

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoCountVariance_real (n : ℕ) :
    (degreeTwoCountVariance n:ℝ)=realUniformTreeMean n (fun T => (degreeTwoCount n T:ℝ)^2)-
      (realUniformTreeMean n (fun T => (degreeTwoCount n T:ℝ)))^2 := by
  unfold degreeTwoCountVariance uniformTreeCov finiteUniformCov
  rw [←show uniformTreeExpect n (fun T => (degreeTwoCount n T:ℚ)^2) =
      finiteUniformMean (fun T : LabelledTree (Fin n) => (degreeTwoCount n T:ℚ)*(degreeTwoCount n T:ℚ)) by
      unfold uniformTreeExpect; congr 1; funext T; ring]
  change ((uniformTreeExpect n (fun T => (degreeTwoCount n T:ℚ)^2) -
    uniformTreeExpect n (fun T => (degreeTwoCount n T:ℚ))*uniformTreeExpect n (fun T => (degreeTwoCount n T:ℚ)):ℚ):ℝ)=_
  rw [Rat.cast_sub,Rat.cast_mul,←realUniformTreeMean_cast,←realUniformTreeMean_cast]
  push_cast
  ring

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoFraction_mean (n : ℕ) (hn : 2≤n) :
    realUniformTreeMean n (degreeTwoFraction n)=(degreeTwoP n:ℝ) := by
  have he : degreeTwoFraction n = fun T => (n:ℝ)⁻¹*(degreeTwoCount n T:ℝ) := by
    funext T
    unfold degreeTwoFraction
    ring
  rw [he,realUniformTreeMean_mul,degreeTwoCount_mean_real n hn]
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoFractionVariance_formula (n : ℕ) (hn : 2≤n) :
    realUniformTreeMean n (fun T => (degreeTwoFraction n T)^2) -
      (realUniformTreeMean n (degreeTwoFraction n))^2 =
    (n:ℝ)⁻¹*(degreeTwoP n:ℝ)*(1-(degreeTwoP n:ℝ))+
      (1-(n:ℝ)⁻¹)*((degreeTwoQ n:ℝ)-(degreeTwoP n:ℝ)^2) := by
  have he : (fun T : LabelledTree (Fin n) => (degreeTwoFraction n T)^2) =
      fun T => ((n:ℝ)^2)⁻¹*(degreeTwoCount n T:ℝ)^2 := by
    funext T
    unfold degreeTwoFraction
    ring
  rw [he,realUniformTreeMean_mul,degreeTwoFraction_mean n hn]
  have hv := degreeTwoCountVariance_real n
  rw [degreeTwoCountVariance_formula n hn,degreeTwoCount_mean_real n hn] at hv
  push_cast at hv
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp
  linarith only [hv]

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoFraction_mean_limit :
    Tendsto (fun n => realUniformTreeMean n (degreeTwoFraction n)) atTop (𝓝 (Real.exp (-1))) :=
  degreeTwoP_limit.congr' ((eventually_ge_atTop (2:ℕ)).mono (fun n hn => (degreeTwoFraction_mean n hn).symm))

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoFractionVariance_limit :
    Tendsto (fun n => realUniformTreeMean n (fun T => (degreeTwoFraction n T)^2)-
      (realUniformTreeMean n (degreeTwoFraction n))^2) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := degreeTwoP_limit
  have hq := degreeTwoQ_limit
  have h := ((hi.mul hp).mul (hp.const_sub 1)).add
      ((hi.const_sub 1).mul (hq.sub (hp.pow 2)))
  have hex : Real.exp (-2)=Real.exp (-1)^2 := by rw [←Real.exp_nat_mul]; congr 1; norm_num
  rw [hex] at h
  simp at h
  exact h.congr' ((eventually_ge_atTop (2:ℕ)).mono (fun n hn => (degreeTwoFractionVariance_formula n hn).symm))

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeTwoMSE (n : ℕ) : ℝ :=
  realUniformTreeMean n (fun T => (degreeTwoFraction n T-Real.exp (-1))^2)

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoMSE_formula (n : ℕ) (hn : 2≤n) :
    degreeTwoMSE n = (degreeTwoCountVariance n:ℝ)/(n:ℝ)^2+
      ((degreeTwoP n:ℝ)-Real.exp (-1))^2 := by
  let c := Real.exp (-1)
  have he : (fun T : LabelledTree (Fin n) => (degreeTwoFraction n T-c)^2) =
      fun T => ((n:ℝ)^2)⁻¹*(degreeTwoCount n T:ℝ)^2-
        (2*c/(n:ℝ))*(degreeTwoCount n T:ℝ)+c^2 := by
    funext T
    unfold degreeTwoFraction
    ring
  change realUniformTreeMean n (fun T => (degreeTwoFraction n T-c)^2)=
    (degreeTwoCountVariance n:ℝ)/(n:ℝ)^2+((degreeTwoP n:ℝ)-c)^2
  rw [he,realUniformTreeMean_add,realUniformTreeMean_sub,realUniformTreeMean_mul,
    realUniformTreeMean_mul,realUniformTreeMean_const n hn,degreeTwoCountVariance_real,degreeTwoCount_mean_real n hn]
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp
  ring

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoMSE_formula_expanded (n : ℕ) (hn : 2≤n) :
    degreeTwoMSE n = (n:ℝ)⁻¹*(degreeTwoP n:ℝ)*(1-(degreeTwoP n:ℝ))+
      (1-(n:ℝ)⁻¹)*((degreeTwoQ n:ℝ)-(degreeTwoP n:ℝ)^2)+
      ((degreeTwoP n:ℝ)-Real.exp (-1))^2 := by
  rw [degreeTwoMSE_formula n hn,degreeTwoCountVariance_formula n hn]
  push_cast
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeTwoMSE_limit : Tendsto degreeTwoMSE atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := degreeTwoP_limit
  have hq := degreeTwoQ_limit
  have h := ((hi.mul hp).mul (hp.const_sub 1)).add
      ((hi.const_sub 1).mul (hq.sub (hp.pow 2))) |>.add ((hp.sub_const (Real.exp (-1))).pow 2)
  have hex : Real.exp (-2)=Real.exp (-1)^2 := by rw [←Real.exp_nat_mul]; congr 1; norm_num
  rw [hex] at h
  simp at h
  exact h.congr' ((eventually_ge_atTop (2:ℕ)).mono (fun n hn => (degreeTwoMSE_formula_expanded n hn).symm))

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeFraction_partition (n : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) :
    degreeAtLeastThreeFraction n T=1-degreeTwoFraction n T-actualLeafFraction n T := by
  have h (i : Fin n) : (if 3≤T.val.degree i then (1:ℝ) else 0) +
      (if T.val.degree i=2 then 1 else 0) + (if T.val.degree i=1 then 1 else 0)=1 := by
    have hp := prufer_actualDegree_pos n hn T i
    split <;> split <;> split <;> (try omega) <;> norm_num
  have hsum : (degreeAtLeastThreeCount n T:ℝ)+(degreeTwoCount n T:ℝ)+(actualLeafCount n T:ℝ)=n := by
    unfold degreeAtLeastThreeCount degreeTwoCount actualLeafCount
    rw [←sum_boole,←sum_boole,←sum_boole,←sum_add_distrib,←sum_add_distrib]
    simp_rw [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  unfold degreeAtLeastThreeFraction degreeTwoFraction actualLeafFraction
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp
  linarith

/-- Math Workspace anchor: h-128c831275d1e2bd -/
def degreeAtLeastThreeMSE (n : ℕ) : ℝ :=
  realUniformTreeMean n (fun T => (degreeAtLeastThreeFraction n T-(1-2*Real.exp (-1)))^2)

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeAtLeastThreeMSE_bound (n : ℕ) (hn : 2≤n) :
    degreeAtLeastThreeMSE n≤2*degreeTwoMSE n+2*leafMSE n := by
  unfold degreeAtLeastThreeMSE degreeTwoMSE leafMSE
  rw [←realUniformTreeMean_mul,←realUniformTreeMean_mul,←realUniformTreeMean_add]
  apply realUniformTreeMean_mono
  intro T
  rw [degreeFraction_partition n hn T]
  nlinarith [sq_nonneg (degreeTwoFraction n T-actualLeafFraction n T)]

/-- Math Workspace anchor: h-128c831275d1e2bd -/
theorem degreeAtLeastThreeMSE_limit : Tendsto degreeAtLeastThreeMSE atTop (𝓝 0) := by
  have h := (degreeTwoMSE_limit.const_mul (2:ℝ)).add (leafMSE_limit.const_mul (2:ℝ))
  simp only [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)) h
    (Eventually.of_forall (fun n => realUniformTreeMean_nonneg n _ (fun _ => sq_nonneg _)))
    ((eventually_ge_atTop (2:ℕ)).mono degreeAtLeastThreeMSE_bound)

end
end MathLibrary.AnalyticCombinatorics
