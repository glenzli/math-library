import MathLibrary.AnalyticCombinatorics.PruferJointPoisson
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter Asymptotics
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem degreePair_relabel_exists {n : ℕ} {a b i j : Fin n} (hab : a≠b) (hij : i≠j) :
    ∃ e : Equiv.Perm (Fin n), e a=i ∧ e b=j := by
  let e1 := Equiv.swap a i
  let x := e1 b
  have ha : e1 a=i := Equiv.swap_apply_left _ _
  have hx : x≠i := by
    intro h
    exact hab (e1.injective (ha.trans h.symm))
  let e2 := Equiv.swap x j
  refine ⟨e1.trans e2,?_,?_⟩
  · change e2 (e1 a)=i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hx.symm hij
  · change e2 x=j
    exact Equiv.swap_apply_left _ _

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem degreePair_probability_relabel {n : ℕ} {a b i j : Fin n} (hab : a≠b) (hij : i≠j)
    (d e : ℕ) :
    uniformTreeProb n (fun T => T.val.degree a=d ∧ T.val.degree b=e)=
      uniformTreeProb n (fun T => T.val.degree i=d ∧ T.val.degree j=e) := by
  obtain ⟨p,hp,hq⟩ := degreePair_relabel_exists hab hij
  let F := labelledTree_relabel p
  have he (T : LabelledTree (Fin n)) :
      T.val.degree a=d ∧ T.val.degree b=e ↔ (F T).val.degree i=d ∧ (F T).val.degree j=e := by
    have hd := labelledTree_relabel_degree p T a
    have he := labelledTree_relabel_degree p T b
    rw [hp] at hd
    rw [hq] at he
    change T.val.degree a=d ∧ T.val.degree b=e ↔
      (labelledTree_relabel p T).val.degree i=d ∧ (labelledTree_relabel p T).val.degree j=e
    rw [hd,he]
  let E : {T : LabelledTree (Fin n) // T.val.degree a=d ∧ T.val.degree b=e} ≃
      {T : LabelledTree (Fin n) // T.val.degree i=d ∧ T.val.degree j=e} := Equiv.subtypeEquiv F he
  unfold uniformTreeProb
  rw [Nat.card_congr E]

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def leafP (n : ℕ) : ℚ := (1-1/(n:ℚ))^(n-2)
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def leafQ (n : ℕ) : ℚ := (1-2/(n:ℚ))^(n-2)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafPair_probability (n : ℕ) (hn : 3≤n) (i j : Fin n) (hij : i≠j) :
    uniformTreeProb n (fun T => T.val.degree i=1 ∧ T.val.degree j=1)=leafQ n := by
  have hr : 2≤n := by omega
  let a := Fin.castLE hr (0:Fin 2)
  let b := Fin.castLE hr (1:Fin 2)
  have hab : a≠b := by
    intro h
    have h' := congrArg Fin.val h
    simp [a,b] at h'
  rw [←degreePair_probability_relabel hab hij 1 1]
  have he : (fun T : LabelledTree (Fin n) => T.val.degree a=1 ∧ T.val.degree b=1) =
      (fun T => jointTreeVector n 2 hr T=0) := by
    funext T
    apply propext
    have hpa := prufer_actualDegree_pos n hr T a
    have hpb := prufer_actualDegree_pos n hr T b
    constructor
    · intro h
      funext k
      fin_cases k
      · change T.val.degree a-1=0
        omega
      · change T.val.degree b-1=0
        omega
    · intro h
      have h0 := congrFun h (0:Fin 2)
      have h1 := congrFun h (1:Fin 2)
      change T.val.degree a-1=0 at h0
      change T.val.degree b-1=0 at h1
      omega
  rw [he]
  have hf := jointTreeMass_formula n 2 hr hr (0:Fin 2→ℕ) (by simp)
  rw [jointTreeMass,dif_pos ⟨hr,hr⟩] at hf
  simp at hf
  unfold leafQ
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  exact hf

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def actualLeafIndicator (n : ℕ) (i : Fin n) (T : LabelledTree (Fin n)) : ℚ :=
  if T.val.degree i=1 then 1 else 0

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def actualLeafVariance (n : ℕ) : ℚ :=
  uniformTreeCov n (fun T => (actualLeafCount n T:ℚ)) (fun T => (actualLeafCount n T:ℚ))

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafIndicator_mean (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeExpect n (actualLeafIndicator n i)=leafP n :=
  (uniformTreeExpect_indicator n _).trans (actualLeaf_probability n hn i)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafIndicator_square (n : ℕ) (i : Fin n) (T : LabelledTree (Fin n)) :
    actualLeafIndicator n i T * actualLeafIndicator n i T=actualLeafIndicator n i T := by
  unfold actualLeafIndicator
  split <;> norm_num

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafIndicator_cov_diag (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeCov n (actualLeafIndicator n i) (actualLeafIndicator n i)=leafP n*(1-leafP n) := by
  unfold uniformTreeCov finiteUniformCov
  simp_rw [leafIndicator_square]
  change uniformTreeExpect n _ - uniformTreeExpect n _ * uniformTreeExpect n _=_
  rw [leafIndicator_mean n hn i]
  ring

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafIndicator_cov_off (n : ℕ) (hn : 3≤n) (i j : Fin n) (hij : i≠j) :
    uniformTreeCov n (actualLeafIndicator n i) (actualLeafIndicator n j)=leafQ n-(leafP n)^2 := by
  have he : (fun T : LabelledTree (Fin n) => actualLeafIndicator n i T*actualLeafIndicator n j T) =
      (fun T => if T.val.degree i=1 ∧ T.val.degree j=1 then 1 else 0) := by
    funext T
    by_cases hi : T.val.degree i=1 <;> by_cases hj : T.val.degree j=1 <;>
      simp [actualLeafIndicator,hi,hj]
  unfold uniformTreeCov finiteUniformCov
  rw [he]
  change uniformTreeExpect n _ - uniformTreeExpect n _ * uniformTreeExpect n _=_
  rw [uniformTreeExpect_indicator,leafPair_probability n hn i j hij,
    leafIndicator_mean n (by omega) i,leafIndicator_mean n (by omega) j]
  ring

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafIndicator_cov (n : ℕ) (hn : 3≤n) (i j : Fin n) :
    uniformTreeCov n (actualLeafIndicator n i) (actualLeafIndicator n j)=
      if i=j then leafP n*(1-leafP n) else leafQ n-(leafP n)^2 := by
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,leafIndicator_cov_diag n (by omega)]
  · rw [if_neg h,leafIndicator_cov_off n hn i j h]

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem actualLeafVariance_formula (n : ℕ) (hn : 3≤n) :
    actualLeafVariance n=(n:ℚ)*leafP n*(1-leafP n)+
      (n:ℚ)*(n-1)*(leafQ n-(leafP n)^2) := by
  have he : (fun T : LabelledTree (Fin n) => (actualLeafCount n T:ℚ))=
      fun T => ∑ i,actualLeafIndicator n i T := by
    funext T
    exact actualLeafCount_indicator_sum n T
  unfold actualLeafVariance
  rw [he]
  unfold uniformTreeCov
  rw [finiteUniformCov_sum_left]
  simp_rw [finiteUniformCov_sum_right]
  change (∑ i : Fin n, ∑ j : Fin n,uniformTreeCov n _ _) = _
  simp_rw [leafIndicator_cov n hn]
  let A := leafP n*(1-leafP n)
  let B := leafQ n-(leafP n)^2
  have hinner (i : Fin n) : (∑ j : Fin n, if i=j then A else B)=A+((n:ℚ)-1)*B := by
    have he (j : Fin n) : (if i=j then A else B)= B+(if i=j then A-B else 0) := by
      split <;> ring
    simp_rw [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum_ite_eq]
    simp
    ring
  change (∑ i : Fin n, ∑ j : Fin n, if i=j then A else B) =
    (n:ℚ)*leafP n*(1-leafP n)+(n:ℚ)*(n-1)*B
  simp_rw [hinner,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp [A,B]
  ring

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafQ_le_Psq (n : ℕ) (hn : 3≤n) : leafQ n≤(leafP n)^2 := by
  unfold leafQ leafP
  have hn' : (3:ℚ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℚ) := by linarith
  have hA : 0≤1-2/(n:ℚ) := by
    apply sub_nonneg.mpr
    exact (div_le_one hn0).mpr (by linarith)
  have he : 1-2/(n:ℚ) ≤ (1-1/(n:ℚ))^2 := by
    rw [one_div,div_eq_mul_inv]
    nlinarith [sq_nonneg ((n:ℚ)⁻¹)]
  rw [←pow_mul,mul_comm (n-2) 2,pow_mul]
  exact pow_le_pow_left₀ hA he _

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem actualLeafVariance_bound (n : ℕ) (hn : 3≤n) : actualLeafVariance n≤(n:ℚ)/4 := by
  rw [actualLeafVariance_formula n hn]
  have hn' : (3:ℚ)≤n := by exact_mod_cast hn
  have hneg : (n:ℚ)*(n-1)*(leafQ n-(leafP n)^2)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by linarith)))
      (sub_nonpos.mpr (leafQ_le_Psq n hn))
  have h : leafP n*(1-leafP n)≤1/4 := by nlinarith [sq_nonneg (leafP n-1/2)]
  have hn0 : 0≤(n:ℚ) := by positivity
  have h' := mul_le_mul_of_nonneg_left h hn0
  nlinarith

/- Exact difference-of-powers squeeze for nonnegative bases. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafPower_difference_bounds {a b : ℝ} (ha : 0≤a) (hab : a≤b) (m : ℕ) :
    (m:ℝ)*(b-a)*a^(m-1)≤b^m-a^m ∧
      b^m-a^m≤(m:ℝ)*(b-a)*b^(m-1) := by
  have hb : 0≤b := ha.trans hab
  have hnon : 0≤b-a := sub_nonneg.mpr hab
  have he := (Commute.all b a).mul_geom_sum₂ m
  have hlo : (m:ℝ)*a^(m-1)≤∑ j∈range m,b^j*a^(m-1-j) := by
    rw [←show (∑ _j∈range m,a^(m-1))=(m:ℝ)*a^(m-1) by simp]
    apply sum_le_sum
    intro j hj
    have hle : j≤m-1 := by have := mem_range.mp hj; omega
    calc
      a^(m-1)=a^j*a^(m-1-j) := by rw [←pow_add,Nat.add_sub_of_le hle]
      _ ≤ b^j*a^(m-1-j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (pow_nonneg ha _)
  have hup : (∑ j∈range m,b^j*a^(m-1-j))≤(m:ℝ)*b^(m-1) := by
    rw [←show (∑ _j∈range m,b^(m-1))=(m:ℝ)*b^(m-1) by simp]
    apply sum_le_sum
    intro j hj
    have hle : j≤m-1 := by have := mem_range.mp hj; omega
    calc
      b^j*a^(m-1-j)≤b^j*b^(m-1-j) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb _)
      _ = b^(m-1) := by rw [←pow_add,Nat.add_sub_of_le hle]
  have hL := mul_le_mul_of_nonneg_left hlo hnon
  have hU := mul_le_mul_of_nonneg_left hup hnon
  rw [he] at hL hU
  exact ⟨by simpa [mul_assoc,mul_left_comm,mul_comm] using hL,
     by simpa [mul_assoc,mul_left_comm,mul_comm] using hU⟩

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafP_real_limit :
    Tendsto (fun n : ℕ => (leafP n:ℝ)) atTop (𝓝 (Real.exp (-1))) := by
  simpa [leafP] using jointResidualPower_limit 1 2

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafPower_factor_limit :
    Tendsto (fun n : ℕ => ((n:ℝ)-1)*((n-2:ℕ):ℝ)/(n:ℝ)^2) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h1 : Tendsto (fun n : ℕ => 1-(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hi
  have h2 : Tendsto (fun n : ℕ => 1-2*(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub (hi.const_mul 2)
  have h := h1.mul h2
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [Nat.cast_sub (by omega : 2≤n)]
  push_cast
  field_simp

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafPower_A_limit :
    Tendsto (fun n : ℕ => (1-(2:ℝ)/(n:ℝ))^(n-3)) atTop (𝓝 (Real.exp (-2))) := by
  simpa using jointResidualPower_limit 2 3

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafPower_B_limit :
    Tendsto (fun n : ℕ => ((1-(1:ℝ)/(n:ℝ))^2)^(n-3)) atTop (𝓝 (Real.exp (-2))) := by
  have h := (jointResidualPower_limit 1 3).pow 2
  simp only [Nat.cast_one,←Real.exp_nat_mul] at h
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change ((1-(n:ℝ)⁻¹)^(n-3))^2=((1-1/(n:ℝ))^2)^(n-3)
  rw [one_div,←pow_mul,←pow_mul,mul_comm]

/- The genuine pair covariance to first order, by squeezing exact powers
instead of assuming a logarithmic expansion. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafPair_cov_scaled_limit :
    Tendsto (fun n : ℕ => ((n:ℝ)-1)*((leafQ n:ℝ)-(leafP n:ℝ)^2))
      atTop (𝓝 (-Real.exp (-2))) := by
  let K : ℕ→ℝ := fun n => ((n:ℝ)-1)*((n-2:ℕ):ℝ)/(n:ℝ)^2
  have hL := leafPower_factor_limit.mul leafPower_A_limit
  have hU := leafPower_factor_limit.mul leafPower_B_limit
  simp only [one_mul] at hL hU
  have h : Tendsto (fun n : ℕ => ((n:ℝ)-1)*((leafP n:ℝ)^2-(leafQ n:ℝ)))
      atTop (𝓝 (Real.exp (-2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
      let A : ℝ := 1-2/(n:ℝ)
      let B : ℝ := (1-1/(n:ℝ))^2
      have hn' : (3:ℝ)≤n := by exact_mod_cast hn
      have hn0 : 0<(n:ℝ) := by linarith
      have hA : 0≤A := sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
      have hBA : B-A=1/(n:ℝ)^2 := by
        dsimp [A,B]
        field_simp
        ring
      have hAB : A≤B := by linarith [show 0≤1/(n:ℝ)^2 by positivity]
      have hP : (leafP n:ℝ)^2=B^(n-2) := by
        simp only [leafP,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast]
        rw [←pow_mul,mul_comm (n-2) 2,pow_mul]
      have hQ : (leafQ n:ℝ)=A^(n-2) := by simp [leafQ,A]
      have hd := (leafPower_difference_bounds hA hAB (n-2)).1
      rw [hBA,show n-2-1=n-3 by omega] at hd
      have h' := mul_le_mul_of_nonneg_left hd (show 0≤(n:ℝ)-1 by linarith)
      change K n*A^(n-3)≤_
      rw [hP,hQ]
      convert h' using 1
      dsimp [K]
      ring
    · filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
      let A : ℝ := 1-2/(n:ℝ)
      let B : ℝ := (1-1/(n:ℝ))^2
      have hn' : (3:ℝ)≤n := by exact_mod_cast hn
      have hn0 : 0<(n:ℝ) := by linarith
      have hA : 0≤A := sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
      have hBA : B-A=1/(n:ℝ)^2 := by
        dsimp [A,B]
        field_simp
        ring
      have hAB : A≤B := by linarith [show 0≤1/(n:ℝ)^2 by positivity]
      have hP : (leafP n:ℝ)^2=B^(n-2) := by
        simp only [leafP,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast]
        rw [←pow_mul,mul_comm (n-2) 2,pow_mul]
      have hQ : (leafQ n:ℝ)=A^(n-2) := by simp [leafQ,A]
      have hd := (leafPower_difference_bounds hA hAB (n-2)).2
      rw [hBA,show n-2-1=n-3 by omega] at hd
      have h' := mul_le_mul_of_nonneg_left hd (show 0≤(n:ℝ)-1 by linarith)
      change _≤K n*B^(n-3)
      rw [hP,hQ]
      convert h' using 1
      dsimp [K]
      ring
  refine h.neg.congr' (Eventually.of_forall fun n => ?_)
  ring

/- Source proposition 11.3: true variance per vertex has the precise limit. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem actualLeafVariance_limit :
    Tendsto (fun n : ℕ => (actualLeafVariance n:ℝ)/(n:ℝ)) atTop
      (𝓝 (Real.exp (-1)-2*Real.exp (-2))) := by
  have h1 := leafP_real_limit.mul ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub
      leafP_real_limit)
  have h := h1.add leafPair_cov_scaled_limit
  have he : Real.exp (-1)*(1-Real.exp (-1))+-Real.exp (-2)=Real.exp (-1)-2*Real.exp (-2) := by
    rw [show Real.exp (-2)=Real.exp (-1)*Real.exp (-1) by rw [←Real.exp_add]; norm_num]
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  rw [actualLeafVariance_formula n hn]
  push_cast
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp

/- True finite uniform real expectation over all labelled trees. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def realUniformTreeMean (n : ℕ) (f : LabelledTree (Fin n) → ℝ) : ℝ :=
  (∑ T,f T)/(labelledTreeCount n:ℝ)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_cast (n : ℕ) (f : LabelledTree (Fin n) → ℚ) :
    realUniformTreeMean n (fun T => (f T:ℝ))=(uniformTreeExpect n f:ℝ) := by
  unfold realUniformTreeMean uniformTreeExpect finiteUniformMean labelledTreeCount
  push_cast
  rfl

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_const (n : ℕ) (hn : 2≤n) (c : ℝ) :
    realUniformTreeMean n (fun _ => c)=c := by
  unfold realUniformTreeMean
  rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,←labelledTreeCount,cayley_unrooted n hn]
  push_cast
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_add (n : ℕ) (f g : LabelledTree (Fin n) → ℝ) :
    realUniformTreeMean n (fun T => f T+g T)=realUniformTreeMean n f+realUniformTreeMean n g := by
  unfold realUniformTreeMean
  rw [sum_add_distrib,add_div]

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_sub (n : ℕ) (f g : LabelledTree (Fin n) → ℝ) :
    realUniformTreeMean n (fun T => f T-g T)=realUniformTreeMean n f-realUniformTreeMean n g := by
  unfold realUniformTreeMean
  rw [sum_sub_distrib,sub_div]

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_mul (n : ℕ) (c : ℝ) (f : LabelledTree (Fin n) → ℝ) :
    realUniformTreeMean n (fun T => c*f T)=c*realUniformTreeMean n f := by
  unfold realUniformTreeMean
  rw [←mul_sum,mul_div_assoc]

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_nonneg (n : ℕ) (f : LabelledTree (Fin n)→ℝ)
    (hf : ∀ T,0≤f T) : 0≤realUniformTreeMean n f :=
  div_nonneg (sum_nonneg (fun T _ => hf T)) (Nat.cast_nonneg _)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_mono (n : ℕ) (f g : LabelledTree (Fin n)→ℝ)
    (hfg : ∀ T,f T≤g T) : realUniformTreeMean n f≤realUniformTreeMean n g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun T _ => hfg T)) (Nat.cast_nonneg _)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem realUniformTreeMean_indicator (n : ℕ) (P : LabelledTree (Fin n)→Prop) :
    realUniformTreeMean n (fun T => if P T then 1 else 0)=(uniformTreeProb n P:ℝ) := by
  let f : LabelledTree (Fin n)→ℚ := fun T => if P T then 1 else 0
  have h := realUniformTreeMean_cast n f
  have he : (fun T => (f T:ℝ))=(fun T => if P T then (1:ℝ) else 0) := by
    funext T
    dsimp [f]
    split <;> norm_num
  have hf : uniformTreeExpect n f=uniformTreeProb n P := uniformTreeExpect_indicator n P
  rw [he,hf] at h
  exact h

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem actualLeafMean_real (n : ℕ) (hn : 2≤n) :
    realUniformTreeMean n (fun T => (actualLeafCount n T:ℝ))=(n:ℝ)*(leafP n:ℝ) := by
  have h := realUniformTreeMean_cast n (fun T => (actualLeafCount n T:ℚ))
  rw [actualLeafExpectation n hn] at h
  simpa [leafP] using h

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem actualLeafVariance_real (n : ℕ) :
    (actualLeafVariance n:ℝ) =
      realUniformTreeMean n (fun T => (actualLeafCount n T:ℝ)^2)-
        (realUniformTreeMean n (fun T => (actualLeafCount n T:ℝ)))^2 := by
  unfold actualLeafVariance uniformTreeCov finiteUniformCov
  rw [←show uniformTreeExpect n (fun T => (actualLeafCount n T:ℚ)^2) =
      finiteUniformMean (fun T : LabelledTree (Fin n) => (actualLeafCount n T:ℚ)*(actualLeafCount n T:ℚ)) by
      unfold uniformTreeExpect; congr 1; funext T; ring]
  change ((uniformTreeExpect n (fun T => (actualLeafCount n T:ℚ)^2) -
      uniformTreeExpect n (fun T => (actualLeafCount n T:ℚ))*
      uniformTreeExpect n (fun T => (actualLeafCount n T:ℚ)):ℚ):ℝ)=_
  rw [Rat.cast_sub,Rat.cast_mul,←realUniformTreeMean_cast,←realUniformTreeMean_cast]
  push_cast
  ring

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def actualLeafFraction (n : ℕ) (T : LabelledTree (Fin n)) : ℝ := (actualLeafCount n T:ℝ)/n

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def leafMSE (n : ℕ) : ℝ :=
  realUniformTreeMean n (fun T => (actualLeafFraction n T-Real.exp (-1))^2)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafMSE_formula (n : ℕ) (hn : 2≤n) :
    leafMSE n=(actualLeafVariance n:ℝ)/(n:ℝ)^2+((leafP n:ℝ)-Real.exp (-1))^2 := by
  let c := Real.exp (-1)
  have he :
      (fun T : LabelledTree (Fin n) => (actualLeafFraction n T-c)^2)=
      (fun T => ((n:ℝ)^2)⁻¹*(actualLeafCount n T:ℝ)^2-
        (2*c/(n:ℝ))*(actualLeafCount n T:ℝ)+c^2) := by
    funext T
    unfold actualLeafFraction
    ring
  change realUniformTreeMean n (fun T => (actualLeafFraction n T-c)^2)=
    (actualLeafVariance n:ℝ)/(n:ℝ)^2+((leafP n:ℝ)-c)^2
  rw [he,realUniformTreeMean_add,realUniformTreeMean_sub,realUniformTreeMean_mul,
    realUniformTreeMean_mul,realUniformTreeMean_const n hn,actualLeafVariance_real,
    actualLeafMean_real n hn]
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp
  ring

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafMSE_nonneg (n : ℕ) : 0≤leafMSE n :=
  realUniformTreeMean_nonneg n _ (fun _ => sq_nonneg _)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafMSE_upper (n : ℕ) (hn : 3≤n) :
    leafMSE n ≤ 1/(4*(n:ℝ))+((leafP n:ℝ)-Real.exp (-1))^2 := by
  rw [leafMSE_formula n (by omega)]
  have hV : (actualLeafVariance n:ℝ)≤(n:ℝ)/4 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (actualLeafVariance_bound n hn)
    push_cast at h
    exact h
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he : (n:ℝ)/4/(n:ℝ)^2=1/(4*(n:ℝ)) := by field_simp
  exact add_le_add ((div_le_div_of_nonneg_right hV (sq_nonneg _)).trans_eq he) le_rfl

/- Actual mean-square convergence of the random leaf proportion under the
uniform law on the whole finite class of labelled trees. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafMSE_limit : Tendsto leafMSE atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h1 : Tendsto (fun n : ℕ => 1/(4*(n:ℝ))) atTop (𝓝 0) := by
    have h := hi.const_mul (1/4:ℝ)
    simpa [one_div,mul_inv,mul_comm] using h
  have hp := (leafP_real_limit.sub_const (Real.exp (-1))).pow 2
  have h2 : Tendsto (fun n : ℕ => ((leafP n:ℝ)-Real.exp (-1))^2) atTop (𝓝 0) := by
    simpa using hp
  have h := h1.add h2
  simp only [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)) h
    (Eventually.of_forall leafMSE_nonneg)
    ((eventually_ge_atTop (3:ℕ)).mono leafMSE_upper)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
def leafDeviation (n : ℕ) (eps : ℝ) : ℝ :=
  (uniformTreeProb n (fun T => eps≤|actualLeafFraction n T-Real.exp (-1)|):ℝ)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafDeviation_nonneg (n : ℕ) (eps : ℝ) : 0≤leafDeviation n eps := by
  rw [leafDeviation,←realUniformTreeMean_indicator]
  apply realUniformTreeMean_nonneg
  intro T
  split <;> norm_num

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafDeviation_bound (n : ℕ) {eps : ℝ} (heps : 0<eps) :
    leafDeviation n eps≤leafMSE n/eps^2 := by
  have hpoint (T : LabelledTree (Fin n)) :
      eps^2*(if eps≤|actualLeafFraction n T-Real.exp (-1)| then 1 else 0)≤
        (actualLeafFraction n T-Real.exp (-1))^2 := by
    split
    · rename_i h
      rw [mul_one]
      have hs := pow_le_pow_left₀ heps.le h 2
      simpa [sq_abs] using hs
    · simp [sq_nonneg]
  have h := realUniformTreeMean_mono n _ _ hpoint
  rw [realUniformTreeMean_mul,realUniformTreeMean_indicator] at h
  apply (le_div_iff₀ (sq_pos_of_pos heps)).mpr
  simpa [leafDeviation,leafMSE,mul_comm] using h

/- Actual probability convergence, for every positive real error threshold. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafDeviation_limit {eps : ℝ} (heps : 0<eps) :
    Tendsto (fun n : ℕ => leafDeviation n eps) atTop (𝓝 0) := by
  have h := leafMSE_limit.div_const (eps^2)
  simp only [zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)) h
    (fun n => leafDeviation_nonneg n eps) (fun n => leafDeviation_bound n heps)

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem actualLeafVariance_two : actualLeafVariance 2=0 := by
  have he : (fun T : LabelledTree (Fin 2) => (actualLeafCount 2 T:ℚ))=(fun _ => 2) := by
    funext T
    simp [actualLeafCount_two T]
  letI : Nonempty (LabelledTree (Fin 2)) :=
    ⟨(pruferBijection 2 (by omega)).symm (fun _ => 0)⟩
  unfold actualLeafVariance uniformTreeCov
  rw [he,finiteUniformCov_const_left]

/- The exact second-order real logarithm estimate occurring in the source proof. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafLogTaylor_two {x : ℝ} (hx : 0≤x) (hx2 : x≤1/2) :
    |Real.log (1-x)+x+x^2/2|≤2*x^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=x)
    (by rw [abs_of_nonneg hx]; linarith) 2
  norm_num [sum_range_succ,abs_of_nonneg hx] at h
  have h' : |Real.log (1-x)+x+x^2/2|≤x^3/(1-x) := by
    simpa [add_comm,add_left_comm,add_assoc] using h
  apply h'.trans
  apply (div_le_iff₀ (by linarith : 0<1-x)).mpr
  have hp : 0≤x^3 := pow_nonneg hx _
  calc
    x^3 = x^3*1 := by ring
    _ ≤ x^3*(2*(1-x)) := mul_le_mul_of_nonneg_left (by linarith) hp
    _ = 2*x^3*(1-x) := by ring

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafLog_second_difference {u : ℝ} (hu : 0≤u) (hu4 : u≤1/4) :
    |Real.log (1-2*u)-2*Real.log (1-u)+u^2| ≤ 20*u^3 := by
  have h1 := leafLogTaylor_two hu (by linarith : u≤1/2)
  have h2 := leafLogTaylor_two (by positivity : 0≤2*u) (by linarith : 2*u≤1/2)
  have he : Real.log (1-2*u)-2*Real.log (1-u)+u^2 =
      (Real.log (1-2*u)+2*u+(2*u)^2/2)-2*(Real.log (1-u)+u+u^2/2) := by ring
  rw [he]
  calc
    _ ≤ |Real.log (1-2*u)+2*u+(2*u)^2/2|+|2*(Real.log (1-u)+u+u^2/2)| :=
      abs_sub _ _
    _ ≤ 2*(2*u)^3+2*(2*u^3) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by norm_num))
    _ = 20*u^3 := by ring

/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafLog_ratio_identity (n : ℕ) (hn : 3≤n) :
    Real.log ((leafQ n:ℝ)/(leafP n:ℝ)^2)=
      ((n-2:ℕ):ℝ)*(Real.log (1-2/(n:ℝ))-2*Real.log (1-1/(n:ℝ))) := by
  have hn' : (3:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hA : 0<1-2/(n:ℝ) := sub_pos.mpr ((div_lt_one hn0).mpr (by linarith))
  have hB : 0<1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one hn0).mpr (by linarith))
  simp only [leafP,leafQ,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  rw [Real.log_div (pow_ne_zero _ hA.ne') (pow_ne_zero _ (pow_ne_zero _ hB.ne')),
      Real.log_pow,Real.log_pow,Real.log_pow]
  norm_num
  ring

/- Source line 40-41: a true quantitative error, not merely a leading limit. -/
/-- Math Workspace anchor: h-cdc40972d6d08cf5 -/
theorem leafLog_ratio_error :
    (fun n : ℕ => Real.log ((leafQ n:ℝ)/(leafP n:ℝ)^2)+1/(n:ℝ))
      =O[atTop] (fun n : ℕ => (1/(n:ℝ))^2) := by
  refine IsBigO.of_bound 22 ?_
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  let u := 1/(n:ℝ)
  let m : ℝ := (n-2:ℕ)
  have hN : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hu : 0≤u := by positivity
  have hu4 : u≤1/4 := by
    apply (div_le_iff₀ hn0).mpr
    linarith
  have hm0 : 0≤m := by positivity
  have hml : m≤(n:ℝ) := by dsimp [m]; exact_mod_cast (show n-2≤n by omega)
  have hmu : m*u^2=u-2*u^2 := by
    dsimp [m,u]
    rw [Nat.cast_sub (by omega : 2≤n)]
    push_cast
    field_simp
  have hnu : (n:ℝ)*u=1 := by dsimp [u]; field_simp
  have hnu3 : (n:ℝ)*u^3=u^2 := by
    calc
      _ = ((n:ℝ)*u)*u^2 := by ring
      _ = _ := by rw [hnu,one_mul]
  have hh := leafLog_second_difference hu hu4
  rw [leafLog_ratio_identity n (by omega),show 2/(n:ℝ)=2*u by dsimp [u]; ring]
  change ‖m*(Real.log (1-2*u)-2*Real.log (1-u))+u‖ ≤ 22*‖u^2‖
  have he : m*(Real.log (1-2*u)-2*Real.log (1-u))+u =
      m*(Real.log (1-2*u)-2*Real.log (1-u)+u^2)+2*u^2 := by
    rw [mul_add,hmu]
    ring
  rw [he,Real.norm_eq_abs (u^2),abs_of_nonneg (sq_nonneg u),Real.norm_eq_abs]
  calc
    _ ≤ |m*(Real.log (1-2*u)-2*Real.log (1-u)+u^2)|+|2*u^2| := abs_add_le _ _
    _ ≤ m*(20*u^3)+2*u^2 := by
      rw [abs_mul,abs_of_nonneg hm0,abs_of_nonneg (by positivity : 0≤2*u^2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hh hm0) le_rfl
    _ ≤ (n:ℝ)*(20*u^3)+2*u^2 :=
      add_le_add (mul_le_mul_of_nonneg_right hml (by positivity : 0≤20*u^3)) le_rfl
    _ = 22*u^2 := by rw [mul_left_comm,hnu3]; ring

end
end MathLibrary.AnalyticCombinatorics
