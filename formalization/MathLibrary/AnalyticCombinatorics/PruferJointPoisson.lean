import MathLibrary.AnalyticCombinatorics.PruferDegreeLaw
import MathLibrary.AnalyticCombinatorics.PruferDegrees
import MathLibrary.AnalyticCombinatorics.SmallCycleTotalVariation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter Asymptotics ProbabilityTheory
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype

/- Actual label partition: selected labels retain their identities, all other labels
are grouped into a single category. The latter retains multiplicity n-r. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointBucket (n r : ℕ) (x : Fin n) : Option (Fin r) :=
  if h : x.val<r then some (Fin.castLT x h) else none

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointBucket_some {n r : ℕ} (h : r≤n) (x : Fin n) (i : Fin r) :
    jointBucket n r x=some i ↔ x=Fin.castLE h i := by
  unfold jointBucket
  split <;> rename_i p
  · simp only [Option.some.injEq]
    constructor <;> intro he <;> apply Fin.ext <;> simpa using congrArg Fin.val he
  · constructor
    · simp
    · intro he
      exact (p (he ▸ i.isLt)).elim

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointBucket_some_card (n r : ℕ) (h : r≤n) (i : Fin r) :
    (univ.filter (fun x : Fin n => jointBucket n r x=some i)).card=1 := by
  simp_rw [jointBucket_some h]
  rw [show univ.filter (fun x : Fin n => x=Fin.castLE h i)={Fin.castLE h i} by
    ext x; simp]
  simp

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointBucket_none_card (n r : ℕ) (h : r≤n) :
    (univ.filter (fun x : Fin n => jointBucket n r x=none)).card=n-r := by
  have he := (Finset.card_eq_sum_card_fiberwise
      (f:=jointBucket n r) (s:=(univ : Finset (Fin n))) (t:=(univ : Finset (Option (Fin r))))
      (fun _ _ => mem_univ _))
  rw [Fintype.sum_option] at he
  simp only [card_univ,Fintype.card_fin,jointBucket_some_card n r h,
    sum_const,smul_eq_mul,mul_one] at he
  omega

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointWordProfile (m n r : ℕ) (f : Fin m → Fin n) (b : Option (Fin r)) : ℕ :=
  (univ.filter (fun k : Fin m => jointBucket n r (f k)=b)).card

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWordProfile_total (m n r : ℕ) (f : Fin m → Fin n) :
    ∑ b, jointWordProfile m n r f b=m := by
  unfold jointWordProfile
  rw [←Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
  simp

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWordProfile_selected (m n r : ℕ) (h : r≤n) (f : Fin m → Fin n) (i : Fin r) :
    jointWordProfile m n r f (some i)=(univ.filter (fun k => f k=Fin.castLE h i)).card := by
  unfold jointWordProfile
  simp_rw [jointBucket_some h]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointWanted (m r : ℕ) (a : Fin r → ℕ) (b : Option (Fin r)) : ℕ :=
  match b with
  | none => m-∑ i,a i
  | some i => a i

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWanted_total (m r : ℕ) (a : Fin r → ℕ) (hs : (∑ i,a i)≤m) :
    ∑ b, jointWanted m r a b=m := by
  rw [Fintype.sum_option]
  simp only [jointWanted]
  omega

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWanted_matches (m n r : ℕ) (a : Fin r → ℕ) (f : Fin m → Fin n) :
    jointWordProfile m n r f=jointWanted m r a ↔
      (∀ i : Fin r, jointWordProfile m n r f (some i)=a i) := by
  constructor
  · intro h i
    exact congrFun h (some i)
  · intro h
    have ht := jointWordProfile_total m n r f
    rw [Fintype.sum_option] at ht
    simp_rw [h] at ht
    funext b
    cases b
    · simp only [jointWanted]; omega
    · exact h _

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointWantedExponent (m r : ℕ) (a : Fin r → ℕ) : Option (Fin r) →₀ ℕ :=
  Finsupp.indicator univ (fun b _ => jointWanted m r a b)

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWantedExponent_apply (m r : ℕ) (a : Fin r → ℕ) (b : Option (Fin r)) :
    jointWantedExponent m r a b=jointWanted m r a b := by simp [jointWantedExponent]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWord_weight (m n r : ℕ) (f : Fin m → Fin n) :
    (∏ k : Fin m, MvPolynomial.X (jointBucket n r (f k)) : MvPolynomial (Option (Fin r)) ℕ) =
      ∏ b : Option (Fin r), MvPolynomial.X b ^ jointWordProfile m n r f b := by
  rw [←Finset.prod_fiberwise' univ (fun k : Fin m => jointBucket n r (f k))
      (fun b => (MvPolynomial.X b : MvPolynomial (Option (Fin r)) ℕ))]
  simp only [prod_const,jointWordProfile]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointBucket_weight (n r : ℕ) (hr : r≤n) :
    (∑ x : Fin n, MvPolynomial.X (jointBucket n r x) : MvPolynomial (Option (Fin r)) ℕ) =
      ∑ b : Option (Fin r), (match b with | none => n-r | some _ => 1) • MvPolynomial.X b := by
  rw [←Finset.sum_fiberwise' univ (jointBucket n r) (fun b =>
    (MvPolynomial.X b : MvPolynomial (Option (Fin r)) ℕ))]
  simp only [sum_const]
  apply sum_congr rfl
  intro b _
  cases b
  · rw [jointBucket_none_card n r hr]
  · rw [jointBucket_some_card n r hr]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWord_count_coef (m n r : ℕ) (a : Fin r → ℕ) :
    Nat.card {f : Fin m → Fin n // ∀ i : Fin r, jointWordProfile m n r f (some i)=a i} =
      MvPolynomial.coeff (jointWantedExponent m r a)
        ((∑ x : Fin n, MvPolynomial.X (jointBucket n r x) : MvPolynomial (Option (Fin r)) ℕ)^m) := by
  rw [Finset.sum_pow' (univ : Finset (Fin n)) _ m]
  rw [MvPolynomial.coeff_sum]
  simp_rw [jointWord_weight,MvPolynomial.coeff_prod_X_pow]
  have he (f : Fin m → Fin n) :
      jointWantedExponent m r a = Finsupp.indicator univ (fun b _ => jointWordProfile m n r f b) ↔
        ∀ i : Fin r, jointWordProfile m n r f (some i)=a i := by
    rw [←jointWanted_matches]
    constructor
    · intro h
      funext b
      have h' := DFunLike.congr_fun h b
      simpa [jointWantedExponent] using h'.symm
    · intro h
      ext b
      simp [jointWantedExponent,h]
  simp_rw [he]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  simp

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointWord_count_exact (m n r : ℕ) (a : Fin r → ℕ)
    (hr : r≤n) (hs : (∑ i,a i)≤m) :
    (Nat.card {f : Fin m → Fin n // ∀ i : Fin r, jointWordProfile m n r f (some i)=a i}:ℝ) =
        (m.descFactorial (∑ i,a i):ℝ)/(∏ i,(a i).factorial:ℝ)*
        ((n-r:ℕ):ℝ)^(m-∑ i,a i) := by
  let d := jointWantedExponent m r a
  let w : Option (Fin r) → ℕ := fun b => match b with | none => n-r | some _ => 1
  let s := ∑ i,a i
  have hd (b : Option (Fin r)) : d b=jointWanted m r a b := jointWantedExponent_apply m r a b
  have hsum : d.sum (fun _ k => k)=m := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp_rw [hd]
    exact jointWanted_total m r a hs
  have hsum' : (∑ b,d b)=m := by
    rw [←Finsupp.sum_fintype d (fun _ k => k) (fun _ => rfl)]
    exact hsum
  have hp : d.prod (fun b k => w b ^ k)=(n-r)^(m-s) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_option]
    simp [w,hd,jointWanted,s]
  have hmul : d.multinomial*(m-s).factorial*(∏ i,(a i).factorial)=m.factorial := by
    have h := Nat.multinomial_spec (univ : Finset (Option (Fin r))) d
    rw [←Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),Fintype.prod_option,
      hsum'] at h
    simp_rw [hd,jointWanted] at h
    simpa [s,mul_comm,mul_left_comm,mul_assoc] using h
  have hfac : (m-s).factorial*m.descFactorial s=m.factorial := Nat.factorial_mul_descFactorial hs
  have hmult : (d.multinomial:ℝ)*(∏ i,(a i).factorial:ℝ)=m.descFactorial s := by
    have hh : d.multinomial*(∏ i,(a i).factorial)=m.descFactorial s := by
      have he : (m-s).factorial*(d.multinomial*(∏ i,(a i).factorial)) =
          (m-s).factorial*m.descFactorial s := by
        rw [hfac,←hmul]
        ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) he
    exact_mod_cast hh
  rw [jointWord_count_coef,jointBucket_weight n r hr]
  change ((MvPolynomial.coeff d ((∑ b, w b • MvPolynomial.X b : MvPolynomial (Option (Fin r)) ℕ)^m):ℕ):ℝ)=_
  rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype,if_pos hsum,hp]
  push_cast
  have hP : (∏ i,(a i).factorial:ℝ)≠0 := by positivity
  have he := (eq_div_iff hP).mpr hmult
  rw [he]

/- The actual selected graph degree-minus-one vector. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointTreeVector (n r : ℕ) (hr : r≤n) (T : LabelledTree (Fin n)) : Fin r → ℕ :=
  fun i => T.val.degree (Fin.castLE hr i)-1

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_count (n r : ℕ) (hn : 2≤n) (hr : r≤n) (a : Fin r → ℕ) :
    Nat.card {T : LabelledTree (Fin n) // jointTreeVector n r hr T=a} =
      Nat.card {f : Fin (n-2) → Fin n // ∀ i : Fin r, jointWordProfile (n-2) n r f (some i)=a i} := by
  let e := pruferBijection n hn
  have he (T : LabelledTree (Fin n)) : jointTreeVector n r hr T=a ↔
      ∀ i : Fin r, jointWordProfile (n-2) n r (e T) (some i)=a i := by
    simp_rw [jointWordProfile_selected (n-2) n r hr (e T)]
    change jointTreeVector n r hr T=a ↔
      ∀ i : Fin r, (univ.filter (fun k => pruferBijection n hn T k=Fin.castLE hr i)).card=a i
    simp_rw [pruferBijection_occurrences n hn T]
    exact ⟨fun h i => congrFun h i,fun h => funext h⟩
  exact Nat.card_congr (Equiv.subtypeEquiv e he)

/- Probability of the actual finite graph degree vector; outside the meaningful n≥r,n≥2
range choose the point mass at zero, which cannot affect the limit. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointTreeMass (n r : ℕ) (a : Fin r → ℕ) : ℝ :=
  if h : 2≤n ∧ r≤n then
    (uniformTreeProb n (fun T => jointTreeVector n r h.2 T=a):ℝ)
  else if a=0 then 1 else 0

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTreeMass_formula (n r : ℕ) (hn : 2≤n) (hr : r≤n) (a : Fin r → ℕ)
    (hs : (∑ i,a i)≤n-2) :
    jointTreeMass n r a =
      ((n-2).descFactorial (∑ i,a i):ℝ)/((n:ℝ)^(∑ i,a i)*(∏ i,(a i).factorial:ℝ))*
        (1-(r:ℝ)/n)^(n-2-∑ i,a i) := by
  let s := ∑ i,a i
  rw [jointTreeMass,dif_pos ⟨hn,hr⟩,uniformTreeProb,jointTree_count n r hn hr a,cayley_unrooted n hn]
  push_cast
  rw [jointWord_count_exact (n-2) n r a hr hs]
  have hn0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hP : (∏ i,(a i).factorial:ℝ)≠0 := by positivity
  have hminus : 1-(r:ℝ)/n=((n-r:ℕ):ℝ)/n := by
    rw [Nat.cast_sub hr]
    field_simp
  rw [hminus,div_pow]
  rw [show n-2=s+(n-2-s) by omega,pow_add]
  rw [show s+(n-2-s)-s=n-2-s by omega]
  field_simp
  rfl

/- Falling factorial / n^s tends to one for every fixed s. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointFalling_limit (s : ℕ) :
    Tendsto (fun n : ℕ => ((n-2).descFactorial s:ℝ)/(n:ℝ)^s) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hfactor (j : ℕ) : Tendsto (fun n : ℕ => 1-(2+(j:ℝ))/(n:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => 2+(j:ℝ)) atTop (𝓝 (2+(j:ℝ)))).mul hinv)
    simpa [div_eq_mul_inv] using h
  have hprod := tendsto_finset_prod (range s) (fun j _ => hfactor j)
  simp only [prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (s+2),eventually_ge_atTop (1:ℕ)] with n hn hn1
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  rw [show (n:ℝ)^s=(∏ _j∈range s,(n:ℝ)) by simp,←Finset.prod_div_distrib]
  have hn0 : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j≤n-2),Nat.cast_sub (by omega : 2≤n)]
  push_cast
  field_simp
  ring

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointResidualPower_limit (r c : ℕ) :
    Tendsto (fun n : ℕ => (1-(r:ℝ)/(n:ℝ))^(n-c)) atTop
      (𝓝 (Real.exp (-(r:ℝ)))) := by
  have hbase : Tendsto (fun n : ℕ => 1-(r:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (r:ℝ)) atTop (𝓝 (r:ℝ))).mul hi)
    simpa [div_eq_mul_inv] using h
  have hfull : Tendsto (fun n : ℕ => (1-(r:ℝ)/(n:ℝ))^n) atTop (𝓝 (Real.exp (-(r:ℝ)))) := by
    simpa [sub_eq_add_neg,neg_div] using Real.tendsto_one_add_div_pow_exp (-(r:ℝ))
  have hc := hbase.pow c
  have hquot := hfull.div hc (by norm_num : (1:ℝ)^c≠0)
  have hq : Tendsto (fun n : ℕ =>
      (1-(r:ℝ)/(n:ℝ))^n/(1-(r:ℝ)/(n:ℝ))^c) atTop (𝓝 (Real.exp (-(r:ℝ)))) := by
    simpa using hquot
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop (r+1)] with n hn hrn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : (r:ℝ)<(n:ℝ) := by exact_mod_cast (show r<n by omega)
  have hb : 0<1-(r:ℝ)/n := sub_pos.mpr ((div_lt_one hn0).mpr hr')
  have he : (1-(r:ℝ)/(n:ℝ))^n =
      (1-(r:ℝ)/(n:ℝ))^(n-c)*(1-(r:ℝ)/(n:ℝ))^c := by
    rw [←pow_add,Nat.sub_add_cancel hn]
  rw [he,mul_div_cancel_right₀ _ (pow_ne_zero c hb.ne')]

/- Actual independent Poisson(1) product measure, on the unrestricted count space. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointPoissonWeight (r : ℕ) (a : Fin r → ℕ) : ENNReal :=
  ∏ i : Fin r, poissonPMF 1 (a i)

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointPoissonWeight_sum (r : ℕ) : (∑' a : Fin r → ℕ,jointPoissonWeight r a)=1 := by
  unfold jointPoissonWeight
  rw [ennreal_tsum_fin_vector_product]
  simp only [PMF.tsum_coe,prod_const_one]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointPoissonPMF (r : ℕ) : PMF (Fin r → ℕ) :=
  ⟨jointPoissonWeight r,by
    rw [←jointPoissonWeight_sum r]
    exact ENNReal.summable.hasSum⟩

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointPoissonMass (r : ℕ) (a : Fin r → ℕ) : ℝ := (jointPoissonWeight r a).toReal

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointPoissonMass_formula (r : ℕ) (a : Fin r → ℕ) :
    jointPoissonMass r a = Real.exp (-(r:ℝ))/(∏ i,(a i).factorial:ℝ) := by
  rw [jointPoissonMass,jointPoissonWeight,ENNReal.toReal_prod]
  have he (i : Fin r) : (poissonPMF 1 (a i)).toReal =
      Real.exp (-1:ℝ)/((a i).factorial:ℝ) := by
    rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]
    simp [poissonPMFReal]
  simp_rw [he,Finset.prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [←Real.exp_nat_mul,mul_neg,mul_one]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointPoissonMass_hasSum (r : ℕ) : HasSum (jointPoissonMass r) 1 := by
  have hN : (∑' v : Fin r→ℕ,jointPoissonWeight r v)≠⊤ := by
    rw [jointPoissonWeight_sum]
    simp
  have h := ENNReal.hasSum_toReal hN
  rw [← ENNReal.tsum_toReal_eq (fun v => ENNReal.ne_top_of_tsum_ne_top hN v),
    jointPoissonWeight_sum] at h
  simpa [jointPoissonMass] using h

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointPoissonMass_nonneg (r : ℕ) (a : Fin r → ℕ) : 0≤jointPoissonMass r a :=
  ENNReal.toReal_nonneg

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointPoisson_independent_sets (r : ℕ) (S : Finset (Fin r)) (A : Fin r → Set ℕ) :
    (∑' v : Fin r → ℕ, if ∀ i ∈ S, v i∈A i then jointPoissonWeight r v else 0) =
      ∏ i ∈ S, ∑' k, if k∈A i then poissonPMF 1 k else 0 := by
  let f : Fin r → ℕ → ENNReal := fun i k =>
    if i∈S then (if k∈A i then poissonPMF 1 k else 0) else poissonPMF 1 k
  have he (v : Fin r → ℕ) :
      (if ∀ i ∈ S, v i∈A i then jointPoissonWeight r v else 0)=∏ i,f i (v i) := by
    by_cases h : ∀ i ∈ S, v i∈A i
    · rw [if_pos h,jointPoissonWeight]
      apply prod_congr rfl
      intro i _
      by_cases hi : i∈S <;> simp [f,hi,h]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,hne⟩ := h
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      simp [f,hi,hne]
  simp_rw [he]
  rw [ennreal_tsum_fin_vector_product]
  have hf (i : Fin r) : (∑' k, f i k) =
      if i∈S then (∑' k, if k∈A i then poissonPMF 1 k else 0) else 1 := by
    by_cases hi : i∈S
    · simp only [f,hi,if_true]
    · simp [f,hi,PMF.tsum_coe]
  rw [show (∏ i : Fin r, ∑' k, f i k) =
      ∏ i : Fin r, if i∈S then (∑' k, if k∈A i then poissonPMF 1 k else 0) else 1 by
      exact prod_congr rfl (fun i _ => hf i),prod_ite_mem,Finset.univ_inter]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTreeMass_pointwise (r : ℕ) (a : Fin r → ℕ) :
    Tendsto (fun n : ℕ => jointTreeMass n r a) atTop (𝓝 (jointPoissonMass r a)) := by
  let s := ∑ i,a i
  let C : ℝ := ∏ i,(a i).factorial
  have hC : C≠0 := by dsimp [C]; positivity
  have hF := (jointFalling_limit s).div_const C
  have hP := jointResidualPower_limit r (2+s)
  have hh := hF.mul hP
  have htarget : (1/C)*Real.exp (-(r:ℝ))=jointPoissonMass r a := by
    rw [jointPoissonMass_formula]
    dsimp [C]
    ring
  rw [htarget] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (r+2),eventually_ge_atTop (s+2)] with n hr hn
  have hr' : r≤n := by omega
  have hn' : 2≤n := by omega
  have hs : s≤n-2 := by omega
  rw [jointTreeMass_formula n r hn' hr' a hs]
  change (((n-2).descFactorial s:ℝ)/(n:ℝ)^s)/C*(1-(r:ℝ)/n)^(n-(2+s)) =
    ((n-2).descFactorial s:ℝ)/((n:ℝ)^s*C)*(1-(r:ℝ)/n)^(n-2-s)
  rw [show n-(2+s)=n-2-s by omega,div_div]

/- Every meaningful finite-n joint probability is genuinely the uniform-tree average. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTreeMass_finite_average (n r : ℕ) (hn : 2≤n) (hr : r≤n) (a : Fin r → ℕ) :
    jointTreeMass n r a =
      ∑ T : LabelledTree (Fin n), if a=jointTreeVector n r hr T then 1/(n:ℝ)^(n-2) else 0 := by
  rw [jointTreeMass,dif_pos ⟨hn,hr⟩,uniformTreeProb,cayley_unrooted n hn,
    Nat.card_eq_fintype_card,Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro T _
  by_cases ht : jointTreeVector n r hr T=a
  · simp [ht]
  · have ht' : a≠jointTreeVector n r hr T := Ne.symm ht
    simp [ht,ht']

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTreeMass_nonneg (n r : ℕ) (a : Fin r → ℕ) : 0≤jointTreeMass n r a := by
  by_cases h : 2≤n ∧ r≤n
  · rw [jointTreeMass_finite_average n r h.1 h.2]
    apply sum_nonneg
    intro T _
    split <;> positivity
  · rw [jointTreeMass,dif_neg h]
    split <;> norm_num

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTreeMass_hasSum (n r : ℕ) : HasSum (jointTreeMass n r) 1 := by
  by_cases h : 2≤n ∧ r≤n
  · have hs := hasSum_sum (s:=(univ : Finset (LabelledTree (Fin n))))
      (f := fun (T : LabelledTree (Fin n)) (a : Fin r → ℕ) =>
        if a=jointTreeVector n r h.2 T then 1/(n:ℝ)^(n-2) else 0)
      (fun T _ => hasSum_ite_eq (jointTreeVector n r h.2 T) (1/(n:ℝ)^(n-2)))
    have hcard : (Fintype.card (LabelledTree (Fin n)):ℝ)=(n:ℝ)^(n-2) := by
      rw [←Nat.card_eq_fintype_card,←labelledTreeCount,cayley_unrooted n h.1,Nat.cast_pow]
    have hsum : (∑ _T : LabelledTree (Fin n),1/(n:ℝ)^(n-2))=1 := by
      rw [sum_const,card_univ,nsmul_eq_mul,hcard]
      field_simp
    rw [hsum] at hs
    convert hs using 1
    funext a
    exact jointTreeMass_finite_average n r h.1 h.2 a
  · convert hasSum_ite_eq (0:Fin r→ℕ) (1:ℝ) using 1
    funext a
    simp [jointTreeMass,h]

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointTreePMF (n r : ℕ) : PMF (Fin r → ℕ) :=
  ⟨fun a => ENNReal.ofReal (jointTreeMass n r a),by
    have h := jointTreeMass_hasSum n r
    have hsum : (∑' a, ENNReal.ofReal (jointTreeMass n r a))=1 := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (jointTreeMass_nonneg n r) h.summable,h.tsum_eq]
      norm_num
    rw [←hsum]
    exact ENNReal.summable.hasSum⟩

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTreePMF_real (n r : ℕ) (a : Fin r → ℕ) :
    (jointTreePMF n r a).toReal=jointTreeMass n r a :=
  ENNReal.toReal_ofReal (jointTreeMass_nonneg n r a)

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointPoissonPMF_real (r : ℕ) (a : Fin r → ℕ) :
    (jointPoissonPMF r a).toReal=jointPoissonMass r a := rfl

/- Countable genuine joint distribution convergence, via the exact mass-one identity. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_min_summable (n r : ℕ) :
    Summable (fun a => min (jointTreeMass n r a) (jointPoissonMass r a)) := by
  apply Summable.of_nonneg_of_le
    (fun a => le_min (jointTreeMass_nonneg n r a) (jointPoissonMass_nonneg r a))
    (fun a => min_le_right _ _)
    (jointPoissonMass_hasSum r).summable

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_min_limit (r : ℕ) :
    Tendsto (fun n => ∑' a : Fin r→ℕ, min (jointTreeMass n r a) (jointPoissonMass r a))
      atTop (𝓝 1) := by
  rw [←(jointPoissonMass_hasSum r).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound:=jointPoissonMass r)
    (jointPoissonMass_hasSum r).summable
  · intro a
    simpa only [min_self] using (jointTreeMass_pointwise r a).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => jointPoissonMass r a) atTop
        (𝓝 (jointPoissonMass r a)))
  · filter_upwards with n a
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (jointTreeMass_nonneg n r a)
      (jointPoissonMass_nonneg r a))]
    exact min_le_right _ _

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_abs_summable (n r : ℕ) :
    Summable (fun a : Fin r→ℕ => |jointTreeMass n r a-jointPoissonMass r a|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_)
    ((jointTreeMass_hasSum n r).summable.add (jointPoissonMass_hasSum r).summable)
  change |jointTreeMass n r a-jointPoissonMass r a| ≤ jointTreeMass n r a+jointPoissonMass r a
  simpa only [abs_of_nonneg (jointTreeMass_nonneg n r a),
    abs_of_nonneg (jointPoissonMass_nonneg r a)] using abs_sub (jointTreeMass n r a) (jointPoissonMass r a)

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_abs_identity (n r : ℕ) :
    (∑' a : Fin r→ℕ, |jointTreeMass n r a-jointPoissonMass r a|) =
      2-2*(∑' a : Fin r→ℕ, min (jointTreeMass n r a) (jointPoissonMass r a)) := by
  have hp := jointTreeMass_hasSum n r
  have hq := jointPoissonMass_hasSum r
  have hm := jointTree_min_summable n r
  have he (a : Fin r→ℕ) :
      |jointTreeMass n r a-jointPoissonMass r a| =
      jointTreeMass n r a+jointPoissonMass r a-2*min (jointTreeMass n r a) (jointPoissonMass r a) := by
    rcases le_total (jointTreeMass n r a) (jointPoissonMass r a) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [(hp.summable.add hq.summable).tsum_sub (hm.mul_left 2),
    hp.summable.tsum_add hq.summable,tsum_mul_left,hp.tsum_eq,hq.tsum_eq]
  ring

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_abs_limit (r : ℕ) :
    Tendsto (fun n => ∑' a : Fin r→ℕ, |jointTreeMass n r a-jointPoissonMass r a|)
      atTop (𝓝 0) := by
  simp_rw [jointTree_abs_identity]
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).sub
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul
      (jointTree_min_limit r))
  norm_num at h
  exact h

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointTreeEventMass (n r : ℕ) (A : Set (Fin r → ℕ)) : ℝ :=
  ∑' a : Fin r→ℕ, if a∈A then jointTreeMass n r a else 0

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
def jointPoissonEventMass (r : ℕ) (A : Set (Fin r → ℕ)) : ℝ :=
  ∑' a : Fin r→ℕ, if a∈A then jointPoissonMass r a else 0

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_event_error (n r : ℕ) (A : Set (Fin r→ℕ)) :
    |jointTreeEventMass n r A-jointPoissonEventMass r A| ≤
      ∑' a : Fin r→ℕ, |jointTreeMass n r a-jointPoissonMass r a| := by
  have hs : Summable (fun a : Fin r→ℕ => if a∈A then jointTreeMass n r a else 0) :=
    Summable.of_nonneg_of_le (fun a => by split <;> simp [jointTreeMass_nonneg])
      (fun a => by split <;> simp [jointTreeMass_nonneg]) (jointTreeMass_hasSum n r).summable
  have ht : Summable (fun a : Fin r→ℕ => if a∈A then jointPoissonMass r a else 0) :=
    Summable.of_nonneg_of_le (fun a => by split <;> simp [jointPoissonMass_nonneg])
      (fun a => by split <;> simp [jointPoissonMass_nonneg]) (jointPoissonMass_hasSum r).summable
  have hnorm := (hs.sub ht).norm
  unfold jointTreeEventMass jointPoissonEventMass
  rw [←hs.tsum_sub ht,←Real.norm_eq_abs]
  calc
    _ ≤ ∑' a : Fin r→ℕ, ‖(if a∈A then jointTreeMass n r a else 0)-
      (if a∈A then jointPoissonMass r a else 0)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := by
      apply Summable.tsum_le_tsum _ hnorm (jointTree_abs_summable n r)
      intro a
      by_cases ha : a∈A <;> simp [ha,Real.norm_eq_abs]

/- In particular, all actual joint count events converge in probability under the
discrete distribution (indeed the same error bound holds uniformly over events). -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_event_limit (r : ℕ) (A : Set (Fin r→ℕ)) :
    Tendsto (fun n => jointTreeEventMass n r A) atTop (𝓝 (jointPoissonEventMass r A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (jointTree_abs_limit r)
  simpa only [Real.norm_eq_abs] using jointTree_event_error n r A

/- A finite vector of counts of all labels always has deterministic sum n-2. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_full_sum (n : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) :
    ∑ i, jointTreeVector n n le_rfl T i=n-2 := by
  simp only [jointTreeVector,Fin.castLE_refl]
  exact prufer_actualDegree_exponent_sum n hn T

/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTree_full_not_independentPoisson (n : ℕ) (hn : 2≤n) :
    jointTreeMass n n (fun _ => n) ≠ jointPoissonMass n (fun _ => n) := by
  have hne (T : LabelledTree (Fin n)) : (fun _ : Fin n => n)≠jointTreeVector n n le_rfl T := by
    intro h
    have ht := jointTree_full_sum n hn T
    rw [←h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
    have hle : n≤n*n := by
      simpa using Nat.mul_le_mul_left n (show 1≤n by omega)
    omega
  rw [jointTreeMass_finite_average n n hn le_rfl]
  simp_rw [if_neg (hne _)]
  rw [sum_const_zero,jointPoissonMass_formula]
  have hf : 0<(∏ i : Fin n, ((n:ℕ).factorial:ℝ)) := prod_pos (fun _ _ => by
    exact_mod_cast Nat.factorial_pos n)
  exact (div_pos (Real.exp_pos _) hf).ne'.symm

/- The probability of a set of count vectors in the formal law is exactly the
original uniform graph probability for every meaningful finite n. -/
/-- Math Workspace anchor: h-b6e4bc397757e921 -/
theorem jointTreeEventMass_actual (n r : ℕ) (hn : 2≤n) (hr : r≤n) (A : Set (Fin r→ℕ)) :
    jointTreeEventMass n r A =
      (uniformTreeProb n (fun T => jointTreeVector n r hr T∈A):ℝ) := by
  unfold jointTreeEventMass
  have he (a : Fin r→ℕ) :
      (if a∈A then jointTreeMass n r a else 0) =
      ∑ T : LabelledTree (Fin n), if jointTreeVector n r hr T∈A then
        (if a=jointTreeVector n r hr T then 1/(n:ℝ)^(n-2) else 0) else 0 := by
    rw [jointTreeMass_finite_average n r hn hr]
    by_cases ha : a∈A
    · rw [if_pos ha]
      apply sum_congr rfl
      intro T _
      by_cases ht : a=jointTreeVector n r hr T
      · simp [←ht,ha]
      · simp [ht]
    · rw [if_neg ha]
      symm
      apply sum_eq_zero
      intro T _
      by_cases ht : a=jointTreeVector n r hr T
      · simp [←ht,ha]
      · simp [ht]
  simp_rw [he]
  have hsum := hasSum_sum (s:=(univ : Finset (LabelledTree (Fin n))))
    (f:=fun T (a : Fin r→ℕ) => if jointTreeVector n r hr T∈A then
      (if a=jointTreeVector n r hr T then 1/(n:ℝ)^(n-2) else 0) else 0)
    (a:=fun T => if jointTreeVector n r hr T∈A then 1/(n:ℝ)^(n-2) else 0)
    (fun T _ => by
      by_cases h : jointTreeVector n r hr T∈A
      · simpa only [h,if_true] using hasSum_ite_eq (jointTreeVector n r hr T) (1/(n:ℝ)^(n-2))
      · simp [h])
  rw [hsum.tsum_eq]
  unfold uniformTreeProb
  rw [cayley_unrooted n hn,Nat.card_eq_fintype_card,Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro T _
  by_cases ht : jointTreeVector n r hr T∈A <;> simp [ht]

/- Example 11.2: relabeling carries the actual degree event at one vertex to that
at any other specified vertex. -/
/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_relabel_event (n : ℕ) (i j : Fin n) (A : Set ℕ) :
    uniformTreeProb n (fun T => T.val.degree i∈A)=uniformTreeProb n (fun T => T.val.degree j∈A) := by
  let e := Equiv.swap i j
  let F := labelledTree_relabel e
  have he (T : LabelledTree (Fin n)) : T.val.degree i∈A ↔ (F T).val.degree j∈A := by
    have hd := labelledTree_relabel_degree e T i
    have h : e i=j := Equiv.swap_apply_left _ _
    rw [h] at hd
    change T.val.degree i∈A ↔ (labelledTree_relabel e T).val.degree j∈A
    rw [hd]
  let E : {T : LabelledTree (Fin n) // T.val.degree i∈A} ≃
      {T : LabelledTree (Fin n) // T.val.degree j∈A} := Equiv.subtypeEquiv F he
  unfold uniformTreeProb
  rw [Nat.card_congr E]

/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_event_actual (n : ℕ) (hn : 2≤n) (i : Fin n) (A : Set ℕ) :
    jointTreeEventMass n 1 {a | a 0+1∈A} =
      (uniformTreeProb n (fun T => T.val.degree i∈A):ℝ) := by
  have hr : 1≤n := by omega
  rw [jointTreeEventMass_actual n 1 hn hr]
  let j := Fin.castLE hr (0:Fin 1)
  have he : (fun T : LabelledTree (Fin n) => jointTreeVector n 1 hr T∈{a | a 0+1∈A}) =
      (fun T : LabelledTree (Fin n) => T.val.degree j∈A) := by
    funext T
    change (T.val.degree j-1+1∈A)=(T.val.degree j∈A)
    rw [Nat.sub_add_cancel (prufer_actualDegree_pos n hn T j)]
  rw [he,singleDegree_relabel_event n j i A]

/- The actual law of one plus a Poisson(1) random variable. -/
/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
def singleDegreePoissonEvent (A : Set ℕ) : ℝ :=
  ∑' k : ℕ, if k+1∈A then (poissonPMF 1 k).toReal else 0

/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
def singleCoordinateEquiv : ℕ ≃ (Fin 1→ℕ) where
  toFun k := fun _ => k
  invFun a := a 0
  left_inv _ := rfl
  right_inv a := by
    funext i
    have h : i=0 := Subsingleton.elim _ _
    rw [h]

/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_poisson_event (A : Set ℕ) :
    jointPoissonEventMass 1 {a | a 0+1∈A}=singleDegreePoissonEvent A := by
  unfold jointPoissonEventMass singleDegreePoissonEvent
  rw [←singleCoordinateEquiv.tsum_eq]
  congr 1
  ext k
  simp [singleCoordinateEquiv,jointPoissonMass,jointPoissonWeight]

/- Arbitrary predetermined labels retain their actual uniform graph probabilities.
The finitely many invalid n are assigned zero and do not enter the limit. -/
/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
def singleDegreeEvent (n i : ℕ) (A : Set ℕ) : ℝ :=
  if h : 2≤n ∧ i<n then (uniformTreeProb n (fun T => T.val.degree ⟨i,h.2⟩∈A):ℝ) else 0

/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_event_limit (i : ℕ) (A : Set ℕ) :
    Tendsto (fun n => singleDegreeEvent n i A) atTop (𝓝 (singleDegreePoissonEvent A)) := by
  have h := jointTree_event_limit 1 {a | a 0+1∈A}
  rw [singleDegree_poisson_event] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (i+2)] with n hn
  have hn' : 2≤n := by omega
  have hi : i<n := by omega
  rw [singleDegreeEvent,dif_pos ⟨hn',hi⟩]
  exact singleDegree_event_actual n hn' _ A

/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_one_limit (i : ℕ) :
    Tendsto (fun n => singleDegreeEvent n i {1}) atTop (𝓝 (Real.exp (-1))) := by
  have h := singleDegree_event_limit i ({1}:Set ℕ)
  have he (k : ℕ) : (k+1∈({1}:Set ℕ)) ↔ k=0 := by simp
  unfold singleDegreePoissonEvent at h
  simp_rw [he,tsum_ite_eq] at h
  rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg] at h
  simpa [poissonPMFReal] using h

/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_two_limit (i : ℕ) :
    Tendsto (fun n => singleDegreeEvent n i {2}) atTop (𝓝 (Real.exp (-1))) := by
  have h := singleDegree_event_limit i ({2}:Set ℕ)
  have he (k : ℕ) : (k+1∈({2}:Set ℕ)) ↔ k=1 := by simp
  unfold singleDegreePoissonEvent at h
  simp_rw [he,tsum_ite_eq] at h
  rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg] at h
  simpa [poissonPMFReal] using h

/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_total (n : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) :
    ∑ i : Fin n,T.val.degree i=2*n-2 :=
  prufer_actualDegree_sum n hn T

/- Even with a fixed total degree, a specified vertex may have the maximal
possible degree; its genuine uniform-tree probability is positive. -/
/-- Math Workspace anchor: h-0965c9c4fdfd8248 -/
theorem singleDegree_maximal_probability (n : ℕ) (hn : 2≤n) (i : Fin n) :
    uniformTreeProb n (fun T => T.val.degree i=n-1) = (1/(n:ℚ))^(n-2) ∧
      0<uniformTreeProb n (fun T => T.val.degree i=n-1) := by
  have he : (fun T : LabelledTree (Fin n) => T.val.degree i=n-1) =
      (fun T : LabelledTree (Fin n) => T.val.degree i-1=n-2) := by
    funext T
    apply propext
    have hp := prufer_actualDegree_pos n hn T i
    omega
  rw [he,degreeMinusOne_distribution n hn i (n-2),Nat.choose_self,Nat.cast_one,one_mul,
    Nat.sub_self,pow_zero,mul_one]
  exact ⟨rfl,pow_pos (by positivity) _⟩

/- Exercise 11.1: convert the actual degree distribution to the binomial
degree-minus-one expression, without conditioning on a smaller class of trees. -/
/-- Math Workspace anchor: h-41ef4697a48133ba -/
theorem actualDegree_probability (n : ℕ) (hn : 2≤n) (i : Fin n) (d : ℕ) (hd : 1≤d) :
    uniformTreeProb n (fun T => T.val.degree i=d)=
      ((n-2).choose (d-1):ℚ)*(1/(n:ℚ))^(d-1)*(1-1/(n:ℚ))^(n-2-(d-1)) := by
  have he : (fun T : LabelledTree (Fin n) => T.val.degree i=d) =
      (fun T : LabelledTree (Fin n) => T.val.degree i-1=d-1) := by
    funext T
    apply propext
    have ht := prufer_actualDegree_pos n hn T i
    omega
  rw [he,degreeMinusOne_distribution n hn i (d-1)]

/-- Math Workspace anchor: h-41ef4697a48133ba -/
theorem actualDegree_five_probabilities (i : Fin 5) :
    uniformTreeProb 5 (fun T => T.val.degree i=1)=64/125 ∧
    uniformTreeProb 5 (fun T => T.val.degree i=2)=48/125 ∧
    uniformTreeProb 5 (fun T => T.val.degree i=3)=12/125 ∧
    uniformTreeProb 5 (fun T => T.val.degree i=4)=1/125 := by
  rw [actualDegree_probability 5 (by omega) i 1 (by omega),
    actualDegree_probability 5 (by omega) i 2 (by omega),
    actualDegree_probability 5 (by omega) i 3 (by omega),
    actualDegree_probability 5 (by omega) i 4 (by omega)]
  norm_num [Nat.choose]

/-- Math Workspace anchor: h-41ef4697a48133ba -/
theorem actualDegree_five_mean (i : Fin 5) :
    uniformTreeExpect 5 (actualTreeDegree 5 i)=8/5 := by
  rw [actualTreeDegree_mean 5 (by omega) i]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
