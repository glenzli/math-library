import MathLibrary.AnalyticCombinatorics.ForestRemainderMoments
import MathLibrary.AnalyticCombinatorics.ForestSmallTreeCounts

namespace MathLibrary.AnalyticCombinatorics

open Finset Filter Asymptotics SimpleGraph
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-- Total number of components in a genuine finite-support multiplicity profile. Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedProfileBlocks (c : ℕ →₀ ℕ) : ℕ := c.sum (fun _ k => k)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedProfileBlocks_add (c d : ℕ →₀ ℕ) :
    weightedProfileBlocks (c+d)=weightedProfileBlocks c+weightedProfileBlocks d := by
  unfold weightedProfileBlocks
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedProfileBlocks_single (j k : ℕ) :
    weightedProfileBlocks (Finsupp.single j k)=k := by
  simp [weightedProfileBlocks,Finsupp.sum_single_index]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedProfileBlocks_sum {ι : Type} (F : Finset ι) (f : ι → ℕ →₀ ℕ) :
    weightedProfileBlocks (∑ i∈F,f i)=∑ i∈F,weightedProfileBlocks (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [weightedProfileBlocks]
  | insert a F ha ih => simp [Finset.sum_insert ha,weightedProfileBlocks_add,ih]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem forestSizeProfile_blocks {V : Type} [DecidableEq V] {S : Finset V} (P : Finpartition S) :
    weightedProfileBlocks (forestSizeProfile P)=P.parts.card := by
  rw [forestSizeProfile,weightedProfileBlocks_sum]
  simp [weightedProfileBlocks_single]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem unrootedForest_graph_components (n : ℕ) (A : UnrootedLabelledForest (Fin n)) :
    Nat.card A.val.ConnectedComponent=(forestPartition A.val).parts.card := by
  have h := unrootedPartition_components_card (unrootedForest_asPartition A)
  have he : unrootedPartition_toForest (unrootedForest_asPartition A)=A := by
    apply Subtype.ext
    exact unrootedForest_asPartition_graph A
  rw [he] at h
  exact h

/-- Each actual maximal component removed contributes one factor theta. Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedRemainderProfile_blocks (n : ℕ) (hn : 0<n) (A : UnrootedLabelledForest (Fin n)) :
    Nat.card A.val.ConnectedComponent=weightedProfileBlocks (forestRemainderProfile n A)+1 := by
  let P := forestPartition A.val
  let x : Fin n := ⟨0,hn⟩
  have hp : P.parts.Nonempty := ⟨P.part x,P.part_mem.mpr (mem_univ _)⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_mem_eq_sup P.parts hp Finset.card
  have hM : B.card=forestLargestSize n A := hmax.symm
  rw [unrootedForest_graph_components,forestRemainderProfile_any_largest n A B hB hM,
    forestSizeProfile_blocks,forestPartition_avoid_block _ hB,Finset.card_erase_of_mem hB]
  change P.parts.card = P.parts.card - 1 + 1
  have hcard := card_pos.mpr hp
  omega

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderRate (y : ℝ) (j : ℕ) : ℝ := y*forestSmallTreeRate j

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderRate_nonneg {y : ℝ} (hy : 0<y) (j : ℕ) :
    0≤weightedForestRemainderRate y j := mul_nonneg hy.le (forestSmallTreeRate_nonneg j)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderRate_total (y : ℝ) :
    Summable (weightedForestRemainderRate y) ∧ (∑' j,weightedForestRemainderRate y j)=y/2 := by
  refine ⟨forestSmallTreeRate_total.1.mul_left _,?_⟩
  change (∑' j,y*forestSmallTreeRate j)=y/2
  rw [tsum_mul_left,forestSmallTreeRate_total.2]
  ring

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedProfileProduct (y : ℝ) (c : ℕ →₀ ℕ) :
    profileProduct (weightedForestRemainderRate y) c=y^weightedProfileBlocks c*forestProfileWeight c := by
  rw [forestProfileWeight_eq_product]
  unfold profileProduct weightedForestRemainderRate weightedProfileBlocks Finsupp.prod Finsupp.sum
  simp_rw [mul_pow,mul_div_assoc,Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Actual total graph weight restricted to a genuine finite fiber of an observable. Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestFiberWeight {β : Type} (n : ℕ) (y : ℝ)
    (f : UnrootedLabelledForest (Fin n) → β) (b : β) : ℝ :=
  letI : Fintype {A : UnrootedLabelledForest (Fin n) // f A=b} := Fintype.ofFinite _
  ∑ A : {A : UnrootedLabelledForest (Fin n) // f A=b},y^Nat.card A.val.val.ConnectedComponent

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestFiberPMF_real {β : Type} (n : ℕ) (y : ℝ) (hy : 0<y)
    (f : UnrootedLabelledForest (Fin n) → β) (b : β) :
    ((weightedForestGraphPMF n y hy).map f b).toReal =
      weightedForestFiberWeight n y f b/unrootedForestWeightSum n y := by
  classical
  letI F : Fintype {A : UnrootedLabelledForest (Fin n) // f A=b} := Fintype.ofFinite _
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (by
    intro A hA
    split
    · exact PMF.apply_ne_top _ _
    · simp)]
  simp_rw [apply_ite ENNReal.toReal,ENNReal.toReal_zero,weightedForestGraphPMF_real]
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun A : UnrootedLabelledForest (Fin n) => f A=b)
    (F:=F) _ (fun A => by simp only [mem_filter,mem_univ,true_and]; exact eq_comm)]
  change (∑ A : {A : UnrootedLabelledForest (Fin n) // f A=b},
    y^Nat.card A.val.val.ConnectedComponent/unrootedForestWeightSum n y)=_
  rw [←Finset.sum_div]
  rfl

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderProfilePMF (n : ℕ) (y : ℝ) (hy : 0<y) : PMF (ℕ →₀ ℕ) :=
  (weightedForestGraphPMF n y hy).map (forestRemainderProfile n)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderProfilePMF_exact (n : ℕ) (y : ℝ) (hy : 0<y)
    (c : ℕ →₀ ℕ) (hns : 2*forestProfileSize c<n) :
    (weightedForestRemainderProfilePMF n y hy c).toReal =
      y*criticalUnrootedTreeWeight (n-forestProfileSize c)*
        profileProduct (weightedForestRemainderRate y) c/unrootedForestMarkedCoeff n y := by
  rw [weightedForestRemainderProfilePMF,weightedForestFiberPMF_real,weightedProfileProduct]
  have hW : weightedForestFiberWeight n y (forestRemainderProfile n) c =
      (Nat.card (ForestRemainderProfileEvent n c):ℝ)*y^(weightedProfileBlocks c+1) := by
    letI : Finite (ForestRemainderProfileEvent n c) := by unfold ForestRemainderProfileEvent; infer_instance
    letI : Fintype (ForestRemainderProfileEvent n c) := Fintype.ofFinite _
    unfold weightedForestFiberWeight
    change (∑ A : ForestRemainderProfileEvent n c,y^Nat.card A.val.val.ConnectedComponent)=_
    have h (A : ForestRemainderProfileEvent n c) :
        Nat.card A.val.val.ConnectedComponent=weightedProfileBlocks c+1 := by
      rw [weightedRemainderProfile_blocks n (by omega) A.val,A.property]
    simp_rw [h]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  rw [hW,pow_succ]
  have hden : unrootedForestWeightSum n y≠0 := (unrootedForestWeightSum_pos n hy).ne'
  have hρ : treeRho^n≠0 := (pow_pos treeRho_pos _).ne'
  have hf : (n.factorial:ℝ)≠0 := by positivity
  calc
    _ = (y*y^weightedProfileBlocks c*((Nat.card (ForestRemainderProfileEvent n c):ℝ)*treeRho^n/(n.factorial:ℝ)))/
        (unrootedForestWeightSum n y*treeRho^n/(n.factorial:ℝ)) := by field_simp
    _ = _ := by
      rw [forestRemainderProfile_count_scaled n c hns,←unrootedForestMarkedCoeff]
      ring

/-- Exact weighted state-space normalization via the genuine general profile product law. Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderProfileLimitMass (y : ℝ) (c : ℕ →₀ ℕ) : ℝ :=
  Real.exp (-(y/2))*profileProduct (weightedForestRemainderRate y) c

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderProfileLimit_hasSum (y : ℝ) (hy : 0<y) :
    HasSum (weightedForestRemainderProfileLimitMass y) 1 := by
  have hs := profileProduct_summable (weightedForestRemainderRate y) (weightedForestRemainderRate_nonneg hy)
    (weightedForestRemainderRate_total y).1
  have h := hs.1.hasSum.mul_left (Real.exp (-(y/2)))
  rw [hs.2,(weightedForestRemainderRate_total y).2,←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  exact h

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderProfileLimitPMF (y : ℝ) (hy : 0<y) : PMF (ℕ →₀ ℕ) :=
  ⟨fun c => ENNReal.ofReal (weightedForestRemainderProfileLimitMass y c),by
    have hs := weightedForestRemainderProfileLimit_hasSum y hy
    have h : (∑' c,ENNReal.ofReal (weightedForestRemainderProfileLimitMass y c))=1 := by
      have hn (c : ℕ →₀ ℕ) : 0≤weightedForestRemainderProfileLimitMass y c :=
        mul_nonneg (Real.exp_pos _).le (profileProduct_nonneg (weightedForestRemainderRate_nonneg hy) c)
      rw [←ENNReal.ofReal_tsum_of_nonneg hn hs.summable,hs.tsum_eq]
      simp
    rw [←h]
    exact ENNReal.summable.hasSum⟩

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderProfileLimitPMF_real (y : ℝ) (hy : 0<y) (c : ℕ →₀ ℕ) :
    (weightedForestRemainderProfileLimitPMF y hy c).toReal=weightedForestRemainderProfileLimitMass y c :=
  ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (profileProduct_nonneg (weightedForestRemainderRate_nonneg hy) c))

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderProfilePMF_pointwise (y : ℝ) (hy : 0<y) (c : ℕ →₀ ℕ) :
    Tendsto (fun n => (weightedForestRemainderProfilePMF n y hy c).toReal) atTop
      (𝓝 (weightedForestRemainderProfileLimitPMF y hy c).toReal) := by
  rw [weightedForestRemainderProfileLimitPMF_real]
  have htail : criticalUnrootedTreeWeight ~[atTop] (fun n : ℕ =>
      1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-(5/2):ℝ)) := by
    convert criticalUnrootedTreeWeight_stirling using 1
    funext n
    unfold unrootedTreeStirlingMain
    rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
  have ht := powerTail_shift_ratio (by positivity : 0<1/Real.sqrt (2*Real.pi)) htail (forestProfileSize c)
  have h := ((ht.const_mul y).mul_const (profileProduct (weightedForestRemainderRate y) c)).div
    (forestMarkedCoeff_limit y) (mul_pos hy (Real.exp_pos _)).ne'
  simp only [mul_one] at h
  have hlim : y*profileProduct (weightedForestRemainderRate y) c/(y*Real.exp (y/2))=
      weightedForestRemainderProfileLimitMass y c := by
    unfold weightedForestRemainderProfileLimitMass
    rw [Real.exp_neg]
    field_simp
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2*forestProfileSize c)] with n hn
  rw [weightedForestRemainderProfilePMF_exact n y hy c hn]
  change (y*(criticalUnrootedTreeWeight (n-forestProfileSize c)/criticalUnrootedTreeWeight n)*
    profileProduct (weightedForestRemainderRate y) c)/(unrootedForestMarkedCoeff n y/criticalUnrootedTreeWeight n)=_
  have hu := (criticalUnrootedTreeWeight_pos n (by omega)).ne'
  have ha := (unrootedForestMarkedCoeff_pos n hy).ne'
  field_simp

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderPoissonRate (y : ℝ) (hy : 0<y) (j : ℕ) : ℝ≥0 :=
  ⟨weightedForestRemainderRate y j,weightedForestRemainderRate_nonneg hy j⟩

/-- Exact joint mass of every finite observed set of counts, hence actual independence of the limit. Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderLimit_restriction_mass (y : ℝ) (hy : 0<y) (S : Finset ℕ) (v : S → ℕ) :
    (∑' c : profileRestrictionFiber S v,weightedForestRemainderProfileLimitPMF y hy c.val)=
      ENNReal.ofReal (Real.exp (-(∑ j∈S,weightedForestRemainderRate y j))*
        profileProduct (weightedForestRemainderRate y) (finiteProfileExtend S v)) := by
  rw [←(profileRestrictionEquiv S v).tsum_eq]
  have he (d : ProfileOutside S) : weightedForestRemainderProfileLimitPMF y hy ((profileRestrictionEquiv S v) d).val =
      ENNReal.ofReal (Real.exp (-(y/2))*profileProduct (weightedForestRemainderRate y) (finiteProfileExtend S v))*
        ENNReal.ofReal (profileProduct (weightedForestRemainderRate y) d.val) := by
    change ENNReal.ofReal (Real.exp (-(y/2))*profileProduct (weightedForestRemainderRate y)
      (finiteProfileExtend S v+d.val))=_
    rw [profileProduct_add_disjoint _ (profileRestriction_disjoint S v d),←mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (profileProduct_nonneg (weightedForestRemainderRate_nonneg hy) _))]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,profileProduct_outside_total S (weightedForestRemainderRate y)
    (weightedForestRemainderRate_nonneg hy) (weightedForestRemainderRate_total y).1,
    (weightedForestRemainderRate_total y).2,←ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos _).le (profileProduct_nonneg (weightedForestRemainderRate_nonneg hy) _))]
  congr 1
  rw [mul_comm (Real.exp (-(y/2))) _,mul_assoc,←Real.exp_add,
    show -(y/2)+(y/2-∑ j∈S,weightedForestRemainderRate y j)=-(∑ j∈S,weightedForestRemainderRate y j) by ring,mul_comm]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderMarginal (y : ℝ) (hy : 0<y) (S : Finset ℕ) : PMF (S → ℕ) :=
  (weightedForestRemainderProfileLimitPMF y hy).map (fun c j => c j.val)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderMarginal_exact (y : ℝ) (hy : 0<y) (S : Finset ℕ) (v : S → ℕ) :
    weightedForestRemainderMarginal y hy S v =
      ∏ j : S, ProbabilityTheory.poissonPMF (weightedForestRemainderPoissonRate y hy j.val) (v j) := by
  classical
  have hsupport : Function.support (fun c : ℕ →₀ ℕ =>
      if v=(fun j : S => c j.val) then weightedForestRemainderProfileLimitPMF y hy c else 0) ⊆
      {c | ∀ j:S,c j.val=v j} := by
    intro c hc
    by_contra hn
    have hne : v≠(fun j : S => c j.val) := by
      intro h
      apply hn
      intro j
      exact (congrFun h j).symm
    apply hc
    simp [hne]
  have hm : weightedForestRemainderMarginal y hy S v =
      (∑' c : profileRestrictionFiber S v,weightedForestRemainderProfileLimitPMF y hy c.val) := by
    rw [weightedForestRemainderMarginal,PMF.map_apply]
    calc
      _ = ∑' c : ℕ →₀ ℕ, if v=(fun j : S => c j.val) then weightedForestRemainderProfileLimitPMF y hy c else 0 := by
        apply tsum_congr
        intro c
        by_cases h : v=(fun j:S => c j.val) <;> simp [h]
      _ = ∑' c : profileRestrictionFiber S v,
          if v=(fun j : S => c.val j.val) then weightedForestRemainderProfileLimitPMF y hy c.val else 0 :=
        (tsum_subtype_eq_of_support_subset hsupport).symm
      _ = _ := by
        apply tsum_congr
        intro c
        have he : v=(fun j:S => c.val j.val) := funext (fun j => (c.property j).symm)
        simp [he]
  rw [hm,weightedForestRemainderLimit_restriction_mass,profileProduct_finiteExtend]
  simp_rw [←ProbabilityTheory.poissonPMFReal_ofReal_eq_poissonPMF]
  rw [←ENNReal.ofReal_prod_of_nonneg (fun j _ => ProbabilityTheory.poissonPMFReal_nonneg)]
  congr 1
  simp only [ProbabilityTheory.poissonPMFReal,weightedForestRemainderPoissonRate,NNReal.coe_mk,mul_div_assoc]
  rw [Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib]
  change Real.exp (-(∑ j∈S,weightedForestRemainderRate y j))*_ =
    Real.exp (-(∑ j ∈ S.attach,weightedForestRemainderRate y j.val))*_
  rw [Finset.sum_attach]


/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainder_min_summable (y : ℝ) (hy : 0<y) (n : ℕ) :
    Summable (fun c => min (weightedForestRemainderProfilePMF n y hy c).toReal ((weightedForestRemainderProfileLimitPMF y hy) c).toReal) :=
  Summable.of_nonneg_of_le (fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ => min_le_right _ _) (forestPMF_real_hasSum (weightedForestRemainderProfileLimitPMF y hy)).summable

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainder_min_limit (y : ℝ) (hy : 0<y) :
    Tendsto (fun n => ∑' c, min (weightedForestRemainderProfilePMF n y hy c).toReal ((weightedForestRemainderProfileLimitPMF y hy) c).toReal)
      atTop (𝓝 1) := by
  rw [←(forestPMF_real_hasSum (weightedForestRemainderProfileLimitPMF y hy)).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound:=fun c => ((weightedForestRemainderProfileLimitPMF y hy) c).toReal)
    (forestPMF_real_hasSum _).summable
  · intro c
    simpa only [min_self] using (weightedForestRemainderProfilePMF_pointwise y hy c).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ((weightedForestRemainderProfileLimitPMF y hy) c).toReal) atTop
        (𝓝 ((weightedForestRemainderProfileLimitPMF y hy) c).toReal))
  · filter_upwards with n c
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact min_le_right _ _

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainder_abs_identity (y : ℝ) (hy : 0<y) (n : ℕ) :
    (∑' c, |(weightedForestRemainderProfilePMF n y hy c).toReal-((weightedForestRemainderProfileLimitPMF y hy) c).toReal|)=
      2-2*(∑' c,min (weightedForestRemainderProfilePMF n y hy c).toReal ((weightedForestRemainderProfileLimitPMF y hy) c).toReal) := by
  have hp := forestPMF_real_hasSum (weightedForestRemainderProfilePMF n y hy)
  have hq := forestPMF_real_hasSum (weightedForestRemainderProfileLimitPMF y hy)
  have hm := weightedForestRemainder_min_summable y hy n
  have he (c : ℕ →₀ ℕ) :
      |(weightedForestRemainderProfilePMF n y hy c).toReal-((weightedForestRemainderProfileLimitPMF y hy) c).toReal|=
        (weightedForestRemainderProfilePMF n y hy c).toReal+((weightedForestRemainderProfileLimitPMF y hy) c).toReal-
          2*min (weightedForestRemainderProfilePMF n y hy c).toReal ((weightedForestRemainderProfileLimitPMF y hy) c).toReal := by
    rcases le_total (weightedForestRemainderProfilePMF n y hy c).toReal ((weightedForestRemainderProfileLimitPMF y hy) c).toReal with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [(hp.summable.add hq.summable).tsum_sub (hm.mul_left 2),
    hp.summable.tsum_add hq.summable,tsum_mul_left,hp.tsum_eq,hq.tsum_eq]
  ring

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderTV (y : ℝ) (hy : 0<y) (n : ℕ) : ℝ :=
  (1/2:ℝ)*∑' c, |(weightedForestRemainderProfilePMF n y hy c).toReal-((weightedForestRemainderProfileLimitPMF y hy) c).toReal|

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderTV_limit (y : ℝ) (hy : 0<y) :
    Tendsto (weightedForestRemainderTV y hy) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∑' c, |(weightedForestRemainderProfilePMF n y hy c).toReal-
      ((weightedForestRemainderProfileLimitPMF y hy) c).toReal|) atTop (𝓝 0) := by
    simp_rw [weightedForestRemainder_abs_identity y hy]
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul (weightedForestRemainder_min_limit y hy))
    norm_num at h
    exact h
  simpa only [weightedForestRemainderTV,mul_zero] using ht.const_mul (1/2:ℝ)



/-- True weighted partitions on any finite label set, including the empty set. Math Workspace anchor: h-1e76f06214ac3ef3 -/
local instance weightedRemainderPartitionFintype {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype (ForestPartitionOn S) := Fintype.ofFinite _

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedPartitionLayers {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    (Σ k : Fin (S.card+1),UnorderedDecorated unrootedTreeClass S k.val) ≃ ForestPartitionOn S where
  toFun X := ⟨X.2.1.val,X.2.2⟩
  invFun Q := ⟨⟨Q.1.parts.card,by have h := Q.1.card_parts_le_card; omega⟩,⟨Q.1,rfl⟩,Q.2⟩
  left_inv X := by
    rcases X with ⟨⟨k,hk⟩,⟨P,hP⟩,D⟩
    change P.parts.card=k at hP
    subst k
    rfl
  right_inv _ := rfl

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedPartitionWeightSum {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (y : ℝ) : ℝ :=
  ∑ Q : ForestPartitionOn S,y^Q.1.parts.card

/-- Genuine labelled partition weight is invariant under the particular chosen labels. Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedPartitionWeightSum_card {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (y : ℝ) :
    weightedPartitionWeightSum S y=unrootedForestWeightSum S.card y := by
  classical
  letI (k : Fin (S.card+1)) : Finite (UnorderedDecorated unrootedTreeClass S k.val) :=
    unorderedDecorated_finite _ _ _
  letI (k : Fin (S.card+1)) : Fintype (UnorderedDecorated unrootedTreeClass S k.val) := Fintype.ofFinite _
  rw [weightedPartitionWeightSum,←(weightedPartitionLayers S).sum_comp (fun Q : ForestPartitionOn S => y^Q.1.parts.card),
    Fintype.sum_sigma,unrootedForestWeightSum_by_components]
  have h (k : Fin (S.card+1)) :
      (∑ D : UnorderedDecorated unrootedTreeClass S k.val,y^D.1.val.parts.card)=
        (unrootedForestByKCount S.card k.val:ℝ)*y^k.val := by
    simp_rw [show ∀ D : UnorderedDecorated unrootedTreeClass S k.val,D.1.val.parts.card=k.val from fun D => D.1.property]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
      unorderedDecorated_card_label_invariant _ unrootedTreeClass_zero,
      unrootedForestByKCount,←Nat.card_congr (unrootedForestWithK_equiv (U:=Fin S.card) k.val)]
    rfl
  change (∑ k : Fin (S.card+1),∑ D : UnorderedDecorated unrootedTreeClass S k.val,y^D.1.val.parts.card)=_
  simp_rw [h]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => (unrootedForestByKCount S.card k:ℝ)*y^k) (S.card+1)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderPMF (n : ℕ) (y : ℝ) (hy : 0<y) : PMF ℕ :=
  (weightedForestGraphPMF n y hy).map (forestRemainderSize n)

/-- Actual component count when the unique distinguished large tree is attached. Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedRemainder_large_blocks (n s : ℕ) (hns : 2*s<n) (X : LargeForestBlockData n s) :
    Nat.card (forestRemainder_eventEquiv n s hns X).val.val.ConnectedComponent=X.2.2.1.parts.card+1 := by
  let B := X.1.val
  have hcard : B.card=n-s := (mem_powersetCard.mp X.1.property).2
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  let Q := forestPartition_addBlock B hB X.2.1 X.2.2
  have hfun : (forestRemainder_eventEquiv n s hns X).val=unrootedPartition_toForest Q := rfl
  rw [hfun,unrootedPartition_components_card]
  change (insert B X.2.2.1.parts).card=_
  rw [Finset.card_insert_of_notMem (forestPartition_extendBlock_not_mem B hB X.2.2.1)]

/-- True weight on the fiber of the remainder size, by selection of the actual large tree. Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedRemainder_size_fiber (n s : ℕ) (hns : 2*s<n) (y : ℝ) :
    weightedForestFiberWeight n y (forestRemainderSize n) s =
      (n.choose (n-s):ℝ)*(labelledTreeCount (n-s):ℝ)*y*unrootedForestWeightSum s y := by
  classical
  letI : Fintype (LargeForestBlock n s) := inferInstanceAs
    (Fintype ↥((univ : Finset (Fin n)).powersetCard (n-s)))
  letI (B : LargeForestBlock n s) : Finite (LabelledTree ↥B.val) := labelledTree_finite _
  letI (B : LargeForestBlock n s) : Fintype (LabelledTree ↥B.val) := Fintype.ofFinite _
  letI : Fintype (LargeForestBlockData n s) := by unfold LargeForestBlockData; infer_instance
  letI : Finite (LargestForestRemainderEvent n s) := by unfold LargestForestRemainderEvent; infer_instance
  letI : Fintype (LargestForestRemainderEvent n s) := Fintype.ofFinite _
  unfold weightedForestFiberWeight
  change (∑ A : LargestForestRemainderEvent n s,y^Nat.card A.val.val.ConnectedComponent)=_
  rw [←(forestRemainder_eventEquiv n s hns).sum_comp (fun A : LargestForestRemainderEvent n s =>
    y^Nat.card A.val.val.ConnectedComponent)]
  simp_rw [weightedRemainder_large_blocks n s hns]
  change (∑ X : Σ B : LargeForestBlock n s,LabelledTree ↥B.val × ForestPartitionOn ((univ : Finset (Fin n))\B.val),
    y^(X.2.2.1.parts.card+1))=_
  rw [Fintype.sum_sigma]
  have he (B : LargeForestBlock n s) :
      (∑ T : LabelledTree ↥B.val × ForestPartitionOn ((univ : Finset (Fin n))\B.val),y^(T.2.1.parts.card+1)) =
      (labelledTreeCount (n-s):ℝ)*y*unrootedForestWeightSum s y := by
    rw [Fintype.sum_prod_type]
    simp_rw [pow_succ,←Finset.sum_mul]
    change (∑ _ : LabelledTree ↥B.val,weightedPartitionWeightSum (univ\B.val) y)*y=_
    rw [weightedPartitionWeightSum_card]
    have hB : B.val.card=n-s := (mem_powersetCard.mp B.property).2
    have hc : ((univ : Finset (Fin n))\B.val).card=s := by
      rw [←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin,hB]
      omega
    rw [hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
    have hc' : Nat.card (LabelledTree ↥B.val)=labelledTreeCount (n-s) := by
      change Nat.card (unrootedTreeClass.obj ↥B.val)=unrootedTreeClass.count (n-s)
      rw [unrootedTreeClass.count_eq,Fintype.card_coe,hB]
    rw [hc']
    ring
  change (∑ B : LargeForestBlock n s,∑ T : LabelledTree ↥B.val × ForestPartitionOn ((univ : Finset (Fin n))\B.val),
    y^(T.2.1.parts.card+1))=_
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,forestLargeBlock_card]
  ring

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderPMF_exact (n s : ℕ) (hns : 2*s<n) (y : ℝ) (hy : 0<y) :
    (weightedForestRemainderPMF n y hy s).toReal =
      y*criticalUnrootedTreeWeight (n-s)*unrootedForestMarkedCoeff s y/unrootedForestMarkedCoeff n y := by
  rw [weightedForestRemainderPMF,weightedForestFiberPMF_real,weightedRemainder_size_fiber n s hns,
    criticalUnrootedTreeWeight_count,unrootedForestMarkedCoeff,unrootedForestMarkedCoeff]
  have hfact : (n.choose (n-s):ℝ)*((n-s).factorial:ℝ)*(s.factorial:ℝ)=(n.factorial:ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n-s≤n by omega)
    rw [show n-(n-s)=s by omega] at h
    exact_mod_cast h
  have hpow : treeRho^(n-s)*treeRho^s=treeRho^n := by rw [←pow_add,Nat.sub_add_cancel (by omega : s≤n)]
  have hden := (unrootedForestWeightSum_pos n hy).ne'
  have hρ := (pow_pos treeRho_pos n).ne'
  have h1 : ((n-s).factorial:ℝ)≠0 := by positivity
  have h2 : (s.factorial:ℝ)≠0 := by positivity
  have h3 : (n.factorial:ℝ)≠0 := by positivity
  rw [←hfact]
  field_simp
  rw [←hpow]
  ring

/-- Weighted balance event: each actual tree is assigned its factor exactly once after splitting. Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestBalanceDataWeight (n : ℕ) (y : ℝ) (X : ForestBalancedSplitData n) : ℝ :=
  y^X.2.2.1.1.parts.card*y^X.2.2.2.1.parts.card

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestBalanceDataWeight_select (n : ℕ) (y : ℝ) (A : ForestNoLargeTreeEvent n) :
    weightedForestBalanceDataWeight n y (forestBalancedSplitSelect n A)=y^Nat.card A.val.val.ConnectedComponent := by
  unfold weightedForestBalanceDataWeight forestBalancedSplitSelect
  dsimp only
  rw [←pow_add,unrootedForest_graph_components]
  let Q := unrootedForest_asPartition A.val
  have hsmall : 2*Q.1.parts.sup Finset.card≤n := A.property
  let T := Classical.choose (forestBalancedSubset_exists n Q.1 hsmall)
  have hT := Classical.choose_spec (forestBalancedSubset_exists n Q.1 hsmall)
  change y^(T.card+(Q.1.parts\T).card)=y^Q.1.parts.card
  have he : T.card+(Q.1.parts\T).card=Q.1.parts.card := by
    exact (Nat.add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hT.1)
  exact congrArg (fun k : ℕ => y^k) he

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
local instance weightedForestNoLargeTreeFintype (n : ℕ) : Fintype (ForestNoLargeTreeEvent n) :=
  by
    letI : Finite (ForestNoLargeTreeEvent n) := by unfold ForestNoLargeTreeEvent; infer_instance
    exact Fintype.ofFinite _

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
local instance weightedForestBalancedDataFintype (n : ℕ) : Fintype (ForestBalancedSplitData n) := by
  unfold ForestBalancedSplitData
  infer_instance

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestNoLargeTreeWeight (n : ℕ) (y : ℝ) : ℝ :=
  ∑ A : ForestNoLargeTreeEvent n,y^Nat.card A.val.val.ConnectedComponent

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestBalanceDataWeight_sum (n : ℕ) (y : ℝ) :
    (∑ X : ForestBalancedSplitData n,weightedForestBalanceDataWeight n y X)=
     ∑ s∈forestBalanceSizes n,(n.choose s:ℝ)*unrootedForestWeightSum s y*unrootedForestWeightSum (n-s) y := by
  classical
  change (∑ X : Σ s : forestBalanceSizes n,Σ B : ↥((univ : Finset (Fin n)).powersetCard s.val),
    ForestPartitionOn B.val × ForestPartitionOn (univ\B.val),weightedForestBalanceDataWeight n y X)=_
  rw [Fintype.sum_sigma]
  have he (s : forestBalanceSizes n) :
      (∑ D : Σ B : ↥((univ : Finset (Fin n)).powersetCard s.val),
        ForestPartitionOn B.val × ForestPartitionOn (univ\B.val),y^D.2.1.1.parts.card*y^D.2.2.1.parts.card)=
        (n.choose s.val:ℝ)*unrootedForestWeightSum s.val y*unrootedForestWeightSum (n-s.val) y := by
    rw [Fintype.sum_sigma]
    have hB (B : ↥((univ : Finset (Fin n)).powersetCard s.val)) :
        (∑ T : ForestPartitionOn B.val × ForestPartitionOn (univ\B.val),
          y^T.1.1.parts.card*y^T.2.1.parts.card)=
          unrootedForestWeightSum s.val y*unrootedForestWeightSum (n-s.val) y := by
      rw [Fintype.sum_prod_type]
      simp_rw [←Finset.mul_sum]
      rw [←Finset.sum_mul]
      change weightedPartitionWeightSum B.val y*weightedPartitionWeightSum (univ\B.val) y=_
      rw [weightedPartitionWeightSum_card,weightedPartitionWeightSum_card]
      have hc : B.val.card=s.val := (mem_powersetCard.mp B.property).2
      rw [←Finset.compl_eq_univ_sdiff,Finset.card_compl,Fintype.card_fin,hc]
    simp_rw [hB]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,Finset.card_powersetCard,
      Finset.card_univ,Fintype.card_fin]
    ring
  change (∑ s : forestBalanceSizes n,∑ D : Σ B : ↥((univ : Finset (Fin n)).powersetCard s.val),
    ForestPartitionOn B.val × ForestPartitionOn (univ\B.val),y^D.2.1.1.parts.card*y^D.2.2.1.parts.card)=_
  simp_rw [he]
  exact Finset.sum_attach (forestBalanceSizes n) (fun s : ℕ => (n.choose s:ℝ)*unrootedForestWeightSum s y*
    unrootedForestWeightSum (n-s) y)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestNoLargeTreeWeight_bound (n : ℕ) (y : ℝ) (hy : 0<y) :
    weightedForestNoLargeTreeWeight n y≤
      ∑ s∈forestBalanceSizes n,(n.choose s:ℝ)*unrootedForestWeightSum s y*unrootedForestWeightSum (n-s) y := by
  classical
  let f : ForestNoLargeTreeEvent n ↪ ForestBalancedSplitData n :=
    ⟨forestBalancedSplitSelect n,forestBalancedSplitSelect_injective n⟩
  rw [←weightedForestBalanceDataWeight_sum n y]
  unfold weightedForestNoLargeTreeWeight
  change (∑ A : ForestNoLargeTreeEvent n,y^Nat.card A.val.val.ConnectedComponent)≤_
  calc
    _ = ∑ X∈(univ : Finset (ForestNoLargeTreeEvent n)).map f,weightedForestBalanceDataWeight n y X := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro A hA
      exact (weightedForestBalanceDataWeight_select n y A).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun X _ _ => by
      unfold weightedForestBalanceDataWeight
      positivity)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestNoLargeTreeProb (n : ℕ) (y : ℝ) : ℝ :=
  weightedForestNoLargeTreeWeight n y/unrootedForestWeightSum n y

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestBalance_scaled (n s : ℕ) (hs : s≤n) (y : ℝ) (hy : 0<y) :
    (n.choose s:ℝ)*unrootedForestWeightSum s y*unrootedForestWeightSum (n-s) y/
      unrootedForestWeightSum n y=
      unrootedForestMarkedCoeff s y*unrootedForestMarkedCoeff (n-s) y/unrootedForestMarkedCoeff n y := by
  rw [unrootedForestMarkedCoeff,unrootedForestMarkedCoeff,unrootedForestMarkedCoeff]
  have hfact : (n.choose s:ℝ)*(s.factorial:ℝ)*((n-s).factorial:ℝ)=(n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hpow : treeRho^s*treeRho^(n-s)=treeRho^n := by rw [←pow_add,Nat.add_sub_of_le hs]
  have hden := (unrootedForestWeightSum_pos n hy).ne'
  have hρ := (pow_pos treeRho_pos n).ne'
  have h1 : (s.factorial:ℝ)≠0 := by positivity
  have h2 : ((n-s).factorial:ℝ)≠0 := by positivity
  have h3 : (n.factorial:ℝ)≠0 := by positivity
  rw [←hfact]
  field_simp
  rw [←hpow]
  ring

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestNoLargeTreeProb_le (n : ℕ) (y : ℝ) (hy : 0<y) :
    weightedForestNoLargeTreeProb n y≤
      (∑ s∈forestBalanceSizes n,unrootedForestMarkedCoeff s y*unrootedForestMarkedCoeff (n-s) y)/
        unrootedForestMarkedCoeff n y := by
  unfold weightedForestNoLargeTreeProb
  apply (div_le_div_of_nonneg_right (weightedForestNoLargeTreeWeight_bound n y hy)
    (unrootedForestWeightSum_pos n hy).le).trans
  rw [Finset.sum_div,Finset.sum_div]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro s hs
  exact weightedForestBalance_scaled n s (forestBalanceSizes_mem.mp hs).1 y hy

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestCriticalMass_asymptotic (y : ℝ) (hy : 0<y) :
    (fun n : ℕ => unrootedForestMarkedCoeff n y) ~[atTop] (fun n : ℕ =>
      ((y*Real.exp (y/2))*(1/Real.sqrt (2*Real.pi)))*(n:ℝ)^(-5/2:ℝ)) := by
  have hne : ∀ᶠ n : ℕ in atTop, (y*Real.exp (y/2))*criticalUnrootedTreeWeight n≠0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_ne_zero ((mul_pos hy (Real.exp_pos _)).ne') (criticalUnrootedTreeWeight_pos n hn).ne'
  have h₁ : (fun n : ℕ => unrootedForestMarkedCoeff n y) ~[atTop] (fun n => (y*Real.exp (y/2))*criticalUnrootedTreeWeight n) := by
    apply (isEquivalent_iff_tendsto_one hne).mpr
    have h := (forestMarkedCoeff_limit y).div_const (y*Real.exp (y/2))
    rw [div_self ((mul_pos hy (Real.exp_pos _)).ne')] at h
    apply h.congr'
    filter_upwards with n
    simp [div_eq_mul_inv,mul_assoc,mul_comm]
  apply h₁.trans
  have h := (IsEquivalent.refl (u:=fun _ : ℕ => (y*Real.exp (y/2)))).mul criticalUnrootedTreeWeight_stirling
  apply h.congr_right
  filter_upwards with n
  change (y*Real.exp (y/2))*unrootedTreeStirlingMain n=_
  unfold unrootedTreeStirlingMain
  ring

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestPowerBounds (y : ℝ) (hy : 0<y) :
    ∃ L U : ℝ, 0<L ∧ 0<U ∧ ∀ n : ℕ,0<n →
      (L*(n:ℝ)^(-5/2:ℝ)≤unrootedForestMarkedCoeff n y ∧ unrootedForestMarkedCoeff n y≤U*(n:ℝ)^(-5/2:ℝ)) ∧
      (L*(n:ℝ)^(-5/2:ℝ)≤criticalUnrootedTreeWeight n ∧ criticalUnrootedTreeWeight n≤U*(n:ℝ)^(-5/2:ℝ)) := by
  let c : ℝ := 1/Real.sqrt (2*Real.pi)
  have hc : 0<c := by dsimp [c]; positivity
  have hfst : criticalUnrootedTreeWeight ~[atTop] (fun n : ℕ => c*(n:ℝ)^(-(5/2):ℝ)) := by
    convert criticalUnrootedTreeWeight_stirling using 1
    funext n
    unfold c unrootedTreeStirlingMain
    rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
  have hsnd : (fun n : ℕ => unrootedForestMarkedCoeff n y) ~[atTop] (fun n : ℕ =>
      (y*Real.exp (y/2))*c*(n:ℝ)^(-(5/2):ℝ)) := by
    convert weightedForestCriticalMass_asymptotic y hy using 1
    funext n
    rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
  obtain ⟨a,b,ha,hb,hab⟩ := powerTail_ratio_bounded hc criticalUnrootedTreeWeight_pos hfst
  obtain ⟨d,e,hd,he,hde⟩ := powerTail_ratio_bounded (mul_pos (mul_pos hy (Real.exp_pos _)) hc)
    (fun n _ => unrootedForestMarkedCoeff_pos n hy) hsnd
  let L := min (a*c) (d*((y*Real.exp (y/2))*c))
  let U := max (b*c) (e*((y*Real.exp (y/2))*c))
  refine ⟨L,U,lt_min (mul_pos ha hc) (mul_pos hd (mul_pos (mul_pos hy (Real.exp_pos _)) hc)),
    lt_max_of_lt_left (mul_pos hb hc),?_⟩
  intro n hn
  have hp : 0<(n:ℝ)^(-(5/2):ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hu := (hab n hn)
  have hf := (hde n hn)
  have huL := (le_div_iff₀ (mul_pos hc hp)).mp hu.1
  have huU := (div_le_iff₀ (mul_pos hc hp)).mp hu.2
  have hfL := (le_div_iff₀ (mul_pos (mul_pos (mul_pos hy (Real.exp_pos _)) hc) hp)).mp hf.1
  have hfU := (div_le_iff₀ (mul_pos (mul_pos (mul_pos hy (Real.exp_pos _)) hc) hp)).mp hf.2
  rw [←mul_assoc] at huL huU hfL hfU
  have hL : (-(5/2):ℝ)=(-5/2:ℝ) := by ring
  rw [hL] at huL huU hfL hfU hp
  dsimp [L,U]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans hfL
  · exact hfU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans huL
  · exact huU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)


/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestNoLargeTreeProb_power_bound (y : ℝ) (hy : 0<y) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,0<n →
      weightedForestNoLargeTreeProb n y ≤ C*(n:ℝ)^(-3/2:ℝ) := by
  obtain ⟨L,U,hL,hU,hLU⟩ := weightedForestPowerBounds y hy
  let K := U*(1/4:ℝ)^(-5/2:ℝ)
  have hK : 0<K := mul_pos hU (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨2*K^2/L,by positivity,?_⟩
  intro n hn
  let p := (n:ℝ)^(-5/2:ℝ)
  have hp : 0<p := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have ha : 0<unrootedForestMarkedCoeff n y := unrootedForestMarkedCoeff_pos n hy
  have hbound (s : ℕ) (hs : s∈forestBalanceSizes n) :
      unrootedForestMarkedCoeff s y*unrootedForestMarkedCoeff (n-s) y/unrootedForestMarkedCoeff n y ≤ K^2/L*p := by
    have hh := forestBalanceSizes_mem.mp hs
    have hspos : 0<s := by omega
    have htpos : 0<n-s := by omega
    have ht : n≤4*(n-s) := by omega
    have hsu : unrootedForestMarkedCoeff s y ≤ K*p := by
      apply ((hLU s hspos).1.2).trans
      dsimp [K,p]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (forestPower_quarter hn hh.2.1) hU.le
    have htu : unrootedForestMarkedCoeff (n-s) y ≤ K*p := by
      apply ((hLU (n-s) htpos).1.2).trans
      dsimp [K,p]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (forestPower_quarter hn ht) hU.le
    have hm : unrootedForestMarkedCoeff s y*unrootedForestMarkedCoeff (n-s) y≤(K*p)^2 := by
      rw [pow_two]
      exact mul_le_mul hsu htu (unrootedForestMarkedCoeff_pos _ hy).le (mul_pos hK hp).le
    calc
      _ ≤ (K*p)^2/(L*p) := by
        exact div_le_div₀ (by positivity) hm (mul_pos hL hp) (hLU n hn).1.1
      _ = _ := by field_simp
  apply (weightedForestNoLargeTreeProb_le n y hy).trans
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ s∈forestBalanceSizes n,K^2/L*p := Finset.sum_le_sum hbound
    _ = ((forestBalanceSizes n).card:ℝ)*(K^2/L*p) := by simp [nsmul_eq_mul]
    _ ≤ (2*(n:ℝ))*(K^2/L*p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : (forestBalanceSizes n).card≤n+1 := by
        unfold forestBalanceSizes
        exact (card_filter_le _ _).trans_eq (card_range _)
      have hcard' : (forestBalanceSizes n).card≤2*n := by omega
      exact_mod_cast hcard'
    _ = 2*K^2/L*(n:ℝ)^(-3/2:ℝ) := by
      have hnr : 0<(n:ℝ) := by exact_mod_cast hn
      have he : (n:ℝ)*p=(n:ℝ)^(-3/2:ℝ) := by
        dsimp [p]
        calc
          (n:ℝ)*(n:ℝ)^(-5/2:ℝ) = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-5/2:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hnr]; norm_num
      calc
        _ = 2*K^2/L*((n:ℝ)*p) := by ring
        _ = _ := by rw [he]


/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderRatio_bounds (y : ℝ) (hy : 0<y) :
    ∃ l H : ℝ,0<l ∧ 0<H ∧ ∀ n s : ℕ,2*s<n →
      l≤criticalUnrootedTreeWeight (n-s)/unrootedForestMarkedCoeff n y ∧
      criticalUnrootedTreeWeight (n-s)/unrootedForestMarkedCoeff n y≤H := by
  obtain ⟨L,U,hL,hU,hLU⟩ := weightedForestPowerBounds y hy
  let K : ℝ := (1/2:ℝ)^(-5/2:ℝ)
  have hK : 0<K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨L/U,U*K/L,by positivity,by positivity,?_⟩
  intro n s hns
  have hn : 0<n := by omega
  have ht : 0<n-s := by omega
  have ht_le : n-s≤n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have htR : 0<((n-s:ℕ):ℝ) := by exact_mod_cast ht
  have hp : 0<(n:ℝ)^(-5/2:ℝ) := Real.rpow_pos_of_pos hnR _
  have hpowL : (n:ℝ)^(-5/2:ℝ)≤((n-s:ℕ):ℝ)^(-5/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos htR (by exact_mod_cast ht_le) (by norm_num)
  have hhalf : (1/2:ℝ)*(n:ℝ)≤((n-s:ℕ):ℝ) := by
    have h : n≤2*(n-s) := by omega
    have h' : (n:ℝ)≤2*((n-s:ℕ):ℝ) := by exact_mod_cast h
    linarith
  have hpowU : ((n-s:ℕ):ℝ)^(-5/2:ℝ)≤K*(n:ℝ)^(-5/2:ℝ) := by
    have hh := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hnR) hhalf
      (by norm_num : (-5/2:ℝ)≤0)
    rwa [Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) hnR.le] at hh
  have hNumL : L*(n:ℝ)^(-5/2:ℝ)≤criticalUnrootedTreeWeight (n-s) :=
    (mul_le_mul_of_nonneg_left hpowL hL.le).trans (hLU _ ht).2.1
  have hNumU : criticalUnrootedTreeWeight (n-s)≤U*K*(n:ℝ)^(-5/2:ℝ) := by
    rw [mul_assoc]
    exact (hLU _ ht).2.2.trans (mul_le_mul_of_nonneg_left hpowU hU.le)
  constructor
  · calc
      L/U = (L*(n:ℝ)^(-5/2:ℝ))/(U*(n:ℝ)^(-5/2:ℝ)) := by field_simp
      _ ≤ _ := div_le_div₀ (criticalUnrootedTreeWeight_nonneg _) hNumL (unrootedForestMarkedCoeff_pos n hy) (hLU n hn).1.2
  · calc
      _ ≤ (U*K*(n:ℝ)^(-5/2:ℝ))/(L*(n:ℝ)^(-5/2:ℝ)) :=
        div_le_div₀ (by positivity) hNumU (by positivity) (hLU n hn).1.1
      _ = _ := by field_simp


/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestNoLargeTreeProb_eq_bad_mass (n : ℕ) (y : ℝ) (hy : 0<y) :
    weightedForestNoLargeTreeProb n y =
      ∑ s∈forestBadSizes n,(weightedForestRemainderPMF n y hy s).toReal := by
  classical
  letI (s : forestBadSizes n) : Finite (LargestForestRemainderEvent n s.val) := by
    unfold LargestForestRemainderEvent
    infer_instance
  letI (s : forestBadSizes n) : Fintype (LargestForestRemainderEvent n s.val) := Fintype.ofFinite _
  unfold weightedForestNoLargeTreeProb weightedForestNoLargeTreeWeight
  rw [←(forestBadSizesEquiv n).sum_comp (fun A : ForestNoLargeTreeEvent n => y^Nat.card A.val.val.ConnectedComponent),
    Fintype.sum_sigma,Finset.sum_div]
  simp_rw [weightedForestRemainderPMF,weightedForestFiberPMF_real]
  change (∑ s : forestBadSizes n,weightedForestFiberWeight n y (forestRemainderSize n) s.val/
    unrootedForestWeightSum n y)=_
  exact Finset.sum_attach (forestBadSizes n) (fun s : ℕ => weightedForestFiberWeight n y
    (forestRemainderSize n) s/unrootedForestWeightSum n y)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestCriticalMass_tsum (y : ℝ) (n : ℕ) :
    unrootedForestMarkedCoeff n y=∑' k,y^k/(k.factorial:ℝ)*powerTailConvPow criticalUnrootedTreeWeight k n := by
  rw [unrootedForestMarkedCoeff_convolution]
  symm
  apply tsum_eq_sum
  intro k hk
  have h : n<k := by simpa only [Finset.mem_range,not_lt] using hk
  have hz := unrootedForestScaledCount_of_gt n k h
  rw [unrootedForestScaledCount_convolution] at hz
  have hzero : powerTailConvPow criticalUnrootedTreeWeight k n=0 := by
    exact (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  rw [hzero,mul_zero]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestCriticalMass_total (y : ℝ) (hy : 0<y) :
    Summable (fun n : ℕ => unrootedForestMarkedCoeff n y) ∧
      (∑' n,unrootedForestMarkedCoeff n y)=Real.exp (y/2) := by
  let f : ℕ → ℕ → ℝ := fun k n => y^k/(k.factorial:ℝ)*powerTailConvPow criticalUnrootedTreeWeight k n
  have hnon : ∀ p : ℕ×ℕ,0≤Function.uncurry f p := by
    intro p
    exact mul_nonneg (div_nonneg (pow_nonneg hy.le _) (by positivity))
      (powerTailConvPow_nonneg _ criticalUnrootedTreeWeight_nonneg p.1 p.2)
  have hcol (k : ℕ) : (∑' n,f k n)=(y/2)^k/(k.factorial:ℝ) := by
    unfold f
    rw [tsum_mul_left,powerTailConvPow_mass _ criticalUnrootedTreeWeight_nonneg
      criticalUnrootedTreeWeight_summable,criticalUnrootedTreeWeight_mass,div_pow]
    rw [div_pow y 2 k,one_pow]
    ring
  have hs : Summable (Function.uncurry f) := (summable_prod_of_nonneg hnon).2 ⟨fun k => by
    change Summable (fun n => y^k/(k.factorial:ℝ)*powerTailConvPow criticalUnrootedTreeWeight k n)
    exact (powerTailConvPow_summable _ criticalUnrootedTreeWeight_nonneg
      criticalUnrootedTreeWeight_summable k).mul_left _, by
    simp_rw [show ∀ k,(∑' n,Function.uncurry f (k,n))=(y/2)^k/(k.factorial:ℝ) from hcol]
    exact Real.summable_pow_div_factorial _⟩
  have hswap : Summable (fun p : ℕ×ℕ => f p.2 p.1) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  have he (n : ℕ) : unrootedForestMarkedCoeff n y=∑' k,f k n := weightedForestCriticalMass_tsum y n
  have hfun : (fun n => unrootedForestMarkedCoeff n y)=(fun n => ∑' k,f k n) := funext he
  refine ⟨?_ ,?_⟩
  · rw [hfun]
    exact hswap.prod
  · simp_rw [he]
    rw [hs.tsum_comm]
    simp_rw [hcol]
    exact forestExpSeries _

/-- True formal pointing identity for marked forests. Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestCriticalSeries_derivative (y : ℝ) :
    PowerSeries.derivative ℝ (unrootedForestMarkedSeries y)=
      PowerSeries.C y*(unrootedForestMarkedSeries y*PowerSeries.derivative ℝ criticalUnrootedTreeSeries) := by
  have h := unrootedForestMarkedSeries_exp y
  have harg : (PowerSeries.C y*criticalUnrootedTreeSeries).constantCoeff=0 := by
    rw [map_mul,criticalUnrootedTreeSeries_const_zero,mul_zero]
  have hd : PowerSeries.derivative ℝ (PowerSeries.C y*criticalUnrootedTreeSeries)=
      PowerSeries.C y*PowerSeries.derivative ℝ criticalUnrootedTreeSeries := by
    change PowerSeries.derivativeFun (PowerSeries.C y*criticalUnrootedTreeSeries)=
      PowerSeries.C y*PowerSeries.derivativeFun criticalUnrootedTreeSeries
    rw [PowerSeries.derivativeFun_mul,PowerSeries.derivativeFun_C,smul_zero,add_zero,smul_eq_mul]
  rw [h,PowerSeries.derivative_subst ℝ (PowerSeries.HasSubst.of_constantCoeff_zero harg),
    PowerSeries.derivative_exp,hd]
  ring

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestCriticalMass_pointing (y : ℝ) (n : ℕ) :
    ((n+1:ℕ):ℝ)*unrootedForestMarkedCoeff (n+1) y=
      y*∑ p∈Finset.antidiagonal n,unrootedForestMarkedCoeff p.1 y*
        (((p.2+1:ℕ):ℝ)*criticalUnrootedTreeWeight (p.2+1)) := by
  have h := congrArg (PowerSeries.coeff n) (weightedForestCriticalSeries_derivative y)
  have hu (m : ℕ) : PowerSeries.coeff m criticalUnrootedTreeSeries=criticalUnrootedTreeWeight m := by
    simpa only [pow_one,powerTailConvPow_one] using criticalUnrootedTreeSeries_pow_coeff m 1
  rw [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_derivative,unrootedForestMarkedSeries,PowerSeries.coeff_mk,hu] at h
  calc
    _ = unrootedForestMarkedCoeff (n+1) y*(n+1:ℕ) := by ring
    _ = _ := by
      push_cast
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      ring

set_option maxHeartbeats 400000 in
/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestCriticalMass_firstMoment (y : ℝ) (hy : 0<y) :
    Summable (fun n : ℕ => (n:ℝ)*unrootedForestMarkedCoeff n y) ∧
      (∑' n : ℕ,(n:ℝ)*unrootedForestMarkedCoeff n y)=y*Real.exp (y/2) := by
  let u := fun n : ℕ => (n:ℝ)*criticalUnrootedTreeWeight n
  have hu : Summable u := by
    simp_rw [u,criticalUnrootedTreeWeight_pointing]
    exact criticalRootedTreeWeight_summable
  have hus : Summable (fun n => u (n+1)) := (summable_nat_add_iff 1).2 hu
  have ha := (weightedForestCriticalMass_total y hy).1
  have hprod : Summable (fun p : ℕ×ℕ => unrootedForestMarkedCoeff p.1 y*u (p.2+1)) :=
    ha.mul_of_nonneg hus (fun n => (unrootedForestMarkedCoeff_pos n hy).le) (fun n => by
      dsimp [u]; positivity [criticalUnrootedTreeWeight_nonneg (n+1)])
  have hs : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*unrootedForestMarkedCoeff (n+1) y) := by
    simp_rw [weightedForestCriticalMass_pointing]
    change Summable (fun n : ℕ => y*∑ p∈Finset.antidiagonal n,unrootedForestMarkedCoeff p.1 y*u (p.2+1))
    exact (summable_sum_mul_antidiagonal_of_summable_mul
      (f:=fun n => unrootedForestMarkedCoeff n y) (g:=fun k : ℕ => u (k+1)) hprod).mul_left _
  have hsall := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)*unrootedForestMarkedCoeff n y) 1).mp hs
  refine ⟨hsall,?_⟩
  have hsumu : (∑' n,u (n+1))=1 := by
    have h := hu.tsum_eq_zero_add
    change (∑' n : ℕ,(n:ℝ)*criticalUnrootedTreeWeight n)=u 0+∑' n,u (n+1) at h
    rw [criticalUnrootedTreeWeight_firstMoment] at h
    simpa [u] using h.symm
  rw [hsall.tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  simp_rw [weightedForestCriticalMass_pointing]
  change (∑' n : ℕ,y*∑ p∈Finset.antidiagonal n,unrootedForestMarkedCoeff p.1 y*u (p.2+1))=_
  rw [tsum_mul_left,←ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hus hprod,
    (weightedForestCriticalMass_total y hy).2,hsumu,mul_one]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderPMF_pointwise (y : ℝ) (hy : 0<y) (s : ℕ) :
    Tendsto (fun n => (weightedForestRemainderPMF n y hy s).toReal) atTop
      (𝓝 (Real.exp (-(y/2))*unrootedForestMarkedCoeff s y)) := by
  have htail : criticalUnrootedTreeWeight ~[atTop] (fun n : ℕ => 1/Real.sqrt (2*Real.pi)*
      (n:ℝ)^(-(5/2):ℝ)) := by
    convert criticalUnrootedTreeWeight_stirling using 1
    funext n
    unfold unrootedTreeStirlingMain
    rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
  have ht := powerTail_shift_ratio (by positivity : 0<1/Real.sqrt (2*Real.pi)) htail s
  have h := ((ht.const_mul y).mul_const (unrootedForestMarkedCoeff s y)).div
    (forestMarkedCoeff_limit y) (mul_pos hy (Real.exp_pos _)).ne'
  simp only [mul_one] at h
  have he : y*unrootedForestMarkedCoeff s y/(y*Real.exp (y/2)) =
      Real.exp (-(y/2))*unrootedForestMarkedCoeff s y := by
    rw [Real.exp_neg]
    field_simp
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2*s)] with n hn
  rw [weightedForestRemainderPMF_exact n s hn y hy]
  have hu := (criticalUnrootedTreeWeight_pos n (by omega)).ne'
  have ha := (unrootedForestMarkedCoeff_pos n hy).ne'
  change (y*(criticalUnrootedTreeWeight (n-s)/criticalUnrootedTreeWeight n)*
    unrootedForestMarkedCoeff s y)/(unrootedForestMarkedCoeff n y/criticalUnrootedTreeWeight n)=_
  field_simp

/-- Real expected remainder size for the actual weighted PMF. Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderMean (n : ℕ) (y : ℝ) (hy : 0<y) : ℝ :=
  ∑ s∈range (n+1),(s:ℝ)*(weightedForestRemainderPMF n y hy s).toReal

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderGoodMean (n : ℕ) (y : ℝ) (hy : 0<y) : ℝ :=
  ∑' s : ℕ, if 2*s<n then (s:ℝ)*(weightedForestRemainderPMF n y hy s).toReal else 0

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderBadMean (n : ℕ) (y : ℝ) (hy : 0<y) : ℝ :=
  ∑ s∈forestBadSizes n,(s:ℝ)*(weightedForestRemainderPMF n y hy s).toReal

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderMean_split (n : ℕ) (y : ℝ) (hy : 0<y) :
    weightedForestRemainderMean n y hy=weightedForestRemainderGoodMean n y hy+
      weightedForestRemainderBadMean n y hy := by
  unfold weightedForestRemainderGoodMean
  rw [tsum_eq_sum (s:=range (n+1)) (by
    intro s hs
    have h : ¬2*s<n := by simp only [mem_range,not_lt] at hs; omega
    simp [h])]
  rw [weightedForestRemainderBadMean,forestBadSizes,Finset.sum_filter,←Finset.sum_add_distrib]
  unfold weightedForestRemainderMean
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : 2*s<n
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderBadMean_bound (n : ℕ) (y : ℝ) (hy : 0<y) :
    0≤weightedForestRemainderBadMean n y hy ∧
      weightedForestRemainderBadMean n y hy≤(n:ℝ)*weightedForestNoLargeTreeProb n y := by
  rw [weightedForestRemainderBadMean,weightedForestNoLargeTreeProb_eq_bad_mass n y hy,Finset.mul_sum]
  refine ⟨Finset.sum_nonneg (fun _ _ => by positivity),Finset.sum_le_sum ?_⟩
  intro s hs
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  exact_mod_cast (forestBadSizes_mem.mp hs).1

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderGoodMean_limit (y : ℝ) (hy : 0<y) :
    Tendsto (fun n => weightedForestRemainderGoodMean n y hy) atTop (𝓝 y) := by
  obtain ⟨l,H,hl,hH,hbounds⟩ := weightedForestRemainderRatio_bounds y hy
  let f : ℕ → ℕ → ℝ := fun n s => if 2*s<n then (s:ℝ)*(weightedForestRemainderPMF n y hy s).toReal else 0
  have hdom : ∀ᶠ n in (atTop : Filter ℕ),∀ s,
      ‖f n s‖≤(y*H)*((s:ℝ)*unrootedForestMarkedCoeff s y) := by
    filter_upwards with n s
    by_cases h : 2*s<n
    · rw [show f n s=(s:ℝ)*(weightedForestRemainderPMF n y hy s).toReal by simp [f,h],
        Real.norm_eq_abs,abs_of_nonneg (by positivity),weightedForestRemainderPMF_exact n s h y hy]
      calc
        _ = (y*((s:ℝ)*unrootedForestMarkedCoeff s y))*
            (criticalUnrootedTreeWeight (n-s)/unrootedForestMarkedCoeff n y) := by ring
        _ ≤ (y*((s:ℝ)*unrootedForestMarkedCoeff s y))*H :=
          mul_le_mul_of_nonneg_left (hbounds n s h).2 (by positivity [unrootedForestMarkedCoeff_pos s hy])
        _ = _ := by ring
    · simp [f,h]
      positivity [unrootedForestMarkedCoeff_pos s hy]
  have hp (s : ℕ) : Tendsto (fun n => f n s) atTop
      (𝓝 ((s:ℝ)*(Real.exp (-(y/2))*unrootedForestMarkedCoeff s y))) := by
    have h := (weightedForestRemainderPMF_pointwise y hy s).const_mul (s:ℝ)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (2*s)] with n hn
    simp [f,hn]
  have ht := tendsto_tsum_of_dominated_convergence
    (bound:=fun s : ℕ => (y*H)*((s:ℝ)*unrootedForestMarkedCoeff s y))
    ((weightedForestCriticalMass_firstMoment y hy).1.mul_left (y*H)) hp hdom
  have hs : (∑' s : ℕ,(s:ℝ)*(Real.exp (-(y/2))*unrootedForestMarkedCoeff s y))=y := by
    calc
      _ = ∑' s : ℕ,Real.exp (-(y/2))*((s:ℝ)*unrootedForestMarkedCoeff s y) := by
        apply tsum_congr
        intro s
        ring
      _ = _ := by
        rw [tsum_mul_left,(weightedForestCriticalMass_firstMoment y hy).2,←mul_left_comm y,←Real.exp_add,
          neg_add_cancel,Real.exp_zero,mul_one]
  rw [hs] at ht
  exact ht

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderBadMean_limit (y : ℝ) (hy : 0<y) :
    Tendsto (fun n => weightedForestRemainderBadMean n y hy) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := weightedForestNoLargeTreeProb_power_bound y hy
  have hupper : ∀ᶠ n : ℕ in atTop,weightedForestRemainderBadMean n y hy≤C*(n:ℝ)^(-1/2:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (n:ℝ)*weightedForestNoLargeTreeProb n y := (weightedForestRemainderBadMean_bound n y hy).2
      _ ≤ (n:ℝ)*(C*(n:ℝ)^(-3/2:ℝ)) := mul_le_mul_of_nonneg_left (hbound n hn) (by positivity)
      _ = _ := by
        rw [mul_left_comm]
        congr 1
        nth_rw 1 [←Real.rpow_one (n:ℝ)]
        rw [←Real.rpow_add hnR]
        norm_num
  have h := ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/2:ℝ))).comp
    tendsto_natCast_atTop_atTop).const_mul C
  simp only [mul_zero,Function.comp_apply,show (-(1/2):ℝ)=(-1/2:ℝ) by ring] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Filter.Eventually.of_forall fun n => (weightedForestRemainderBadMean_bound n y hy).1) hupper

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderMean_limit (y : ℝ) (hy : 0<y) :
    Tendsto (fun n => weightedForestRemainderMean n y hy) atTop (𝓝 y) := by
  simp_rw [weightedForestRemainderMean_split]
  simpa only [add_zero] using (weightedForestRemainderGoodMean_limit y hy).add (weightedForestRemainderBadMean_limit y hy)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
def weightedForestRemainderCoordinatePMF (y : ℝ) (hy : 0<y) (j : ℕ) : PMF ℕ :=
  (weightedForestRemainderProfileLimitPMF y hy).map (fun c => c j)

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderCoordinatePMF_eq (y : ℝ) (hy : 0<y) (j : ℕ) :
    weightedForestRemainderCoordinatePMF y hy j=ProbabilityTheory.poissonPMF (weightedForestRemainderPoissonRate y hy j) := by
  classical
  ext k
  let S : Finset ℕ := {j}
  let v : S → ℕ := fun _ => k
  have h : weightedForestRemainderCoordinatePMF y hy j k = weightedForestRemainderMarginal y hy S v := by
    rw [weightedForestRemainderCoordinatePMF,weightedForestRemainderMarginal,PMF.map_apply,PMF.map_apply]
    apply tsum_congr
    intro c
    have hiff : v=(fun s:S => c s.val) ↔ k=c j := by
      constructor
      · intro h
        exact congrFun h ⟨j,by simp [S]⟩
      · intro h
        funext s
        have hj : s.val=j := Finset.mem_singleton.mp (show s.val∈({j}:Finset ℕ) from s.property)
        simpa [v,hj] using h
    by_cases he : k=c j <;> simp [he,hiff]
  rw [h,weightedForestRemainderMarginal_exact]
  change ∏ i ∈ S.attach,ProbabilityTheory.poissonPMF (weightedForestRemainderPoissonRate y hy i.val) k=_
  rw [Finset.prod_attach S (fun i : ℕ => ProbabilityTheory.poissonPMF (weightedForestRemainderPoissonRate y hy i) k)]
  simp [S]


/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderCoordinate_mean (y : ℝ) (hy : 0<y) (j : ℕ) :
    HasSum (fun k : ℕ => (k:ℝ)*(weightedForestRemainderCoordinatePMF y hy j k).toReal)
      (weightedForestRemainderRate y j) := by
  rw [weightedForestRemainderCoordinatePMF_eq]
  exact forestPoisson_first_hasSum (weightedForestRemainderPoissonRate y hy j)

/-- The sum of the actual independent limiting coordinate means, weighted by positive sizes. Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderLimitMeans_total (y : ℝ) :
    (∑' j : ℕ,((j+1:ℕ):ℝ)*weightedForestRemainderRate y j)=y := by
  have hs : Summable (fun n : ℕ => (n:ℝ)*criticalUnrootedTreeWeight n) := by
    simp_rw [criticalUnrootedTreeWeight_pointing]
    exact criticalRootedTreeWeight_summable
  have h := hs.tsum_eq_zero_add
  rw [criticalUnrootedTreeWeight_firstMoment] at h
  simp only [Nat.cast_zero,zero_mul,zero_add] at h
  simp_rw [weightedForestRemainderRate,forestSmallTreeRate,mul_left_comm]
  rw [tsum_mul_left,←h,mul_one]

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderPMF_zero_outside (n s : ℕ) (h : n<s) (y : ℝ) (hy : 0<y) :
    (weightedForestRemainderPMF n y hy s).toReal=0 := by
  rw [weightedForestRemainderPMF,weightedForestFiberPMF_real]
  letI : IsEmpty {A : UnrootedLabelledForest (Fin n) // forestRemainderSize n A=s} := ⟨fun A => by
    have he := A.property
    unfold forestRemainderSize at he
    omega⟩
  rw [weightedForestFiberWeight]
  simp

/-- Math Workspace anchor: h-1e76f06214ac3ef3 -/
theorem weightedForestRemainderMean_eq_tsum (n : ℕ) (y : ℝ) (hy : 0<y) :
    weightedForestRemainderMean n y hy=∑' s : ℕ,(s:ℝ)*(weightedForestRemainderPMF n y hy s).toReal := by
  symm
  apply tsum_eq_sum
  intro s hs
  have h : n<s := by simp only [mem_range,not_lt] at hs; omega
  rw [weightedForestRemainderPMF_zero_outside n s h y hy,mul_zero]

end
end MathLibrary.AnalyticCombinatorics
