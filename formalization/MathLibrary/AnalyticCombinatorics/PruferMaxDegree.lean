import MathLibrary.AnalyticCombinatorics.PruferRareThreshold
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter Asymptotics
open scoped Classical Topology
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem wordThreshold_union_bound (m n k : ℕ) (hn : 0<n) (i : Fin n) :
    finiteUniformMean (fun f : Fin m→Fin n => if k≤hits f i then 1 else 0) ≤
      (m.choose k:ℚ)*(1/(n:ℚ))^k := by
  let A := (univ : Finset (Fin m)).powersetCard k
  let F (S : Finset (Fin m)) (f : Fin m→Fin n) : ℚ := if ∀ j : S,f j.val=i then 1 else 0
  have h (f : Fin m→Fin n) : (if k≤hits f i then (1:ℚ) else 0)≤∑ S∈A,F S f := by
    by_cases hk : k≤hits f i
    · rw [if_pos hk]
      obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hk
      have hSA : S∈A := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
      have hf : ∀ j : S,f j.val=i := fun j => (mem_filter.mp (hS j.property)).2
      have hF : F S f=1 := by
        change (if ∀ j : S,f j.val=i then (1:ℚ) else 0)=1
        rw [if_pos hf]
      rw [←hF]
      exact single_le_sum (f:=fun U => F U f) (fun U _ => by change 0≤F U f; unfold F; split <;> norm_num) hSA
    · rw [if_neg hk]
      exact sum_nonneg (fun U _ => by unfold F; split <;> norm_num)
  refine (finiteUniformMean_mono _ _ h).trans_eq ?_
  rw [finiteUniformMean_sum]
  have hF (S : Finset (Fin m)) (hS : S∈A) : finiteUniformMean (F S)=(1/(n:ℚ))^k := by
    have hc := (mem_powersetCard.mp hS).2
    rw [←hc]
    exact uniformWord_fixed_positions_prob m n hn S (fun _ => i)
  calc
    ∑ S∈A,finiteUniformMean (F S)=∑ _S∈A,(1/(n:ℚ))^k := sum_congr rfl hF
    _ = _ := by simp [A,card_powersetCard,nsmul_eq_mul]

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem thresholdP_union_bound (n k : ℕ) (hn : 2≤n) :
    thresholdP n k≤((n-2).choose k:ℚ)*(1/(n:ℚ))^k := by
  let i : Fin n := ⟨0,by omega⟩
  rw [←thresholdP_actual n hn k i,treeProb_word_hits n hn i i (fun c _ => k≤c)]
  exact wordThreshold_union_bound (n-2) n k (by omega) i

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem thresholdSome_le_mean (n k : ℕ) (hn : 2≤n) :
    thresholdSome n k≤thresholdMean n k := by
  unfold thresholdSome thresholdMean
  rw [←uniformTreeExpect_indicator,←thresholdCount_mean n k hn]
  change finiteUniformMean (fun T : LabelledTree (Fin n) => if ∃ i : Fin n,k≤T.val.degree i-1 then 1 else 0)≤
    finiteUniformMean (fun T => (thresholdCount n k T:ℚ))
  apply finiteUniformMean_mono
  intro T
  split
  · obtain ⟨i,hi⟩ := ‹∃ i : Fin n,k≤T.val.degree i-1›
    have h : 0<thresholdCount n k T := by
      unfold thresholdCount
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact_mod_cast (show 1≤thresholdCount n k T by omega)
  · positivity

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem factorial_choose_bound (n k : ℕ) (hn : 2≤n) :
    ((n-2).choose k:ℚ)*(1/(n:ℚ))^k ≤1/(k.factorial:ℚ) := by
  have hn0 : 0<(n:ℚ) := by exact_mod_cast (show 0<n by omega)
  have hk0 : 0<(k.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos k
  have h := (Nat.descFactorial_le_pow (n-2) k).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) _)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : (k.factorial:ℚ)*((n-2).choose k:ℚ)≤(n:ℚ)^k := by exact_mod_cast h
  rw [div_pow,one_pow,mul_one_div]
  apply (div_le_div_iff₀ (pow_pos hn0 _) hk0).mpr
  linarith

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxThreshold_union_bound (n k : ℕ) (hn : 2≤n) :
    thresholdSome n k≤(n:ℚ)/(k.factorial:ℚ) := by
  refine (thresholdSome_le_mean n k hn).trans ?_
  unfold thresholdMean
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
    ((thresholdP_union_bound n k hn).trans (factorial_choose_bound n k hn)) (Nat.cast_nonneg n : 0≤(n:ℚ))

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
def maxPruferCount (n : ℕ) (T : LabelledTree (Fin n)) : ℕ :=
  univ.sup (fun i : Fin n => T.val.degree i-1)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
def actualMaxDegree (n : ℕ) (T : LabelledTree (Fin n)) : ℕ :=
  univ.sup (fun i : Fin n => T.val.degree i)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxPruferCount_threshold (n k : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) :
    k≤maxPruferCount n T ↔ ∃ i : Fin n,k≤T.val.degree i-1 := by
  constructor
  · intro h
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ hne (fun i : Fin n => T.val.degree i-1)
    exact ⟨i,h.trans_eq hi⟩
  · rintro ⟨i,hi⟩
    exact hi.trans (Finset.le_sup (f:=fun i : Fin n => T.val.degree i-1) (Finset.mem_univ _))

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem actualMaxDegree_eq (n : ℕ) (hn : 2≤n) (T : LabelledTree (Fin n)) :
    actualMaxDegree n T=maxPruferCount n T+1 := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have hd (i : Fin n) : T.val.degree i=T.val.degree i-1+1 := by
    have h := prufer_actualDegree_pos n hn T i
    omega
  apply le_antisymm
  · unfold actualMaxDegree
    apply Finset.sup_le
    intro i hi
    have h : T.val.degree i-1≤maxPruferCount n T := Finset.le_sup (f:=fun i : Fin n => T.val.degree i-1) hi
    have hdi := hd i
    omega
  · obtain ⟨i,hi,h⟩ := exists_mem_eq_sup univ hne (fun i : Fin n => T.val.degree i-1)
    have hd' : T.val.degree i≤actualMaxDegree n T := Finset.le_sup (f:=fun i : Fin n => T.val.degree i) hi
    change maxPruferCount n T=T.val.degree i-1 at h
    have hdi := hd i
    omega

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxThreshold_probability (n k : ℕ) (hn : 2≤n) :
    uniformTreeProb n (fun T => k≤maxPruferCount n T)=thresholdSome n k := by
  unfold thresholdSome
  congr 1
  funext T
  exact propext (maxPruferCount_threshold n k hn T)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxBelowThreshold_probability (n k : ℕ) (hn : 2≤n) :
    uniformTreeProb n (fun T => maxPruferCount n T<k)=thresholdNone n k := by
  have he : (fun T : LabelledTree (Fin n) => maxPruferCount n T<k)=
      fun T => ¬(∃ i : Fin n,k≤T.val.degree i-1) := by
    funext T
    apply propext
    rw [←maxPruferCount_threshold n k hn]
    omega
  rw [he,uniformTreeProb_compl n hn]
  change 1-thresholdSome n k=thresholdNone n k
  rw [thresholdSome_compl n k hn]
  ring

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxThreshold_empty (n k : ℕ) (hn : 2≤n) (hk : n-2<k) :
    uniformTreeProb n (fun T => k≤maxPruferCount n T)=0 := by
  haveI : IsEmpty {T : LabelledTree (Fin n) // k≤maxPruferCount n T} := ⟨fun T => by
    obtain ⟨i,hi⟩ := (maxPruferCount_threshold n k hn T.val).mp T.property
    have h := hits_le (pruferBijection n hn T.val) i
    rw [Fintype.card_fin] at h
    rw [show hits (pruferBijection n hn T.val) i=T.val.val.degree i-1 from pruferBijection_occurrences n hn T.val i] at h
    omega⟩
  unfold uniformTreeProb
  simp


/- The actual scale and the upper/lower rounded thresholds from the textbook. -/
/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
def maxDegreeScale (n : ℕ) : ℝ := Real.log (n:ℝ)/Real.log (Real.log (n:ℝ))

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
def maxRoundedThreshold (c : ℝ) (upper : Bool) (n : ℕ) : ℕ :=
  if upper then ⌈c*maxDegreeScale n⌉₊ else ⌊c*maxDegreeScale n⌋₊

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem logNat_atTop : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem logLogNat_atTop : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp logNat_atTop

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem log_div_self_limit : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxDegreeScale_atTop : Tendsto maxDegreeScale atTop atTop := by
  have h := log_div_self_limit.comp logNat_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0<Real.log (Real.log (n:ℝ))/Real.log (n:ℝ) := by
    filter_upwards [logNat_atTop.eventually_gt_atTop 1] with n hn
    exact div_pos (Real.log_pos hn) (by linarith)
  have hw : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))/Real.log (n:ℝ)) atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,hpos⟩
  exact hw.inv_tendsto_nhdsGT_zero.congr (fun n => by
    change (Real.log (Real.log (n:ℝ))/Real.log (n:ℝ))⁻¹=maxDegreeScale n
    rw [inv_div]
    rfl)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxDegreeScale_div_log_limit :
    Tendsto (fun n => maxDegreeScale n/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp logLogNat_atTop
  refine h.congr' ?_
  filter_upwards [logNat_atTop.eventually_gt_atTop 1] with n hn
  have hL : Real.log (n:ℝ)≠0 := by linarith
  have hℓ : Real.log (Real.log (n:ℝ))≠0 := (Real.log_pos hn).ne'
  change (Real.log (Real.log (n:ℝ)))⁻¹=maxDegreeScale n/Real.log (n:ℝ)
  unfold maxDegreeScale
  field_simp

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_bounds (c : ℝ) (hc : 0<c) (upper : Bool) (n : ℕ)
    (hb : 0<maxDegreeScale n) :
    c*maxDegreeScale n-1≤(maxRoundedThreshold c upper n:ℝ) ∧
      (maxRoundedThreshold c upper n:ℝ)≤c*maxDegreeScale n+1 := by
  have hcb : 0≤c*maxDegreeScale n := mul_nonneg hc.le hb.le
  cases upper
  · simp only [maxRoundedThreshold,Bool.false_eq_true,if_false]
    have h1 := Nat.floor_le hcb
    have h2 := Nat.lt_floor_add_one (c*maxDegreeScale n)
    constructor <;> linarith
  · simp only [maxRoundedThreshold,if_true]
    have h1 := Nat.le_ceil (c*maxDegreeScale n)
    have h2 := Nat.ceil_lt_add_one hcb
    constructor <;> linarith

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_ratio (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => (maxRoundedThreshold c upper n:ℝ)/maxDegreeScale n) atTop (𝓝 c) := by
  have hi := tendsto_inv_atTop_zero.comp maxDegreeScale_atTop
  have hl := hi.const_sub c
  have hu := hi.const_add c
  simp only [sub_zero,add_zero] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [maxDegreeScale_atTop.eventually_gt_atTop 0] with n hn
    have h := (maxRoundedThreshold_bounds c hc upper n hn).1
    change c-(maxDegreeScale n)⁻¹≤(maxRoundedThreshold c upper n:ℝ)/maxDegreeScale n
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul,inv_mul_cancel₀ hn.ne']
    exact h
  · filter_upwards [maxDegreeScale_atTop.eventually_gt_atTop 0] with n hn
    have h := (maxRoundedThreshold_bounds c hc upper n hn).2
    change (maxRoundedThreshold c upper n:ℝ)/maxDegreeScale n≤c+(maxDegreeScale n)⁻¹
    apply (div_le_iff₀ hn).mpr
    rw [add_mul,inv_mul_cancel₀ hn.ne']
    exact h

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_real_atTop (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => (maxRoundedThreshold c upper n:ℝ)) atTop atTop := by
  have h := maxDegreeScale_atTop.atTop_mul_pos hc (maxRoundedThreshold_ratio c hc upper)
  refine h.congr' ?_
  filter_upwards [maxDegreeScale_atTop.eventually_gt_atTop 0] with n hn
  change maxDegreeScale n*((maxRoundedThreshold c upper n:ℝ)/maxDegreeScale n)=_
  field_simp

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_div_log_limit (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => (maxRoundedThreshold c upper n:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have h := (maxRoundedThreshold_ratio c hc upper).mul maxDegreeScale_div_log_limit
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [maxDegreeScale_atTop.eventually_gt_atTop 0] with n hn
  field_simp

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_div_limit (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => (maxRoundedThreshold c upper n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have h := (maxRoundedThreshold_div_log_limit c hc upper).mul logNat_div_nat_limit
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [logNat_atTop.eventually_gt_atTop 0] with n hn
  field_simp

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_sq_div_limit (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => (maxRoundedThreshold c upper n:ℝ)^2/(n:ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)^2/(n:ℝ)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((maxRoundedThreshold_div_log_limit c hc upper).pow 2).mul hl
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [logNat_atTop.eventually_gt_atTop 0] with n hn
  field_simp

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_eventually_valid (c : ℝ) (hc : 0<c) (upper : Bool) :
    ∀ᶠ n in atTop,maxRoundedThreshold c upper n≤n-2 := by
  filter_upwards [(maxRoundedThreshold_div_limit c hc upper).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    eventually_ge_atTop (4:ℕ)] with n hk hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h2 : (maxRoundedThreshold c upper n:ℝ)/(n:ℝ)<1/2 := hk
  have h3 := (div_lt_iff₀ hn0).mp h2
  have hcast : ((2*maxRoundedThreshold c upper n:ℕ):ℝ)<(n:ℝ) := by push_cast; linarith
  have hnat : 2*maxRoundedThreshold c upper n<n := by exact_mod_cast hcast
  omega

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_log_ratio (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => Real.log (maxRoundedThreshold c upper n:ℝ)/Real.log (Real.log (n:ℝ))) atTop (𝓝 1) := by
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp (maxRoundedThreshold_ratio c hc upper)
  have h1 := hlog.div_atTop logLogNat_atTop
  have h2 := log_div_self_limit.comp logLogNat_atTop
  have h := (h2.const_sub 1).add h1
  simp only [sub_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [logNat_atTop.eventually_gt_atTop 1,logLogNat_atTop.eventually_gt_atTop 1,
    (maxRoundedThreshold_real_atTop c hc upper).eventually_gt_atTop 0,
    maxDegreeScale_atTop.eventually_gt_atTop 0] with n hL hℓ hk hb
  let L := Real.log (n:ℝ)
  let ℓ := Real.log L
  let b := maxDegreeScale n
  let k := (maxRoundedThreshold c upper n:ℝ)
  have hL0 : L≠0 := by dsimp [L]; linarith
  have hℓ0 : ℓ≠0 := by dsimp [ℓ,L]; linarith
  have hk0 : k≠0 := hk.ne'
  have hb0 : b≠0 := hb.ne'
  change 1-Real.log ℓ/ℓ+Real.log (k/b)/ℓ=Real.log k/ℓ
  have hblog : Real.log b=ℓ-Real.log ℓ := by
    dsimp [b,maxDegreeScale,ℓ,L]
    exact Real.log_div hL0 hℓ0
  rw [Real.log_div hk0 hb0,hblog]
  field_simp
  ring

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_klogk_ratio (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => (maxRoundedThreshold c upper n:ℝ)*Real.log (maxRoundedThreshold c upper n:ℝ)/Real.log (n:ℝ))
      atTop (𝓝 c) := by
  have h := (maxRoundedThreshold_ratio c hc upper).mul (maxRoundedThreshold_log_ratio c hc upper)
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [logNat_atTop.eventually_gt_atTop 1,logLogNat_atTop.eventually_gt_atTop 1] with n hn hℓ
  have hL0 : Real.log (n:ℝ)≠0 := by linarith
  have hℓ0 : Real.log (Real.log (n:ℝ))≠0 := by linarith
  change (maxRoundedThreshold c upper n:ℝ)/maxDegreeScale n*
    (Real.log (maxRoundedThreshold c upper n:ℝ)/Real.log (Real.log (n:ℝ)))=_
  unfold maxDegreeScale
  field_simp


/- Exact logarithmic Stirling information, including the half-log term.
This is taken from Mathlib's proved Stirling equivalent, rather than introduced
as an external asymptotic axiom. -/
/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
def logStirlingError (n : ℕ) : ℝ :=
  Real.log (n.factorial:ℝ)-
    ((n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+(Real.log (n:ℝ)+Real.log (2*Real.pi))/2)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem logStirlingError_limit : Tendsto logStirlingError atTop (𝓝 0) := by
  let S := fun n : ℕ => Real.sqrt (2*(n:ℝ)*Real.pi)*((n:ℝ)/Real.exp 1)^n
  have hS : ∀ᶠ n in atTop,S n≠0 :=
    (eventually_ge_atTop (1:ℕ)).mono (fun n hn => by
      have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      dsimp [S]
      positivity)
  have h := (isEquivalent_iff_tendsto_one hS).mp Stirling.factorial_isEquivalent_stirling
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h
  simp only [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hN : (n.factorial:ℝ)≠0 := by positivity
  have hs : S n≠0 := by dsimp [S]; positivity
  change Real.log ((n.factorial:ℝ)/S n)=logStirlingError n
  rw [Real.log_div hN hs]
  dsimp [S,logStirlingError]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_pow,Real.log_div hn0.ne' (Real.exp_pos _).ne',Real.log_exp,
    show 2*(n:ℝ)*Real.pi=(n:ℝ)*(2*Real.pi) by ring,
    Real.log_mul hn0.ne' (by positivity)]
  ring

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem logStirling_original_error_bound :
    ∀ᶠ n : ℕ in atTop, |Real.log (n.factorial:ℝ)-((n:ℝ)*Real.log (n:ℝ)-(n:ℝ))| ≤
      1+(Real.log (n:ℝ)+|Real.log (2*Real.pi)|)/2 := by
  have hh := (continuous_abs.tendsto (0:ℝ)).comp logStirlingError_limit
  simp only [abs_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
  have h0 : |logStirlingError n|<1 := hn
  have he : Real.log (n.factorial:ℝ)-((n:ℝ)*Real.log (n:ℝ)-(n:ℝ)) =
      logStirlingError n+(Real.log (n:ℝ)+Real.log (2*Real.pi))/2 := by unfold logStirlingError; ring
  rw [he]
  calc
    _ ≤ |logStirlingError n|+|(Real.log (n:ℝ)+Real.log (2*Real.pi))/2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
      have ht := abs_add_le (Real.log (n:ℝ)) (Real.log (2*Real.pi))
      rw [abs_of_nonneg (Real.log_natCast_nonneg n)] at ht
      linarith

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_atTop (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (maxRoundedThreshold c upper) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [(maxRoundedThreshold_real_atTop c hc upper).eventually_ge_atTop (N:ℝ)] with n hn
  exact_mod_cast hn

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_log_div_log_limit (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => Real.log (maxRoundedThreshold c upper n:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have h := (maxRoundedThreshold_log_ratio c hc upper).mul (log_div_self_limit.comp logNat_atTop)
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [logLogNat_atTop.eventually_gt_atTop 0] with n hℓ
  change Real.log (maxRoundedThreshold c upper n:ℝ)/Real.log (Real.log (n:ℝ))*
    (Real.log (Real.log (n:ℝ))/Real.log (n:ℝ))=_
  field_simp

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_logFactorial_ratio (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => Real.log ((maxRoundedThreshold c upper n).factorial:ℝ)/Real.log (n:ℝ)) atTop (𝓝 c) := by
  have he := logStirlingError_limit.comp (maxRoundedThreshold_atTop c hc upper)
  have hE := he.div_atTop logNat_atTop
  have hlog := maxRoundedThreshold_log_div_log_limit c hc upper
  have hconst : Tendsto (fun n : ℕ => Real.log (2*Real.pi)/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logNat_atTop
  have h := (((maxRoundedThreshold_klogk_ratio c hc upper).sub
    (maxRoundedThreshold_div_log_limit c hc upper)).add
    ((hlog.add hconst).div_const 2)).add hE
  simp only [sub_zero,add_zero,zero_div] at h
  refine h.congr (fun n => ?_)
  dsimp [Function.comp_def,logStirlingError]
  ring

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem factorialRatio_zero_of_log (k : ℕ→ℕ) (L : ℝ) (hL : 1<L)
    (h : Tendsto (fun n => Real.log ((k n).factorial:ℝ)/Real.log (n:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)/((k n).factorial:ℝ)) atTop (𝓝 0) := by
  let r : ℝ := (L-1)/2
  have hr : 0<r := by dsimp [r]; linarith
  have hsmall : Tendsto (fun n : ℕ => Real.exp (-(Real.log (n:ℝ)*r))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (logNat_atTop.atTop_mul_const hr))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [h.eventually (lt_mem_nhds (show 1+r<L by dsimp [r]; linarith)),
    eventually_ge_atTop (2:ℕ)] with n hn hn2
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hlf : 0<((k n).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hln : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hh : 1+r<Real.log ((k n).factorial:ℝ)/Real.log (n:ℝ) := hn
  have hb := (lt_div_iff₀ hln).mp hh
  have he : Real.exp (Real.log ((n:ℝ)/((k n).factorial:ℝ)))=(n:ℝ)/((k n).factorial:ℝ) :=
    Real.exp_log (div_pos hn0 hlf)
  rw [←he,Real.exp_le_exp,Real.log_div hn0.ne' hlf.ne']
  linarith

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxUpperThreshold_limit (c : ℝ) (hc : 1<c) :
    Tendsto (fun n => (uniformTreeProb n (fun T => maxRoundedThreshold c true n≤maxPruferCount n T):ℝ))
      atTop (𝓝 0) := by
  have hratio := factorialRatio_zero_of_log (maxRoundedThreshold c true) c hc
    (maxRoundedThreshold_logFactorial_ratio c (by linarith) true)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
    (Eventually.of_forall (fun n => by exact_mod_cast uniformTreeProb_nonneg n _)) ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [maxThreshold_probability n _ hn]
  have h := (Rat.cast_le (K:=ℝ)).mpr (maxThreshold_union_bound n (maxRoundedThreshold c true n) hn)
  push_cast at h
  exact h

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxLowerThreshold_limit (c : ℝ) (hc : 0<c) (hc1 : c<1) :
    Tendsto (fun n => (uniformTreeProb n (fun T => maxPruferCount n T<maxRoundedThreshold c false n):ℝ))
      atTop (𝓝 0) := by
  have hp := rarePoint_limit_general (maxRoundedThreshold c false)
    (maxRoundedThreshold_eventually_valid c hc false)
    (maxRoundedThreshold_div_limit c hc false) (maxRoundedThreshold_sq_div_limit c hc false)
  have hf := factorialRatio_atTop_of_log (maxRoundedThreshold c false) c hc1
    (maxRoundedThreshold_logFactorial_ratio c hc false)
  have hmean := thresholdMean_atTop_general (maxRoundedThreshold c false) hp hf
  have h := thresholdNone_limit_general _ hmean
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [maxBelowThreshold_probability n _ hn]

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem log_one_sub_abs_bound {x : ℝ} (hx : 0≤x) (hx2 : x≤1/2) :
    |Real.log (1-x)|≤2*x := by
  have hpos : 0<1-x := by linarith
  have hlog : Real.log (1-x)≤0 := Real.log_nonpos hpos.le (by linarith)
  rw [abs_of_nonpos hlog]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  refine h.trans ?_
  have he : (1-x)⁻¹-1=x/(1-x) := by field_simp; ring
  rw [he]
  apply (div_le_iff₀ hpos).mpr
  nlinarith [mul_nonneg hx (show 0≤1-2*x by linarith)]

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem fallingProduct_log_original_bound (n k : ℕ) (hn : 2≤n)
    (hsmall : (k:ℝ)+2≤(n:ℝ)/2) :
    |Real.log (∏ j∈range k,(1-(2+(j:ℝ))/(n:ℝ)))| ≤
      4*((k:ℝ)^2+(k:ℝ))/(n:ℝ) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h (j : ℕ) (hj : j∈range k) : 0≤(2+(j:ℝ))/(n:ℝ) ∧
      (2+(j:ℝ))/(n:ℝ)≤1/2 := by
    have hJ : (j:ℝ)≤k := by exact_mod_cast (mem_range.mp hj).le
    exact ⟨by positivity,(div_le_iff₀ hn0).mpr (by linarith)⟩
  rw [Real.log_prod (fun j hj => by have := (h j hj).2; linarith)]
  calc
    _ ≤ ∑ j∈range k,|Real.log (1-(2+(j:ℝ))/(n:ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈range k,2*((2+(j:ℝ))/(n:ℝ)) :=
      sum_le_sum (fun j hj => log_one_sub_abs_bound (h j hj).1 (h j hj).2)
    _ ≤ ∑ _j∈range k,2*((2+(k:ℝ))/(n:ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hJ : (j:ℝ)≤k := by exact_mod_cast (mem_range.mp hj).le
      linarith [div_le_div_of_nonneg_right (show 2+(j:ℝ)≤2+(k:ℝ) by linarith) hn0.le]
    _ = (k:ℝ)*(2*((2+(k:ℝ))/(n:ℝ))) := by simp
    _ ≤ _ := by
      apply (le_div_iff₀ hn0).mpr
      field_simp
      nlinarith [sq_nonneg (k:ℝ)]

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_div_sqrt_limit (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n : ℕ => (maxRoundedThreshold c upper n:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (maxRoundedThreshold_sq_div_limit c hc upper)
  simp only [Real.sqrt_zero] at h
  refine h.congr (fun n => ?_)
  change Real.sqrt ((maxRoundedThreshold c upper n:ℝ)^2/(n:ℝ))=_
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _ : 0≤(maxRoundedThreshold c upper n:ℝ))]

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_log_product_bound (c : ℝ) (hc : 0<c) (upper : Bool) :
    ∀ᶠ n in atTop, |Real.log (∏ j∈range (maxRoundedThreshold c upper n),(1-(2+(j:ℝ))/(n:ℝ)))| ≤
      4*((maxRoundedThreshold c upper n:ℝ)^2+(maxRoundedThreshold c upper n:ℝ))/(n:ℝ) := by
  filter_upwards [(maxRoundedThreshold_div_limit c hc upper).eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    eventually_ge_atTop (8:ℕ)] with n hk hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn8 : (8:ℝ)≤n := by exact_mod_cast hn
  have h2 : (maxRoundedThreshold c upper n:ℝ)/(n:ℝ)<1/4 := hk
  have h3 := (div_lt_iff₀ hn0).mp h2
  exact fallingProduct_log_original_bound n _ (by omega) (by linarith)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_log_product_limit (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => Real.log (∏ j∈range (maxRoundedThreshold c upper n),(1-(2+(j:ℝ))/(n:ℝ))))
      atTop (𝓝 0) := by
  have h := ((maxRoundedThreshold_sq_div_limit c hc upper).add
    (maxRoundedThreshold_div_limit c hc upper)).const_mul (4:ℝ)
  simp only [add_zero,mul_zero] at h
  have h' : Tendsto (fun n => 4*((maxRoundedThreshold c upper n:ℝ)^2+(maxRoundedThreshold c upper n:ℝ))/(n:ℝ))
      atTop (𝓝 0) := h.congr (fun n => by ring)
  have hlim : Tendsto (fun n => |Real.log (∏ j∈range (maxRoundedThreshold c upper n),(1-(2+(j:ℝ))/(n:ℝ)))|)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (Eventually.of_forall (fun _ => abs_nonneg _)) (maxRoundedThreshold_log_product_bound c hc upper)
  have hnorm : Tendsto (fun n => ‖Real.log (∏ j∈range (maxRoundedThreshold c upper n),(1-(2+(j:ℝ))/(n:ℝ)))‖)
      atTop (𝓝 0) := by simpa [Real.norm_eq_abs] using hlim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxRoundedThreshold_point_limit (c : ℝ) (hc : 0<c) (upper : Bool) :
    Tendsto (fun n => (pointP n (maxRoundedThreshold c upper n):ℝ)*
      ((maxRoundedThreshold c upper n).factorial:ℝ)) atTop (𝓝 (Real.exp (-1))) :=
  rarePoint_limit_general _ (maxRoundedThreshold_eventually_valid c hc upper)
    (maxRoundedThreshold_div_limit c hc upper) (maxRoundedThreshold_sq_div_limit c hc upper)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxThreshold_union_bound_full (n k : ℕ) (hn : 2≤n) :
    uniformTreeProb n (fun T => k≤maxPruferCount n T) ≤
      (n:ℚ)*((n-2).choose k:ℚ)*(1/(n:ℚ))^k ∧
    (n:ℚ)*((n-2).choose k:ℚ)*(1/(n:ℚ))^k≤(n:ℚ)/(k.factorial:ℚ) := by
  rw [maxThreshold_probability n k hn]
  constructor
  · refine (thresholdSome_le_mean n k hn).trans ?_
    unfold thresholdMean
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (thresholdP_union_bound n k hn) (Nat.cast_nonneg _)
  · rw [mul_assoc]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (factorial_choose_bound n k hn) (Nat.cast_nonneg n : 0≤(n:ℚ))

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem uniformTreeProb_union_bound (n : ℕ) (P Q : LabelledTree (Fin n)→Prop) :
    uniformTreeProb n (fun T => P T ∨ Q T)≤uniformTreeProb n P+uniformTreeProb n Q := by
  rw [←uniformTreeExpect_indicator,←uniformTreeExpect_indicator,←uniformTreeExpect_indicator]
  change finiteUniformMean (fun T : LabelledTree (Fin n) => if P T ∨ Q T then 1 else 0)≤
    finiteUniformMean (fun T => if P T then 1 else 0)+finiteUniformMean (fun T => if Q T then 1 else 0)
  rw [←finiteUniformMean_add]
  apply finiteUniformMean_mono
  intro T
  by_cases hp : P T <;> by_cases hq : Q T <;> simp [hp,hq]

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
def maxDegreeDeviation (n : ℕ) (eps : ℝ) : ℝ :=
  (uniformTreeProb n (fun T => eps≤|(actualMaxDegree n T:ℝ)/maxDegreeScale n-1|):ℝ)

/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem maxDegreeDeviation_event_bound (n : ℕ) (hn : 2≤n)
    {eps δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) (hδε : δ<eps)
    (hb : 0<maxDegreeScale n) (hbig : 1/(eps-δ)<maxDegreeScale n) :
    maxDegreeDeviation n eps ≤
    (uniformTreeProb n (fun T => maxRoundedThreshold (1+δ) true n≤maxPruferCount n T):ℝ)+
    (uniformTreeProb n (fun T => maxPruferCount n T<maxRoundedThreshold (1-δ) false n):ℝ) := by
  let b := maxDegreeScale n
  let P := fun T : LabelledTree (Fin n) => maxRoundedThreshold (1+δ) true n≤maxPruferCount n T
  let Q := fun T : LabelledTree (Fin n) => maxPruferCount n T<maxRoundedThreshold (1-δ) false n
  have hsub (T : LabelledTree (Fin n)) (h : eps≤|(actualMaxDegree n T:ℝ)/b-1|) : P T ∨ Q T := by
    by_contra! hnot
    obtain ⟨hP,hQ⟩ := hnot
    have hu : maxPruferCount n T<maxRoundedThreshold (1+δ) true n := by exact Nat.lt_of_not_ge hP
    have hl : maxRoundedThreshold (1-δ) false n≤maxPruferCount n T := Nat.le_of_not_gt hQ
    have hu' : (actualMaxDegree n T:ℝ)≤(maxRoundedThreshold (1+δ) true n:ℝ) := by
      rw [actualMaxDegree_eq n hn T]
      exact_mod_cast (show maxPruferCount n T+1≤maxRoundedThreshold (1+δ) true n by omega)
    have hl' : (maxRoundedThreshold (1-δ) false n:ℝ)+1≤(actualMaxDegree n T:ℝ) := by
      rw [actualMaxDegree_eq n hn T,Nat.cast_add,Nat.cast_one]
      have hlR : (maxRoundedThreshold (1-δ) false n:ℝ)≤(maxPruferCount n T:ℝ) := by exact_mod_cast hl
      linarith
    have hceil : (maxRoundedThreshold (1+δ) true n:ℝ)<(1+δ)*b+1 := by
      unfold maxRoundedThreshold
      simpa using Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0≤1+δ) hb.le)
    have hfloor : (1-δ)*b<(maxRoundedThreshold (1-δ) false n:ℝ)+1 := by
      unfold maxRoundedThreshold
      simpa using Nat.lt_floor_add_one ((1-δ)*b)
    have hb1 : 1<(eps-δ)*b := by
      have hh := (div_lt_iff₀ (by linarith : 0<eps-δ)).mp hbig
      simpa [mul_comm] using hh
    have hupper : (actualMaxDegree n T:ℝ)/b-1<eps := by
      have hu'' := hu'.trans_lt hceil
      have hU : (actualMaxDegree n T:ℝ)<(1+eps)*b := by nlinarith only [hu'',hb1]
      have h := (div_lt_iff₀ hb).mpr hU
      linarith
    have hlower : -eps<(actualMaxDegree n T:ℝ)/b-1 := by
      have hl'' := hfloor.trans_le hl'
      have hh := (lt_div_iff₀ hb).mpr hl''
      linarith
    exact (not_lt_of_ge h) (abs_lt.mpr ⟨hlower,hupper⟩)
  have h₁ := uniformTreeProb_mono n (fun T => eps≤|(actualMaxDegree n T:ℝ)/b-1|) (fun T => P T∨Q T) hsub
  have h₂ := uniformTreeProb_union_bound n P Q
  unfold maxDegreeDeviation
  change (uniformTreeProb n (fun T => eps≤|(actualMaxDegree n T:ℝ)/b-1|):ℝ)≤
    (uniformTreeProb n P:ℝ)+(uniformTreeProb n Q:ℝ)
  have hh := (Rat.cast_le (K:=ℝ)).mpr (h₁.trans h₂)
  push_cast at hh
  exact hh

/- Original convergence in probability of the actual maximum graph degree. -/
/-- Math Workspace anchor: h-9b581c4c3bdf22ec -/
theorem actualMaxDegree_scale_probability (eps : ℝ) (heps : 0<eps) :
    Tendsto (fun n => maxDegreeDeviation n eps) atTop (𝓝 0) := by
  let δ : ℝ := min (eps/2) (1/2)
  have hδ : 0<δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ<eps := (min_le_left _ _).trans_lt (by linarith)
  have hupper := maxUpperThreshold_limit (1+δ) (by linarith)
  have hlower := maxLowerThreshold_limit (1-δ) (by linarith) (by linarith)
  have h := hupper.add hlower
  simp only [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall (fun n => by unfold maxDegreeDeviation; exact_mod_cast uniformTreeProb_nonneg n _)
  · filter_upwards [eventually_ge_atTop (2:ℕ),maxDegreeScale_atTop.eventually_gt_atTop 0,
      maxDegreeScale_atTop.eventually_gt_atTop (1/(eps-δ))] with n hn hb hbig
    exact maxDegreeDeviation_event_bound n hn hδ hδ1 hδε hb hbig

end
end MathLibrary.AnalyticCombinatorics
