import MathLibrary.FunctionalAnalysis.CompactWeakConvergence
import MathLibrary.FunctionalAnalysis.L1WeakSubsequences
import MathLibrary.FunctionalAnalysis.C0WeakNormCounterexample
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal BigOperators
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₁" => lp (fun _ : ℕ => 𝕜) 1

/-- A fixed bounded scalar coefficient sequence defines a genuine l1 dual readout. -/
theorem l1BoundedProduct_summable (a : ℕ → 𝕜) (ha : ∀ j, ‖a j‖ ≤ 1) (u : ℓ₁) :
    Summable (fun j => ‖a j*u j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (l1Sequences_summable_norm u)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha j)

def l1BoundedReadout (a : ℕ → 𝕜) (ha : ∀ j, ‖a j‖ ≤ 1) : ℓ₁ →L[𝕜] 𝕜 :=
  ({ toFun := fun u => ∑' j : ℕ, a j*u j
     map_add' := by
       intro u v
       change (∑' j : ℕ, a j*(u j+v j)) = (∑' j : ℕ, a j*u j)+(∑' j : ℕ, a j*v j)
       simp only [mul_add]
       exact (l1BoundedProduct_summable a ha u).of_norm.tsum_add
         (l1BoundedProduct_summable a ha v).of_norm
     map_smul' := by
       intro c u
       change (∑' j : ℕ, a j*(c*u j)) = c*(∑' j : ℕ, a j*u j)
       have he (j : ℕ) : a j*(c*u j)=c*(a j*u j) := by ring
       simp only [he,tsum_mul_left] } : ℓ₁ →ₗ[𝕜] 𝕜).mkContinuous 1 (fun u => by
    change ‖∑' j : ℕ,a j*u j‖ ≤ 1*‖u‖
    rw [one_mul,l1Sequences_complete_norm.2 u]
    exact (norm_tsum_le_tsum_norm (l1BoundedProduct_summable a ha u)).trans
      ((l1BoundedProduct_summable a ha u).tsum_le_tsum (fun j => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha j))
      (l1Sequences_summable_norm u)))

theorem l1BoundedReadout_apply (a : ℕ → 𝕜) (ha : ∀ j, ‖a j‖ ≤ 1) (u : ℓ₁) :
    l1BoundedReadout a ha u = ∑' j : ℕ,a j*u j := rfl

/-- Source gliding-hump estimate: if the fixed phase is norming on
[a,b), the reading differs from norm by at most twice the mass outside it. -/
theorem l1Block_error (a : ℕ → 𝕜) (ha : ∀ j, ‖a j‖ ≤ 1)
    (u : ℓ₁) (lo hi : ℕ) (hlo : lo ≤ hi)
    (hphase : ∀ j, lo ≤ j → j < hi → a j*u j = (‖u j‖ : 𝕜)) :
    ‖l1BoundedReadout a ha u-(‖u‖ : 𝕜)‖ ≤
      2*((∑ j ∈ Finset.range lo,‖u j‖)+(∑' j : ℕ,‖u (j+hi)‖)) := by
  let e : ℕ → 𝕜 := fun j => a j*u j - (‖u j‖ : 𝕜)
  have he (j : ℕ) : ‖e j‖ ≤ 2*‖u j‖ := by
    dsimp [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),two_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg (u j)) (ha j)) le_rfl
  have hs : Summable (fun j => ‖e j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg (e j)) he
      ((l1Sequences_summable_norm u).mul_left 2)
  have hn : (∑' j : ℕ,(‖u j‖ : 𝕜)) = (‖u‖ : 𝕜) := by
    rw [l1Sequences_complete_norm.2 u]
    exact ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).map_tsum (l1Sequences_summable_norm u)).symm
  have hd : (∑' j : ℕ,e j) = l1BoundedReadout a ha u-(‖u‖ : 𝕜) := by
    unfold e
    have hcast : Summable (fun j : ℕ => (‖u j‖ : 𝕜)) :=
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).summable (l1Sequences_summable_norm u)
    rw [(l1BoundedProduct_summable a ha u).of_norm.tsum_sub hcast,hn,l1BoundedReadout_apply]
  rw [← hd]
  apply (norm_tsum_le_tsum_norm hs).trans
  rw [← hs.sum_add_tsum_nat_add hi]
  have hsum : (∑ j ∈ Finset.range hi,‖e j‖) = ∑ j ∈ Finset.range lo,‖e j‖ := by
    symm
    apply Finset.sum_subset (Finset.range_mono hlo)
    intro j hj hnot
    have h1 : lo ≤ j := Nat.le_of_not_gt (fun h => hnot (Finset.mem_range.mpr h))
    simp [e,hphase j h1 (Finset.mem_range.mp hj)]
  rw [hsum,mul_add]
  apply add_le_add
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => he j)
  · rw [← tsum_mul_left]
    exact ((summable_nat_add_iff hi).mpr hs).tsum_le_tsum
      (fun j => he (j+hi)) (((summable_nat_add_iff hi).mpr
        (l1Sequences_summable_norm u)).mul_left 2)

/-- Construct strictly increasing chosen input indices and block endpoints with
the exact finite head, infinite tail, and large-norm conditions in the source. -/
theorem l1Hump_blocks (u : ℕ → ℓ₁) (ε : ℝ) (hε : 0 < ε)
    (hbig : ∃ᶠ n in atTop, ε ≤ ‖u n‖)
    (hcoord : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 0)) :
    ∃ n m : ℕ → ℕ, StrictMono n ∧ StrictMono m ∧ m 0 = 0 ∧
      ∀ k, ε ≤ ‖u (n (k+1))‖ ∧
        (∑ j ∈ Finset.range (m k),‖u (n (k+1)) j‖) < ε/8 ∧
        (∑' j : ℕ,‖u (n (k+1)) (j+m (k+1))‖) < ε/8 := by
  classical
  have hstep (a b : ℕ) : ∃ a' b' : ℕ, a < a' ∧ b < b' ∧ ε ≤ ‖u a'‖ ∧
      (∑ j ∈ Finset.range b,‖u a' j‖) < ε/8 ∧
      (∑' j : ℕ,‖u a' (j+b')‖) < ε/8 := by
    have hh : Tendsto (fun k => ∑ j ∈ Finset.range b,‖u k j‖) atTop (𝓝 0) := by
      simpa using (tendsto_finset_sum (Finset.range b)
        (fun j _ => (hcoord j).norm))
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hh (ε/8) (by positivity)
    obtain ⟨a',ha',haBig⟩ := frequently_atTop.mp hbig (max (a+1) N)
    have hhead : (∑ j ∈ Finset.range b,‖u a' j‖) < ε/8 := by
      have h := hN a' ((le_max_right _ _).trans ha')
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] using h
    have hsum := (l1Sequences_summable_norm (u a')).hasSum.tendsto_sum_nat
    have htail : Tendsto (fun N : ℕ => ∑' j : ℕ,‖u a' (j+N)‖) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ∑' j : ℕ,‖u a' j‖)).sub hsum
      rw [sub_self] at h
      apply h.congr
      intro n
      linarith [(l1Sequences_summable_norm (u a')).sum_add_tsum_nat_add n]
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp htail (ε/8) (by positivity)
    let b' := max (b+1) M
    have ht : (∑' j : ℕ,‖u a' (j+b')‖) < ε/8 := by
      have h := hM b' (le_max_right _ _)
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] using h
    exact ⟨a',b',lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans ha'),
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),haBig,hhead,ht⟩
  choose nextA nextB hA hB hlarge hhead htail using hstep
  let state : ℕ → ℕ × ℕ := Nat.rec (0,0) (fun _ p => (nextA p.1 p.2,nextB p.1 p.2))
  let n := fun k => (state k).1
  let m := fun k => (state k).2
  have hn : StrictMono n := strictMono_nat_of_lt_succ (fun k => hA (n k) (m k))
  have hm : StrictMono m := strictMono_nat_of_lt_succ (fun k => hB (n k) (m k))
  exact ⟨n,m,hn,hm,rfl,fun k => ⟨hlarge (n k) (m k),hhead (n k) (m k),htail (n k) (m k)⟩⟩

/-- The successive blocks exhaust the natural-number coordinates and are
disjoint: every coordinate has precisely one block index. -/
theorem l1Hump_block_index (m : ℕ → ℕ) (hm : StrictMono m) (hm0 : m 0 = 0) (j : ℕ) :
    ∃! k, m k ≤ j ∧ j < m (k+1) := by
  classical
  have h : ∃ k, j < m (k+1) := ⟨j,(Nat.lt_succ_self j).trans_le (hm.id_le _ )⟩
  let k := Nat.find h
  have hhi : j < m (k+1) := Nat.find_spec h
  have hlo : m k ≤ j := by
    by_cases hk : k = 0
    · rw [hk,hm0]; exact Nat.zero_le _
    · have he : k-1+1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
      by_contra hbad
      have hp : j < m (k-1+1) := by rw [he]; exact Nat.lt_of_not_ge hbad
      exact Nat.find_min h (show k-1 < k by omega) hp
  refine ⟨k,⟨hlo,hhi⟩,?_⟩
  intro i hi
  apply le_antisymm
  · by_contra hnot
    have hk' : k+1 ≤ i := by omega
    exact (not_lt_of_ge ((hm.monotone hk').trans hi.1)) hhi
  · by_contra hnot
    have hi' : i+1 ≤ k := by omega
    exact (not_lt_of_ge ((hm.monotone hi').trans hlo)) hi.2

/-- Real and complex actual l1 have the Schur property for weak-null sequences,
by one fixed bounded gliding-hump functional, rather than a changing readout.
Math Workspace anchor: h-f23858facbc033cf ℓ¹上的恒等算子完全连续但不紧 -/
theorem l1_weakNull_normNull (u : ℕ → ℓ₁)
    (hw : Tendsto (fun n => toWeakSpace 𝕜 ℓ₁ (u n)) atTop (𝓝 (toWeakSpace 𝕜 ℓ₁ 0))) :
    Tendsto u atTop (𝓝 0) := by
  classical
  by_contra hn
  rw [Metric.tendsto_atTop] at hn
  push Not at hn
  obtain ⟨ε,hε,hbad⟩ := hn
  have hfreq : ∃ᶠ n in atTop, ε ≤ ‖u n‖ := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,hb⟩ := hbad N
    exact ⟨n,hn,by simpa only [dist_zero_right] using hb⟩
  have hcoord (j : ℕ) : Tendsto (fun n => u n j) atTop (𝓝 0) := by
    have h := (weakSeq_iff_dual (𝕜 := 𝕜) u 0).mp hw (l1CoordinateReadout j)
    simpa only [l1CoordinateReadout_apply,lp.coeFn_zero,Pi.zero_apply] using h
  obtain ⟨n,m,hn,hm,hm0,hblocks⟩ := l1Hump_blocks u ε hε hfreq hcoord
  let ix (j : ℕ) := Classical.choose (l1Hump_block_index m hm hm0 j).exists
  have hix (j : ℕ) : m (ix j) ≤ j ∧ j < m (ix j+1) :=
    Classical.choose_spec (l1Hump_block_index m hm hm0 j).exists
  have hixeq (j k : ℕ) (hlo : m k ≤ j) (hhi : j < m (k+1)) : ix j = k := by
    obtain ⟨i,_,hu⟩ := l1Hump_block_index m hm hm0 j
    exact (hu (ix j) (hix j)).trans (hu k ⟨hlo,hhi⟩).symm
  let a (j : ℕ) := c0NormingPhase (u (n (ix j+1)) j)
  have ha (j : ℕ) : ‖a j‖ ≤ 1 := (c0NormingPhase_norm _).le
  let f := l1BoundedReadout a ha
  have hf := (weakSeq_iff_dual (𝕜 := 𝕜) u 0).mp hw f
  rw [map_zero] at hf
  have hfn : Tendsto (fun k => f (u (n (k+1)))) atTop (𝓝 0) :=
    hf.comp (hn.comp (strictMono_nat_of_lt_succ fun k => Nat.lt_succ_self (k+1))).tendsto_atTop
  have hread (k : ℕ) : ε/2 ≤ ‖f (u (n (k+1)))‖ := by
    obtain ⟨hb,hh,ht⟩ := hblocks k
    have hphase (j : ℕ) (hlo : m k ≤ j) (hhi : j < m (k+1)) :
        a j*u (n (k+1)) j = (‖u (n (k+1)) j‖ : 𝕜) := by
      dsimp [a]
      rw [hixeq j k hlo hhi,c0NormingPhase_mul]
    have herr := l1Block_error a ha (u (n (k+1))) (m k) (m (k+1)) (hm.monotone (Nat.le_succ _)) hphase
    change ‖f (u (n (k+1)))-(‖u (n (k+1))‖ : 𝕜)‖ ≤ _ at herr
    have hh' := norm_sub_le (f (u (n (k+1)))) (f (u (n (k+1)))-(‖u (n (k+1))‖ : 𝕜))
    rw [sub_sub_cancel,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh'
    linarith
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hfn (ε/2) (by positivity)
  have hN' : ‖f (u (n (N+1)))‖ < ε/2 := by
    simpa only [dist_zero_right] using hN N le_rfl
  exact (not_lt_of_ge (hread N)) hN'

/-- The identity of actual l1 is completely continuous but not compact.
Math Workspace anchor: h-f23858facbc033cf ℓ¹上的恒等算子完全连续但不紧 -/
theorem l1_identity_completelyContinuous_not_compact :
    CompletelyContinuousOperator (ContinuousLinearMap.id 𝕜 ℓ₁) ∧
      ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 ℓ₁) := by
  constructor
  · intro u x hw
    have hdiff : Tendsto (fun n => toWeakSpace 𝕜 ℓ₁ (u n-x)) atTop (𝓝 (toWeakSpace 𝕜 ℓ₁ 0)) := by
      apply (weakSeq_iff_dual (𝕜 := 𝕜) _ _).mpr
      intro f
      have ht := ((weakSeq_iff_dual (𝕜 := 𝕜) u x).mp hw f).sub (tendsto_const_nhds (x := f x))
      simpa only [sub_self,map_sub,map_zero] using ht
    have hs := l1_weakNull_normNull _ hdiff
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [norm_zero,ContinuousLinearMap.id_apply] using hs.norm)
  · intro h
    have hb : Bornology.IsBounded (range (l1CoordinateVector (𝕜 := 𝕜))) :=
      (compactOperator_sequence_bounded_iff _).mpr ⟨1,fun n => (l1CoordinateVector_norm n).le⟩
    obtain ⟨y,φ,hφ,hy⟩ := (compactOperator_iff_boundedSequence _).mp h _ hb
    have hw : Tendsto (fun n => toWeakSpace 𝕜 ℓ₁ (l1CoordinateVector (φ n))) atTop
        (𝓝 (toWeakSpace 𝕜 ℓ₁ y)) :=
      (toWeakSpaceCLM 𝕜 ℓ₁).continuous.continuousAt.tendsto.comp hy
    exact (l1CoordinateVector_no_weak_subsequence (𝕜 := 𝕜)).2 φ hφ ⟨y,hw⟩

end MathLibrary.FunctionalAnalysis
