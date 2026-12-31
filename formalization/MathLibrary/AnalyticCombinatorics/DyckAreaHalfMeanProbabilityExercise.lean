import MathLibrary.AnalyticCombinatorics.DyckAreaSharpVariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.LiminfLimsup

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- The actual finite event of Dyck paths whose area is at least half the true mean. Math Workspace anchor: h-e6f632f26f7385d4 -/
def dyckAreaHalfMeanEvent (n:ℕ) : Finset (DyckAreaSized n) :=
  univ.filter (fun p=>(dyckAreaMean n)/2≤(dyckPathArea p.val:ℚ))

/-- Uniform probability of this actual event, not an assumed probability law. Math Workspace anchor: h-e6f632f26f7385d4 -/
def dyckAreaHalfMeanProbability (n:ℕ) : ℚ :=
  ((dyckAreaHalfMeanEvent n).card:ℚ)/(Fintype.card (DyckAreaSized n):ℚ)

/-- Math Workspace anchor: h-e6f632f26f7385d4 -/
theorem dyckAreaHalfMeanProbability_bounds (n:ℕ) :
    0≤dyckAreaHalfMeanProbability n ∧ dyckAreaHalfMeanProbability n≤1 := by
  have hc:(0:ℚ)<Fintype.card (DyckAreaSized n):=by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast dyckAreaCatalan_pos n
  unfold dyckAreaHalfMeanProbability
  refine ⟨by positivity,(div_le_one hc).2 ?_⟩
  exact_mod_cast Finset.card_le_univ (dyckAreaHalfMeanEvent n)

/-- The exact uniform second moment is positive at every positive semilength. Math Workspace anchor: h-e6f632f26f7385d4 -/
theorem dyckAreaSquareMean_pos (n:ℕ) (hn:0<n) :
    0<dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2) := by
  classical
  have hc:(0:ℚ)<Fintype.card (DyckAreaSized n):=by
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast dyckAreaCatalan_pos n
  unfold dyckUniformMean
  apply div_pos ?_ hc
  have hp (p:DyckAreaSized n):(1:ℚ)≤(dyckPathArea p.val:ℚ):=by
    have h:=dyckPathArea_lower p.val
    rw [p.prop] at h
    exact_mod_cast (show 1≤dyckPathArea p.val by omega)
  have hsum : (∑ _p:DyckAreaSized n,(1:ℚ))≤∑ p:DyckAreaSized n,(dyckPathArea p.val:ℚ)^2 := by
    apply Finset.sum_le_sum
    intro p _
    nlinarith [hp p,sq_nonneg ((dyckPathArea p.val:ℚ)-1)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hsum
  exact hc.trans_le hsum

/-- The actual truncated expectation is at least half the true mean.
Multiply by the positive finite sample cardinal so the proof is a genuine finite sum. Math Workspace anchor: h-e6f632f26f7385d4 -/
theorem dyckAreaHalfMean_truncated_sum (n:ℕ) :
    (Fintype.card (DyckAreaSized n):ℚ)*dyckAreaMean n/2≤
      ∑ p∈dyckAreaHalfMeanEvent n,(dyckPathArea p.val:ℚ) := by
  classical
  let E:=dyckAreaHalfMeanEvent n
  let f : DyckAreaSized n→ℚ:=fun p=>(dyckPathArea p.val:ℚ)
  let N : ℚ:=Fintype.card (DyckAreaSized n)
  let m:=dyckAreaMean n
  have hN:0<N:=by
    unfold N
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast dyckAreaCatalan_pos n
  have hm:m=(∑ p:DyckAreaSized n,f p)/N:=(dyckUniformMean_area n).symm
  have hm0:0≤m:=by
    rw [hm]
    apply div_nonneg (Finset.sum_nonneg ?_) hN.le
    intro p _
    unfold f
    positivity
  have hsum:(∑ p:DyckAreaSized n,f p)=N*m:=by
    rw [hm]
    field_simp [hN.ne']
  -- The complement is a literal finset difference. No extension of the sample space.
  have hcompl:(∑ p∈(univ:Finset (DyckAreaSized n))\E,f p)≤N*m/2 := by
    calc
      _ ≤ ∑ _p∈(univ:Finset (DyckAreaSized n))\E,m/2:=by
        apply Finset.sum_le_sum
        intro p hp
        have hn: p∉E:=(Finset.mem_sdiff.mp hp).2
        have hn':¬m/2≤f p:=by
          intro h
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ p,h⟩)
        exact (lt_of_not_ge hn').le
      _ = (((univ:Finset (DyckAreaSized n))\E).card:ℚ)*(m/2):=by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ N*(m/2):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold N
        exact_mod_cast Finset.card_le_univ ((univ:Finset (DyckAreaSized n))\E)
      _ = _:=by ring
  have hsplit : (∑ p∈(univ:Finset (DyckAreaSized n))\E,f p)+(∑ p∈E,f p)=∑ p:DyckAreaSized n,f p :=
    Finset.sum_sdiff (Finset.subset_univ E)
  change N*m/2≤∑ p∈E,f p
  linarith

/-- The exact finite Paley–Zygmund-style bound by finite Cauchy–Schwarz on the
actual event, using the actual mean and second moment. Math Workspace anchor: h-e6f632f26f7385d4 -/
theorem dyckAreaHalfMeanProbability_finite (n:ℕ) (hn:0<n) :
    (dyckAreaMean n)^2/(4*dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2))≤
      dyckAreaHalfMeanProbability n := by
  classical
  let E:=dyckAreaHalfMeanEvent n
  let f : DyckAreaSized n→ℚ:=fun p=>(dyckPathArea p.val:ℚ)
  let N : ℚ:=Fintype.card (DyckAreaSized n)
  let m:=dyckAreaMean n
  let s:=dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2)
  have hN:0<N:=by
    unfold N
    rw [DyckWord.card_dyckWord_semilength_eq_catalan n]
    exact_mod_cast dyckAreaCatalan_pos n
  have hm:m=(∑ p:DyckAreaSized n,f p)/N:=(dyckUniformMean_area n).symm
  have hm0:0≤m:=by
    rw [hm]
    exact div_nonneg (Finset.sum_nonneg fun p _=>by unfold f; positivity) hN.le
  have hs:0<s:=dyckAreaSquareMean_pos n hn
  have hs_eq:(∑ p:DyckAreaSized n,(f p)^2)=N*s:=by
    unfold s dyckUniformMean
    change _=N*((∑ p:DyckAreaSized n,(f p)^2)/N)
    field_simp [hN.ne']
  have h1:N*m/2≤∑ p∈E,f p:=dyckAreaHalfMean_truncated_sum n
  have hCS: (∑ p∈E,f p)^2≤(∑ p∈E,(f p)^2)*(E.card:ℚ):=by
    simpa [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq E f (fun _=>(1:ℚ)))
  have hmon:(∑ p∈E,(f p)^2)≤∑ p:DyckAreaSized n,(f p)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun p _ _=>sq_nonneg _)
  have h2:(N*m/2)^2≤(N*s)*(E.card:ℚ):=calc
    _≤(∑ p∈E,f p)^2 := pow_le_pow_left₀ (by positivity) h1 2
    _≤(∑ p∈E,(f p)^2)*(E.card:ℚ):=hCS
    _≤(∑ p:DyckAreaSized n,(f p)^2)*(E.card:ℚ):=
      mul_le_mul_of_nonneg_right hmon (by positivity)
    _=_:=by rw [hs_eq]
  have hineq : N*(N*m^2)≤N*(4*s*(E.card:ℚ)):=calc
    _=4*(N*m/2)^2:=by ring
    _≤4*((N*s)*(E.card:ℚ)):=mul_le_mul_of_nonneg_left h2 (by norm_num)
    _=_:=by ring
  have h3:N*m^2≤4*s*(E.card:ℚ):=le_of_mul_le_mul_of_pos_left hineq hN
  change m^2/(4*s)≤(E.card:ℚ)/N
  apply (div_le_div_iff₀ (by positivity : 0<4*s) hN).2
  nlinarith only [h3]

/-- The actual right-hand side of the finite bound, with the genuine uniform moments. Math Workspace anchor: h-e6f632f26f7385d4 -/
def dyckAreaHalfMeanRatio (n:ℕ) : ℝ :=
  (dyckAreaMean n:ℝ)^2/(4*(dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2):ℝ))

/-- Math Workspace anchor: h-e6f632f26f7385d4 -/
theorem dyckAreaHalfMeanRatio_tendsto :
    Tendsto dyckAreaHalfMeanRatio atTop (𝓝 (3*Real.pi/40)) := by
  have h1:=dyckAreaMean_scaled_tendsto.pow 2
  rw [Real.sq_sqrt Real.pi_nonneg] at h1
  have h2:=dyckAreaSquareMean_scaled.const_mul (4:ℝ)
  have h:=h1.div h2 (by norm_num : (4:ℝ)*(10/3)≠0)
  have hc:Real.pi/(4*(10/3:ℝ))=3*Real.pi/40:=by ring
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have hs:(0:ℝ)<(dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2):ℝ):=by
    exact_mod_cast dyckAreaSquareMean_pos n hn
  have hsq:((n:ℝ)*Real.sqrt (n:ℝ))^2=(n:ℝ)^3:=by
    rw [mul_pow,Real.sq_sqrt hnR.le]; ring
  unfold dyckAreaHalfMeanRatio
  change ((dyckAreaMean n:ℝ)/((n:ℝ)*Real.sqrt (n:ℝ)))^2/(4*((dyckUniformMean n (fun p=>(dyckPathArea p.val:ℚ)^2):ℝ)/(n:ℝ)^3)) = _
  rw [div_pow,hsq]
  field_simp [hnR.ne',hs.ne']

/-- Exercise 29.3: precise lower limit of the probability of the actual finite
Dyck-path event. The result is a lower bound, not an exact probability limit. Math Workspace anchor: h-e6f632f26f7385d4 -/
theorem dyckAreaHalfMeanProbability_liminf :
    3*Real.pi/40 ≤ Filter.liminf (fun n:ℕ=>(dyckAreaHalfMeanProbability n:ℝ)) atTop := by
  let prob : ℕ→ℝ:=fun n=>(dyckAreaHalfMeanProbability n:ℝ)
  have hB:IsBoundedUnder (·≤·) atTop prob:=
    ⟨1,eventually_map.mpr (Eventually.of_forall fun n : ℕ=>by
      change (dyckAreaHalfMeanProbability n:ℝ)≤1
      exact_mod_cast (dyckAreaHalfMeanProbability_bounds n).2)⟩
  have hle:∀ᶠ n:ℕ in atTop,dyckAreaHalfMeanRatio n≤prob n:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h:=dyckAreaHalfMeanProbability_finite n hn
    unfold dyckAreaHalfMeanRatio prob
    exact_mod_cast h
  change 3*Real.pi/40≤Filter.liminf prob atTop
  by_contra! h
  let b:ℝ:=(Filter.liminf prob atTop+3*Real.pi/40)/2
  have hb:b<3*Real.pi/40:=by dsimp [b]; linarith
  have hbl:∀ᶠ n:ℕ in atTop,b<dyckAreaHalfMeanRatio n:=
    dyckAreaHalfMeanRatio_tendsto.eventually (lt_mem_nhds hb)
  have hLow: b≤Filter.liminf prob atTop :=
    le_liminf_of_le hB.isCoboundedUnder_ge (by
      filter_upwards [hbl,hle] with n hbn hpn
      exact hbn.le.trans hpn)
  dsimp [b] at hLow
  linarith

end
end MathLibrary.AnalyticCombinatorics
