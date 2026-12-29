import MathLibrary.InformationTheory.ChannelCoding.InformationRadius.Divergence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The capacity-achieving output is the center of the channel's KL radius
-/

open scoped BigOperators ENNReal NNReal Topology
open Classical Filter Set

namespace MathLibrary.InformationTheory.ChannelCoding

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

theorem channel_information_le_capacity (p : PMF α) (W : α → PMF β) :
    mutualInformation (channelJoint p W) ≤ channelCapacity W := by
  apply le_csSup
  · use Real.logb 2 (Fintype.card α)
    rintro _ ⟨r,rfl⟩
    have hr := ((mutualInformation_le_min_entropy (channelJoint r W)).trans (min_le_left _ _))
    rw [channelJoint_fst] at hr
    exact hr.trans ((entropy_support_upper_bounds r).1.trans (entropy_support_upper_bounds r).2)
  · exact ⟨p,rfl⟩

/-- The actual input mixture toward the distinguished input symbol. -/
def inputToward (p : PMF α) (x : α) (t : ℝ≥0) (ht : t ≤ 1) : PMF α :=
  (PMF.bernoulli t ht).bind (fun b => if b then PMF.pure x else p)

omit [Fintype α] [Fintype β] in
theorem inputToward_real_mass (p : PMF α) (x : α) (t : ℝ≥0) (ht : t ≤ 1) (a : α) :
    (inputToward p x t ht a).toReal =
      (1 - (t : ℝ)) * (p a).toReal + (t : ℝ) * (PMF.pure x a).toReal := by
  rw [inputToward, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, if_true, if_false]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure x).apply_ne_top a))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top a))]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_sub ht, NNReal.coe_one, add_comm]

private def outputAlong (q v : PMF β) (t : ℝ) (y : β) : ℝ :=
  (q y).toReal + t * ((v y).toReal - (q y).toReal)

omit [Fintype β] in
private theorem outputAlong_affine (q v : PMF β) (t : ℝ) (y : β) :
    outputAlong q v t y = (1-t) * (q y).toReal + t * (v y).toReal := by
  unfold outputAlong
  ring

private def outputEntropyAlong (q v : PMF β) (t : ℝ) : ℝ :=
  (∑ y, Real.negMulLog (outputAlong q v t y)) / Real.log 2

private def meanRowEntropy (p : PMF α) (W : α → PMF β) : ℝ :=
  ∑ a, (p a).toReal * entropy (W a)

/-- The real extension of the true mutual information along the input mixture. -/
def mixtureInformation (p : PMF α) (W : α → PMF β) (x : α) (t : ℝ) : ℝ :=
  outputEntropyAlong (p.bind W) (W x) t - ((1-t) * meanRowEntropy p W + t * entropy (W x))

omit [Fintype β] in
private theorem output_of_inputToward (p : PMF α) (W : α → PMF β) (x : α)
    (t : ℝ≥0) (ht : t ≤ 1) (y : β) :
    ((inputToward p x t ht).bind W y).toReal = outputAlong (p.bind W) (W x) t y := by
  have hδ := channelOutput_real_mass (PMF.pure x) W y
  rw [PMF.pure_bind] at hδ
  rw [outputAlong_affine]
  simp_rw [channelOutput_real_mass (inputToward p x t ht), inputToward_real_mass,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ← channelOutput_real_mass p W y, ← hδ]

private theorem meanRowEntropy_pure (W : α → PMF β) (x : α) :
    meanRowEntropy (PMF.pure x) W = entropy (W x) := by
  rw [meanRowEntropy, Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    rw [PMF.pure_apply_of_ne x z hz, ENNReal.toReal_zero, zero_mul]
  · simp

theorem mixtureInformation_agrees (p : PMF α) (W : α → PMF β) (x : α)
    (t : ℝ≥0) (ht : t ≤ 1) :
    mixtureInformation p W x t = mutualInformation (channelJoint (inputToward p x t ht) W) := by
  have hOut : outputEntropyAlong (p.bind W) (W x) t = entropy ((inputToward p x t ht).bind W) := by
    unfold outputEntropyAlong entropy
    simp only [output_of_inputToward]
  have hInput : meanRowEntropy (inputToward p x t ht) W =
      (1-(t : ℝ)) * meanRowEntropy p W + t * entropy (W x) := by
    rw [← meanRowEntropy_pure W x]
    simp only [meanRowEntropy, inputToward_real_mass, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [mixtureInformation, hOut, ← hInput, channel_mutualInformation_rows]
  rfl

theorem mixtureInformation_zero (p : PMF α) (W : α → PMF β) (x : α) :
    mixtureInformation p W x 0 = mutualInformation (channelJoint p W) := by
  rw [channel_mutualInformation_rows, mixtureInformation]
  simp only [outputEntropyAlong, outputAlong, zero_mul, add_zero, sub_zero, one_mul, meanRowEntropy]
  rfl


omit [Fintype β] in
private theorem atom_concavity (q v : PMF β) (y : β) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1-t) * Real.negMulLog (q y).toReal + t * Real.negMulLog (v y).toReal ≤
      Real.negMulLog (outputAlong q v t y) := by
  rw [outputAlong_affine]
  exact Real.concaveOn_negMulLog.2
    (show (q y).toReal ∈ Ici (0:ℝ) from ENNReal.toReal_nonneg)
    (show (v y).toReal ∈ Ici (0:ℝ) from ENNReal.toReal_nonneg)
    (sub_nonneg.mpr ht₁) ht₀ (by ring)

omit [Fintype β] in
private theorem atom_emergence (q v : PMF β) (y : β) (t : ℝ)
    (hq : q y = 0) :
    Real.negMulLog (outputAlong q v t y) =
      (1-t) * Real.negMulLog (q y).toReal + t * Real.negMulLog (v y).toReal -
        t * (v y).toReal * Real.log t := by
  rw [outputAlong_affine, hq, ENNReal.toReal_zero, Real.negMulLog_zero, mul_zero, zero_add,
    Real.negMulLog_mul]
  simp only [Real.negMulLog]
  ring

private theorem entropy_gain_at_new_letter (q v : PMF β) (y : β) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t ≤ 1) (hq : q y = 0) :
    (1-t) * entropy q + t * entropy v + (-t * (v y).toReal * Real.log t) / Real.log 2 ≤
      outputEntropyAlong q v t := by
  let base (z : β) := (1-t) * Real.negMulLog (q z).toReal + t * Real.negMulLog (v z).toReal
  let bonus := -t * (v y).toReal * Real.log t
  have hcomp : (∑ z, (base z + (if z = y then bonus else 0))) ≤
      ∑ z, Real.negMulLog (outputAlong q v t z) := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : z = y
    · subst z
      rw [if_pos rfl, atom_emergence q v y t hq]
      dsimp [base, bonus]
      ring_nf
      exact le_rfl
    · rw [if_neg hz, add_zero]
      exact atom_concavity q v z t ht₀.le ht₁
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd := div_le_div_of_nonneg_right hcomp hlog.le
  simp only [base, Finset.sum_add_distrib, ← Finset.mul_sum] at hd
  rw [Fintype.sum_ite_eq', add_div, add_div, mul_div_assoc, mul_div_assoc] at hd
  exact hd

/-- Any attaining prior induces a reference that contains every reachable
output. The gain at a newly positive cell has the exact negative-log term. -/
theorem optimal_output_covers (p : PMF α) (W : α → PMF β)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W) :
    CoversChannelOutput W (p.bind W) := by
  intro x y hy
  by_contra hny
  have hq := (PMF.apply_eq_zero_iff (p.bind W) y).2 hny
  have hv := (PMF.mem_support_iff (W x) y).1 hy
  let C := channelCapacity W
  let s := (W x y).toReal
  have hs : 0 < s := ENNReal.toReal_pos hv ((W x).apply_ne_top y)
  have hC : 0 ≤ C := by
    change 0 ≤ channelCapacity W
    rw [← hopt]
    exact mutualInformation_nonneg _
  let t := (2 : ℝ) ^ (-(C + 1) / s)
  have ht₀ : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht₁ : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by linarith) hs)
  let τ := t.toNNReal
  have hτ : (τ : ℝ) = t := Real.coe_toNNReal t ht₀.le
  have hτ₁ : τ ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    rw [hτ, NNReal.coe_one]
    exact ht₁.le
  have hgain := entropy_gain_at_new_letter (p.bind W) (W x) y t ht₀ ht₁.le hq
  have hbonus : (-t * s * Real.log t) / Real.log 2 = t * (C+1) := by
    rw [show Real.log t = (-(C+1)/s) * Real.log 2 from Real.log_rpow (by norm_num) _]
    field_simp [hs.ne', (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have hm : mixtureInformation p W x t ≤ C := by
    rw [← hτ, mixtureInformation_agrees p W x τ hτ₁]
    exact channel_information_le_capacity _ W
  have hbase : entropy (p.bind W) - meanRowEntropy p W = C := by
    unfold meanRowEntropy
    rw [← channel_mutualInformation_rows p W, hopt]
  change (1-t) * entropy (p.bind W) + t * entropy (W x) + (-t * s * Real.log t) / Real.log 2 ≤ _ at hgain
  rw [hbonus] at hgain
  unfold mixtureInformation at hm
  nlinarith only [hgain, hm, hbase, ht₀]

private theorem outputEntropyAlong_derivative (q v : PMF β) (h : v.support ⊆ q.support) :
    HasDerivAt (outputEntropyAlong q v)
      ((∑ y, (-Real.log (q y).toReal - 1) * ((v y).toReal - (q y).toReal)) / Real.log 2) 0 := by
  have hcell (y : β) : HasDerivAt (fun t => Real.negMulLog (outputAlong q v t y))
      ((-Real.log (q y).toReal - 1) * ((v y).toReal - (q y).toReal)) 0 := by
    by_cases hq : q y = 0
    · have hv : v y = 0 := (PMF.apply_eq_zero_iff v y).2
        (fun hy => (PMF.mem_support_iff q y).1 (h hy) hq)
      simpa only [outputAlong, hq, hv, ENNReal.toReal_zero, sub_self, mul_zero, add_zero,
        Real.negMulLog_zero] using hasDerivAt_const (0:ℝ) (0:ℝ)
    · let Q := (q y).toReal
      let d := (v y).toReal - Q
      have ha : HasDerivAt (fun t : ℝ => Q + t*d) d 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const d).const_add Q
      have hqR : Q ≠ 0 := (ENNReal.toReal_pos hq (q.apply_ne_top y)).ne'
      have h' : HasDerivAt Real.negMulLog (-Real.log Q - 1) ((fun t : ℝ => Q + t*d) 0) := by
        simpa only [zero_mul, add_zero] using Real.hasDerivAt_negMulLog hqR
      exact h'.comp 0 ha
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun y _ => hcell y)).div_const (Real.log 2)

private theorem entropy_slope_crossEntropy (q v : PMF β) :
    ((∑ y, (-Real.log (q y).toReal - 1) * ((v y).toReal - (q y).toReal)) / Real.log 2) =
      crossEntropyBits v q - entropy q := by
  have hself : crossEntropyBits q q = entropy q := by
    have hh := klDivergence_real_eq_crossEntropy_sub_entropy q q Subset.rfl
    rw [(klDivergence_eq_zero_iff q q).2 rfl, ENNReal.toReal_zero] at hh
    exact sub_eq_zero.mp hh.symm
  rw [← hself]
  calc
    _ = ∑ y, ((v y).toReal * (-Real.log (q y).toReal / Real.log 2) -
        (q y).toReal * (-Real.log (q y).toReal / Real.log 2)) -
        ((∑ y, (v y).toReal) - ∑ y, (q y).toReal) / Real.log 2 := by
      simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    _ = _ := by simp [crossEntropyBits, Finset.sum_sub_distrib, sum_mass_toReal]

/-- The directional derivative at the attaining input is the row divergence
minus the attained mutual information. The extension agrees with actual
mixtures on the unit interval. -/
theorem mixtureInformation_hasDerivAt (p : PMF α) (W : α → PMF β) (x : α)
    (h : (W x).support ⊆ (p.bind W).support) :
    HasDerivAt (mixtureInformation p W x)
      ((klDivergence (W x) (p.bind W)).toReal - mutualInformation (channelJoint p W)) 0 := by
  let A := meanRowEntropy p W
  let E := entropy (W x)
  have hc : HasDerivAt (fun t : ℝ => (1-t)*A + t*E) (E-A) 0 := by
    have he : (fun t : ℝ => (1-t)*A + t*E) = fun t => A + t*(E-A) := by funext t; ring
    rw [he]
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (E-A)).const_add A
  have hd := (outputEntropyAlong_derivative (p.bind W) (W x) h).sub hc
  rw [entropy_slope_crossEntropy] at hd
  rw [channel_mutualInformation_rows,
    klDivergence_real_eq_crossEntropy_sub_entropy (W x) (p.bind W) h]
  change HasDerivAt (mixtureInformation p W x)
    ((crossEntropyBits (W x) (p.bind W) - E) - (entropy (p.bind W) - A)) 0
  convert hd using 1; ring

private theorem right_derivative_nonpositive {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (h : ∀ t, 0 ≤ t → t ≤ 1 → f t ≤ f 0) : a ≤ 0 := by
  have ht := hf.tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto ht tendsto_const_nhds ?_
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0), hu] with t ht₀ ht₁
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht₀.le)
    (sub_nonpos.mpr (h t ht₀.le ht₁.le))

theorem optimal_output_row_bound (p : PMF α) (W : α → PMF β)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W) (x : α) :
    klDivergence (W x) (p.bind W) ≤ ENNReal.ofReal (channelCapacity W) := by
  have hs := optimal_output_covers p W hopt x
  have hd := mixtureInformation_hasDerivAt p W x hs
  have hnonpos := right_derivative_nonpositive hd (fun t ht₀ ht₁ => by
    let τ := t.toNNReal
    have hτ : (τ : ℝ) = t := Real.coe_toNNReal t ht₀
    have hτ₁ : τ ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      simpa only [hτ, NNReal.coe_one] using ht₁
    rw [← hτ, mixtureInformation_agrees p W x τ hτ₁, mixtureInformation_zero, hopt]
    exact channel_information_le_capacity _ W)
  rw [hopt] at hnonpos
  rw [← ENNReal.ofReal_toReal ((klDivergence_ne_top_iff _ _).2 hs)]
  exact ENNReal.ofReal_le_ofReal (sub_nonpos.mp hnonpos)

/-- Math Workspace anchor: #h-7d5c028f0d22b39d

Every row lies within capacity of an attaining output. Rows used with
positive probability lie exactly at capacity. -/
theorem optimal_output_rows (p : PMF α) (W : α → PMF β)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W) :
    CoversChannelOutput W (p.bind W) ∧
      (∀ x, klDivergence (W x) (p.bind W) ≤ ENNReal.ofReal (channelCapacity W)) ∧
      (∀ x ∈ p.support, klDivergence (W x) (p.bind W) = ENNReal.ofReal (channelCapacity W)) := by
  have hs := optimal_output_covers p W hopt
  have hrow := optimal_output_row_bound p W hopt
  have hC : 0 ≤ channelCapacity W := hopt ▸ mutualInformation_nonneg _
  have hle (x : α) : (klDivergence (W x) (p.bind W)).toReal ≤ channelCapacity W := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow x)
  have hsum := channel_average_divergence_decomposition p W (p.bind W) hs
  rw [(klDivergence_eq_zero_iff _ _).2 rfl, ENNReal.toReal_zero, add_zero, hopt] at hsum
  refine ⟨hs,hrow,fun x hx => ?_⟩
  have hzero :
      (∑ a, (p a).toReal * (channelCapacity W - (klDivergence (W a) (p.bind W)).toReal)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mass_toReal, one_mul, hsum, sub_self]
  have hx₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle a)))).1 hzero x (Finset.mem_univ x)
  have hp := ENNReal.toReal_pos ((PMF.mem_support_iff p x).1 hx) (p.apply_ne_top x)
  have hreal := (sub_eq_zero.mp ((mul_eq_zero.mp hx₀).resolve_left hp.ne')).symm
  rw [← hreal, ENNReal.ofReal_toReal ((klDivergence_ne_top_iff _ _).2 (hs x))]

section Radius
variable [Nonempty α]

/-- The least radius centered at a given output law, keeping infinite KL values. -/
def channelInformationRadius (W : α → PMF β) (q : PMF β) : ℝ≥0∞ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => klDivergence (W x) q)

omit [Fintype β] in
theorem channelInformationRadius_row (W : α → PMF β) (q : PMF β) (x : α) :
    klDivergence (W x) q ≤ channelInformationRadius W q :=
  Finset.le_sup' (fun z => klDivergence (W z) q) (Finset.mem_univ x)

omit [Fintype β] in
theorem channelInformationRadius_exists_row (W : α → PMF β) (q : PMF β) :
    ∃ x, channelInformationRadius W q = klDivergence (W x) q := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty)
    (fun a => klDivergence (W a) q)
  exact ⟨x, hx⟩

/-- Math Workspace anchor: #h-a2d25fd240c0c484

Capacity equals the minimum, over reference distributions, of the maximum
row divergence. For an attaining prior its output is a minimizing center.
-/
theorem channel_capacity_information_radius (p : PMF α) (W : α → PMF β)
    (hopt : mutualInformation (channelJoint p W) = channelCapacity W) :
    channelInformationRadius W (p.bind W) = ENNReal.ofReal (channelCapacity W) ∧
      IsLeast (range (channelInformationRadius W)) (ENNReal.ofReal (channelCapacity W)) := by
  have hlo (q : PMF β) : ENNReal.ofReal (channelCapacity W) ≤ channelInformationRadius W q := by
    by_cases hf : channelInformationRadius W q = ⊤
    · rw [hf]
      exact le_top
    have hrow (x : α) : klDivergence (W x) q ≠ ⊤ :=
      ne_top_of_le_ne_top hf (channelInformationRadius_row W q x)
    have hdom : CoversChannelOutput W q := fun x => (klDivergence_ne_top_iff _ _).1 (hrow x)
    have hmean := channel_average_divergence_decomposition p W q hdom
    have havg : (∑ x, (p x).toReal * (klDivergence (W x) q).toReal) ≤
        (channelInformationRadius W q).toReal := by
      calc
        _ ≤ ∑ x, (p x).toReal * (channelInformationRadius W q).toReal :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono hf (channelInformationRadius_row W q x)) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, sum_mass_toReal, one_mul]
    have hcap : channelCapacity W ≤ (channelInformationRadius W q).toReal :=
      (le_add_of_nonneg_right (ENNReal.toReal_nonneg : 0 ≤ (klDivergence (p.bind W) q).toReal)).trans
        (hopt ▸ (hmean.symm.trans_le havg))
    simpa only [ENNReal.ofReal_toReal hf] using ENNReal.ofReal_le_ofReal hcap
  have hhi : channelInformationRadius W (p.bind W) ≤ ENNReal.ofReal (channelCapacity W) :=
    Finset.sup'_le _ _ fun x _ => optimal_output_row_bound p W hopt x
  have he := hhi.antisymm (hlo _)
  exact ⟨he,⟨⟨p.bind W,he⟩,fun _ ⟨q,hq⟩ => hq ▸ hlo q⟩⟩

end Radius

end

end MathLibrary.InformationTheory.ChannelCoding
