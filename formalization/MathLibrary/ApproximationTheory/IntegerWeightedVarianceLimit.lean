import MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
import MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
import Mathlib.Analysis.Normed.Group.Tannery

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVariance
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
open Filter Set
open scoped BigOperators Classical Topology
noncomputable section

def iResidAtTop (M r : ℕ) : Filter ℕ :=
  atTop ⊓ Filter.principal {L : ℕ | L ≡ r [MOD M]}

theorem i_resid_filter_le (M r : ℕ) : iResidAtTop M r ≤ atTop := inf_le_left

theorem i_resid_eventually_ge (M r a : ℕ) : ∀ᶠ L in iResidAtTop M r, a ≤ L :=
  (eventually_ge_atTop a).filter_mono (i_resid_filter_le M r)

theorem i_resid_eventually_congr (M r : ℕ) : ∀ᶠ L in iResidAtTop M r, L ≡ r [MOD M] := by
  have H : ∀ᶠ L in Filter.principal {L : ℕ | L ≡ r [MOD M]}, L ≡ r [MOD M] :=
    Filter.eventually_principal.mpr (fun _ h => h)
  exact H.filter_mono (show iResidAtTop M r ≤ Filter.principal {L : ℕ | L ≡ r [MOD M]} from inf_le_right)

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_filter_neBot {M : ℕ} (hM : 0 < M) (r : ℕ) : NeBot (iResidAtTop M r) := by
  have htop : Tendsto (fun n : ℕ => r+M*n) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun b => ⟨b, ?_⟩)
    intro n hn
    have hmul : n ≤ M*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ M from hM)
    omega
  have hmod : Tendsto (fun n : ℕ => r+M*n) atTop (Filter.principal {L : ℕ | L ≡ r [MOD M]}) := by
    apply Filter.tendsto_principal.mpr
    exact Eventually.of_forall (fun n => by
      change r+M*n ≡ r [MOD M]
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by omega : r≤r+M*n)).mpr
      rw [show r+M*n-r=M*n by omega]
      exact ⟨n,rfl⟩)
  exact (show Tendsto (fun n : ℕ => r+M*n) atTop (iResidAtTop M r) from tendsto_inf.mpr ⟨htop,hmod⟩).neBot

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_eventually_allowed {M r a t : ℕ} (hr : a+t ≡ r [MOD M]) :
    ∀ᶠ L in iResidAtTop M r, t ∈ iResidIndex M L a := by
  filter_upwards [i_resid_eventually_ge M r (a+t), i_resid_eventually_congr M r] with L hL hmod
  exact (i_resid_mem M L a t).mpr ⟨hL, hr.trans hmod.symm⟩

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_q_atTop {M : ℕ} (hM : 0<M) (a t : ℕ) :
    Tendsto (fun L : ℕ => iResidQ M L a t) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop (a+t+M*b)] with L hL
  unfold iResidQ
  apply (Nat.le_div_iff_mul_le hM).mpr
  rw [Nat.mul_comm b M]
  omega

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_q_ratio {M r a t : ℕ} (hM : 0<M) (hr : a+t ≡ r [MOD M]) :
    Tendsto (fun L : ℕ => (iResidQ M L a t : ℝ)/(L : ℝ)) (iResidAtTop M r) (𝓝 (1/(M : ℝ))) := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsmall : Tendsto (fun L : ℕ => ((a+t : ℕ) : ℝ)/(L : ℝ)) (iResidAtTop M r) (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ((a+t : ℕ) : ℝ)).mono_left (i_resid_filter_le M r)
  have H : Tendsto (fun L : ℕ => (1-((a+t : ℕ) : ℝ)/(L : ℝ))/(M : ℝ)) (iResidAtTop M r) (𝓝 (1/(M : ℝ))) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsmall).div_const (M : ℝ)
  apply H.congr'
  filter_upwards [i_resid_eventually_allowed hr, i_resid_eventually_ge M r 1] with L ht hL
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have he := (i_resid_Q_spec hM ht).1
  have hc : (a : ℝ)+(t : ℝ)+(M : ℝ)*(iResidQ M L a t : ℝ)=(L : ℝ) := by exact_mod_cast he
  rw [Nat.cast_add]
  field_simp [hMr,hLr]
  nlinarith [hc]

def iResidK (m M : ℕ) : ℝ :=
  (1/2 : ℝ)^m/(((m-1).factorial : ℝ)*(M : ℝ)^(m-1))

theorem i_resid_K_eq (m M : ℕ) :
    rK m * (1/(M : ℝ))^(m-1) = iResidK m M := by
  rw [div_pow, one_pow, iResidK, rK]
  ring

theorem i_resid_K_pos (m : ℕ) {M : ℕ} (hM : 0 < M) : 0 < iResidK m M := by
  unfold iResidK
  positivity

def iResidQTerm (m M L a t : ℕ) : ℝ :=
  if t ∈ iResidIndex M L a then pB m (iResidQ M L a t)/(L : ℝ)^(m-1) else 0

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_qterm_limit {m M r a t : ℕ} (hm : 0<m) (hM : 0<M) :
    Tendsto (fun L : ℕ => iResidQTerm m M L a t) (iResidAtTop M r)
      (𝓝 (if a+t ≡ r [MOD M] then iResidK m M else 0)) := by
  by_cases hr : a+t ≡ r [MOD M]
  · rw [if_pos hr]
    have hq := (i_resid_q_atTop hM a t).mono_left (i_resid_filter_le M r)
    have hB := (r_B_limit hm).comp hq
    have H := hB.mul ((i_resid_q_ratio hM hr).pow (m-1))
    rw [i_resid_K_eq] at H
    apply H.congr'
    filter_upwards [i_resid_eventually_allowed hr, (tendsto_atTop.1 hq 1)] with L ht hq1
    have hq0 : (iResidQ M L a t : ℝ) ≠ 0 := by exact_mod_cast (show iResidQ M L a t ≠ 0 by omega)
    change pB m (iResidQ M L a t)/(iResidQ M L a t : ℝ)^(m-1) *
      ((iResidQ M L a t : ℝ)/(L : ℝ))^(m-1) = iResidQTerm m M L a t
    rw [iResidQTerm, if_pos ht, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ hq0)]
  · rw [if_neg hr]
    apply tendsto_const_nhds.congr'
    filter_upwards [i_resid_eventually_congr M r] with L hmod
    have ht : t ∉ iResidIndex M L a := fun h => hr (Nat.ModEq.trans ((i_resid_mem M L a t).mp h).2 hmod)
    rw [iResidQTerm, if_neg ht]

theorem i_resid_qterm_nonneg (m M L a t : ℕ) : 0 ≤ iResidQTerm m M L a t := by
  unfold iResidQTerm
  split_ifs
  · exact div_nonneg (r_B_nonneg _ _) (by positivity)
  · exact le_rfl

def iResidDom (m : ℕ) : ℝ := rU m*(2 : ℝ)^(m-1)

theorem i_resid_dom_nonneg (m : ℕ) : 0 ≤ iResidDom m :=
  mul_nonneg (zero_le_one.trans (r_U_one m)) (by positivity)

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_qterm_bound {M : ℕ} (hM : 0 < M) (m L a t : ℕ) (hL : 1 ≤ L) :
    iResidQTerm m M L a t ≤ iResidDom m := by
  unfold iResidQTerm
  split_ifs with ht
  · have hq : iResidQ M L a t ≤ L :=
      ((i_resid_Q_spec hM ht).2.trans (Nat.div_le_self (L-a) M)).trans (Nat.sub_le L a)
    have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    have hql : (iResidQ M L a t : ℝ) ≤ (L : ℝ) := by exact_mod_cast hq
    have hp : 0 < (L : ℝ)^(m-1) := pow_pos (by linarith) _
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ rU m*((iResidQ M L a t : ℝ)+1)^(m-1) := r_B_upper _ _
      _ ≤ rU m*(2*(L : ℝ))^(m-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (zero_le_one.trans (r_U_one m))
      _ = _ := by rw [iResidDom, mul_pow]; ring
  · exact i_resid_dom_nonneg m

abbrev iResidPair {d : ℕ} (w : Fin d → ℕ) := (↥(iLow w) → ℕ) × ℕ

def iResidTerm {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (p : iResidPair w) : ℝ :=
  iResidE w p.1*iResidF w p.2*iResidQTerm (iMCount w) (iMax w) L (iLowCost w p.1) p.2

def iResidWeight {d : ℕ} (w : Fin d → ℕ) (r : ℕ) (p : iResidPair w) : ℝ :=
  if iLowCost w p.1+p.2 ≡ r [MOD iMax w] then iResidE w p.1*iResidF w p.2 else 0

def iResidC {d : ℕ} (w : Fin d → ℕ) (r : ℕ) : ℝ :=
  iResidK (iMCount w) (iMax w)*∑' p : iResidPair w, iResidWeight w r p

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_weight_summable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (r : ℕ) :
    Summable (iResidWeight w r) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (i_residual_EF_summable hd hw)
  · intro p
    unfold iResidWeight
    split_ifs
    · exact mul_nonneg (i_residual_E_pos w p.1).le (i_residual_F_nonneg w p.2)
    · exact le_rfl
  · intro p
    unfold iResidWeight
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (i_residual_E_pos w p.1).le (i_residual_F_nonneg w p.2)

theorem i_resid_term_limit {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (r : ℕ) (p : iResidPair w) :
    Tendsto (fun L : ℕ => iResidTerm w L p) (iResidAtTop (iMax w) r)
      (𝓝 (iResidK (iMCount w) (iMax w)*iResidWeight w r p)) := by
  have H := (i_resid_qterm_limit (r := r) (a := iLowCost w p.1) (t := p.2)
    (i_M_count_pos hd hw) (i_max_pos hd hw)).const_mul (iResidE w p.1*iResidF w p.2)
  by_cases hp : iLowCost w p.1+p.2 ≡ r [MOD iMax w]
  · simpa [iResidTerm, iResidWeight, hp, mul_comm] using H
  · simpa [iResidTerm, iResidWeight, hp] using H

theorem i_resid_term_bound {d : ℕ} {w : Fin d → ℕ} (hM : 0 < iMax w) (L : ℕ) (hL : 1≤L) (p : iResidPair w) :
    ‖iResidTerm w L p‖ ≤ iResidDom (iMCount w)*(iResidE w p.1*iResidF w p.2) := by
  have hef : 0 ≤ iResidE w p.1*iResidF w p.2 := mul_nonneg (i_residual_E_pos w p.1).le (i_residual_F_nonneg w p.2)
  unfold iResidTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hef (i_resid_qterm_nonneg _ _ _ _ _))]
  calc
    _ ≤ (iResidE w p.1*iResidF w p.2)*iResidDom (iMCount w) :=
      mul_le_mul_of_nonneg_left (i_resid_qterm_bound hM _ _ _ _ hL) hef
    _ = _ := mul_comm _ _

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_tsum {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0<w i) (hM : 0 < iMax w) (L : ℕ) :
    (∑' p : iResidPair w, iResidTerm w L p) =
      (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iS w L/(L : ℝ)^(iMCount w-1) := by
  rw [tsum_eq_sum (s := iLowIndex w L ×ˢ Finset.range (L+1)) (fun p hp => by
    have ht : p.2 ∉ iResidIndex (iMax w) L (iLowCost w p.1) := by
      intro h
      have hh := ((i_resid_mem _ _ _ _).mp h).1
      apply hp
      exact Finset.mem_product.mpr ⟨(i_low_index_mem hw L p.1).mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    simp [iResidTerm, iResidQTerm, ht]), Finset.sum_product, i_scaled_S_residues hw hM]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = ∑ t ∈ iResidIndex (iMax w) L (iLowCost w u), iResidTerm w L (u,t) := by
      symm
      apply Finset.sum_subset
      · exact Finset.filter_subset _ _
      · intro t _ ht
        simp [iResidTerm, iResidQTerm, ht]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      simp [iResidTerm, iResidQTerm, ht]

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_S_limit {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (r : ℕ) :
    Tendsto (fun L : ℕ => (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iS w L/(L : ℝ)^(iMCount w-1))
      (iResidAtTop (iMax w) r) (𝓝 (iResidC w r)) := by
  have H := tendsto_tsum_of_dominated_convergence
    (f := fun L p => iResidTerm w L p)
    (g := fun p => iResidK (iMCount w) (iMax w)*iResidWeight w r p)
    (bound := fun p : iResidPair w => iResidDom (iMCount w)*(iResidE w p.1*iResidF w p.2))
    ((i_residual_EF_summable hd hw).mul_left (iResidDom (iMCount w)))
    (fun p => i_resid_term_limit hd hw r p)
    (by
      filter_upwards [i_resid_eventually_ge (iMax w) r 1] with L hL
      exact fun p => i_resid_term_bound (i_max_pos hd hw) L hL p)
  have hsum : (∑' p : iResidPair w, iResidK (iMCount w) (iMax w)*iResidWeight w r p) = iResidC w r := by
    rw [tsum_mul_left, iResidC]
  rw [hsum] at H
  exact H.congr' (Eventually.of_forall (i_resid_tsum hw (i_max_pos hd hw)))

/-- Math Workspace anchor: h-9f97826ecb644fdb -/
theorem i_resid_limit_complete {d : ℕ} (hd : 0<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i) (r : ℕ) :
    NeBot (iResidAtTop (iMax w) r) ∧
    (∀ u : ↥(iLow w) → ℕ, ∀ t, iLowCost w u+t ≡ r [MOD iMax w] →
      (∀ᶠ L in iResidAtTop (iMax w) r, t ∈ iResidIndex (iMax w) L (iLowCost w u)) ∧
      Tendsto (fun L : ℕ => (iResidQ (iMax w) L (iLowCost w u) t : ℝ)/(L : ℝ))
        (iResidAtTop (iMax w) r) (𝓝 (1/(iMax w : ℝ)))) ∧
    (∀ L ≥ 1, ∀ p : iResidPair w, ‖iResidTerm w L p‖ ≤
      iResidDom (iMCount w)*(iResidE w p.1*iResidF w p.2)) ∧
    Summable (iResidWeight w r) ∧
    Tendsto (fun L : ℕ => (2 : ℝ)^((L : ℝ)/(iMax w : ℝ))*iS w L/(L : ℝ)^(iMCount w-1))
      (iResidAtTop (iMax w) r) (𝓝 (iResidC w r)) :=
  ⟨i_resid_filter_neBot (i_max_pos hd hw) r,
    fun _ _ hr => ⟨i_resid_eventually_allowed hr, i_resid_q_ratio (i_max_pos hd hw) hr⟩,
    fun L hL p => i_resid_term_bound (i_max_pos hd hw) L hL p,
    i_resid_weight_summable hd hw r, i_resid_S_limit hd w hw r⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
