import MathLibrary.ApproximationTheory.FeketeConstants
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

namespace MathLibrary.ApproximationTheory
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

def lcCut (M : ℝ) (z w : ℂ) : ℝ := Real.log (max ‖z-w‖ (Real.exp (-M)))

theorem lc_cut_cont (M : ℝ) : Continuous (fun (p : ℂ × ℂ) => lcCut M p.1 p.2) := by
  apply Continuous.log
  · fun_prop
  · intro p
    exact (Real.exp_pos _).trans_le (le_max_right _ _) |>.ne'

theorem lc_cut_diag (M : ℝ) (z : ℂ) : lcCut M z z = -M := by
  simp [lcCut,max_eq_right (Real.exp_pos (-M)).le]

theorem lc_cut_eq_max (M : ℝ) {z w : ℂ} (h : z≠w) :
    lcCut M z w = max (Real.log ‖z-w‖) (-M) := by
  have hp : 0<‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  by_cases he : ‖z-w‖≤Real.exp (-M)
  · rw [lcCut,max_eq_right he,Real.log_exp,max_eq_right]
    simpa using Real.log_le_log hp he
  · have h' := le_of_not_ge he
    rw [lcCut,max_eq_left h',max_eq_left]
    simpa using Real.log_le_log (Real.exp_pos (-M)) h'

theorem lc_cut_antitone (z w : ℂ) : Antitone (fun M : ℝ => lcCut M z w) := by
  intro a b hab
  apply Real.log_le_log
  · exact (Real.exp_pos _).trans_le (le_max_right _ _)
  · exact max_le_max le_rfl (Real.exp_le_exp.mpr (neg_le_neg hab))

theorem lc_cut_symm (M : ℝ) (z w : ℂ) : lcCut M z w=lcCut M w z := by simp [lcCut,norm_sub_rev]

theorem lc_cut_upper (M L : ℝ) (hM : 0≤M) (hL : 0≤L) {z w : ℂ}
    (h : ‖z-w‖≤Real.exp L) : lcCut M z w≤L := by
  rw [←Real.log_exp L]
  exact Real.log_le_log ((Real.exp_pos _).trans_le (le_max_right _ _))
    (max_le h (Real.exp_le_exp.mpr (by linarith)))

def lcInt {E : Set ℂ} (μ : ProbabilityMeasure E) (p : C(E,ℝ)) : ℝ := ∫ x, p x ∂(μ:Measure E)

theorem lc_cont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (p : C(X,ℝ)) :
    Integrable p μ := p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem lc_integral_joint {E : Set ℂ} [CompactSpace E] :
    Continuous (fun p : ProbabilityMeasure E × C(E,ℝ) => lcInt p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro μ
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,lcInt,lcInt,
        ←integral_sub (lc_cont_integrable _ p) (lc_cont_integrable _ q)]
    have h := norm_integral_le_of_norm_le_const (μ:=(μ:Measure E)) (f:=fun x => p x-q x)
      (C:=‖p-q‖) (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (p-q) x)
    simpa using h
  · intro p
    exact ProbabilityMeasure.continuous_integral_continuousMap p

def lcInner {E : Set ℂ} [CompactSpace E] (K : C(E×E,ℝ)) (x : E) : C(E,ℝ) :=
  ⟨fun y => K (x,y),K.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem lc_inner_cont {E : Set ℂ} [CompactSpace E] (K : C(E×E,ℝ)) :
    Continuous (lcInner K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact K.continuous

def lcIntegrated {E : Set ℂ} [CompactSpace E] (K : C(E×E,ℝ)) (μ : ProbabilityMeasure E) : C(E,ℝ) :=
  ⟨fun x => lcInt μ (lcInner K x),lc_integral_joint.comp (continuous_const.prodMk (lc_inner_cont K))⟩

theorem lc_integrated_cont {E : Set ℂ} [CompactSpace E] (K : C(E×E,ℝ)) :
    Continuous (lcIntegrated K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact lc_integral_joint.comp (continuous_fst.prodMk ((lc_inner_cont K).comp continuous_snd))

theorem lc_double_integral_cont {E : Set ℂ} [CompactSpace E] (K : C(E×E,ℝ)) :
    Continuous (fun μ : ProbabilityMeasure E => ∫ p, K p ∂((μ:Measure E).prod μ)) := by
  have h : (fun μ : ProbabilityMeasure E => ∫ p, K p ∂((μ:Measure E).prod μ)) =
      fun μ => lcInt μ (lcIntegrated K μ) := by
    funext μ
    exact integral_prod _ (lc_cont_integrable _ K)
  rw [h]
  exact lc_integral_joint.comp (continuous_id.prodMk (lc_integrated_cont K))

def lcKernel {E : Set ℂ} (M : ℝ) : C(E×E,ℝ) :=
  ⟨fun p => lcCut M p.1.val p.2.val,(lc_cut_cont M).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩

def lcTrunc {E : Set ℂ} (M : ℝ) (μ : ProbabilityMeasure E) : ℝ :=
    ∫ p : E×E, lcKernel M p ∂((μ:Measure E).prod μ)

def lcEnergy {E : Set ℂ} (μ : ProbabilityMeasure E) : EReal :=
    ⨅ n : ℕ, (lcTrunc n μ:EReal)

theorem lc_trunc_cont {E : Set ℂ} [CompactSpace E] (M : ℝ) :
    Continuous (lcTrunc (E:=E) M) := lc_double_integral_cont (lcKernel M)

theorem lc_trunc_antitone {E : Set ℂ} [CompactSpace E] (μ : ProbabilityMeasure E) :
    Antitone (fun M : ℝ => lcTrunc M μ) := by
  intro a b hab
  apply integral_mono (lc_cont_integrable _ (lcKernel b)) (lc_cont_integrable _ (lcKernel a))
  intro p
  exact lc_cut_antitone _ _ hab

/-- Math Workspace anchor: h-5d4d2ba706347277
任意非空复紧集上实际 Borel 概率测度，真实对数核的扩展实值能量及容量定义；截断核连续、双重积分对弱拓扑连续、M→∞ 非增到完整能量，I 弱上半连续，任意正原子导致负无穷。 -/
theorem lc_trunc_limit {E : Set ℂ} [CompactSpace E] (μ : ProbabilityMeasure E) :
    Tendsto (fun M : ℝ => (lcTrunc M μ:EReal)) atTop (𝓝 (lcEnergy μ)) := by
  have hanti : Antitone (fun M : ℝ => (lcTrunc M μ:EReal)) :=
    fun _ _ hab => EReal.coe_le_coe_iff.mpr (lc_trunc_antitone μ hab)
  have he : (⨅ M : ℝ, (lcTrunc M μ:EReal))=lcEnergy μ := by
    apply le_antisymm
    · exact le_iInf fun n => iInf_le _ (n:ℝ)
    · apply le_iInf
      intro M
      obtain ⟨n,hn⟩ := exists_nat_ge M
      exact (iInf_le (fun n : ℕ => (lcTrunc n μ:EReal)) n).trans (hanti hn)
  rw [←he]
  exact tendsto_atTop_iInf hanti

theorem lc_energy_usc {E : Set ℂ} [CompactSpace E] :
    UpperSemicontinuous (lcEnergy (E:=E)) := by
  apply upperSemicontinuous_iInf
  intro n
  exact (continuous_coe_real_ereal.comp (lc_trunc_cont n)).upperSemicontinuous

def lcLoss (L : ℝ) (z w : ℂ) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (L-lcCut n z w)

theorem lc_loss_diag {L : ℝ} (hL : 0≤L) (z : ℂ) : lcLoss L z z=⊤ := by
  apply le_antisymm le_top
  rw [←ENNReal.iSup_natCast]
  apply iSup_le
  intro n
  apply le_trans _ (le_iSup (fun n : ℕ => ENNReal.ofReal (L-lcCut n z z)) n)
  rw [lc_cut_diag]
  exact_mod_cast ENNReal.ofReal_le_ofReal (show (n:ℝ)≤L- -n by linarith)

theorem lc_loss_offdiag (L : ℝ) {z w : ℂ} (h : z≠w) :
    lcLoss L z w=ENNReal.ofReal (L-Real.log ‖z-w‖) := by
  apply le_antisymm
  · apply iSup_le
    intro n
    rw [lc_cut_eq_max _ h]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_max_left _ _) _)
  · obtain ⟨n,hn⟩ := exists_nat_ge (-Real.log ‖z-w‖)
    apply le_trans _ (le_iSup (fun n : ℕ => ENNReal.ofReal (L-lcCut n z w)) n)
    rw [lc_cut_eq_max _ h,max_eq_left (by linarith)]

theorem lc_loss_measurable {E : Set ℂ} (L : ℝ) :
    Measurable (fun p : E×E => lcLoss L p.1.val p.2.val) := by
  apply Measurable.iSup
  intro n
  exact ENNReal.continuous_ofReal.measurable.comp ((continuous_const.sub (lcKernel (E:=E) n).continuous).measurable)

def lcLossIntegral {E : Set ℂ} (L : ℝ) (μ : ProbabilityMeasure E) : ℝ≥0∞ :=
    ∫⁻ p : E×E, lcLoss L p.1.val p.2.val ∂((μ:Measure E).prod μ)

theorem lc_loss_integral_iSup {E : Set ℂ} [CompactSpace E] (L : ℝ) (hL : 0≤L)
    (hB : ∀ z w : E, ‖z.val-w.val‖≤Real.exp L) (μ : ProbabilityMeasure E) :
    lcLossIntegral L μ=⨆ n : ℕ, ENNReal.ofReal (L-lcTrunc n μ) := by
  unfold lcLossIntegral lcLoss
  rw [lintegral_iSup]
  · congr 1
    funext n
    have hnn : ∀ p : E×E, 0≤L-lcKernel (E:=E) n p := fun p =>
      sub_nonneg.mpr (lc_cut_upper _ _ (Nat.cast_nonneg _) hL (hB p.1 p.2))
    change (∫⁻ p : E×E, ENNReal.ofReal (((fun _ : E×E => L) - ⇑(lcKernel (E:=E) n)) p) ∂((μ:Measure E).prod μ)) = _
    rw [←ofReal_integral_eq_lintegral_ofReal
      ((integrable_const L).sub (lc_cont_integrable _ (lcKernel n))) (Eventually.of_forall hnn)]
    congr 1
    change (∫ p : E×E, L-lcKernel n p ∂((μ:Measure E).prod μ)) = _
    rw [integral_sub (integrable_const _) (lc_cont_integrable _ (lcKernel n))]
    simp [lcTrunc]
  · intro n
    exact ENNReal.continuous_ofReal.measurable.comp ((continuous_const.sub (lcKernel (E:=E) n).continuous).measurable)
  · intro a b hab p
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (lc_cut_antitone _ _ (by exact_mod_cast hab)) _)

theorem lc_loss_integral_energy {E : Set ℂ} [CompactSpace E] (L : ℝ) (hL : 0≤L)
    (hB : ∀ z w : E, ‖z.val-w.val‖≤Real.exp L) (μ : ProbabilityMeasure E) :
    lcEnergy μ=(L:EReal)-(lcLossIntegral L μ:EReal) := by
  have hle (n : ℕ) : lcTrunc n μ≤L := by
    have h := integral_mono (lc_cont_integrable ((μ:Measure E).prod μ) (lcKernel n))
        (integrable_const L) (fun p => lc_cut_upper _ _ (Nat.cast_nonneg _) hL (hB p.1 p.2))
    simpa [lcTrunc] using h
  have hanti : Antitone (fun n : ℕ => (lcTrunc n μ:EReal)) :=
    fun _ _ hab => EReal.coe_le_coe_iff.mpr (lc_trunc_antitone μ (by exact_mod_cast hab))
  have hmono : Monotone (fun n : ℕ => ENNReal.ofReal (L-lcTrunc n μ)) :=
    fun _ _ hab => ENNReal.ofReal_le_ofReal (sub_le_sub_left (lc_trunc_antitone μ (by exact_mod_cast hab)) _)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (L-lcTrunc n μ)) atTop (𝓝 (lcLossIntegral L μ)) :=
    (lc_loss_integral_iSup L hL hB μ) ▸ tendsto_atTop_iSup hmono
  have hcont : ContinuousAt (fun x : EReal => (L:EReal)-x) (lcLossIntegral L μ:EReal) := by
    have ha : ContinuousAt (fun p : EReal×EReal => p.1+p.2) ((L:EReal),-(lcLossIntegral L μ:EReal)) :=
      EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
    have hb : ContinuousAt (fun x : EReal => ((L:EReal),-x)) (lcLossIntegral L μ:EReal) := (continuous_const.prodMk continuous_neg).continuousAt
    change ContinuousAt (fun x : EReal => (L:EReal)+ -x) _
    exact ha.tendsto.comp hb.tendsto
  have hh := hcont.tendsto.comp (continuous_coe_ennreal_ereal.tendsto _ |>.comp hlim)
  have he (n : ℕ) : (L:EReal)-((ENNReal.ofReal (L-lcTrunc n μ)):EReal)=(lcTrunc n μ:EReal) := by
    rw [←EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (sub_nonneg.mpr (hle n)),←EReal.coe_sub]
    congr 1
    ring
  have hh' : Tendsto (fun n : ℕ => (lcTrunc n μ:EReal)) atTop (𝓝 ((L:EReal)-(lcLossIntegral L μ:EReal))) :=
    hh.congr he
  exact tendsto_nhds_unique (tendsto_atTop_iInf hanti) hh'

theorem lc_bounded_log {E : Set ℂ} (hE : IsCompact E) :
    ∃ L : ℝ,0≤L ∧ ∀ z w : E, ‖z.val-w.val‖≤Real.exp L := by
  obtain ⟨B,hB⟩ := hE.bddAbove_image continuous_norm.continuousOn
  let L := Real.log (max 1 (2*B))
  have hL : 0≤L := Real.log_nonneg (le_max_left _ _)
  refine ⟨L,hL,fun z w => ?_⟩
  dsimp [L]
  rw [Real.exp_log ((zero_lt_one).trans_le (le_max_left _ _))]
  exact (norm_sub_le _ _).trans ((add_le_add (hB ⟨z.val,z.property,rfl⟩) (hB ⟨w.val,w.property,rfl⟩)).trans (by linarith [le_max_right (1:ℝ) (2*B)]))

def lcCapacity (E : Set ℂ) : ℝ≥0∞ := EReal.exp (⨆ μ : ProbabilityMeasure E, lcEnergy μ)

def lcEquilibrium {E : Set ℂ} (μ : ProbabilityMeasure E) : Prop :=
    lcEnergy μ≠⊥ ∧ lcEnergy μ≠⊤ ∧ ∀ ν : ProbabilityMeasure E, lcEnergy ν≤lcEnergy μ

theorem lc_energy_upper {E : Set ℂ} [CompactSpace E] (L : ℝ) (hL : 0≤L)
    (hB : ∀ z w : E, ‖z.val-w.val‖≤Real.exp L) (μ : ProbabilityMeasure E) :
    lcEnergy μ≤(L:EReal) := by
  have h := integral_mono (lc_cont_integrable ((μ:Measure E).prod μ) (lcKernel 0))
        (integrable_const L) (fun p => lc_cut_upper _ _ le_rfl hL (hB p.1 p.2))
  exact (iInf_le (fun n : ℕ => (lcTrunc n μ:EReal)) 0).trans (EReal.coe_le_coe_iff.mpr (by simpa [lcTrunc] using h))

theorem lc_atom_energy {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (μ : ProbabilityMeasure E)
    (z : E) (h : (μ:Measure E) {z}≠0) : lcEnergy μ=⊥ := by
  obtain ⟨L,hL,hB⟩ := lc_bounded_log hE
  rw [lc_loss_integral_energy L hL hB μ]
  have htop : lcLossIntegral L μ=⊤ := by
    unfold lcLossIntegral
    apply lintegral_eq_top_of_measure_eq_top_ne_zero (lc_loss_measurable L).aemeasurable
    have hz : ({(z,z)} : Set (E×E))⊆{p | lcLoss L p.1.val p.2.val=⊤} := by
      intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact lc_loss_diag hL _
    have hmass : ((μ:Measure E).prod μ) {(z,z)}≠0 := by
      rw [←Set.singleton_prod_singleton,Measure.prod_prod]
      exact mul_ne_zero h h
    exact fun hc => hmass (measure_mono_null hz hc)
  rw [htop,EReal.coe_ennreal_top,EReal.sub_top]

theorem lc_countable_energy {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    (hc : E.Countable) (μ : ProbabilityMeasure E) : lcEnergy μ=⊥ := by
  letI : Countable E := hc.to_subtype
  by_contra h
  have hz : ∀ z : E, (μ:Measure E) {z}=0 := fun z => by
    by_contra hz
    exact h (lc_atom_energy hE μ z hz)
  have hh := measure_iUnion_null (μ:=(μ:Measure E)) (s:=fun z : E => {z}) hz
  have hu : (⋃ z : E, ({z}:Set E))=univ := by ext x; exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨x,rfl⟩⟩
  rw [hu,measure_univ] at hh
  exact one_ne_zero hh

/-- Math Workspace anchor: h-4640eccc159c1f6a
任意可数非空复紧集容量零，且实际无限可数紧集 {0}∪{1/(n+1)} 的每个固定正次数 d_n>0 但容量仍零。 -/
theorem lc_countable_capacity {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    (hc : E.Countable) : lcCapacity E=0 := by
  simp [lcCapacity,lc_countable_energy hE hc]

def lcSample {E : Set ℂ} (μ : ProbabilityMeasure E) (n : ℕ) : Measure (Fin n→E) :=
    Measure.pi (fun _ : Fin n => (μ:Measure E))

instance lcSampleProbability {E : Set ℂ} (μ : ProbabilityMeasure E) (n : ℕ) :
    IsProbabilityMeasure (lcSample μ n) := by unfold lcSample; infer_instance

theorem lc_sample_pair {E : Set ℂ} (μ : ProbabilityMeasure E) {n : ℕ} {i j : Fin n} (hij : i≠j) :
    Measure.map (fun z : Fin n→E => (z i,z j)) (lcSample μ n)=((μ:Measure E).prod μ) := by
  let ν := fun _ : Fin n => (μ:Measure E)
  have hI : iIndepFun (fun i (z : Fin n→E) => z i) (Measure.pi ν) :=
    iIndepFun_pi (μ:=ν) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp (hI.indepFun hij)
  rw [(measurePreserving_eval ν i).map_eq,(measurePreserving_eval ν j).map_eq] at h
  exact h

theorem lc_sample_pair_loss {E : Set ℂ} (μ : ProbabilityMeasure E) (L : ℝ)
    {n : ℕ} {i j : Fin n} (hij : i≠j) :
    ∫⁻ z : Fin n→E, lcLoss L (z i).val (z j).val ∂(lcSample μ n) = lcLossIntegral L μ := by
  rw [lcLossIntegral,←lc_sample_pair μ hij,
    lintegral_map (lc_loss_measurable L) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]

def lcPairLoss {E : Set ℂ} (L : ℝ) {n : ℕ} (z : Fin n→E) : ℝ≥0∞ :=
    ∑ i : Fin n, ∑ j∈Finset.univ.erase i, lcLoss L (z i).val (z j).val

set_option maxHeartbeats 1000000 in
theorem lc_pair_loss_expect {E : Set ℂ} (μ : ProbabilityMeasure E) (L : ℝ) (n : ℕ) :
    ∫⁻ z : Fin n→E, lcPairLoss L z ∂(lcSample μ n)=
      ((n*(n-1):ℕ):ℝ≥0∞)*lcLossIntegral L μ := by
  classical
  have hm (i j : Fin n) : Measurable (fun z : Fin n→E => lcLoss L (z i).val (z j).val) :=
    by
      have hj : Measurable (fun z : Fin n→E => (z i,z j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      change Measurable ((fun p : E×E => lcLoss L p.1.val p.2.val) ∘ (fun z : Fin n→E => (z i,z j)))
      exact (lc_loss_measurable (E:=E) L).comp hj
  change (∫⁻ z : Fin n→E, ∑ i : Fin n, ∑ j∈Finset.univ.erase i, lcLoss L (z i).val (z j).val ∂(lcSample μ n)) = _
  rw [lintegral_finset_sum]
  · have he (i : Fin n) :
        (∫⁻ z : Fin n→E, ∑ j∈Finset.univ.erase i, lcLoss L (z i).val (z j).val ∂(lcSample μ n))=
        (n-1:ℕ)*lcLossIntegral L μ := by
      rw [lintegral_finset_sum _ (fun j _ => hm i j)]
      calc
        _ = ∑ _j∈(Finset.univ : Finset (Fin n)).erase i, lcLossIntegral L μ := by
          apply Finset.sum_congr rfl
          intro j hj
          exact lc_sample_pair_loss μ L (Finset.ne_of_mem_erase hj).symm
        _ = _ := by rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
                         Fintype.card_fin,nsmul_eq_mul]
    simp_rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  · intro i _
    exact Finset.measurable_fun_sum _ fun j _ => hm i j

theorem lc_pair_loss_collision {E : Set ℂ} {L : ℝ} (hL : 0≤L) {n : ℕ} (z : Fin n→E)
    (h : ¬ Function.Injective (fun i => (z i).val)) : lcPairLoss L z=⊤ := by
  classical
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  have ht : lcLoss L (z i).val (z j).val=⊤ := by rw [hij]; exact lc_loss_diag hL _
  have h1 : lcLoss L (z i).val (z j).val≤∑ k∈Finset.univ.erase i,lcLoss L (z i).val (z k).val :=
    Finset.single_le_sum (f:=fun k => lcLoss L (z i).val (z k).val) (fun k _ => zero_le _) (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩)
  have h2 : (∑ k∈Finset.univ.erase i,lcLoss L (z i).val (z k).val)≤lcPairLoss L z :=
    Finset.single_le_sum (f:=fun k : Fin n => ∑ j∈Finset.univ.erase k, lcLoss L (z k).val (z j).val) (fun k _ => zero_le _) (Finset.mem_univ i)
  exact le_antisymm le_top (ht ▸ h1.trans h2)

theorem lc_pair_loss_injective {E : Set ℂ} {L : ℝ}
    (hB : ∀ z w : E, ‖z.val-w.val‖≤Real.exp L) {n : ℕ} (z : Fin n→E)
    (hi : Function.Injective (fun i => (z i).val)) :
    lcPairLoss L z=ENNReal.ofReal ((n:ℝ)*((n:ℝ)-1)*L - 2*Real.log (fkVand (fun i => (z i).val))) := by
  classical
  let v : Fin n→ℂ := fun i => (z i).val
  have hnon (i j : Fin n) (hij : j∈Finset.univ.erase i) : 0≤L-Real.log ‖v i-v j‖ := by
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (Finset.ne_of_mem_erase hij).symm))
    exact sub_nonneg.mpr ((Real.log_le_log hpos (hB (z i) (z j))).trans_eq (Real.log_exp L))
  have he (i : Fin n) :
      (∑ j∈Finset.univ.erase i,lcLoss L (v i) (v j)) =
        ENNReal.ofReal (∑ j∈Finset.univ.erase i,(L-Real.log ‖v i-v j‖)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (hnon i)]
    apply Finset.sum_congr rfl
    intro j hj
    exact lc_loss_offdiag _ (hi.ne (Finset.ne_of_mem_erase hj).symm)
  unfold lcPairLoss
  change (∑ i : Fin n,∑ j∈Finset.univ.erase i,lcLoss L (v i) (v j))=_
  simp_rw [he]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (hnon i))]
  congr 1
  have hpos : 0<fkVand v := (fk_vand_pos_iff _).mpr hi
  have hlog : (∑ i : Fin n, ∑ j∈Finset.univ.erase i,Real.log ‖v i-v j‖)= 2*Real.log (fkVand v) := by
    have h1 : (∏ i : Fin n,∏ j∈Finset.univ.erase i,‖v i-v j‖)=fkFull v := by
      rw [←fk_node_factor_fullprod]
      simp_rw [fk_node_factor_eval]
    have h2 (i : Fin n) : 0<∏ j∈Finset.univ.erase i,‖v i-v j‖ :=
      Finset.prod_pos (fun j hj => norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (Finset.ne_of_mem_erase hj).symm)))
    calc
      _ = ∑ i : Fin n, Real.log (∏ j∈Finset.univ.erase i,‖v i-v j‖) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.log_prod]
        intro j hj
        exact (norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (Finset.ne_of_mem_erase hj).symm))).ne'
      _ = _ := by rw [←Real.log_prod (fun i _ => (h2 i).ne'),h1,fk_full_square,Real.log_pow]; norm_num
  have hc : ∑ i : Fin n, ∑ _j∈Finset.univ.erase i,L = (n:ℝ)*((n:ℝ)-1)*L := by
    simp_rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    cases n with
    | zero => simp
    | succ n => rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
  simp_rw [Finset.sum_sub_distrib]
  rw [hc,hlog]

/-- Math Workspace anchor: h-44b040e11dbe43c6
任意非空复紧集、任意 n≥2 及任意真实 Borel 概率测度 I(μ)≤log d_n，若 d_n=0 则能量只能负无穷，容量≤d(E)。 -/
theorem lc_energy_bound {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    (μ : ProbabilityMeasure E) {n : ℕ} (hn : 2≤n) :
    lcEnergy μ≤ENNReal.log (ENNReal.ofReal (fkD E n)) := by
  classical
  letI : Nonempty E := nonempty_of_isProbabilityMeasure (μ:Measure E)
  have hne : E.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  obtain ⟨L,hL,hB⟩ := lc_bounded_log hE
  rw [lc_loss_integral_energy L hL hB μ]
  by_cases hf : lcLossIntegral L μ=⊤
  · rw [hf,EReal.coe_ennreal_top,EReal.sub_top]
    exact bot_le
  have hExp := lc_pair_loss_expect μ L n
  have hV : 0<fkV E n := by
    by_contra! h
    have hzero : fkV E n=0 := le_antisymm h (fk_v_nonneg hE hne n)
    obtain ⟨_,_,hm⟩ := fk_v_max hE hne n
    have hAll (z : Fin n→E) : lcPairLoss L z=⊤ := by
      apply lc_pair_loss_collision hL
      intro hi
      have hp := (fk_vand_pos_iff _).mpr hi
      linarith [hm z]
    simp_rw [hAll,lintegral_const,measure_univ,mul_one] at hExp
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) hExp.symm
  have hdn : 0<fkD E n := Real.rpow_pos_of_pos hV _
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hN : 0<(n:ℝ)*((n:ℝ)-1) := mul_pos hn0 (sub_pos.mpr hn1)
  have hlog : ((n:ℝ)*((n:ℝ)-1))*Real.log (fkD E n)=2*Real.log (fkV E n) := by
    rw [fkD,Real.log_rpow hV]
    field_simp [hn0.ne',sub_ne_zero.mpr hn1.ne']
  obtain ⟨_,_,hm⟩ := fk_v_max hE hne n
  have hpoint (z : Fin n→E) :
      ENNReal.ofReal ((n:ℝ)*((n:ℝ)-1)*(L-Real.log (fkD E n)))≤lcPairLoss L z := by
    by_cases hi : Function.Injective (fun i => (z i).val)
    · rw [lc_pair_loss_injective hB z hi]
      apply ENNReal.ofReal_le_ofReal
      have hb := Real.log_le_log ((fk_vand_pos_iff _).mpr hi) (hm z)
      nlinarith
    · rw [lc_pair_loss_collision hL z hi]
      exact le_top
  have hh := lintegral_mono (μ:=lcSample μ n) hpoint
  rw [lintegral_const,measure_univ,mul_one,hExp] at hh
  have hnN : ((n*(n-1):ℕ):ℝ)=((n:ℝ)*((n:ℝ)-1)) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf)).mp hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,hnN] at hreal
  rw [←EReal.coe_ennreal_toReal hf,←EReal.coe_sub,ENNReal.log_ofReal_of_pos hdn,EReal.coe_le_coe_iff]
  by_contra! h
  have hh := mul_pos hN (show 0<(L-Real.log (fkD E n))-(lcLossIntegral L μ).toReal by linarith)
  nlinarith

theorem lc_capacity_dn {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    {n : ℕ} (hn : 2≤n) : lcCapacity E≤ENNReal.ofReal (fkD E n) := by
  unfold lcCapacity
  rw [←ENNReal.exp_log (ENNReal.ofReal (fkD E n))]
  exact EReal.expOrderIso.monotone (iSup_le (fun μ => lc_energy_bound hE μ hn))

theorem lc_capacity_le {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    (hne : E.Nonempty) : lcCapacity E≤ENNReal.ofReal (fkDiameter E) := by
  have ht := ENNReal.continuous_ofReal.tendsto _ |>.comp (fk_d_tendsto hE hne)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall (fun n => lc_capacity_dn hE (n:=n+2) (by omega)))

theorem lc_energy_le_log_diameter {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    (hne : E.Nonempty) (μ : ProbabilityMeasure E) :
    lcEnergy μ≤ENNReal.log (ENNReal.ofReal (fkDiameter E)) := by
  have h := (ENNReal.logOrderIso.monotone (lc_capacity_le hE hne))
  change ENNReal.log (lcCapacity E) ≤ ENNReal.log (ENNReal.ofReal (fkDiameter E)) at h
  rw [lcCapacity,EReal.log_exp] at h
  exact (le_iSup lcEnergy μ).trans h

def lcEmpirical {E : Set ℂ} {n : ℕ} (hn : 0<n) (z : Fin n→E) : ProbabilityMeasure E :=
  ⟨(n:ℝ≥0∞)⁻¹ • Measure.sum (fun i : Fin n => Measure.dirac (z i)),⟨by
      rw [Measure.smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
      simp [ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)]⟩⟩

theorem lc_empirical_prod {E : Set ℂ} {n : ℕ} (hn : 0<n) (z : Fin n→E) :
    ((lcEmpirical hn z:ProbabilityMeasure E):Measure E).prod (lcEmpirical hn z:Measure E) =
      ((n:ℝ≥0∞)⁻¹*(n:ℝ≥0∞)⁻¹) • Measure.sum (fun p : Fin n×Fin n => Measure.dirac (z p.1,z p.2)) := by
  change ((n:ℝ≥0∞)⁻¹ • Measure.sum (fun i : Fin n => Measure.dirac (z i))).prod
      ((n:ℝ≥0∞)⁻¹ • Measure.sum (fun i : Fin n => Measure.dirac (z i))) = _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.prod_sum]
  simp_rw [Measure.dirac_prod_dirac]

theorem lc_empirical_trunc {E : Set ℂ} [CompactSpace E] {n : ℕ} (hn : 0<n)
    (z : Fin n→E) (M : ℝ) :
    lcTrunc M (lcEmpirical hn z)=
      ((n:ℝ)⁻¹)^2 * ∑ i : Fin n, ∑ j : Fin n,lcCut M (z i).val (z j).val := by
  rw [lcTrunc,lc_empirical_prod hn z,integral_smul_measure,Measure.sum_fintype,
    integral_finset_sum_measure]
  · simp_rw [integral_dirac,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,pow_two]
    rw [Fintype.sum_prod_type]
    rfl
  · intro i _
    exact integrable_dirac (f:=fun p : E×E => lcKernel (E:=E) M p) (by simp)

theorem lc_empirical_atomic {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    {n : ℕ} (hn : 0<n) (z : Fin n→E) : lcEnergy (lcEmpirical hn z)=⊥ := by
  let i : Fin n := ⟨0,hn⟩
  apply lc_atom_energy hE _ (z i)
  change ((n:ℝ≥0∞)⁻¹ • Measure.sum (fun j : Fin n => Measure.dirac (z j))) {z i} ≠ 0
  rw [Measure.smul_apply,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
  apply mul_ne_zero
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  · intro h
    have h' := Finset.single_le_sum (fun j _ => zero_le (Measure.dirac (z j) {z i})) (Finset.mem_univ i)
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton _),h] at h'
    exact (by norm_num : ¬ (1:ℝ≥0∞)≤0) h'

theorem lc_offdiag_log {n : ℕ} (v : Fin n→ℂ) (hi : Function.Injective v) :
    (∑ i : Fin n,∑ j∈Finset.univ.erase i,Real.log ‖v i-v j‖)=2*Real.log (fkVand v) := by
  have h1 : (∏ i : Fin n,∏ j∈Finset.univ.erase i,‖v i-v j‖)=fkFull v := by
    rw [←fk_node_factor_fullprod]
    simp_rw [fk_node_factor_eval]
  have h2 (i : Fin n) : 0<∏ j∈Finset.univ.erase i,‖v i-v j‖ :=
    Finset.prod_pos (fun j hj => norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (Finset.ne_of_mem_erase hj).symm)))
  calc
    _ = ∑ i : Fin n, Real.log (∏ j∈Finset.univ.erase i,‖v i-v j‖) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.log_prod]
      intro j hj
      exact (norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (Finset.ne_of_mem_erase hj).symm))).ne'
    _ = _ := by rw [←Real.log_prod (fun i _ => (h2 i).ne'),h1,fk_full_square,Real.log_pow]; norm_num

def lcDiscrete {E : Set ℂ} {n : ℕ} (z : Fin n→E) : ℝ :=
    2*Real.log (fkVand (fun i => (z i).val))/((n:ℝ)*((n:ℝ)-1))

theorem lc_empirical_trunc_lower {E : Set ℂ} [CompactSpace E] {n : ℕ} (hn : 2≤n)
    (z : Fin n→E) (hi : Function.Injective (fun i => (z i).val)) (M : ℝ) :
    ((n:ℝ)-1)/n * lcDiscrete z-M/n≤lcTrunc M (lcEmpirical (by omega : 0<n) z) := by
  rw [lc_empirical_trunc]
  have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  let v : Fin n→ℂ := fun i => (z i).val
  have hh (i : Fin n) :
      (∑ j∈Finset.univ.erase i,Real.log ‖v i-v j‖)-M≤∑ j : Fin n,lcCut M (v i) (v j) := by
    have h := Finset.sum_le_sum (s:=Finset.univ.erase i) (f:=fun j => Real.log ‖v i-v j‖)
      (g:=fun j => lcCut M (v i) (v j)) (fun j hj => by
        change Real.log ‖v i-v j‖≤lcCut M (v i) (v j)
        rw [lc_cut_eq_max _ (hi.ne (Finset.ne_of_mem_erase hj).symm)]
        exact le_max_left _ _)
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),lc_cut_diag]
    linarith
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun i _ => hh i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    lc_offdiag_log v hi] at h
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ)⁻¹)
  apply le_trans _ h'
  rw [lcDiscrete]
  change ((n:ℝ)-1)/n*(2*Real.log (fkVand v)/((n:ℝ)*((n:ℝ)-1)))-M/n≤_
  field_simp [h0.ne',sub_ne_zero.mpr h1.ne']
  ring_nf
  rfl

theorem lc_fekete_discrete {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty)
    {n : ℕ} (hn : 2≤n) (hD : 0<fkDiameter E) (z : Fin n→E)
    (hz : fkVand (fun i => (z i).val)=fkV E n) :
    Function.Injective (fun i => (z i).val) ∧ lcDiscrete z=Real.log (fkD E n) := by
  have hd : fkDiameter E≤fkD E n := by
    have hb : BddBelow (Set.range (fun n : ℕ => fkD E (n+2))) :=
      ⟨0,by rintro _ ⟨k,rfl⟩; exact fk_d_nonneg hE hne _⟩
    exact csInf_le hb ⟨n-2,by change fkD E (n-2+2)=fkD E n; rw [Nat.sub_add_cancel hn]⟩
  have hV : 0<fkV E n := by
    by_contra! h
    have he := le_antisymm h (fk_v_nonneg hE hne n)
    have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have h' : fkD E n=0 := by
      rw [fkD,he,Real.zero_rpow (div_pos (by norm_num) (mul_pos h0 (sub_pos.mpr h1))).ne']
    linarith
  refine ⟨(fk_vand_pos_iff _).mp (hz.symm ▸ hV),?_⟩
  rw [lcDiscrete,hz,fkD,Real.log_rpow hV]
  ring

theorem lc_weak_limit_equilibrium {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    (hne : E.Nonempty) (hD : 0<fkDiameter E) (z : ∀ n : ℕ, Fin (n+2)→E)
    (hi : ∀ n, Function.Injective (fun i => (z n i).val))
    (hd : Tendsto (fun n => lcDiscrete (z n)) atTop (𝓝 (Real.log (fkDiameter E))))
    (φ : ℕ→ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure E)
    (hμ : Tendsto (fun n => lcEmpirical (by omega : 0<φ n+2) (z (φ n))) atTop (𝓝 μ)) :
    lcEnergy μ=(Real.log (fkDiameter E):EReal) ∧ lcEquilibrium μ := by
  have hcast : Tendsto (fun n : ℕ => ((φ n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((fk_shift_nat 2).comp hφ)
  have hinv : Tendsto (fun n : ℕ => (((φ n+2:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hcoef : Tendsto (fun n : ℕ => (((φ n+2:ℕ):ℝ)-1)/((φ n+2:ℕ):ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1-((φ n+2:ℕ):ℝ)⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hinv (a:=1)
    apply h.congr
    intro n
    have hne' : ((φ n+2:ℕ):ℝ)≠0 := by positivity
    field_simp
  have hlow (M : ℝ) : Real.log (fkDiameter E)≤lcTrunc M μ := by
    have ht : Tendsto (fun n : ℕ => (((φ n+2:ℕ):ℝ)-1)/((φ n+2:ℕ):ℝ) * lcDiscrete (z (φ n)) - M/((φ n+2:ℕ):ℝ))
         atTop (𝓝 (Real.log (fkDiameter E))) := by
      simpa [div_eq_mul_inv] using ((hcoef.mul (hd.comp hφ)).sub (tendsto_const_nhds.mul hinv (a:=M)))
    exact le_of_tendsto_of_tendsto ht ((lc_trunc_cont M).tendsto μ |>.comp hμ)
      (Eventually.of_forall fun n => lc_empirical_trunc_lower (by omega) (z (φ n)) (hi _) M)
  have hlow' : (Real.log (fkDiameter E):EReal)≤lcEnergy μ :=
    le_iInf fun n => EReal.coe_le_coe_iff.mpr (hlow n)
  have hupper := lc_energy_le_log_diameter hE hne μ
  rw [ENNReal.log_ofReal_of_pos hD] at hupper
  have he := le_antisymm hupper hlow'
  refine ⟨he,?_⟩
  refine ⟨he ▸ EReal.coe_ne_bot _,he ▸ EReal.coe_ne_top _,?_⟩
  intro ν
  rw [he]
  simpa [ENNReal.log_ofReal_of_pos hD] using lc_energy_le_log_diameter hE hne ν

theorem lc_fekete_sequence {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty)
    (hD : 0<fkDiameter E) (z : ∀ n : ℕ, Fin (n+2)→E)
    (hz : ∀ n, fkVand (fun i => (z n i).val)=fkV E (n+2)) :
    (∃ φ : ℕ→ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure E,
      Tendsto (fun n => lcEmpirical (by omega : 0<φ n+2) (z (φ n))) atTop (𝓝 μ) ∧ lcEquilibrium μ)
    ∧ (∀ φ : ℕ→ℕ, Tendsto φ atTop atTop → ∀ μ : ProbabilityMeasure E,
      Tendsto (fun n => lcEmpirical (by omega : 0<φ n+2) (z (φ n))) atTop (𝓝 μ) → lcEquilibrium μ) := by
  have h := fun n => lc_fekete_discrete hE hne (n:=n+2) (by omega) hD (z n) (hz n)
  have hconv : Tendsto (fun n => lcDiscrete (z n)) atTop (𝓝 (Real.log (fkDiameter E))) := by
    have ht := (Real.continuousAt_log hD.ne').tendsto.comp (fk_d_tendsto hE hne)
    exact ht.congr (fun n => (h n).2.symm)
  have hall (φ : ℕ→ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure E)
      (hμ : Tendsto (fun n => lcEmpirical (by omega : 0<φ n+2) (z (φ n))) atTop (𝓝 μ)) :
      lcEquilibrium μ := (lc_weak_limit_equilibrium hE hne hD z (fun n => (h n).1) hconv φ hφ μ hμ).2
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun n => lcEmpirical (by omega : 0<n+2) (z n))
  exact ⟨⟨φ,hφ,μ,hlim,hall φ hφ.tendsto_atTop μ hlim⟩,hall⟩

/-- Math Workspace anchor: h-3f85a747762fd4bb
任意非空真实复紧集 cap(E)=d(E)=t(E)，正容量时任意 Fekete 经验测度序列有弱收敛子列；所有弱极限是平衡测度；任意归一对数距离平均趋 log d(E) 的近似点组同样成立。 -/
theorem lc_capacity_eq_diameter {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty) :
    lcCapacity E=ENNReal.ofReal (fkDiameter E) ∧ fkDiameter E=fkCheb E := by
  refine ⟨le_antisymm (lc_capacity_le hE hne) ?_,(fk_diam_eq_cheb hE hne).1⟩
  rcases eq_or_lt_of_le (fk_diam_nonneg hE hne) with h|hD
  · rw [←h,ENNReal.ofReal_zero]; exact zero_le _
  · choose z hz _ using (fun n : ℕ => fk_v_max hE hne (n+2))
    obtain ⟨⟨φ,hφ,μ,hlim,hEq⟩,_⟩ := lc_fekete_sequence hE hne hD z hz
    have hh := fun n => lc_fekete_discrete hE hne (n:=n+2) (by omega) hD (z n) (hz n)
    have hd : Tendsto (fun n => lcDiscrete (z n)) atTop (𝓝 (Real.log (fkDiameter E))) :=
      ((Real.continuousAt_log hD.ne').tendsto.comp (fk_d_tendsto hE hne)).congr (fun n => (hh n).2.symm)
    have he := (lc_weak_limit_equilibrium hE hne hD z (fun n => (hh n).1) hd φ hφ.tendsto_atTop μ hlim).1
    have hsup : lcEnergy μ≤⨆ ν : ProbabilityMeasure E,lcEnergy ν := le_iSup _ _
    unfold lcCapacity
    rw [he] at hsup
    have h := EReal.expOrderIso.monotone hsup
    change EReal.exp ↑(Real.log (fkDiameter E))≤_ at h
    rw [EReal.exp_coe,Real.exp_log hD] at h
    exact h

def lcAngle : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi)),⟨by
    rw [Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,sub_zero,smul_eq_mul,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]⟩⟩

theorem lc_angle_circle_average (f : ℂ→ℝ) (R : ℝ) :
    (∫ θ, f (circleMap 0 R θ) ∂(lcAngle:Measure ℝ))=Real.circleAverage f 0 R := by
  rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity)]
  change (∫ θ, f (circleMap 0 R θ) ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi))))=_
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity)]

theorem lc_angle_no_atom {R : ℝ} (hR : 0<R) (x : ℂ) :
    (lcAngle:Measure ℝ) {θ | circleMap 0 R θ=x}=0 := by
  have hm : MeasurableSet {θ : ℝ | circleMap 0 R θ=x} :=
    isClosed_singleton.preimage (by fun_prop) |>.measurableSet
  have hi : (Ioc 0 (2*Real.pi)).InjOn (circleMap 0 R) := by
    have h := injOn_circleMap_of_abs_sub_le (a:=0) (b:=2*Real.pi) (c:=0) hR.ne' (by rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)])
    simpa [Set.uIoc, min_eq_left (by positivity : (0:ℝ)≤2*Real.pi),max_eq_right (by positivity : (0:ℝ)≤2*Real.pi)] using h
  have hs : ({θ : ℝ | circleMap 0 R θ=x}∩Ioc 0 (2*Real.pi)).Subsingleton := by
    intro a ha b hb
    exact hi ha.2 hb.2 (ha.1.trans hb.1.symm)
  change ((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi))) _ = _
  rw [Measure.smul_apply,Measure.restrict_apply hm,hs.countable.measure_zero,smul_zero]

theorem lc_angle_log_integrable (R : ℝ) (x : ℂ) :
    Integrable (fun θ : ℝ => Real.log ‖circleMap 0 R θ-x‖) (lcAngle:Measure ℝ) := by
  have h := circleIntegrable_log_norm_sub_const (c:=0) (a:=x) R
  change IntervalIntegrable (fun θ : ℝ => Real.log ‖circleMap 0 R θ-x‖) volume 0 (2*Real.pi) at h
  have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp h
  exact h'.smul_measure (by
    apply ENNReal.inv_ne_top.mpr
    positivity)

def lcCircleParam {E : Set ℂ} (R : ℝ) (hR : 0<R) (hC : fkCircle R⊆E) (θ : ℝ) : E :=
  ⟨circleMap 0 R θ,hC (circleMap_mem_sphere 0 hR.le θ)⟩

theorem lc_circle_param_cont {E : Set ℂ} {R : ℝ} (hR : 0<R) (hC : fkCircle R⊆E) :
    Continuous (lcCircleParam R hR hC) :=
  Continuous.subtype_mk (by fun_prop) _

def lcUniformCircle {E : Set ℂ} (R : ℝ) (hR : 0<R) (hC : fkCircle R⊆E) : ProbabilityMeasure E :=
    lcAngle.map (lc_circle_param_cont hR hC).measurable.aemeasurable

theorem lc_circle_loss_inner {E : Set ℂ} {R L : ℝ} (hR : 0<R) (hC : fkCircle R⊆E)
    (hD : E⊆fkDisk R) (_hL : 0≤L) (hB : ∀ z w : E, ‖z.val-w.val‖≤Real.exp L)
    (z : E) :
    ∫⁻ w : E, lcLoss L z.val w.val ∂(lcUniformCircle R hR hC:Measure E) = ENNReal.ofReal (L-Real.log R) := by
  have hparam := (lc_circle_param_cont hR hC).measurable
  rw [lcUniformCircle,ProbabilityMeasure.toMeasure_map,lintegral_map]
  · have hAE : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), circleMap 0 R θ≠z.val := by
      rw [ae_iff]
      simpa using lc_angle_no_atom hR z.val
    have hAE' : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ),
        lcLoss L z.val (lcCircleParam R hR hC θ).val = ENNReal.ofReal (L-Real.log ‖circleMap 0 R θ-z.val‖) := by
      filter_upwards [hAE] with θ hθ
      rw [lcCircleParam,lc_loss_offdiag L hθ.symm,norm_sub_rev]
    rw [lintegral_congr_ae hAE']
    have hi := lc_angle_log_integrable R z.val
    have hnn : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), 0≤L-Real.log ‖circleMap 0 R θ-z.val‖ := by
      filter_upwards [hAE] with θ hθ
      exact sub_nonneg.mpr ((Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))
        (hB (lcCircleParam R hR hC θ) z)).trans_eq (Real.log_exp L))
    change (∫⁻ θ : ℝ, ENNReal.ofReal (((fun _ : ℝ => L) - fun t => Real.log ‖circleMap 0 R t-z.val‖) θ) ∂(lcAngle:Measure ℝ)) = _
    rw [←ofReal_integral_eq_lintegral_ofReal ((integrable_const L).sub hi) hnn]
    congr 1
    change (∫ θ, L-Real.log ‖circleMap 0 R θ-z.val‖ ∂(lcAngle:Measure ℝ))=_
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      lc_angle_circle_average (fun x => Real.log ‖x-z.val‖) R,
      circleAverage_log_norm_sub_const_of_mem_closedBall]
    simpa [abs_of_pos hR,Metric.mem_closedBall,dist_zero_right] using fk_disk_mem.mp (hD z.property)
  · change Measurable ((fun p : E×E => lcLoss L p.1.val p.2.val) ∘ (fun w : E => (z,w)))
    exact (lc_loss_measurable (E:=E) L).comp (measurable_const.prodMk measurable_id)
  · exact hparam

theorem lc_uniform_circle_energy {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    {R : ℝ} (hR : 0<R) (hC : fkCircle R⊆E) (hD : E⊆fkDisk R) :
    lcEnergy (lcUniformCircle R hR hC)=(Real.log R:EReal) := by
  obtain ⟨L,hL,hB⟩ := lc_bounded_log hE
  let μ := lcUniformCircle R hR hC
  rw [lc_loss_integral_energy L hL hB μ,lcLossIntegral,
    lintegral_prod _ (lc_loss_measurable L).aemeasurable]
  have he (z : E) : (∫⁻ w : E, lcLoss L z.val w.val ∂(μ:Measure E)) = ENNReal.ofReal (L-Real.log R) := lc_circle_loss_inner hR hC hD hL hB z
  change (L:EReal)-((∫⁻ z : E, ∫⁻ w : E,lcLoss L z.val w.val ∂(μ:Measure E) ∂(μ:Measure E)):EReal)=_
  simp_rw [he]
  rw [lintegral_const,measure_univ,mul_one]
  have hn : 0≤L-Real.log R := by
    have hdist := hB (⟨(R:ℂ),hC (fk_circle_mem.mpr (by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]))⟩ : E)
      (⟨-(R:ℂ),hC (fk_circle_mem.mpr (by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]))⟩ : E)
    have h2 : ‖(R:ℂ)- -(R:ℂ)‖=2*R := by
      rw [sub_neg_eq_add,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      ring
    have hR' : R≤Real.exp L := by
      change ‖(R:ℂ)- -(R:ℂ)‖≤Real.exp L at hdist
      rw [h2] at hdist
      linarith
    exact sub_nonneg.mpr ((Real.log_le_log hR hR').trans_eq (Real.log_exp L))
  rw [←EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hn,←EReal.coe_sub]
  congr 1
  ring

/-- Math Workspace anchor: h-75d972dfd0b3629a
实际角度均匀概率推前到任意正半径圆周，圆周及圆盘上的能量恰为 log R，均匀外圆周概率在两域都是平衡测度、容量均为 R。 -/
theorem lc_circle_disk_equilibrium {R : ℝ} (hR : 0<R) :
    let μ := lcUniformCircle R hR (E:=fkCircle R) Subset.rfl
    let ν := lcUniformCircle R hR (E:=fkDisk R) (fk_circle_subset_disk R)
    lcEnergy μ=(Real.log R:EReal) ∧ lcEquilibrium μ ∧
      lcEnergy ν=(Real.log R:EReal) ∧ lcEquilibrium ν ∧
      lcCapacity (fkCircle R)=ENNReal.ofReal R ∧ lcCapacity (fkDisk R)=ENNReal.ofReal R := by
  dsimp only
  let μ := lcUniformCircle R hR (E:=fkCircle R) Subset.rfl
  let ν := lcUniformCircle R hR (E:=fkDisk R) (fk_circle_subset_disk R)
  have hc := lc_uniform_circle_energy (fk_circle_compact R) hR Subset.rfl (fk_circle_subset_disk R)
  have hd := lc_uniform_circle_energy (fk_disk_compact R) hR (fk_circle_subset_disk R) Subset.rfl
  have hEq {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty)
      (hdiam : fkDiameter E=R) (p : ProbabilityMeasure E) (hp : lcEnergy p=↑(Real.log R)) : lcEquilibrium p := by
    refine ⟨hp ▸ EReal.coe_ne_bot _,hp ▸ EReal.coe_ne_top _,fun q => ?_⟩
    rw [hp]
    have h := lc_energy_le_log_diameter hE hne q
    rwa [hdiam,ENNReal.log_ofReal_of_pos hR] at h
  refine ⟨hc,hEq (fk_circle_compact _) (fk_circle_nonempty hR.le) (fk_circle_diameter hR) μ hc,
    hd,hEq (fk_disk_compact _) (fk_disk_nonempty hR.le) (fk_disk_diameter hR) ν hd,?_,?_⟩
  · rw [(lc_capacity_eq_diameter (fk_circle_compact _) (fk_circle_nonempty hR.le)).1,fk_circle_diameter hR]
  · rw [(lc_capacity_eq_diameter (fk_disk_compact _) (fk_disk_nonempty hR.le)).1,fk_disk_diameter hR]

theorem lc_cut_scale {r : ℝ} (hr : 0<r) (M : ℝ) {z w z' w' : ℂ}
    (hd : ‖z'-w'‖=r*‖z-w‖) :
    lcCut M z' w'=Real.log r+lcCut (M+Real.log r) z w := by
  unfold lcCut
  rw [hd]
  have he : Real.exp (-M)=r*Real.exp (-(M+Real.log r)) := by
    rw [neg_add,Real.exp_add,Real.exp_neg M,Real.exp_neg (Real.log r),Real.exp_log hr]
    field_simp
  rw [he,←mul_max_of_nonneg _ _ hr.le,Real.log_mul hr.ne' ((Real.exp_pos _).trans_le (le_max_right _ _)).ne']

theorem lc_map_trunc_scale {E F : Set ℂ} [CompactSpace E] [CompactSpace F]
    (f : E→F) (hf : Continuous f) {r : ℝ} (hr : 0<r)
    (hd : ∀ z w : E, ‖(f z).val-(f w).val‖=r*‖z.val-w.val‖)
    (μ : ProbabilityMeasure E) (M : ℝ) :
    lcTrunc M (μ.map hf.measurable.aemeasurable)=Real.log r+lcTrunc (M+Real.log r) μ := by
  rw [lcTrunc,ProbabilityMeasure.toMeasure_map,Measure.map_prod_map _ _ hf.measurable hf.measurable,
    integral_map (hf.measurable.prodMap hf.measurable).aemeasurable (lcKernel M).continuous.aestronglyMeasurable]
  have he : (fun p : E×E => lcKernel (E:=F) M (Prod.map f f p)) =
      fun p => Real.log r + lcKernel (E:=E) (M+Real.log r) p := by
    funext p
    exact lc_cut_scale hr M (hd p.1 p.2)
  rw [he,integral_add (integrable_const _) (lc_cont_integrable _ (lcKernel _))]
  simp [lcTrunc]

theorem lc_map_energy_scale {E F : Set ℂ} [CompactSpace E] [CompactSpace F]
    (f : E→F) (hf : Continuous f) {r : ℝ} (hr : 0<r)
    (hd : ∀ z w : E, ‖(f z).val-(f w).val‖=r*‖z.val-w.val‖)
    (μ : ProbabilityMeasure E) :
    lcEnergy (μ.map hf.measurable.aemeasurable)=(Real.log r:EReal)+lcEnergy μ := by
  have ht := (lc_trunc_limit μ).comp (tendsto_atTop_add_const_right atTop (Real.log r) tendsto_id)
  have ha : ContinuousAt (fun p : EReal×EReal => p.1+p.2) ((Real.log r:EReal),lcEnergy μ) :=
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
  have hc : Tendsto (fun M : ℝ => (Real.log r:EReal)+(lcTrunc (M+Real.log r) μ:EReal))
        atTop (𝓝 ((Real.log r:EReal)+lcEnergy μ)) :=
    ha.tendsto.comp (tendsto_const_nhds.prodMk_nhds ht)
  have he (M : ℝ) : (Real.log r:EReal)+(lcTrunc (M+Real.log r) μ:EReal) =
      (lcTrunc M (μ.map hf.measurable.aemeasurable):EReal) := by
    rw [←EReal.coe_add,lc_map_trunc_scale f hf hr hd]
  exact tendsto_nhds_unique (lc_trunc_limit _) (hc.congr he)

def lcSimForward (E : Set ℂ) (a b : ℂ) (z : E) : fkSimilarity a b E :=
  ⟨a+b*z.val,⟨z.val,z.property,rfl⟩⟩

theorem lc_sim_forward_cont (E : Set ℂ) (a b : ℂ) : Continuous (lcSimForward E a b) :=
    Continuous.subtype_mk (continuous_const.add (continuous_const.mul continuous_subtype_val)) _

def lcSimInverse (E : Set ℂ) (a b : ℂ) (hb : b≠0) (w : fkSimilarity a b E) : E :=
  ⟨b⁻¹*(w.val-a),by
    obtain ⟨z,hz,he⟩ := w.property
    rw [←he,add_sub_cancel_left,←mul_assoc,inv_mul_cancel₀ hb,one_mul]
    exact hz⟩

theorem lc_sim_inverse_cont (E : Set ℂ) (a b : ℂ) (hb : b≠0) :
    Continuous (lcSimInverse E a b hb) :=
    Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.sub continuous_const)) _

theorem lc_sim_inverse_forward (E : Set ℂ) (a b : ℂ) (hb : b≠0) (z : E) :
    lcSimInverse E a b hb (lcSimForward E a b z)=z := by
  apply Subtype.ext
  simp [lcSimInverse,lcSimForward,hb]

theorem lc_sim_forward_inverse (E : Set ℂ) (a b : ℂ) (hb : b≠0) (z : fkSimilarity a b E) :
    lcSimForward E a b (lcSimInverse E a b hb z)=z := by
  apply Subtype.ext
  simp [lcSimInverse,lcSimForward,hb]

theorem lc_sim_push_energy {E : Set ℂ} [CompactSpace E] (a b : ℂ)
    [CompactSpace (fkSimilarity a b E)] (hb : b≠0) (μ : ProbabilityMeasure E) :
    lcEnergy (μ.map (lc_sim_forward_cont E a b).measurable.aemeasurable) =
      (Real.log ‖b‖:EReal)+lcEnergy μ := by
  apply lc_map_energy_scale (lcSimForward E a b) (lc_sim_forward_cont E a b) (norm_pos_iff.mpr hb)
  intro z w
  change ‖a+b*z.val-(a+b*w.val)‖=_
  rw [show a+b*z.val-(a+b*w.val)=b*(z.val-w.val) by ring,norm_mul]

theorem lc_sim_push_surj {E : Set ℂ} (a b : ℂ) (hb : b≠0) :
    Function.Surjective (fun μ : ProbabilityMeasure E =>
      μ.map (lc_sim_forward_cont E a b).measurable.aemeasurable) := by
  intro ν
  let μ := ν.map (lc_sim_inverse_cont E a b hb).measurable.aemeasurable
  refine ⟨μ,?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,μ,Measure.map_map (lc_sim_forward_cont E a b).measurable
      (lc_sim_inverse_cont E a b hb).measurable]
  have he : lcSimForward E a b ∘ lcSimInverse E a b hb=id := funext (lc_sim_forward_inverse E a b hb)
  rw [he,Measure.map_id]

theorem lc_sim_equilibrium {E : Set ℂ} [CompactSpace E] (a b : ℂ)
    [CompactSpace (fkSimilarity a b E)] (hb : b≠0) (μ : ProbabilityMeasure E)
    (hμ : lcEquilibrium μ) :
    lcEquilibrium (μ.map (lc_sim_forward_cont E a b).measurable.aemeasurable) := by
  have he := lc_sim_push_energy a b hb μ
  obtain ⟨hbot,htop,hmax⟩ := hμ
  lift lcEnergy μ to ℝ using ⟨htop,hbot⟩ with u hu
  refine ⟨?_,?_,?_⟩
  · rw [he,←EReal.coe_add]
    exact EReal.coe_ne_bot _
  · rw [he,←EReal.coe_add]
    exact EReal.coe_ne_top _
  · intro ν
    obtain ⟨ρ,rfl⟩ := lc_sim_push_surj a b hb ν
    rw [lc_sim_push_energy a b hb ρ,he]
    exact add_le_add_right (hmax ρ) _

theorem lc_sim_capacity {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty)
    (a b : ℂ) [CompactSpace (fkSimilarity a b E)] (hb : b≠0) (hD : 0<fkDiameter E) :
    lcCapacity (fkSimilarity a b E)=ENNReal.ofReal ‖b‖*lcCapacity E := by
  have hF : IsCompact (fkSimilarity a b E) := hE.image (continuous_const.add (continuous_const.mul continuous_id))
  have hFn : (fkSimilarity a b E).Nonempty := hne.image _
  choose z hz _ using (fun n : ℕ => fk_v_max hE hne (n+2))
  obtain ⟨⟨φ,hφ,μ,hlim,hEq⟩,_⟩ := lc_fekete_sequence hE hne hD z hz
  have hEq' := lc_sim_equilibrium a b hb μ hEq
  have hsup : (⨆ ρ : ProbabilityMeasure E, lcEnergy ρ)=lcEnergy μ :=
    le_antisymm (iSup_le hEq.2.2) (le_iSup _ _)
  have hsup' : (⨆ ρ : ProbabilityMeasure (fkSimilarity a b E), lcEnergy ρ)=
      lcEnergy (μ.map (lc_sim_forward_cont E a b).measurable.aemeasurable) :=
    le_antisymm (iSup_le hEq'.2.2) (le_iSup _ _)
  rw [lcCapacity,lcCapacity,hsup,hsup',lc_sim_push_energy a b hb μ]
  rw [EReal.exp_add,EReal.exp_coe,Real.exp_log (norm_pos_iff.mpr hb)]

def lcCosParam (θ : ℝ) : fkInterval (-1) 1 :=
  ⟨(Real.cos θ:ℂ),⟨Real.cos θ,⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩,rfl⟩⟩

theorem lc_cos_param_cont : Continuous lcCosParam :=
  Continuous.subtype_mk (Complex.continuous_ofReal.comp Real.continuous_cos) _

def lcArcsine : ProbabilityMeasure (fkInterval (-1) 1) :=
    lcAngle.map lc_cos_param_cont.measurable.aemeasurable

theorem lc_circleMap_re (θ : ℝ) : (circleMap 0 1 θ).re=Real.cos θ := by
  simp [circleMap,Complex.exp_mul_I,←Complex.ofReal_cos]

theorem lc_circle_chord_identity {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) :
    |w.re-z.re|= (1/2:ℝ)*‖w-z‖*‖w-(starRingEnd ℂ) z‖ := by
  have hz' : z*(starRingEnd ℂ) z=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  have hw' : w*(starRingEnd ℂ) w=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
    norm_num
  have he₁ : z+(starRingEnd ℂ) z=2*(z.re:ℂ) := by
    apply Complex.ext <;> simp; ring
  have he₂ : w+(starRingEnd ℂ) w=2*(w.re:ℂ) := by
    apply Complex.ext <;> simp; ring
  have he : (w-z)*(w-(starRingEnd ℂ) z)=2*w*((w.re-z.re:ℝ):ℂ) := by
    calc
      _ = w^2-w*(z+(starRingEnd ℂ) z)+z*(starRingEnd ℂ) z := by ring
      _ = w*(w+(starRingEnd ℂ) w)-w*(z+(starRingEnd ℂ) z) := by
        simp only [hz',mul_add,hw']
        ring
      _ = _ := by rw [he₁,he₂]; push_cast; ring
  have hnorm := congrArg norm he
  rw [norm_mul,norm_mul,norm_mul,hw,Complex.norm_real,Real.norm_eq_abs] at hnorm
  norm_num at hnorm
  linarith

theorem lc_cos_log_relation {z : ℂ} (hz : ‖z‖=1) {θ : ℝ}
    (h1 : circleMap 0 1 θ≠z) (h2 : circleMap 0 1 θ≠(starRingEnd ℂ) z) :
    Real.log |Real.cos θ-z.re| =
      Real.log ‖circleMap 0 1 θ-z‖+Real.log ‖circleMap 0 1 θ-(starRingEnd ℂ) z‖-Real.log 2 := by
  rw [←lc_circleMap_re θ,lc_circle_chord_identity hz (by simp [norm_circleMap_zero])]
  have hp₁ : 0<‖circleMap 0 1 θ-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hp₂ : 0<‖circleMap 0 1 θ-(starRingEnd ℂ) z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
  rw [Real.log_mul (mul_pos (by norm_num) hp₁).ne' hp₂.ne',Real.log_mul (by norm_num) hp₁.ne',
     one_div,Real.log_inv]
  ring

theorem lc_cos_loss_inner (L : ℝ) (_hL : 0≤L)
    (hB : ∀ z w : fkInterval (-1) 1, ‖z.val-w.val‖≤Real.exp L)
    (x : fkInterval (-1) 1) :
    ∫⁻ w : fkInterval (-1) 1,lcLoss L x.val w.val ∂(lcArcsine:Measure _) =
      ENNReal.ofReal (L+Real.log 2) := by
  let z := circleMap 0 1 (Real.arccos x.val.re)
  have hz : ‖z‖=1 := by simp [z,norm_circleMap_zero]
  have hx := fk_interval_coord x
  have hzr : z.re=x.val.re := by
    dsimp [z]
    rw [lc_circleMap_re,Real.cos_arccos hx.1.1 hx.1.2]
  have hzn : ‖(starRingEnd ℂ) z‖=1 := by simpa using hz
  have hAE₁ : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), circleMap 0 1 θ≠z := by
    rw [ae_iff]
    simpa using lc_angle_no_atom (by norm_num : 0<(1:ℝ)) z
  have hAE₂ : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), circleMap 0 1 θ≠(starRingEnd ℂ) z := by
    rw [ae_iff]
    simpa using lc_angle_no_atom (by norm_num : 0<(1:ℝ)) ((starRingEnd ℂ) z)
  let g (θ : ℝ) := Real.log ‖circleMap 0 1 θ-z‖+
    Real.log ‖circleMap 0 1 θ-(starRingEnd ℂ) z‖-Real.log 2
  have hlog : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), Real.log ‖x.val-(lcCosParam θ).val‖=g θ := by
    filter_upwards [hAE₁,hAE₂] with θ h1 h2
    rw [←hx.2]
    change Real.log ‖(x.val.re:ℂ)-(Real.cos θ:ℂ)‖=_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,←hzr]
    exact lc_cos_log_relation hz h1 h2
  have hnot : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), x.val≠(lcCosParam θ).val := by
    filter_upwards [hAE₁,hAE₂] with θ h1 h2
    have h := lc_circle_chord_identity hz (w:=circleMap 0 1 θ) (by simp [norm_circleMap_zero])
    intro he
    have hre := congrArg Complex.re he
    change x.val.re=(Real.cos θ:ℂ).re at hre
    rw [Complex.ofReal_re] at hre
    rw [lc_circleMap_re,hzr,←hre,sub_self,abs_zero] at h
    have h3 : 0<‖circleMap 0 1 θ-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
    have h4 : 0<‖circleMap 0 1 θ-(starRingEnd ℂ) z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
    have h5 := mul_pos h3 h4
    nlinarith
  have hi : Integrable g (lcAngle:Measure ℝ) :=
    ((lc_angle_log_integrable 1 z).add (lc_angle_log_integrable 1 ((starRingEnd ℂ) z))).sub (integrable_const _)
  have hinn : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), 0≤L-g θ := by
    filter_upwards [hlog,hnot] with θ hθ hn
    rw [←hθ]
    exact sub_nonneg.mpr ((Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
      (hB x (lcCosParam θ))).trans_eq (Real.log_exp L))
  rw [lcArcsine,ProbabilityMeasure.toMeasure_map,lintegral_map _ lc_cos_param_cont.measurable]
  · have he : ∀ᵐ θ : ℝ ∂(lcAngle:Measure ℝ), lcLoss L x.val (lcCosParam θ).val =
        ENNReal.ofReal (L-g θ) := by
      filter_upwards [hlog,hnot] with θ hθ hn
      rw [lc_loss_offdiag L hn,hθ]
    rw [lintegral_congr_ae he]
    change (∫⁻ θ : ℝ,ENNReal.ofReal (((fun _ : ℝ => L)-g) θ) ∂(lcAngle:Measure ℝ))=_
    rw [←ofReal_integral_eq_lintegral_ofReal ((integrable_const L).sub hi) hinn]
    congr 1
    change (∫ θ, L-g θ ∂(lcAngle:Measure ℝ))=_
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    have hg : (∫ θ, g θ ∂(lcAngle:Measure ℝ))= -Real.log 2 := by
      let u (θ : ℝ) := Real.log ‖circleMap 0 1 θ-z‖
      let v (θ : ℝ) := Real.log ‖circleMap 0 1 θ-(starRingEnd ℂ) z‖
      have hu : Integrable u (lcAngle:Measure ℝ) := lc_angle_log_integrable 1 z
      have hv : Integrable v (lcAngle:Measure ℝ) := lc_angle_log_integrable 1 _
      have hs : (∫ θ : ℝ, g θ ∂(lcAngle:Measure ℝ)) =
          (∫ θ : ℝ, u θ+v θ ∂(lcAngle:Measure ℝ))-(∫ _θ : ℝ, Real.log 2 ∂(lcAngle:Measure ℝ)) :=
        integral_sub (hu.add hv) (integrable_const _)
      have ht : (∫ θ : ℝ, u θ+v θ ∂(lcAngle:Measure ℝ)) =
        (∫ θ, u θ ∂(lcAngle:Measure ℝ))+(∫ θ, v θ ∂(lcAngle:Measure ℝ)) := integral_add hu hv
      have hU : (∫ θ,u θ ∂(lcAngle:Measure ℝ)) = 0 := by
        change (∫ θ, Real.log ‖circleMap 0 1 θ-z‖ ∂(lcAngle:Measure ℝ))=_
        rw [lc_angle_circle_average (fun w => Real.log ‖w-z‖),circleAverage_log_norm_sub_const₁ hz]
      have hV : (∫ θ,v θ ∂(lcAngle:Measure ℝ)) = 0 := by
        change (∫ θ, Real.log ‖circleMap 0 1 θ-(starRingEnd ℂ) z‖ ∂(lcAngle:Measure ℝ))=_
        rw [lc_angle_circle_average (fun w => Real.log ‖w-(starRingEnd ℂ) z‖),circleAverage_log_norm_sub_const₁ hzn]
      rw [hs,ht,hU,hV,integral_const,probReal_univ,one_smul]
      ring
    rw [hg]
    ring
  · change Measurable ((fun p : fkInterval (-1) 1 × fkInterval (-1) 1 => lcLoss L p.1.val p.2.val) ∘
      (fun w : fkInterval (-1) 1 => (x,w)))
    exact (lc_loss_measurable (E:=fkInterval (-1) 1) L).comp (measurable_const.prodMk measurable_id)

theorem lc_arcsine_energy : lcEnergy lcArcsine = (-Real.log 2:EReal) := by
  obtain ⟨L,hL,hB⟩ := lc_bounded_log (fk_interval_compact (-1) 1)
  rw [lc_loss_integral_energy L hL hB lcArcsine,lcLossIntegral,lintegral_prod _ (lc_loss_measurable L).aemeasurable]
  simp_rw [lc_cos_loss_inner L hL hB]
  rw [lintegral_const,measure_univ,mul_one,←EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (add_nonneg hL (Real.log_nonneg (by norm_num))),←EReal.coe_sub]
  norm_num

/-- Math Workspace anchor: h-ace49abe99addc48
[-1,1] 上实际角度余弦推前概率，真实反正弦密度 dx/(π√(1−x²))，能量 −log 2 并为区间平衡测度。 -/
theorem lc_arcsine_equilibrium : lcEquilibrium lcArcsine := by
  rw [lcEquilibrium,lc_arcsine_energy]
  refine ⟨?_,?_,?_⟩
  · rw [←EReal.coe_neg]; exact EReal.coe_ne_bot _
  · rw [←EReal.coe_neg]; exact EReal.coe_ne_top _
  intro μ
  have h := lc_energy_le_log_diameter (fk_interval_compact (-1) 1) (fk_interval_nonempty (by norm_num)) μ
  rw [fk_interval_unit_diameter,ENNReal.log_ofReal_of_pos (by norm_num),one_div,Real.log_inv] at h
  simpa using h

theorem lc_cos_full_integral (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ θ, f (Real.cos θ) ∂(lcAngle:Measure ℝ)) =
      (Real.pi)⁻¹ * ∫ θ in 0..Real.pi, f (Real.cos θ) := by
  let g : ℝ→ℝ := fun θ => f (Real.cos θ)
  have hg : Continuous g := hf.comp Real.continuous_cos
  have hsplit : (∫ θ in 0..2*Real.pi, g θ) = 2*(∫ θ in 0..Real.pi, g θ) := by
    have he : (∫ θ in Real.pi..2*Real.pi, g θ) = ∫ θ in 0..Real.pi, g θ := by
      have h := intervalIntegral.integral_comp_sub_left g (a:=0) (b:=Real.pi) (2*Real.pi)
      have hg' : (fun θ => g (2*Real.pi-θ))=g := by funext θ; simp [g,Real.cos_two_pi_sub]
      rw [hg',sub_zero,show 2*Real.pi-Real.pi=Real.pi by ring] at h
      exact h.symm
    rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 Real.pi)
      (hg.intervalIntegrable Real.pi (2*Real.pi)),he]
    ring
  change (∫ θ, g θ ∂(lcAngle:Measure ℝ))=_
  change (∫ θ, g θ ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi))))=_
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
      ←intervalIntegral.integral_of_le (by positivity),hsplit,smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  rfl

def lcRealDensity : Measure ℝ :=
    (ENNReal.ofReal Real.pi)⁻¹ • Polynomial.Chebyshev.measureT

theorem lc_measureT_finite : IsFiniteMeasure Polynomial.Chebyshev.measureT :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (Polynomial.Chebyshev.integrable_measureT (f:=fun _ => (1:ℝ)) continuousOn_const)

theorem lc_real_density_eq_cos :
    Measure.map Real.cos (lcAngle:Measure ℝ)=lcRealDensity := by
  letI := lc_measureT_finite
  haveI : IsFiniteMeasure lcRealDensity := ⟨by
    unfold lcRealDensity
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (by positivity))) (measure_lt_top _ _)⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_map (f:=fun x => f x) Real.continuous_cos.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    lc_cos_full_integral f f.continuous,lcRealDensity,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le,Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  rfl

theorem lc_arcsine_real_map : Measure.map (fun z : fkInterval (-1) 1 => z.val.re)
    (lcArcsine:Measure (fkInterval (-1) 1)) = lcRealDensity := by
  have hm : Measurable (fun z : fkInterval (-1) 1 => z.val.re) := (Complex.continuous_re.comp continuous_subtype_val).measurable
  rw [lcArcsine,ProbabilityMeasure.toMeasure_map,Measure.map_map hm lc_cos_param_cont.measurable]
  exact lc_real_density_eq_cos

def lcDensityUnit (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1/(Real.pi*Real.sqrt (1-x^2)))

theorem lc_arcsine_density : lcRealDensity = (volume.withDensity lcDensityUnit).restrict (Ioc (-1) 1) := by
  unfold lcRealDensity Polynomial.Chebyshev.measureT
  rw [←Measure.restrict_smul,←withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
  congr 1
  congr 1
  funext x
  have h := Real.sqrt_nonneg (1-x^2)
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [←ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_mk,Real.sqrt_inv]
  change (ENNReal.ofReal Real.pi)⁻¹ * ENNReal.ofReal ((Real.sqrt (1-x^2))⁻¹)=_
  rw [←ENNReal.ofReal_inv_of_pos Real.pi_pos,←ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  unfold lcDensityUnit
  congr 1
  rw [one_div,mul_inv]

def lcInterval26Param (θ : ℝ) : fkInterval 2 6 :=
  ⟨((4+2*Real.cos θ:ℝ):ℂ),⟨4+2*Real.cos θ,⟨by linarith [Real.neg_one_le_cos θ],by linarith [Real.cos_le_one θ]⟩,rfl⟩⟩

theorem lc_interval26_param_cont : Continuous lcInterval26Param :=
  (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul Real.continuous_cos))).subtype_mk _

def lcInterval26 : ProbabilityMeasure (fkInterval 2 6) :=
    lcAngle.map lc_interval26_param_cont.measurable.aemeasurable

theorem lc_interval26_push :
    let f : fkInterval (-1) 1→fkInterval 2 6 := fun z =>
      ⟨4+2*z.val,⟨4+2*z.val.re,⟨by linarith [(fk_interval_coord z).1.1],by linarith [(fk_interval_coord z).1.2]⟩,
       by push_cast; rw [(fk_interval_coord z).2]⟩⟩
    ∃ hf : Continuous f, lcInterval26=lcArcsine.map hf.measurable.aemeasurable ∧
      ∀ z w, ‖(f z).val-(f w).val‖=2*‖z.val-w.val‖ := by
  dsimp only
  let f : fkInterval (-1) 1→fkInterval 2 6 := fun z =>
      ⟨4+2*z.val,⟨4+2*z.val.re,⟨by linarith [(fk_interval_coord z).1.1],by linarith [(fk_interval_coord z).1.2]⟩,
       by push_cast; rw [(fk_interval_coord z).2]⟩⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_const.add (continuous_const.mul continuous_subtype_val)) _
  refine ⟨hf,?_,?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    change Measure.map lcInterval26Param (lcAngle:Measure ℝ)=Measure.map f (Measure.map lcCosParam (lcAngle:Measure ℝ))
    rw [Measure.map_map hf.measurable lc_cos_param_cont.measurable]
    congr 1
    funext θ
    apply Subtype.ext
    change ((4+2*Real.cos θ:ℝ):ℂ)=4+2*(Real.cos θ:ℂ)
    push_cast
    ring
  · intro z w
    rw [show (4+2*z.val)-(4+2*w.val)=2*(z.val-w.val) by ring,norm_mul]
    norm_num

theorem lc_interval26_energy : lcEnergy lcInterval26=0 := by
  obtain ⟨hf,he,hd⟩ := lc_interval26_push
  rw [he,lc_map_energy_scale _ hf (by norm_num) hd,lc_arcsine_energy]
  rw [←EReal.coe_neg,←EReal.coe_add]
  simp

/-- Math Workspace anchor: h-cc45202b48fed60b
实际区间 [2,6] 的概率平衡测度真实密度 dx/(π√((x−2)(6−x)))，能量0、容量1。 -/
theorem lc_interval26_equilibrium : lcEquilibrium lcInterval26 ∧ lcCapacity (fkInterval 2 6)=1 := by
  refine ⟨?_,?_⟩
  · rw [lcEquilibrium,lc_interval26_energy]
    refine ⟨EReal.zero_ne_bot,EReal.zero_ne_top,fun ν => ?_⟩
    have h := lc_energy_le_log_diameter (fk_interval_compact 2 6) (fk_interval_nonempty (by norm_num)) ν
    rw [fk_interval_diameter (by norm_num)] at h
    norm_num at h
    exact h
  · rw [(lc_capacity_eq_diameter (fk_interval_compact _ _) (fk_interval_nonempty (by norm_num))).1,
      fk_interval_diameter (by norm_num)]
    norm_num

def lcDensity26 (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1/(Real.pi*Real.sqrt ((x-2)*(6-x))))

theorem lc_density26_change :
    Measure.map (fun x : ℝ => 4+2*x) lcRealDensity = (volume.withDensity lcDensity26).restrict (Ioc 2 6) := by
  let f : ℝ→ℝ := fun x => 4+2*x
  have hf : Measurable f := (show Continuous f by fun_prop).measurable
  change Measure.map f lcRealDensity=_
  rw [lc_arcsine_density]
  ext s hs
  let A := f ⁻¹' s ∩ Ioc (-1) 1
  have hA : MeasurableSet A := (hf hs).inter measurableSet_Ioc
  have he : f '' A = s ∩ Ioc 2 6 := by
    ext y; constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,by dsimp [f]; constructor <;> linarith [hx.2.1,hx.2.2]⟩
    · intro hy
      refine ⟨(y-4)/2,⟨?_,⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩⟩,by dsimp [f]; ring⟩
      change 4+2*((y-4)/2)∈s
      convert hy.1 using 1
      ring
  rw [Measure.map_apply hf hs,Measure.restrict_apply (hf hs),Measure.restrict_apply hs,
    withDensity_apply _ hA,withDensity_apply _ (hs.inter measurableSet_Ioc),←he]
  change (∫⁻ x in A,lcDensityUnit x) = _
  have hder (x : ℝ) : HasDerivAt f 2 x := by
    dsimp only [f]
    convert (hasDerivAt_const x (4:ℝ)).add ((hasDerivAt_id x).const_mul 2) using 1
    norm_num
  have hInj : Set.InjOn f A := by intro x _ y _ h; dsimp [f] at h; linarith
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hA (fun x _ => (hder x).hasDerivWithinAt) hInj lcDensity26]
  apply setLIntegral_congr_fun hA
  intro x hx
  have hh : (f x-2)*(6-f x)=4*(1-x^2) := by dsimp [f]; ring
  have hroot : Real.sqrt ((f x-2)*(6-f x))=2*Real.sqrt (1-x^2) := by
    rw [hh,Real.sqrt_mul (by norm_num),show Real.sqrt 4=2 by norm_num]
  change ENNReal.ofReal (1/(Real.pi*Real.sqrt (1-x^2))) = ENNReal.ofReal |(2:ℝ)| * ENNReal.ofReal (1/(Real.pi*Real.sqrt ((f x-2)*(6-f x))))
  rw [hroot,abs_of_pos (by norm_num : 0<(2:ℝ)),←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  by_cases h : Real.sqrt (1-x^2)=0
  · simp [h]
  · field_simp [Real.pi_ne_zero,h]

theorem lc_interval26_density :
    Measure.map (fun z : fkInterval 2 6 => z.val.re) (lcInterval26:Measure (fkInterval 2 6)) =
      (volume.withDensity lcDensity26).restrict (Ioc 2 6) := by
  rw [←lc_density26_change,←lc_arcsine_real_map]
  have h : Measurable (fun z : fkInterval 2 6 => z.val.re) := (Complex.continuous_re.comp continuous_subtype_val).measurable
  have h' : Measurable (fun z : fkInterval (-1) 1 => z.val.re) := (Complex.continuous_re.comp continuous_subtype_val).measurable
  rw [lcInterval26,lcArcsine,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map h lc_interval26_param_cont.measurable,Measure.map_map (by fun_prop : Measurable (fun x : ℝ => 4+2*x)) h',
      Measure.map_map ((by fun_prop : Continuous (fun x : ℝ => 4+2*x)).measurable.comp h') lc_cos_param_cont.measurable]
  congr 1

/-- Math Workspace anchor: h-ade20df95911a1d2
半径2真实均匀圆周概率能量 log 2，圆周和整张闭圆盘容量均为2，外圆周均匀概率达成圆盘能量最优。 -/
theorem lc_ex_circle_two :
    let μ := lcUniformCircle 2 (by norm_num) (E:=fkCircle 2) Subset.rfl
    lcEnergy μ=(Real.log 2:EReal) ∧ lcCapacity (fkCircle 2)=2 ∧ lcCapacity (fkDisk 2)=2 := by
  obtain ⟨h,_,_,_,h1,h2⟩ := lc_circle_disk_equilibrium (by norm_num : (0:ℝ)<2)
  exact ⟨h,by simpa using h1,by simpa using h2⟩

/-- Math Workspace anchor: h-7001bb2f24eddda3
任意正容量紧集及互异点序列仅要求归一对数距离平均收敛到 log d(E)，任意经验概率弱极限仍是平衡测度。固定 n 的经验乘积对角线质量≥1/n，完整能量恒负无穷。 -/
theorem lc_ex_approx_fekete {E : Set ℂ} [CompactSpace E] (hE : IsCompact E)
    (hne : E.Nonempty) (hcap : 0<lcCapacity E)
    (z : ∀ n : ℕ, Fin (n+2)→E) (hi : ∀ n, Function.Injective (fun i => (z n i).val))
    (hd : Tendsto (fun n => lcDiscrete (z n)) atTop (𝓝 (Real.log (fkDiameter E))))
    (φ : ℕ→ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure E)
    (hμ : Tendsto (fun n => lcEmpirical (by omega : 0<φ n+2) (z (φ n))) atTop (𝓝 μ)) :
    lcEquilibrium μ ∧ ∀ n, lcEnergy (lcEmpirical (by omega : 0<n+2) (z n))=⊥ := by
  have hD : 0<fkDiameter E := by
    rw [(lc_capacity_eq_diameter hE hne).1,ENNReal.ofReal_pos] at hcap
    exact hcap
  exact ⟨(lc_weak_limit_equilibrium hE hne hD z hi hd φ hφ μ hμ).2,
    fun n => lc_empirical_atomic hE (by omega) (z n)⟩

def lcProductProbability {E : Set ℂ} (μ : ProbabilityMeasure E) : ProbabilityMeasure (E×E) :=
  ⟨(μ:Measure E).prod μ,inferInstance⟩

theorem lc_product_weak_cont {E : Set ℂ} [CompactSpace E] :
    Continuous (lcProductProbability (E:=E)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro g
  exact lc_double_integral_cont g

theorem lc_discrete_unordered {E : Set ℂ} {n : ℕ} (z : Fin n→E)
    (hi : Function.Injective (fun i => (z i).val)) :
    lcDiscrete z=2/((n:ℝ)*((n:ℝ)-1))*(∑ i : Fin n,∑ j∈Finset.Ioi i,Real.log ‖(z j).val-(z i).val‖) := by
  let v : Fin n→ℂ := fun i => (z i).val
  have hpos (i j : Fin n) (hj : j∈Finset.Ioi i) : 0<‖v j-v i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (Finset.mem_Ioi.mp hj).ne'))
  have hlog : Real.log (fkVand v)=∑ i : Fin n,∑ j∈Finset.Ioi i,Real.log ‖v j-v i‖ := by
    rw [fk_vand_prod,Real.log_prod (fun i _ => (Finset.prod_pos (hpos i)).ne')]
    apply Finset.sum_congr rfl
    intro i _
    exact Real.log_prod (fun j hj => (hpos i j hj).ne')
  rw [lcDiscrete]
  change 2*Real.log (fkVand v)/_ = _
  rw [hlog]
  ring

theorem lc_empirical_diagonal {E : Set ℂ} {n : ℕ} (hn : 0<n) (z : Fin n→E) :
    (n:ℝ≥0∞)⁻¹ ≤ ((lcEmpirical hn z:Measure E).prod (lcEmpirical hn z:Measure E))
      {p : E×E | p.1=p.2} := by
  have hm : MeasurableSet {p : E×E | p.1=p.2} := isClosed_eq continuous_fst continuous_snd |>.measurableSet
  rw [lc_empirical_prod hn z,Measure.smul_apply,Measure.sum_apply _ hm,tsum_fintype,smul_eq_mul]
  have hsum : (n:ℝ≥0∞)≤∑ i : Fin n×Fin n,Measure.dirac (z i.1,z i.2) {p : E×E | p.1=p.2} := by
    rw [Fintype.sum_prod_type]
    have hh (i : Fin n) : 1≤∑ j : Fin n,Measure.dirac (z i,z j) {p : E×E | p.1=p.2} := by
      have h := Finset.single_le_sum (f:=fun j : Fin n => Measure.dirac (z i,z j) {p : E×E | p.1=p.2})
        (fun j _ => zero_le _) (Finset.mem_univ i)
      change Measure.dirac (z i,z i) {p : E×E | p.1=p.2}≤_ at h
      rwa [Measure.dirac_apply_of_mem (show (z i,z i)∈{p : E×E | p.1=p.2} from rfl)] at h
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  have hN : (n:ℝ≥0∞)≠0 := by exact_mod_cast hn.ne'
  calc
    _ = ((n:ℝ≥0∞)⁻¹*(n:ℝ≥0∞)⁻¹)*(n:ℝ≥0∞) := by rw [mul_assoc,ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top _),mul_one]
    _ ≤ _ := mul_le_mul_right hsum _

theorem lc_countable_infinite_example :
    ∃ E : Set ℂ, IsCompact E ∧ E.Countable ∧ E.Infinite ∧ lcCapacity E=0 ∧ ∀ n, 2≤n → 0<fkD E n := by
  let f (n : ℕ) : ℂ := ((((n:ℝ)+1)⁻¹):ℝ)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    simpa using Complex.continuous_ofReal.tendsto 0 |>.comp h
  let E := insert (0:ℂ) (Set.range f)
  have hE : IsCompact E := ht.isCompact_insert_range
  have hC : E.Countable := (Set.countable_range f).insert _
  have hi : Function.Injective f := by
    intro n m he
    have h := inv_injective (Complex.ofReal_injective he)
    exact_mod_cast (add_right_cancel h)
  have hI : E.Infinite := (Set.infinite_range_of_injective hi).mono (Set.subset_insert _ _)
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  exact ⟨E,hE,hC,hI,lc_countable_capacity hE hC,fun n _ => Real.rpow_pos_of_pos (fk_v_pos hE hI n) _⟩

theorem lc_capacity_finite {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty) :
    lcCapacity E≠⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lc_capacity_le hE hne)

/-- Math Workspace anchor: h-458cec9057ff7676
正容量非空复紧集的任意非零相似变换 T(z)=a+bz：对任意概率推前 I(T#μ)=log|b|+I(μ)（含负无穷），容量乘 |b|，原平衡测度的推前仍平衡。 -/
theorem lc_ex_similarity {E : Set ℂ} [CompactSpace E] (hE : IsCompact E) (hne : E.Nonempty)
    (a b : ℂ) [CompactSpace (fkSimilarity a b E)] (hb : b≠0) (hcap : 0<lcCapacity E) :
    lcCapacity (fkSimilarity a b E)=ENNReal.ofReal ‖b‖*lcCapacity E ∧
      ∀ μ : ProbabilityMeasure E, lcEquilibrium μ →
        lcEquilibrium (μ.map (lc_sim_forward_cont E a b).measurable.aemeasurable) := by
  have hD : 0<fkDiameter E := by
    rw [(lc_capacity_eq_diameter hE hne).1,ENNReal.ofReal_pos] at hcap
    exact hcap
  exact ⟨lc_sim_capacity hE hne a b hb hD,fun μ hμ => lc_sim_equilibrium a b hb μ hμ⟩

theorem lc_density_unit_open : lcRealDensity=(volume.withDensity lcDensityUnit).restrict (Ioo (-1) 1) := by
  rw [lc_arcsine_density]
  apply Measure.restrict_congr_set
  apply ae_eq_set.mpr
  constructor
  · have h : Ioc (-1:ℝ) 1 \ Ioo (-1:ℝ) 1 ⊆ {1} := by
      intro x hx
      simp only [Set.mem_singleton_iff]
      exact le_antisymm hx.1.2 (le_of_not_gt (fun hh => hx.2 ⟨hx.1.1,hh⟩))
    exact measure_mono_null h (measure_singleton _)
  · simp [Set.diff_eq_empty.mpr Ioo_subset_Ioc_self]

theorem lc_density26_open :
    Measure.map (fun z : fkInterval 2 6 => z.val.re) (lcInterval26:Measure (fkInterval 2 6)) =
      (volume.withDensity lcDensity26).restrict (Ioo 2 6) := by
  rw [lc_interval26_density]
  apply Measure.restrict_congr_set
  apply ae_eq_set.mpr
  constructor
  · have h : Ioc (2:ℝ) 6 \ Ioo (2:ℝ) 6 ⊆ {6} := by
      intro x hx
      simp only [Set.mem_singleton_iff]
      exact le_antisymm hx.1.2 (le_of_not_gt (fun hh => hx.2 ⟨hx.1.1,hh⟩))
    exact measure_mono_null h (measure_singleton _)
  · simp [Set.diff_eq_empty.mpr Ioo_subset_Ioc_self]

theorem lc_loss_exact {L : ℝ} (hL : 0≤L) (z w : ℂ) (hB : ‖z-w‖≤Real.exp L) :
    (lcLoss L z w:EReal)=(L:EReal)-ENNReal.log (ENNReal.ofReal ‖z-w‖) := by
  by_cases h : z=w
  · subst w
    rw [lc_loss_diag hL,sub_self,norm_zero,ENNReal.ofReal_zero,ENNReal.log_zero,EReal.coe_ennreal_top]
    simp
  · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hn : 0≤L-Real.log ‖z-w‖ := sub_nonneg.mpr ((Real.log_le_log hp hB).trans_eq (Real.log_exp L))
    rw [lc_loss_offdiag L h,←EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hn,
      EReal.coe_sub,ENNReal.log_ofReal_of_pos hp]

end
end MathLibrary.ApproximationTheory
