import MathLibrary.AnalyticCombinatorics.StirlingPartitions
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Algebra.BigOperators.Field

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Set Filter Metric Asymptotics
open scoped Topology

/-- Actual ordered partitions, with no redundant local decorations and with
their true number of nonempty blocks. 
Math Workspace anchor: h-84cd9b8198ac0813
-/
def OrderedPartitionsAll {α : Type} (s : Finset α) : Type :=
  Σ k : Fin (s.card+1), IndexedBlocks s k.val

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPartitions_all_lengths {α : Type} [DecidableEq α] {s : Finset α}
    {k : ℕ} (p : IndexedBlocks s k) : k ≤ s.card :=
  partition_size_le (partitionFromIndexed p)

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPartitionsCount (n : ℕ) : ℕ :=
  Nat.card (OrderedPartitionsAll (univ : Finset (Fin n)))

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
def orderedOneBlockDecorationEquiv {α : Type} (s : Finset α) (k : ℕ) :
    OrderedDecorated oneNonemptyBlockClass s k ≃ IndexedBlocks s k where
  toFun := Sigma.fst
  invFun p := ⟨p, fun i => ⟨by
    obtain ⟨x,hx⟩ := p.property.2.2 i
    exact ⟨⟨x,hx⟩⟩⟩⟩
  left_inv p := by
    rcases p with ⟨p,d⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    funext i
    change (_ : PLift (Nonempty ↥(p.val i))) = _
    apply Subsingleton.elim
  right_inv _ := rfl

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPartitionsCount_layers (n : ℕ) :
    orderedPartitionsCount n =
      ∑ k ∈ range (n+1), orderedBlockCount oneNonemptyBlockClass k n := by
  classical
  unfold orderedPartitionsCount OrderedPartitionsAll
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card,← Nat.card_congr (orderedOneBlockDecorationEquiv _ _)]
  calc
    _ = ∑ k ∈ range ((univ : Finset (Fin n)).card+1), orderedBlockCount oneNonemptyBlockClass k n :=
      Fin.sum_univ_eq_sum_range (fun k => orderedBlockCount oneNonemptyBlockClass k n) _
    _ = _ := by simp

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPartitions_marked_eval :
    (markedBlockSeries (orderedBlockCount oneNonemptyBlockClass)).map
      (Polynomial.evalRingHom (1:ℚ)) = countEGF orderedPartitionsCount := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,markedBlockSeries,PowerSeries.coeff_mk,map_sum,
    countEGF_coeff,orderedPartitionsCount_layers,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp [Polynomial.eval_monomial]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPartitions_argument_eval :
    (markedArgument oneNonemptyBlockClass).map (Polynomial.evalRingHom (1:ℚ)) =
      oneNonemptyBlockClass.egf := by
  apply PowerSeries.ext
  intro n
  unfold markedArgument
  rw [PowerSeries.coeff_map,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,map_mul]
  simp

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPartitions_egf_identity :
    (2 - PowerSeries.exp ℚ) * countEGF orderedPartitionsCount = 1 := by
  have hzero : oneNonemptyBlockClass.count 0 = 0 := by rw [oneNonemptyBlock_count]; decide
  have h := PowerSeries.mul_invOfUnit (1 - markedArgument oneNonemptyBlockClass) 1
    (by simp [markedArgument_const_zero _ hzero])
  rw [← marked_ordered_inverse _ hzero] at h
  have h' := congrArg (PowerSeries.map (Polynomial.evalRingHom (1:ℚ))) h
  rw [map_mul,map_sub,map_one,orderedPartitions_argument_eval,orderedPartitions_marked_eval,
    oneNonemptyBlock_egf] at h'
  convert h' using 2
  ring

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPartitions_egf :
    countEGF orderedPartitionsCount = (2 - PowerSeries.exp ℚ).invOfUnit 1 := by
  have h := PowerSeries.mul_invOfUnit (2 - PowerSeries.exp ℚ) 1 (by rw [map_sub, map_ofNat,PowerSeries.constantCoeff_exp]; norm_num)
  calc
    _ = ((2 - PowerSeries.exp ℚ) * (2 - PowerSeries.exp ℚ).invOfUnit 1) *
        countEGF orderedPartitionsCount := by rw [h,one_mul]
    _ = _ := by rw [mul_comm _ ((2 - PowerSeries.exp ℚ).invOfUnit 1),mul_assoc,
        orderedPartitions_egf_identity,mul_one]

/-- Formal Taylor series extracted from genuine analytic derivatives. 
Math Workspace anchor: h-84cd9b8198ac0813
-/
noncomputable def poleTaylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ))

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem poleTaylor_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (poleTaylor f) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  simp [poleTaylor]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem poleTaylor_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    poleTaylor f = poleTaylor g := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,poleTaylor_coeff,h.iteratedDeriv_eq n]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem poleTaylor_mul {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    poleTaylor (fun z => f z * g z) = poleTaylor f * poleTaylor g := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp)),
    Finset.sum_div,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [poleTaylor_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hf0 (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((n.choose i : ℕ):ℂ) * (i.factorial : ℂ) * ((n-i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  field_simp [hf0]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * hc

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem poleTaylor_const (c : ℂ) :
    poleTaylor (fun _ : ℂ => c) = PowerSeries.C c := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,PowerSeries.coeff_C]
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_const]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem poleTaylor_sub {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    poleTaylor (fun z => f z - g z) = poleTaylor f - poleTaylor g := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,map_sub,poleTaylor_coeff,poleTaylor_coeff,
    iteratedDeriv_fun_sub (hf.of_le (by simp)) (hg.of_le (by simp)),sub_div]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem poleTaylor_exp : poleTaylor Complex.exp = PowerSeries.exp ℂ := by
  apply PowerSeries.ext
  intro n
  rw [poleTaylor_coeff,PowerSeries.coeff_exp]
  have h := congrFun (iteratedDeriv_cexp_const_mul n 1) (0:ℂ)
  simp only [one_mul,one_pow,Complex.exp_zero] at h
  rw [h,map_div₀,map_one,map_natCast]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPoleRho : ℝ := Real.log 2
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPoleRadius : ℝ := Real.sqrt (orderedPoleRho^2+4*Real.pi^2)
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPoleDenom (z : ℂ) : ℂ := 2 - Complex.exp z
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPoleD (z : ℂ) : ℂ := 1 / orderedPoleDenom z

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleRho_pos : 0 < orderedPoleRho := Real.log_pos (by norm_num)
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleRadius_gt_rho : orderedPoleRho < orderedPoleRadius := by
  rw [orderedPoleRadius,Real.lt_sqrt (le_of_lt orderedPoleRho_pos)]
  nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_zero_iff (z : ℂ) :
    orderedPoleDenom z = 0 ↔ ∃ k : ℤ, z = (orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I) := by
  unfold orderedPoleDenom
  have h : Complex.exp (orderedPoleRho:ℂ)=2 := by
    rw [← Complex.ofReal_exp,orderedPoleRho,Real.exp_log (by norm_num)]
    norm_num
  rw [sub_eq_zero,eq_comm]
  conv => lhs; rw [← h]
  exact Complex.exp_eq_exp_iff_exists_int

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_at_rho : orderedPoleDenom (orderedPoleRho:ℂ) = 0 :=
  (orderedPoleDenom_zero_iff _).mpr ⟨0,by simp⟩

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_deriv (z : ℂ) :
    deriv orderedPoleDenom z = -Complex.exp z := by
  unfold orderedPoleDenom
  convert ((hasDerivAt_const z (2:ℂ)).sub (Complex.hasDerivAt_exp z)).deriv using 1
  simp

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_simple_zero (z : ℂ) (hz : orderedPoleDenom z = 0) :
    deriv orderedPoleDenom z = -2 := by
  have h : Complex.exp z=2 := (sub_eq_zero.mp hz).symm
  rw [orderedPoleDenom_deriv,h]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_nonprimary_norm (k : ℤ) (hk : k ≠ 0) :
    orderedPoleRadius ≤
      ‖(orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)‖ := by
  have ha : (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast Int.one_le_abs hk
  have hs : 1 ≤ (k:ℝ)^2 := by
    rw [← sq_abs]
    nlinarith
  have hr : ((orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)).re = orderedPoleRho := by simp [Complex.mul_re]
  have hi : ((orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)).im = (k:ℝ)*(2*Real.pi) := by simp [Complex.mul_im]
  have hsq : ‖(orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)‖^2 =
      orderedPoleRho^2 + (k:ℝ)^2*(4*Real.pi^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
    ring
  have hR : orderedPoleRadius^2 = orderedPoleRho^2+4*Real.pi^2 := by
    rw [orderedPoleRadius,Real.sq_sqrt (by positivity)]
  have hp := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 4*Real.pi^2)
  have hn : 0 ≤ ‖(orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)‖ := norm_nonneg _
  nlinarith [orderedPoleRadius_gt_rho,orderedPoleRho_pos]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_next_actual (k : ℤ) (hk : k=1 ∨ k= -1) :
    let z := (orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)
    orderedPoleDenom z = 0 ∧ ‖z‖ = orderedPoleRadius := by
  dsimp only
  constructor
  · exact (orderedPoleDenom_zero_iff _).mpr ⟨k,rfl⟩
  · have hr : ((orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)).re = orderedPoleRho := by simp [Complex.mul_re]
    have hi : ((orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)).im = (k:ℝ)*(2*Real.pi) := by simp [Complex.mul_im]
    have hsq : ‖(orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I)‖^2 =
        orderedPoleRho^2 + 4*Real.pi^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
      rcases hk with rfl | rfl <;> push_cast <;> ring
    have hR : orderedPoleRadius^2 = orderedPoleRho^2+4*Real.pi^2 := by
      rw [orderedPoleRadius,Real.sq_sqrt (by positivity)]
    have hn := norm_nonneg ((orderedPoleRho:ℂ)+(k:ℂ)*(2*Real.pi*Complex.I))
    nlinarith [orderedPoleRadius_gt_rho,orderedPoleRho_pos]
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_unique_zero {z : ℂ} (hz : ‖z‖ < orderedPoleRadius)
    (hne : z ≠ (orderedPoleRho:ℂ)) : orderedPoleDenom z ≠ 0 := by
  intro h0
  obtain ⟨k,rfl⟩ := (orderedPoleDenom_zero_iff z).mp h0
  have hk : k ≠ 0 := by
    intro hk; subst k; apply hne; simp
  exact (not_lt.mpr (orderedPole_nonprimary_norm k hk)) hz

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_differentiable : Differentiable ℂ orderedPoleDenom := by
  unfold orderedPoleDenom
  exact (differentiable_const (c := (2:ℂ))).sub Complex.differentiable_exp

/-- Regularized denominator after factoring the actual simple zero;
Mathlib's dslope theorem supplies differentiability at the zero itself. 
Math Workspace anchor: h-84cd9b8198ac0813
-/
noncomputable def orderedPoleQ : ℂ → ℂ := dslope orderedPoleDenom (orderedPoleRho:ℂ)
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPoleH : ℂ → ℂ := dslope orderedPoleQ (orderedPoleRho:ℂ)
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPoleMain (z : ℂ) : ℂ := 1 / (2*((orderedPoleRho:ℂ)-z))
/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
noncomputable def orderedPoleRemainder (z : ℂ) : ℂ := orderedPoleH z / (2*orderedPoleQ z)

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleQ_differentiable : Differentiable ℂ orderedPoleQ := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (by simp : (Set.univ : Set ℂ) ∈ 𝓝 (orderedPoleRho:ℂ))).mpr
    orderedPoleDenom_differentiable.differentiableOn

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleH_differentiable : Differentiable ℂ orderedPoleH := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (by simp : (Set.univ : Set ℂ) ∈ 𝓝 (orderedPoleRho:ℂ))).mpr
    orderedPoleQ_differentiable.differentiableOn

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleQ_at_rho : orderedPoleQ (orderedPoleRho:ℂ) = -2 := by
  rw [orderedPoleQ,dslope_same,orderedPoleDenom_simple_zero _ orderedPoleDenom_at_rho]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleQ_off {z : ℂ} (hz : z ≠ (orderedPoleRho:ℂ)) :
    orderedPoleQ z = orderedPoleDenom z / (z-(orderedPoleRho:ℂ)) := by
  rw [orderedPoleQ,dslope_of_ne _ hz,slope_def_field,orderedPoleDenom_at_rho,sub_zero]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleQ_ne_zero {z : ℂ} (hz : ‖z‖ < orderedPoleRadius) :
    orderedPoleQ z ≠ 0 := by
  by_cases he : z=(orderedPoleRho:ℂ)
  · rw [he,orderedPoleQ_at_rho]; norm_num
  · rw [orderedPoleQ_off he]
    exact div_ne_zero (orderedPoleDenom_unique_zero hz he) (sub_ne_zero.mpr he)

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleRemainder_differentiable :
    DifferentiableOn ℂ orderedPoleRemainder (Metric.ball 0 orderedPoleRadius) := by
  apply orderedPoleH_differentiable.differentiableOn.div
    ((differentiable_const (c := (2:ℂ))).mul orderedPoleQ_differentiable).differentiableOn
  intro z hz
  exact mul_ne_zero (by norm_num) (orderedPoleQ_ne_zero (by simpa [Metric.mem_ball,dist_zero_right] using hz))

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleRemainder_analytic :
    AnalyticOnNhd ℂ orderedPoleRemainder (Metric.ball 0 orderedPoleRadius) :=
  orderedPoleRemainder_differentiable.analyticOnNhd isOpen_ball

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_subtract_main {z : ℂ} (hz : ‖z‖ < orderedPoleRadius)
    (hne : z ≠ (orderedPoleRho:ℂ)) :
    orderedPoleD z - orderedPoleMain z = orderedPoleRemainder z := by
  have hd := orderedPoleDenom_unique_zero hz hne
  have hq := orderedPoleQ_ne_zero hz
  have hzr : z-(orderedPoleRho:ℂ) ≠ 0 := sub_ne_zero.mpr hne
  have hrz : (orderedPoleRho:ℂ)-z ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [orderedPoleD,orderedPoleMain,orderedPoleRemainder,orderedPoleH,dslope_of_ne _ hne,
    slope_def_field,orderedPoleQ_at_rho,orderedPoleQ_off hne]
  field_simp [hd,hzr,hrz]; ring


/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_at_zero : orderedPoleDenom 0 = 1 := by
  norm_num [orderedPoleDenom]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_near_zero : ∀ᶠ z in 𝓝 (0:ℂ), orderedPoleDenom z ≠ 0 :=
  orderedPoleDenom_differentiable.continuous.continuousAt.eventually_ne
    (by rw [orderedPoleDenom_at_zero]; norm_num)

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_contDiffAt_zero : ContDiffAt ℂ ⊤ orderedPoleDenom 0 :=
  contDiffAt_const.sub Complex.contDiff_exp.contDiffAt

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleD_contDiffAt_zero : ContDiffAt ℂ ⊤ orderedPoleD 0 :=
  contDiffAt_const.div orderedPoleDenom_contDiffAt_zero (by rw [orderedPoleDenom_at_zero]; norm_num)

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleDenom_taylor :
    poleTaylor orderedPoleDenom = 2 - PowerSeries.exp ℂ := by
  unfold orderedPoleDenom
  rw [poleTaylor_sub contDiffAt_const Complex.contDiff_exp.contDiffAt,
    poleTaylor_const,poleTaylor_exp,map_ofNat]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_taylor_mul :
    (2-PowerSeries.exp ℂ) * poleTaylor orderedPoleD = 1 := by
  rw [← orderedPoleDenom_taylor,← poleTaylor_mul orderedPoleDenom_contDiffAt_zero orderedPoleD_contDiffAt_zero]
  have h : (fun z => orderedPoleDenom z * orderedPoleD z) =ᶠ[𝓝 0] (fun _ : ℂ => 1) :=
    orderedPoleDenom_near_zero.mono fun z hz => by
      unfold orderedPoleD
      field_simp
  rw [poleTaylor_congr h,poleTaylor_const,map_one]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPartitions_complex_egf :
    (2-PowerSeries.exp ℂ) * (countEGF orderedPartitionsCount).map (Rat.castHom ℂ) = 1 := by
  have h := congrArg (PowerSeries.map (Rat.castHom ℂ)) orderedPartitions_egf_identity
  rw [map_mul,map_sub,map_ofNat,map_one] at h
  have he : (PowerSeries.exp ℚ).map (Rat.castHom ℂ) = PowerSeries.exp ℂ := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_exp,PowerSeries.coeff_exp,
      Algebra.algebraMap_self,RingHom.id_apply]
    rfl
  rw [he] at h
  exact h

/-- Actual Taylor coefficients of the analytic germ at zero agree with the
actual finite ordered-partition EGF. No coefficient sequence is assumed. 
Math Workspace anchor: h-84cd9b8198ac0813
-/
theorem orderedPole_taylor_alignment :
    poleTaylor orderedPoleD = (countEGF orderedPartitionsCount).map (Rat.castHom ℂ) := by
  calc
    _ = poleTaylor orderedPoleD *
        ((2-PowerSeries.exp ℂ) * (countEGF orderedPartitionsCount).map (Rat.castHom ℂ)) := by
          rw [orderedPartitions_complex_egf,mul_one]
    _ = _ := by rw [← mul_assoc,mul_comm (poleTaylor orderedPoleD),orderedPole_taylor_mul,one_mul]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_taylor_coeff (n : ℕ) :
    iteratedDeriv n orderedPoleD 0 / (n.factorial : ℂ) =
      (orderedPartitionsCount n:ℂ) / (n.factorial:ℂ) := by
  have h := congrArg (PowerSeries.coeff n) orderedPole_taylor_alignment
  rw [poleTaylor_coeff,PowerSeries.coeff_map,countEGF_coeff,map_div₀,map_natCast,map_natCast] at h
  exact h

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleD_differentiable_disk :
    DifferentiableOn ℂ orderedPoleD (Metric.ball 0 orderedPoleRho) := by
  unfold orderedPoleD
  apply (differentiable_const (c := (1:ℂ))).differentiableOn.div orderedPoleDenom_differentiable.differentiableOn
  intro z hz
  have hnorm : ‖z‖ < orderedPoleRho := by simpa [Metric.mem_ball,dist_zero_right] using hz
  have hn : z ≠ (orderedPoleRho:ℂ) := by
    intro he
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos orderedPoleRho_pos] at hnorm
    exact lt_irrefl _ hnorm
  exact orderedPoleDenom_unique_zero (hnorm.trans orderedPoleRadius_gt_rho) hn

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_analytic_egf {z : ℂ} (hz : ‖z‖ < orderedPoleRho) :
    HasSum (fun n : ℕ => ((orderedPartitionsCount n:ℂ)/(n.factorial:ℂ))*z^n) (orderedPoleD z) := by
  have h := Complex.hasSum_taylorSeries_on_ball orderedPoleD_differentiable_disk
    (by simpa [Metric.mem_ball,dist_zero_right] using hz : z ∈ Metric.ball (0:ℂ) orderedPoleRho)
  convert h using 1
  funext n
  rw [← orderedPole_taylor_coeff,sub_zero,smul_eq_mul,smul_eq_mul]
  ring

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleMain_eq_geometric (z : ℂ) :
    orderedPoleMain z =
      (1/(2*(orderedPoleRho:ℂ))) * (1/(1-z/(orderedPoleRho:ℂ))) := by
  have hr : (orderedPoleRho:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt orderedPoleRho_pos
  by_cases he : z = (orderedPoleRho:ℂ)
  · subst z; simp [orderedPoleMain,hr]
  · unfold orderedPoleMain
    have h : 1-z/(orderedPoleRho:ℂ) ≠ 0 := by
      intro h0
      apply he
      exact (div_eq_iff hr).mp ((sub_eq_zero.mp h0).symm) |>.trans (one_mul _)
    field_simp [hr,h,sub_ne_zero.mpr (Ne.symm he)]

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleMain_deriv (n : ℕ) :
    iteratedDeriv n orderedPoleMain 0 =
      (n.factorial : ℂ) / (2*(orderedPoleRho:ℂ)^(n+1)) := by
  have hr : (orderedPoleRho:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt orderedPoleRho_pos
  have hr0 : (orderedPoleRho:ℂ) ∈ ({0}ᶜ : Set ℂ) := by simpa using hr
  have hz := iteratedDerivWithin_one_div (𝕜 := ℂ) (s := ({0}ᶜ : Set ℂ)) n
    (isClosed_singleton.isOpen_compl) hr0
  rw [iteratedDerivWithin_of_isOpen (isClosed_singleton.isOpen_compl) hr0] at hz
  have hm : orderedPoleMain = fun z => (1/2:ℂ) * (1/((orderedPoleRho:ℂ)-z)) := by
    funext z; rw [orderedPoleMain,one_div_mul_one_div]
  rw [hm,iteratedDeriv_const_mul_field]
  change (1/2:ℂ) * iteratedDeriv n (fun z => (fun y : ℂ => 1/y) ((orderedPoleRho:ℂ)-z)) 0 = _
  rw [iteratedDeriv_comp_const_sub]
  simp only [sub_zero,smul_eq_mul,hz]
  rw [show (-1 - (n:ℤ)) = -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
  calc
    _ = (1/2:ℂ) * (((-1:ℂ)^n)*((-1:ℂ)^n)) * (n.factorial:ℂ) * ((orderedPoleRho:ℂ)^(n+1))⁻¹ := by ring
    _ = _ := by rw [← mul_pow]; norm_num; field_simp

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleMain_contDiffAt_zero : ContDiffAt ℂ ⊤ orderedPoleMain 0 := by
  unfold orderedPoleMain
  apply contDiffAt_const.div
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
  simp only [sub_zero,ne_eq,mul_eq_zero,OfNat.ofNat_ne_zero,false_or]
  exact_mod_cast ne_of_gt orderedPoleRho_pos

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleRemainder_contDiffAt_zero : ContDiffAt ℂ ⊤ orderedPoleRemainder 0 := by
  have h : (0:ℂ) ∈ Metric.ball 0 orderedPoleRadius := by
    apply Metric.mem_ball_self
    linarith [orderedPoleRadius_gt_rho,orderedPoleRho_pos]
  exact (orderedPoleRemainder_analytic 0 h).contDiffAt

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_near_zero_subtract :
    (fun z => orderedPoleD z - orderedPoleMain z) =ᶠ[𝓝 0] orderedPoleRemainder := by
  have hR : 0 < orderedPoleRadius := orderedPoleRho_pos.trans orderedPoleRadius_gt_rho
  have hr : (orderedPoleRho:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt orderedPoleRho_pos
  have h1 := Metric.ball_mem_nhds (0:ℂ) hR
  have h2 : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ (orderedPoleRho:ℂ) :=
    isOpen_ne.mem_nhds hr.symm
  filter_upwards [h1,h2] with z hz he
  exact orderedPole_subtract_main (by simpa [Metric.mem_ball,dist_zero_right] using hz) he

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPoleRemainder_coeff (n : ℕ) :
    iteratedDeriv n orderedPoleRemainder 0 / (n.factorial : ℂ) =
      (orderedPartitionsCount n:ℂ)/(n.factorial:ℂ) -
        1/(2*(orderedPoleRho:ℂ)^(n+1)) := by
  have h := orderedPole_near_zero_subtract.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_sub (orderedPoleD_contDiffAt_zero.of_le (by simp))
    (orderedPoleMain_contDiffAt_zero.of_le (by simp))] at h
  rw [← h,sub_div,orderedPole_taylor_coeff,orderedPoleMain_deriv]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr : (orderedPoleRho:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt orderedPoleRho_pos
  field_simp

/-- The Cauchy estimate on every fixed circle strictly inside the next
possible singularity gives an all-n (hence asymptotic) error bound. 
Math Workspace anchor: h-84cd9b8198ac0813
-/
theorem orderedPole_error_bound {r : ℝ} (hr1 : orderedPoleRho < r)
    (hr2 : r < orderedPoleRadius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) - 1/(2*orderedPoleRho^(n+1))| ≤ C / r^n := by
  have hr : 0 < r := orderedPoleRho_pos.trans hr1
  have hsubset : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 orderedPoleRadius :=
    Metric.closedBall_subset_ball hr2
  have hsphere : Metric.sphere (0:ℂ) r ⊆ Metric.ball 0 orderedPoleRadius :=
    sphere_subset_closedBall.trans hsubset
  have hcont := orderedPoleRemainder_differentiable.continuousOn.norm.mono hsphere
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:ℂ) r).bddAbove_image hcont
  let C := max M 0
  have hC (z : ℂ) (hz : z ∈ Metric.sphere 0 r) : ‖orderedPoleRemainder z‖ ≤ C :=
    (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  refine ⟨C,le_max_right _ _,fun n => ?_⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (orderedPoleRemainder_differentiable.diffContOnCl_ball hsubset) hC
  have hnorm : ‖iteratedDeriv n orderedPoleRemainder 0 / (n.factorial : ℂ)‖ =
      |(orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) - 1/(2*orderedPoleRho^(n+1))| := by
    rw [orderedPoleRemainder_coeff, ← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_div,← Complex.ofReal_pow,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
      ← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [norm_div,Complex.norm_natCast] at hnorm
  rw [← hnorm]
  have hf : 0 < (n.factorial:ℝ) := by positivity
  apply (div_le_iff₀ hf).2
  calc
    _ ≤ (n.factorial:ℝ)*C/r^n := h
    _ = _ := by ring

/-- Math Workspace anchor: h-84cd9b8198ac0813 -/
theorem orderedPole_asymptotic {r : ℝ} (hr1 : orderedPoleRho < r)
    (hr2 : r < orderedPoleRadius) :
    (fun n : ℕ => (orderedPartitionsCount n:ℝ)/(n.factorial:ℝ) -
      1/(2*orderedPoleRho^(n+1))) =O[atTop] (fun n => r⁻¹^n) := by
  obtain ⟨C,hC,h⟩ := orderedPole_error_bound hr1 hr2
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards with n
  have hr := orderedPoleRho_pos.trans hr1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,abs_inv,abs_of_pos hr,inv_pow,← div_eq_mul_inv]
  exact h n

end MathLibrary.AnalyticCombinatorics
