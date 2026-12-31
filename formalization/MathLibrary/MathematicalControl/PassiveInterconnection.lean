import MathLibrary.MathematicalControl.QuadraticPassivity
import MathLibrary.MathematicalControl.ScalarPassiveForcedEnergy
import MathLibrary.MathematicalControl.LyapunovPerturbations
import Mathlib.Tactic.FieldSimp

/-!
# Dissipation and output energy of a passive interconnection

The two components have separate real state spaces and the same input and output
space. Their signed connection cancels the internal power transfers.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory Set WithLp
open scoped BigOperators Topology

noncomputable section

/-- A finite-dimensional linear component with the storage and supply inequality of (10.1).
Math Workspace anchor: h-8afe407db34c94a5. -/
structure PassiveLinearComponent (n m : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin m) ℝ
  C : Matrix (Fin m) (Fin n) ℝ
  P : Matrix (Fin n) (Fin n) ℝ
  α : ℝ
  storage_posDef : P.PosDef
  alpha_nonneg : 0 ≤ α
  supply : QuadraticPassivityInequality A P B C α

variable {n₁ n₂ m : ℕ}

/-- The total storage is the sum of the two component storage functions.
Math Workspace anchor: h-8afe407db34c94a5. -/
def passiveInterconnectionStorage (S₁ : PassiveLinearComponent n₁ m) (S₂ : PassiveLinearComponent n₂ m)
    (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) : ℝ :=
  quadraticPassiveStorage S₁.P x₁ + quadraticPassiveStorage S₂.P x₂

/-- The two state derivatives follow the signed connections u₁=d₁−y₂ and u₂=d₂+y₁.
Math Workspace anchor: h-8afe407db34c94a5. -/
def PassiveInterconnectionAt (S₁ : PassiveLinearComponent n₁ m) (S₂ : PassiveLinearComponent n₂ m)
    (x₁ : ℝ → Fin n₁ → ℝ) (x₂ : ℝ → Fin n₂ → ℝ) (d₁ d₂ : ℝ → Fin m → ℝ) (t : ℝ) : Prop :=
  HasDerivAt x₁ (S₁.A *ᵥ x₁ t + S₁.B *ᵥ (d₁ t - S₂.C *ᵥ x₂ t)) t ∧
    HasDerivAt x₂ (S₂.A *ᵥ x₂ t + S₂.B *ᵥ (d₂ t + S₁.C *ᵥ x₁ t)) t

private theorem passive_storage_symmetric {n : ℕ} (S : PassiveLinearComponent n m) : S.Pᵀ = S.P := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using S.storage_posDef.1

private theorem passive_euclidean_sq {n : ℕ} (v : Fin n → ℝ) : ‖toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, dotProduct, pow_two]

private theorem passive_interconnection_storage_hasDerivAt
    (S₁ : PassiveLinearComponent n₁ m) (S₂ : PassiveLinearComponent n₂ m)
    (x₁ : ℝ → Fin n₁ → ℝ) (x₂ : ℝ → Fin n₂ → ℝ) (d₁ d₂ : ℝ → Fin m → ℝ)
    (t : ℝ) (h : PassiveInterconnectionAt S₁ S₂ x₁ x₂ d₁ d₂ t) :
    HasDerivAt (fun s => passiveInterconnectionStorage S₁ S₂ (x₁ s) (x₂ s))
      (quadraticPassiveRate S₁.A S₁.P S₁.B (x₁ t) (d₁ t - S₂.C *ᵥ x₂ t) +
        quadraticPassiveRate S₂.A S₂.P S₂.B (x₂ t) (d₂ t + S₁.C *ᵥ x₁ t)) t :=
  (quadratic_passive_storage_hasDerivAt S₁.A S₁.P (passive_storage_symmetric S₁) S₁.B x₁
    (fun s => d₁ s - S₂.C *ᵥ x₂ s) t h.1).add
    (quadratic_passive_storage_hasDerivAt S₂.A S₂.P (passive_storage_symmetric S₂) S₂.B x₂
      (fun s => d₂ s + S₁.C *ᵥ x₁ s) t h.2)

/-- The pointwise storage derivative is bounded by external supply minus the two output dissipations.
Math Workspace anchor: h-8afe407db34c94a5. -/
theorem passive_interconnection_dissipation
    (S₁ : PassiveLinearComponent n₁ m) (S₂ : PassiveLinearComponent n₂ m)
    (x₁ : ℝ → Fin n₁ → ℝ) (x₂ : ℝ → Fin n₂ → ℝ) (d₁ d₂ : ℝ → Fin m → ℝ)
    (t : ℝ) (h : PassiveInterconnectionAt S₁ S₂ x₁ x₂ d₁ d₂ t) :
    deriv (fun s => passiveInterconnectionStorage S₁ S₂ (x₁ s) (x₂ s)) t ≤
      d₁ t ⬝ᵥ (S₁.C *ᵥ x₁ t) + d₂ t ⬝ᵥ (S₂.C *ᵥ x₂ t) -
        S₁.α * ‖toLp 2 (S₁.C *ᵥ x₁ t)‖ ^ 2 - S₂.α * ‖toLp 2 (S₂.C *ᵥ x₂ t)‖ ^ 2 := by
  rw [(passive_interconnection_storage_hasDerivAt S₁ S₂ x₁ x₂ d₁ d₂ t h).deriv,
    passive_euclidean_sq, passive_euclidean_sq]
  have h₁ := S₁.supply (x₁ t) (d₁ t - S₂.C *ᵥ x₂ t)
  have h₂ := S₂.supply (x₂ t) (d₂ t + S₁.C *ᵥ x₁ t)
  rw [sub_dotProduct, dotProduct_comm (S₂.C *ᵥ x₂ t) (S₁.C *ᵥ x₁ t)] at h₁
  rw [add_dotProduct] at h₂
  linarith only [h₁, h₂]

private theorem passive_vector_supply_bound (a : ℝ) (ha : 0 < a) (d y : Fin m → ℝ) :
    d ⬝ᵥ y ≤ (1 / (2 * a)) * ‖toLp 2 d‖ ^ 2 + (a / 2) * ‖toLp 2 y‖ ^ 2 := by
  rw [passive_euclidean_sq, passive_euclidean_sq]
  have hsq : 0 ≤ (d - a • y) ⬝ᵥ (d - a • y) := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y d] at hsq
  have hpos : 0 < 2 * a := by positivity
  have hscale : (2 * a) * ((1 / (2 * a)) * (d ⬝ᵥ d) + (a / 2) * (y ⬝ᵥ y)) =
      d ⬝ᵥ d + a ^ 2 * (y ⬝ᵥ y) := by
    field_simp [ha.ne']
  apply le_of_mul_le_mul_left _ hpos
  rw [hscale]
  nlinarith only [hsq]

private theorem passive_coordinate_ac {n : ℕ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 T) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun s => x s i) 0 T := by
  unfold AbsolutelyContinuousOnInterval at hx ⊢
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hx
  exact fun e => Finset.sum_le_sum fun j _ => dist_le_pi_dist (x (e.2 j).1) (x (e.2 j).2) i

private theorem passive_finset_sum_ac {ι : Type*} {T : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) 0 T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LipschitzWith.const (α := ℝ) (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem passive_quadratic_storage_ac {n : ℕ} {T : ℝ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (fun t => quadraticPassiveStorage P (x t)) 0 T := by
  have hPx (i : Fin n) : AbsolutelyContinuousOnInterval (fun t => (P *ᵥ x t) i) 0 T := by
    simp only [Matrix.mulVec, dotProduct]
    exact passive_finset_sum_ac Finset.univ _ fun j _ => (passive_coordinate_ac hx j).const_mul (P i j)
  have hd : AbsolutelyContinuousOnInterval (fun t => x t ⬝ᵥ (P *ᵥ x t)) 0 T := by
    unfold dotProduct
    exact passive_finset_sum_ac Finset.univ _ fun i _ => (passive_coordinate_ac hx i).fun_mul (hPx i)
  simpa [quadraticPassiveStorage, div_eq_mul_inv, mul_comm] using hd.const_mul (2 : ℝ)⁻¹

private theorem passive_output_sq_intervalIntegrable {n : ℕ} {T : ℝ} (C : Matrix (Fin m) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (hx : AbsolutelyContinuousOnInterval x 0 T) :
    IntervalIntegrable (fun t => ‖toLp 2 (C *ᵥ x t)‖ ^ 2) volume 0 T := by
  have hC : Continuous (fun v : Fin n → ℝ => C *ᵥ v) := C.mulVecLin.continuous_of_finiteDimensional
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp hC).comp_continuousOn hx.continuousOn).norm.pow 2 |>.intervalIntegrable

/-- The output-energy inequality (10.2) holds for locally square-integrable inputs and absolutely continuous trajectories.
Math Workspace anchor: h-8afe407db34c94a5. -/
theorem passive_interconnection_output_energy {T : ℝ} (hT : 0 ≤ T)
    (S₁ : PassiveLinearComponent n₁ m) (S₂ : PassiveLinearComponent n₂ m) (hα₁ : 0 < S₁.α) (hα₂ : 0 < S₂.α)
    (x₁ : ℝ → Fin n₁ → ℝ) (x₂ : ℝ → Fin n₂ → ℝ) (d₁ d₂ : ℝ → Fin m → ℝ)
    (hx₁ : AbsolutelyContinuousOnInterval x₁ 0 T) (hx₂ : AbsolutelyContinuousOnInterval x₂ 0 T)
    (hd₁ : MemLp (fun t => toLp 2 (d₁ t)) 2 (volume.restrict (Ioc 0 T)))
    (hd₂ : MemLp (fun t => toLp 2 (d₂ t)) 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ᵐ t ∂volume, t ∈ Icc 0 T → PassiveInterconnectionAt S₁ S₂ x₁ x₂ d₁ d₂ t) :
    passiveInterconnectionStorage S₁ S₂ (x₁ T) (x₂ T) +
        (S₁.α / 2) * (∫ t in 0..T, ‖toLp 2 (S₁.C *ᵥ x₁ t)‖ ^ 2) +
        (S₂.α / 2) * (∫ t in 0..T, ‖toLp 2 (S₂.C *ᵥ x₂ t)‖ ^ 2) ≤
      passiveInterconnectionStorage S₁ S₂ (x₁ 0) (x₂ 0) +
        (1 / (2 * S₁.α)) * (∫ t in 0..T, ‖toLp 2 (d₁ t)‖ ^ 2) +
        (1 / (2 * S₂.α)) * (∫ t in 0..T, ‖toLp 2 (d₂ t)‖ ^ 2) := by
  let V (t : ℝ) := passiveInterconnectionStorage S₁ S₂ (x₁ t) (x₂ t)
  let q₁ (t : ℝ) := (1 / (2 * S₁.α)) * ‖toLp 2 (d₁ t)‖ ^ 2
  let q₂ (t : ℝ) := (1 / (2 * S₂.α)) * ‖toLp 2 (d₂ t)‖ ^ 2
  have hV : AbsolutelyContinuousOnInterval V 0 T :=
    (passive_quadratic_storage_ac S₁.P x₁ hx₁).add (passive_quadratic_storage_ac S₂.P x₂ hx₂)
  have hdi₁ : IntervalIntegrable (fun t => ‖toLp 2 (d₁ t)‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 ((memLp_two_iff_integrable_sq_norm hd₁.1).1 hd₁)
  have hdi₂ : IntervalIntegrable (fun t => ‖toLp 2 (d₂ t)‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 ((memLp_two_iff_integrable_sq_norm hd₂.1).1 hd₂)
  have hqi₁ : IntervalIntegrable q₁ volume 0 T := hdi₁.const_mul _
  have hqi₂ : IntervalIntegrable q₂ volume 0 T := hdi₂.const_mul _
  have hbound : ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv V t ≤ q₁ t + q₂ t -
      (S₁.α / 2) * ‖toLp 2 (S₁.C *ᵥ x₁ t)‖ ^ 2 - (S₂.α / 2) * ‖toLp 2 (S₂.C *ᵥ x₂ t)‖ ^ 2 := by
    filter_upwards [hode] with t h ht
    have hi := passive_interconnection_dissipation S₁ S₂ x₁ x₂ d₁ d₂ t (h ht)
    have hs₁ := passive_vector_supply_bound S₁.α hα₁ (d₁ t) (S₁.C *ᵥ x₁ t)
    have hs₂ := passive_vector_supply_bound S₂.α hα₂ (d₂ t) (S₂.C *ᵥ x₂ t)
    change deriv V t ≤ _ at hi
    dsimp only [q₁, q₂]
    linarith only [hi, hs₁, hs₂]
  have h := integrate_scalar_passive_rate hT hV (hqi₁.add hqi₂)
    (passive_output_sq_intervalIntegrable S₁.C x₁ hx₁) (passive_output_sq_intervalIntegrable S₂.C x₂ hx₂) hbound
  rw [intervalIntegral.integral_add hqi₁ hqi₂] at h
  simpa only [V, q₁, q₂, intervalIntegral.integral_const_mul, add_assoc] using h

private theorem passive_input_matching {n : ℕ} (S : PassiveLinearComponent n m) : S.Bᵀ * S.P = S.C := by
  have h := ((quadratic_passivity_iff S.A S.P S.storage_posDef S.B S.C S.α).1 S.supply).1
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, passive_storage_symmetric S] using
    congrArg Matrix.transpose h

/-- With zero disturbances, the storage derivative equals the negative sum of the state dissipations.
Math Workspace anchor: h-8afe407db34c94a5. -/
theorem passive_interconnection_zero_input_rate
    (S₁ : PassiveLinearComponent n₁ m) (S₂ : PassiveLinearComponent n₂ m)
    (x₁ : ℝ → Fin n₁ → ℝ) (x₂ : ℝ → Fin n₂ → ℝ) (t : ℝ)
    (h : PassiveInterconnectionAt S₁ S₂ x₁ x₂ 0 0 t) :
    HasDerivAt (fun s => passiveInterconnectionStorage S₁ S₂ (x₁ s) (x₂ s))
      (-(x₁ t ⬝ᵥ (quadraticPassiveDissipation S₁.A S₁.P *ᵥ x₁ t)) -
        x₂ t ⬝ᵥ (quadraticPassiveDissipation S₂.A S₂.P *ᵥ x₂ t)) t := by
  have hr := passive_interconnection_storage_hasDerivAt S₁ S₂ x₁ x₂ 0 0 t h
  rw [quadratic_passive_rate_balance S₁.A S₁.P (passive_storage_symmetric S₁),
    quadratic_passive_rate_balance S₂.A S₂.P (passive_storage_symmetric S₂),
    passive_input_matching S₁, passive_input_matching S₂] at hr
  convert hr using 1
  simp only [Pi.zero_apply, zero_sub, zero_add, neg_dotProduct, dotProduct_comm (S₂.C *ᵥ x₂ t) (S₁.C *ᵥ x₁ t)]
  ring

private theorem passive_positive_quadratic_bounds {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) :
    ∃ a > 0, ∃ b > 0, ∀ x : Fin n → ℝ,
      a * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ b * ‖toLp 2 x‖ ^ 2 := by
  cases n with
  | zero =>
    refine ⟨1, by norm_num, 1, by norm_num, fun x => ?_⟩
    have hx : x = 0 := by ext i; exact Fin.elim0 i
    simp [hx]
  | succ n =>
    have hn : 0 < n + 1 := Nat.succ_pos n
    have hb := (hP.eigenvalues_pos ⟨0, hn⟩).trans_le (lyapunovEigenvalue_bounds P hP hn ⟨0, hn⟩).2
    exact ⟨leastLyapunovEigenvalue P hP hn, leastLyapunovEigenvalue_pos P hP hn,
      greatestLyapunovEigenvalue P hP hn, hb,
      lyapunov_quadratic_bounds P hP hn⟩

private theorem passive_storage_exp_bound (V : ℝ → ℝ) (k t : ℝ) (ht : 0 ≤ t)
    (hV : AbsolutelyContinuousOnInterval V 0 t)
    (hRate : ∀ᵐ s ∂volume, s ∈ Icc 0 t → deriv V s ≤ -k * V s) : V t ≤ Real.exp (-k * t) * V 0 := by
  let G (s : ℝ) := Real.exp (k * s) * V s
  have he : ContDiff ℝ 1 (fun s : ℝ => Real.exp (k * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨K, hK⟩ := he.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc 0 t) isCompact_uIcc
  have hG : AbsolutelyContinuousOnInterval G 0 t := hK.absolutelyContinuousOnInterval.fun_mul hV
  have hG' : ∀ᵐ s ∂volume, s ∈ Icc 0 t → deriv G s ≤ 0 := by
    filter_upwards [hRate, hV.ae_differentiableAt] with s hrate hd hs
    have hv := (hd (by simpa only [uIcc_of_le ht] using hs)).hasDerivAt
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (k * u)) (Real.exp (k * s) * k) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul k).exp
    have hderiv : HasDerivAt G _ s := hexp.mul hv
    rw [hderiv.deriv]
    calc
      _ = Real.exp (k * s) * (k * V s + deriv V s) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hrate hs])
  have h := intervalIntegral.integral_mono_ae_restrict ht hG.intervalIntegrable_deriv
    (intervalIntegrable_const (c := (0 : ℝ))) ((ae_restrict_iff' measurableSet_Icc).2 hG')
  rw [hG.integral_deriv_eq_sub] at h
  have hle : G t ≤ G 0 := sub_nonpos.mp (by simpa using h)
  rw [neg_mul, Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).2 (by simpa [G] using hle)

/-- Positive definite state dissipations force exponential decay of the combined Euclidean state norm.
Math Workspace anchor: h-8afe407db34c94a5. -/
theorem passive_interconnection_zero_input_exponential
    (S₁ : PassiveLinearComponent n₁ m) (S₂ : PassiveLinearComponent n₂ m)
    (hR₁ : (quadraticPassiveDissipation S₁.A S₁.P).PosDef)
    (hR₂ : (quadraticPassiveDissipation S₂.A S₂.P).PosDef)
    (x₁ : ℝ → Fin n₁ → ℝ) (x₂ : ℝ → Fin n₂ → ℝ)
    (hx₁ : ∀ T ≥ 0, AbsolutelyContinuousOnInterval x₁ 0 T)
    (hx₂ : ∀ T ≥ 0, AbsolutelyContinuousOnInterval x₂ 0 T)
    (hode : ∀ᵐ t ∂volume, 0 ≤ t → PassiveInterconnectionAt S₁ S₂ x₁ x₂ 0 0 t) :
    ∃ M > 0, ∃ k > 0, ∀ t ≥ 0,
      Real.sqrt (‖toLp 2 (x₁ t)‖ ^ 2 + ‖toLp 2 (x₂ t)‖ ^ 2) ≤
        M * Real.exp (-k * t) * Real.sqrt (‖toLp 2 (x₁ 0)‖ ^ 2 + ‖toLp 2 (x₂ 0)‖ ^ 2) := by
  obtain ⟨p₁, hp₁, q₁, hq₁, hP₁⟩ := passive_positive_quadratic_bounds S₁.P S₁.storage_posDef
  obtain ⟨p₂, hp₂, q₂, hq₂, hP₂⟩ := passive_positive_quadratic_bounds S₂.P S₂.storage_posDef
  obtain ⟨r₁, hr₁, _, _, hD₁⟩ := passive_positive_quadratic_bounds _ hR₁
  obtain ⟨r₂, hr₂, _, _, hD₂⟩ := passive_positive_quadratic_bounds _ hR₂
  let p := min p₁ p₂
  let q := max q₁ q₂
  let r := min r₁ r₂
  let k := 2 * r / q
  let V (s : ℝ) := passiveInterconnectionStorage S₁ S₂ (x₁ s) (x₂ s)
  let X (s : ℝ) := ‖toLp 2 (x₁ s)‖ ^ 2 + ‖toLp 2 (x₂ s)‖ ^ 2
  have hp : 0 < p := lt_min hp₁ hp₂
  have hq : 0 < q := hq₁.trans_le (le_max_left _ _)
  have hr : 0 < r := lt_min hr₁ hr₂
  have hk : 0 < k := div_pos (mul_pos (by norm_num) hr) hq
  have hkq : k * (q / 2) = r := by
    calc
      _ = (2 * r * (q / 2)) / q := by dsimp [k]; ring
      _ = _ := (div_eq_iff hq.ne').2 (by ring)
  have hVlo (s : ℝ) : (p / 2) * X s ≤ V s := by
    have h₁ := (mul_le_mul_of_nonneg_right (min_le_left p₁ p₂) (sq_nonneg ‖toLp 2 (x₁ s)‖)).trans (hP₁ (x₁ s)).1
    have h₂ := (mul_le_mul_of_nonneg_right (min_le_right p₁ p₂) (sq_nonneg ‖toLp 2 (x₂ s)‖)).trans (hP₂ (x₂ s)).1
    dsimp [V, X, p, passiveInterconnectionStorage, quadraticPassiveStorage]
    nlinarith only [h₁, h₂]
  have hVhi (s : ℝ) : V s ≤ (q / 2) * X s := by
    have h₁ := (hP₁ (x₁ s)).2.trans (mul_le_mul_of_nonneg_right (le_max_left q₁ q₂) (sq_nonneg ‖toLp 2 (x₁ s)‖))
    have h₂ := (hP₂ (x₂ s)).2.trans (mul_le_mul_of_nonneg_right (le_max_right q₁ q₂) (sq_nonneg ‖toLp 2 (x₂ s)‖))
    dsimp [V, X, q, passiveInterconnectionStorage, quadraticPassiveStorage]
    nlinarith only [h₁, h₂]
  have hRate : ∀ᵐ s ∂volume, 0 ≤ s → deriv V s ≤ -k * V s := by
    filter_upwards [hode] with s hs hs₀
    have hderiv := (passive_interconnection_zero_input_rate S₁ S₂ x₁ x₂ s (hs hs₀)).deriv
    change deriv V s = _ at hderiv
    have h₁ := (mul_le_mul_of_nonneg_right (min_le_left r₁ r₂) (sq_nonneg ‖toLp 2 (x₁ s)‖)).trans (hD₁ (x₁ s)).1
    have h₂ := (mul_le_mul_of_nonneg_right (min_le_right r₁ r₂) (sq_nonneg ‖toLp 2 (x₂ s)‖)).trans (hD₂ (x₂ s)).1
    have hD : deriv V s ≤ -r * X s := by
      rw [hderiv]
      dsimp only [r, X]
      nlinarith only [h₁, h₂]
    have hV := mul_le_mul_of_nonneg_left (hVhi s) hk.le
    rw [← mul_assoc, hkq] at hV
    linarith only [hD, hV]
  have hnonneg (s : ℝ) : 0 ≤ X s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨Real.sqrt (q / p), Real.sqrt_pos.2 (div_pos hq hp), k / 2, half_pos hk, ?_⟩
  intro t ht
  have hV : AbsolutelyContinuousOnInterval V 0 t :=
    (passive_quadratic_storage_ac S₁.P x₁ (hx₁ t ht)).add (passive_quadratic_storage_ac S₂.P x₂ (hx₂ t ht))
  have hVa : V t ≤ Real.exp (-k * t) * V 0 :=
    passive_storage_exp_bound V k t ht hV (hRate.mono fun _ hs hm => hs hm.1)
  have h := (hVlo t).trans (hVa.trans (mul_le_mul_of_nonneg_left (hVhi 0) (Real.exp_pos _).le))
  have hX : X t ≤ (q / p) * Real.exp (-k * t) * X 0 := by
    apply le_of_mul_le_mul_left _ (half_pos hp)
    calc
      _ ≤ Real.exp (-k * t) * ((q / 2) * X 0) := h
      _ = (p / 2) * ((q / p) * Real.exp (-k * t) * X 0) := by
        have hfac : (p / 2) * (q / p) = q / 2 := by
          calc
            _ = (q / p * p) / 2 := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hp.ne']
        rw [show (p / 2) * ((q / p) * Real.exp (-k * t) * X 0) =
          ((p / 2) * (q / p)) * Real.exp (-k * t) * X 0 by ring, hfac]
        ring
  change Real.sqrt (X t) ≤ Real.sqrt (q / p) * Real.exp (-(k / 2) * t) * Real.sqrt (X 0)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (hnonneg t), mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hq.le hp.le),
    Real.sq_sqrt (hnonneg 0), ← Real.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℝ) * (-(k / 2) * t) = -k * t := by norm_num; ring
  rwa [hexp]

end

end MathLibrary.MathematicalControl
