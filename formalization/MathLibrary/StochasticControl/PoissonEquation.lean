import MathLibrary.StochasticControl.FiniteChain
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The invariant probability law and Poisson equation for a finite irreducible chain. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.AverageCost

universe u

noncomputable section

variable {S : Type u} [Fintype S] [Nonempty S]

/-- The Poisson equation (h-Ph=c-g). -/
def Poisson (P : Kernel S) (c : S → ℝ) (g : ℝ) (h : S → ℝ) : Prop :=
  ∀ x, h x - P.expect h x = c x - g

private theorem constant_residual_zero (P : Kernel S) (f : S → ℝ) (r : ℝ)
    (h : ∀ x, f x - P.expect f x = r) : r = 0 := by
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hmax : P.expect f z ≤ f z := by
    simpa only [Kernel.expect, Distribution.mean_const] using
      Discounted.mean_mono (P z) (g := fun _ => f z) (fun x => hz x (Finset.mem_univ x))
  have hmin : f y ≤ P.expect f y := by
    simpa only [Kernel.expect, Distribution.mean_const] using
      Discounted.mean_mono (P y) (f := fun _ => f y) (fun x => hy x (Finset.mem_univ x))
  linarith only [h z, h y, hmax, hmin]

/-- Add the value at a reference state to (I-P), removing the constant kernel. -/
def anchor_map (P : Kernel S) (z : S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f := fun x => f x - P.expect f x + f z
  map_add' f g := by
    funext x
    change (f + g) x - P.expect (f + g) x + (f + g) z = _
    rw [P.expect_add]
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext x
    change a * f x - P.expect (fun y => a * f y) x + a * f z = a * (f x - P.expect f x + f z)
    rw [P.expect_scale]
    ring

theorem anchor_map_injective {P : Kernel S} (hI : P.Irreducible) (z : S) :
    Function.Injective (anchor_map P z) := by
  intro f g heq
  have hzero : anchor_map P z (f - g) = 0 := by rw [map_sub, heq, sub_self]
  have hres (x : S) : (f - g) x - P.expect (f - g) x = -(f - g) z := by
    have hx := congrFun hzero x
    change (f - g) x - P.expect (f - g) x + (f - g) z = 0 at hx
    linarith only [hx]
  have hz := constant_residual_zero P (f - g) (-(f - g) z) hres
  have hharm : P.expect (f - g) = f - g := funext fun x => by linarith only [hres x, hz]
  obtain ⟨r, hr⟩ := Kernel.harmonic_constant hI hharm
  have hrzero : r = 0 := by linarith only [congrFun hr z, hz]
  exact sub_eq_zero.mp (by simpa only [hrzero] using hr)

/-- The anchored Poisson map is a genuine linear equivalence on the finite state space. -/
def anchor_equiv (P : Kernel S) (hI : P.Irreducible) (z : S) : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
  LinearEquiv.ofBijective _ ⟨anchor_map_injective hI z,
    LinearMap.surjective_of_injective (anchor_map_injective hI z)⟩

private def gain (P : Kernel S) (hI : P.Irreducible) (z : S) : (S → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj z).comp (anchor_equiv P hI z).symm.toLinearMap

private def reference_bias (P : Kernel S) (hI : P.Irreducible) (z : S) (c : S → ℝ) : S → ℝ :=
  fun x => (anchor_equiv P hI z).symm c x - gain P hI z c

private theorem anchor_solution {P : Kernel S} (hI : P.Irreducible) (z : S) (c : S → ℝ) :
    anchor_map P z ((anchor_equiv P hI z).symm c) = c := (anchor_equiv P hI z).apply_symm_apply c

private theorem reference_bias_eq {P : Kernel S} (hI : P.Irreducible) (z : S) (c : S → ℝ) :
    Poisson P c (gain P hI z c) (reference_bias P hI z c) := by
  intro x
  let f := (anchor_equiv P hI z).symm c
  change f x - gain P hI z c - P.expect (f - fun _ => gain P hI z c) x = _
  rw [P.expect_sub, P.expect_const]
  have hx := congrFun (anchor_solution hI z c) x
  change f x - P.expect f x + gain P hI z c = c x at hx
  change f x - gain P hI z c - (P.expect f x - gain P hI z c) = _
  linarith only [hx]

private theorem reference_bias_zero {P : Kernel S} (hI : P.Irreducible) (z : S) (c : S → ℝ) :
    reference_bias P hI z c z = 0 := sub_self _

private theorem gain_nonneg {P : Kernel S} (hI : P.Irreducible) (z : S) {c : S → ℝ}
    (hc : ∀ x, 0 ≤ c x) : 0 ≤ gain P hI z c := by
  let h := reference_bias P hI z c
  obtain ⟨y, _, hy⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  have hmin : h y ≤ P.expect h y := by
    simpa only [Kernel.expect, Distribution.mean_const] using
      Discounted.mean_mono (P y) (f := fun _ => h y) (fun x => hy x (Finset.mem_univ x))
  have hP : h y - P.expect h y = c y - gain P hI z c := reference_bias_eq hI z c y
  linarith only [hP, hmin, hc y]

private theorem gain_const {P : Kernel S} (hI : P.Irreducible) (z : S) (r : ℝ) :
    gain P hI z (fun _ => r) = r := by
  have hzero := constant_residual_zero P (reference_bias P hI z (fun _ => r))
    (r - gain P hI z (fun _ => r)) (reference_bias_eq hI z (fun _ => r))
  linarith only [hzero]

private theorem gain_invariant {P : Kernel S} (hI : P.Irreducible) (z : S) (c : S → ℝ) :
    gain P hI z (P.expect c) = gain P hI z c := by
  let b := reference_bias P hI z (c - P.expect c)
  have hf (x : S) : (b - c) x - P.expect (b - c) x = -gain P hI z (c - P.expect c) := by
    rw [P.expect_sub]
    have hh := reference_bias_eq hI z (c - P.expect c) x
    change b x - P.expect b x = c x - P.expect c x - gain P hI z (c - P.expect c) at hh
    change b x - c x - (P.expect b x - P.expect c x) = _
    linarith only [hh]
  have hz := constant_residual_zero P _ _ hf
  rw [map_sub] at hz
  linarith only [hz]

omit [Nonempty S] in
private theorem sum_atoms : (∑ y : S, atom y) = fun _ => (1 : ℝ) := by
  classical
  funext x
  simp [atom, Finset.sum_apply]

/-- The probability law represented by the positive gain functional of the anchored solve. -/
def stationary_law (P : Kernel S) (hI : P.Irreducible) (z : S) : Distribution S where
  weight y := gain P hI z (atom y)
  nonneg y := gain_nonneg hI z (fun x => by
    classical
    unfold atom
    split <;> norm_num)
  sum_eq_one := by rw [← map_sum, sum_atoms, gain_const]

private theorem stationary_law_mean {P : Kernel S} (hI : P.Irreducible) (z : S) (c : S → ℝ) :
    (stationary_law P hI z).mean c = gain P hI z c := by
  classical
  change (∑ y, gain P hI z (atom y) * c y) = _
  calc
    _ = ∑ y, gain P hI z (c y • atom y) := Finset.sum_congr rfl (by
      intro y _
      simp only [map_smul, smul_eq_mul, mul_comm])
    _ = gain P hI z (∑ y, c y • atom y) := (map_sum _ _ _).symm
    _ = _ := congrArg (gain P hI z) (by
      funext x
      simp [atom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite])

theorem stationary_law_stationary {P : Kernel S} (hI : P.Irreducible) (z : S) :
    P.Stationary (stationary_law P hI z) := by
  intro c
  rw [stationary_law_mean, stationary_law_mean]
  exact gain_invariant hI z c

omit [Nonempty S] in
theorem stationary_mean_poisson {P : Kernel S} {ρ : Distribution S} (hρ : P.Stationary ρ)
    {c h : S → ℝ} {g : ℝ} (hP : Poisson P c g h) : ρ.mean c = g := by
  have heq : h - P.expect h = c - fun _ => g := funext hP
  have havg : ρ.mean (h - P.expect h) = 0 := by
    change ρ.mean (fun x => h x - P.expect h x) = 0
    rw [ρ.mean_sub, hρ, sub_self]
  rw [heq] at havg
  change ρ.mean (fun x => c x - g) = 0 at havg
  rw [ρ.mean_sub, ρ.mean_const] at havg
  exact sub_eq_zero.mp havg

/-- Math Workspace anchor: h-b5d1554d8a8e1e5b

An irreducible finite chain has one invariant law. The anchored linear solve constructs it. -/
theorem stationary_exists_unique (P : Kernel S) (hI : P.Irreducible) :
    ∃! ρ : Distribution S, P.Stationary ρ := by
  let z := Classical.arbitrary S
  refine ⟨stationary_law P hI z, stationary_law_stationary hI z, ?_⟩
  intro ρ hρ
  apply distribution_eq_of_weights
  intro y
  have h := stationary_mean_poisson hρ (reference_bias_eq hI z (atom y))
  simpa only [mean_atom] using h

theorem poisson_difference {P : Kernel S} (hI : P.Irreducible) {c f h : S → ℝ} {g : ℝ}
    (hf : Poisson P c g f) (hh : Poisson P c g h) : ∃ r : ℝ, f - h = fun _ => r := by
  apply Kernel.harmonic_constant hI
  rw [P.expect_sub]
  funext x
  change P.expect f x - P.expect h x = f x - h x
  linarith only [hf x, hh x]

omit [Nonempty S] in
theorem poisson_add_const {P : Kernel S} {c h : S → ℝ} {g : ℝ}
    (hh : Poisson P c g h) (r : ℝ) : Poisson P c g (h + fun _ => r) := by
  intro x
  change h x + r - P.expect (h + fun _ => r) x = _
  rw [P.expect_add, P.expect_const]
  change h x + r - (P.expect h x + r) = _
  simpa only [add_sub_add_right_eq_sub] using hh x

/-- Math Workspace anchor: h-0e89be8c2fad4c95

Normalizing the Poisson solution at a reference state gives exactly one solution. -/
theorem poisson_reference {P : Kernel S} (hI : P.Irreducible) {ρ : Distribution S} (hρ : P.Stationary ρ)
    (c : S → ℝ) (z : S) : ∃! h : S → ℝ, Poisson P c (ρ.mean c) h ∧ h z = 0 := by
  let h := reference_bias P hI z c
  have h₀ : h z = 0 := reference_bias_zero hI z c
  have hh : Poisson P c (ρ.mean c) h := by
    rw [stationary_mean_poisson hρ (reference_bias_eq hI z c)]
    exact reference_bias_eq hI z c
  refine ⟨h, ⟨hh, h₀⟩, ?_⟩
  rintro f ⟨hf, hf₀⟩
  obtain ⟨r, hr⟩ := poisson_difference hI hf hh
  have hz := congrFun hr z
  change f z - h z = r at hz
  rw [hf₀, h₀, sub_zero] at hz
  exact sub_eq_zero.mp (by simpa only [← hz] using hr)

/-- Math Workspace anchor: h-0e89be8c2fad4c95

The other gauge imposes zero mean under the stationary law, and also determines the solution. -/
theorem poisson_centered {P : Kernel S} (hI : P.Irreducible) {ρ : Distribution S} (hρ : P.Stationary ρ)
    (c : S → ℝ) : ∃! h : S → ℝ, Poisson P c (ρ.mean c) h ∧ ρ.mean h = 0 := by
  obtain ⟨f, ⟨hf, _⟩, _⟩ := poisson_reference hI hρ c (Classical.arbitrary S)
  let h := f + fun _ => -ρ.mean f
  have hp : Poisson P c (ρ.mean c) h := poisson_add_const hf _
  have hzero : ρ.mean h = 0 := by
    change ρ.mean (fun x => f x + -ρ.mean f) = 0
    rw [Discounted.mean_add_const, add_neg_cancel]
  refine ⟨h, ⟨hp, hzero⟩, ?_⟩
  rintro w ⟨hw, hwzero⟩
  obtain ⟨r, hr⟩ := poisson_difference hI hw hp
  have havg := congrArg ρ.mean hr
  change ρ.mean (fun x => w x - h x) = ρ.mean (fun _ => r) at havg
  rw [ρ.mean_sub, ρ.mean_const, hwzero, hzero, sub_zero] at havg
  exact sub_eq_zero.mp (by simpa only [← havg] using hr)

omit [Nonempty S] in
/-- Math Workspace anchor: h-0e89be8c2fad4c95

Every finite expected cost ledger splits into the main cost and the two Poisson endpoints. -/
theorem poisson_ledger {P : Kernel S} {c h : S → ℝ} {g : ℝ} (hh : Poisson P c g h)
    (N : ℕ) (x : S) : P.ledger c N x = (N : ℝ) * g + h x - (P.power N).expect h x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
      rw [P.ledger_succ, P.power_succ_expect, Nat.cast_succ]
      change c x + (P x).mean (P.ledger c N) = _
      rw [show P.ledger c N = fun y => (N : ℝ) * g + h y - (P.power N).expect h y from funext ih]
      rw [(P x).mean_sub, (P x).mean_const_add]
      change c x + ((N : ℝ) * g + P.expect h x - P.expect ((P.power N).expect h) x) = _
      linarith only [hh x]

def upper_value (h : S → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty h

def lower_value (h : S → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty h

def span (h : S → ℝ) : ℝ := upper_value h - lower_value h

theorem le_upper_value (h : S → ℝ) (x : S) : h x ≤ upper_value h :=
  Finset.le_sup' h (Finset.mem_univ x)

theorem lower_value_le (h : S → ℝ) (x : S) : lower_value h ≤ h x :=
  Finset.inf'_le h (Finset.mem_univ x)

theorem span_nonneg (h : S → ℝ) : 0 ≤ span h :=
  sub_nonneg.mpr ((lower_value_le h (Classical.arbitrary S)).trans (le_upper_value h _))

theorem endpoint_span_bound (P : Kernel S) (h : S → ℝ) (N : ℕ) (x : S) :
    |h x - (P.power N).expect h x| ≤ span h := by
  have hlo : lower_value h ≤ (P.power N).expect h x := by
    simpa only [Kernel.expect, Distribution.mean_const] using
      Discounted.mean_mono (P.power N x) (f := fun _ => lower_value h) (lower_value_le h)
  have hhi : (P.power N).expect h x ≤ upper_value h := by
    simpa only [Kernel.expect, Distribution.mean_const] using
      Discounted.mean_mono (P.power N x) (g := fun _ => upper_value h) (le_upper_value h)
  rw [abs_le]
  constructor <;> (unfold span; linarith only [hlo, hhi, lower_value_le h x, le_upper_value h x])

/-- Math Workspace anchor: h-0e89be8c2fad4c95

The absolute expected average error is at most the bias span divided by the horizon. -/
theorem average_error_bound {P : Kernel S} {c h : S → ℝ} {g : ℝ} (hh : Poisson P c g h)
    {N : ℕ} (hN : 0 < N) (x : S) : |P.ledger c N x / N - g| ≤ span h / N := by
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have herror : P.ledger c N x - (N : ℝ) * g = h x - (P.power N).expect h x := by
    rw [poisson_ledger hh]
    ring
  have hg : ((N : ℝ) * g) / N = g := by field_simp
  rw [← hg, ← sub_div, herror, abs_div, abs_of_nonneg hpos.le]
  exact div_le_div_of_nonneg_right (endpoint_span_bound P h N x) hpos.le

theorem expected_average_converges {P : Kernel S} {c h : S → ℝ} {g : ℝ} (hh : Poisson P c g h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x, |P.ledger c N x / N - g| < ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (span h / ε) 0)
  refine ⟨N₀, fun N hN x => ?_⟩
  have hcast : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := ((le_max_right _ _).trans_lt hN₀).trans_le hcast
  refine (average_error_bound hh (Nat.cast_pos.mp hpos) x).trans_lt ((div_lt_iff₀ hpos).mpr ?_)
  have hh' := (div_lt_iff₀ hε).mp (((le_max_left _ _).trans_lt hN₀).trans_le hcast)
  simpa only [mul_comm] using hh'

end

end MathLibrary.StochasticControl.AverageCost
