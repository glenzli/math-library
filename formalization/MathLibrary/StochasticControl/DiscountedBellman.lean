import MathLibrary.StochasticControl.FiniteHorizon
import Mathlib.Data.Real.Archimedean

/-! Discounted Bellman operators on finite state spaces. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.Discounted

universe u v

noncomputable section

variable {State : Type u} [Fintype State]

/-- The action cost obtained by discounting the continuation value by `β`. -/
def action_value (m : Stage.{u, v} State) (β : ℝ) (w : State → ℝ) (x : State)
    (a : m.Action x) : ℝ := m.action_value (fun y => β * w y) x a

theorem action_value_eq (m : Stage.{u, v} State) (β : ℝ) (w : State → ℝ) (x : State)
    (a : m.Action x) :
    action_value m β w x a = m.cost x a + β * (m.transition x a).mean w := by
  simp only [action_value, Stage.action_value, Distribution.mean, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Math Workspace anchor: h-131213e3ffa4572b

The discounted Bellman operator takes the finite minimum of the discounted action values. -/
def bellman (m : Stage.{u, v} State) (β : ℝ) (w : State → ℝ) : State → ℝ :=
  m.bellman (fun y => β * w y)

theorem bellman_le (m : Stage.{u, v} State) (β : ℝ) (w : State → ℝ) (x : State)
    (a : m.Action x) : bellman m β w x ≤ action_value m β w x a :=
  m.bellman_le (fun y => β * w y) x a

theorem exists_minimizing_action (m : Stage.{u, v} State) (β : ℝ) (w : State → ℝ) (x : State) :
    ∃ a : m.Action x, action_value m β w x a = bellman m β w x :=
  m.exists_minimizer (fun y => β * w y) x

/-- The operator obtained by using a fixed deterministic stationary action table. -/
def stationary_operator (m : Stage.{u, v} State) (β : ℝ) (μ : (x : State) → m.Action x)
    (w : State → ℝ) (x : State) : ℝ := action_value m β w x (μ x)

theorem mean_mono (p : Distribution State) {f g : State → ℝ} (h : f ≤ g) :
    p.mean f ≤ p.mean g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem bellman_monotone (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β) :
    Monotone (bellman m β) := by
  intro f g h x
  obtain ⟨a, ha⟩ := exists_minimizing_action m β g x
  calc
    bellman m β f x ≤ action_value m β f x a := bellman_le m β f x a
    _ ≤ action_value m β g x a := by
      rw [action_value_eq, action_value_eq]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (mean_mono _ h) hβ) _
    _ = bellman m β g x := ha

variable [Nonempty State]

/-- Math Workspace anchor: h-131213e3ffa4572b

The maximum absolute value of a function on the nonempty finite state space. -/
def sup_norm (w : State → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x => |w x|)

theorem abs_le_sup_norm (w : State → ℝ) (x : State) : |w x| ≤ sup_norm w :=
  Finset.le_sup' (fun y => |w y|) (Finset.mem_univ x)

theorem sup_norm_le {w : State → ℝ} {r : ℝ} (h : ∀ x, |w x| ≤ r) : sup_norm w ≤ r :=
  Finset.sup'_le _ _ fun x _ => h x

theorem sup_norm_nonneg (w : State → ℝ) : 0 ≤ sup_norm w :=
  (abs_nonneg (w (Classical.arbitrary State))).trans (abs_le_sup_norm w _)

theorem sup_norm_sub_symm (f g : State → ℝ) : sup_norm (f - g) = sup_norm (g - f) := by
  unfold sup_norm
  congr 1
  funext x
  exact abs_sub_comm (f x) (g x)

theorem sup_norm_sub_triangle (f g h : State → ℝ) :
    sup_norm (f - h) ≤ sup_norm (f - g) + sup_norm (g - h) := by
  apply sup_norm_le
  intro x
  exact (abs_sub_le (f x) (g x) (h x)).trans
    (add_le_add (abs_le_sup_norm (f - g) x) (abs_le_sup_norm (g - h) x))

private theorem eq_of_sup_norm_sub_eq_zero {f g : State → ℝ} (h : sup_norm (f - g) = 0) :
    f = g := by
  funext x
  have hx := abs_le_sup_norm (f - g) x
  rw [h] at hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hx (abs_nonneg _)))

private theorem mean_difference_le (p : Distribution State) (f g : State → ℝ) :
    |p.mean f - p.mean g| ≤ sup_norm (f - g) := by
  rw [← p.mean_sub, abs_le]
  constructor
  · simpa only [Distribution.mean_const] using
      mean_mono p (f := fun _ => -sup_norm (f - g)) (g := f - g)
        (fun x => (abs_le.mp (abs_le_sup_norm (f - g) x)).1)
  · simpa only [Distribution.mean_const] using
      mean_mono p (f := f - g) (g := fun _ => sup_norm (f - g))
        (fun x => (abs_le.mp (abs_le_sup_norm (f - g) x)).2)

private theorem action_difference_le (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β)
    (f g : State → ℝ) (x : State) (a : m.Action x) :
    |action_value m β f x a - action_value m β g x a| ≤ β * sup_norm (f - g) := by
  rw [action_value_eq, action_value_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left (mean_difference_le _ f g) hβ

/-- Math Workspace anchor: h-e6da7fc4aae27d55

The Bellman operator contracts the sup distance by the nonnegative discount. -/
theorem bellman_contraction (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β)
    (f g : State → ℝ) :
    sup_norm (bellman m β f - bellman m β g) ≤ β * sup_norm (f - g) := by
  apply sup_norm_le
  intro x
  obtain ⟨a, ha⟩ := exists_minimizing_action m β f x
  obtain ⟨b, hb⟩ := exists_minimizing_action m β g x
  change |bellman m β f x - bellman m β g x| ≤ _
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (action_difference_le m hβ f g x a)).1,
      ha, bellman_le m β g x a]
  · linarith only [(abs_le.mp (action_difference_le m hβ f g x b)).2,
      hb, bellman_le m β f x b]

/-- Math Workspace anchor: h-e6da7fc4aae27d55

The same contraction estimate holds for a fixed stationary action table. -/
theorem stationary_contraction (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β)
    (μ : (x : State) → m.Action x) (f g : State → ℝ) :
    sup_norm (stationary_operator m β μ f - stationary_operator m β μ g) ≤
      β * sup_norm (f - g) :=
  sup_norm_le fun x => action_difference_le m hβ f g x (μ x)

omit [Fintype State] [Nonempty State] in
/-- A monotone map preserving the interval of coordinate bounds has a fixed point.
Take the coordinatewise supremum of all lower solutions in that interval. -/
private theorem fixed_in_interval (F : (State → ℝ) → State → ℝ) (hmono : Monotone F)
    {R : ℝ} (hR : 0 ≤ R)
    (hmap : ∀ w : State → ℝ, (∀ x, |w x| ≤ R) → ∀ x, |F w x| ≤ R) :
    ∃ p, F p = p := by
  let lower : State → ℝ := fun _ => -R
  let solutions : Set (State → ℝ) := {w | (∀ x, |w x| ≤ R) ∧ w ≤ F w}
  let coordinate (x : State) := (fun w : State → ℝ => w x) '' solutions
  let p (x : State) := sSup (coordinate x)
  have hlowerBound (x : State) : |lower x| ≤ R := by simp [lower, abs_of_nonneg hR]
  have hlower : lower ∈ solutions :=
    ⟨hlowerBound, fun x => (abs_le.mp (hmap lower hlowerBound x)).1⟩
  have hnonempty (x : State) : (coordinate x).Nonempty := ⟨lower x, lower, hlower, rfl⟩
  have hupper (x : State) : R ∈ upperBounds (coordinate x) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (abs_le.mp (hw.1 x)).2
  have hbdd (x : State) : BddAbove (coordinate x) := ⟨R, hupper x⟩
  have hle (w : State → ℝ) (hw : w ∈ solutions) : w ≤ p :=
    fun x => le_csSup (hbdd x) ⟨w, hw, rfl⟩
  have hbound (x : State) : |p x| ≤ R :=
    abs_le.mpr ⟨hle lower hlower x, csSup_le (hnonempty x) (hupper x)⟩
  have hpost : p ≤ F p := by
    intro x
    apply csSup_le (hnonempty x)
    rintro _ ⟨w, hw, rfl⟩
    exact (hw.2 x).trans (hmono (hle w hw) x)
  have hFp : F p ∈ solutions := ⟨hmap p hbound, hmono hpost⟩
  exact ⟨p, le_antisymm (hle (F p) hFp) hpost⟩

/-- A monotone operation on the finite coordinate space with discount contraction has a
unique fixed point. -/
theorem contracting_fixed_point (F : (State → ℝ) → State → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hβ' : β < 1) (hmono : Monotone F)
    (hcontract : ∀ f g, sup_norm (F f - F g) ≤ β * sup_norm (f - g)) :
    ∃! p : State → ℝ, F p = p := by
  let R := sup_norm (F 0) / (1 - β)
  have hden : 0 < 1 - β := sub_pos.mpr hβ'
  have hR : 0 ≤ R := div_nonneg (sup_norm_nonneg _) hden.le
  have hR_eq : R * (1 - β) = sup_norm (F 0) := div_mul_cancel₀ _ hden.ne'
  have hmap (w : State → ℝ) (hw : ∀ x, |w x| ≤ R) (x : State) : |F w x| ≤ R := by
    have hbound := hcontract w 0
    rw [sub_zero] at hbound
    calc
      |F w x| ≤ |(F w x - F 0 x)| + |F 0 x| := by
        simpa only [sub_add_cancel] using abs_add_le (F w x - F 0 x) (F 0 x)
      _ ≤ β * R + sup_norm (F 0) := add_le_add
        ((abs_le_sup_norm (F w - F 0) x).trans
          (hbound.trans (mul_le_mul_of_nonneg_left (sup_norm_le hw) hβ)))
        (abs_le_sup_norm (F 0) x)
      _ = R := by nlinarith only [hR_eq]
  obtain ⟨p, hp⟩ := fixed_in_interval F hmono hR hmap
  refine ⟨p, hp, ?_⟩
  intro q hq
  have h := hcontract q p
  rw [hq, hp] at h
  apply eq_of_sup_norm_sub_eq_zero
  refine le_antisymm ?_ (sup_norm_nonneg _)
  by_contra! hpos
  have hprod := mul_pos hden hpos
  nlinarith only [hprod, h]

/-- Math Workspace anchor: h-5c7a65a40d5ec652

In the strictly discounted case the Bellman equation has a unique solution. -/
theorem bellman_fixed_point (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    ∃! p : State → ℝ, bellman m β p = p :=
  contracting_fixed_point _ hβ hβ' (bellman_monotone m hβ) (bellman_contraction m hβ)

/-- Math Workspace anchor: h-5c7a65a40d5ec652

After `n` Bellman updates the initial sup error has been reduced by a factor of at most `β^n`. -/
theorem value_iteration_error (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β)
    {p : State → ℝ} (hp : bellman m β p = p) (w : State → ℝ) (n : ℕ) :
    sup_norm ((bellman m β)^[n] w - p) ≤ β ^ n * sup_norm (w - p) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := bellman_contraction m hβ ((bellman m β)^[n] w) p
      rw [hp] at h
      refine h.trans ((mul_le_mul_of_nonneg_left ih hβ).trans_eq ?_)
      rw [pow_succ]
      ring

theorem value_iteration_converges (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    {p : State → ℝ} (hp : bellman m β p = p) (w : State → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, sup_norm ((bellman m β)^[n] w - p) < ε := by
  by_cases h : sup_norm (w - p) = 0
  · refine ⟨0, fun n _ => (value_iteration_error m hβ hp w n).trans_lt ?_⟩
    simpa [h] using hε
  · have hd := lt_of_le_of_ne (sup_norm_nonneg (w - p)) (Ne.symm h)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hd) hβ'
    refine ⟨N, fun n hn => (value_iteration_error m hβ hp w n).trans_lt ?_⟩
    have hn' : β ^ n ≤ β ^ N := pow_le_pow_of_le_one hβ hβ'.le hn
    exact (mul_le_mul_of_nonneg_right hn' hd.le).trans_lt ((lt_div_iff₀ hd).mp hN)

/-- Math Workspace anchor: h-5c7a65a40d5ec652

The fixed-point error is bounded by the Bellman residual divided by `1 - β`. -/
theorem residual_bound (m : Stage.{u, v} State) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    {p : State → ℝ} (hp : bellman m β p = p) (w : State → ℝ) :
    sup_norm (w - p) ≤ sup_norm (bellman m β w - w) / (1 - β) := by
  have h := bellman_contraction m hβ w p
  rw [hp] at h
  have htriangle := sup_norm_sub_triangle w (bellman m β w) p
  rw [sup_norm_sub_symm w (bellman m β w)] at htriangle
  apply (le_div_iff₀ (sub_pos.mpr hβ')).2
  nlinarith only [h, htriangle]

theorem zero_discount_one_step (m : Stage.{u, v} State) {p : State → ℝ}
    (hp : bellman m 0 p = p) (w : State → ℝ) : bellman m 0 w = p := by
  have h := bellman_contraction m (show (0 : ℝ) ≤ 0 from le_rfl) w p
  rw [hp, zero_mul] at h
  exact eq_of_sup_norm_sub_eq_zero (le_antisymm h (sup_norm_nonneg _))

end

end MathLibrary.StochasticControl.Discounted
