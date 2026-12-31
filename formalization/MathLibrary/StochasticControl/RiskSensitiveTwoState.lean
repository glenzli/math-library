import MathLibrary.StochasticControl.RiskSensitivePolicyGrowth

/-! The two-state models with identical rows or with two absorbing states. -/

open Filter Function
open scoped Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost

noncomputable section

def binaryStageCost (x : Bool) : ℝ := if x then 1 else 0

private theorem certaintyEquivalent_dirac {A : Type*} [Fintype A] {θ : ℝ} (hθ : 0 < θ)
    (x : A) (f : A → ℝ) :
    certaintyEquivalent (Distribution.dirac x) θ f = f x := by
  rw [certaintyEquivalent, exponentialMoment, Distribution.mean_dirac, Real.log_exp,
    mul_div_cancel_left₀ _ hθ.ne']

/-- Math Workspace anchor: h-d52138fd09c454a1

The two original states have their stated costs and absorbing probability rows. -/
def absorbingRiskStage : Stage Bool where
  Action _ := Unit
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition x _ := Distribution.dirac x
  cost x _ := binaryStageCost x

/-- Math Workspace anchor: h-d52138fd09c454a1

The original Bellman operator adds the state cost at its absorbing coordinate. -/
theorem absorbingRiskStage_Bellman {θ : ℝ} (hθ : 0 < θ) (g : Bool → ℝ) (x : Bool) :
    logarithmicBellman θ absorbingRiskStage g x = g x + binaryStageCost x := by
  obtain ⟨a, ha⟩ := (logarithmicBellman_isLeast hθ absorbingRiskStage g x).1
  change binaryStageCost x + certaintyEquivalent (Distribution.dirac x) θ g = _ at ha
  rw [certaintyEquivalent_dirac hθ, add_comm] at ha
  exact ha.symm

/-- Math Workspace anchor: h-d52138fd09c454a1

There is no scalar rate satisfying both original additive equations. -/
theorem absorbingRiskStage_no_eigenpair {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ (h : Bool → ℝ) (rate : ℝ), LogBellmanSolution θ absorbingRiskStage rate h := by
  rintro ⟨h, rate, hs⟩
  unfold LogBellmanSolution at hs
  have h₀ := congrFun hs false
  have h₁ := congrFun hs true
  rw [absorbingRiskStage_Bellman hθ] at h₀ h₁
  simp only [binaryStageCost, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
  linarith only [h₀, h₁]

/-- Math Workspace anchor: h-270885b707bc8d79

The original absorbing Bellman iterate adds the exact running cost over n stages. -/
theorem absorbingRiskStage_iterates {θ : ℝ} (hθ : 0 < θ) (g : Bool → ℝ) (n : ℕ) (x : Bool) :
    ((logarithmicBellman θ absorbingRiskStage)^[n] g) x = g x + (n : ℝ) * binaryStageCost x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', absorbingRiskStage_Bellman hθ, ih]
    push_cast
    ring

/-- Math Workspace anchor: h-270885b707bc8d79

Reference-state normalization yields the two stated coordinates. -/
theorem absorbingRiskStage_relative_iterates {θ : ℝ} (hθ : 0 < θ) (g : Bool → ℝ) (n : ℕ) :
    let f := (logarithmicBellman θ absorbingRiskStage)^[n] g
    normalize false f false = 0 ∧ normalize false f true = g true - g false + (n : ℝ) := by
  dsimp only
  refine ⟨normalize_at _ _, ?_⟩
  simp only [AverageCost.normalize, absorbingRiskStage_iterates hθ, binaryStageCost, Bool.false_eq_true,
    ↓reduceIte, mul_one, mul_zero, add_zero]
  ring

/-- Math Workspace anchor: h-d52138fd09c454a1

The actual finite risk growth tends to the initial state's running cost. -/
theorem absorbingRiskStage_growth {θ : ℝ} (hθ : 0 < θ) (g : Bool → ℝ) (x : Bool) :
    Tendsto (fun n : ℕ => ((logarithmicBellman θ absorbingRiskStage)^[n] g) x / (n : ℝ))
      atTop (𝓝 (binaryStageCost x)) := by
  have hdiv : Tendsto (fun n : ℕ => g x / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => binaryStageCost x + g x / (n : ℝ))
      atTop (𝓝 (binaryStageCost x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [absorbingRiskStage_iterates hθ]
  field_simp [hn'.ne']
  ring

/-- Math Workspace anchor: h-270885b707bc8d79

The original initial states cannot share an asymptotic per-stage risk value. -/
theorem absorbingRiskStage_no_common_growth {θ : ℝ} (hθ : 0 < θ) (g : Bool → ℝ) :
    ¬ ∃ r : ℝ, ∀ x : Bool,
      Tendsto (fun n : ℕ => ((logarithmicBellman θ absorbingRiskStage)^[n] g) x / (n : ℝ))
        atTop (𝓝 r) := by
  rintro ⟨r, hr⟩
  have h₀ := tendsto_nhds_unique (absorbingRiskStage_growth hθ g false) (hr false)
  have h₁ := tendsto_nhds_unique (absorbingRiskStage_growth hθ g true) (hr true)
  norm_num [binaryStageCost] at h₀ h₁
  linarith only [h₀, h₁]

/-- Math Workspace anchor: h-270885b707bc8d79

Both off-diagonal transition probabilities are literally zero. -/
theorem absorbingRiskStage_off_diagonal :
    (absorbingRiskStage.transition false ()).weight true = 0 ∧
      (absorbingRiskStage.transition true ()).weight false = 0 := by
  change (Distribution.dirac false).weight true = 0 ∧ (Distribution.dirac true).weight false = 0
  norm_num [Distribution.dirac]

/-- Math Workspace anchor: h-d52138fd09c454a1

Zero masses can coexist with a unique normalized additive eigenpair in another model. -/
theorem zero_transition_can_have_unique_eigenpair {θ : ℝ} (hθ : 0 < θ) :
    ∃ m : Stage.{0, 0} Bool, (∃ (x : Bool) (a : m.Action x) (y : Bool), (m.transition x a).weight y = 0) ∧
      ∃! p : (Bool → ℝ) × ℝ, p.1 false = 0 ∧ LogBellmanSolution θ m p.2 p.1 := by
  let m := {absorbingRiskStage with transition := fun _ _ => Distribution.dirac false}
  have hstep (f : Bool → ℝ) (x : Bool) : logarithmicBellman θ m f x = binaryStageCost x + f false := by
    obtain ⟨a, ha⟩ := (logarithmicBellman_isLeast hθ m f x).1
    change binaryStageCost x + certaintyEquivalent (Distribution.dirac false) θ f = _ at ha
    rw [certaintyEquivalent_dirac hθ] at ha
    exact ha.symm
  refine ⟨m, ⟨false, (), true, ?_⟩, (binaryStageCost, 0), ⟨rfl, ?_⟩, ?_⟩
  · change (Distribution.dirac false).weight true = 0
    norm_num [Distribution.dirac]
  · funext x
    rw [hstep]
    rfl
  · rintro ⟨f, rate⟩ ⟨hz, hf⟩
    change f false = 0 at hz
    unfold LogBellmanSolution at hf
    have hi (x : Bool) : binaryStageCost x = f x + rate := by
      have hx := congrFun hf x
      change logarithmicBellman θ m f x = f x + rate at hx
      rwa [hstep, hz, add_zero] at hx
    have hr : rate = 0 := by simpa only [hz, zero_add] using (hi false).symm
    refine Prod.ext (funext fun x => ?_) hr
    simpa only [hr, add_zero] using (hi x).symm

def commonRiskRow : Distribution Bool := Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

Both rows have exactly the original probabilities and the original state costs. -/
def commonRowRiskStage : Stage Bool where
  Action _ := Unit
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition _ _ := commonRiskRow
  cost x _ := binaryStageCost x

theorem commonRowRiskStage_Bellman {θ : ℝ} (hθ : 0 < θ) (f : Bool → ℝ) (x : Bool) :
    logarithmicBellman θ commonRowRiskStage f x = binaryStageCost x + certaintyEquivalent commonRiskRow θ f := by
  obtain ⟨a, ha⟩ := (logarithmicBellman_isLeast hθ commonRowRiskStage f x).1
  exact ha.symm

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

Every relative iterate reaches the normalized bias in one step. -/
theorem commonRowRiskStage_relative {θ : ℝ} (hθ : 0 < θ) (f : Bool → ℝ) :
    normalize false (logarithmicBellman θ commonRowRiskStage f) = binaryStageCost := by
  funext x
  rw [AverageCost.normalize, commonRowRiskStage_Bellman hθ, commonRowRiskStage_Bellman hθ]
  simp only [binaryStageCost, Bool.false_eq_true, ↓reduceIte, zero_add, add_sub_cancel_right]

private theorem commonRiskRow_moment :
    exponentialMoment commonRiskRow (Real.log 2) binaryStageCost = 5 / 4 := by
  unfold exponentialMoment commonRiskRow
  rw [Distribution.mean_bernoulli]
  norm_num [binaryStageCost, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

The explicitly normalized bias and logarithmic rate satisfy the actual eigen-equation. -/
theorem commonRowRiskStage_eigenpair :
    binaryStageCost false = 0 ∧
      LogBellmanSolution (Real.log 2) commonRowRiskStage (Real.log (5 / 4) / Real.log 2) binaryStageCost := by
  refine ⟨rfl, funext fun x => ?_⟩
  rw [commonRowRiskStage_Bellman (Real.log_pos (by norm_num)), certaintyEquivalent, commonRiskRow_moment]

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

The zero trial residual is the stated coordinate vector and the explicit rate lies in its interval. -/
theorem commonRowRiskStage_zero_residual :
    (logarithmicBellman (Real.log 2) commonRowRiskStage (fun _ => 0) - (fun _ => 0)) = binaryStageCost ∧
      0 ≤ Real.log (5 / 4) / Real.log 2 ∧ Real.log (5 / 4) / Real.log 2 ≤ 1 := by
  have hθ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, div_nonneg (Real.log_nonneg (by norm_num)) hθ.le, ?_⟩
  · funext x
    simp only [Pi.sub_apply, commonRowRiskStage_Bellman hθ, certaintyEquivalent_const _ hθ, add_zero, sub_zero]
  · exact (div_le_one₀ hθ).mpr (Real.log_le_log (by norm_num) (by norm_num))

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

The residual's actual minimum and maximum are zero and one. -/
theorem commonRowRiskStage_residual_endpoints :
    let r := logarithmicBellman (Real.log 2) commonRowRiskStage (fun _ => 0) - (fun _ => 0)
    lower_value r = 0 ∧ upper_value r = 1 := by
  dsimp only
  rw [commonRowRiskStage_zero_residual.1]
  constructor
  · refine le_antisymm (lower_value_le binaryStageCost false) ?_
    rw [lower_value, Finset.le_inf'_iff]
    intro b _
    cases b <;> norm_num [binaryStageCost]
  · refine le_antisymm ?_ (le_upper_value binaryStageCost true)
    rw [upper_value, Finset.sup'_le_iff]
    intro b _
    cases b <;> norm_num [binaryStageCost]

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

The original row masses are bounded by the two extrema used in the general lemma. -/
theorem commonRowRiskStage_row_mass_range (x : Bool) (a : commonRowRiskStage.Action x) :
    ∀ y : Bool, 1 / 4 ≤ (commonRowRiskStage.transition x a).weight y ∧
      (commonRowRiskStage.transition x a).weight y ≤ 3 / 4 := by
  change ∀ y : Bool, 1 / 4 ≤ commonRiskRow.weight y ∧ commonRiskRow.weight y ≤ 3 / 4
  intro y
  cases y <;> norm_num [commonRiskRow, Distribution.bernoulli]

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

The attained extrema give the general coefficient two thirds. -/
theorem commonRowRiskStage_general_coefficient :
    commonRiskRow.weight true = 1 / 4 ∧ commonRiskRow.weight false = 3 / 4 ∧
      1 - commonRiskRow.weight true / commonRiskRow.weight false = 2 / 3 := by
  norm_num [commonRiskRow, Distribution.bernoulli]

/-- Math Workspace anchor: h-c4a3e8d48e2a5968

The actual difference of Bellman outputs has span zero. -/
theorem commonRowRiskStage_actual_span {θ : ℝ} (hθ : 0 < θ) (f g : Bool → ℝ) :
    span (logarithmicBellman θ commonRowRiskStage f - logarithmicBellman θ commonRowRiskStage g) = 0 := by
  apply le_antisymm _ (span_nonneg _)
  apply span_le_iff_pairwise.mpr
  intro x y
  simp only [Pi.sub_apply, commonRowRiskStage_Bellman hθ]
  linarith

end

end MathLibrary.StochasticControl.ExponentialRisk
