import MathLibrary.StochasticControl.BlackwellAverage

/-! The one-state cost-zero/cost-one example with oscillating expected averages. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.Discounted.BlackwellExamples

open AverageCost Occupation

noncomputable section

def zeroOneModel : Stage Unit where
  Action _ := Bool
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition _ _ := Distribution.dirac ()
  cost _ b := if b then 1 else 0

private def timetable (b : ℕ → Bool) : Strategy zeroOneModel () :=
  fun {t} {_} _ => Distribution.dirac (b t)

private theorem timetable_stepCost_from_history (b : ℕ → Bool) (n : ℕ)
    {t : ℕ} {y : Unit} (h : History zeroOneModel () t y) :
    (jointAfter (timetable b) n h).mean (fun i => zeroOneModel.cost i.1 i.2) =
      if b (t + n) then 1 else 0 := by
  induction n generalizing t y with
  | zero =>
    change (mix (Distribution.dirac (b t))
      (fun a => Distribution.dirac (⟨y, a⟩ : Cell zeroOneModel))).mean
      (fun i => zeroOneModel.cost i.1 i.2) = _
    rw [mean_mix, Distribution.mean_dirac, Distribution.mean_dirac, Nat.add_zero]
    rfl
  | succ n ih =>
    have ht (y : Unit) (a : zeroOneModel.Action y) :
        zeroOneModel.transition y a = Distribution.dirac () := rfl
    simp only [jointAfter, mean_mix, timetable, Distribution.mean_dirac, ht, ih,
      Nat.add_right_comm t 1 n, Nat.add_assoc]

private theorem timetable_stepCost (b : ℕ → Bool) (n : ℕ) :
    expectedStepCost (timetable b) n = if b n then 1 else 0 := by
  simpa only [expectedStepCost, Nat.zero_add] using timetable_stepCost_from_history b n History.start

/-- Math Workspace anchor: h-d9a972662ddeaed8

Use exactly the double-exponential block lengths prescribed by the answer. -/
def blockLength (j : ℕ) : ℕ := 2 ^ (2 ^ (j + 1))

def blockEnd (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, blockLength i

open Classical in
private def blockAction (n : ℕ) : Bool :=
  if ∃ j : ℕ, j % 2 = 1 ∧ blockEnd j ≤ n ∧ n < blockEnd (j + 1) then true else false

/-- Math Workspace anchor: h-d9a972662ddeaed8

The nonstationary strategy chooses the action from the round's prescribed block. -/
def oscillatingStrategy : Strategy zeroOneModel () := timetable blockAction

private theorem blockLength_mono : Monotone blockLength :=
  fun _ _ h => pow_le_pow_right₀ (by decide) (pow_le_pow_right₀ (by decide) (Nat.add_le_add_right h 1))

private theorem blockLength_pos (n : ℕ) : 0 < blockLength n := by unfold blockLength; positivity

private theorem blockEnd_strictMono : StrictMono blockEnd := by
  apply strictMono_nat_of_lt_succ
  intro n
  change blockEnd n < ∑ i ∈ Finset.range (n + 1), blockLength i
  rw [Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (blockLength_pos n)

private theorem le_blockEnd (n : ℕ) : n ≤ blockEnd n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [blockEnd, Finset.sum_range_succ]
    exact Nat.add_le_add ih (blockLength_pos n)

private theorem blockAction_in_block {j k : ℕ} (hj : blockEnd j ≤ k) (hk : k < blockEnd (j + 1)) :
    blockAction k = (j % 2 == 1) := by
  classical
  by_cases h : j % 2 = 1
  · simp [blockAction, h, show ∃ i : ℕ, i % 2 = 1 ∧ blockEnd i ≤ k ∧ k < blockEnd (i + 1)
      from ⟨j, h, hj, hk⟩]
  · have hn : ¬ ∃ i : ℕ, i % 2 = 1 ∧ blockEnd i ≤ k ∧ k < blockEnd (i + 1) := by
      rintro ⟨i, hi, hi₁, hi₂⟩
      have he : i = j := by
        have h₁ : ¬ i < j := fun hij => (not_lt_of_ge hj)
          (hi₂.trans_le (blockEnd_strictMono.monotone (Nat.succ_le_of_lt hij)))
        have h₂ : ¬ j < i := fun hji => (not_lt_of_ge hi₁)
          (hk.trans_le (blockEnd_strictMono.monotone (Nat.succ_le_of_lt hji)))
        omega
      exact h (he ▸ hi)
    simp [blockAction, h, hn]

private theorem blockLength_large (j : ℕ) : (j + 1) ^ 2 ≤ blockLength j := by
  have htwo : 2 * (j + 1) ≤ 2 ^ (j + 1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j + 1 + 1 = j + 1 + 1 by rfl, pow_succ]
      omega
  calc
    _ ≤ (2 ^ (j + 1)) ^ 2 :=
      Nat.pow_le_pow_left (show j + 1 < 2 ^ (j + 1) from Nat.lt_two_pow_self).le 2
    _ = 2 ^ (2 * (j + 1)) := by rw [← pow_mul, Nat.mul_comm (j + 1)]
    _ ≤ _ := pow_le_pow_right₀ (by decide) htwo

private theorem blockLength_succ (j : ℕ) : blockLength (j + 1) = blockLength j ^ 2 := by
  unfold blockLength
  rw [pow_succ 2 (j + 1), pow_mul]

private theorem block_prefix_ratio_le (j : ℕ) :
    (blockEnd (j + 1) : ℝ) / (blockEnd (j + 2) : ℝ) ≤ 1 / (j + 1 : ℝ) := by
  have hp : (0 : ℝ) < blockEnd (j + 2) := by
    exact_mod_cast (by have := le_blockEnd (j + 2); omega : 0 < blockEnd (j + 2))
  have hpos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  apply (div_le_div_iff₀ hp hpos).2
  have hu : blockEnd (j + 1) ≤ (j + 1) * blockLength j := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (j + 1), blockLength j :=
        Finset.sum_le_sum fun i hi => blockLength_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = _ := by simp
  have hl : blockLength j ^ 2 ≤ blockEnd (j + 2) := by
    rw [← blockLength_succ, blockEnd, Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  rw [one_mul]
  have he : blockEnd (j + 1) * (j + 1) ≤ blockEnd (j + 2) := calc
    blockEnd (j + 1) * (j + 1) ≤ ((j + 1) * blockLength j) * (j + 1) :=
      Nat.mul_le_mul_right _ hu
    _ = (j + 1) ^ 2 * blockLength j := by ring
    _ ≤ blockLength j ^ 2 := by
      simpa only [pow_two] using (Nat.mul_le_mul_right (blockLength j) (blockLength_large j))
    _ ≤ blockEnd (j + 2) := hl
  exact_mod_cast he

private theorem zeroOne_expected_bounds (π : Strategy zeroOneModel ()) (n : ℕ) :
    0 ≤ expectedStepCost π n ∧ expectedStepCost π n ≤ 1 := by
  let p := jointAfter π n History.start
  refine ⟨p.mean_nonneg (fun i => ?_), ?_⟩
  · change 0 ≤ if (show Bool from i.2) then (1 : ℝ) else 0
    split <;> norm_num
  · simpa only [expectedStepCost, Distribution.mean_const] using
      mean_mono p (f := fun i => zeroOneModel.cost i.1 i.2) (g := fun _ => 1)
        (fun i => by
          change (if (show Bool from i.2) then (1 : ℝ) else 0) ≤ 1
          split <;> norm_num)

private theorem zeroOne_mean_bounds (π : Strategy zeroOneModel ()) (n : ℕ) :
    0 ≤ cesaroMean (expectedStepCost π) n ∧ cesaroMean (expectedStepCost π) n ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (zeroOne_expected_bounds π i).1) (by positivity), ?_⟩
  exact (abs_le.mp (cesaroMean_abs_le (fun i => by
    rw [abs_of_nonneg (zeroOne_expected_bounds π i).1]
    exact (zeroOne_expected_bounds π i).2) n)).2

private theorem oscillating_end_gap (j : ℕ) :
    |cesaroMean (expectedStepCost oscillatingStrategy) (blockEnd (j + 1) - 1) -
      (if j % 2 = 1 then 1 else 0)| ≤ (blockEnd j : ℝ) / blockEnd (j + 1) := by
  let N := blockEnd (j + 1)
  let c : ℝ := if j % 2 = 1 then 1 else 0
  let a := expectedStepCost oscillatingStrategy
  have hN : 0 < N := (Nat.zero_lt_succ _).trans_le (le_blockEnd (j + 1))
  have hNc : (0 : ℝ) < N := by exact_mod_cast hN
  have hcast : (((N - 1 : ℕ) : ℝ) + 1) = N := by
    exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN.ne'))
  have hconst (k : ℕ) (hk : blockEnd j ≤ k) (hkN : k < N) : a k = c := by
    change expectedStepCost (timetable blockAction) k = _
    rw [timetable_stepCost, blockAction_in_block hk hkN]
    simp [c]
  have hc : 0 ≤ c ∧ c ≤ 1 := by dsimp [c]; split <;> norm_num
  have hsum : (∑ k ∈ Finset.range N, |a k - c|) ≤ blockEnd j := by
    rw [← Finset.sum_subset (Finset.range_mono (blockEnd_strictMono.monotone (Nat.le_succ j)))
      (fun k hki hk => by
        rw [hconst k (le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))) (Finset.mem_range.mp hki),
          sub_self, abs_zero])]
    calc
      _ ≤ ∑ _k ∈ Finset.range (blockEnd j), (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        have hb := zeroOne_expected_bounds oscillatingStrategy k
        exact abs_le.mpr ⟨by linarith only [hb.1, hc.2], by linarith only [hb.2, hc.1]⟩
      _ = _ := by simp [nsmul_eq_mul]
  change |cesaroMean a (N - 1) - c| ≤ (blockEnd j : ℝ) / N
  rw [cesaroMean, hcast, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN.ne')]
  have he : (∑ k ∈ Finset.range N, a k) / N - c = (∑ k ∈ Finset.range N, (a k - c)) / N := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hNc]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum) hNc.le

private theorem block_horizons_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => blockEnd (2 * n + d) - 1) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  exact ⟨k, fun n hn => by have h := le_blockEnd (2 * n + d); omega⟩

private theorem even_odd_block_means (p : ℕ) (hp : p = 2 ∨ p = 3) :
    Tendsto (fun n : ℕ => cesaroMean (expectedStepCost oscillatingStrategy)
      (blockEnd (2 * n + p + 1) - 1)) atTop (𝓝 (if p = 2 then 0 else 1)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsub : Tendsto (fun n : ℕ => 2 * n + p) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun k => ⟨k, fun n hn => by omega⟩
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hsub
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  have he : (if (2 * n + p) % 2 = 1 then (1 : ℝ) else 0) = if p = 2 then 0 else 1 := by
    rcases hp with rfl | rfl <;> simp [Nat.add_mod]
  have h := oscillating_end_gap (2 * n + p)
  rw [he] at h
  have hp' : 0 < 2 * n + p := by omega
  have hidx : 2 * n + p - 1 + 1 = 2 * n + p := Nat.sub_add_cancel hp'
  have hb := block_prefix_ratio_le (2 * n + p - 1)
  rw [hidx, show 2 * n + p - 1 + 2 = 2 * n + p + 1 by omega] at hb
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp'.ne'),
    Nat.cast_one, sub_add_cancel] using h.trans hb

/-- Math Workspace anchor: h-d9a972662ddeaed8

The actual lower average is zero and the actual upper average is one. -/
theorem oscillating_average_liminf_limsup :
    liminf (cesaroMean (expectedStepCost oscillatingStrategy)) atTop = 0 ∧
      limsup (cesaroMean (expectedStepCost oscillatingStrategy)) atTop = 1 := by
  let f := cesaroMean (expectedStepCost oscillatingStrategy)
  let E (n : ℕ) := blockEnd (2 * n + 3) - 1
  let O (n : ℕ) := blockEnd (2 * n + 4) - 1
  have hE := block_horizons_tendsto (d := 3) (by decide)
  have hO := block_horizons_tendsto (d := 4) (by decide)
  have hz : Tendsto (f ∘ E) atTop (𝓝 0) := by simpa [f, E, Function.comp_def] using even_odd_block_means 2 (Or.inl rfl)
  have ho : Tendsto (f ∘ O) atTop (𝓝 1) := by simpa [f, O, Function.comp_def] using even_odd_block_means 3 (Or.inr rfl)
  have hL (F : Filter ℕ) : F.IsBoundedUnder (· ≥ ·) f :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (zeroOne_mean_bounds oscillatingStrategy n).1)
  have hU (F : Filter ℕ) : F.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (zeroOne_mean_bounds oscillatingStrategy n).2)
  have hlow : liminf f atTop ≤ 0 := by
    have he := liminf_le_liminf_of_le hE (hL atTop) ((hU (map E atTop)).isCoboundedUnder_ge)
    have hw : liminf f (map E atTop) = 0 := by
      simpa only [Filter.liminf, Filter.map_map] using hz.liminf_eq
    exact he.trans_eq hw
  have hhigh : 1 ≤ limsup f atTop := by
    have he := limsup_le_limsup_of_le hO ((hL (map O atTop)).isCoboundedUnder_le) (hU atTop)
    have hw : limsup f (map O atTop) = 1 := by
      simpa only [Filter.limsup, Filter.map_map] using ho.limsup_eq
    exact hw.ge.trans he
  change liminf f atTop = 0 ∧ limsup f atTop = 1
  refine ⟨le_antisymm hlow (le_liminf_of_le (hU atTop).isCoboundedUnder_ge ?_),
    le_antisymm (limsup_le_of_le (hL atTop).isCoboundedUnder_le ?_) hhigh⟩
  · exact Eventually.of_forall fun n => (zeroOne_mean_bounds oscillatingStrategy n).1
  · exact Eventually.of_forall fun n => (zeroOne_mean_bounds oscillatingStrategy n).2

/-- Math Workspace anchor: h-d9a972662ddeaed8

Always choosing zero attains the optimal discounted and upper-average values. -/
theorem always_zero_optimal :
    (∀ β ∈ Set.Ioo (0 : ℝ) 1,
      IsLeast (Set.range fun π : Strategy zeroOneModel () => infinite_cost β π) 0) ∧
    IsLeast (Set.range fun π : Strategy zeroOneModel () =>
      limsup (cesaroMean (expectedStepCost π)) atTop) 0 := by
  let q : Strategy zeroOneModel () := fun {_} {_} h => timetable (fun _ => false) h
  have hq (n : ℕ) : expectedStepCost q n = 0 := by simpa [q] using timetable_stepCost (fun _ => false) n
  constructor
  · intro β hβ
    refine ⟨⟨q, ?_⟩, ?_⟩
    · change infinite_cost β q = 0
      rw [infinite_cost_eq_joint_series hβ.1.le hβ.2 q]
      change (∑' n, β ^ n * expectedStepCost q n) = 0
      simp [hq]
    · rintro _ ⟨π, rfl⟩
      change 0 ≤ infinite_cost β π
      rw [infinite_cost_eq_joint_series hβ.1.le hβ.2 π]
      exact tsum_nonneg fun n => mul_nonneg (pow_nonneg hβ.1.le n) (zeroOne_expected_bounds π n).1
  · refine ⟨⟨q, ?_⟩, ?_⟩
    · have he : cesaroMean (expectedStepCost q) = fun _ => 0 := by funext n; simp [cesaroMean, hq]
      change limsup (cesaroMean (expectedStepCost q)) atTop = 0
      rw [he]
      exact tendsto_const_nhds.limsup_eq
    · rintro _ ⟨π, rfl⟩
      exact le_limsup_of_frequently_le
        (Eventually.of_forall fun n => (zeroOne_mean_bounds π n).1).frequently
        (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (zeroOne_mean_bounds π n).2))

end

end MathLibrary.StochasticControl.Discounted.BlackwellExamples
