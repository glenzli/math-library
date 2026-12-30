import MathLibrary.ClassicalNumberTheory.TorusRotations

/-! # A rational torus rotation with seven representatives -/

namespace MathLibrary.ClassicalNumberTheory

open Filter Finset Real UnitAddTorus
open scoped BigOperators Topology

noncomputable section

/-- The circle rotation with step two sevenths and initial phase one fourteenth.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
def sevenResidueRotation : ℕ → UnitAddTorus Unit :=
  linearTorusRotation (fun _ => 2 / 7) (fun _ => 1 / 14)

/-- Reduction modulo seven gives the canonical representative at every time.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_representative (n : ℕ) :
    unitCircleRepresentative (sevenResidueRotation n ()) =
      (2 * (((2 * n) % 7 : ℕ) : ℝ) + 1) / 14 := by
  let r := (2 * n) % 7
  let k := (2 * n) / 7
  let x := (2 * (r : ℝ) + 1) / 14
  have hr : r < 7 := Nat.mod_lt _ (by decide)
  have hr' : (r : ℝ) ≤ 6 := by exact_mod_cast (Nat.le_of_lt_succ hr)
  have hx : 0 ≤ x ∧ x < 1 := by
    dsimp [x]
    constructor
    · positivity
    · linarith
  have hdiv : (r : ℝ) + 7 * (k : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast Nat.mod_add_div (2 * n) 7
  have ht : (n : ℝ) * (2 / 7) + 1 / 14 = x + ((k : ℤ) : ℝ) := by
    push_cast
    dsimp only [x]
    linarith
  change unitCircleRepresentative ((((n : ℝ) * (2 / 7) + 1 / 14 : ℝ)) : UnitAddCircle) = x
  simp only [unitCircleRepresentative, AddCircle.coe_equivIco_mk_apply, div_one, mul_one]
  rw [ht, Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

private theorem sevenResidue_injective_on_range (n : ℕ) :
    Set.InjOn (fun j : ℕ => (2 * (n + j)) % 7) (range 7 : Set ℕ) := by
  intro i hi j hj h
  have hm : 2 * (n + i) ≡ 2 * (n + j) [MOD 7] := h
  have hc := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 7 2 = 1) hm
  exact (Nat.ModEq.add_left_cancel' n hc).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

private theorem sevenResidue_image_range (n : ℕ) :
    (range 7).image (fun j => (2 * (n + j)) % 7) = range 7 := by
  apply eq_of_subset_of_card_le
  · exact fun r hr => mem_range.mpr (by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hr
      exact Nat.mod_lt _ (by decide))
  · rw [card_image_of_injOn (sevenResidue_injective_on_range n)]

/-- Every block of seven times visits exactly the seven odd fourteenths.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_representative_block (n : ℕ) :
    (range 7).image (fun j => unitCircleRepresentative (sevenResidueRotation (n + j) ())) =
      (range 7).image (fun r : ℕ => (2 * (r : ℝ) + 1) / 14) := by
  classical
  simp_rw [sevenResidueRotation_representative]
  have h := congrArg (Finset.image (fun r : ℕ => (2 * (r : ℝ) + 1) / 14))
    (sevenResidue_image_range n)
  rw [Finset.image_image] at h
  exact h

/-- The half-open interval selects the first three residues and excludes its right endpoint.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_mem_half (n : ℕ) :
    sevenResidueRotation n ∈ torusHalfOpenBox 0 (fun _ => 1 / 2) ↔ (2 * n) % 7 < 3 := by
  constructor
  · intro h
    have hx := h () (Set.mem_univ ())
    change unitCircleRepresentative (sevenResidueRotation n ()) ∈ Set.Ico (0 : ℝ) (1 / 2) at hx
    rw [sevenResidueRotation_representative] at hx
    have hr : (((2 * n) % 7 : ℕ) : ℝ) < 3 := by linarith [hx.2]
    exact_mod_cast hr
  · intro h i _
    cases i
    change unitCircleRepresentative (sevenResidueRotation n ()) ∈ Set.Ico (0 : ℝ) (1 / 2)
    rw [sevenResidueRotation_representative]
    refine ⟨by positivity, ?_⟩
    have hr : (((2 * n) % 7 : ℕ) : ℝ) < 3 := by exact_mod_cast h
    linarith

private def sevenResidueHit (n : ℕ) : ℕ := if (2 * n) % 7 < 3 then 1 else 0

private theorem sevenResidueHit_seven (n : ℕ) : (∑ j ∈ range 7, sevenResidueHit (n + j)) = 3 := by
  calc
    _ = ∑ r ∈ (range 7).image (fun j => (2 * (n + j)) % 7), (if r < 3 then (1 : ℕ) else 0) := by
      rw [sum_image (sevenResidue_injective_on_range n)]
      rfl
    _ = _ := by
      have hfilter : (range 7).filter (fun r => r < 3) = range 3 := by
        ext r
        simp only [mem_filter, mem_range]
        omega
      rw [sevenResidue_image_range, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one, hfilter, card_range]
      rfl

open scoped Classical in
/-- Each block of seven contains exactly three visits to the half-open interval.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_half_block (n : ℕ) :
    ((range 7).filter (fun j => sevenResidueRotation (n + j) ∈
      torusHalfOpenBox 0 (fun _ => 1 / 2))).card = 3 := by
  classical
  simpa only [sevenResidueHit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    sevenResidueRotation_mem_half] using sevenResidueHit_seven n

private def sevenResidueCount (N : ℕ) : ℕ := ∑ j ∈ range N, sevenResidueHit (j + 1)

private theorem sevenResidueCount_mul (q : ℕ) :
    sevenResidueCount (q * 7) = 3 * q := by
  induction q with
  | zero => simp [sevenResidueCount]
  | succ q ih =>
    rw [Nat.succ_mul, sevenResidueCount, sum_range_add, ← sevenResidueCount, ih]
    have h := sevenResidueHit_seven (q * 7 + 1)
    rw [show (∑ j ∈ range 7, sevenResidueHit (q * 7 + j + 1)) = 3 by
      simpa only [Nat.add_right_comm (q * 7)] using h]
    omega

private theorem sevenResidueFrequency_eq_count (N : ℕ) :
    torusBoxFrequency sevenResidueRotation 0 (fun _ => 1 / 2) N =
      (sevenResidueCount N : ℝ) / N := by
  classical
  have h : ((range N).filter (fun j => sevenResidueRotation (j + 1) ∈
      torusHalfOpenBox 0 (fun _ => 1 / 2))).card = sevenResidueCount N := by
    have hfilters : (range N).filter (fun j => sevenResidueRotation (j + 1) ∈
        torusHalfOpenBox 0 (fun _ => 1 / 2)) =
        (range N).filter (fun j => (2 * (j + 1)) % 7 < 3) := by
      ext j
      simp only [mem_filter]
      exact and_congr_right fun _ => sevenResidueRotation_mem_half (j + 1)
    rw [hfilters]
    simp [sevenResidueCount, sevenResidueHit]
  unfold torusBoxFrequency
  rw [h]

private theorem sevenResidueFrequency_error {N : ℕ} (hN : 0 < N) :
    |torusBoxFrequency sevenResidueRotation 0 (fun _ => 1 / 2) N - 3 / 7| ≤ 6 / (N : ℝ) := by
  let q := N / 7
  let r := N % 7
  let s := ∑ j ∈ range r, sevenResidueHit (q * 7 + j + 1)
  have hNq : q * 7 + r = N := by
    simpa only [q, r, Nat.mul_comm (N / 7) 7, Nat.add_comm] using Nat.mod_add_div N 7
  have hs : s ≤ r := by
    calc
      _ ≤ ∑ _j ∈ range r, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by
        unfold sevenResidueHit
        split_ifs <;> omega
      _ = _ := by simp
  have hr : r ≤ 6 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hc : sevenResidueCount N = 3 * q + s := by
    rw [← hNq, sevenResidueCount, sum_range_add, ← sevenResidueCount, sevenResidueCount_mul]
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNreal : (q : ℝ) * 7 + (r : ℝ) = (N : ℝ) := by exact_mod_cast hNq
  have he : torusBoxFrequency sevenResidueRotation 0 (fun _ => 1 / 2) N - 3 / 7 =
      ((s : ℝ) - (3 / 7) * (r : ℝ)) / (N : ℝ) := by
    rw [sevenResidueFrequency_eq_count, hc]
    push_cast
    calc
      _ = (3 * (q : ℝ) + s) / N - ((3 / 7 : ℝ) * N) / N := by
        rw [mul_div_cancel_right₀ _ hN0.ne']
      _ = _ := by
        rw [← sub_div]
        congr 1
        linarith
  rw [he, abs_div, abs_of_pos hN0]
  apply div_le_div_of_nonneg_right _ hN0.le
  have hs' : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hr' : (r : ℝ) ≤ 6 := by exact_mod_cast hr
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) r],
    by linarith [Nat.cast_nonneg (α := ℝ) r]⟩

/-- The limiting proportion of visits to the half-open interval is three sevenths.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_half_frequency :
    Tendsto (torusBoxFrequency sevenResidueRotation 0 (fun _ => 1 / 2)) atTop (𝓝 (3 / 7)) := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hbound : Tendsto (fun N : ℕ => (6 : ℝ) / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hN.inv_tendsto_atTop.const_mul (6 : ℝ)
  have herror : Tendsto
      (fun N => torusBoxFrequency sevenResidueRotation 0 (fun _ => 1 / 2) N - 3 / 7)
      atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hN =>
      by simpa only [Real.norm_eq_abs] using sevenResidueFrequency_error hN) hbound
  simpa only [sub_add_cancel, zero_add] using herror.add_const (3 / 7 : ℝ)

/-- The seventh Fourier monomial has the constant value minus one.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_seventh_mode (n : ℕ) :
    mFourier (fun _ => (7 : ℤ)) (sevenResidueRotation n) = -1 := by
  rw [sevenResidueRotation, linearTorusRotation_fourier]
  have hphase : (n : ℝ) * torusDot (fun _ : Unit => (7 : ℤ)) (fun _ => 2 / 7) +
      torusDot (fun _ : Unit => (7 : ℤ)) (fun _ => 1 / 14) =
      (((2 * n : ℕ) : ℤ) : ℝ) + 1 / 2 := by
    norm_num [torusDot]
    ring
  rw [hphase, weylExp_add, weylExp_intCast, one_mul, weylExp]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

/-- The seventh Fourier mean is minus one on every nonempty sample.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_seventh_mean {N : ℕ} (hN : 0 < N) :
    torusFourierMean sevenResidueRotation (fun _ => (7 : ℤ)) N = -1 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [torusFourierMean, sevenResidueRotation_seventh_mode, nsmul_eq_mul, hN0]

/-- Exercise 11.1 exhibits a nonzero Fourier mode whose average does not vanish.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_seventh_mean_not_tendsto_zero :
    ¬ Tendsto (torusFourierMean sevenResidueRotation (fun _ => (7 : ℤ))) atTop (𝓝 0) := by
  intro h
  have hneg : Tendsto (torusFourierMean sevenResidueRotation (fun _ => (7 : ℤ)))
      atTop (𝓝 (-1 : ℂ)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hN =>
      (sevenResidueRotation_seventh_mean hN).symm)
  exact (by norm_num : (-1 : ℂ) ≠ 0) (tendsto_nhds_unique hneg h)

/-- The frequency seven witnesses failure of the Weyl vanishing condition.
Math Workspace anchor: h-24ae7c4f8b903fb0 -/
theorem sevenResidueRotation_weyl_obstruction :
    ∃ k : Unit → ℤ, k ≠ 0 ∧ ¬ Tendsto (torusFourierMean sevenResidueRotation k) atTop (𝓝 0) := by
  refine ⟨fun _ => 7, ?_, sevenResidueRotation_seventh_mean_not_tendsto_zero⟩
  intro h
  have h₀ := congrFun h ()
  norm_num at h₀

end

end MathLibrary.ClassicalNumberTheory
