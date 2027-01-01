import MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open scoped BigOperators Classical
noncomputable section

def iMax {d : ℕ} (w : Fin d → ℕ) : ℕ := Finset.univ.sup w

def iRadius {d : ℕ} (w : Fin d → ℕ) : ℝ := (2 : ℝ) ^ (1 / (iMax w : ℝ))

def iGeom (p : ℕ) : PowerSeries ℝ := ∑ k ∈ Finset.range p, PowerSeries.X ^ k

def iWS (R : ℝ) (f : PowerSeries ℝ) : Prop :=
  Summable (fun n : ℕ => ‖PowerSeries.coeff n (PowerSeries.rescale R f)‖)

theorem i_max_ge {d : ℕ} (w : Fin d → ℕ) (i : Fin d) : w i ≤ iMax w :=
  Finset.le_sup (Finset.mem_univ i)

theorem i_max_pos {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    0 < iMax w := (hw ⟨0, hd⟩).trans_le (i_max_ge w ⟨0, hd⟩)

theorem i_max_attained {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ i, w i = iMax w := by
  obtain ⟨i, _, hi⟩ := (Finset.le_sup_iff (i_max_pos hd hw)).mp (show iMax w ≤ iMax w from le_rfl)
  exact ⟨i, (i_max_ge w i).antisymm hi⟩

theorem i_rpow_root {p : ℕ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / (p : ℝ))) ^ p = x := by
  rw [← Real.rpow_mul_natCast hx.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]

theorem i_radius_pow {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    iRadius w ^ iMax w = 2 :=
  i_rpow_root (i_max_pos hd hw) (by norm_num)

theorem i_radius_gt_one {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    1 < iRadius w := by
  unfold iRadius
  have hm : 0 < (iMax w : ℝ) := Nat.cast_pos.mpr (i_max_pos hd hw)
  exact (Real.one_lt_rpow_iff_of_pos (by norm_num : 0 < (2 : ℝ))).mpr
    (Or.inl ⟨by norm_num, one_div_pos.mpr hm⟩)

theorem i_radius_inner {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 1 < R) (hRb : R < iRadius w) (i : Fin d) :
    R ^ w i < 2 := by
  calc
    _ < iRadius w ^ w i := pow_lt_pow_left₀ hRb (by linarith) (hw i).ne'
    _ ≤ iRadius w ^ iMax w := pow_le_pow_right₀ (i_radius_gt_one hd hw).le (i_max_ge w i)
    _ = 2 := i_radius_pow hd hw

theorem i_cancel_prod {A : Type*} [CommRing A] {d : ℕ} (hd : 0 < d)
    (a b : A) (f : Fin d → A) (h : b * a = 1) :
    b * (∏ i, a * f i) = a ^ (d - 1) * ∏ i, f i := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one, pow_succ]
  calc
    _ = (b * a) * (a ^ k * ∏ i, f i) := by ring
    _ = _ := by rw [h, one_mul]

theorem i_geom_factor (p : ℕ) : (1 - PowerSeries.X) * iGeom p = 1 - PowerSeries.X ^ p := by
  rw [mul_comm]
  exact geom_sum_mul_neg _ _

theorem i_series_cancelled {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    iCSeries w = (1 - PowerSeries.X) ^ (d - 1) *
      ∏ i, iGeom (w i) * (iDen (w i))⁻¹ := by
  rw [i_cseries_rational w hw]
  calc
    _ = (1 - PowerSeries.X)⁻¹ *
      ∏ i, (1 - PowerSeries.X) * (iGeom (w i) * (iDen (w i))⁻¹) := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [← i_geom_factor]
      ring
    _ = _ := i_cancel_prod hd _ _ _
      (PowerSeries.inv_mul_cancel _ (by simp))

def iRational {d : ℕ} (w : Fin d → ℕ) (z : ℂ) : ℂ :=
  (1 - z)⁻¹ * ∏ i, (1 - z ^ w i) * (1 - (1/2 : ℂ) * z ^ w i)⁻¹

def iReduced {d : ℕ} (w : Fin d → ℕ) (z : ℂ) : ℂ :=
  (1 - z) ^ (d - 1) * ∏ i, (∑ k ∈ Finset.range (w i), z ^ k) *
    (1 - (1/2 : ℂ) * z ^ w i)⁻¹

theorem i_rational_cancelled {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) {z : ℂ} (hz : z ≠ 1) :
    iRational w z = iReduced w z := by
  unfold iRational iReduced
  calc
    _ = (1 - z)⁻¹ * ∏ i, (1 - z) *
        ((∑ k ∈ Finset.range (w i), z ^ k) * (1 - (1/2 : ℂ) * z ^ w i)⁻¹) := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [← geom_sum_mul_neg z (w i)]
      ring
    _ = _ := i_cancel_prod hd _ _ _ (inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hz)))

theorem i_den_root_bound {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (i : Fin d) {z : ℂ} (hz : 1 - (1/2 : ℂ) * z ^ w i = 0) :
    iRadius w ≤ ‖z‖ := by
  have H : (1/2 : ℂ) * z ^ w i = 1 := (sub_eq_zero.mp hz).symm
  have H' : z ^ w i = 2 := by linear_combination 2 * H
  have Hn : ‖z‖ ^ w i = (2 : ℝ) := by
    rw [← norm_pow, H']
    norm_num
  by_contra! h
  have hlt : ‖z‖ ^ w i < iRadius w ^ w i := pow_lt_pow_left₀ h (norm_nonneg _) (hw i).ne'
  have hle := pow_le_pow_right₀ (i_radius_gt_one hd hw).le (i_max_ge w i)
  rw [i_radius_pow hd hw] at hle
  linarith

theorem i_reduced_differentiable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ}
    (hw : ∀ i, 0 < w i) {z : ℂ} (hz : ‖z‖ < iRadius w) :
    DifferentiableAt ℂ (iReduced w) z := by
  have hprod : ∀ s : Finset (Fin d), DifferentiableAt ℂ
      (fun y : ℂ => ∏ i ∈ s, (∑ k ∈ Finset.range (w i), y ^ k) *
        (1 - (1/2 : ℂ) * y ^ w i)⁻¹) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; fun_prop
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hsum : DifferentiableAt ℂ (fun y : ℂ => ∑ k ∈ Finset.range (w i), y ^ k) z := by fun_prop
      have hn : 1 - (1/2 : ℂ) * z ^ w i ≠ 0 := fun he => (not_le_of_gt hz) (i_den_root_bound hd hw i he)
      have hinv : DifferentiableAt ℂ (fun y : ℂ => (1 - (1/2 : ℂ) * y ^ w i)⁻¹) z :=
        DifferentiableAt.inv (by fun_prop) hn
      exact (hsum.mul hinv).mul ih
  unfold iReduced
  exact (by fun_prop : DifferentiableAt ℂ (fun y : ℂ => (1 - y) ^ (d - 1)) z).mul (hprod Finset.univ)

theorem i_reduced_continuous {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    ContinuousAt (iReduced w) 1 := by
  apply (i_reduced_differentiable hd hw (z := 1) ?_).continuousAt
  rw [norm_one]
  exact i_radius_gt_one hd hw

theorem i_ws_X_pow (R : ℝ) (k : ℕ) : iWS R (PowerSeries.X ^ k) := by
  unfold iWS
  apply summable_of_ne_finset_zero (s := {k})
  intro n hn
  have h : n ≠ k := by simpa using hn
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_X_pow, if_neg h, mul_zero, norm_zero]

theorem i_ws_one (R : ℝ) : iWS R 1 := by simpa using i_ws_X_pow R 0

theorem i_ws_add {R : ℝ} {f g : PowerSeries ℝ} (hf : iWS R f) (hg : iWS R g) :
    iWS R (f + g) := by
  unfold iWS at *
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hf.add hg)
  intro n
  rw [map_add, map_add]
  exact norm_add_le _ _

theorem i_ws_neg {R : ℝ} {f : PowerSeries ℝ} (hf : iWS R f) : iWS R (-f) := by
  simpa only [iWS, map_neg, norm_neg] using hf

theorem i_ws_sub {R : ℝ} {f g : PowerSeries ℝ} (hf : iWS R f) (hg : iWS R g) :
    iWS R (f - g) := by rw [sub_eq_add_neg]; exact i_ws_add hf (i_ws_neg hg)

theorem i_ws_mul {R : ℝ} {f g : PowerSeries ℝ} (hf : iWS R f) (hg : iWS R g) :
    iWS R (f * g) := by
  simpa only [iWS, map_mul, PowerSeries.coeff_mul] using
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg)

theorem i_ws_pow {R : ℝ} {f : PowerSeries ℝ} (hf : iWS R f) (n : ℕ) :
    iWS R (f ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using i_ws_one R
  | succ n ih => rw [pow_succ]; exact i_ws_mul ih hf

theorem i_ws_sum {ι : Type*} {R : ℝ} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, iWS R (f i)) : iWS R (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, iWS, map_zero, norm_zero]; exact summable_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact i_ws_add (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem i_ws_prod {ι : Type*} {R : ℝ} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, iWS R (f i)) : iWS R (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using i_ws_one R
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact i_ws_mul (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem i_ws_geom (R : ℝ) (p : ℕ) : iWS R (iGeom p) :=
  i_ws_sum _ _ (fun k _ => i_ws_X_pow R k)

theorem i_den_coeff {p : ℕ} (hp : 0 < p) (n : ℕ) :
    PowerSeries.coeff n (iDen p)⁻¹ = if p ∣ n then (1/2 : ℝ) ^ (n / p) else 0 := by
  rw [← i_expand_den hp, ← i_expand_den_inverse hp, PowerSeries.coeff_expand, m_den_inv,
    PowerSeries.coeff_rescale, mGeo, PowerSeries.coeff_mk]
  simp

theorem i_ws_den {R : ℝ} (hR : 0 < R) {p : ℕ} (hp : 0 < p) (hRp : R ^ p < 2) :
    iWS R (iDen p)⁻¹ := by
  let q : ℝ := (R ^ p / 2) ^ (1 / (p : ℝ))
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hqpow : q ^ p = R ^ p / 2 := i_rpow_root hp (by positivity)
  have hq : q < 1 := by
    by_contra! H
    have H' : 1 ≤ q ^ p := one_le_pow₀ H
    rw [hqpow] at H'
    linarith
  unfold iWS
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one hqpos.le hq)
  intro n
  rw [PowerSeries.coeff_rescale, i_den_coeff hp]
  split_ifs with H
  · obtain ⟨u, rfl⟩ := H
    rw [Nat.mul_div_cancel_left _ hp, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply le_of_eq
    rw [pow_mul R p u, pow_mul q p u, hqpow, ← mul_pow]
    congr 1
    ring
  · rw [mul_zero, norm_zero]
    positivity

theorem i_ws_coeff {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 1 < R) (hRb : R < iRadius w) :
    iWS R (iCSeries w) := by
  rw [i_series_cancelled hd w hw]
  refine i_ws_mul (i_ws_pow (i_ws_sub (i_ws_one R) (by simpa using i_ws_X_pow R 1)) (d - 1)) ?_
  exact i_ws_prod _ _ (fun i _ => i_ws_mul (i_ws_geom R (w i))
    (i_ws_den (by linarith) (hw i) (i_radius_inner hd hw hR hRb i)))

theorem i_weighted_abs_summable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 1 < R) (hRb : R < iRadius w) :
    Summable (fun n : ℕ => R ^ n * |iCoeff w n|) := by
  have H := i_ws_coeff hd hw hR hRb
  unfold iWS at H
  simpa only [PowerSeries.coeff_rescale, iCSeries, PowerSeries.coeff_mk, Real.norm_eq_abs,
    abs_mul, abs_pow, abs_of_pos (show 0 < R by linarith)] using H

/-- Math Workspace anchor: h-364f0309840e97be -/
theorem i_coeff_exp_bound {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 1 < R) (hRb : R < iRadius w) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |iCoeff w n| ≤ C * (R⁻¹) ^ n := by
  have H := i_weighted_abs_summable hd hw hR hRb
  have hpos : 0 < R := by linarith
  let C : ℝ := 1 + ∑' n : ℕ, R ^ n * |iCoeff w n|
  have hC : 0 < C := by
    have hn : 0 ≤ ∑' n : ℕ, R ^ n * |iCoeff w n| := tsum_nonneg (fun _ => by positivity)
    dsimp [C]
    linarith
  refine ⟨C, hC, fun n => ?_⟩
  have hle := H.le_tsum n (fun _ _ => by positivity)
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hpos _)).mpr
  calc
    _ = R ^ n * |iCoeff w n| := mul_comm _ _
    _ ≤ _ := by dsimp [C]; linarith

theorem i_abs_summable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    Summable (fun n : ℕ => |iCoeff w n|) := by
  let R : ℝ := (1 + iRadius w) / 2
  have hb := i_radius_gt_one hd hw
  have hR : 1 < R := by dsimp [R]; linarith
  have hRb : R < iRadius w := by dsimp [R]; linarith
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (i_weighted_abs_summable hd hw hR hRb)
  intro n
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hR.le (n := n)) (abs_nonneg (iCoeff w n))

theorem i_square_summable_radius {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    Summable (fun n : ℕ => iRadius w ^ n * (iCoeff w n) ^ 2) := by
  let B : ℝ := iRadius w
  let R : ℝ := (1 + B) / 2
  have hb : 1 < B := i_radius_gt_one hd hw
  have hb0 : 0 < B := by linarith
  have hR : 1 < R := by dsimp [R]; linarith
  have hRb : R < iRadius w := by change R < B; dsimp [R]; linarith
  have hR0 : 0 < R := by linarith
  have hBR : B < R ^ 2 := by
    dsimp [R]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]
  let q : ℝ := B * (R⁻¹) ^ 2
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := by
    dsimp [q]
    rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hBR
  obtain ⟨C, hC, hbound⟩ := i_coeff_exp_bound hd hw hR hRb
  have hg := (summable_geometric_of_lt_one hq0 hq).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hg
  intro n
  have H := pow_le_pow_left₀ (abs_nonneg _) (hbound n) 2
  rw [sq_abs] at H
  change B ^ n * (iCoeff w n) ^ 2 ≤ C ^ 2 * q ^ n
  calc
    _ ≤ B ^ n * (C * (R⁻¹) ^ n) ^ 2 := mul_le_mul_of_nonneg_left H (by positivity)
    _ = C ^ 2 * q ^ n := by
      unfold q
      rw [mul_pow B, mul_pow C, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      ring

/-- Math Workspace anchor: h-364f0309840e97be -/
theorem i_square_summable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / (iMax w : ℝ)) * (iCoeff w n) ^ 2) := by
  apply (i_square_summable_radius hd hw).congr
  intro n
  congr 1
  unfold iRadius
  rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  ring

theorem i_zero_index {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    iIndex w 0 = {0} := by
  ext u
  rw [i_index_mem hw, Finset.mem_singleton]
  constructor
  · intro H
    funext i
    have hterm : w i * u i ≤ iCost w u :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (w j * u j)) (Finset.mem_univ i)
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero (hterm.trans H))).resolve_left (hw i).ne'
  · rintro rfl
    simp [iCost]

theorem i_coeff_zero {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) : iCoeff w 0 = 1 := by
  rw [iCoeff, i_zero_index hw, Finset.sum_singleton]
  simp [gV]

theorem i_outer_weight {d : ℕ} {w j : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (L : ℕ) {x : Fin d → ℝ} (hx : ∀ i, x i ∈ rH (j i)) (hq : iCost w j = L) :
    iWeight w L x = (1/2 : ℝ) ^ mLevel j ∧ iWeight w L x ≠ 0 := by
  rw [i_weight_actual hw L hx hq.le, hq, Nat.sub_self, i_coeff_zero hw, mul_one]
  exact ⟨rfl, by positivity⟩

/-- Math Workspace anchor: h-364f0309840e97be -/
theorem integer_weighted_decay_complete {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) :
    0 < iMax w ∧ (∀ i, w i ≤ iMax w) ∧ (∃ i, w i = iMax w) ∧ iRadius w ^ iMax w = 2 ∧ 1 < iRadius w ∧
    iCSeries w = (1 - PowerSeries.X) ^ (d - 1) * ∏ i, iGeom (w i) * (iDen (w i))⁻¹ ∧
    (∀ z : ℂ, z ≠ 1 → iRational w z = iReduced w z) ∧
    (∀ i : Fin d, ∀ z : ℂ, 1 - (1/2 : ℂ) * z ^ w i = 0 → iRadius w ≤ ‖z‖) ∧
    (∀ z : ℂ, ‖z‖ < iRadius w → DifferentiableAt ℂ (iReduced w) z) ∧
    ContinuousAt (iReduced w) 1 ∧
    (∀ R : ℝ, 1 < R → R < iRadius w →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |iCoeff w n| ≤ C * (R⁻¹) ^ n) ∧
    Summable (fun n : ℕ => |iCoeff w n|) ∧
    Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) / (iMax w : ℝ)) * (iCoeff w n) ^ 2) ∧
    iCoeff w 0 = 1 ∧
    (∀ L : ℕ, ∀ j : Fin d → ℕ, ∀ x : Fin d → ℝ, (∀ i, x i ∈ rH (j i)) →
      iCost w j = L → iWeight w L x = (1/2 : ℝ) ^ mLevel j ∧ iWeight w L x ≠ 0) :=
  ⟨i_max_pos hd hw, i_max_ge w, i_max_attained hd hw, i_radius_pow hd hw, i_radius_gt_one hd hw,
    i_series_cancelled hd w hw, fun _ hz => i_rational_cancelled hd w hz,
    fun i _ hz => i_den_root_bound hd hw i hz, fun _ hz => i_reduced_differentiable hd hw hz,
    i_reduced_continuous hd hw, fun _ hR hRb => i_coeff_exp_bound hd hw hR hRb,
    i_abs_summable hd hw, i_square_summable hd hw, i_coeff_zero hw, fun L _ _ hx hq => i_outer_weight hw L hx hq⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
