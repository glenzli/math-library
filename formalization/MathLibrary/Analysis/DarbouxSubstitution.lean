import MathLibrary.Analysis.DarbouxStep
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Substitution for one-variable Darboux integrals

A closed-interval derivative is specified only in the interior. The same
continuous extension supplies the endpoint values for continuous change of
variables. Piecewise substitution permits arbitrary integrand values at the cuts.
-/

open Filter Set
open scoped BigOperators Interval Topology

namespace MathLibrary.Analysis.Darboux

/-- Closed-interval (C^1) data with a continuous extension of the derivative. -/
structure ClosedIntervalC1 (g g' : ℝ → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  continuousOn : ContinuousOn g (Icc a b)
  continuousOn_derivative : ContinuousOn g' (Icc a b)
  hasDerivAt : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t

/-- An endpoint value of the continuous derivative extension is determined
by its interior values. -/
theorem ClosedIntervalC1.unique_extension {g g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : ClosedIntervalC1 g g₁ a b) (h₂ : ClosedIntervalC1 g g₂ a b) :
    EqOn g₁ g₂ (Icc a b) := by
  have heq : EqOn g₁ g₂ (Ioo a b) :=
    fun t ht => (h₁.hasDerivAt t ht).unique (h₂.hasDerivAt t ht)
  exact heq.of_subset_closure h₁.continuousOn_derivative h₂.continuousOn_derivative
    Ioo_subset_Icc_self (by rw [closure_Ioo h₁.lt.ne])

/-- Oriented change of variables on any pair of points of the parameter
interval. Both integrands are Darboux integrable between their endpoints. -/
theorem orientedIntegral_substitution {g g' f : ℝ → ℝ} {A B C D a b : ℝ}
    (hg : ClosedIntervalC1 g g' A B) (ha : a ∈ Icc A B) (hb : b ∈ Icc A B)
    (himage : MapsTo g (Icc A B) (Icc C D)) (hf : ContinuousOn f (Icc C D)) :
    IntegrableOn (fun t => f (g t) * g' t) (min a b) (max a b) ∧
      IntegrableOn f (min (g a) (g b)) (max (g a) (g b)) ∧
      orientedIntegral (fun t => f (g t) * g' t) a b = orientedIntegral f (g a) (g b) := by
  have hs := uIcc_subset_Icc ha hb
  have hG := hg.continuousOn.mono hs
  have hG' := hg.continuousOn_derivative.mono hs
  have hmap : MapsTo g (uIcc a b) (Icc C D) := fun _ ht => himage (hs ht)
  have hleft : ContinuousOn (fun t => f (g t) * g' t) (uIcc a b) := (hf.comp hG hmap).mul hG'
  have hright := hf.mono (uIcc_subset_Icc (himage ha) (himage hb))
  have hder : ∀ t ∈ Ioo (min a b) (max a b), HasDerivWithinAt g (g' t) (Ioi t) t :=
    fun t ht => (hg.hasDerivAt t
      ⟨lt_of_le_of_lt (le_min ha.1 hb.1) ht.1, lt_of_lt_of_le ht.2 (max_le ha.2 hb.2)⟩).hasDerivWithinAt
  have hfc : ContinuousOn f (g '' uIcc a b) := hf.mono (mapsTo_iff_image_subset.mp hmap)
  refine ⟨integrableOn_of_continuousOn min_le_max hleft,
    integrableOn_of_continuousOn min_le_max hright, ?_⟩
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hleft,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hright]
  exact intervalIntegral.integral_comp_mul_deriv'' hG hder hG' hfc

private theorem finite_piecewise_integral {t : ℕ → ℝ} {h : ℝ → ℝ} {n : ℕ}
    (ht : StrictMonoOn t (Iic n))
    (hlocal : ∀ j < n, IntegrableOn h (t j) (t (j + 1))) :
    IntegrableOn h (t 0) (t n) ∧
      orientedIntegral h (t 0) (t n) = ∑ j ∈ Finset.range n, orientedIntegral h (t j) (t (j + 1)) := by
  have hprefix (r : ℕ) (hr : r ≤ n) :
      IntegrableOn h (t 0) (t r) ∧
        orientedIntegral h (t 0) (t r) = ∑ j ∈ Finset.range r, orientedIntegral h (t j) (t (j + 1)) := by
    induction r with
    | zero => exact ⟨(integrableOn_singleton h _).1, by simp⟩
    | succ r ih =>
      have hr' := Nat.le_of_succ_le hr
      have hac : t 0 ≤ t r := ht.monotoneOn (Nat.zero_le n) hr' (Nat.zero_le r)
      have hcb : t r ≤ t (r + 1) := (ht hr' hr (Nat.lt_succ_self r)).le
      obtain ⟨hprev, hsum⟩ := ih hr'
      have hInt := (integrableOn_split_iff hac hcb).mpr ⟨hprev, hlocal r (Nat.lt_of_succ_le hr)⟩
      have hAdd := orientedIntegral_add hInt (left_mem_Icc.mpr (hac.trans hcb))
        (show t r ∈ Icc (t 0) (t (r + 1)) from ⟨hac, hcb⟩) (right_mem_Icc.mpr (hac.trans hcb))
      exact ⟨hInt, by rw [Finset.sum_range_succ, ← hsum, hAdd]⟩
  exact hprefix n le_rfl

private theorem integrableOn_congr_Ioo {a b : ℝ} {h k : ℝ → ℝ}
    (hk : IntegrableOn k a b) (heq : EqOn k h (Ioo a b)) :
    IntegrableOn h a b ∧ orientedIntegral h a b = orientedIntegral k a b := by
  have heq' : EqOn k h (Icc a b \ (↑({a, b} : Finset ℝ) : Set ℝ)) := by
    intro t ht
    have hne : t ≠ a ∧ t ≠ b := by simpa using ht.2
    exact heq ⟨lt_of_le_of_ne ht.1.1 hne.1.symm, lt_of_le_of_ne ht.1.2 hne.2⟩
  obtain ⟨hI, hval⟩ := integrableOn_congr_off_finset hk {a, b} heq'
  exact ⟨hI, by simpa only [orientedIntegral_of_le hk.1] using hval⟩

/-- Finite piecewise (C^1) substitution. The integral agrees with the sum of
the cellwise image integrals and these concatenate at their directed endpoints. -/
theorem orientedIntegral_piecewise_substitution {t : ℕ → ℝ} {g f h : ℝ → ℝ}
    {d : ℕ → ℝ → ℝ} {n : ℕ} {C D : ℝ} (_hn : 0 < n)
    (ht : StrictMonoOn t (Iic n)) (hg : ContinuousOn g (Icc (t 0) (t n)))
    (hd : ∀ j < n, ClosedIntervalC1 g (d j) (t j) (t (j + 1)))
    (hi : MapsTo g (Icc (t 0) (t n)) (Icc C D)) (hf : ContinuousOn f (Icc C D))
    (hh : ∀ j < n, EqOn h (fun x => f (g x) * d j x) (Ioo (t j) (t (j + 1)))) :
    IntegrableOn h (t 0) (t n) ∧
      orientedIntegral h (t 0) (t n) =
        ∑ j ∈ Finset.range n, orientedIntegral f (g (t j)) (g (t (j + 1))) ∧
      (∑ j ∈ Finset.range n, orientedIntegral f (g (t j)) (g (t (j + 1)))) =
        orientedIntegral f (g (t 0)) (g (t n)) := by
  have htn (j : ℕ) (hj : j ≤ n) : t j ∈ Icc (t 0) (t n) :=
    ⟨ht.monotoneOn (Nat.zero_le n) hj (Nat.zero_le j), ht.monotoneOn hj self_mem_Iic hj⟩
  have hlocal (j : ℕ) (hj : j < n) :
      IntegrableOn h (t j) (t (j + 1)) ∧
        orientedIntegral h (t j) (t (j + 1)) = orientedIntegral f (g (t j)) (g (t (j + 1))) := by
    have hC := hd j hj
    have hs := Icc_subset_Icc (htn j hj.le).1 (htn (j + 1) hj).2
    have hC' : ClosedIntervalC1 g (d j) (t j) (t (j + 1)) :=
      ⟨hC.lt, hg.mono hs, hC.continuousOn_derivative, hC.hasDerivAt⟩
    have hSub := orientedIntegral_substitution hC' (left_mem_Icc.mpr hC.lt.le)
      (right_mem_Icc.mpr hC.lt.le) (fun _ hx => hi (hs hx)) hf
    have hOrd : IntegrableOn (fun x => f (g x) * d j x) (t j) (t (j + 1)) := by
      simpa only [min_eq_left hC.lt.le, max_eq_right hC.lt.le] using hSub.1
    obtain ⟨hI, hlocal⟩ := integrableOn_congr_Ioo hOrd (hh j hj).symm
    exact ⟨hI, hlocal.trans hSub.2.2⟩
  obtain ⟨hI, hsum⟩ := finite_piecewise_integral ht fun j hj => (hlocal j hj).1
  refine ⟨hI, hsum.trans (Finset.sum_congr rfl fun j hj => (hlocal j (Finset.mem_range.mp hj)).2), ?_⟩
  have hfI := integrableOn_of_continuousOn ((hi (htn 0 (Nat.zero_le n))).1.trans
    (hi (htn 0 (Nat.zero_le n))).2) hf
  have hprefix (r : ℕ) (hr : r ≤ n) :
      (∑ j ∈ Finset.range r, orientedIntegral f (g (t j)) (g (t (j + 1)))) =
        orientedIntegral f (g (t 0)) (g (t r)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hprev : r ≤ n := Nat.le_of_succ_le hr
      rw [Finset.sum_range_succ, ih hprev]
      exact orientedIntegral_add hfI (hi (htn 0 (Nat.zero_le n))) (hi (htn r hprev)) (hi (htn (r + 1) hr))
  exact hprefix n le_rfl

/-- Absolute derivative substitution on a monotone cell. The integrand may
take arbitrary values at the two cell endpoints. -/
theorem orientedIntegral_absolute_substitution {a b C D : ℝ} {g g' f k : ℝ → ℝ}
    (hg : ClosedIntervalC1 g g' a b) (hmono : MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b))
    (hi : MapsTo g (Icc a b) (Icc C D)) (hf : ContinuousOn f (Icc C D))
    (hk : EqOn k (fun x => f (g x) * |g' x|) (Ioo a b)) :
    IntegrableOn k a b ∧ orientedIntegral k a b =
      orientedIntegral f (min (g a) (g b)) (max (g a) (g b)) := by
  have ha := left_mem_Icc.mpr hg.lt.le
  have hb := right_mem_Icc.mpr hg.lt.le
  have hsub := orientedIntegral_substitution hg ha hb hi hf
  have hfg : ContinuousOn (fun x => f (g x) * g' x) (uIcc a b) := by
    rw [uIcc_of_le hg.lt.le]
    exact (hf.comp hg.continuousOn hi).mul hg.continuousOn_derivative
  have hOrd : IntegrableOn (fun x => f (g x) * g' x) a b := by
    simpa only [min_eq_left hg.lt.le, max_eq_right hg.lt.le] using hsub.1
  rcases hmono with hmono | hanti
  · have hle := hmono ha hb hg.lt.le
    have heq : EqOn (fun x => f (g x) * g' x) k (Ioo a b) := by
      intro x hx
      have hd := hg.hasDerivAt x hx
      have hn := hmono.derivWithin_nonneg (x := x)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hd.deriv] at hn
      simpa only [abs_of_nonneg hn] using (hk hx).symm
    obtain ⟨hkI, hval⟩ := integrableOn_congr_Ioo hOrd heq
    exact ⟨hkI, by simpa only [min_eq_left hle, max_eq_right hle] using hval.trans hsub.2.2⟩
  · have hle := hanti ha hb hg.lt.le
    have heq : EqOn (fun x => -(f (g x) * g' x)) k (Ioo a b) := by
      intro x hx
      have hd := hg.hasDerivAt x hx
      have hn := hanti.derivWithin_nonpos (x := x)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hd.deriv] at hn
      simpa only [abs_of_nonpos hn, mul_neg] using (hk hx).symm
    have hnegC := hfg.neg
    have hneg : IntegrableOn (fun x => -(f (g x) * g' x)) a b :=
      integrableOn_of_continuousOn hg.lt.le (by simpa only [uIcc_of_le hg.lt.le] using hnegC)
    obtain ⟨hkI, hval⟩ := integrableOn_congr_Ioo hneg heq
    refine ⟨hkI, ?_⟩
    rw [hval, orientedIntegral_eq_intervalIntegral_of_continuousOn hnegC, intervalIntegral.integral_neg,
      ← orientedIntegral_eq_intervalIntegral_of_continuousOn hfg, hsub.2.2,
      ← orientedIntegral_symm f (g a) (g b), min_eq_right hle, max_eq_left hle]

/-- Finite sums of absolute derivative substitutions count every monotone
traversal, including another traversal of the same image interval. -/
theorem orientedIntegral_piecewise_absolute_substitution {t : ℕ → ℝ} {g f k : ℝ → ℝ}
    {d : ℕ → ℝ → ℝ} {n : ℕ} {C D : ℝ} (_hn : 0 < n)
    (ht : StrictMonoOn t (Iic n)) (hg : ContinuousOn g (Icc (t 0) (t n)))
    (hd : ∀ j < n, ClosedIntervalC1 g (d j) (t j) (t (j + 1)))
    (hmono : ∀ j < n, MonotoneOn g (Icc (t j) (t (j + 1))) ∨
      AntitoneOn g (Icc (t j) (t (j + 1))))
    (hi : MapsTo g (Icc (t 0) (t n)) (Icc C D)) (hf : ContinuousOn f (Icc C D))
    (hk : ∀ j < n, EqOn k (fun x => f (g x) * |d j x|) (Ioo (t j) (t (j + 1)))) :
    IntegrableOn k (t 0) (t n) ∧ orientedIntegral k (t 0) (t n) =
      ∑ j ∈ Finset.range n,
        orientedIntegral f (min (g (t j)) (g (t (j + 1)))) (max (g (t j)) (g (t (j + 1)))) := by
  have hlocal (j : ℕ) (hj : j < n) : IntegrableOn k (t j) (t (j + 1)) ∧
      orientedIntegral k (t j) (t (j + 1)) =
        orientedIntegral f (min (g (t j)) (g (t (j + 1)))) (max (g (t j)) (g (t (j + 1)))) := by
    have hs := Icc_subset_Icc (ht.monotoneOn (Nat.zero_le n) hj.le (Nat.zero_le j))
      (ht.monotoneOn (show j + 1 ∈ Iic n from hj) self_mem_Iic hj)
    have hC := hd j hj
    have hC' : ClosedIntervalC1 g (d j) (t j) (t (j + 1)) :=
      ⟨hC.lt, hg.mono hs, hC.continuousOn_derivative, hC.hasDerivAt⟩
    exact orientedIntegral_absolute_substitution hC' (hmono j hj) (fun _ hx => hi (hs hx)) hf (hk j hj)
  obtain ⟨hI, heq⟩ := finite_piecewise_integral ht fun j hj => (hlocal j hj).1
  exact ⟨hI, heq.trans (Finset.sum_congr rfl fun j hj => (hlocal j (Finset.mem_range.mp hj)).2)⟩


private theorem square_closedIntervalC1 {a b : ℝ} (hab : a < b) :
    ClosedIntervalC1 (fun t : ℝ => t ^ 2) (fun t => 2 * t) a b :=
  ⟨hab, by fun_prop, by fun_prop, fun x _ => by simpa using hasDerivAt_pow 2 x⟩

private theorem square_mapsTo {a b R : ℝ} (ha : -R ≤ a) (hb : b ≤ R) :
    MapsTo (fun x : ℝ => x ^ 2) (Icc a b) (Icc 0 (R ^ 2)) := by
  intro x hx
  have hx' : |x| ≤ R := abs_le.mpr ⟨ha.trans hx.1, hx.2.trans hb⟩
  exact ⟨sq_nonneg _, by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx' 2⟩

/-- The square on ([-2,1]) gives the oriented bounds (4) and (1). -/
theorem darboux_log_square_fold :
    let f (s : ℝ) := 1 / (1 + s)
    let h (t : ℝ) := 2 * t / (1 + t ^ 2)
    IntegrableOn h (-2) 1 ∧
      orientedIntegral h (-2) 1 = orientedIntegral f 4 1 ∧
      orientedIntegral f 4 0 + orientedIntegral f 0 1 = orientedIntegral f 4 1 ∧
      orientedIntegral f 4 1 = Real.log 2 - Real.log 5 := by
  intro f h
  have hf : ContinuousOn f (Icc 0 4) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hu => by
      have hpos : 0 < 1 + u := by linarith [hu.1]
      exact hpos.ne'
  have hi : MapsTo (fun t : ℝ => t ^ 2) (Icc (-2 : ℝ) 1) (Icc 0 4) := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using square_mapsTo (R := 2) (a := -2) (b := 1) le_rfl (by norm_num)
  have ha : (-2 : ℝ) ∈ Icc (-2 : ℝ) 1 := by norm_num
  have hb : (1 : ℝ) ∈ Icc (-2 : ℝ) 1 := by norm_num
  have hSub := orientedIntegral_substitution (square_closedIntervalC1 (by norm_num)) ha hb hi hf
  have heq : (fun t : ℝ => f (t ^ 2) * (2 * t)) = h := by
    funext t
    dsimp [f, h]
    rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, mul_comm]
  have hSub' : IntegrableOn h (-2) 1 ∧ orientedIntegral h (-2) 1 = orientedIntegral f 4 1 := by
    refine ⟨?_, ?_⟩
    · simpa only [heq, min_eq_left (by norm_num : (-2 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (-2 : ℝ) ≤ 1)] using hSub.1
    · rw [heq] at hSub
      norm_num at hSub
      exact hSub.2.2
  have hAdd := orientedIntegral_add (integrableOn_of_continuousOn (by norm_num) hf)
    (show (4 : ℝ) ∈ Icc 0 4 by norm_num) (show (0 : ℝ) ∈ Icc 0 4 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 4 by norm_num)
  refine ⟨hSub'.1, hSub'.2, hAdd, ?_⟩
  let G (u : ℝ) := Real.log (1 + u)
  have hu : uIcc (4 : ℝ) 1 ⊆ Icc 0 4 := uIcc_subset_Icc (by norm_num) (by norm_num)
  have hGC : ContinuousOn G (uIcc 4 1) :=
    (continuousOn_const.add continuousOn_id).log fun u hu' => by
      have hpos : 0 < 1 + u := by linarith [(hu hu').1]
      exact hpos.ne'
  have hD (u : ℝ) (hu' : u ∈ uIoo (4 : ℝ) 1) : HasDerivAt G (f u) u := by
    have hpos : 0 < 1 + u := by linarith [(hu (uIoo_subset_uIcc_self hu')).1]
    simpa only [G, f, id] using ((hasDerivAt_id u).const_add (1 : ℝ)).log hpos.ne'
  have he := (orientedIntegral_eq_sub_of_continuousOn (hf.mono hu) hGC hD).2
  rw [he]
  norm_num [G]

/-- Even if the new endpoints lie in a continuity interval, the original
integrand can be unbounded because the parameter leaves that interval. -/
theorem darboux_square_pole_counterexample :
    let f (u : ℝ) := u⁻¹
    let g (t : ℝ) := t ^ 2
    let h (t : ℝ) := f (g t) * (2 * t)
    f 0 = 0 ∧ g (-2) = 4 ∧ g 1 = 1 ∧ g 0 = 0 ∧
      ContinuousOn f (Icc 1 4) ∧ IntegrableOn f 1 4 ∧
      (∀ t ≠ 0, h t = 2 / t) ∧
      ∀ k : ℝ → ℝ, EqOn k h (Icc (-2 : ℝ) 1 \ {0}) →
        ¬ BddAbove (k '' Icc (-2 : ℝ) 1) ∧ ¬ IntegrableOn k (-2) 1 := by
  intro f g h
  have hf : ContinuousOn f (Icc 1 4) := continuousOn_id.inv₀ fun u hu =>
    (zero_lt_one.trans_le hu.1).ne'
  have he (t : ℝ) (ht : t ≠ 0) : h t = 2 / t := by
    dsimp [h, f, g]
    field_simp
  refine ⟨by simp [f], by norm_num [g], by norm_num [g], by norm_num [g], hf,
    integrableOn_of_continuousOn (by norm_num) hf, he, ?_⟩
  intro k hk
  have hu : ¬ BddAbove (k '' Icc (-2 : ℝ) 1) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (M / 2)
    let N : ℝ := (n : ℝ) + 1
    have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hPos : 0 < N⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hN)
    have hMem : N⁻¹ ∈ Icc (-2 : ℝ) 1 :=
      ⟨by linarith, inv_le_one_of_one_le₀ hN⟩
    have hu := hM (mem_image_of_mem k hMem)
    change k N⁻¹ ≤ M at hu
    rw [hk ⟨hMem, hPos.ne'⟩, he _ hPos.ne', div_inv_eq_mul] at hu
    dsimp [N] at hu
    linarith
  exact ⟨hu, fun hI => hu hI.2.2.1⟩

/-- Affine reversal with different signs for the original numerator and
the derivative of the substitution. -/
theorem darboux_affine_reversal_exercise :
    let f (u : ℝ) := (u ^ 2)⁻¹
    let g (t : ℝ) := 5 - 2 * t
    let h (t : ℝ) := 2 / (5 - 2 * t) ^ 2
    g 2 = 1 ∧ g 0 = 5 ∧ (∀ t : ℝ, HasDerivAt g (-2) t) ∧
      (∀ t : ℝ, h t = -(f (g t) * (-2))) ∧ IntegrableOn h 0 2 ∧
      orientedIntegral h 2 0 = -orientedIntegral f 1 5 ∧
      orientedIntegral h 2 0 = -(4 / 5) := by
  intro f g h
  have hd (t : ℝ) : HasDerivAt g (-2) t := by
    simpa [g, id] using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 5
  have hg : ClosedIntervalC1 g (fun _ => -2) 0 2 :=
    ⟨by norm_num, by dsimp [g]; fun_prop, continuousOn_const, fun t _ => hd t⟩
  have hi : MapsTo g (Icc 0 2) (Icc 1 5) := by
    intro t ht
    exact ⟨by dsimp [g]; linarith [ht.2], by dsimp [g]; linarith [ht.1]⟩
  have hf : ContinuousOn f (Icc 1 5) :=
    (continuousOn_id.pow 2).inv₀ fun u hu => (pow_pos (zero_lt_one.trans_le hu.1) _).ne'
  have ha : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have hb : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have he (t : ℝ) : h t = -(f (g t) * (-2)) := by
    dsimp [h, f, g]
    rw [mul_neg, neg_neg, div_eq_mul_inv, mul_comm]
  have hSub := orientedIntegral_substitution hg ha hb hi hf
  have hC : ContinuousOn (fun x => f (g x) * (-2)) (uIcc 2 0) := by
    rw [uIcc_of_ge (by norm_num : (0 : ℝ) ≤ 2)]
    exact (hf.comp hg.continuousOn hi).mul continuousOn_const
  have hh : ContinuousOn h (uIcc 2 0) := by
    rw [show h = fun t => -(f (g t) * (-2)) from funext he]
    exact hC.neg
  have hInv : orientedIntegral f 1 5 = 4 / 5 := by
    let G (u : ℝ) := -u⁻¹
    have hGc : ContinuousOn G (uIcc 1 5) := by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)]
      exact (continuousOn_id.inv₀ fun u hu => (zero_lt_one.trans_le hu.1).ne').neg
    have hD (u : ℝ) (hu : u ∈ uIoo (1 : ℝ) 5) : HasDerivAt G (f u) u := by
      rw [uIoo_of_le (by norm_num : (1 : ℝ) ≤ 5)] at hu
      simpa only [G, f, neg_neg] using (hasDerivAt_inv (zero_lt_one.trans hu.1).ne').neg
    rw [(orientedIntegral_eq_sub_of_continuousOn
      (by simpa only [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)] using hf) hGc hD).2]
    norm_num [G]
  have hL : orientedIntegral h 2 0 = -orientedIntegral f 1 5 := by
    calc
      orientedIntegral h 2 0 =
          -orientedIntegral (fun t => f (g t) * (-2)) 2 0 := by
        rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hh,
          orientedIntegral_eq_intervalIntegral_of_continuousOn hC]
        simp_rw [he, intervalIntegral.integral_neg]
      _ = _ := by
        rw [hSub.2.2]
        norm_num [g]
  refine ⟨by norm_num [g], by norm_num [g], hd, he, ?_, hL, hL.trans (congrArg Neg.neg hInv)⟩
  exact integrableOn_of_continuousOn (by norm_num)
    (by simpa only [uIcc_of_ge (by norm_num : (0 : ℝ) ≤ 2)] using hh)


private theorem square_fold {a b R : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (haR : a ≤ R) (hbR : b ≤ R) (hf : ContinuousOn f (Icc 0 (R ^ 2))) :
    let h (t : ℝ) := f (t ^ 2) * (2 * t)
    let k (t : ℝ) := f (t ^ 2) * |2 * t|
    IntegrableOn h (-a) b ∧ IntegrableOn k (-a) b ∧
      orientedIntegral h (-a) b = orientedIntegral f (a ^ 2) (b ^ 2) ∧
      orientedIntegral k (-a) b = orientedIntegral f 0 (a ^ 2) + orientedIntegral f 0 (b ^ 2) := by
  intro h k
  have hneg : -a < 0 := neg_lt_zero.mpr ha
  have hab := hneg.trans hb
  have hMaps := square_mapsTo (neg_le_neg haR) hbR
  have hC := square_closedIntervalC1 hab
  have hFull := orientedIntegral_substitution hC (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hMaps hf
  have hLSub := Icc_subset_Icc (a₁ := -a) (a₂ := -a) le_rfl hb.le
  have hRSub := Icc_subset_Icc (b₁ := b) (b₂ := b) hneg.le le_rfl
  have hLanti : AntitoneOn (fun t : ℝ => t ^ 2) (Icc (-a) 0) := by
    intro x hx y hy hxy
    change y ^ 2 ≤ x ^ 2
    rw [← sq_abs x, ← sq_abs y, abs_of_nonpos hx.2, abs_of_nonpos hy.2]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hy.2) (neg_le_neg hxy) _
  have hRmono : MonotoneOn (fun t : ℝ => t ^ 2) (Icc 0 b) := by
    intro x hx y _ hxy
    exact pow_le_pow_left₀ hx.1 hxy _
  obtain ⟨hL, hLval⟩ := orientedIntegral_absolute_substitution (k := k)
    (square_closedIntervalC1 hneg) (Or.inr hLanti) (fun _ ht => hMaps (hLSub ht)) hf
    (fun _ _ => rfl)
  obtain ⟨hR, hRval⟩ := orientedIntegral_absolute_substitution (k := k)
    (square_closedIntervalC1 hb) (Or.inl hRmono) (fun _ ht => hMaps (hRSub ht)) hf
    (fun _ _ => rfl)
  have hI : IntegrableOn k (-a) b := (integrableOn_split_iff hneg.le hb.le).mpr ⟨hL, hR⟩
  have ha0 : -a ∈ Icc (-a) b := left_mem_Icc.mpr hab.le
  have h0 : (0 : ℝ) ∈ Icc (-a) b := ⟨hneg.le, hb.le⟩
  have hb0 : b ∈ Icc (-a) b := right_mem_Icc.mpr hab.le
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  refine ⟨?_, hI, by simpa only [neg_sq] using hFull.2.2, ?_⟩
  · simpa only [min_eq_left hab.le, max_eq_right hab.le] using hFull.1
  · have hAdd := orientedIntegral_add hI ha0 h0 hb0
    rw [← hAdd, hLval, hRval]
    simp only [neg_sq, zero_pow (by decide : (2 : ℕ) ≠ 0),
      min_eq_right ha2, max_eq_left ha2, min_eq_left hb2, max_eq_right hb2]

private theorem orientedIntegral_unit_eq_zero_iff {f : ℝ → ℝ}
    (hC : ContinuousOn f (Icc 0 1)) (hn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    orientedIntegral f 0 1 = 0 ↔ EqOn f (fun _ => 0) (Icc 0 1) := by
  have hI := integrableOn_of_continuousOn zero_le_one hC
  have hZ := integrableOn_of_continuousOn zero_le_one
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 1))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  constructor
  · intro hz
    have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : orientedIntegral f 0 x = 0 := by
      have hA := orientedIntegral_add hI h0 hx h1
      have hL := orientedIntegral_mono_on hZ hI h0 hx hx.1 hn
      have hR := orientedIntegral_mono_on hZ hI hx h1 hx.2 hn
      rw [orientedIntegral_const, zero_mul] at hL hR
      linarith
    have hEq : EqOn f (fun _ => 0) (Ioo (0 : ℝ) 1) := by
      intro x hx
      have hDer := hasDerivAt_primitive_of_mem_Ioo hI h0 hx (hC x (Ioo_subset_Icc_self hx))
      have he : (fun t => orientedIntegral f 0 t) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
        exact hp t ht
      exact (hDer.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const x 0)
    exact hEq.of_subset_closure hC continuousOn_const Ioo_subset_Icc_self (by
      rw [closure_Ioo zero_ne_one])
  · intro he
    have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (by rwa [hu]),
      intervalIntegral.integral_congr (by rwa [hu] : EqOn f (fun _ => 0) (uIcc 0 1))]
    simp

/-- A signed square traversal cancels the return across the lower interval.
Its absolute-derivative counterpart acquires two copies of that integral. -/
theorem darboux_square_fold_exercise {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 4)) :
    let h (t : ℝ) := 2 * t * f (t ^ 2)
    let k (t : ℝ) := 2 * |t| * f (t ^ 2)
    IntegrableOn h (-1) 2 ∧ IntegrableOn k (-1) 2 ∧
      orientedIntegral h (-1) 2 = orientedIntegral f 1 4 ∧
      orientedIntegral k (-1) 2 = 2 * orientedIntegral f 0 1 + orientedIntegral f 1 4 ∧
      (orientedIntegral h (-1) 2 = orientedIntegral k (-1) 2 ↔ orientedIntegral f 0 1 = 0) ∧
      ((∀ x ∈ Icc (0 : ℝ) 4, 0 ≤ f x) →
        (orientedIntegral h (-1) 2 = orientedIntegral k (-1) 2 ↔ EqOn f (fun _ => 0) (Icc 0 1))) := by
  intro h k
  have hF := square_fold (f := f) (a := 1) (b := 2) (R := 2) zero_lt_one
    (by norm_num) (by norm_num) le_rfl (by norm_num; exact hf)
  have hh : (fun t => f (t ^ 2) * (2 * t)) = h := funext fun t => mul_comm _ _
  have hk : (fun t => f (t ^ 2) * |2 * t|) = k := by
    funext t
    dsimp [k]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  dsimp only at hF
  rw [hh, hk] at hF
  norm_num at hF
  have hAdd := orientedIntegral_add (integrableOn_of_continuousOn (by norm_num) hf)
    (show (0 : ℝ) ∈ Icc 0 4 by norm_num) (show (1 : ℝ) ∈ Icc 0 4 by norm_num)
    (show (4 : ℝ) ∈ Icc 0 4 by norm_num)
  have hK : orientedIntegral k (-1) 2 = 2 * orientedIntegral f 0 1 + orientedIntegral f 1 4 := by
    linarith [hF.2.2.2]
  have he : orientedIntegral h (-1) 2 = orientedIntegral k (-1) 2 ↔ orientedIntegral f 0 1 = 0 := by
    rw [hF.2.2.1, hK]
    constructor <;> intro hh <;> linarith
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hK, he, ?_⟩
  intro hn
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 4 := Icc_subset_Icc le_rfl (by norm_num)
  exact he.trans (orientedIntegral_unit_eq_zero_iff (hf.mono hsub) (fun x hx => hn x (hsub hx)))

/-- The square traverses the unit image twice. The signed integral, absolute
derivative integral, and single image integral have distinct values. -/
theorem darboux_square_round_trip :
    let f : ℝ → ℝ := fun _ => 1
    let h (t : ℝ) := 2 * t
    let k (t : ℝ) := |2 * t|
    IntegrableOn h (-1) 1 ∧ IntegrableOn k (-1) 1 ∧
      orientedIntegral h (-1) 1 = 0 ∧
      orientedIntegral k (-1) 1 = orientedIntegral f 0 1 + orientedIntegral f 0 1 ∧
      orientedIntegral k (-1) 1 = 2 ∧ orientedIntegral f 0 1 = 1 := by
  intro f h k
  have hF := square_fold (f := f) (a := 1) (b := 1) (R := 1)
    zero_lt_one zero_lt_one le_rfl le_rfl continuousOn_const
  have hu : orientedIntegral f 0 1 = 1 := by
    change orientedIntegral (fun _ => 1) 0 1 = 1
    rw [orientedIntegral_const]
    norm_num
  have hS : orientedIntegral h (-1) 1 = 0 := by simpa [f, h] using hF.2.2.1
  have hA : orientedIntegral k (-1) 1 = orientedIntegral f 0 1 + orientedIntegral f 0 1 := by
    simpa only [one_pow, f, k, one_mul] using hF.2.2.2
  refine ⟨by simpa [f, h] using hF.1, by simpa [f, k] using hF.2.1, hS, hA, ?_, hu⟩
  rw [hA, hu]
  norm_num


/-- The continuous extension at the fold can differ on the two cells.
The given value zero of the actual integrand at the fold is admissible. -/
theorem darboux_absolute_value_corner :
    let f (u : ℝ) := 1 + u
    let h (t : ℝ) := if t < 0 then t - 1 else if t = 0 then 0 else 1 + t
    h 0 = 0 ∧
      ClosedIntervalC1 (abs : ℝ → ℝ) (fun _ => -1) (-1) 0 ∧
      ClosedIntervalC1 (abs : ℝ → ℝ) (fun _ => 1) 0 2 ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧ IntegrableOn h (-1) 2 ∧
      orientedIntegral h (-1) 2 = orientedIntegral f 1 0 + orientedIntegral f 0 2 ∧
      orientedIntegral h (-1) 2 = 5 / 2 := by
  intro f h
  have hAbs : Continuous (abs : ℝ → ℝ) := continuous_abs
  have hL : ClosedIntervalC1 (abs : ℝ → ℝ) (fun _ => -1) (-1) 0 :=
    ⟨by norm_num, hAbs.continuousOn, continuousOn_const, fun _ hx => hasDerivAt_abs_neg hx.2⟩
  have hR : ClosedIntervalC1 (abs : ℝ → ℝ) (fun _ => 1) 0 2 :=
    ⟨by norm_num, hAbs.continuousOn, continuousOn_const, fun _ hx => hasDerivAt_abs_pos hx.1⟩
  have hMap : MapsTo (abs : ℝ → ℝ) (Icc (-1) 2) (Icc 0 2) := by
    intro x hx
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hMapL : MapsTo (abs : ℝ → ℝ) (Icc (-1) 0) (Icc 0 2) :=
    fun _ hx => hMap ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hMapR : MapsTo (abs : ℝ → ℝ) (Icc 0 2) (Icc 0 2) :=
    fun _ hx => hMap ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩
  have hl := orientedIntegral_substitution hL (left_mem_Icc.mpr hL.lt.le)
    (right_mem_Icc.mpr hL.lt.le) hMapL hf.continuousOn
  have hr := orientedIntegral_substitution hR (left_mem_Icc.mpr hR.lt.le)
    (right_mem_Icc.mpr hR.lt.le) hMapR hf.continuousOn
  obtain ⟨hlI, hlv⟩ := integrableOn_congr_Ioo (h := h)
    (by simpa only [min_eq_left hL.lt.le, max_eq_right hL.lt.le] using hl.1 : IntegrableOn
      (fun t : ℝ => f |t| * (-1)) (-1) 0) (by
    intro x hx
    simp only [h, f, if_pos hx.2, abs_of_neg hx.2]
    ring)
  obtain ⟨hrI, hrv⟩ := integrableOn_congr_Ioo (h := h)
    (by simpa only [min_eq_left hR.lt.le, max_eq_right hR.lt.le] using hr.1 : IntegrableOn
      (fun t : ℝ => f |t| * 1) 0 2) (by
    intro x hx
    simp [h, f, hx.1.not_gt, hx.1.ne', abs_of_pos hx.1])
  have hI : IntegrableOn h (-1) 2 := (integrableOn_split_iff hL.lt.le hR.lt.le).mpr ⟨hlI, hrI⟩
  have hAdd := orientedIntegral_add hI
    (show (-1 : ℝ) ∈ Icc (-1) 2 by norm_num) (show (0 : ℝ) ∈ Icc (-1) 2 by norm_num)
    (show (2 : ℝ) ∈ Icc (-1) 2 by norm_num)
  have hS : orientedIntegral h (-1) 2 = orientedIntegral f 1 0 + orientedIntegral f 0 2 := by
    rw [← hAdd, hlv, hrv, hl.2.2, hr.2.2]
    norm_num
  let G (u : ℝ) := u + u ^ 2 / 2
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hd (u : ℝ) : HasDerivAt G (f u) u := by
    convert (hasDerivAt_id u).add ((hasDerivAt_pow 2 u).div_const (2 : ℝ)) using 1
    dsimp [f]
    ring
  have hval (a b : ℝ) : orientedIntegral f a b = G b - G a :=
    (orientedIntegral_eq_sub_of_continuousOn hf.continuousOn hG.continuousOn (fun u _ => hd u)).2
  refine ⟨by norm_num [h], hL, hR, not_differentiableAt_abs_zero, hI, hS, ?_⟩
  rw [hS, hval 1 0, hval 0 2]
  norm_num [G]

/-- Reflection about the midpoint of ([1,4]) preserves the integral.
Complementarity of the reflected terms gives the value without a primitive. -/
theorem darboux_cubic_reflection_exercise :
    let H (t : ℝ) := t ^ 3 / (t ^ 3 + (5 - t) ^ 3)
    ContinuousOn H (Icc 1 4) ∧ IntegrableOn H 1 4 ∧
      (∀ t ∈ Icc (1 : ℝ) 4, H t + H (5 - t) = 1) ∧
      orientedIntegral (fun t => H (5 - t)) 1 4 = orientedIntegral H 1 4 ∧
      orientedIntegral H 1 4 = 3 / 2 := by
  intro H
  let s := uIcc (1 : ℝ) 4
  have hs : s = Icc (1 : ℝ) 4 := uIcc_of_le (by norm_num)
  have hden (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 4) : 0 < x ^ 3 + (5 - x) ^ 3 :=
    add_pos (pow_pos (by linarith [hx.1]) _) (pow_pos (by linarith [hx.2]) _)
  have hC : ContinuousOn H (Icc 1 4) :=
    (continuousOn_id.pow 3).div (by fun_prop) (fun x hx => (hden x hx).ne')
  have hR (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 4) : (5 : ℝ) - x ∈ Icc (1 : ℝ) 4 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hC' : ContinuousOn (fun x => H (5 - x)) s := by
    rw [hs]
    exact hC.comp (by fun_prop) hR
  have hCs : ContinuousOn H s := by rwa [hs]
  have heq (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 4) : H x + H (5 - x) = 1 := by
    dsimp [H]
    rw [sub_sub_cancel, add_comm ((5 - x) ^ 3), ← add_div,
      div_self (hden x hx).ne']
  have hI := integrableOn_of_continuousOn (by norm_num) hC
  have hL : (∫ t in (1 : ℝ)..4, H (5 - t)) = ∫ t in (1 : ℝ)..4, H t := by
    simpa only [show (5 : ℝ) - 4 = 1 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num] using
      intervalIntegral.integral_comp_sub_left (a := 1) (b := 4) H 5
  refine ⟨hC, hI, heq, ?_, ?_⟩
  · rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hC',
      orientedIntegral_eq_intervalIntegral_of_continuousOn hCs, hL]
  · rw [orientedIntegral_eq_intervalIntegral_of_continuousOn hCs]
    have hInt : (∫ t in (1 : ℝ)..4, H t + H (5 - t)) = 3 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun t ht => heq t (hs ▸ ht)),
        intervalIntegral.integral_const]
      norm_num
    rw [intervalIntegral.integral_add hCs.intervalIntegrable hC'.intervalIntegrable, hL] at hInt
    linarith

/-- The jumping parameter in the fourth exercise misses the middle image
cell. The three endpoint values of the actual integrand are arbitrary. -/
theorem darboux_jumping_parameter_exercise {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 3))
    (hh : ∀ t ∈ Ioo (0 : ℝ) 1 ∪ Ioo 1 2,
      h t = f (if t < 1 then t else t + 1) * deriv (fun x : ℝ => if x < 1 then x else x + 1) t) :
    let g (t : ℝ) := if t < 1 then t else t + 1
    g 0 = 0 ∧ g 2 = 3 ∧ ¬ContinuousOn g (Icc 0 2) ∧ IntegrableOn h 0 2 ∧
      orientedIntegral h 0 2 = orientedIntegral f 0 1 + orientedIntegral f 2 3 ∧
      orientedIntegral h 0 2 - orientedIntegral f (g 0) (g 2) = -orientedIntegral f 1 2 ∧
      ((∀ x ∈ Icc (0 : ℝ) 3, f x = 1) →
        orientedIntegral h 0 2 = 2 ∧ orientedIntegral f (g 0) (g 2) = 3) := by
  intro g
  have hD₁ (t : ℝ) (ht : t < 1) : HasDerivAt g 1 t := by
    have he : g =ᶠ[𝓝 t] id := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      exact if_pos hx
    exact (hasDerivAt_id t).congr_of_eventuallyEq he
  have hD₂ (t : ℝ) (ht : 1 < t) : HasDerivAt g 1 t := by
    have he : g =ᶠ[𝓝 t] fun x => x + 1 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact if_neg (not_lt.mpr hx.le)
    exact ((hasDerivAt_id t).add_const 1).congr_of_eventuallyEq he
  have hleft : EqOn f h (Ioo 0 1) := by
    intro t ht
    have he := hh t (Or.inl ht)
    change h t = f (g t) * deriv g t at he
    rw [(hD₁ t ht.2).deriv, mul_one, show g t = t from if_pos ht.2] at he
    exact he.symm
  have hright : EqOn (fun t => f (t + 1)) h (Ioo 1 2) := by
    intro t ht
    have he := hh t (Or.inr ht)
    change h t = f (g t) * deriv g t at he
    rw [(hD₂ t ht.1).deriv, mul_one, show g t = t + 1 from if_neg (not_lt.mpr ht.1.le)] at he
    exact he.symm
  have hC₁ : ContinuousOn f (Icc 0 1) := hf.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hC₂ : ContinuousOn (fun t => f (t + 1)) (Icc 1 2) :=
    hf.comp (by fun_prop) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hC₂' : ContinuousOn f (Icc 2 3) := hf.mono (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨hI₁, hV₁⟩ := integrableOn_congr_Ioo
    (integrableOn_of_continuousOn zero_le_one hC₁) hleft
  obtain ⟨hI₂, hV₂⟩ := integrableOn_congr_Ioo
    (integrableOn_of_continuousOn (by norm_num) hC₂) hright
  have hI : IntegrableOn h 0 2 :=
    (integrableOn_split_iff zero_le_one (by norm_num)).mpr ⟨hI₁, hI₂⟩
  have hg0 : g 0 = 0 := by norm_num [g]
  have hg2 : g 2 = 3 := by norm_num [g]
  have hsum : orientedIntegral h 0 2 = orientedIntegral f 0 1 + orientedIntegral f 2 3 := by
    have hAdd := orientedIntegral_add hI (show (0 : ℝ) ∈ Icc 0 2 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 2 by norm_num) (show (2 : ℝ) ∈ Icc 0 2 by norm_num)
    have hC : ContinuousOn (fun t => f (t + 1)) (uIcc 1 2) := by
      rwa [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hC' : ContinuousOn f (uIcc 2 3) := by
      rwa [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)]
    have hShift : (∫ x in (1 : ℝ)..2, f (x + 1)) = ∫ x in (2 : ℝ)..3, f x := by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num] using
        intervalIntegral.integral_comp_add_right (a := 1) (b := 2) f 1
    rw [← hAdd, hV₁, hV₂, orientedIntegral_eq_intervalIntegral_of_continuousOn hC, hShift,
      ← orientedIntegral_eq_intervalIntegral_of_continuousOn hC']
  refine ⟨hg0, hg2, ?_, hI, hsum, ?_, ?_⟩
  · intro hc
    have hEq : EqOn g id (Ioo (0 : ℝ) 1) := fun _ hx => if_pos hx.2
    have hEq' := hEq.of_subset_closure (hc.mono (Icc_subset_Icc le_rfl (by norm_num)))
      continuousOn_id Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
    have he := hEq' (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    norm_num [g, id] at he
  · rw [hg0, hg2, hsum]
    have hF := integrableOn_of_continuousOn (by norm_num) hf
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := by norm_num
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 3 := by norm_num
    have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 3 := by norm_num
    have h3 : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := by norm_num
    linarith [orientedIntegral_add hF h0 h1 h2, orientedIntegral_add hF h0 h2 h3]
  · intro hConst
    rw [hg0, hg2, hsum]
    have hv (a b : ℝ) (ha : a ∈ Icc 0 3) (hb : b ∈ Icc 0 3) :
        orientedIntegral f a b = b - a := by
      have hs := uIcc_subset_Icc ha hb
      rw [orientedIntegral_eq_intervalIntegral_of_continuousOn (hf.mono hs),
        intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun x hx => hConst x (hs hx)),
        intervalIntegral.integral_const]
      simp
    rw [hv 0 1 (by norm_num) (by norm_num), hv 2 3 (by norm_num) (by norm_num),
      hv 0 3 (by norm_num) (by norm_num)]
    norm_num


/-- A closed-interval (C^1) substitution that oscillates at its left endpoint. -/
noncomputable def oscillatingSubstitution (t : ℝ) : ℝ :=
  t ^ 3 * Real.sin t⁻¹

/-- The continuous extension of the derivative, with value zero at the origin. -/
noncomputable def oscillatingSubstitutionDerivative (t : ℝ) : ℝ :=
  3 * t ^ 2 * Real.sin t⁻¹ - t * Real.cos t⁻¹

private theorem oscillating_abs_bound (t : ℝ) : |oscillatingSubstitution t| ≤ |t| ^ 3 := by
  rw [oscillatingSubstitution, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private theorem oscillating_derivative_abs_bound (t : ℝ) :
    |oscillatingSubstitutionDerivative t| ≤ 3 * |t| ^ 2 + |t| := by
  calc
    _ ≤ |3 * t ^ 2 * Real.sin t⁻¹| + |t * Real.cos t⁻¹| := abs_sub _ _
    _ = 3 * |t| ^ 2 * |Real.sin t⁻¹| + |t| * |Real.cos t⁻¹| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

private theorem oscillating_closedIntervalC1 {b : ℝ} (hb : 0 < b) :
    ClosedIntervalC1 oscillatingSubstitution oscillatingSubstitutionDerivative 0 b := by
  have hD (t : ℝ) (ht : t ≠ 0) :
      HasDerivAt oscillatingSubstitution (oscillatingSubstitutionDerivative t) t := by
    have h := (hasDerivAt_pow 3 t).mul ((Real.hasDerivAt_sin t⁻¹).comp t (hasDerivAt_inv ht))
    unfold oscillatingSubstitution oscillatingSubstitutionDerivative
    convert h using 1
    simp only [Function.comp_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hgC (t : ℝ) : ContinuousAt oscillatingSubstitution t := by
    by_cases ht : t = 0
    · subst t
      change Tendsto oscillatingSubstitution (𝓝 (0 : ℝ)) (𝓝 (oscillatingSubstitution 0))
      have hz : oscillatingSubstitution 0 = 0 := by norm_num [oscillatingSubstitution]
      rw [hz, tendsto_zero_iff_abs_tendsto_zero]
      have hs : ContinuousAt (fun x : ℝ => |x| ^ 3) 0 := by fun_prop
      exact squeeze_zero (fun _ => abs_nonneg _) oscillating_abs_bound (by simpa using hs.tendsto)
    · exact (hD t ht).continuousAt
  have hdC (t : ℝ) : ContinuousAt oscillatingSubstitutionDerivative t := by
    by_cases ht : t = 0
    · subst t
      change Tendsto oscillatingSubstitutionDerivative (𝓝 (0 : ℝ))
        (𝓝 (oscillatingSubstitutionDerivative 0))
      have hz : oscillatingSubstitutionDerivative 0 = 0 := by norm_num [oscillatingSubstitutionDerivative]
      rw [hz, tendsto_zero_iff_abs_tendsto_zero]
      have hs : ContinuousAt (fun x : ℝ => 3 * |x| ^ 2 + |x|) 0 := by fun_prop
      exact squeeze_zero (fun _ => abs_nonneg _) oscillating_derivative_abs_bound (by simpa using hs.tendsto)
    · have hi : ContinuousAt (fun x : ℝ => x⁻¹) t := continuousAt_id.inv₀ ht
      have hsin := Real.continuous_sin.continuousAt.comp hi
      have hcos := Real.continuous_cos.continuousAt.comp hi
      exact (((continuousAt_const.mul (continuousAt_id.pow 2)).mul hsin).sub
        (continuousAt_id.mul hcos) : ContinuousAt _ _)
  exact ⟨hb, fun t _ => (hgC t).continuousWithinAt, fun t _ => (hdC t).continuousWithinAt,
    fun t ht => hD t ht.1.ne'⟩

/-- The actual function attains both signs in any right neighborhood of zero. -/
theorem oscillatingSubstitution_both_signs {c : ℝ} (hc : 0 < c) :
    (∃ t ∈ Ioo 0 c, 0 < oscillatingSubstitution t) ∧
      ∃ t ∈ Ioo 0 c, oscillatingSubstitution t < 0 := by
  have hp := Real.pi_pos
  have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((c⁻¹ + Real.pi) / (2 * Real.pi))
  have hn' := (div_lt_iff₀ h2p).mp hn
  let P := Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
  let M := -(Real.pi / 2) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  have hPL : c⁻¹ < P := by dsimp [P]; linarith
  have hML : c⁻¹ < M := by dsimp [M]; push_cast; linarith
  have hP := hc'.trans hPL
  have hM := hc'.trans hML
  have hPinv : P⁻¹ < c := by
    simpa only [inv_inv] using (inv_lt_inv₀ hP hc').mpr hPL
  have hMinv : M⁻¹ < c := by
    simpa only [inv_inv] using (inv_lt_inv₀ hM hc').mpr hML
  have hPsin : Real.sin P = 1 := by
    dsimp only [P]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hMsin : Real.sin M = -1 := by
    dsimp only [M]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  refine ⟨⟨P⁻¹, ⟨inv_pos.mpr hP, hPinv⟩, ?_⟩, ⟨M⁻¹, ⟨inv_pos.mpr hM, hMinv⟩, ?_⟩⟩
  · rw [oscillatingSubstitution, inv_inv, hPsin, mul_one]
    exact pow_pos (inv_pos.mpr hP) _
  · rw [oscillatingSubstitution, inv_inv, hMsin]
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hM) _) (by norm_num)

/-- No finite increasing partition of the given interval has monotone pieces,
yet every continuous target integrand gives oriented value zero. -/
theorem darboux_oscillating_substitution_exercise :
    let b : ℝ := Real.pi⁻¹
    let g := oscillatingSubstitution
    let d := oscillatingSubstitutionDerivative
    g 0 = 0 ∧ g b = 0 ∧ d 0 = 0 ∧
      ClosedIntervalC1 g d 0 b ∧ MapsTo g (Icc 0 b) (Icc (-1) 1) ∧
      (∀ (t : ℕ → ℝ) (n : ℕ), 0 < n → t 0 = 0 → t n = b → StrictMonoOn t (Iic n) →
        ¬ ∀ j < n, MonotoneOn g (Icc (t j) (t (j + 1))) ∨ AntitoneOn g (Icc (t j) (t (j + 1)))) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) →
        IntegrableOn (fun t => f (g t) * d t) 0 b ∧ orientedIntegral (fun t => f (g t) * d t) 0 b = 0 := by
  intro b g d
  have hb : 0 < b := inv_pos.mpr Real.pi_pos
  have hb' : b < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.pi_gt_three])
  have h0 : g 0 = 0 := by norm_num [g, oscillatingSubstitution]
  have hEnd : g b = 0 := by simp [g, b, oscillatingSubstitution, Real.sin_pi]
  have hd0 : d 0 = 0 := by norm_num [d, oscillatingSubstitutionDerivative]
  have hC : ClosedIntervalC1 g d 0 b := oscillating_closedIntervalC1 hb
  have hMap : MapsTo g (Icc 0 b) (Icc (-1) 1) := by
    intro t ht
    apply abs_le.mp
    have hBound := oscillating_abs_bound t
    rw [abs_of_nonneg ht.1] at hBound
    exact hBound.trans (by simpa using pow_le_pow_left₀ ht.1 (ht.2.trans hb'.le) 3)
  refine ⟨h0, hEnd, hd0, hC, hMap, ?_, ?_⟩
  · intro t n hn ht0 _ hMono hCell
    have hpos : 0 < t 1 := by
      rw [← ht0]
      exact hMono (show 0 ∈ Iic n from Nat.zero_le n) (show 1 ∈ Iic n from hn) (by decide)
    obtain ⟨⟨p, hp, hP⟩, ⟨m, hm, hM⟩⟩ := oscillatingSubstitution_both_signs hpos
    have hLeft : (0 : ℝ) ∈ Icc 0 (t 1) := left_mem_Icc.mpr hpos.le
    have hc := hCell 0 hn
    rw [ht0] at hc
    rcases hc with hMono' | hAnti'
    · exact hM.not_ge (h0 ▸ hMono' hLeft (Ioo_subset_Icc_self hm) hm.1.le)
    · exact hP.not_ge (h0 ▸ hAnti' hLeft (Ioo_subset_Icc_self hp) hp.1.le)
  · intro f hf
    have hS := orientedIntegral_substitution hC (left_mem_Icc.mpr hb.le)
      (right_mem_Icc.mpr hb.le) hMap hf
    refine ⟨by simpa only [min_eq_left hb.le, max_eq_right hb.le] using hS.1, ?_⟩
    rw [hS.2.2, h0, hEnd, orientedIntegral_same]

end MathLibrary.Analysis.Darboux
