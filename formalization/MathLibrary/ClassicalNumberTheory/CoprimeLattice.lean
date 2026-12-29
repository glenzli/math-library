import MathLibrary.ClassicalNumberTheory.HarmonicDivisorAverages
import MathLibrary.ClassicalNumberTheory.MobiusSquarefree
import Mathlib.Data.Nat.Totient

/-! # Totients and coprime points in rectangles -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators Topology

/-- Count the positive coprime residues in the interval including the upper endpoint.
Math Workspace anchor: h-dd7108b6f9dca4a5 -/
theorem totient_eq_card_positive_coprime {n : ℕ} (hn : 0 < n) :
    n.totient = ((Ioc 0 n).filter (fun a => a.Coprime n)).card := by
  by_cases h : n = 1
  · subst n
    decide
  · rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨ha, hc⟩
      have ha0 : 0 < a := by
        by_contra! hz
        have he : a = 0 := by omega
        exact h (by simpa [he] using hc)
      exact ⟨⟨ha0, ha.le⟩, hc.symm⟩
    · rintro ⟨⟨_, ha⟩, hc⟩
      exact ⟨lt_of_le_of_ne ha (fun he => h (by simpa [he] using hc)), hc.symm⟩

/-- The normalized totient as a Möbius-weighted sum over positive divisors.
Math Workspace anchor: h-ad088007dd8a6f45 -/
theorem totient_ratio_moebius {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) / n = ∑ d ∈ n.divisors, (μ d : ℝ) / d := by
  have hs (m : ℕ) (_ : 0 < m) : (∑ d ∈ m.divisors, (d.totient : ℝ)) = m := by
    exact_mod_cast Nat.sum_totient m
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := fun m => (m.totient : ℝ))
    (g := fun m => (m : ℝ))).mp hs n hn
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℝ) * (b : ℝ))] at h
  rw [← h, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  field_simp

/-- Coprime positive lattice points in the rectangle with side lengths `M` and `N`.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
def coprimeLatticePoints (M N : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 M ×ˢ Ioc 0 N).filter fun p => p.1.Coprime p.2

/-- The count of coprime positive lattice points.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
def coprimeLatticeCount (M N : ℕ) : ℕ := (coprimeLatticePoints M N).card

/-- Möbius counting for a finite set of positive coordinate pairs with gcd at most `D`.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem coprime_count_moebius (S : Finset (ℕ × ℕ)) (D : ℕ)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1.gcd p.2 ≤ D) :
    (((S.filter (fun p => p.1.Coprime p.2)).card : ℕ) : ℤ) =
      ∑ d ∈ Ioc 0 D, μ d * (((S.filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card : ℕ) : ℤ) := by
  have hrow (p : ℕ × ℕ) (hp : p ∈ S) :
      (if p.1.Coprime p.2 then (1 : ℤ) else 0) =
        ∑ d ∈ Ioc 0 D, if d ∣ p.1 ∧ d ∣ p.2 then μ d else 0 := by
    obtain ⟨ha, hgD⟩ := hS p hp
    have hg : 0 < p.1.gcd p.2 := Nat.gcd_pos_of_pos_left p.2 ha
    have hs : (Ioc 0 D).filter (fun d => d ∣ p.1 ∧ d ∣ p.2) = (p.1.gcd p.2).divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors, ← Nat.dvd_gcd_iff]
      exact ⟨fun hx => ⟨hx.2, hg.ne'⟩, fun hx =>
        ⟨⟨Nat.pos_of_dvd_of_pos hx.1 hg, (Nat.le_of_dvd hg hx.1).trans hgD⟩, hx.1⟩⟩
    have hsum := congrArg (fun f : ArithmeticFunction ℤ => f (p.1.gcd p.2)) moebius_mul_coe_zeta
    rw [← sum_filter, hs]
    simpa only [Nat.Coprime, coe_mul_zeta_apply, ArithmeticFunction.one_apply] using hsum.symm
  have hc :
      (((S.filter (fun p => p.1.Coprime p.2)).card : ℕ) : ℤ) =
        ∑ p ∈ S, if p.1.Coprime p.2 then (1 : ℤ) else 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    exact sum_congr rfl fun p _ => by by_cases hp : p.1.Coprime p.2 <;> simp [hp]
  rw [hc, sum_congr rfl hrow, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The number of positive multiples in the finite positive interval.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem card_multiples_Ioc (N d : ℕ) : ((Ioc 0 N).filter (fun k => d ∣ k)).card = N / d := by
  have he : (range (N + 1)).filter (fun k => k ≠ 0 ∧ d ∣ k) = (Ioc 0 N).filter (fun k => d ∣ k) := by
    ext k
    simp only [mem_filter, mem_range_succ_iff, mem_Ioc, Nat.pos_iff_ne_zero]
    tauto
  simpa only [Nat.succ_eq_add_one, he] using Nat.card_multiples' N d

/-- The exact rectangle formula from Theorem 7.3.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem coprimeLatticeCount_formula (M N : ℕ) :
    (coprimeLatticeCount M N : ℤ) =
      ∑ d ∈ Ioc 0 (min M N), μ d * ((M / d : ℕ) : ℤ) * ((N / d : ℕ) : ℤ) := by
  rw [coprimeLatticeCount, coprimeLatticePoints]
  rw [coprime_count_moebius (Ioc 0 M ×ˢ Ioc 0 N) (min M N)]
  · refine sum_congr rfl fun d _ => ?_
    have he : (Ioc 0 M ×ˢ Ioc 0 N).filter (fun p => d ∣ p.1 ∧ d ∣ p.2) =
        ((Ioc 0 M).filter (fun a => d ∣ a)) ×ˢ ((Ioc 0 N).filter (fun b => d ∣ b)) := by
      ext p
      simp only [mem_filter, mem_product]
      tauto
    rw [he, card_product, card_multiples_Ioc, card_multiples_Ioc, Nat.cast_mul, mul_assoc]
  · intro p hp
    obtain ⟨ha, hb⟩ := (mem_product.mp hp).imp mem_Ioc.mp mem_Ioc.mp
    exact ⟨ha.1, le_min ((Nat.gcd_le_left _ ha.1).trans ha.2)
      ((Nat.gcd_le_right _ hb.1).trans hb.2)⟩

/-- Write the harmonic number as a real sum over positive indices.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem sum_reciprocal_Ioc (N : ℕ) :
    (∑ d ∈ Ioc 0 N, 1 / (d : ℝ)) = (harmonic N : ℝ) := by
  have he : Icc 1 N = Ioc 0 N := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, he]
  simp only [Rat.cast_inv, Rat.cast_natCast, one_div]

/-- Passing from the finite Möbius coefficient to its absolutely convergent series.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem moebiusSquareTerm_prefix_error {D : ℕ} (hD : 0 < D) :
    |(∑ d ∈ Ioc 0 D, moebiusSquareTerm d) - squarefreeDensity| ≤ 1 / (D : ℝ) := by
  have hterm : Summable moebiusSquareTerm := moebiusSquareTerm_summable_norm.of_norm
  have hp :
      (∑ d ∈ Ioc 0 D, moebiusSquareTerm d) = ∑ d ∈ range (D + 1), moebiusSquareTerm d := by
    refine sum_subset (fun i hi => mem_range_succ_iff.mpr (mem_Ioc.mp hi).2) ?_
    intro d hd hnot
    have hdD := mem_range_succ_iff.mp hd
    have hd0 : d = 0 := by
      by_contra hn
      exact hnot (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn, hdD⟩)
    simp [hd0, moebiusSquareTerm]
  rw [hp, squarefreeDensity, ← hterm.sum_add_tsum_nat_add (D + 1), sub_add_cancel_left, abs_neg,
    ← Real.norm_eq_abs]
  have htail := (summable_nat_add_iff (D + 1)).2 hasSum_zeta_two.summable
  refine (tsum_of_norm_bounded htail.hasSum ?_).trans (reciprocal_square_tail_le hD)
  intro n
  rw [Real.norm_eq_abs, moebiusSquareTerm, abs_div, abs_of_nonneg (by positivity : 0 ≤ (↑(n + (D + 1)) : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := n + (D + 1)))) (by positivity)

/-- Triangle inequality for a finite sum weighted by Möbius values.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem moebius_sum_difference_le (S : Finset ℕ) (f g : ℕ → ℝ) :
    |(∑ d ∈ S, (μ d : ℝ) * f d) - ∑ d ∈ S, (μ d : ℝ) * g d| ≤
      ∑ d ∈ S, |f d - g d| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast (abs_moebius_le_one (n := d)))

private theorem real_floor_product_error {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(⌊u⌋₊ : ℝ) * (⌊v⌋₊ : ℝ) - u * v| ≤ u + v := by
  have hU := Nat.floor_le hu
  have hV := Nat.floor_le hv
  have he :
      u * v - (⌊u⌋₊ : ℝ) * (⌊v⌋₊ : ℝ) =
        u * (v - ⌊v⌋₊) + (⌊v⌋₊ : ℝ) * (u - ⌊u⌋₊) := by ring
  have h₀ : 0 ≤ u * v - (⌊u⌋₊ : ℝ) * (⌊v⌋₊ : ℝ) := by
    rw [he]
    exact add_nonneg (mul_nonneg hu (sub_nonneg.mpr hV)) (mul_nonneg (by positivity) (sub_nonneg.mpr hU))
  rw [abs_of_nonpos (by linarith), neg_sub, he]
  have hv' : v - (⌊v⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one v]
  have hu' : u - (⌊u⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  calc
    _ ≤ u * 1 + (⌊v⌋₊ : ℝ) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hv' hu) (mul_le_mul_of_nonneg_left hu' (by positivity))
    _ ≤ _ := by simpa only [mul_one] using add_le_add (le_refl u) hV

/-- The explicit rectangle error, separating rounding and the coefficient tail.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem coprimeLatticeCount_error {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    let D := min M N
    |(coprimeLatticeCount M N : ℝ) - squarefreeDensity * M * N| ≤
      ((M : ℝ) + N) * (harmonic D : ℝ) + (M : ℝ) * N / D := by
  let D := min M N
  let A := (M : ℝ) * N
  let P := ∑ d ∈ Ioc 0 D, moebiusSquareTerm d
  have hD : 0 < D := lt_min hM hN
  have hA : 0 ≤ A := by positivity
  have h := congrArg (fun t : ℤ => (t : ℝ)) (coprimeLatticeCount_formula M N)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h
  have hm :
      A * P = ∑ d ∈ Ioc 0 D, (μ d : ℝ) * (((M : ℝ) / d) * ((N : ℝ) / d)) := by
    dsimp only [P, A]
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by rw [moebiusSquareTerm]; ring
  have hround : |(coprimeLatticeCount M N : ℝ) - A * P| ≤
      ((M : ℝ) + N) * (harmonic D : ℝ) := by
    rw [h, hm]
    simp only [mul_assoc]
    refine (moebius_sum_difference_le _ _ _).trans ?_
    rw [← sum_reciprocal_Ioc, mul_sum]
    refine sum_le_sum fun d _ => ?_
    have hMd : M / d = ⌊(M : ℝ) / (d : ℝ)⌋₊ := by simp [Nat.floor_div_natCast]
    have hNd : N / d = ⌊(N : ℝ) / (d : ℝ)⌋₊ := by simp [Nat.floor_div_natCast]
    rw [hMd, hNd]
    calc
      _ ≤ (M : ℝ) / d + (N : ℝ) / d := real_floor_product_error (by positivity) (by positivity)
      _ = _ := by ring
  change |(coprimeLatticeCount M N : ℝ) - squarefreeDensity * M * N| ≤ _ + A / D
  calc
    _ = |((coprimeLatticeCount M N : ℝ) - A * P) + A * (P - squarefreeDensity)| := by dsimp only [A]; ring_nf
    _ ≤ |(coprimeLatticeCount M N : ℝ) - A * P| + |A * (P - squarefreeDensity)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hA, div_eq_mul_one_div]
      exact add_le_add hround (mul_le_mul_of_nonneg_left (moebiusSquareTerm_prefix_error hD) hA)

/-- The relative error depends only on the shorter side.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem coprimeLatticeCount_relative_error {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    let D := (min M N : ℕ)
    |(coprimeLatticeCount M N : ℝ) / ((M : ℝ) * N) - squarefreeDensity| ≤
      (2 * (1 + Real.log D) + 1) / (D : ℝ) := by
  let D := min M N
  let A := (M : ℝ) * N
  have hD : 0 < D := lt_min hM hN
  have hD0 : 0 < (D : ℝ) := by exact_mod_cast hD
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast hM
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hA : 0 < A := mul_pos hM0 hN0
  have hDM : (D : ℝ) ≤ M := by exact_mod_cast (min_le_left M N)
  have hDN : (D : ℝ) ≤ N := by exact_mod_cast (min_le_right M N)
  have hH := (harmonic_log_bounds hD).2.1
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hsum : 1 / (M : ℝ) + 1 / (N : ℝ) ≤ 2 / (D : ℝ) := by
    have hm := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hD0 hDM
    have hn := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hD0 hDN
    calc
      _ ≤ 1 / (D : ℝ) + 1 / (D : ℝ) := add_le_add hm hn
      _ = _ := by ring
  change |(coprimeLatticeCount M N : ℝ) / A - squarefreeDensity| ≤ _
  have he :
      (coprimeLatticeCount M N : ℝ) / A - squarefreeDensity =
        ((coprimeLatticeCount M N : ℝ) - squarefreeDensity * M * N) / A := by
    dsimp only [A]
    field_simp
  have hratio : ((M + (N : ℝ)) * (harmonic D : ℝ) + A / D) / A =
      (harmonic D : ℝ) * (1 / (M : ℝ) + 1 / (N : ℝ)) + 1 / (D : ℝ) := by
    dsimp only [A]
    field_simp; ring
  rw [he, abs_div, abs_of_pos hA]
  calc
    _ ≤ ((M + (N : ℝ)) * (harmonic D : ℝ) + A / D) / A :=
      div_le_div_of_nonneg_right (coprimeLatticeCount_error hM hN) hA.le
    _ = _ := hratio
    _ ≤ (1 + Real.log D) * (2 / (D : ℝ)) + 1 / (D : ℝ) := by
      exact add_le_add (mul_le_mul hH hsum (by positivity) (by linarith)) le_rfl
    _ = _ := by ring

/-- The two side lengths may grow at different rates, provided the shorter side tends to infinity.
Math Workspace anchor: h-f84dc89ea109c5e8 -/
theorem coprimeLatticeCount_ratio_tendsto {ι : Type*} {l : Filter ι} (M N : ι → ℕ)
    (hD : Tendsto (fun i => min (M i) (N i)) l atTop) :
    Tendsto (fun i => (coprimeLatticeCount (M i) (N i) : ℝ) / ((M i : ℝ) * N i))
      l (𝓝 squarefreeDensity) := by
  have hlog : Tendsto (fun d : ℕ => Real.log (d : ℝ) / d) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst := tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)
  have hlim : Tendsto (fun d : ℕ => (2 * (1 + Real.log d) + 1) / (d : ℝ)) atTop (𝓝 0) := by
    have h := (hlog.const_mul 2).add hconst
    rw [mul_zero, add_zero] at h
    exact h.congr fun _ => by ring
  let ratio (i : ι) := (coprimeLatticeCount (M i) (N i) : ℝ) / ((M i : ℝ) * N i)
  have hcenter : Tendsto (fun i => ratio i - squarefreeDensity) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' (hlim.comp hD) (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hD.eventually (eventually_ge_atTop (1 : ℕ))] with i hi
    exact coprimeLatticeCount_relative_error (lt_min_iff.mp hi).1 (lt_min_iff.mp hi).2
  simpa only [ratio, zero_add, sub_add_cancel] using hcenter.add_const squarefreeDensity

/-- Coprime pairs in the lower half of the square, including its diagonal.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
def coprimeTriangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (coprimeLatticePoints N N).filter fun p => p.1 ≤ p.2

/-- The prefix sum of the totient.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
def totientPrefix (N : ℕ) : ℕ := ∑ b ∈ Ioc 0 N, b.totient

/-- At denominator `b`, the positive numerator count is `φ(b)`.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
theorem coprimeTriangle_card (N : ℕ) : (coprimeTriangle N).card = totientPrefix N := by
  have hm : (coprimeTriangle N : Set (ℕ × ℕ)).MapsTo Prod.snd (Ioc 0 N : Finset ℕ) := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  rw [card_eq_sum_card_fiberwise hm, totientPrefix]
  refine sum_congr rfl fun b hb => ?_
  have hfiber : (coprimeTriangle N).filter (fun p => p.2 = b) =
      ((Ioc 0 b).filter (fun a => a.Coprime b)) ×ˢ ({b} : Finset ℕ) := by
    ext p
    rcases p with ⟨a, c⟩
    simp only [coprimeTriangle, coprimeLatticePoints, mem_filter, mem_product, mem_singleton, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha, _⟩, _⟩, hc⟩, hab⟩, rfl⟩
      exact ⟨⟨⟨ha, hab⟩, hc⟩, rfl⟩
    · rintro ⟨⟨⟨ha, hab⟩, hc⟩, rfl⟩
      exact ⟨⟨⟨⟨⟨ha, hab.trans (mem_Ioc.mp hb).2⟩, mem_Ioc.mp hb⟩, hc⟩, hab⟩, rfl⟩
  rw [hfiber, card_product, card_singleton, mul_one, totient_eq_card_positive_coprime (mem_Ioc.mp hb).1]

/-- Reflecting the triangle covers the square and counts only `(1,1)` twice.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
theorem coprimeSquare_totientPrefix {N : ℕ} (hN : 0 < N) :
    coprimeLatticeCount N N + 1 = 2 * totientPrefix N := by
  let R := coprimeLatticePoints N N
  let L := coprimeTriangle N
  let U := R.filter fun p => p.2 ≤ p.1
  have hU : L.card = U.card := by
    apply card_bijective (Equiv.prodComm ℕ ℕ) (Equiv.prodComm ℕ ℕ).bijective
    intro p
    change p ∈ L ↔ p.swap ∈ U
    have hc : p.2.Coprime p.1 ↔ p.1.Coprime p.2 := Nat.coprime_comm
    simp only [L, U, R, coprimeTriangle, coprimeLatticePoints, mem_filter, mem_product,
      Prod.fst_swap, Prod.snd_swap, hc]
    tauto
  have hcup : L ∪ U = R := by
    ext p
    simp only [L, U, R, coprimeTriangle, mem_filter, mem_union, ← and_or_left, le_total, and_true]
  have hcap : L ∩ U = {(1, 1)} := by
    ext p
    rcases p with ⟨a, b⟩
    simp only [L, U, R, coprimeTriangle, coprimeLatticePoints, mem_inter, mem_filter,
      mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨_, hab⟩, ⟨⟨_, hc⟩, hba⟩⟩
      have he : a = b := le_antisymm hab hba
      subst b
      simpa using hc
    · intro hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      simp [show 1 ≤ N by omega]
  have h := card_union_add_card_inter L U
  rw [hcup, hcap, card_singleton, ← hU, show L.card = totientPrefix N from coprimeTriangle_card N] at h
  simpa [R, coprimeLatticeCount, two_mul] using h

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

/-- A fixed positive lower bound for the logarithmic factor used in the remainder bounds.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
theorem half_le_log_twice {N : ℕ} (hN : 0 < N) : 1 / 2 ≤ Real.log (2 * (N : ℝ)) :=
  half_le_log_two.trans (Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * N by omega)))

/-- A convenient uniform logarithmic majorant for the harmonic number.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
theorem harmonic_le_two_log_twice {N : ℕ} (hN : 0 < N) :
    (harmonic N : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.log_mul (by norm_num) hN0.ne']
  linarith [(harmonic_log_bounds hN).2.1, Real.log_nonneg hN1, half_le_log_two]

/-- The totient prefix error obtained by halving the square count.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
theorem totientPrefix_error {N : ℕ} (hN : 0 < N) :
    |(totientPrefix N : ℝ) - (3 / Real.pi ^ 2) * (N : ℝ) ^ 2| ≤
      (N : ℝ) * ((harmonic N : ℝ) + 1) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hcount : (coprimeLatticeCount N N : ℝ) + 1 = 2 * (totientPrefix N : ℝ) := by
    exact_mod_cast coprimeSquare_totientPrefix hN
  have herr := coprimeLatticeCount_error hN hN
  simp only [min_self, mul_div_assoc, div_self hN0.ne', mul_one] at herr
  have he :
      (totientPrefix N : ℝ) - (3 / Real.pi ^ 2) * (N : ℝ) ^ 2 =
        (((coprimeLatticeCount N N : ℝ) - squarefreeDensity * N * N) + 1) / 2 := by
    rw [squarefreeDensity_eq]
    linear_combination -hcount / 2
  rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum := abs_add_le ((coprimeLatticeCount N N : ℝ) - squarefreeDensity * N * N) (1 : ℝ)
  norm_num at hsum
  exact (div_le_div_of_nonneg_right (hsum.trans (add_le_add herr le_rfl)) (by norm_num)).trans
    (by nlinarith)

/-- The totient mean order with the specified logarithmic remainder.
Math Workspace anchor: h-d8cfffebf9ad06f3 -/
theorem totientPrefix_error_isBigO :
    Asymptotics.IsBigO atTop
      (fun N : ℕ => (totientPrefix N : ℝ) - (3 / Real.pi ^ 2) * (N : ℝ) ^ 2)
      (fun N : ℕ => (N : ℝ) * Real.log (2 * (N : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog := half_le_log_twice hN
  have hg : 0 ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) := mul_nonneg hN0.le (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg hg]
  refine (totientPrefix_error hN).trans ?_
  have hH := harmonic_le_two_log_twice hN
  nlinarith [mul_nonneg hN0.le (show 0 ≤ 4 * Real.log (2 * (N : ℝ)) - ((harmonic N : ℝ) + 1) by linarith)]

/-! ## Exercises 7.1–7.3 -/

private theorem primeFactors_two_three {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    (2 ^ j * 3 ^ k : ℕ).primeFactors = {2, 3} := by
  rw [Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_prime_pow hj Nat.prime_two, Nat.primeFactors_prime_pow hk Nat.prime_three]
  decide

/-- Evaluate both Euler products using the two distinct prime divisors.
Math Workspace anchor: h-ff02717c29292b53 -/
theorem totient_thirtysix_seventytwo_product :
    (36 : ℕ).totient = 12 ∧ (72 : ℕ).totient = 24 := by
  have h36 : (36 : ℕ).primeFactors = {2, 3} := primeFactors_two_three (j := 2) (k := 2) (by decide) (by decide)
  have h72 : (72 : ℕ).primeFactors = {2, 3} := primeFactors_two_three (j := 3) (k := 2) (by decide) (by decide)
  have h (n : ℕ) (hn : n.primeFactors = {2, 3}) :
      (n.totient : ℚ) = n * (1 - (2 : ℚ)⁻¹) * (1 - (3 : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors, hn, prod_insert (by decide), prod_singleton, mul_assoc]
    norm_num
  have h₁ := h 36 h36
  have h₂ := h 72 h72
  norm_num at h₁ h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- Inclusion–exclusion for the two residue classes of multiples in the exercise.
Math Workspace anchor: h-ff02717c29292b53 -/
theorem totient_thirtysix_inclusion_exclusion :
    let A := (Ioc 0 36).filter (fun k : ℕ => 2 ∣ k)
    let B := (Ioc 0 36).filter (fun k : ℕ => 3 ∣ k)
    A.card = 18 ∧ B.card = 12 ∧ (A ∩ B).card = 6 ∧
      (36 : ℕ).totient = 36 - (A.card + B.card - (A ∩ B).card) := by
  dsimp only
  let S := Ioc (0 : ℕ) 36
  let A := S.filter (fun k => 2 ∣ k)
  let B := S.filter (fun k => 3 ∣ k)
  change A.card = 18 ∧ B.card = 12 ∧ (A ∩ B).card = 6 ∧
    (36 : ℕ).totient = 36 - (A.card + B.card - (A ∩ B).card)
  have ha : A.card = 18 := card_multiples_Ioc 36 2
  have hb : B.card = 12 := card_multiples_Ioc 36 3
  have hab : A ∩ B = S.filter (fun k => 6 ∣ k) := by
    ext k
    simp only [A, B, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hs, h₂⟩, _, h₃⟩
      exact ⟨hs, (show (2 : ℕ).Coprime 3 by decide).mul_dvd_of_dvd_of_dvd h₂ h₃⟩
    · rintro ⟨hs, hd⟩
      exact ⟨⟨hs, dvd_trans (by decide : 2 ∣ 6) hd⟩, hs, dvd_trans (by decide : 3 ∣ 6) hd⟩
  have hi : (A ∩ B).card = 6 := hab ▸ card_multiples_Ioc 36 6
  have hsub : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have he : S \ (A ∪ B) = S.filter (fun k => k.Coprime 36) := by
    ext k
    have hcp : k.Coprime 36 ↔ ¬ 2 ∣ k ∧ ¬ 3 ∣ k := by
      rw [Nat.coprime_comm, show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by decide, Nat.coprime_mul_iff_left,
        Nat.coprime_pow_left_iff (by decide), Nat.coprime_pow_left_iff (by decide),
        Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    simp only [Finset.mem_sdiff, Finset.mem_union, A, B, mem_filter, hcp]
    tauto
  have hcomp := card_sdiff_add_card_eq_card hsub
  rw [he, ← totient_eq_card_positive_coprime (by decide : 0 < 36)] at hcomp
  have hcup := card_union_add_card_inter A B
  have hS : S.card = 36 := by simp [S]
  exact ⟨ha, hb, hi, by omega⟩

/-- The divisor and totient table used for the direct sum at twelve.
Math Workspace anchor: h-ff02717c29292b53 -/
theorem totient_divisor_table_twelve :
    (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} ∧
      [Nat.totient 1, Nat.totient 2, Nat.totient 3, Nat.totient 4, Nat.totient 6, Nat.totient 12] =
        [1, 1, 2, 2, 2, 4] ∧ ∑ d ∈ (12 : ℕ).divisors, d.totient = 12 := by
  decide

/-- The Möbius terms `1, -1, -1, 0` evaluate the `4` by `6` rectangle.
Math Workspace anchor: h-9389d327d2b9dbfa -/
theorem coprimeLatticeCount_four_six : coprimeLatticeCount 4 6 = 16 := by
  have h := coprimeLatticeCount_formula 4 6
  change (coprimeLatticeCount 4 6 : ℤ) =
    ∑ d ∈ Ioc (0 : ℕ) 4, μ d * (((4 / d : ℕ)) : ℤ) * (((6 / d : ℕ)) : ℤ) at h
  have h4 : μ 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, moebius_apply_prime_pow Nat.prime_two (by decide)]
    decide
  rw [show Ioc (0 : ℕ) 4 = {1, 2, 3, 4} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    moebius_apply_one, moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three, h4] at h
  norm_num at h
  exact_mod_cast h

private def coprimeRowSix (a : ℕ) : Finset ℕ := (Ioc 0 6).filter (fun b => a.Coprime b)

/-- Independently count the rectangle row by row, with the four exact sets of second coordinates.
Math Workspace anchor: h-9389d327d2b9dbfa -/
theorem coprimeLatticeCount_four_six_rows :
    coprimeRowSix 1 = {1, 2, 3, 4, 5, 6} ∧ coprimeRowSix 2 = {1, 3, 5} ∧
      coprimeRowSix 3 = {1, 2, 4, 5} ∧ coprimeRowSix 4 = {1, 3, 5} ∧
      coprimeLatticeCount 4 6 =
        (coprimeRowSix 1).card + (coprimeRowSix 2).card + (coprimeRowSix 3).card + (coprimeRowSix 4).card := by
  have hm : (coprimeLatticePoints 4 6 : Set (ℕ × ℕ)).MapsTo Prod.fst (Ioc 0 4 : Finset ℕ) :=
    fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [coprimeLatticeCount, card_eq_sum_card_fiberwise hm]
  have hfiber (a : ℕ) (ha : a ∈ Ioc (0 : ℕ) 4) :
      ((coprimeLatticePoints 4 6).filter (fun p => p.1 = a)).card = (coprimeRowSix a).card := by
    have he : (coprimeLatticePoints 4 6).filter (fun p => p.1 = a) =
        ({a} : Finset ℕ) ×ˢ coprimeRowSix a := by
      ext p
      rcases p with ⟨c, b⟩
      simp only [coprimeLatticePoints, coprimeRowSix, mem_filter, mem_product, mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hb⟩, hc⟩, h⟩
        subst c
        exact ⟨rfl, hb, hc⟩
      · rintro ⟨h, hb, hc⟩
        subst c
        exact ⟨⟨⟨ha, hb⟩, hc⟩, rfl⟩
    rw [he, card_product, card_singleton, one_mul]
  rw [sum_congr rfl hfiber, show Ioc (0 : ℕ) 4 = {1, 2, 3, 4} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ac_rfl

/-- Specialize the rectangle estimate to the sides `N` and `2N`.
Math Workspace anchor: h-9389d327d2b9dbfa -/
theorem coprimeLatticeCount_double_error {N : ℕ} (hN : 0 < N) :
    |(coprimeLatticeCount N (2 * N) : ℝ) - (12 / Real.pi ^ 2) * (N : ℝ) ^ 2| ≤
      3 * (N : ℝ) * (harmonic N : ℝ) + 2 * N := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := coprimeLatticeCount_error hN (show 0 < 2 * N by omega)
  dsimp only at h
  rw [min_eq_left (by omega), Nat.cast_mul, Nat.cast_ofNat, squarefreeDensity_eq] at h
  have hl : (6 / Real.pi ^ 2) * (N : ℝ) * (2 * N) = (12 / Real.pi ^ 2) * (N : ℝ) ^ 2 := by ring
  have hr : ((N : ℝ) + 2 * N) * (harmonic N : ℝ) + (N : ℝ) * (2 * N) / N =
      3 * (N : ℝ) * (harmonic N : ℝ) + 2 * N := by field_simp; ring
  simpa only [hl, hr] using h

/-- The rectangular remainder with fixed aspect ratio is of order `N log(2N)`.
Math Workspace anchor: h-9389d327d2b9dbfa -/
theorem coprimeLatticeCount_double_isBigO :
    Asymptotics.IsBigO atTop
      (fun N : ℕ => (coprimeLatticeCount N (2 * N) : ℝ) - (12 / Real.pi ^ 2) * (N : ℝ) ^ 2)
      (fun N : ℕ => (N : ℝ) * Real.log (2 * (N : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hlog := half_le_log_twice hN
  have hH := harmonic_le_two_log_twice hN
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hN0 (by linarith : 0 ≤ Real.log (2 * (N : ℝ))))]
  exact (coprimeLatticeCount_double_error hN).trans (by
    nlinarith [mul_nonneg hN0 (show 0 ≤ 10 * Real.log (2 * (N : ℝ)) - (3 * (harmonic N : ℝ) + 2) by linarith)])

/-- When the short side is fixed at one the count equals the long side.
Math Workspace anchor: h-9389d327d2b9dbfa -/
theorem coprimeLatticeCount_one_ratio {N : ℕ} (hN : 0 < N) :
    coprimeLatticeCount 1 N = N ∧ (coprimeLatticeCount 1 N : ℝ) / N = 1 ∧ squarefreeDensity ≠ 1 := by
  have he : coprimeLatticePoints 1 N = ({1} : Finset ℕ) ×ˢ Ioc 0 N := by
    rw [coprimeLatticePoints, show Ioc (0 : ℕ) 1 = {1} by decide]
    ext p
    rcases p with ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h.1.symm ▸ Nat.coprime_one_left b⟩⟩
  have hcount : coprimeLatticeCount 1 N = N := by
    rw [coprimeLatticeCount, he, card_product, card_singleton, one_mul, Nat.card_Ioc, Nat.sub_zero]
  refine ⟨hcount, by rw [hcount, div_self (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)], ?_⟩
  rw [squarefreeDensity_eq, ne_eq, div_eq_iff (by positivity : Real.pi ^ 2 ≠ 0)]
  have h := hasSum_zeta_two.summable.sum_le_tsum ({1, 2} : Finset ℕ) (fun i _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq, sum_insert (by decide), sum_singleton] at h
  norm_num at h
  linarith

/-- The finite sum of `φ(n)/n`.
Math Workspace anchor: h-5976a6e7d7a1f2db -/
noncomputable def normalizedTotientPrefix (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, (n.totient : ℝ) / n

/-- Exchange the bounded divisor and integer sums and count positive multiples.
Math Workspace anchor: h-5976a6e7d7a1f2db -/
theorem normalizedTotientPrefix_formula (N : ℕ) :
    normalizedTotientPrefix N = ∑ d ∈ Ioc 0 N, ((μ d : ℝ) / d) * ((N / d : ℕ) : ℝ) := by
  have he (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (n.totient : ℝ) / n = ∑ d ∈ Ioc 0 N, if d ∣ n then (μ d : ℝ) / d else 0 := by
    rw [totient_ratio_moebius (mem_Ioc.mp hn).1, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    have h := mem_Ioc.mp hn
    exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h.1, (Nat.le_of_dvd h.1 hd.1).trans h.2⟩, hd.1⟩,
      fun hd => ⟨hd.2, h.1.ne'⟩⟩
  rw [normalizedTotientPrefix, sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_multiples_Ioc, mul_comm]

/-- The rounding error is bounded by the harmonic sum, and the separate series tail by one.
Math Workspace anchor: h-5976a6e7d7a1f2db -/
theorem normalizedTotientPrefix_two_errors {N : ℕ} (hN : 0 < N) :
    let P := ∑ d ∈ Ioc 0 N, moebiusSquareTerm d
    |normalizedTotientPrefix N - (N : ℝ) * P| ≤ (harmonic N : ℝ) ∧
      |(N : ℝ) * P - (6 / Real.pi ^ 2) * N| ≤ 1 := by
  let P := ∑ d ∈ Ioc 0 N, moebiusSquareTerm d
  have hNP : (N : ℝ) * P = ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (((N : ℝ) / d) / d) := by
    rw [show P = ∑ d ∈ Ioc 0 N, moebiusSquareTerm d from rfl, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [moebiusSquareTerm]; ring
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  change |normalizedTotientPrefix N - (N : ℝ) * P| ≤ (harmonic N : ℝ) ∧ _
  constructor
  · have he : normalizedTotientPrefix N =
        ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (((N / d : ℕ) : ℝ) / d) := by
      rw [normalizedTotientPrefix_formula]
      exact sum_congr rfl fun d _ => by ring
    rw [he, hNP, ← sum_reciprocal_Ioc]
    refine (moebius_sum_difference_le _ _ _).trans (sum_le_sum fun d hd => ?_)
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
    have hl (x : ℝ) (hx : 0 ≤ x) : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
      linarith [Nat.lt_floor_add_one x]
    have hMd : N / d = ⌊(N : ℝ) / (d : ℝ)⌋₊ := by simp [Nat.floor_div_natCast]
    rw [hMd, ← sub_div, abs_div, abs_of_pos hd0]
    exact div_le_div_of_nonneg_right (hl _ (by positivity)) hd0.le
  · change |(N : ℝ) * P - (6 / Real.pi ^ 2) * N| ≤ 1
    rw [← squarefreeDensity_eq, mul_comm squarefreeDensity, ← mul_sub, abs_mul, abs_of_nonneg hN0.le]
    exact (mul_le_mul_of_nonneg_left (moebiusSquareTerm_prefix_error hN) hN0.le).trans
      (by rw [mul_one_div_cancel hN0.ne'])

/-- An explicit remainder of at most `2 + log N` for the normalized totient sum.
Math Workspace anchor: h-5976a6e7d7a1f2db -/
theorem normalizedTotientPrefix_error {N : ℕ} (hN : 0 < N) :
    |normalizedTotientPrefix N - (6 / Real.pi ^ 2) * N| ≤ 2 + Real.log (N : ℝ) := by
  let P := ∑ d ∈ Ioc 0 N, moebiusSquareTerm d
  have h := normalizedTotientPrefix_two_errors hN
  calc
    _ = |(normalizedTotientPrefix N - (N : ℝ) * P) + ((N : ℝ) * P - (6 / Real.pi ^ 2) * N)| := by ring_nf
    _ ≤ |normalizedTotientPrefix N - (N : ℝ) * P| + |(N : ℝ) * P - (6 / Real.pi ^ 2) * N| := abs_add_le _ _
    _ ≤ (harmonic N : ℝ) + 1 := add_le_add h.1 h.2
    _ ≤ _ := by linarith [(harmonic_log_bounds hN).2.1]

/-- The logarithmic remainder for the normalized totient sum.
Math Workspace anchor: h-5976a6e7d7a1f2db -/
theorem normalizedTotientPrefix_isBigO :
    Asymptotics.IsBigO atTop
      (fun N : ℕ => normalizedTotientPrefix N - (6 / Real.pi ^ 2) * N)
      (fun N : ℕ => Real.log (2 * (N : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hlog := half_le_log_twice hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log (2 * (N : ℝ)))]
  refine (normalizedTotientPrefix_error hN).trans ?_
  rw [Real.log_mul (by norm_num) hN0.ne']
  linarith [half_le_log_two, Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast hN)]

end MathLibrary.ClassicalNumberTheory
