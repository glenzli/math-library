import MathLibrary.ClassicalNumberTheory.ArithmeticFunctions
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.Radical.Basic

/-! # Möbius inversion and counting squarefree integers -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators Topology

/-! ## Divisor sums and squares -/

private theorem moebius_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simpa only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] using h

private theorem real_moebius_inversion {f F : ℕ → ℝ} :
    (∀ n > 0, F n = ∑ d ∈ n.divisors, f d) ↔
      ∀ n > 0, f n = ∑ d ∈ n.divisors, (μ d : ℝ) * F (n / d) := by
  have hform (n : ℕ) :
      (∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ) * F p.2) =
        ∑ d ∈ n.divisors, (μ d : ℝ) * F (n / d) :=
    Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℝ) * F b)
  simpa only [hform, eq_comm] using
    (sum_eq_iff_sum_mul_moebius_eq (f := f) (g := F))

/-- Example 6.1 recovers a single value by cancellation of the four indicated divisor sums.
Math Workspace anchor: h-8f27ffbda776c09f -/
theorem divisor_inversion_at_twelve {f F : ℕ → ℝ} (h : ∀ n > 0, F n = ∑ d ∈ n.divisors, f d) :
    f 12 = F 12 - F 6 - F 4 + F 2 := by
  obtain ⟨_, h4, h6, h12⟩ := small_divisor_tables
  rw [h 12 (by decide), h 6 (by decide), h 4 (by decide), h 2 (by decide),
    h12, h6, h4, show Nat.divisors 2 = {1, 2} by decide]
  norm_num
  ring

/-- The divisor-sum identity at two alone does not give the inverted value there.
Math Workspace anchor: h-796f329754e9a4a7 -/
theorem divisor_inversion_needs_divisor_data :
    let f : ℕ → ℝ := fun _ => 0
    let F : ℕ → ℝ := fun n => if n = 1 then 1 else 0
    F 2 = (∑ d ∈ Nat.divisors 2, f d) ∧
      (∑ d ∈ Nat.divisors 2, (μ d : ℝ) * F (2 / d)) = -1 ∧ f 2 = 0 := by
  dsimp only
  norm_num [show Nat.divisors 2 = {1, 2} by decide, moebius_apply_prime Nat.prime_two]

/-- The integer-valued indicator of squarefreeness.
Math Workspace anchor: h-aaa7ac9397af1c8b -/
def squarefreeIndicator (n : ℕ) : ℤ := if Squarefree n then 1 else 0

/-- The number of squarefree positive integers through a natural cutoff.
Math Workspace anchor: h-aaa7ac9397af1c8b -/
def squarefreeCountUpTo (N : ℕ) : ℕ := ((Ioc 0 N).filter Squarefree).card

/-- The squarefree count for a real cutoff, extended by the natural floor.
Math Workspace anchor: h-aaa7ac9397af1c8b -/
noncomputable def squarefreeCount (x : ℝ) : ℕ := squarefreeCountUpTo ⌊x⌋₊

/-- If the remaining factor is squarefree, the square divisors are exactly the squares of the
divisors of the square part. Math Workspace anchor: h-caad45b7edffd6ce -/
theorem sq_dvd_iff_dvd_square_part {n a b d : ℕ} (ha : 0 < a)
    (h : a ^ 2 * b = n) (hb : Squarefree b) : d ^ 2 ∣ n ↔ d ∣ a := by
  rw [← h]
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · have hb0 : b ≠ 0 := hb.ne_zero
    simp [ha.ne', hb0]
  · have hb0 := hb.ne_zero
    have hab0 : a ^ 2 * b ≠ 0 := by positivity
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd.ne') hab0,
      ← Nat.factorization_le_iff_dvd hd.ne' ha.ne',
      Nat.factorization_mul (pow_ne_zero _ ha.ne') hb0, Nat.factorization_pow, Nat.factorization_pow]
    constructor
    · intro hle p
      have hp := hle p
      have hbp := (Nat.squarefree_iff_factorization_le_one hb0).mp hb p
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
      omega
    · intro hle p
      have hp := hle p
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      omega

/-- The indicator is the Möbius sum over positive integers whose squares divide the input.
Math Workspace anchor: h-caad45b7edffd6ce -/
theorem squarefreeIndicator_eq_sum_moebius {n : ℕ} (hn : 0 < n) :
    squarefreeIndicator n = ∑ d ∈ n.divisors with d ^ 2 ∣ n, μ d := by
  obtain ⟨b, a, _, ha, h, hb⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd : n.divisors.filter (fun d => d ^ 2 ∣ n) = a.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, sq_dvd_iff_dvd_square_part ha h hb]
    refine ⟨fun hx => ⟨hx.2, ha.ne'⟩, fun hx => ⟨⟨?_, hn.ne'⟩, hx.1⟩⟩
    have hsq := (sq_dvd_iff_dvd_square_part ha h hb).mpr hx.1
    exact (dvd_pow_self d (by decide : (2 : ℕ) ≠ 0)).trans hsq
  have hs : Squarefree n ↔ a = 1 := by
    constructor
    · intro hsf
      exact Nat.isUnit_iff.mp (hsf a (by rw [← pow_two, ← h]; exact dvd_mul_right _ _))
    · intro ha1
      simpa [← h, ha1] using hb
  rw [hd, moebius_divisor_sum]
  simp only [squarefreeIndicator, hs]

/-- Existence and uniqueness of the square and squarefree parts of a positive integer.
Math Workspace anchor: h-4356a2d2d007baeb -/
theorem squarefree_decomposition_unique {n : ℕ} (hn : 0 < n) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ Squarefree p.2 ∧ p.1 ^ 2 * p.2 = n := by
  obtain ⟨b, a, _, ha, h, hb⟩ := Nat.sq_mul_squarefree_of_pos hn
  refine ⟨(a, b), ⟨ha, hb, h⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hh⟩
  have hac : a ∣ c := (sq_dvd_iff_dvd_square_part hc hh hd).mp (h ▸ dvd_mul_right _ _)
  have hca : c ∣ a := (sq_dvd_iff_dvd_square_part ha h hb).mp (hh ▸ dvd_mul_right _ _)
  have he : c = a := Nat.dvd_antisymm hca hac
  subst c
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos ha _) (hh.trans h.symm))

private theorem sqrt_floor_eq_floor_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Nat.sqrt ⌊x⌋₊ = ⌊Real.sqrt x⌋₊ := by
  apply le_antisymm
  · apply Nat.le_floor
    apply (Real.le_sqrt (by positivity) hx).mpr
    have hN := Nat.le_sqrt.mp (le_rfl : Nat.sqrt ⌊x⌋₊ ≤ Nat.sqrt ⌊x⌋₊)
    calc
      _ ≤ (⌊x⌋₊ : ℝ) := by rw [pow_two]; exact_mod_cast hN
      _ ≤ x := Nat.floor_le hx
  · apply Nat.le_sqrt.mpr
    refine Nat.le_floor ?_
    push_cast
    rw [← pow_two]
    exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg x)) 2).trans_eq
      (Real.sq_sqrt hx)

private theorem card_filtered_multiples (N q : ℕ) (hq : 0 < q)
    (keep : ℕ → Prop) [DecidablePred keep] :
    ((Ioc 0 N).filter (fun n => keep n ∧ q ∣ n)).card =
      ((Ioc 0 (N / q)).filter (fun m => keep (q * m))).card := by
  apply Eq.symm
  refine card_bij' (fun m _ => q * m) (fun n _ => n / q) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨⟨hm0, hmN⟩, hkeep⟩ := (mem_filter.mp hm).imp_left mem_Ioc.mp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity, by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp hmN⟩, hkeep, dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨⟨hn0, hnN⟩, hkeep, hd⟩ := (mem_filter.mp hn).imp_left mem_Ioc.mp
    have he : q * (n / q) = n := by simpa [Nat.mul_comm] using Nat.div_mul_cancel hd
    have hnq : 0 < n / q := by
      by_contra! hz
      have hz' : n / q = 0 := Nat.eq_zero_of_le_zero hz
      exact hn0.ne' (by simpa [hz'] using he.symm)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnq, Nat.div_le_div_right hnN⟩, by simpa only [he] using hkeep⟩
  · intro m _
    exact Nat.mul_div_cancel_left m hq
  · intro n hn
    simpa [Nat.mul_comm] using Nat.div_mul_cancel (mem_filter.mp hn).2.2

private theorem squarefree_count_filtered (N : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    (((Ioc 0 N).filter (fun n => keep n ∧ Squarefree n)).card : ℤ) =
      ∑ d ∈ Ioc 0 (Nat.sqrt N), μ d *
        (((Ioc 0 (N / d ^ 2)).filter (fun m => keep (d ^ 2 * m))).card : ℤ) := by
  let S := (Ioc 0 N).filter keep
  let D := Ioc 0 (Nat.sqrt N)
  have hindicator :
      (((Ioc 0 N).filter (fun n => keep n ∧ Squarefree n)).card : ℤ) =
        ∑ n ∈ S, squarefreeIndicator n := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    simp only [S, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hk : keep n <;> by_cases hs : Squarefree n <;> simp [squarefreeIndicator, hk, hs]
  have hrow (n : ℕ) (hn : n ∈ S) :
      squarefreeIndicator n = ∑ d ∈ D, if d ^ 2 ∣ n then μ d else 0 := by
    obtain ⟨⟨hn0, hnN⟩, _⟩ := (mem_filter.mp hn).imp_left mem_Ioc.mp
    rw [squarefreeIndicator_eq_sum_moebius hn0]
    have he : n.divisors.filter (fun d => d ^ 2 ∣ n) = D.filter (fun d => d ^ 2 ∣ n) := by
      ext d
      simp only [D, mem_filter, Nat.mem_divisors, mem_Ioc]
      constructor
      · rintro ⟨⟨hd, _⟩, hs⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn0, Nat.le_sqrt.mpr (by
          simpa only [pow_two] using (Nat.le_of_dvd hn0 hs).trans hnN)⟩, hs⟩
      · rintro ⟨_, hs⟩
        exact ⟨⟨(dvd_pow_self d (by decide : (2 : ℕ) ≠ 0)).trans hs, hn0.ne'⟩, hs⟩
    rw [he, sum_filter]
  rw [hindicator, sum_congr rfl hrow, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := (mem_Ioc.mp hd).1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm (μ d)]
  have hF : S.filter (fun n => d ^ 2 ∣ n) =
      (Ioc 0 N).filter (fun n => keep n ∧ d ^ 2 ∣ n) := by simp [S, filter_filter]
  rw [hF, card_filtered_multiples N _ (pow_pos hd0 _) keep, mul_comm]

private theorem squarefree_count_nat_formula (N : ℕ) :
    (squarefreeCountUpTo N : ℤ) = ∑ d ∈ Ioc 0 (Nat.sqrt N), μ d * ((N / d ^ 2 : ℕ) : ℤ) := by
  simpa only [true_and, filter_true, Nat.card_Ioc, Nat.sub_zero, squarefreeCountUpTo]
    using squarefree_count_filtered N (fun _ => True)

/-- The exact real-cutoff formula, including perfect-square endpoints.
Math Workspace anchor: h-caad45b7edffd6ce -/
theorem squarefreeCount_formula {x : ℝ} (hx : 0 ≤ x) :
    (squarefreeCount x : ℤ) =
      ∑ d ∈ Ioc 0 ⌊Real.sqrt x⌋₊, μ d * (⌊x / (d : ℝ) ^ 2⌋₊ : ℤ) := by
  simp_rw [← Nat.cast_pow, Nat.floor_div_natCast, squarefreeCount, squarefree_count_nat_formula,
    sqrt_floor_eq_floor_sqrt hx]

/-- The empty cutoff and the first positive cutoff in the exact count.
Math Workspace anchor: h-caad45b7edffd6ce -/
theorem squarefreeCount_initial :
    (∀ x : ℝ, x < 1 → squarefreeCount x = 0) ∧ squarefreeCount 1 = 1 := by
  constructor
  · intro x hx
    simp [squarefreeCount, Nat.floor_eq_zero.mpr hx, squarefreeCountUpTo]
  · rw [squarefreeCount, Nat.floor_one, squarefreeCountUpTo, show Ioc (0 : ℕ) 1 = {1} by decide]
    rw [filter_singleton, if_pos squarefree_one, card_singleton]

/-- Counting by the unique square part yields exercise 6.3's summation identity.
Math Workspace anchor: h-4356a2d2d007baeb -/
theorem squarefree_decomposition_count {x : ℝ} (hx : 0 ≤ x) :
    ⌊x⌋₊ = ∑ a ∈ Ioc 0 ⌊Real.sqrt x⌋₊, squarefreeCount (x / (a : ℝ) ^ 2) := by
  let N := ⌊x⌋₊
  let D := Ioc 0 (Nat.sqrt N)
  let B (a : ℕ) := (squarefreeCountUpTo (N / a ^ 2))
  let P := (D ×ˢ Ioc 0 N).filter (fun p => Squarefree p.2 ∧ p.1 ^ 2 * p.2 ≤ N)
  have hcount : P.card = (Ioc 0 N).card := by
    refine card_bij (fun p _ => p.1 ^ 2 * p.2) ?_ ?_ ?_
    · intro p hp
      simp only [P, D, mem_filter, mem_product, mem_Ioc] at hp ⊢
      exact ⟨Nat.mul_pos (pow_pos hp.1.1.1 _) hp.1.2.1, hp.2.2⟩
    · intro p hp q hq he
      simp only [P, D, mem_filter, mem_product, mem_Ioc] at hp hq
      have hp0 : 0 < p.1 ^ 2 * p.2 := Nat.mul_pos (pow_pos hp.1.1.1 _) hp.1.2.1
      obtain ⟨w, _, hunique⟩ := squarefree_decomposition_unique hp0
      exact (hunique p ⟨hp.1.1.1, hp.2.1, rfl⟩).trans (hunique q ⟨hq.1.1.1, hq.2.1, he.symm⟩).symm
    · intro n hn
      obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
      obtain ⟨⟨a, b⟩, ⟨ha, hb, he⟩, _⟩ := squarefree_decomposition_unique hn0
      change a ^ 2 * b = n at he
      have hb0 : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
      have ha2 : a ^ 2 ≤ n := by rw [← he]; exact Nat.le_mul_of_pos_right _ hb0
      have hbn : b ≤ n := by rw [← he]; exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
      refine ⟨(a, b), ?_, he⟩
      simp only [P, mem_filter, mem_product, D, mem_Ioc]
      exact ⟨⟨⟨ha, Nat.le_sqrt.mpr (by simpa only [pow_two] using ha2.trans hnN)⟩,
        ⟨hb0, hbn.trans hnN⟩⟩, hb, by rwa [he]⟩
  have hcols : P.card = ∑ a ∈ D, B a := by
    have hm : (P : Set (ℕ × ℕ)).MapsTo Prod.fst D := fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl fun a ha => ?_
    have ha0 := (mem_Ioc.mp ha).1
    have he :
        P.filter (fun p => p.1 = a) =
          ({a} : Finset ℕ) ×ˢ (Ioc 0 (N / a ^ 2)).filter Squarefree := by
      ext p
      rcases p with ⟨u, v⟩
      simp only [P, mem_filter, mem_product, mem_singleton, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hv⟩, hs, hp⟩, rfl⟩
        exact ⟨rfl, ⟨hv.1, (Nat.le_div_iff_mul_le (pow_pos ha0 _)).mpr
          (by simpa [Nat.mul_comm] using hp)⟩, hs⟩
      · rintro ⟨rfl, ⟨hv, hdiv⟩, hs⟩
        refine ⟨⟨⟨ha, ⟨hv, hdiv.trans (Nat.div_le_self _ _)⟩⟩, hs, ?_⟩, rfl⟩
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (pow_pos ha0 _)).mp hdiv
    simp only [he, card_product, card_singleton, one_mul, B, squarefreeCountUpTo]
  have he : N = ∑ a ∈ D, B a := by simpa only [Nat.card_Ioc, Nat.sub_zero, hcols] using hcount.symm
  simp_rw [squarefreeCount, ← Nat.cast_pow, Nat.floor_div_natCast]
  simpa only [D, B, N, sqrt_floor_eq_floor_sqrt hx] using he

/-! ## Numerical examples and the quadratic inverse -/

private theorem moebius_four : μ 4 = 0 := moebius_eq_zero_of_not_squarefree (by decide)

private theorem moebius_eight : μ 8 = 0 := moebius_eq_zero_of_not_squarefree (by decide)

private theorem moebius_nine : μ 9 = 0 := by
  simpa using moebius_apply_prime_pow Nat.prime_three (k := 2) (by decide)

private theorem moebius_six : μ 6 = 1 := by
  change μ (2 * 3) = 1
  rw [isMultiplicative_moebius.map_mul_of_coprime (by decide),
    moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three]
  norm_num

private theorem moebius_ten : μ 10 = 1 := by
  change μ (2 * 5) = 1
  rw [isMultiplicative_moebius.map_mul_of_coprime (by decide),
    moebius_apply_prime Nat.prime_two, moebius_apply_prime (by decide : Nat.Prime 5)]
  norm_num

private theorem squarefreeCount_natCast (N : ℕ) : squarefreeCount (N : ℝ) = squarefreeCountUpTo N := by
  simp [squarefreeCount]

/-- The weights up to six and the resulting count in example 6.2.
Math Workspace anchor: h-3d8c67dd551d9419 -/
theorem squarefreeCount_forty :
    (μ 1 = 1 ∧ μ 2 = -1 ∧ μ 3 = -1 ∧ μ 4 = 0 ∧ μ 5 = -1 ∧ μ 6 = 1) ∧
      squarefreeCount 40 = 26 := by
  have h2 := moebius_apply_prime Nat.prime_two
  have h3 := moebius_apply_prime Nat.prime_three
  have h5 := moebius_apply_prime (by decide : Nat.Prime 5)
  refine ⟨⟨moebius_apply_one, h2, h3, moebius_four, h5, moebius_six⟩, ?_⟩
  change squarefreeCount ((40 : ℕ) : ℝ) = 26
  rw [squarefreeCount_natCast]
  have h := squarefree_count_nat_formula 40
  rw [show Nat.sqrt 40 = 6 from (Nat.eq_sqrt'.mpr (by decide)).symm,
    show Ioc 0 6 = {1, 2, 3, 4, 5, 6} by decide] at h
  norm_num [moebius_apply_one, h2, h3, moebius_four, h5, moebius_six] at h
  exact_mod_cast h

/-- Dropping the square endpoint at four produces four even though the correct count is three.
Math Workspace anchor: h-a4f6f19afc99ea1b -/
theorem squarefreeCount_square_endpoint :
    squarefreeCount 4 = 3 ∧
      (∑ d ∈ (Ioc (0 : ℕ) 2).filter (fun d : ℕ => (d : ℝ) < Real.sqrt 4),
        μ d * (⌊4 / (d : ℝ) ^ 2⌋₊ : ℤ)) = 4 := by
  have h2 := moebius_apply_prime Nat.prime_two
  have hset : Ioc 0 2 = {1, 2} := by decide
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · change squarefreeCount ((4 : ℕ) : ℝ) = 3
    rw [squarefreeCount_natCast]
    have h := squarefree_count_nat_formula 4
    rw [show Nat.sqrt 4 = 2 from Nat.sqrt_eq' 2, hset] at h
    norm_num [moebius_apply_one, h2] at h
    exact_mod_cast h
  · norm_num [hset, hsqrt, filter_insert, filter_singleton, moebius_apply_one]

private theorem floor_99_half : ⌊(199 / 2 : ℝ)⌋₊ = 99 :=
  (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)

/-- The floor increments between the two cutoffs are one on the four listed square divisors
and zero elsewhere through ten. Math Workspace anchor: h-4ca0ee0cca96b3cf -/
theorem squarefreeCount_hundred_floor_steps {d : ℕ} (hd : d ∈ Ioc 0 10) :
    ⌊(100 : ℝ) / (d : ℝ) ^ 2⌋₊ =
      ⌊(199 / 2 : ℝ) / (d : ℝ) ^ 2⌋₊ + if d ∈ ({1, 2, 5, 10} : Finset ℕ) then 1 else 0 := by
  obtain ⟨h0, h10⟩ := mem_Ioc.mp hd
  change ⌊((100 : ℕ) : ℝ) / (d : ℝ) ^ 2⌋₊ = _
  simp_rw [← Nat.cast_pow, Nat.floor_div_natCast, Nat.floor_natCast, floor_99_half]
  interval_cases d <;> norm_num

/-- The two counts in exercise 6.2 follow by evaluating the finite Möbius sums.
Math Workspace anchor: h-4ca0ee0cca96b3cf -/
theorem squarefreeCount_around_hundred :
    squarefreeCount (199 / 2) = 61 ∧ squarefreeCount 100 = 61 := by
  have h2 := moebius_apply_prime Nat.prime_two
  have h3 := moebius_apply_prime Nat.prime_three
  have h5 := moebius_apply_prime (by decide : Nat.Prime 5)
  have h7 := moebius_apply_prime (by decide : Nat.Prime 7)
  have h99 := squarefree_count_nat_formula 99
  have h100 := squarefree_count_nat_formula 100
  rw [show Nat.sqrt 99 = 9 from (Nat.eq_sqrt'.mpr (by decide)).symm,
    show Ioc 0 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide] at h99
  rw [show Nat.sqrt 100 = 10 from Nat.sqrt_eq' 10,
    show Ioc 0 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide] at h100
  norm_num [moebius_apply_one, h2, h3, moebius_four, h5, moebius_six, h7,
    moebius_eight, moebius_nine, moebius_ten] at h99 h100
  constructor
  · rw [squarefreeCount, floor_99_half]
    exact_mod_cast h99
  · change squarefreeCount ((100 : ℕ) : ℝ) = 61
    rw [squarefreeCount_natCast]
    exact_mod_cast h100

/-- Precisely these nonzero Möbius weights see a change in their floor factors at 100.
Math Workspace anchor: h-4ca0ee0cca96b3cf -/
theorem squarefreeCount_hundred_changed_terms :
    ((Ioc 0 10).filter (fun d : ℕ => μ d ≠ 0 ∧
      ⌊(199 / 2 : ℝ) / (d : ℝ) ^ 2⌋₊ ≠ ⌊(100 : ℝ) / (d : ℝ) ^ 2⌋₊)) = {1, 2, 5, 10} ∧
      μ 1 + μ 2 + μ 5 + μ 10 = 0 := by
  have h2 := moebius_apply_prime Nat.prime_two
  have h5 := moebius_apply_prime (by decide : Nat.Prime 5)
  refine ⟨?_, by norm_num [moebius_apply_one, h2, h5, moebius_ten]⟩
  change (Ioc 0 10).filter (fun d : ℕ => μ d ≠ 0 ∧
    ⌊(199 / 2 : ℝ) / (d : ℝ) ^ 2⌋₊ ≠ ⌊((100 : ℕ) : ℝ) / (d : ℝ) ^ 2⌋₊) = _
  simp_rw [← Nat.cast_pow, Nat.floor_div_natCast, floor_99_half, Nat.floor_natCast]
  ext d
  by_cases hd : d ∈ Ioc 0 10
  · obtain ⟨h0, h10⟩ := mem_Ioc.mp hd
    interval_cases d <;> norm_num [moebius_apply_one, h2, h5, moebius_ten]
  · simp only [mem_filter, hd, false_and, false_iff]
    intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact hd (by decide)

private noncomputable def reciprocalSquareFunction : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n : ℝ) ^ 2, by simp⟩

private theorem reciprocalSquareFunction_multiplicative : reciprocalSquareFunction.IsMultiplicative := by
  refine ⟨by simp [reciprocalSquareFunction], ?_⟩
  intro m n _
  simp only [reciprocalSquareFunction, coe_mk, Nat.cast_mul, mul_pow, one_div_mul_one_div]

/-- The reciprocal-square Möbius divisor weights expand as a product over distinct primes.
Math Workspace anchor: h-68bc636e369efdd0 -/
theorem moebius_square_reciprocal_divisor_product {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (μ d : ℝ) / (d : ℝ) ^ 2) =
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  let r := UniqueFactorizationMonoid.radical n
  have hr : Squarefree r := UniqueFactorizationMonoid.squarefree_radical
  have hset : n.divisors.filter Squarefree = r.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hs⟩
      exact ⟨(UniqueFactorizationMonoid.dvd_radical_iff hs.isRadical hn.ne').mpr hd, hr.ne_zero⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨hd.trans UniqueFactorizationMonoid.radical_dvd_self, hn.ne'⟩, hr.squarefree_of_dvd hd⟩
  have hp : r.primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hr.ne_zero, Nat.mem_primeFactors_of_ne_zero hn.ne']
    constructor
    · rintro ⟨hprime, hd⟩
      exact ⟨hprime, hd.trans UniqueFactorizationMonoid.radical_dvd_self⟩
    · rintro ⟨hprime, hd⟩
      exact ⟨hprime, (UniqueFactorizationMonoid.dvd_radical_iff hprime.squarefree.isRadical hn.ne').mpr hd⟩
  calc
    _ = ∑ d ∈ n.divisors with Squarefree d, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      rw [sum_filter]
      exact sum_congr rfl fun d _ => by by_cases hd : Squarefree d <;> simp [hd]
    _ = _ := by
      rw [hset, ← hp]
      simpa only [reciprocalSquareFunction, coe_mk, mul_one_div]
        using (IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree reciprocalSquareFunction
          reciprocalSquareFunction_multiplicative hr).symm

/-- The explicit Möbius inverse of the square function in exercise 6.1.
Math Workspace anchor: h-68bc636e369efdd0 -/
noncomputable def squareDivisorInverse (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * ((n / d : ℕ) : ℝ) ^ 2

/-- Möbius inversion gives both existence and uniqueness of the quadratic inverse.
Math Workspace anchor: h-68bc636e369efdd0 -/
theorem squareDivisorInverse_characterization (f : ℕ → ℝ) :
    (∀ n : ℕ, 0 < n → (n : ℝ) ^ 2 = ∑ d ∈ n.divisors, f d) ↔ ∀ n > 0, f n = squareDivisorInverse n :=
  real_moebius_inversion

/-- The inverse is the square of the input times its finite prime product.
Math Workspace anchor: h-68bc636e369efdd0 -/
theorem squareDivisorInverse_product {n : ℕ} (hn : 0 < n) :
    squareDivisorInverse n = (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  rw [← moebius_square_reciprocal_divisor_product hn, mul_sum, squareDivisorInverse]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'),
    div_pow]
  ring

/-- The indicated evaluations for exercise 6.1.
Math Workspace anchor: h-68bc636e369efdd0 -/
theorem squareDivisorInverse_evaluations : squareDivisorInverse 1 = 1 ∧ squareDivisorInverse 72 = 3456 := by
  constructor
  · rw [squareDivisorInverse_product (by decide)]
    simp
  · have hp : Nat.primeFactors 72 = {2, 3} := by
      rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_prime_pow (by decide : (3 : ℕ) ≠ 0) Nat.prime_two,
        Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_three]
      decide
    rw [squareDivisorInverse_product (by decide), hp]
    norm_num

/-! ## The reciprocal-square series and the main term -/

/-- The Möbius weight after replacing a divisor quotient by its real value.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
noncomputable def moebiusSquareTerm (n : ℕ) : ℝ := (μ n : ℝ) / (n : ℝ) ^ 2

private theorem abs_moebius_real_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem moebiusSquareTerm_norm_le (n : ℕ) : ‖moebiusSquareTerm n‖ ≤ 1 / (n : ℝ) ^ 2 := by
  rw [Real.norm_eq_abs, moebiusSquareTerm, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (abs_moebius_real_le_one n) (by positivity)

/-- The reciprocal-square tail has the telescoping upper bound from (6.2).
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
theorem reciprocal_square_tail_le {L : ℕ} (hL : 0 < L) :
    (∑' j : ℕ, 1 / ((j + (L + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
  have hs := (summable_nat_add_iff (L + 1)).2 hasSum_zeta_two.summable
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  have hs' (j : ℕ) :
      1 / ((j + (L + 1) : ℕ) : ℝ) ^ 2 ≤
        1 / ((j + L : ℕ) : ℝ) - 1 / (((j + 1) + L : ℕ) : ℝ) := by
    let a := ((j + L : ℕ) : ℝ)
    have ha : 0 < a := by
      change 0 < ((j + L : ℕ) : ℝ)
      exact_mod_cast (show 0 < j + L by omega)
    rw [show ((j + (L + 1) : ℕ) : ℝ) = a + 1 by dsimp [a]; push_cast; ring,
      show (((j + 1) + L : ℕ) : ℝ) = a + 1 by dsimp [a]; push_cast; ring,
      show 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) by field_simp; ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_two]
    gcongr
    linarith
  calc
    _ ≤ ∑ j ∈ range N, (1 / ((j + L : ℕ) : ℝ) - 1 / (((j + 1) + L : ℕ) : ℝ)) :=
      sum_le_sum fun j _ => hs' j
    _ = 1 / (L : ℝ) - 1 / ((N + L : ℕ) : ℝ) := by
      simpa only [zero_add] using Finset.sum_range_sub' (fun j : ℕ => 1 / ((j + L : ℕ) : ℝ)) N
    _ ≤ _ := sub_le_self _ (by positivity)

private theorem reciprocal_square_tail_majorant {u : ℕ → ℝ}
    (hu : ∀ n, ‖u n‖ ≤ 1 / (n : ℝ) ^ 2) {L : ℕ} (hL : 0 < L) :
    |∑' j : ℕ, u (j + (L + 1))| ≤ 1 / (L : ℝ) := by
  have hs := (summable_nat_add_iff (L + 1)).2 hasSum_zeta_two.summable
  rw [← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hs.hasSum fun j => hu (j + (L + 1))).trans (reciprocal_square_tail_le hL)

private theorem reciprocal_square_restricted_truncation {u : ℕ → ℝ}
    (hu : ∀ n, ‖u n‖ ≤ 1 / (n : ℝ) ^ 2) (h0 : u 0 = 0) {L : ℕ} (hL : 0 < L) :
    |(∑ n ∈ Ioc 0 L, u n) - ∑' n, u n| ≤ 1 / (L : ℝ) := by
  have hpref : (∑ n ∈ Ioc 0 L, u n) = ∑ n ∈ range (L + 1), u n := by
    refine sum_subset ?_ ?_
    · exact fun n hn => mem_range_succ_iff.mpr (mem_Ioc.mp hn).2
    · intro n hnr hni
      have hL' := mem_range_succ_iff.mp hnr
      have hn0 : n = 0 := by
        by_contra hn
        exact hni (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn, hL'⟩)
      simpa only [hn0] using h0
  have hs := hasSum_zeta_two.summable.of_norm_bounded hu
  rw [hpref, ← hs.sum_add_tsum_nat_add (L + 1), sub_add_cancel_left, abs_neg]
  exact reciprocal_square_tail_majorant hu hL

/-- The coefficient series in the squarefree density.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
noncomputable def squarefreeDensity : ℝ := ∑' d, moebiusSquareTerm d

/-- The coefficient series converges absolutely.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
theorem moebiusSquareTerm_summable_norm : Summable (fun n : ℕ => ‖moebiusSquareTerm n‖) :=
  hasSum_zeta_two.summable.of_nonneg_of_le (fun _ => norm_nonneg _) moebiusSquareTerm_norm_le

private theorem real_LSeries_at_two (g : ℕ → ℝ) :
    LSeries (fun n => (g n : ℂ)) (2 : ℂ) = ((∑' n : ℕ, g n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-- The standard Dirichlet-series inversion and the Basel sum evaluate the coefficient.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
theorem squarefreeDensity_eq : squarefreeDensity = 6 / Real.pi ^ 2 := by
  have hz : LSeries (1 : ℕ → ℂ) (2 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [← hasSum_zeta_two.tsum_eq]
    simpa only [Complex.ofReal_one] using (real_LSeries_at_two (fun _ => 1))
  have hm : LSeries (fun n => (μ n : ℂ)) (2 : ℂ) = (squarefreeDensity : ℂ) := by
    simpa only [squarefreeDensity, moebiusSquareTerm, Complex.ofReal_intCast] using
      (real_LSeries_at_two (fun n => (μ n : ℝ)))
  have h := LSeries_one_mul_Lseries_moebius (s := (2 : ℂ)) (by norm_num)
  change LSeries (1 : ℕ → ℂ) 2 * LSeries (fun n => (μ n : ℂ)) 2 = 1 at h
  rw [hz, hm] at h
  have hre : (Real.pi ^ 2 / 6) * squarefreeDensity = 1 := by exact_mod_cast h
  calc
    _ = 1 / (Real.pi ^ 2 / 6) := (eq_div_iff (by positivity)).2 (by simpa [mul_comm] using hre)
    _ = _ := by ring

private theorem moebius_rounding_bound (S : Finset ℕ) (rounded exact : ℕ → ℝ) {B : ℝ}
    (h : ∀ d ∈ S, |rounded d - exact d| ≤ B) :
    |(∑ d ∈ S, (μ d : ℝ) * rounded d) - ∑ d ∈ S, (μ d : ℝ) * exact d| ≤ (S.card : ℝ) * B := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ S, B := by
      refine sum_le_sum fun d hd => ?_
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (abs_moebius_real_le_one d) (h d hd) (abs_nonneg _) (by norm_num)).trans_eq (one_mul B)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem sqrt_truncation_bound {x : ℝ} (hx : 1 ≤ x) :
    let D := (⌊Real.sqrt x⌋₊ : ℝ)
    D + x / D ≤ 3 * Real.sqrt x := by
  let s := Real.sqrt x
  let D := (⌊s⌋₊ : ℝ)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hx
  have hD : 1 ≤ D := by
    change 1 ≤ (⌊s⌋₊ : ℝ)
    exact_mod_cast (Nat.le_floor (by simpa using hs) : 1 ≤ ⌊s⌋₊)
  have hlo : D ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
  have hup : s < D + 1 := Nat.lt_floor_add_one _
  have hdiv : x / D ≤ 2 * s := by
    apply (div_le_iff₀ (show 0 < D by linarith)).2
    rw [← Real.sq_sqrt (by linarith : 0 ≤ x)]
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ 2 * D - s by linarith)]
  change D + x / D ≤ 3 * s
  linarith

/-- The explicit discrepancy bound, with the truncation height kept in the estimate.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
theorem squarefreeCount_discrepancy {x : ℝ} (hx : 1 ≤ x) :
    let D := (⌊Real.sqrt x⌋₊ : ℝ)
    |(squarefreeCount x : ℝ) - (6 / Real.pi ^ 2) * x| ≤ D + x / D ∧
      D + x / D ≤ 3 * Real.sqrt x := by
  let D := ⌊Real.sqrt x⌋₊
  let P := ∑ d ∈ Ioc 0 D, moebiusSquareTerm d
  have hx0 : 0 ≤ x := by linarith
  have hD : 0 < D := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hx)
  have hq := congrArg (fun n : ℤ => (n : ℝ)) (squarefreeCount_formula hx0)
  push_cast at hq
  change (squarefreeCount x : ℝ) = ∑ d ∈ Ioc 0 D, (μ d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) at hq
  have hp : x * P = ∑ d ∈ Ioc 0 D, (μ d : ℝ) * (x / (d : ℝ) ^ 2) := by
    dsimp only [P]
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by simp only [moebiusSquareTerm]; ring
  have hr : |(squarefreeCount x : ℝ) - x * P| ≤ (D : ℝ) := by
    rw [hq, hp]
    have h := moebius_rounding_bound (Ioc 0 D) (fun d => (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ))
      (fun d => x / (d : ℝ) ^ 2) (B := 1) fun d _ => by
        have hnonneg : 0 ≤ x / (d : ℝ) ^ 2 := by positivity
        have hlo := Nat.floor_le hnonneg
        have hup := Nat.lt_floor_add_one (x / (d : ℝ) ^ 2)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using h
  have ht : |P - squarefreeDensity| ≤ 1 / (D : ℝ) :=
    reciprocal_square_restricted_truncation moebiusSquareTerm_norm_le (by simp [moebiusSquareTerm]) hD
  refine ⟨?_, sqrt_truncation_bound hx⟩
  change |(squarefreeCount x : ℝ) - (6 / Real.pi ^ 2) * x| ≤ (D : ℝ) + x / D
  rw [← squarefreeDensity_eq]
  calc
    _ = |((squarefreeCount x : ℝ) - x * P) + x * (P - squarefreeDensity)| := by ring_nf
    _ ≤ |(squarefreeCount x : ℝ) - x * P| + |x * (P - squarefreeDensity)| := abs_add_le _ _
    _ ≤ (D : ℝ) + x / D := by
      rw [abs_mul, abs_of_nonneg hx0, div_eq_mul_one_div]
      exact add_le_add hr (mul_le_mul_of_nonneg_left ht hx0)

/-- The squarefree discrepancy is of square-root order at infinity.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
theorem squarefreeCount_discrepancy_isBigO :
    Asymptotics.IsBigO atTop (fun x => (squarefreeCount x : ℝ) - (6 / Real.pi ^ 2) * x) Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  obtain ⟨h₁, h₂⟩ := squarefreeCount_discrepancy hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x)] using h₁.trans h₂

/-- The ratio to the cutoff tends to the squarefree density.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
theorem squarefreeCount_density_limit :
    Tendsto (fun x : ℝ => (squarefreeCount x : ℝ) / x) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let c : ℝ := 6 / Real.pi ^ 2
  have hbound : Tendsto (fun x : ℝ => 3 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hcent : Tendsto (fun x : ℝ => (squarefreeCount x : ℝ) / x - c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hbound (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hs0 := Real.sqrt_pos_of_pos hx0
    obtain ⟨h₁, h₂⟩ := squarefreeCount_discrepancy hx
    change |(squarefreeCount x : ℝ) / x - c| ≤ _
    calc
      _ = |((squarefreeCount x : ℝ) - c * x) / x| := by
        apply congrArg abs
        field_simp
      _ = |(squarefreeCount x : ℝ) - c * x| / x := by rw [abs_div, abs_of_pos hx0]
      _ ≤ (3 * Real.sqrt x) / x := div_le_div_of_nonneg_right (h₁.trans h₂) hx0.le
      _ = 3 / Real.sqrt x := by
        apply (div_eq_div_iff hx0.ne' hs0.ne').2
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hx0.le]
  simpa only [sub_add_cancel, zero_add, c] using hcent.add_const c

/-- The introductory proportion among the first `N` integers has the same limit.
Math Workspace anchor: h-da8a4bb3dc0359f1 -/
theorem squarefreeCount_integer_density_limit :
    Tendsto (fun N : ℕ => (squarefreeCount (N : ℝ) : ℝ) / (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) :=
  squarefreeCount_density_limit.comp tendsto_natCast_atTop_atTop

/-! ## The finite prime product -/

/-- The Euler factors through the real bound `y`.
Math Workspace anchor: h-51f9b57a671fd0bc -/
noncomputable def squarefreePrimeProduct (y : ℝ) : ℝ :=
  ∏ p ∈ range (⌊y⌋₊ + 1) with p.Prime, (1 - 1 / (p : ℝ) ^ 2)

/-- The finite product includes exactly the terms corresponding to divisors of the primorial.
Math Workspace anchor: h-51f9b57a671fd0bc -/
theorem squarefreePrimeProduct_expansion (y : ℝ) :
    squarefreePrimeProduct y = ∑ d ∈ (primorial ⌊y⌋₊).divisors, moebiusSquareTerm d := by
  let S := (range (⌊y⌋₊ + 1)).filter Nat.Prime
  have hf : (primorial ⌊y⌋₊).primeFactors = S := by
    change Nat.primeFactors (∏ p ∈ S, p) = S
    exact Nat.primeFactors_prod fun p hp => (mem_filter.mp hp).2
  simpa only [hf, S, squarefreePrimeProduct, moebiusSquareTerm]
    using (moebius_square_reciprocal_divisor_product (primorial_pos ⌊y⌋₊)).symm

/-- Exercise 6.4 bounds the omitted terms by the reciprocal-square tail beyond the prime bound.
Math Workspace anchor: h-51f9b57a671fd0bc -/
theorem squarefreePrimeProduct_error {y : ℝ} (hy : 1 ≤ y) :
    |squarefreePrimeProduct y - squarefreeDensity| ≤ 1 / (⌊y⌋₊ : ℝ) := by
  let L := ⌊y⌋₊
  let S := (primorial L).divisors
  let part (d : ℕ) := if d ∈ S then moebiusSquareTerm d else 0
  let rest (d : ℕ) := if d ∈ S then 0 else moebiusSquareTerm d
  have hL : 0 < L := Nat.le_floor (by simpa using hy)
  have hp (d : ℕ) : ‖part d‖ ≤ 1 / (d : ℝ) ^ 2 := by
    by_cases hd : d ∈ S
    · simpa only [part, if_pos hd] using moebiusSquareTerm_norm_le d
    · simp [part, hd]
  have hr (d : ℕ) : ‖rest d‖ ≤ 1 / (d : ℝ) ^ 2 := by
    by_cases hd : d ∈ S
    · simp [rest, hd]
    · simpa only [rest, if_neg hd] using moebiusSquareTerm_norm_le d
  have h₁ := hasSum_zeta_two.summable.of_norm_bounded hp
  have h₂ := hasSum_zeta_two.summable.of_norm_bounded hr
  have hsplit (d : ℕ) : part d + rest d = moebiusSquareTerm d := by
    by_cases hd : d ∈ S <;> simp [part, rest, hd]
  have hp_sum : (∑' d : ℕ, part d) = squarefreePrimeProduct y := by
    rw [squarefreePrimeProduct_expansion]
    have he : (∑' d : ℕ, part d) = ∑ d ∈ S, part d :=
      tsum_eq_sum fun d hd => by simp [part, hd]
    rw [he]
    exact sum_congr rfl fun d hd => by
      have hd' : d ∈ S := hd
      simp only [part, if_pos hd']
  have hC : squarefreePrimeProduct y + (∑' d : ℕ, rest d) = squarefreeDensity := by
    rw [← hp_sum, ← h₁.tsum_add h₂, squarefreeDensity]
    exact tsum_congr hsplit
  have hzero (d : ℕ) (hd : d ≤ L) : rest d = 0 := by
    by_cases hsf : Squarefree d
    · have hdvd : d ∣ primorial L := hsf.dvd_primorial.trans (primorial_dvd_primorial hd)
      have hS : d ∈ S := Nat.mem_divisors.mpr ⟨hdvd, (primorial_pos _).ne'⟩
      simp [rest, hS]
    · simp [rest, moebiusSquareTerm, hsf]
  have htail := reciprocal_square_restricted_truncation hr (hzero _ (Nat.zero_le _)) hL
  have hh : (∑ n ∈ Ioc 0 L, rest n) = 0 := sum_eq_zero fun n hn => hzero n (mem_Ioc.mp hn).2
  rw [hh, zero_sub, abs_neg] at htail
  rw [← hC, sub_add_cancel_left, abs_neg]
  exact htail

/-- The real-cutoff prime product tends to the same squarefree density.
Math Workspace anchor: h-51f9b57a671fd0bc -/
theorem squarefreePrimeProduct_limit :
    Tendsto squarefreePrimeProduct atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hcast : Tendsto (fun y : ℝ => (⌊y⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hlim : Tendsto (fun y : ℝ => 1 / (⌊y⌋₊ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hcent : Tendsto (fun y : ℝ => squarefreePrimeProduct y - squarefreeDensity) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy using squarefreePrimeProduct_error hy
  simpa only [sub_add_cancel, zero_add, squarefreeDensity_eq] using hcent.add_const squarefreeDensity

/-! ## Odd squarefree integers -/

private theorem card_odd_Ioc (n : ℕ) :
    ((Ioc 0 n).filter Odd).card = (n + 1) / 2 := by
  have heq : (range (n + 1)).filter (fun k => k ≠ 0 ∧ 2 ∣ k) =
      (Ioc 0 n).filter (fun k => 2 ∣ k) := by
    ext k
    simp only [mem_filter, mem_range_succ_iff, mem_Ioc, Nat.pos_iff_ne_zero]
    tauto
  have he := Nat.card_multiples' n 2
  rw [Nat.succ_eq_add_one, heq] at he
  have h := (Ioc 0 n).card_filter_add_card_filter_not Odd
  simp only [Nat.not_odd_iff_even, even_iff_two_dvd, he, Nat.card_Ioc, Nat.sub_zero] at h
  omega

private theorem floor_odd_count {y : ℝ} (hy : 0 ≤ y) :
    ⌊(y + 1) / 2⌋₊ = (⌊y⌋₊ + 1) / 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_div_natCast, Nat.floor_add_one hy]

/-- The odd squarefree count at a real cutoff.
Math Workspace anchor: h-cc3e9acc76e2bd69 -/
noncomputable def oddSquarefreeCount (x : ℝ) : ℕ :=
  ((Ioc 0 ⌊x⌋₊).filter (fun n => Odd n ∧ Squarefree n)).card

/-- Only odd square divisors contribute, with the exact floor for the odd cofactor count.
Math Workspace anchor: h-cc3e9acc76e2bd69 -/
theorem oddSquarefreeCount_formula {x : ℝ} (hx : 0 ≤ x) :
    (oddSquarefreeCount x : ℤ) =
      ∑ d ∈ Ioc 0 ⌊Real.sqrt x⌋₊ with Odd d,
        μ d * (⌊(x / (d : ℝ) ^ 2 + 1) / 2⌋₊ : ℤ) := by
  rw [oddSquarefreeCount, squarefree_count_filtered ⌊x⌋₊ Odd, sqrt_floor_eq_floor_sqrt hx, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [Nat.odd_mul, Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)]
  by_cases ha : Odd a
  · simp only [ha, true_and, if_true, card_odd_Ioc]
    rw [floor_odd_count (by positivity), ← Nat.cast_pow, Nat.floor_div_natCast]
  · simp [ha]

/-- The reciprocal-square Möbius weights with even indices discarded.
Math Workspace anchor: h-cc3e9acc76e2bd69 -/
noncomputable def oddMoebiusSquareTerm (n : ℕ) : ℝ :=
  if Odd n then moebiusSquareTerm n else 0

private theorem oddMoebiusSquareTerm_norm_le (n : ℕ) :
    ‖oddMoebiusSquareTerm n‖ ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hn : Odd n
  · simpa only [oddMoebiusSquareTerm, if_pos hn] using moebiusSquareTerm_norm_le n
  · simp [oddMoebiusSquareTerm, hn]

private theorem moebiusSquareTerm_even (n : ℕ) :
    moebiusSquareTerm (2 * n) = -(oddMoebiusSquareTerm n) / 4 := by
  by_cases h : Odd n
  · have hc := Nat.coprime_two_left.mpr h
    rw [moebiusSquareTerm, isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime Nat.prime_two, oddMoebiusSquareTerm, if_pos h, moebiusSquareTerm]
    push_cast
    simp only [mul_pow, neg_mul, neg_div]
    ring
  · have hd : 2 ∣ n := (Nat.not_odd_iff_even.mp h).two_dvd
    have hbad : ¬Squarefree (2 * n) := fun hs =>
      Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two (mul_dvd_mul_left 2 hd)
    simp [moebiusSquareTerm, oddMoebiusSquareTerm, h, hbad]

/-- The odd part of the coefficient series is (8/\pi^2).
Math Workspace anchor: h-cc3e9acc76e2bd69 -/
theorem oddMoebiusSquareTerm_tsum :
    (∑' n, oddMoebiusSquareTerm n) = 8 / Real.pi ^ 2 := by
  have hS := hasSum_zeta_two.summable.of_norm_bounded moebiusSquareTerm_norm_le
  have hOdd := hasSum_zeta_two.summable.of_norm_bounded oddMoebiusSquareTerm_norm_le
  have hi₁ : Function.Injective (fun n : ℕ => 2 * n) := by
    intro a b h
    change 2 * a = 2 * b at h
    omega
  have hi₂ : Function.Injective (fun n : ℕ => 2 * n + 1) := by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega
  have h₁ := tsum_even_add_odd (hS.comp_injective hi₁) (hS.comp_injective hi₂)
  have h₂ := tsum_even_add_odd (hOdd.comp_injective hi₁) (hOdd.comp_injective hi₂)
  have hzero : (∑' n : ℕ, oddMoebiusSquareTerm (2 * n)) = 0 := by
    have hn (n : ℕ) : ¬ Odd (2 * n) := fun h => (by decide : ¬ Odd (2 : ℕ)) (Nat.odd_mul.mp h).1
    simp [oddMoebiusSquareTerm, hn]
  have hodd_part : (∑' n : ℕ, oddMoebiusSquareTerm (2 * n + 1)) =
      ∑' n : ℕ, moebiusSquareTerm (2 * n + 1) := by
    exact tsum_congr fun n => by simp [oddMoebiusSquareTerm, show Odd (2 * n + 1) from ⟨n, rfl⟩]
  have heven_part : (∑' n : ℕ, moebiusSquareTerm (2 * n)) = -(∑' n, oddMoebiusSquareTerm n) / 4 := by
    simp_rw [moebiusSquareTerm_even, tsum_div_const, tsum_neg]
  rw [hzero, zero_add, hodd_part] at h₂
  rw [heven_part, h₂, ← squarefreeDensity, squarefreeDensity_eq] at h₁
  linear_combination (4 / 3 : ℝ) * h₁

/-- Exercise 6.5 has the stated uniform discrepancy for positive odd squarefree integers.
Math Workspace anchor: h-cc3e9acc76e2bd69 -/
theorem oddSquarefreeCount_discrepancy {x : ℝ} (hx : 1 ≤ x) :
    |(oddSquarefreeCount x : ℝ) - (4 / Real.pi ^ 2) * x| ≤ (3 / 2) * Real.sqrt x := by
  let D := ⌊Real.sqrt x⌋₊
  let S := (Ioc 0 D).filter Odd
  let P := ∑ d ∈ S, moebiusSquareTerm d
  let C := ∑' d, oddMoebiusSquareTerm d
  have hx0 : 0 ≤ x := by linarith
  have hD : 0 < D := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hx)
  have hq := congrArg (fun n : ℤ => (n : ℝ)) (oddSquarefreeCount_formula hx0)
  push_cast at hq
  change (oddSquarefreeCount x : ℝ) =
    ∑ d ∈ S, (μ d : ℝ) * (⌊(x / (d : ℝ) ^ 2 + 1) / 2⌋₊ : ℝ) at hq
  have hp : (x / 2) * P = ∑ d ∈ S, (μ d : ℝ) * ((x / (d : ℝ) ^ 2) / 2) := by
    dsimp only [P]
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by simp only [moebiusSquareTerm]; ring
  have hr : |(oddSquarefreeCount x : ℝ) - (x / 2) * P| ≤ (D : ℝ) / 2 := by
    rw [hq, hp]
    refine (moebius_rounding_bound S (fun d => (⌊(x / (d : ℝ) ^ 2 + 1) / 2⌋₊ : ℝ))
      (fun d => (x / (d : ℝ) ^ 2) / 2) (B := 1 / 2) ?_).trans ?_
    · intro d _
      let t := x / (d : ℝ) ^ 2
      have hlo := Nat.floor_le (show 0 ≤ (t + 1) / 2 by positivity)
      have hup := Nat.lt_floor_add_one ((t + 1) / 2)
      change |(⌊(t + 1) / 2⌋₊ : ℝ) - t / 2| ≤ 1 / 2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hcard : S.card ≤ D := by
        simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card (filter_subset Odd (Ioc 0 D))
      have hcard' : (S.card : ℝ) ≤ D := by exact_mod_cast hcard
      calc
        _ ≤ (D : ℝ) * (1 / 2) :=
          mul_le_mul_of_nonneg_right hcard' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = _ := by ring
  have ht : |P - C| ≤ 1 / (D : ℝ) := by
    simpa only [P, C, S, oddMoebiusSquareTerm, ← sum_filter] using
      reciprocal_square_restricted_truncation oddMoebiusSquareTerm_norm_le
        (by simp [oddMoebiusSquareTerm]) hD
  have hC : C = 8 / Real.pi ^ 2 := oddMoebiusSquareTerm_tsum
  have hscale : (4 / Real.pi ^ 2) * x = x / 2 * C := by rw [hC]; ring
  rw [hscale]
  calc
    _ = |((oddSquarefreeCount x : ℝ) - (x / 2) * P) + (x / 2) * (P - C)| := by ring_nf
    _ ≤ |(oddSquarefreeCount x : ℝ) - (x / 2) * P| + |(x / 2) * (P - C)| := abs_add_le _ _
    _ ≤ (D : ℝ) / 2 + (x / 2) * (1 / D) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / 2)]
      exact add_le_add hr (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = ((D : ℝ) + x / D) / 2 := by ring
    _ ≤ _ := by linarith [sqrt_truncation_bound hx]

end MathLibrary.ClassicalNumberTheory
