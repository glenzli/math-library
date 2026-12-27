import MathLibrary.SpecialFunctions.InfiniteQBinomial
import MathLibrary.SpecialFunctions.QGammaMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace MathLibrary.SpecialFunctions
open Filter Finset
open scoped BigOperators Topology

/-- The real q-Pochhammer product (q^x;q)_∞ on the positive real ray. -/
noncomputable def qGammaProduct (q x : ℝ) : ℝ :=
  ∏' n : ℕ, (1-q^(x+(n:ℝ)))

private theorem factor_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (n : ℕ) :
    0 < 1-q^(x+(n:ℝ)) := sub_pos.mpr (Real.rpow_lt_one hq.le hq1 (by positivity))

private theorem log_summable {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => Real.log (1-q^(x+(n:ℝ)))) := by
  have hs : Summable (fun n : ℕ => -(q^(x+(n:ℝ)))) := by
    simpa only [Real.rpow_add hq, Real.rpow_natCast, ← neg_mul] using
      (summable_geometric_of_lt_one hq.le hq1).mul_left (-q^x)
  simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs

private theorem product_exp {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qGammaProduct q x = Real.exp (∑' n : ℕ, Real.log (1-q^(x+(n:ℝ)))) :=
  (Real.rexp_tsum_eq_tprod (factor_pos hq hq1 hx) (log_summable hq hq1)).symm

/-- Math Workspace anchor: h-ed251461d8e901ff. Strict positivity of the real q-product. -/
theorem q_gamma_product_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < qGammaProduct q x := by
  rw [product_exp hq hq1 hx]
  exact Real.exp_pos _

/-- Math Workspace anchor: h-ed251461d8e901ff. Actual convergence of the real q-product. -/
theorem q_gamma_product_multipliable {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Multipliable (fun n : ℕ => 1-q^(x+(n:ℝ))) := by
  have hs : Summable (fun n : ℕ => ‖-(q^(x+(n:ℝ)))‖) := by
    refine (summable_geometric_of_lt_one hq.le hq1).mul_left (q^x) |>.congr ?_
    intro n
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq (x+(n:ℝ))),
      Real.rpow_add hq, Real.rpow_natCast]
  simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hs

/-- Math Workspace anchor: h-ed251461d8e901ff. The positive q-product splits off its first factor. -/
theorem q_gamma_product_shift {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qGammaProduct q x = (1-q^x)*qGammaProduct q (x+1) := by
  rw [product_exp hq hq1 hx, product_exp hq hq1 (by positivity : 0 < x+1),
    (log_summable (x:=x) hq hq1).tsum_eq_zero_add, Real.exp_add]
  have h0 : 0 < 1-q^x := sub_pos.mpr (Real.rpow_lt_one hq.le hq1 hx)
  simp only [Nat.cast_zero, add_zero, Real.exp_log h0]
  congr 1
  apply congrArg Real.exp
  exact tsum_congr (fun n => by simp only [Nat.cast_succ, add_comm, add_left_comm])

private theorem product_split {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (k : ℕ) :
    qGammaProduct q x = q_pochhammer (q^x) q k * qGammaProduct q (x+(k:ℝ)) := by
  induction k with
  | zero => simp [q_pochhammer]
  | succ k ih =>
    rw [ih, q_gamma_product_shift hq hq1 (by positivity : 0 < x+(k:ℝ))]
    simp only [q_pochhammer, prod_range_succ, Nat.cast_succ, Real.rpow_add hq x (k:ℝ), Real.rpow_natCast]
    rw [show x + ((k:ℝ)+1) = x+(k:ℝ)+1 by ring]
    ring

/-- The actual positive-real q-Gamma function of the textbook. -/
noncomputable def qGammaReal (q x : ℝ) : ℝ :=
  (1-q)^(1-x) * (qGammaProduct q 1 / qGammaProduct q x)

/-- Math Workspace anchor: h-ed251461d8e901ff. The real q-Gamma function is positive on x>0. -/
theorem q_gamma_real_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < qGammaReal q x :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _)
    (div_pos (q_gamma_product_pos hq hq1 zero_lt_one) (q_gamma_product_pos hq hq1 hx))

/-- Math Workspace anchor: h-fb064056ec323340. Normalization of the actual q-Gamma. -/
theorem q_gamma_real_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    qGammaReal q 1 = 1 := by
  simp [qGammaReal, (q_gamma_product_pos hq hq1 zero_lt_one).ne']

/-- Math Workspace anchor: h-fb064056ec323340. The q-Gamma recurrence for positive real arguments. -/
theorem q_gamma_real_step {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qGammaReal q (x+1) = q_bracket q x * qGammaReal q x := by
  have h1 := (q_gamma_product_pos hq hq1 hx).ne'
  have h2 := (q_gamma_product_pos hq hq1 (by positivity : 0<x+1)).ne'
  have hs : (1-q^x) ≠ 0 := (sub_pos.mpr (Real.rpow_lt_one hq.le hq1 hx)).ne'
  have hb : 1-q ≠ 0 := (sub_pos.mpr hq1).ne'
  unfold qGammaReal q_bracket
  rw [show 1-(x+1) = (1-x)-1 by ring, Real.rpow_sub (sub_pos.mpr hq1), Real.rpow_one,
    q_gamma_product_shift hq hq1 hx]
  field_simp

/-- Math Workspace anchor: h-fb064056ec323340. At positive integers the q-Gamma function is the q-factorial. -/
theorem q_gamma_real_integer {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qGammaReal q (1+(n:ℝ)) = ∏ j ∈ range n, q_bracket q ((j:ℝ)+1) := by
  induction n with
  | zero => simp [q_gamma_real_one hq hq1]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, q_gamma_real_step hq hq1 (by positivity : 0<1+(n:ℝ)),
      ih, prod_range_succ, add_comm (1:ℝ) (n:ℝ), mul_comm]

private theorem product_ofReal {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ((qGammaProduct q x : ℝ):ℂ) = ∏' n : ℕ, (1-(q^x:ℝ)*(q:ℂ)^n) := by
  have h := (q_gamma_product_multipliable (x:=x) hq hq1).map_tprod Complex.ofRealHom.toMonoidHom
    Complex.continuous_ofReal
  change ((qGammaProduct q x : ℝ):ℂ) = _ at *
  rw [h]
  apply tprod_congr
  intro n
  change (((1-q^(x+(n:ℝ))):ℝ):ℂ) = _
  rw [Real.rpow_add hq, Real.rpow_natCast, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]

private theorem qpoch_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (n : ℕ) :
    0 < q_pochhammer (q^x) q n := by
  apply Finset.prod_pos
  intro j _
  simpa only [Real.rpow_add hq, Real.rpow_natCast] using factor_pos hq hq1 hx j

private theorem factorial_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < q_factorial q n := by
  rw [q_factorial_eq_pochhammer]
  simpa only [Real.rpow_one] using qpoch_pos hq hq1 zero_lt_one n

/-- Jackson Beta's summand without its outer factor (1-q); t=q^k. -/
noncomputable def jacksonQBetaTerm (q x y : ℝ) (k : ℕ) : ℝ :=
  q^k * (q^k)^(x-1) * (qGammaProduct q (1+(k:ℝ)) / qGammaProduct q (y+(k:ℝ)))

/-- The textbook's Jackson q-Beta sum on the unit interval. -/
noncomputable def jacksonQBeta (q x y : ℝ) : ℝ :=
  (1-q) * ∑' k : ℕ, jacksonQBetaTerm q x y k

private theorem grid_power {q : ℝ} (hq : 0 < q) (x : ℝ) (k : ℕ) :
    q^k * (q^k)^(x-1) = (q^x)^k := by
  rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq.le, ← Real.rpow_add hq,
    ← Real.rpow_natCast (q^x) k, ← Real.rpow_mul hq.le]
  congr 1
  ring

private theorem jackson_term_expansion {q x y : ℝ} (hq : 0 < q) (hq1 : q < 1) (hy : 0 < y) (k : ℕ) :
    jacksonQBetaTerm q x y k = (qGammaProduct q 1 / qGammaProduct q y) *
      ((q_pochhammer (q^y) q k / q_factorial q k) * (q^x)^k) := by
  have hP1 := product_split hq hq1 zero_lt_one k
  have hPy := product_split hq hq1 hy k
  rw [Real.rpow_one, ← q_factorial_eq_pochhammer] at hP1
  unfold jacksonQBetaTerm
  rw [grid_power hq, hP1, hPy]
  have hF := (factorial_pos hq hq1 k).ne'
  have hY := (qpoch_pos hq hq1 hy k).ne'
  have hp := (q_gamma_product_pos hq hq1 (by positivity : 0<y+(k:ℝ))).ne'
  field_simp

private theorem real_terms_summable {q x y : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Summable (fun k : ℕ => (q_pochhammer (q^y) q k / q_factorial q k) * (q^x)^k) := by
  apply Complex.summable_ofReal.mp
  have hz : ‖((q^x:ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq x)]
    exact Real.rpow_lt_one hq.le hq1 hx
  have hs := infinite_q_binomial_summable_norm hq hq1 ((q^y:ℝ):ℂ) ((q^x:ℝ):ℂ) hz
  have hs' : Summable (fun k : ℕ => infiniteQBinomialCoefficient q ((q^y:ℝ):ℂ) k * (((q^x:ℝ):ℂ)^k)) := hs.of_norm
  convert hs' using 1
  ext k
  simp only [infiniteQBinomialCoefficient, q_pochhammer, q_factorial, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

private theorem real_series_formula {q x y : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    (∑' k : ℕ, (q_pochhammer (q^y) q k / q_factorial q k) * (q^x)^k) =
      qGammaProduct q (x+y) / qGammaProduct q x := by
  apply Complex.ofReal_inj.mp
  have hz : ‖((q^x:ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq x)]
    exact Real.rpow_lt_one hq.le hq1 hx
  rw [Complex.ofReal_tsum, Complex.ofReal_div, product_ofReal hq hq1, product_ofReal hq hq1]
  have hs := infinite_q_binomial_product hq hq1 ((q^y:ℝ):ℂ) ((q^x:ℝ):ℂ) hz
  rw [Real.rpow_add hq, Complex.ofReal_mul, mul_comm (((q^x:ℝ):ℂ))]
  rw [hs]
  apply tsum_congr
  intro k
  simp only [q_pochhammer, q_factorial, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]

/-- Math Workspace anchor: h-4adb6cb4aa27a3eb. The Jackson q-Beta series is finite and nonnegative termwise. -/
theorem jackson_q_beta_summable_nonneg {q x y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) (hy : 0 < y) :
    Summable (jacksonQBetaTerm q x y) ∧ ∀ k, 0 ≤ jacksonQBetaTerm q x y k := by
  refine ⟨?_, ?_⟩
  · have hs := (real_terms_summable (y:=y) hq hq1 hx).mul_left
      (qGammaProduct q 1 / qGammaProduct q y)
    exact hs.congr (fun k => (jackson_term_expansion (x:=x) hq hq1 hy k).symm)
  · intro k
    unfold jacksonQBetaTerm
    exact (mul_pos (mul_pos (pow_pos hq k) (Real.rpow_pos_of_pos (pow_pos hq k) _))
      (div_pos (q_gamma_product_pos hq hq1 (by positivity : 0<1+(k:ℝ)))
        (q_gamma_product_pos hq hq1 (by positivity : 0<y+(k:ℝ))))).le

/-- Math Workspace anchor: h-4adb6cb4aa27a3eb. Exact Jackson q-Beta formula for positive real arguments. -/
theorem jackson_q_beta_eq_gamma {q x y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) (hy : 0 < y) :
    jacksonQBeta q x y = qGammaReal q x * qGammaReal q y / qGammaReal q (x+y) := by
  have hxy : 0<x+y := by positivity
  have hb : 0<1-q := sub_pos.mpr hq1
  have hp1 := (q_gamma_product_pos hq hq1 zero_lt_one).ne'
  have hpx := (q_gamma_product_pos hq hq1 hx).ne'
  have hpy := (q_gamma_product_pos hq hq1 hy).ne'
  have hpxy := (q_gamma_product_pos hq hq1 hxy).ne'
  unfold jacksonQBeta
  rw [tsum_congr (jackson_term_expansion (x:=x) hq hq1 hy), tsum_mul_left,
    real_series_formula hq hq1 hx]
  unfold qGammaReal
  have hbpow : (1-q)^(1-(x+y)) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hpow : (1-q)^(1-x) * (1-q)^(1-y) = (1-q)*(1-q)^(1-(x+y)) := by
    calc
      _ = (1-q)^((1-x)+(1-y)) := (Real.rpow_add hb _ _).symm
      _ = (1-q)^(1+(1-(x+y))) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hb, Real.rpow_one]
  calc
    _ = (1-q)*(qGammaProduct q 1/qGammaProduct q y)*(qGammaProduct q (x+y)/qGammaProduct q x) := by ring
    _ = ((1-q)*(1-q)^(1-(x+y)))*(qGammaProduct q 1/qGammaProduct q x)*
          (qGammaProduct q 1/qGammaProduct q y) /
          ((1-q)^(1-(x+y))*(qGammaProduct q 1/qGammaProduct q (x+y))) := by
        field_simp
    _ = _ := by rw [← hpow]; ring

/-- Math Workspace anchor: h-4adb6cb4aa27a3eb. Symmetry at positive real arguments. -/
theorem jackson_q_beta_symm {q x y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) (hy : 0 < y) : jacksonQBeta q x y = jacksonQBeta q y x := by
  rw [jackson_q_beta_eq_gamma hq hq1 hx hy, jackson_q_beta_eq_gamma hq hq1 hy hx,
    add_comm x y, mul_comm]

end MathLibrary.SpecialFunctions
