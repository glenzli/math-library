import MathLibrary.Analysis.WhitneyFiniteOrder.WhitneyPolynomialTaylor
import MathLibrary.Analysis.WhitneyFiniteOrder.FiniteWhitneyJetDefs
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace MathLibrary.Analysis.WhitneyFiniteOrder

open Set Polynomial
open scoped ENNReal

/-- The jet Taylor function is the actual derivative of its polynomial. -/
theorem iteratedDeriv_jetPolynomial_eq_jetTaylor {m j : ℕ} (hj : j ≤ m)
    (f : ℕ → ℝ → ℝ) (p x : ℝ) :
    iteratedDeriv j (jetPolynomial m f p).eval x = jetTaylor m j f p x := by
  rw [iteratedDeriv_polynomial_eval_recenter (jetPolynomial_natDegree_le m f p) hj p x, jetTaylor]
  apply Finset.sum_congr rfl
  intro k hk
  have hOrder := Finset.mem_range.mp hk
  rw [iteratedDeriv_jetPolynomial_center (by omega : j + k ≤ m)]

/-- The actual derivative of a difference of jet polynomials equals the
difference of the corresponding jet Taylor functions. -/
theorem iteratedDeriv_jetPolynomial_sub_eq_jetTaylor_sub {m j : ℕ} (hj : j ≤ m)
    (f : ℕ → ℝ → ℝ) (a b x : ℝ) :
    iteratedDeriv j (jetPolynomial m f b - jetPolynomial m f a).eval x =
      jetTaylor m j f b x - jetTaylor m j f a x := by
  have hEval : (jetPolynomial m f b - jetPolynomial m f a).eval =
      fun t : ℝ => (jetPolynomial m f b).eval t - (jetPolynomial m f a).eval t := by
    funext t
    simp only [Polynomial.eval_sub]
  have hSmooth (p : ℝ) : ContDiffAt ℝ j (jetPolynomial m f p).eval x :=
    (by simpa only [Polynomial.coe_aeval_eq_eval] using
      (jetPolynomial m f p).contDiff_aeval (𝕜 := ℝ) j : ContDiff ℝ j
        (jetPolynomial m f p).eval).contDiffAt
  rw [hEval, iteratedDeriv_fun_sub (hSmooth b) (hSmooth a),
    iteratedDeriv_jetPolynomial_eq_jetTaylor hj, iteratedDeriv_jetPolynomial_eq_jetTaylor hj]

/-- The exact recentering at the right endpoint used in (34.3).

Math Workspace anchor: h-a4d4d8909dbdfb87
-/
theorem iteratedDeriv_jetPolynomial_sub_recenter {m j : ℕ} (hj : j ≤ m)
    (f : ℕ → ℝ → ℝ) (a b x : ℝ) :
    iteratedDeriv j (jetPolynomial m f b - jetPolynomial m f a).eval x =
      ∑ k ∈ Finset.range (m + 1 - j),
        ((f (j + k) b - jetTaylor m (j + k) f a b) / (k.factorial : ℝ)) * (x - b) ^ k := by
  have hDegree : (jetPolynomial m f b - jetPolynomial m f a).natDegree ≤ m := by
    simpa only [max_self] using Polynomial.natDegree_sub_le_of_le
      (jetPolynomial_natDegree_le m f b) (jetPolynomial_natDegree_le m f a)
  rw [iteratedDeriv_polynomial_eval_recenter hDegree hj b x]
  apply Finset.sum_congr rfl
  intro k hk
  have hRange := Finset.mem_range.mp hk
  have hOrder : j + k ≤ m := by omega
  rw [iteratedDeriv_jetPolynomial_sub_eq_jetTaylor_sub hOrder, jetTaylor_self hOrder]

/-- A bound on the centered coefficients gives the Whitney difference
estimate with the uniform constant `m + 1`. -/
theorem abs_iteratedDeriv_jetPolynomial_sub_le_of_remainders {m j : ℕ} {f : ℕ → ℝ → ℝ}
    {a b x R w : ℝ} (hj : j ≤ m) (hR : 0 ≤ R) (hw : 0 ≤ w) (hx : |x - b| ≤ R)
    (hRemainder : ∀ k ≤ m, |f k b - jetTaylor m k f a b| ≤ w * R ^ (m - k)) :
    |iteratedDeriv j (jetPolynomial m f b - jetPolynomial m f a).eval x| ≤
      ((m : ℝ) + 1) * w * R ^ (m - j) := by
  rw [iteratedDeriv_jetPolynomial_sub_recenter hj]
  let term (k : ℕ) := ((f (j + k) b - jetTaylor m (j + k) f a b) / (k.factorial : ℝ)) *
    (x - b) ^ k
  change |∑ k ∈ Finset.range (m + 1 - j), term k| ≤ _
  have hTerm (k : ℕ) (hk : k ∈ Finset.range (m + 1 - j)) :
      |term k| ≤ w * R ^ (m - j) := by
    have hRange := Finset.mem_range.mp hk
    have hOrder : j + k ≤ m := by omega
    have hExponent : m - (j + k) + k = m - j := by omega
    have hFactorial : (1 : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos k)
    change |((f (j + k) b - jetTaylor m (j + k) f a b) / (k.factorial : ℝ)) * (x - b) ^ k| ≤ _
    rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (show 0 ≤ (k.factorial : ℝ) from Nat.cast_nonneg _)]
    calc
      _ ≤ |f (j + k) b - jetTaylor m (j + k) f a b| * |x - b| ^ k :=
        mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hFactorial)
          (pow_nonneg (abs_nonneg _) _)
      _ ≤ (w * R ^ (m - (j + k))) * R ^ k :=
        mul_le_mul (hRemainder _ hOrder) (pow_le_pow_left₀ (abs_nonneg _) hx _)
          (pow_nonneg (abs_nonneg _) _) (mul_nonneg hw (pow_nonneg hR _))
      _ = _ := by rw [mul_assoc, ← pow_add, hExponent]
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1 - j), |term k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (m + 1 - j), w * R ^ (m - j) := Finset.sum_le_sum hTerm
    _ = ((m + 1 - j : ℕ) : ℝ) * (w * R ^ (m - j)) := by simp
    _ ≤ ((m : ℝ) + 1) * (w * R ^ (m - j)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m + 1) j)
        (mul_nonneg hw (pow_nonneg hR _))
    _ = _ := by rw [mul_assoc]

/-- The real-valued modulus estimate for distinct jet centers whenever
the modulus is finite at the radius in question. -/
theorem abs_iteratedDeriv_jetPolynomial_sub_le_modulus {m j : ℕ} {E : Set ℝ}
    {f : ℕ → ℝ → ℝ} {a b x R : ℝ} (ha : a ∈ E) (hb : b ∈ E) (hj : j ≤ m)
    (hDistance : 0 < |b - a|) (hRadius : |b - a| ≤ R) (hx : |x - b| ≤ R)
    (hFinite : jetRemainderModulus m E f R ≠ ⊤) :
    |iteratedDeriv j (jetPolynomial m f b - jetPolynomial m f a).eval x| ≤
      ((m : ℝ) + 1) * (jetRemainderModulus m E f R).toReal * R ^ (m - j) := by
  refine abs_iteratedDeriv_jetPolynomial_sub_le_of_remainders hj
    ((abs_nonneg _).trans hRadius) ENNReal.toReal_nonneg hx ?_
  intro k hk
  have hRatio := (ENNReal.ofReal_le_iff_le_toReal hFinite).mp
    (ofReal_jetRemainderRatio_le_modulus ha hb hk hDistance hRadius)
  rw [jetRemainderRatio] at hRatio
  calc
    _ ≤ (jetRemainderModulus m E f R).toReal * |b - a| ^ (m - k) :=
      (div_le_iff₀ (pow_pos hDistance _)).mp hRatio
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hRadius _)
      ENNReal.toReal_nonneg

/-- The comparison remains valid with an extended-real modulus, including
an unbounded remainder set. -/
theorem ofReal_abs_iteratedDeriv_jetPolynomial_sub_le_modulus {m j : ℕ} {E : Set ℝ}
    {f : ℕ → ℝ → ℝ} {a b x R : ℝ} (ha : a ∈ E) (hb : b ∈ E) (hj : j ≤ m)
    (hDistance : 0 < |b - a|) (hRadius : |b - a| ≤ R) (hx : |x - b| ≤ R) :
    ENNReal.ofReal |iteratedDeriv j (jetPolynomial m f b - jetPolynomial m f a).eval x| ≤
      ENNReal.ofReal (((m : ℝ) + 1) * R ^ (m - j)) * jetRemainderModulus m E f R := by
  let M := jetRemainderModulus m E f R
  have hr : 0 < R := hDistance.trans_le hRadius
  have hFactor : 0 < ((m : ℝ) + 1) * R ^ (m - j) := by positivity
  change _ ≤ ENNReal.ofReal (((m : ℝ) + 1) * R ^ (m - j)) * M
  by_cases hTop : M = ⊤
  · rw [hTop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hFactor)]
    exact le_top
  · calc
      _ ≤ ENNReal.ofReal (((m : ℝ) + 1) * M.toReal * R ^ (m - j)) :=
        ENNReal.ofReal_le_ofReal
          (abs_iteratedDeriv_jetPolynomial_sub_le_modulus ha hb hj hDistance hRadius hx hTop)
      _ = ENNReal.ofReal ((((m : ℝ) + 1) * R ^ (m - j)) * M.toReal) := by
        congr 1
        ring
      _ = _ := by rw [ENNReal.ofReal_mul hFactor.le, ENNReal.ofReal_toReal hTop]

private theorem gap_radius_bounds {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    0 < |b - a| ∧ |b - a| ≤ b - a ∧ |x - b| ≤ b - a := by
  rw [abs_of_pos (sub_pos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hx.2)]
  exact ⟨sub_pos.mpr hab, le_rfl, by linarith only [hx.1]⟩

/-- The adjacent-gap comparison (34.3) with a finite modulus.

Math Workspace anchor: h-a4d4d8909dbdfb87
-/
theorem abs_iteratedDeriv_jetPolynomial_gap_le_modulus {m j : ℕ} {E : Set ℝ}
    {f : ℕ → ℝ → ℝ} {a b x : ℝ} (ha : a ∈ E) (hb : b ∈ E) (hj : j ≤ m)
    (hab : a < b) (hx : x ∈ Icc a b) (hFinite : jetRemainderModulus m E f (b - a) ≠ ⊤) :
    |iteratedDeriv j (jetPolynomial m f b - jetPolynomial m f a).eval x| ≤
      ((m : ℝ) + 1) * (jetRemainderModulus m E f (b - a)).toReal * (b - a) ^ (m - j) := by
  obtain ⟨hDistance, hRadius, hPoint⟩ := gap_radius_bounds hab hx
  exact abs_iteratedDeriv_jetPolynomial_sub_le_modulus ha hb hj hDistance hRadius hPoint hFinite

/-- The adjacent-gap comparison (34.3) also holds for an extended-real modulus. -/
theorem ofReal_abs_iteratedDeriv_jetPolynomial_gap_le_modulus {m j : ℕ} {E : Set ℝ}
    {f : ℕ → ℝ → ℝ} {a b x : ℝ} (ha : a ∈ E) (hb : b ∈ E) (hj : j ≤ m)
    (hab : a < b) (hx : x ∈ Icc a b) :
    ENNReal.ofReal |iteratedDeriv j (jetPolynomial m f b - jetPolynomial m f a).eval x| ≤
      ENNReal.ofReal (((m : ℝ) + 1) * (b - a) ^ (m - j)) * jetRemainderModulus m E f (b - a) := by
  obtain ⟨hDistance, hRadius, hPoint⟩ := gap_radius_bounds hab hx
  exact ofReal_abs_iteratedDeriv_jetPolynomial_sub_le_modulus ha hb hj hDistance hRadius hPoint

end MathLibrary.Analysis.WhitneyFiniteOrder
