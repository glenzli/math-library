import MathLibrary.Analysis.ParametricBorelSmoothJets
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponentially growing coefficients in the parametric Borel theorem

Each positive-order coefficient grows without bound on the parameter line,
even after a fixed positive scaling. Estimates on growing parameter intervals
still give a single smooth realization for all real parameters.
-/

namespace MathLibrary.Analysis

open Filter Set
open scoped Topology

/-- The derivative data (n! \exp(n^2 y)) of the exercise. -/
noncomputable def exponentialBorelJetCoefficient (n : ℕ) (y : ℝ) : ℝ :=
  (n.factorial : ℝ) * Real.exp ((n : ℝ) ^ 2 * y)

private theorem exponentialBorelJetCoefficient_pos (n : ℕ) (y : ℝ) :
    0 < exponentialBorelJetCoefficient n y :=
  mul_pos (by exact_mod_cast Nat.factorial_pos n) (Real.exp_pos _)

private theorem exponentialBorelJetCoefficient_contDiff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (exponentialBorelJetCoefficient n) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).exp

private theorem exponentialBorelJetCoefficient_hasDerivAt (n : ℕ) (y : ℝ) :
    HasDerivAt (exponentialBorelJetCoefficient n)
      ((n : ℝ) ^ 2 * (n.factorial : ℝ) * Real.exp ((n : ℝ) ^ 2 * y)) y := by
  have hArg : HasDerivAt (fun z : ℝ => (n : ℝ) ^ 2 * z) ((n : ℝ) ^ 2) y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul ((n : ℝ) ^ 2)
  convert hArg.exp.const_mul (n.factorial : ℝ) using 1
  ring

/-- Every positive multiplier preserves the unboundedness of a positive-order
coefficient. This includes the zero-order scale `ε ^ n / n.factorial`. -/
theorem exponentialBorelJetCoefficient_unbounded_scaled (n : ℕ) (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) :
    ¬ BddAbove (range fun y => c * exponentialBorelJetCoefficient n y) := by
  have hnPos : (0 : ℝ) < n := by exact_mod_cast hn
  have hArg : Tendsto (fun y : ℝ => (n : ℝ) ^ 2 * y) atTop atTop :=
    tendsto_id.const_mul_atTop (pow_pos hnPos 2)
  have hFactorial : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact not_bddAbove_of_tendsto_atTop
    (((Real.tendsto_exp_atTop.comp hArg).const_mul_atTop hFactorial).const_mul_atTop hc)

/-- At a fixed nonzero `x` inside the cutoff, the magnitude of the actual
summand is unbounded on the entire parameter line. -/
theorem exponentialBorelJetTerm_unbounded (n : ℕ) (hn : 0 < n)
    {ε x : ℝ} (hε : 0 < ε) (hx : x ≠ 0) (hxε : |x| < ε) :
    ¬ BddAbove (range fun y => |parametricBorelJetTerm (exponentialBorelJetCoefficient n) n ε (x, y)|) := by
  have hCutoff : smoothFlatCutoff (x / ε) ≠ 0 := by
    rw [ne_eq, smoothFlatCutoff_eq_zero_iff, not_le, abs_div, abs_of_pos hε, div_lt_one hε]
    exact hxε
  have hTerm : borelJetTerm 1 n ε x ≠ 0 := by
    rw [borelJetTerm]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero one_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))
      (pow_ne_zero _ hx)) hCutoff
  have hEq (y : ℝ) : |parametricBorelJetTerm (exponentialBorelJetCoefficient n) n ε (x, y)| =
      |borelJetTerm 1 n ε x| * exponentialBorelJetCoefficient n y := by
    rw [parametricBorelJetTerm, abs_mul, abs_of_pos (exponentialBorelJetCoefficient_pos n y), mul_comm]
  simpa only [hEq] using exponentialBorelJetCoefficient_unbounded_scaled n hn (abs_pos.mpr hTerm)

/-- First differentiate a summand in the realization coordinate, then in the
parameter coordinate. Both derivatives are the ordinary scalar derivatives. -/
noncomputable def exponentialBorelJetMixedTerm (n j k : ℕ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv k (fun y => iteratedDeriv j
    (fun x => parametricBorelJetTerm (exponentialBorelJetCoefficient n) n ε (x, y)) p.1) p.2

/-- One jointly smooth realization works on the whole parameter line. Its
cutoff radii bound the indicated mixed derivatives on `|y| ≤ n`, and the
resulting mixed series converge uniformly over each compact parameter set. -/
theorem exists_exponentialParametricBorelJet {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ s ∧ ∀ y, tsupport (fun x => F (x, y)) ⊆ K) ∧
      (∀ y n, iteratedDeriv n (fun x => F (x, y)) 0 = exponentialBorelJetCoefficient n y) ∧
      (∀ y n, HasDerivAt (fun z => iteratedDeriv n (fun x => F (x, z)) 0)
        ((n : ℝ) ^ 2 * (n.factorial : ℝ) * Real.exp ((n : ℝ) ^ 2 * y)) y) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧
        F = (fun p => ∑' n, parametricBorelJetTerm (exponentialBorelJetCoefficient n) n (ε n) p) ∧
        (∀ (n j : ℕ), j < n → ∀ k ≤ n, ∀ x y : ℝ, |y| ≤ n →
          |exponentialBorelJetMixedTerm n j k (ε n) (x, y)| ≤ (1 / 2 : ℝ) ^ n) ∧
        ∀ K : Set ℝ, IsCompact K → ∀ j k,
          TendstoUniformlyOn
            (fun m p => ∑ n ∈ Finset.range m, exponentialBorelJetMixedTerm n j k (ε n) p)
            (fun p => ∑' n, exponentialBorelJetMixedTerm n j k (ε n) p) atTop (univ ×ˢ K) := by
  obtain ⟨F, hF, hSupport, hJets, ε, hε, hSeries, _, hMixed, _, hTail⟩ :=
    exists_parametricBorelSmoothJet exponentialBorelJetCoefficient
      exponentialBorelJetCoefficient_contDiff hs
  refine ⟨F, hF, hSupport, hJets, ?_, ε, hε, hSeries, ?_, ?_⟩
  · intro y n
    have hEq : (fun z => iteratedDeriv n (fun x => F (x, z)) 0) = exponentialBorelJetCoefficient n :=
      funext fun z => hJets z n
    rw [hEq]
    exact exponentialBorelJetCoefficient_hasDerivAt n y
  · intro n j hj k hk x y hy
    have hyBall : y ∈ Metric.closedBall (0 : ℝ) (n : ℝ) := by
      simpa only [Metric.mem_closedBall, Real.dist_0_eq_abs] using hy
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      exponentialBorelJetMixedTerm] using hTail n j hj k hk x y hyBall
  · intro K hK j k
    obtain ⟨v, hv, hBound⟩ := hMixed K hK j k
    refine tendstoUniformlyOn_tsum_nat hv ?_
    intro n p hp
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, exponentialBorelJetMixedTerm] using
      hBound n p.1 p.2 hp.2

end MathLibrary.Analysis
