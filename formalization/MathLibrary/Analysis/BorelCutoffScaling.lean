import MathLibrary.Analysis.BorelSmoothJets

/-!
# Supremum norms under cutoff scaling

The unscaled cutoff monomial and its derivative have finite supremum norms.
A positive change of scale multiplies those two norms by the stated powers.
-/

namespace MathLibrary.Analysis

open Set

private theorem sSup_abs_at_dilation {f g : ℝ → ℝ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hScale : ∀ x, f x = c * g (x / ε)) (hMax : ∃ x₀, ∀ x, |g x| ≤ |g x₀|) :
    sSup (range fun x => |f x|) = c * sSup (range fun x => |g x|) := by
  obtain ⟨x₀, hMax⟩ := hMax
  have hg : IsGreatest (range fun x => |g x|) |g x₀| :=
    ⟨mem_range_self x₀, by rintro _ ⟨x, rfl⟩; exact hMax x⟩
  have hf : IsGreatest (range fun x => |f x|) (c * |g x₀|) := by
    refine ⟨⟨x₀ * ε, ?_⟩, ?_⟩
    · change |f (x₀ * ε)| = c * |g x₀|
      rw [hScale, mul_div_cancel_right₀ _ hε.ne', abs_mul, abs_of_nonneg hc]
    · rintro _ ⟨x, rfl⟩
      change |f x| ≤ c * |g x₀|
      rw [hScale, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hMax (x / ε)) hc
  rw [hf.csSup_eq, hg.csSup_eq]

private theorem cutoff_monomial_max (n j : ℕ) :
    ∃ t₀, ∀ t, |iteratedDeriv j (fun x : ℝ => x ^ n * smoothFlatCutoff x) t| ≤
        |iteratedDeriv j (fun x : ℝ => x ^ n * smoothFlatCutoff x) t₀| := by
  let g : ℝ → ℝ := fun x => x ^ n * smoothFlatCutoff x
  have hG : ContDiff ℝ (⊤ : ℕ∞) g := (contDiff_id.pow n).mul smoothFlatCutoff_contDiff
  have hSupport : HasCompactSupport g := by
    have hI : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
    refine hI.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (t := Icc (-1 : ℝ) 1) ?_ isClosed_Icc
    intro x hx
    by_contra hout
    have h : 1 ≤ |x| := (lt_of_not_ge fun hx' => hout (abs_le.mp hx')).le
    exact (Function.mem_support.mp hx) (by simp [g, (smoothFlatCutoff_eq_zero_iff x).mpr h])
  have hOrder : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have hContinuous : Continuous (fun x => ‖iteratedFDeriv ℝ j g x‖) :=
    (hG.continuous_iteratedFDeriv hOrder).norm
  obtain ⟨x₀, hx₀⟩ := hContinuous.exists_forall_ge_of_hasCompactSupport ((hSupport.iteratedFDeriv j).norm)
  exact ⟨x₀, fun t => by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hx₀ t⟩

/-- The two exact supremum norm identities in Exercise 22.1. -/
theorem cutoff_monomial_sSup_abs {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let g := fun t : ℝ => t ^ n * smoothFlatCutoff t
    let G := fun x : ℝ => x ^ n * smoothFlatCutoff (x / ε)
    sSup (range fun x => |G x|) = ε ^ n * sSup (range fun t => |g t|) ∧
      sSup (range fun x => |deriv G x|) = ε ^ (n - 1) * sSup (range fun t => |deriv g t|) := by
  intro g G
  have hFac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hTerm : borelJetTerm (n.factorial : ℝ) n ε = G := by
    funext x
    simp [borelJetTerm, G, hFac]
  have hScale0 (x : ℝ) : G x = ε ^ n * g (x / ε) := by
    have h := iteratedDeriv_borelJetTerm_of_le (n.factorial : ℝ) (Nat.zero_le n) (x := x) hε
    simpa only [hTerm, iteratedDeriv_zero, Nat.sub_zero, div_self hFac, one_mul, g] using h
  have hScale1 (x : ℝ) : deriv G x = ε ^ (n - 1) * deriv g (x / ε) := by
    have h := iteratedDeriv_borelJetTerm_of_le (n.factorial : ℝ) hn (x := x) hε
    simpa only [hTerm, iteratedDeriv_one, div_self hFac, one_mul, g] using h
  refine ⟨sSup_abs_at_dilation hε (by positivity) hScale0 ?_,
    sSup_abs_at_dilation hε (by positivity) hScale1 ?_⟩
  · simpa only [iteratedDeriv_zero, g] using cutoff_monomial_max n 0
  · simpa only [iteratedDeriv_one, g] using cutoff_monomial_max n 1

/-- The first derivative at zero stays equal to one as the support shrinks. -/
theorem deriv_degree_one_cutoff_at_zero {ε : ℝ} (hε : 0 < ε) :
    deriv (fun x : ℝ => x * smoothFlatCutoff (x / ε)) 0 = 1 := by
  have hTerm : borelJetTerm 1 1 ε = fun x : ℝ => x * smoothFlatCutoff (x / ε) := by
    funext x
    norm_num [borelJetTerm]
  simpa only [hTerm, iteratedDeriv_one, if_pos rfl] using iteratedDeriv_borelJetTerm_zero 1 1 1 hε

/-- The degree-one derivative norm is at least one at every positive scale. -/
theorem one_le_sSup_abs_deriv_degree_one_cutoff {ε : ℝ} (hε : 0 < ε) :
    1 ≤ sSup (range fun x => |deriv (fun t : ℝ => t * smoothFlatCutoff (t / ε)) x|) := by
  let g : ℝ → ℝ := fun t => t * smoothFlatCutoff t
  have hScale := (cutoff_monomial_sSup_abs (n := 1) le_rfl hε).2
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at hScale
  rw [hScale]
  obtain ⟨x₀, hx₀⟩ := cutoff_monomial_max 1 1
  have hTop : BddAbove (range fun x => |deriv g x|) := by
    refine ⟨|deriv g x₀|, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [iteratedDeriv_one, pow_one, g] using hx₀ x
  have hAtZero : deriv g 0 = 1 := by
    simpa only [div_one, g] using deriv_degree_one_cutoff_at_zero (ε := 1) zero_lt_one
  have h := le_csSup hTop (mem_range_self (f := fun x => |deriv g x|) 0)
  simpa only [hAtZero, abs_one, g] using h

end MathLibrary.Analysis
