import MathLibrary.ComplexAnalysis.Chapter5Zeros

/-! # Sums, products, and compact subsets of the zero set -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped ENat Topology

/-- Math Workspace anchor: h-e3c20a8adbbba033 -/
theorem HasZeroOrderOn.mul_on {f g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m n : ℕ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hm : HasZeroOrderOn f U a m) (hn : HasZeroOrderOn g U a n) :
    HasZeroOrderOn (f * g) U a (m + n) := by
  have ⟨hm₁, hm₂⟩ := (hasZeroOrderOn_iff_analyticOrderAt hU ha hf).mp hm
  have ⟨hn₁, hn₂⟩ := (hasZeroOrderOn_iff_analyticOrderAt hU ha hg).mp hn
  refine (hasZeroOrderOn_iff_analyticOrderAt hU ha (hf.mul hg)).mpr ⟨by omega, ?_⟩
  rw [analyticOrderAt_mul (hf.analyticAt (hU.mem_nhds ha)) (hg.analyticAt (hU.mem_nhds ha)), hm₂, hn₂]
  norm_cast

/-- Math Workspace anchor: h-e3c20a8adbbba033 -/
theorem HasZeroOrderOn.add_on_of_ne {f g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m n : ℕ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hm : HasZeroOrderOn f U a m) (hn : HasZeroOrderOn g U a n) (hne : m ≠ n) :
    HasZeroOrderOn (f + g) U a (min m n) := by
  have ⟨hm₁, hm₂⟩ := (hasZeroOrderOn_iff_analyticOrderAt hU ha hf).mp hm
  have ⟨hn₁, hn₂⟩ := (hasZeroOrderOn_iff_analyticOrderAt hU ha hg).mp hn
  refine (hasZeroOrderOn_iff_analyticOrderAt hU ha (hf.add hg)).mpr ⟨lt_min hm₁ hn₁, ?_⟩
  have ho : analyticOrderAt f a ≠ analyticOrderAt g a := by rwa [hm₂, hn₂, ne_eq, ENat.coe_inj]
  rw [analyticOrderAt_add_of_ne ho, hm₂, hn₂]
  exact (Monotone.map_min (f := fun k : ℕ => (k : ℕ∞)) (fun _ _ h => ENat.coe_le_coe.mpr h)).symm

private theorem centeredTaylorCoefficient_add {f g : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) (k : ℕ) :
    centeredTaylorCoefficient (f + g) a k = centeredTaylorCoefficient f a k + centeredTaylorCoefficient g a k := by
  simp only [centeredTaylorCoefficient, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

/-- Math Workspace anchor: h-e3c20a8adbbba033 -/
theorem HasZeroOrderOn.add_on_same_iff {f g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m : ℕ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hm : HasZeroOrderOn f U a m) (hn : HasZeroOrderOn g U a m) :
    HasZeroOrderOn (f + g) U a m ↔ centeredTaylorCoefficient f a m + centeredTaylorCoefficient g a m ≠ 0 := by
  have hm' := (hasZeroOrderOn_iff_firstTaylorCoefficient hU ha hf).mp hm
  have hn' := (hasZeroOrderOn_iff_firstTaylorCoefficient hU ha hg).mp hn
  have hadd := centeredTaylorCoefficient_add (hf.analyticAt (hU.mem_nhds ha)) (hg.analyticAt (hU.mem_nhds ha))
  rw [hasZeroOrderOn_iff_firstTaylorCoefficient hU ha (hf.add hg), hadd m]
  exact ⟨fun h => h.2.1, fun hc => ⟨hm'.1, hc, fun k hk => by rw [hadd k, hm'.2.2 k hk, hn'.2.2 k hk, add_zero]⟩⟩

/-- Math Workspace anchor: h-e3c20a8adbbba033 -/
theorem HasZeroOrderOn.add_on_cancel {f g : ℂ → ℂ} {U : Set ℂ} {a : ℂ} {m : ℕ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hm : HasZeroOrderOn f U a m) (hn : HasZeroOrderOn g U a m)
    (hc : centeredTaylorCoefficient f a m + centeredTaylorCoefficient g a m = 0) :
    (∃ r : ℝ, 0 < r ∧ ball a r ⊆ U ∧ EqOn (f + g) 0 (ball a r)) ∨
      ∃ k > m, HasZeroOrderOn (f + g) U a k := by
  have hm' := (hasZeroOrderOn_iff_firstTaylorCoefficient hU ha hf).mp hm
  have hn' := (hasZeroOrderOn_iff_firstTaylorCoefficient hU ha hg).mp hn
  have hadd := centeredTaylorCoefficient_add (hf.analyticAt (hU.mem_nhds ha)) (hg.analyticAt (hU.mem_nhds ha))
  have hsum := (hf.add hg).analyticAt (hU.mem_nhds ha)
  have horder : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (f + g) a := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsum).mpr fun k hk => ?_
    have hk' : centeredTaylorCoefficient (f + g) a k = 0 := by
      rw [hadd k]
      rcases lt_or_eq_of_le (Nat.lt_add_one_iff.mp hk) with h | rfl
      · rw [hm'.2.2 k h, hn'.2.2 k h, add_zero]
      · exact hc
    simpa [centeredTaylorCoefficient, div_eq_zero_iff, Nat.factorial_ne_zero] using hk'
  by_cases ht : analyticOrderAt (f + g) a = ⊤
  · have hz := analyticOrderAt_eq_top.mp ht
    have hu : ∀ᶠ z in 𝓝 a, z ∈ U := hU.mem_nhds ha
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hu.and hz)
    exact Or.inl ⟨r, hr, fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩
  · let k := analyticOrderNatAt (f + g) a
    have hk : (k : ℕ∞) = analyticOrderAt (f + g) a := Nat.cast_analyticOrderNatAt ht
    have hmk : m < k := Nat.lt_of_succ_le (ENat.coe_le_coe.mp (hk ▸ horder : _))
    exact Or.inr ⟨k, hmk, (hasZeroOrderOn_iff_analyticOrderAt hU ha (hf.add hg)).mpr
      ⟨hm'.1.trans hmk, hk.symm⟩⟩

/-- Math Workspace anchor: h-e3c20a8adbbba033
The examples in the answer use the same positive order, followed by either an increase of
one or complete cancellation. -/
theorem sameOrder_add_examples {m : ℕ} (hm : 0 < m) :
    HasZeroOrderOn (fun z : ℂ => z ^ m) univ 0 m ∧
      HasZeroOrderOn (fun z : ℂ => -z ^ m + z ^ (m + 1)) univ 0 m ∧
      HasZeroOrderOn (fun z : ℂ => z ^ m + (-z ^ m + z ^ (m + 1))) univ 0 (m + 1) ∧
      HasZeroOrderOn (fun z : ℂ => -z ^ m) univ 0 m ∧ (∀ z : ℂ, z ^ m + (-z ^ m) = 0) := by
  have hp {k : ℕ} (hk : 0 < k) : HasZeroOrderOn (fun z : ℂ => z ^ k) univ 0 k := by
    exact ⟨hk, 1, zero_lt_one, subset_univ _, fun _ => 1, differentiableOn_const 1,
      fun z _ => by simp, one_ne_zero⟩
  have hneg : HasZeroOrderOn (fun z : ℂ => -z ^ m) univ 0 m := by
    exact ⟨hm, 1, zero_lt_one, subset_univ _, fun _ => -1, differentiableOn_const (-1),
      fun z _ => by simp, neg_ne_zero.mpr one_ne_zero⟩
  have hshift : HasZeroOrderOn (fun z : ℂ => -z ^ m + z ^ (m + 1)) univ 0 m := by
    refine ⟨hm, 1, zero_lt_one, subset_univ _, fun z => z - 1,
      (differentiable_id.sub_const 1).differentiableOn, fun z _ => ?_, by norm_num⟩
    simp only [sub_zero, pow_succ]
    ring
  refine ⟨hp hm, hshift, ?_, hneg, fun z => add_neg_cancel (z ^ m)⟩
  simpa only [← add_assoc, add_neg_cancel, zero_add] using hp (k := m + 1) (by omega)

/-- Math Workspace anchor: h-b5414f63270e679f
A compact subset of the domain contains only finitely many distinct zeros. -/
theorem holomorphic_finite_zeros_in_compact {f : ℂ → ℂ} {U K : Set ℂ}
    (hU : IsOpen U) (hconn : IsConnected U) (hf : DifferentiableOn ℂ f U) (hne : ¬ EqOn f 0 U)
    (hK : IsCompact K) (hsub : K ⊆ U) : {z ∈ K | f z = 0}.Finite := by
  by_contra! hi
  obtain ⟨a, ha, hacc⟩ := hi.exists_accPt_of_subset_isCompact hK (fun _ hz => hz.1)
  refine holomorphic_zeros_no_accumulation hU hconn hf hne (hsub ha) (hacc.mono (Filter.principal_mono.mpr ?_))
  exact fun _ hz => ⟨hsub hz.1, hz.2⟩

end MathLibrary.ComplexAnalysis
