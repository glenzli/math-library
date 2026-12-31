import MathLibrary.OpticalCoherence.GaussianWeightedIntensityMoments
import Mathlib.Analysis.Matrix.PosDef

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ComplexConjugate ComplexOrder Matrix ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

private theorem positiveFiniteModeRatio {ι : Type*} (s : Finset ι) (eigenvalue : ι → ℝ)
    (hs : s.Nonempty) (heigenvalue : ∀ i ∈ s, 0 < eigenvalue i) :
    let R := (∑ i ∈ s, eigenvalue i) ^ 2 / (∑ i ∈ s, eigenvalue i ^ 2)
    0 < (∑ i ∈ s, eigenvalue i ^ 2) ∧ 1 ≤ R ∧ R ≤ s.card ∧
      (R = s.card ↔ ∀ i ∈ s, ∀ j ∈ s, eigenvalue i = eigenvalue j) := by
  let S := ∑ i ∈ s, eigenvalue i
  let Q := ∑ i ∈ s, eigenvalue i ^ 2
  let n := (s.card : ℝ)
  let m := S / n
  change 0 < Q ∧ 1 ≤ S ^ 2 / Q ∧ S ^ 2 / Q ≤ n ∧
    (S ^ 2 / Q = n ↔ ∀ i ∈ s, ∀ j ∈ s, eigenvalue i = eigenvalue j)
  have hn : 0 < n := by
    change (0 : ℝ) < (s.card : ℝ)
    exact_mod_cast hs.card_pos
  have hQ : 0 < Q := sum_pos (fun i hi => pow_pos (heigenvalue i hi) _) hs
  have hlower : Q ≤ S ^ 2 := by
    calc
      _ ≤ ∑ i ∈ s, S * eigenvalue i := by
        refine sum_le_sum fun i hi => ?_
        have hle : eigenvalue i ≤ S := single_le_sum (fun j hj => (heigenvalue j hj).le) hi
        exact (pow_two (eigenvalue i)).trans_le (mul_le_mul_of_nonneg_right hle (heigenvalue i hi).le)
      _ = _ := by rw [← Finset.mul_sum, ← pow_two]
  have hmid : ∑ i ∈ s, 2 * eigenvalue i * m = 2 * S * m := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hcentered : (∑ i ∈ s, (eigenvalue i - m) ^ 2) = Q - S ^ 2 / n := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid, Finset.sum_const, nsmul_eq_mul]
    change Q - 2 * S * m + n * m ^ 2 = Q - S ^ 2 / n
    dsimp only [m]
    field_simp [hn.ne']
    ring
  have hupper : S ^ 2 ≤ Q * n := by
    have hnn : 0 ≤ ∑ i ∈ s, (eigenvalue i - m) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [hcentered] at hnn
    exact (div_le_iff₀ hn).mp (sub_nonneg.mp hnn)
  refine ⟨hQ, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hQ).mpr (by simpa using hlower)
  · exact (div_le_iff₀ hQ).mpr (by simpa only [mul_comm n Q] using hupper)
  have heq : S ^ 2 / Q = n ↔ (∑ i ∈ s, (eigenvalue i - m) ^ 2) = 0 := by
    rw [div_eq_iff hQ.ne', hcentered, sub_eq_zero, eq_div_iff hn.ne', mul_comm Q n, eq_comm]
  rw [heq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h i hi j hj
    have hi₀ : eigenvalue i - m = 0 := by simpa using h i hi
    have hj₀ : eigenvalue j - m = 0 := by simpa using h j hj
    linarith
  · intro h i hi
    have hS : S = n * eigenvalue i := by
      calc
        _ = ∑ j ∈ s, eigenvalue i := sum_congr rfl fun j hj => h j hj i hi
        _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
    have hmi : m = eigenvalue i := (div_eq_iff hn.ne').mpr (by rwa [mul_comm])
    simp [hmi]

private theorem hermitian_trace_sq_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    (B ^ 2).trace = ∑ i, ((hB.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  let U := hB.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ))
  have hD : B = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U D := hB.spectral_theorem
  calc
    _ = (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (D ^ 2)).trace :=
      congrArg Matrix.trace ((congrArg (fun M : Matrix ι ι ℂ => M ^ 2) hD).trans
        (map_pow (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U) D 2).symm)
    _ = (D ^ 2).trace := by
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp
    _ = _ := by
      simp only [pow_two, D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_mul]

/-- Math Workspace anchor: h-741a91abb300b514. The effective mode count is bounded by the positive spectrum. -/
theorem positiveOpticalSpectrum_effective_modes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.PosSemidef) (hr : 0 < B.rank) :
    let eigenvalue := hB.isHermitian.eigenvalues
    let R := B.trace.re ^ 2 / (B ^ 2).trace.re
    0 < (B ^ 2).trace.re ∧
      R = (∑ i, eigenvalue i) ^ 2 / (∑ i, eigenvalue i ^ 2) ∧ 1 ≤ R ∧ R ≤ B.rank ∧
      (R = B.rank ↔ ∀ i j, 0 < eigenvalue i → 0 < eigenvalue j → eigenvalue i = eigenvalue j) := by
  classical
  let eigenvalue := hB.isHermitian.eigenvalues
  let s := Finset.univ.filter fun i => 0 < eigenvalue i
  have hpos (i : ι) (hi : i ∈ s) : 0 < eigenvalue i := (Finset.mem_filter.mp hi).2
  have hrank : B.rank = s.card := by
    rw [hB.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    congr 1
    ext i
    have heigenvalue : 0 ≤ eigenvalue i := hB.eigenvalues_nonneg i
    change i ∈ Finset.univ.filter (fun i => eigenvalue i ≠ 0) ↔ i ∈ s
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne heigenvalue h.symm, fun h => h.ne'⟩
  have hs : s.Nonempty := Finset.card_pos.mp (hrank ▸ hr)
  have hsum : ∑ i ∈ s, eigenvalue i = ∑ i, eigenvalue i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    exact le_antisymm (le_of_not_gt (by simpa only [s, mem_filter, mem_univ, true_and] using hi))
      (hB.eigenvalues_nonneg i)
  have hsq : ∑ i ∈ s, eigenvalue i ^ 2 = ∑ i, eigenvalue i ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hz : eigenvalue i = 0 := le_antisymm
      (le_of_not_gt (by simpa only [s, mem_filter, mem_univ, true_and] using hi)) (hB.eigenvalues_nonneg i)
    simp [hz]
  have ht : B.trace.re = ∑ i, eigenvalue i := by
    calc
      _ = (∑ i, (eigenvalue i : ℂ)).re := congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
      _ = ((↑(∑ i, eigenvalue i) : ℂ)).re := by rw [Complex.ofReal_sum]
      _ = _ := Complex.ofReal_re _
  have ht₂ : (B ^ 2).trace.re = ∑ i, eigenvalue i ^ 2 := by
    calc
      _ = (∑ i, ((eigenvalue i ^ 2 : ℝ) : ℂ)).re :=
        congrArg Complex.re (hermitian_trace_sq_eigenvalues hB.isHermitian)
      _ = ((↑(∑ i, eigenvalue i ^ 2) : ℂ)).re := by rw [Complex.ofReal_sum]
      _ = _ := Complex.ofReal_re _
  obtain ⟨hQ, hlo, hhi, hEq⟩ := positiveFiniteModeRatio s eigenvalue hs hpos
  change 0 < (B ^ 2).trace.re ∧
    B.trace.re ^ 2 / (B ^ 2).trace.re = (∑ i, eigenvalue i) ^ 2 / (∑ i, eigenvalue i ^ 2) ∧
    1 ≤ B.trace.re ^ 2 / (B ^ 2).trace.re ∧ B.trace.re ^ 2 / (B ^ 2).trace.re ≤ B.rank ∧
    (B.trace.re ^ 2 / (B ^ 2).trace.re = B.rank ↔ ∀ i j, 0 < eigenvalue i → 0 < eigenvalue j → eigenvalue i = eigenvalue j)
  rw [ht, ht₂, ← hsum, ← hsq, hrank]
  refine ⟨hQ, rfl, hlo, hhi, hEq.trans ?_⟩
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

/-- Math Workspace anchor: h-741a91abb300b514. The same bounds hold for the actual relative variance. -/
theorem properGaussianWeightedIntensity_effectiveModes {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {A : Ω → EuclideanSpace ℂ ι} (hA : HasGaussianLaw A μ)
    (hA₀ : ∀ i, ∫ ω, (A ω).ofLp i ∂μ = 0)
    (hproper : ∀ i j, opticalPseudoCorrelation μ (fun ω => (A ω).ofLp i) (fun ω => (A ω).ofLp j) = 0)
    (hr : 0 < (finiteWeightRoot w * finiteRowCovariance μ A * finiteWeightRoot w).rank) :
    let B := finiteWeightRoot w * finiteRowCovariance μ A * finiteWeightRoot w
    let hB := (properGaussianWeightedIntensity_moments w hw hA hA₀ hproper).1
    let eigenvalue := hB.isHermitian.eigenvalues
    let Q := gaussianWeightedIntensity w A
    let R := (∫ ω, Q ω ∂μ) ^ 2 / Var[Q; μ]
    0 < Var[Q; μ] ∧ R = (∑ i, eigenvalue i) ^ 2 / (∑ i, eigenvalue i ^ 2) ∧
      1 ≤ R ∧ R ≤ B.rank ∧
      (R = B.rank ↔ ∀ i j, 0 < eigenvalue i → 0 < eigenvalue j → eigenvalue i = eigenvalue j) := by
  let B := finiteWeightRoot w * finiteRowCovariance μ A * finiteWeightRoot w
  let Q := gaussianWeightedIntensity w A
  have hEq := properGaussianWeightedIntensity_moments w hw hA hA₀ hproper
  have ht : (∫ ω, Q ω ∂μ) = B.trace.re := congrArg Complex.re hEq.2.1
  have hv : Var[Q; μ] = (B ^ 2).trace.re := congrArg Complex.re hEq.2.2
  let hB : B.PosSemidef := hEq.1
  let eigenvalue := hB.isHermitian.eigenvalues
  let P (mean variance : ℝ) : Prop :=
    let R := mean ^ 2 / variance
    0 < variance ∧ R = (∑ i, eigenvalue i) ^ 2 / (∑ i, eigenvalue i ^ 2) ∧
      1 ≤ R ∧ R ≤ B.rank ∧
      (R = B.rank ↔ ∀ i j, 0 < eigenvalue i → 0 < eigenvalue j → eigenvalue i = eigenvalue j)
  change P (∫ ω, Q ω ∂μ) Var[Q; μ]
  exact (congrArg₂ P ht hv).mpr (positiveOpticalSpectrum_effective_modes hB hr)

end MathLibrary.OpticalCoherence
