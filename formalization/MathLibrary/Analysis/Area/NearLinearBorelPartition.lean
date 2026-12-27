import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Function Metric Set
open scoped Function NNReal

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem norm_le_antilipschitz_mul {m n : ℕ} {A : Space[m] →L[ℝ] Space[n]}
    {K : ℝ≥0} (hAnti : AntilipschitzWith K A) (v : Space[m]) :
    ‖v‖ ≤ (K : ℝ) * ‖A v‖ := by
  simpa [dist_eq_norm] using hAnti.le_mul_dist v 0

private theorem injective_of_linear_perturbation {m n : ℕ}
    {A B : Space[m] →L[ℝ] Space[n]} {K : ℝ≥0} (hAnti : AntilipschitzWith K A)
    (hPerturbation : (K : ℝ) * ‖B - A‖ < 1) : Function.Injective B := by
  intro x y hxy
  have hZero : B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hNorm : ‖A (x - y)‖ = ‖(B - A) (x - y)‖ := by
    rw [ContinuousLinearMap.sub_apply, hZero, zero_sub, norm_neg]
  have hBound : ‖x - y‖ ≤ ((K : ℝ) * ‖B - A‖) * ‖x - y‖ := by
    calc
      ‖x - y‖ ≤ (K : ℝ) * ‖A (x - y)‖ := norm_le_antilipschitz_mul hAnti _
      _ ≤ (K : ℝ) * (‖B - A‖ * ‖x - y‖) := by
        rw [hNorm]
        exact mul_le_mul_of_nonneg_left ((B - A).le_opNorm (x - y)) K.coe_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  by_contra hNe
  have hPositive : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
  exact (mul_lt_of_lt_one_left hPositive hPerturbation).not_ge hBound

private theorem relative_error_bound {m n : ℕ} {A : Space[m] →L[ℝ] Space[n]}
    {K δ ε : ℝ≥0} (hAnti : AntilipschitzWith K A)
    (hScale : (K : ℝ) * (δ : ℝ) = (ε : ℝ) / 2) (v : Space[m]) :
    (δ : ℝ) * ‖v‖ + (δ : ℝ) * ‖v‖ ≤ (ε : ℝ) * ‖A v‖ := by
  calc
    (δ : ℝ) * ‖v‖ + (δ : ℝ) * ‖v‖ = (2 * (δ : ℝ)) * ‖v‖ := by ring
    _ ≤ (2 * (δ : ℝ)) * ((K : ℝ) * ‖A v‖) :=
      mul_le_mul_of_nonneg_left (norm_le_antilipschitz_mul hAnti v) (by positivity)
    _ = (2 * ((K : ℝ) * (δ : ℝ))) * ‖A v‖ := by ring
    _ = _ := by rw [hScale]; ring

/-- The full-column-rank differentiability set of a map inside its parameter set. -/
def fullRankDifferentiabilitySet {m n : ℕ} (f : Space[m] → Space[n]) (U : Set Space[m]) : Set Space[m] :=
  {x ∈ U | DifferentiableAt ℝ f x ∧ Function.Injective (fderiv ℝ f x)}

/-- The full-rank differentiability set admits a disjoint Borel partition with common
relative linearization error on each piece and a pointwise estimate on the derivatives.

Math Workspace anchor: h-cdf76ea61a5d3383
-/
theorem exists_near_linear_borel_partition {m n : ℕ} {f : Space[m] → Space[n]}
    {U : Set Space[m]} (hU : MeasurableSet U) {ε : ℝ≥0} (hε : 0 < ε) (hεOne : ε < 1) :
    ∃ (P : ℕ → Set Space[m]) (A : ℕ → (Space[m] →L[ℝ] Space[n])),
      (∀ i, MeasurableSet (P i)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ i, P i) = fullRankDifferentiabilitySet f U ∧
      ∀ i, (P i).Nonempty → Function.Injective (A i) ∧
        (∀ x ∈ P i, ∀ y ∈ P i,
          ‖f y - f x - A i (y - x)‖ ≤ (ε : ℝ) * ‖A i (y - x)‖) ∧
        (∀ x ∈ P i, ∀ v, ‖(fderiv ℝ f x - A i) v‖ ≤ (ε : ℝ) * ‖A i v‖) := by
  classical
  let Centers := {A : Space[m] →L[ℝ] Space[n] // Function.Injective A}
  have hConstants (A : Centers) : ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K A.1 :=
    A.1.toLinearMap.injective_iff_antilipschitz.mp A.2
  choose K Kpos Kanti using hConstants
  let δ (A : Centers) : ℝ≥0 := ε / (2 * K A)
  have dPos (A : Centers) : 0 < δ A := div_pos hε (mul_pos (by norm_num) (Kpos A))
  have dScale (A : Centers) : (K A : ℝ) * (δ A : ℝ) = (ε : ℝ) / 2 := by
    have hKReal : (K A : ℝ) ≠ 0 := by exact_mod_cast (Kpos A).ne'
    simp only [δ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
    field_simp
  let balls (A : Centers) : Set (Space[m] →L[ℝ] Space[n]) := ball A.1 (δ A : ℝ)
  let C (A : Centers) : Set Space[m] :=
    U ∩ ({x | DifferentiableAt ℝ f x} ∩ (fderiv ℝ f) ⁻¹' balls A)
  have Cmeas (A : Centers) : MeasurableSet (C A) :=
    hU.inter ((measurableSet_of_differentiableAt ℝ f).inter
      ((measurable_fderiv ℝ f) (isOpen_ball.measurableSet)))
  have ballDist {A : Centers} {D : Space[m] →L[ℝ] Space[n]} (h : D ∈ balls A) :
      ‖D - A.1‖ < (δ A : ℝ) := by
    simpa only [balls, mem_ball, dist_eq_norm] using h
  have Cregular (A : Centers) : C A ⊆ fullRankDifferentiabilitySet f U := by
    intro x hx
    refine ⟨hx.1, hx.2.1, injective_of_linear_perturbation (Kanti A) ?_⟩
    have Kreal : 0 < (K A : ℝ) := by exact_mod_cast Kpos A
    have εreal : (ε : ℝ) < 1 := by exact_mod_cast hεOne
    calc
      (K A : ℝ) * ‖fderiv ℝ f x - A.1‖ < (K A : ℝ) * (δ A : ℝ) :=
        mul_lt_mul_of_pos_left (ballDist hx.2.2) Kreal
      _ = (ε : ℝ) / 2 := dScale A
      _ < 1 := by linarith
  obtain ⟨T, Tcount, Tcover⟩ := TopologicalSpace.isOpen_iUnion_countable balls (fun _ => isOpen_ball)
  have coverRegular (x : Space[m]) (hx : x ∈ fullRankDifferentiabilitySet f U) : ∃ A : T, x ∈ C A.1 := by
    let center : Centers := ⟨fderiv ℝ f x, hx.2.2⟩
    have hX : fderiv ℝ f x ∈ ⋃ A, balls A := by
      apply mem_iUnion.mpr
      exact ⟨center, mem_ball_self (by exact_mod_cast dPos center)⟩
    rw [← Tcover] at hX
    rcases mem_iUnion.mp hX with ⟨A, hA⟩
    rcases mem_iUnion.mp hA with ⟨hAT, hBall⟩
    exact ⟨⟨A, hAT⟩, hx.1, hx.2.1, hBall⟩
  by_cases hT : Nonempty T
  · letI : Nonempty T := hT
    letI : Countable T := Tcount.to_subtype
    have hCover (A : T) := exists_closed_cover_approximatesLinearOn_of_hasFDerivWithinAt
      f (C A.1) (fderiv ℝ f) (fun x hx => hx.2.1.hasFDerivAt.hasFDerivWithinAt)
      (fun _ => δ A.1) (fun _ => (dPos A.1).ne')
    choose t B closedT includesC tApprox derivesFromC using hCover
    obtain ⟨choosePair, hPairs⟩ := exists_surjective_nat (T × ℕ)
    let pieces (i : ℕ) : Set Space[m] := C (choosePair i).1.1 ∩ t (choosePair i).1 (choosePair i).2
    have Psubset (i : ℕ) : pieces i ⊆ fullRankDifferentiabilitySet f U :=
      inter_subset_left.trans (Cregular _)
    have Pcover : (⋃ i, pieces i) = fullRankDifferentiabilitySet f U := by
      apply Subset.antisymm (iUnion_subset Psubset)
      intro x hx
      obtain ⟨A, hA⟩ := coverRegular x hx
      obtain ⟨index, hIndex⟩ := mem_iUnion.mp (includesC A hA)
      obtain ⟨i, hi⟩ := hPairs (A, index)
      apply mem_iUnion.mpr
      exact ⟨i, by simpa [pieces, hi] using (show x ∈ C A.1 ∩ t A index from ⟨hA, hIndex⟩)⟩
    refine ⟨disjointed pieces, fun i => (choosePair i).1.1.1,
      MeasurableSet.disjointed fun i => (Cmeas _).inter ((closedT _ _).measurableSet),
      disjoint_disjointed _, iUnion_disjointed.trans Pcover, ?_⟩
    intro i hNonempty
    let A := (choosePair i).1
    let j := (choosePair i).2
    change Function.Injective A.1.1 ∧ _
    have hSub : disjointed pieces i ⊆ C A.1 ∩ t A j := disjointed_subset pieces i
    have hCNonempty : (C A.1).Nonempty := hNonempty.mono (hSub.trans inter_subset_left)
    obtain ⟨z, hz, hzDerivative⟩ := derivesFromC A hCNonempty j
    have BClose : ‖B A j - A.1.1‖ ≤ (δ A.1 : ℝ) := by
      rw [hzDerivative]
      exact (ballDist hz.2.2).le
    refine ⟨A.1.2, ?_, ?_⟩
    · intro x hx y hy
      have hxPiece := hSub hx
      have hyPiece := hSub hy
      have hNorm := tApprox A j y hyPiece x hxPiece
      calc
        ‖f y - f x - A.1.1 (y - x)‖ =
            ‖(f y - f x - B A j (y - x)) + (B A j - A.1.1) (y - x)‖ := by
          congr 1
          simp only [ContinuousLinearMap.sub_apply]
          abel
        _ ≤ (δ A.1 : ℝ) * ‖y - x‖ + (δ A.1 : ℝ) * ‖y - x‖ := by
          apply (norm_add_le _ _).trans (add_le_add hNorm _)
          exact le_trans ((B A j - A.1.1).le_opNorm _) (mul_le_mul_of_nonneg_right BClose (norm_nonneg _))
        _ ≤ _ := relative_error_bound (Kanti A.1) (dScale A.1) _
    · intro x hx v
      have hClose : ‖fderiv ℝ f x - A.1.1‖ ≤ (δ A.1 : ℝ) := (ballDist (hSub hx).1.2.2).le
      calc
        ‖(fderiv ℝ f x - A.1.1) v‖ ≤ ‖fderiv ℝ f x - A.1.1‖ * ‖v‖ :=
          (fderiv ℝ f x - A.1.1).le_opNorm v
        _ ≤ (δ A.1 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hClose (norm_nonneg _)
        _ ≤ (δ A.1 : ℝ) * ‖v‖ + (δ A.1 : ℝ) * ‖v‖ := le_add_of_nonneg_right (by positivity)
        _ ≤ _ := relative_error_bound (Kanti A.1) (dScale A.1) _
  · have hEmpty : fullRankDifferentiabilitySet f U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hT ⟨(coverRegular x hx).choose⟩
    refine ⟨fun _ => ∅, fun _ => 0, fun _ => MeasurableSet.empty, ?_, ?_, ?_⟩
    · intro i j _
      simp
    · simp [hEmpty]
    · simp

end MathLibrary.Analysis
