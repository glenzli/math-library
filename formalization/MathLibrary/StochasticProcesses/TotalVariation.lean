import MathLibrary.StochasticProcesses.FiniteChains
import Mathlib.Data.Finset.Max

/-!
# Total variation and the Dobrushin coefficient on finite probability rows

The finite event maximum identifies the part of two distributions that can still be
separated. Under a transition, the range of each event's row probabilities controls how
much of this difference survives.
-/

open Finset MeasureTheory
open scoped BigOperators Matrix MeasureTheory

namespace MathLibrary.StochasticProcesses

variable {S : Type*} [Fintype S]

/-- Total variation for finite probability rows, extended by the same formula to real rows. -/
noncomputable def tvDistance (p q : S → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem tvDistance_nonneg (p q : S → ℝ) : 0 ≤ tvDistance p q := by
  unfold tvDistance
  exact div_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg (p x - q x)) (by norm_num)

@[simp] theorem tvDistance_self (p : S → ℝ) : tvDistance p p = 0 := by
  simp [tvDistance]

theorem tvDistance_symm (p q : S → ℝ) : tvDistance p q = tvDistance q p := by
  simp only [tvDistance, abs_sub_comm]

theorem tvDistance_eq_zero_iff (p q : S → ℝ) : tvDistance p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hz : (∑ x, |p x - q x|) = 0 := by unfold tvDistance at h; linarith
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (p x - q x))).mp hz
    funext x
    exact sub_eq_zero.mp (abs_eq_zero.mp (hx x (Finset.mem_univ x)))
  · rintro rfl
    exact tvDistance_self p

theorem tvDistance_triangle (p q r : S → ℝ) :
    tvDistance p r ≤ tvDistance p q + tvDistance q r := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => abs_sub_le (p x) (q x) (r x))
  rw [Finset.sum_add_distrib] at h
  unfold tvDistance
  linarith

private theorem positive_negative_parts (u : ℝ) :
    max u 0 - max (-u) 0 = u ∧ max u 0 + max (-u) 0 = |u| := by
  rcases le_total 0 u with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

/-- The positive and negative parts of a probability-row difference have the same mass. -/
theorem tvDistance_positive_negative_mass {p q : S → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) :
    (∑ x, max (p x - q x) 0) = tvDistance p q ∧
      (∑ x, max (-(p x - q x)) 0) = tvDistance p q := by
  have hsub : (∑ x, max (p x - q x) 0) - (∑ x, max (-(p x - q x)) 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [(positive_negative_parts (_ - _)).1]
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have hadd : (∑ x, max (p x - q x) 0) + (∑ x, max (-(p x - q x)) 0) =
      ∑ x, |p x - q x| := by
    rw [← Finset.sum_add_distrib]
    simp_rw [(positive_negative_parts (_ - _)).2]
  unfold tvDistance
  constructor <;> linarith

private theorem part_sum_le (f : S → ℝ) (A : Finset S) :
    (∑ x ∈ A, f x) ≤ ∑ x, max (f x) 0 := by
  calc
    _ ≤ ∑ x ∈ A, max (f x) 0 := Finset.sum_le_sum fun x _ => le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => le_max_right _ _

/-- Any event's mass difference is bounded by the total variation. -/
theorem abs_event_mass_sub_le_tvDistance {p q : S → ℝ} (hp : IsProbabilityRow p)
    (hq : IsProbabilityRow q) (A : Finset S) :
    |(∑ x ∈ A, p x) - ∑ x ∈ A, q x| ≤ tvDistance p q := by
  obtain ⟨hpos, hneg⟩ := tvDistance_positive_negative_mass hp hq
  rw [← Finset.sum_sub_distrib, abs_le]
  refine ⟨?_, (part_sum_le (fun x => p x - q x) A).trans_eq hpos⟩
  have hb := (part_sum_le (fun x => -(p x - q x)) A).trans_eq hneg
  rw [Finset.sum_neg_distrib] at hb
  linarith

/-- Total variation is the attained maximum over all events of the absolute mass difference. -/
theorem tvDistance_event_max {p q : S → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) :
    IsGreatest (Set.range fun A : Finset S => |(∑ x ∈ A, p x) - ∑ x ∈ A, q x|) (tvDistance p q) := by
  classical
  constructor
  · let A := Finset.univ.filter fun x => 0 < p x - q x
    refine ⟨A, ?_⟩
    have hA : (∑ x ∈ A, (p x - q x)) = ∑ x, max (p x - q x) 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : 0 < p x - q x
      · rw [if_pos hx, max_eq_left hx.le]
      · rw [if_neg hx, max_eq_right (le_of_not_gt hx)]
    change |(∑ x ∈ A, p x) - ∑ x ∈ A, q x| = tvDistance p q
    rw [← Finset.sum_sub_distrib, hA, (tvDistance_positive_negative_mass hp hq).1,
      abs_of_nonneg (tvDistance_nonneg p q)]
  · rintro _ ⟨A, rfl⟩
    exact abs_event_mass_sub_le_tvDistance hp hq A

theorem tvDistance_le_one {p q : S → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) :
    tvDistance p q ≤ 1 := by
  obtain ⟨A, hA⟩ := (tvDistance_event_max hp hq).1
  have bounds (s : S → ℝ) (hs : IsProbabilityRow s) : 0 ≤ ∑ x ∈ A, s x ∧ ∑ x ∈ A, s x ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun x _ => hs.1 x), ?_⟩
    rw [← hs.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => hs.1 x
  have h₁ := bounds p hp
  have h₂ := bounds q hq
  rw [← hA, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

variable [DecidableEq S]

/-- Two different point starts can be separated by a singleton event. -/
theorem tvDistance_pointMass {i j : S} (hij : i ≠ j) : tvDistance (pointMass i) (pointMass j) = 1 := by
  apply le_antisymm (tvDistance_le_one (pointMass_isProbabilityRow i) (pointMass_isProbabilityRow j))
  have hb := abs_event_mass_sub_le_tvDistance (pointMass_isProbabilityRow i) (pointMass_isProbabilityRow j) {i}
  simpa [pointMass, hij.symm] using hb

/-- The mass of an event observed at a fixed time is the sum of the actual marginal masses. -/
theorem IsFiniteHomogeneousMarkov.event_mass {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} {X : ℕ → Ω → S} {P : Matrix S S ℝ}
    (h : IsFiniteHomogeneousMarkov μ X P) (t : ℕ) (A : Finset S) :
    μ.real {ω | X t ω ∈ A} = ∑ x ∈ A, marginal μ X t x := by
  letI := h.probability
  exact (sum_measureReal_preimage_singleton (μ := μ) A
    (fun _ _ => h.measurable_state t (measurableSet_singleton _))).symm

section Coefficient

variable [Nonempty S]

/-- The greatest total variation distance between two rows, including equal row indices. -/
noncomputable def dobrushin (P : Matrix S S ℝ) : ℝ := by
  classical
  exact (Finset.univ.image (fun x : S × S => tvDistance (P x.1) (P x.2))).max'
    (Finset.univ_nonempty.image _)

omit [DecidableEq S] in
theorem tvDistance_rows_le_dobrushin (P : Matrix S S ℝ) (i j : S) :
    tvDistance (P i) (P j) ≤ dobrushin P := by
  classical
  let D := Finset.univ.image (fun x : S × S => tvDistance (P x.1) (P x.2))
  have h : tvDistance (P i) (P j) ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
  exact Finset.le_max' D _ h

omit [DecidableEq S] in
theorem dobrushin_attained (P : Matrix S S ℝ) : ∃ i j, dobrushin P = tvDistance (P i) (P j) := by
  classical
  have hm := Finset.max'_mem (Finset.univ.image (fun x : S × S => tvDistance (P x.1) (P x.2)))
    (Finset.univ_nonempty.image _)
  obtain ⟨⟨i,j⟩, _, he⟩ := Finset.mem_image.mp hm
  exact ⟨i, j, he.symm⟩

omit [DecidableEq S] in
theorem dobrushin_le {P : Matrix S S ℝ} {a : ℝ} (h : ∀ i j, tvDistance (P i) (P j) ≤ a) :
    dobrushin P ≤ a := by
  obtain ⟨i,j,he⟩ := dobrushin_attained P
  exact he.trans_le (h i j)

omit [DecidableEq S] in
theorem dobrushin_nonneg (P : Matrix S S ℝ) : 0 ≤ dobrushin P := by
  obtain ⟨i⟩ := ‹Nonempty S›
  simpa using tvDistance_rows_le_dobrushin P i i

omit [Nonempty S] in
theorem probabilityRow_of_stochastic {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (i : S) :
    IsProbabilityRow (P i) :=
  ⟨fun _ => Matrix.nonneg_of_mem_rowStochastic hP, Matrix.sum_row_of_mem_rowStochastic hP i⟩

theorem dobrushin_le_one {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) : dobrushin P ≤ 1 :=
  dobrushin_le fun i j => tvDistance_le_one (probabilityRow_of_stochastic hP i) (probabilityRow_of_stochastic hP j)

omit [DecidableEq S] in
theorem dobrushin_eq_zero_of_subsingleton [Subsingleton S] (P : Matrix S S ℝ) : dobrushin P = 0 := by
  apply le_antisymm _ (dobrushin_nonneg P)
  exact dobrushin_le fun i j => by rw [Subsingleton.elim j i, tvDistance_self]

/-- The coordinatewise common mass of two probability rows. -/
noncomputable def commonMass (p q : S → ℝ) : ℝ := ∑ x, min (p x) (q x)

omit [DecidableEq S] [Nonempty S] in
theorem commonMass_eq_one_sub_tvDistance {p q : S → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) :
    commonMass p q = 1 - tvDistance p q := by
  have hmin (x : S) : 2 * min (p x) (q x) = p x + q x - |p x - q x| := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have h : 2 * commonMass p q = 1 + 1 - ∑ x, |p x - q x| := by
    rw [commonMass, Finset.mul_sum]
    simp_rw [hmin]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2]
  unfold tvDistance
  linarith

omit [DecidableEq S] [Nonempty S] in
theorem commonMass_pos_iff {p q : S → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) :
    0 < commonMass p q ↔ ∃ x, 0 < p x ∧ 0 < q x := by
  unfold commonMass
  constructor
  · intro h
    by_contra! hno
    have hz (x : S) : min (p x) (q x) = 0 := by
      refine le_antisymm ?_ (le_min (hp.1 x) (hq.1 x))
      by_contra! hpos
      exact (not_lt_of_ge (hno x ((lt_min_iff.mp hpos).1))) ((lt_min_iff.mp hpos).2)
    simp [hz] at h
  · rintro ⟨x,hp',hq'⟩
    have hpos : 0 < min (p x) (q x) := lt_min hp' hq'
    exact hpos.trans_le (Finset.single_le_sum (fun y _ => le_min (hp.1 y) (hq.1 y)) (Finset.mem_univ x))

/-- The complement of the coefficient is the attained minimum pairwise common mass. -/
theorem dobrushin_commonMass_min {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    IsLeast (Set.range fun x : S × S => commonMass (P x.1) (P x.2)) (1 - dobrushin P) := by
  have hc (i j : S) : commonMass (P i) (P j) = 1 - tvDistance (P i) (P j) :=
    commonMass_eq_one_sub_tvDistance (probabilityRow_of_stochastic hP i) (probabilityRow_of_stochastic hP j)
  constructor
  · obtain ⟨i,j,h⟩ := dobrushin_attained P
    exact ⟨(i,j), (hc i j).trans (congrArg (fun r : ℝ => 1 - r) h.symm)⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    change 1 - dobrushin P ≤ commonMass (P i) (P j)
    rw [hc i j]
    linarith [tvDistance_rows_le_dobrushin P i j]

theorem dobrushin_lt_one_iff {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    dobrushin P < 1 ↔ ∀ i j, ∃ x, 0 < P i x ∧ 0 < P j x := by
  have hc (i j : S) := commonMass_pos_iff (probabilityRow_of_stochastic hP i) (probabilityRow_of_stochastic hP j)
  have hmin := dobrushin_commonMass_min hP
  constructor
  · intro h i j
    exact (hc i j).mp ((sub_pos.mpr h).trans_le (hmin.2 ⟨(i,j),rfl⟩))
  · intro h
    obtain ⟨⟨i,j⟩,he⟩ := hmin.1
    exact sub_pos.mp (he ▸ (hc i j).mpr (h i j))

omit [DecidableEq S] [Nonempty S] in
private theorem sum_vecMul_event (p : S → ℝ) (P : Matrix S S ℝ) (A : Finset S) :
    (∑ y ∈ A, (p ᵥ* P) y) = ∑ x, p x * ∑ y ∈ A, P x y := by
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

omit [Nonempty S] in
/-- Multiplying a probability row by a row-stochastic matrix preserves its total mass. -/
theorem probabilityRow_vecMul {p : S → ℝ} (hp : IsProbabilityRow p) {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) : IsProbabilityRow (p ᵥ* P) := by
  refine ⟨Matrix.nonneg_vecMul_of_mem_rowStochastic hP hp.1, ?_⟩
  rw [sum_vecMul_event p P Finset.univ]
  simp only [Matrix.sum_row_of_mem_rowStochastic hP, mul_one, hp.2]

omit [DecidableEq S] in
private theorem abs_weighted_difference_le {p q : S → ℝ} (hp : IsProbabilityRow p)
    (hq : IsProbabilityRow q) (f : S → ℝ) {D : ℝ}
    (hf : ∀ i j, |f i - f j| ≤ D) :
    |∑ x, (p x - q x) * f x| ≤ D * tvDistance p q := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨hpos, hneg⟩ := tvDistance_positive_negative_mass hp hq
  let g (x : S) := f x - f j
  have hg (x : S) : 0 ≤ g x := sub_nonneg.mpr (hj x (Finset.mem_univ x))
  have hg' (x : S) : g x ≤ D := (le_abs_self _).trans (hf x j)
  have he : (∑ x, (p x - q x) * f x) = ∑ x, (p x - q x) * g x := by
    simp only [g, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, zero_mul, sub_zero]
  have hbound (d : S → ℝ) : (∑ x, d x * g x) ≤ (∑ x, max (d x) 0) * D := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_right (le_max_left (d x) 0) (hg x)).trans
        (mul_le_mul_of_nonneg_left (hg' x) (le_max_right (d x) 0))
  have hu := hbound (fun x => p x - q x)
  have hl := hbound (fun x => -(p x - q x))
  simp only [hpos] at hu
  simp only [neg_mul, Finset.sum_neg_distrib, hneg] at hl
  rw [he, abs_le, mul_comm D]
  exact ⟨by linarith, hu⟩

/-- The coefficient bounds the one-step contraction of any two input probability rows. -/
theorem tvDistance_vecMul_le_dobrushin {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {p q : S → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) :
    tvDistance (p ᵥ* P) (q ᵥ* P) ≤ dobrushin P * tvDistance p q := by
  obtain ⟨A, hA⟩ := (tvDistance_event_max (probabilityRow_vecMul hp hP) (probabilityRow_vecMul hq hP)).1
  change |(∑ x ∈ A, (p ᵥ* P) x) - ∑ x ∈ A, (q ᵥ* P) x| = _ at hA
  rw [← hA, sum_vecMul_event, sum_vecMul_event, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact abs_weighted_difference_le hp hq (fun i => ∑ x ∈ A, P i x) fun i j =>
    (abs_event_mass_sub_le_tvDistance (probabilityRow_of_stochastic hP i) (probabilityRow_of_stochastic hP j) A).trans
      (tvDistance_rows_le_dobrushin P i j)

omit [Nonempty S] in
/-- A point start followed by one transition gives the corresponding matrix row. -/
theorem pointMass_vecMul (P : Matrix S S ℝ) (i : S) : pointMass i ᵥ* P = P i := by
  funext j
  simp [Matrix.vecMul, dotProduct, pointMass, ite_mul]

/-- No smaller nonnegative constant works for all input rows. -/
theorem dobrushin_optimal {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ p q : S → ℝ, IsProbabilityRow p → IsProbabilityRow q →
      tvDistance (p ᵥ* P) (q ᵥ* P) ≤ c * tvDistance p q} (dobrushin P) := by
  constructor
  · exact ⟨dobrushin_nonneg P, fun _ _ hp hq => tvDistance_vecMul_le_dobrushin hP hp hq⟩
  · intro c hc
    obtain ⟨i,j,he⟩ := dobrushin_attained P
    rw [he]
    by_cases hij : i = j
    · subst j
      rw [tvDistance_self]
      exact hc.1
    · have htest := hc.2 (pointMass i) (pointMass j) (pointMass_isProbabilityRow i) (pointMass_isProbabilityRow j)
      rw [pointMass_vecMul, pointMass_vecMul, tvDistance_pointMass hij, mul_one] at htest
      exact htest

/-- A product of stochastic matrices has coefficient at most the product of the coefficients. -/
theorem dobrushin_mul_le {P Q : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hQ : Q ∈ Matrix.rowStochastic ℝ S) : dobrushin (P * Q) ≤ dobrushin P * dobrushin Q := by
  apply dobrushin_le
  intro i j
  change tvDistance (P i ᵥ* Q) (P j ᵥ* Q) ≤ _
  calc
    _ ≤ dobrushin Q * tvDistance (P i) (P j) :=
      tvDistance_vecMul_le_dobrushin hQ (probabilityRow_of_stochastic hP i) (probabilityRow_of_stochastic hP j)
    _ ≤ _ := by
      rw [mul_comm (dobrushin P)]
      exact mul_le_mul_of_nonneg_left (tvDistance_rows_le_dobrushin P i j) (dobrushin_nonneg Q)

section ActualLaws

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → S} {Y : ℕ → Ξ → S} {P : Matrix S S ℝ}

omit [Nonempty S] in
/-- Distances between actual marginals maximize the probability difference of observed events. -/
theorem marginal_tvDistance_event_max (hX : IsFiniteHomogeneousMarkov μ X P)
    (hY : IsFiniteHomogeneousMarkov ν Y P) (n m : ℕ) :
    IsGreatest (Set.range fun A : Finset S => |μ.real {ω | X n ω ∈ A} - ν.real {ω | Y m ω ∈ A}|)
      (tvDistance (marginal μ X n) (marginal ν Y m)) := by
  simp_rw [hX.event_mass, hY.event_mass]
  exact tvDistance_event_max (hX.marginal_isProbabilityRow n) (hY.marginal_isProbabilityRow m)

/-- One-step contraction holds for actual laws on any pair of sample spaces. -/
theorem marginal_tvDistance_succ_le (hX : IsFiniteHomogeneousMarkov μ X P)
    (hY : IsFiniteHomogeneousMarkov ν Y P) (n m : ℕ) :
    tvDistance (marginal μ X (n + 1)) (marginal ν Y (m + 1)) ≤
      dobrushin P * tvDistance (marginal μ X n) (marginal ν Y m) := by
  rw [hX.marginal_succ, hY.marginal_succ]
  exact tvDistance_vecMul_le_dobrushin hX.stochastic (hX.marginal_isProbabilityRow n) (hY.marginal_isProbabilityRow m)

end ActualLaws

end Coefficient

end MathLibrary.StochasticProcesses
