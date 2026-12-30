import MathLibrary.ClassicalNumberTheory.PrimeDivisorNormalOrder

/-! # Comparing the truncated prime-factor count with a finite Bernoulli model -/

namespace MathLibrary.ClassicalNumberTheory

open Finset
open scoped BigOperators

noncomputable section

/-- The product mass of a configuration of independent Bernoulli coordinates.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
def bernoulliSubsetMass (P : Finset ℕ) (q : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∏ p ∈ P, if p ∈ A then q p else 1 - q p

/-- Expectation on the finite product of Bernoulli coordinates.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
def bernoulliSubsetMean (P : Finset ℕ) (q : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ A ∈ P.powerset, bernoulliSubsetMass P q A * f A

namespace BernoulliSubsetMean

variable {P : Finset ℕ} {q : ℕ → ℝ}

/-- Expectations agree when the functions agree on every configuration.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem congr {f g : Finset ℕ → ℝ} (h : ∀ A ⊆ P, f A = g A) :
    bernoulliSubsetMean P q f = bernoulliSubsetMean P q g := by
  exact sum_congr rfl fun A hA => by rw [h A (mem_powerset.mp hA)]

/-- The finite Bernoulli expectation preserves addition.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem add (P : Finset ℕ) (q : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    bernoulliSubsetMean P q (fun A => f A + g A) =
      bernoulliSubsetMean P q f + bernoulliSubsetMean P q g := by
  simp only [bernoulliSubsetMean, mul_add, sum_add_distrib]

/-- The finite Bernoulli expectation preserves subtraction.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem sub (P : Finset ℕ) (q : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    bernoulliSubsetMean P q (fun A => f A - g A) =
      bernoulliSubsetMean P q f - bernoulliSubsetMean P q g := by
  simp only [bernoulliSubsetMean, mul_sub, sum_sub_distrib]

/-- Multiplication by a constant commutes with Bernoulli expectation.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem const_mul (P : Finset ℕ) (q : ℕ → ℝ) (c : ℝ) (f : Finset ℕ → ℝ) :
    bernoulliSubsetMean P q (fun A => c * f A) = c * bernoulliSubsetMean P q f := by
  simp only [bernoulliSubsetMean, mul_sum, mul_left_comm]

/-- A finite sum commutes with Bernoulli expectation.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem sum {ι : Type*} (P : Finset ℕ) (q : ℕ → ℝ) (T : Finset ι) (f : ι → Finset ℕ → ℝ) :
    bernoulliSubsetMean P q (fun A => ∑ i ∈ T, f i A) =
      ∑ i ∈ T, bernoulliSubsetMean P q (f i) := by
  simp only [bernoulliSubsetMean, mul_sum]
  exact Finset.sum_comm

/-- Every Bernoulli configuration has nonnegative mass.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem mass_nonneg (hq : ∀ p ∈ P, q p ∈ Set.Icc (0 : ℝ) 1) (A : Finset ℕ) :
    0 ≤ bernoulliSubsetMass P q A := by
  refine Finset.prod_nonneg fun p hp => ?_
  split_ifs
  · exact (hq p hp).1
  · exact sub_nonneg.mpr (hq p hp).2

/-- The Bernoulli expectation is monotone for admissible probabilities.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem mono (hq : ∀ p ∈ P, q p ∈ Set.Icc (0 : ℝ) 1) {f g : Finset ℕ → ℝ}
    (h : ∀ A ⊆ P, f A ≤ g A) : bernoulliSubsetMean P q f ≤ bernoulliSubsetMean P q g :=
  sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (h A (mem_powerset.mp hA)) (mass_nonneg hq A)

/-- The absolute expectation is bounded by the expectation of the absolute value.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem abs_le (hq : ∀ p ∈ P, q p ∈ Set.Icc (0 : ℝ) 1) (f : Finset ℕ → ℝ) :
    |bernoulliSubsetMean P q f| ≤ bernoulliSubsetMean P q (fun A => |f A|) := by
  unfold bernoulliSubsetMean
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun A _ => by rw [abs_mul, abs_of_nonneg (mass_nonneg hq A)])

/-- Condition on the two possible values of a newly added coordinate.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem split_coordinate {p : ℕ} (hp : p ∉ P) (f : Finset ℕ → ℝ) :
    bernoulliSubsetMean (insert p P) q f =
      (1 - q p) * bernoulliSubsetMean P q f +
        q p * bernoulliSubsetMean P q (fun A => f (insert p A)) := by
  have hdisj : Disjoint P.powerset (P.powerset.image (insert p)) := by
    refine disjoint_left.mpr fun A hA hImage => ?_
    obtain ⟨B, _, rfl⟩ := mem_image.mp hImage
    exact hp ((mem_powerset.mp hA) (mem_insert_self _ _))
  have hinj : Set.InjOn (insert p) (P.powerset : Set (Finset ℕ)) := by
    intro A hA B hB h
    simpa only [erase_insert (notMem_of_mem_powerset_of_notMem hA hp),
      erase_insert (notMem_of_mem_powerset_of_notMem hB hp)] using
      congrArg (fun C : Finset ℕ => C.erase p) h
  have hmass (A : Finset ℕ) :
      bernoulliSubsetMass P q (insert p A) = bernoulliSubsetMass P q A :=
    prod_congr rfl fun a ha => by simp [mem_insert, show a ≠ p from fun h => hp (h ▸ ha)]
  simp only [bernoulliSubsetMean]
  rw [powerset_insert, sum_union hdisj, sum_image hinj, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun A hA => ?_
    rw [bernoulliSubsetMass, prod_insert hp, if_neg (notMem_of_mem_powerset_of_notMem hA hp)]
    rw [mul_assoc]
    rfl
  · refine sum_congr rfl fun A _ => ?_
    rw [bernoulliSubsetMass, prod_insert hp, if_pos (mem_insert_self p A)]
    change (q p * bernoulliSubsetMass P q (insert p A)) * _ = _
    rw [hmass, mul_assoc]

/-- Expectations of products of coordinate functions factor over the Bernoulli coordinates.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem factor (P : Finset ℕ) (q : ℕ → ℝ) (f : ℕ → Bool → ℝ) :
    bernoulliSubsetMean P q (fun A => ∏ p ∈ P, if p ∈ A then f p true else f p false) =
      ∏ p ∈ P, ((1 - q p) * f p false + q p * f p true) := by
  induction P using Finset.induction_on with
  | empty => simp [bernoulliSubsetMean, bernoulliSubsetMass]
  | @insert p P hp ih =>
    rw [split_coordinate hp]
    have hfirst :
        bernoulliSubsetMean P q (fun A => ∏ i ∈ insert p P,
          if i ∈ A then f i true else f i false) =
        f p false * bernoulliSubsetMean P q (fun A => ∏ i ∈ P,
          if i ∈ A then f i true else f i false) := by
      rw [← const_mul]
      exact congr fun A hA => by rw [prod_insert hp, if_neg (fun h => hp (hA h))]
    have hsecond :
        bernoulliSubsetMean P q (fun A => ∏ i ∈ insert p P,
          if i ∈ insert p A then f i true else f i false) =
        f p true * bernoulliSubsetMean P q (fun A => ∏ i ∈ P,
          if i ∈ A then f i true else f i false) := by
      rw [← const_mul]
      refine congr fun A _ => ?_
      rw [prod_insert hp, if_pos (mem_insert_self p A)]
      congr 1
      exact prod_congr rfl fun a ha => by
        simp [mem_insert, show a ≠ p from fun h => hp (h ▸ ha)]
    rw [hfirst, hsecond, prod_insert hp, ← ih]
    ring

/-- The Bernoulli product mass sums to one.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem const (P : Finset ℕ) (q : ℕ → ℝ) (c : ℝ) :
    bernoulliSubsetMean P q (fun _ => c) = c := by
  have hone : bernoulliSubsetMean P q (fun _ => 1) = 1 := by
    simpa using factor P q (fun _ _ => 1)
  simpa only [mul_one, hone] using const_mul P q c (fun _ => 1)

end BernoulliSubsetMean

/-- The value of the Bernoulli coordinate indexed by a prime.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
def bernoulliSubsetIndicator (p : ℕ) (A : Finset ℕ) : ℝ :=
  if p ∈ A then 1 else 0

private theorem prod_binary {ι : Type*} (T : Finset ι) (b : ι → Prop) [DecidablePred b] :
    (∏ i ∈ T, if b i then (1 : ℝ) else 0) = if ∀ i ∈ T, b i then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => if_pos (h i hi)
  · push Not at h
    obtain ⟨i, hi, hn⟩ := h
    exact prod_eq_zero hi (if_neg hn)

/-- The probability that all coordinates from a prescribed subset are one.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
theorem bernoulliSubsetMean_all_present {P R : Finset ℕ} (hR : R ⊆ P) (q : ℕ → ℝ) :
    bernoulliSubsetMean P q (fun A => if R ⊆ A then 1 else 0) = ∏ p ∈ R, q p := by
  classical
  have hfactor := BernoulliSubsetMean.factor P q (fun p b => if p ∈ R ∧ b = false then 0 else 1)
  calc
    bernoulliSubsetMean P q (fun A => if R ⊆ A then 1 else 0) =
        bernoulliSubsetMean P q (fun A => ∏ p ∈ P,
          if p ∈ A then (if p ∈ R ∧ true = false then 0 else 1)
          else (if p ∈ R ∧ false = false then 0 else 1)) := by
      refine BernoulliSubsetMean.congr fun A _ => ?_
      simp only [Bool.true_eq_false, and_false, if_false, and_true]
      have heq (p : ℕ) : (if p ∈ A then (1 : ℝ) else if p ∈ R then 0 else 1) =
          if p ∈ R → p ∈ A then 1 else 0 := by split_ifs <;> tauto
      simp_rw [heq, prod_binary]
      congr 1
      exact propext ⟨fun h p _ hp => h hp, fun h p hp => h p (hR hp) hp⟩
    _ = ∏ p ∈ R, q p := by
      rw [hfactor]
      have heq (p : ℕ) :
          (1 - q p) * (if p ∈ R ∧ false = false then 0 else 1) +
            q p * (if p ∈ R ∧ true = false then 0 else 1) =
              if p ∈ R then q p else 1 := by
        by_cases h : p ∈ R <;> norm_num [h]
      calc
        _ = ∏ p ∈ P, if p ∈ R then q p else 1 := prod_congr rfl fun p _ => heq p
        _ = ∏ p ∈ P.filter (· ∈ R), q p := (prod_filter _ _).symm
        _ = ∏ p ∈ R, q p := by
          congr 1
          ext p
          simp only [mem_filter]
          exact ⟨And.right, fun hp => ⟨hR hp, hp⟩⟩

/-- The arithmetic and independent joint indicator products differ in expectation by at most
one rounding unit, including repetitions of a prime among the coordinates.
Math Workspace anchor: h-ba81f2ea17e7261e -/
theorem primeDivisor_joint_indicator_comparison {ι : Type*} {N : ℕ} (hN : 0 < N)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (T : Finset ι) (J : ι → ℕ)
    (hJ : ∀ i ∈ T, J i ∈ P) :
    |uniformNatMean N (fun n => ∏ i ∈ T, divisorIndicator (J i) n) -
      bernoulliSubsetMean P (fun p => 1 / (p : ℝ))
        (fun A => ∏ i ∈ T, bernoulliSubsetIndicator (J i) A)| ≤ 1 / (N : ℝ) := by
  classical
  let R := T.image J
  let d := ∏ p ∈ R, p
  have hR : R ⊆ P := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hJ i hi
  have hprime (p : ℕ) (hp : p ∈ R) : Nat.Prime p := hP p (hR hp)
  have hd : 0 < d := Finset.prod_pos fun p hp => (hprime p hp).pos
  have hdiv (n : ℕ) : (d ∣ n) ↔ ∀ i ∈ T, J i ∣ n := by
    constructor
    · intro hn i hi
      exact dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) (mem_image_of_mem J hi)) hn
    · intro hn
      have hRdiv : ∀ p ∈ R, p ∣ n := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
        exact hn i hi
      have hprod (S : Finset ℕ) (hS : S ⊆ R) : (∏ p ∈ S, p) ∣ n := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hp ih =>
          have hSp : S ⊆ R := (subset_insert p S).trans hS
          have hpp := hprime p (hS (mem_insert_self p S))
          have hcop : p.Coprime (∏ a ∈ S, a) := by
            rw [hpp.coprime_iff_not_dvd, hpp.prime.dvd_finset_prod_iff]
            rintro ⟨a, ha, hdvd⟩
            exact hp ((Nat.prime_dvd_prime_iff_eq hpp (hprime a (hSp ha))).mp hdvd ▸ ha)
          rw [prod_insert hp]
          exact hcop.mul_dvd_of_dvd_of_dvd (hRdiv p (hS (mem_insert_self p S))) (ih hSp)
      exact hprod R subset_rfl
  have harith :
      uniformNatMean N (fun n => ∏ i ∈ T, divisorIndicator (J i) n) =
        uniformNatMean N (divisorIndicator d) := by
    refine UniformNatMean.congr fun n _ => ?_
    simp only [divisorIndicator, prod_binary, hdiv]
  have hind :
      bernoulliSubsetMean P (fun p => 1 / (p : ℝ))
        (fun A => ∏ i ∈ T, bernoulliSubsetIndicator (J i) A) = 1 / (d : ℝ) := by
    have hcontains (A : Finset ℕ) : (∀ i ∈ T, J i ∈ A) ↔ R ⊆ A := by
      constructor
      · intro h p hp
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
        exact h i hi
      · exact fun h i hi => h (mem_image_of_mem J hi)
    simp_rw [bernoulliSubsetIndicator, prod_binary, hcontains, bernoulliSubsetMean_all_present hR]
    simp [d, Nat.cast_prod]
  rw [harith, hind]
  exact uniformNatMean_divisorIndicator_abs_error hN hd

/-- The truncated number of distinct prime factors of a sample integer.
Math Workspace anchor: h-c32287f41b674364 -/
def truncatedPrimeDivisorCount (z : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ primesUpToReal z, divisorIndicator p n

/-- The variance of the independent sum with success probabilities equal to prime reciprocals.
Math Workspace anchor: h-c32287f41b674364 -/
def truncatedPrimeDivisorVariance (z : ℝ) : ℝ :=
  ∑ p ∈ primesUpToReal z, (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))

/-- The centered comparison variable in the Bernoulli product model.
Math Workspace anchor: h-c7eb4c764d5bc7ed -/
def centeredBernoulliPrimeDivisorCount (z : ℝ) (A : Finset ℕ) : ℝ :=
  ∑ p ∈ primesUpToReal z, (bernoulliSubsetIndicator p A - 1 / (p : ℝ))


private theorem primeDivisor_joint_centered_comparison {ι : Type*} [DecidableEq ι]
    {N : ℕ} (hN : 0 < N) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (T : Finset ι) (J : ι → ℕ) (hJ : ∀ i ∈ T, J i ∈ P) :
    |uniformNatMean N (fun n => ∏ i ∈ T, (divisorIndicator (J i) n - 1 / (J i : ℝ))) -
      bernoulliSubsetMean P (fun p => 1 / (p : ℝ))
        (fun A => ∏ i ∈ T, (bernoulliSubsetIndicator (J i) A - 1 / (J i : ℝ)))| ≤
        (2 : ℝ) ^ T.card / (N : ℝ) := by
  let c (R : Finset ι) : ℝ := ∏ i ∈ T \ R, -(1 / (J i : ℝ))
  let u (R : Finset ι) (n : ℕ) : ℝ := ∏ i ∈ R, divisorIndicator (J i) n
  let b (R : Finset ι) (A : Finset ℕ) : ℝ := ∏ i ∈ R, bernoulliSubsetIndicator (J i) A
  let q (p : ℕ) : ℝ := 1 / (p : ℝ)
  have hu (n : ℕ) : (∏ i ∈ T, (divisorIndicator (J i) n - 1 / (J i : ℝ))) =
      ∑ R ∈ T.powerset, c R * u R n := by
    simp only [sub_eq_add_neg, prod_add, c, u, mul_comm]
  have hb (A : Finset ℕ) : (∏ i ∈ T, (bernoulliSubsetIndicator (J i) A - 1 / (J i : ℝ))) =
      ∑ R ∈ T.powerset, c R * b R A := by
    simp only [sub_eq_add_neg, prod_add, c, b, mul_comm]
  simp_rw [hu, hb]
  rw [UniformNatMean.sum, BernoulliSubsetMean.sum]
  simp_rw [UniformNatMean.const_mul, BernoulliSubsetMean.const_mul, ← Finset.sum_sub_distrib,
    ← mul_sub]
  calc
    _ ≤ ∑ R ∈ T.powerset,
        |c R * (uniformNatMean N (u R) - bernoulliSubsetMean P q (b R))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _R ∈ T.powerset, (1 / (N : ℝ)) := by
      refine sum_le_sum fun R hR => ?_
      have hc : |c R| ≤ 1 := by
        dsimp only [c]
        rw [abs_prod]
        refine prod_le_one (fun _ _ => abs_nonneg _) fun i hi => ?_
        rw [abs_neg, abs_of_nonneg (by positivity)]
        exact (reciprocal_prime_le_half (hP _ (hJ i (mem_sdiff.mp hi).1))).trans (by norm_num)
      have h := primeDivisor_joint_indicator_comparison hN hP R J
        (fun i hi => hJ i (mem_powerset.mp hR hi))
      rw [abs_mul]
      calc
        _ ≤ 1 * |uniformNatMean N (u R) - bernoulliSubsetMean P q (b R)| :=
          mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ ≤ _ := by simpa [q, u, b] using h
    _ = _ := by simp [div_eq_mul_inv]

/-- The fixed-moment error before replacing the number of prime coordinates by the cutoff.
Math Workspace anchor: h-ba81f2ea17e7261e -/
theorem primeDivisor_centered_moment_comparison {N : ℕ} (hN : 0 < N)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (m : ℕ) :
    |uniformNatMean N (fun n => (∑ p ∈ P, (divisorIndicator p n - 1 / (p : ℝ))) ^ m) -
      bernoulliSubsetMean P (fun p => 1 / (p : ℝ))
        (fun A => (∑ p ∈ P, (bernoulliSubsetIndicator p A - 1 / (p : ℝ))) ^ m)| ≤
        (2 : ℝ) ^ m * (P.card : ℝ) ^ m / (N : ℝ) := by
  classical
  let T := Fintype.piFinset (fun _ : Fin m => P)
  simp_rw [Finset.sum_pow' _ _ m]
  change |uniformNatMean N (fun n => ∑ J ∈ T, ∏ i, (divisorIndicator (J i) n - 1 / (J i : ℝ))) -
    bernoulliSubsetMean P (fun p => 1 / (p : ℝ))
      (fun A => ∑ J ∈ T, ∏ i, (bernoulliSubsetIndicator (J i) A - 1 / (J i : ℝ)))| ≤ _
  rw [UniformNatMean.sum, BernoulliSubsetMean.sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _J ∈ T, (2 : ℝ) ^ m / (N : ℝ) := by
      refine sum_le_sum fun J hJ => ?_
      simpa only [card_univ, Fintype.card_fin] using
        primeDivisor_joint_centered_comparison hN hP (univ : Finset (Fin m)) J
          (fun i _ => Fintype.mem_piFinset.mp hJ i)
    _ = _ := by simp [T, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- Equation (10.1), with the arithmetic sample and the independent model both explicit.
Math Workspace anchor: h-ba81f2ea17e7261e -/
theorem truncatedPrimeDivisor_moment_comparison {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : 0 ≤ z)
    (m : ℕ) :
    |uniformNatMean N (fun n => (truncatedPrimeDivisorCount z n - primeReciprocalPrefix z) ^ m) -
      bernoulliSubsetMean (primesUpToReal z) (fun p => 1 / (p : ℝ))
        (fun A => centeredBernoulliPrimeDivisorCount z A ^ m)| ≤
        (2 : ℝ) ^ m * z ^ m / (N : ℝ) := by
  have hcard : ((primesUpToReal z).card : ℝ) ≤ z := by
    have h : (primesUpToReal z).card ≤ ⌊z⌋₊ := by
      simpa [primesUpToReal] using card_filter_le (s := Ioc 0 ⌊z⌋₊) (p := Nat.Prime)
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hz)
  simp only [truncatedPrimeDivisorCount, primeReciprocalPrefix, ← sum_sub_distrib,
    centeredBernoulliPrimeDivisorCount]
  refine (primeDivisor_centered_moment_comparison hN
    (fun _ hp => (mem_primesUpToReal.mp hp).1) m).trans ?_
  gcongr

end

end MathLibrary.ClassicalNumberTheory
