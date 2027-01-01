import MathLibrary.AnalyticCombinatorics.EwensFixedPointLimit

namespace MathLibrary.AnalyticCombinatorics
open Finset
open scoped Classical
noncomputable section

/-- Actual native distribution expectation of a marked full profile.
Math Workspace anchor: h-f03b781008ce14e9 -/
def ewensActualMarkedMoment (n : ℕ) (θ : ℝ) (hθ : 0<θ) (k : ℕ →₀ ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*
    (cycleFactorialProduct (cycleProfile σ) k:ℝ)

/-- Transfer a genuine uniform tilted moment to the native Ewens PMF.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensActualMarkedMoment_eq (n : ℕ) (θ : ℝ) (hθ : 0<θ) (k : ℕ →₀ ℕ) :
    ewensActualMarkedMoment n θ hθ k =
      ewensTiltedMoment n θ k*(n.factorial:ℝ)/ewensTotalWeight n θ := by
  rw [ewensTiltedMoment_actual,div_mul_cancel₀ _ (by positivity)]
  unfold ewensActualMarkedMoment
  simp_rw [ewensPermutationPMF_real]
  rw [sum_div]
  apply sum_congr rfl
  intro σ _
  ring

/-- The actual marked order-one moment is literally the circle count.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensMarked_one (m : ℕ →₀ ℕ) (j : ℕ) :
    cycleFactorialProduct m (Finsupp.single j 1)=m j := by
  change (Finsupp.single j 1).prod (fun a b => (m a).descFactorial b)=_
  rw [Finsupp.prod_single_index (h := fun a b : ℕ => (m a).descFactorial b) (Nat.descFactorial_zero _),
    Nat.descFactorial_one]

/-- The two distinct marked orders are the actual product C_1 C_2.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensMarked_one_two (m : ℕ →₀ ℕ) :
    cycleFactorialProduct m (Finsupp.single 1 1+Finsupp.single 2 1)=m 1*m 2 := by
  rw [cycleFactorialProduct_add_order,ewensMarked_one]
  simp [Finsupp.tsub_apply,mul_comm]

/-- Normalized tilted scalar times the factorial ratio is the actual R_n(s).
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensRatio_normalize (n s : ℕ) (θ : ℝ) (hθ : 0<θ) (hs : s≤n) :
    (ewensTotalWeight (n-s) θ/((n-s).factorial:ℝ))*(n.factorial:ℝ)/ewensTotalWeight n θ =
      ewensFixedRatio n s θ := by
  rw [ewensFixedRatio,if_pos hs]
  have h := congrArg (fun a : ℕ => (a:ℝ)) (Nat.factorial_mul_descFactorial hs)
  push_cast at h
  rw [←h]
  have h1 : ((n-s).factorial:ℝ)≠0 := by positivity
  have h2 : ewensTotalWeight n θ≠0 := (ewensTotalWeight_pos n θ hθ).ne'
  field_simp

/-- The exact actual expectation of length-j circles.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensShortCount_mean (n j : ℕ) (θ : ℝ) (hθ : 0<θ) (hj : 0<j) (hjn : j≤n) :
    (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*(cycleProfile σ j:ℝ)) =
      θ/(j:ℝ)*ewensFixedRatio n j θ := by
  have h := ewensActualMarkedMoment_eq n θ hθ (Finsupp.single j 1)
  unfold ewensActualMarkedMoment at h
  simp_rw [ewensMarked_one] at h
  rw [←zero_add (Finsupp.single j 1),ewensTiltedMoment_remove n j θ hj hjn,
    ewensTiltedMoment_zero] at h
  rw [h,←ewensRatio_normalize n j θ hθ hjn]
  ring

/-- The exact genuine mixed first moment for the two different lengths.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensShortCount_mixed (n : ℕ) (θ : ℝ) (hθ : 0<θ) (hn : 3≤n) :
    (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*
      (cycleProfile σ 1:ℝ)*(cycleProfile σ 2:ℝ)) =
      θ^2/2*ewensFixedRatio n 3 θ := by
  have h := ewensActualMarkedMoment_eq n θ hθ (Finsupp.single 1 1+Finsupp.single 2 1)
  unfold ewensActualMarkedMoment at h
  simp_rw [ewensMarked_one_two,Nat.cast_mul] at h
  rw [ewensTiltedMoment_remove n 2 θ (by decide) (by omega),←zero_add (Finsupp.single 1 1),
    ewensTiltedMoment_remove (n-2) 1 θ (by decide) (by omega),ewensTiltedMoment_zero,
    show n-2-1=n-3 by omega] at h
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*
      ((cycleProfile σ 1:ℝ)*(cycleProfile σ 2:ℝ)) := by
        apply sum_congr rfl
        intro σ _
        ring
    _ = _ := by
      rw [h,←ewensRatio_normalize n 3 θ hθ hn]
      ring

/-- Actual finite covariance for the two circle counts, under native PMF.
Math Workspace anchor: h-f03b781008ce14e9 -/
def ewensShortCovariance (n : ℕ) (θ : ℝ) (hθ : 0<θ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*
      (cycleProfile σ 1:ℝ)*(cycleProfile σ 2:ℝ)) -
    (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*(cycleProfile σ 1:ℝ)) *
    (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*(cycleProfile σ 2:ℝ))

/-- Both exact source covariance formulas, in particular the relative factor.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensShortCovariance_formula (n : ℕ) (θ : ℝ) (hθ : 0<θ) (hn : 3≤n) :
    ewensShortCovariance n θ hθ =
      θ^2/2*(ewensFixedRatio n 3 θ-ewensFixedRatio n 1 θ*ewensFixedRatio n 2 θ) ∧
    ewensShortCovariance n θ hθ =
      θ^2/2*ewensFixedRatio n 2 θ*
        (((n:ℝ)-2)/((n:ℝ)+θ-3)-(n:ℝ)/((n:ℝ)+θ-1)) := by
  have h : ewensShortCovariance n θ hθ =
      θ^2/2*(ewensFixedRatio n 3 θ-ewensFixedRatio n 1 θ*ewensFixedRatio n 2 θ) := by
    rw [ewensShortCovariance,ewensShortCount_mixed n θ hθ hn,
      ewensShortCount_mean n 1 θ hθ (by decide) (by omega),
      ewensShortCount_mean n 2 θ hθ (by decide) (by omega)]
    norm_num
    ring
  refine ⟨h,?_⟩
  have h1 : ewensFixedRatio n 1 θ=(n:ℝ)/((n:ℝ)+θ-1) := by
    rw [ewensFixedRatio_product n 1 θ hθ (by omega),prod_range_one]
    simp only [Nat.sub_zero,Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
    congr 1
    ring
  have h3 : ewensFixedRatio n 3 θ=ewensFixedRatio n 2 θ*((n:ℝ)-2)/((n:ℝ)+θ-3) := by
    rw [ewensFixedRatio_product n 3 θ hθ hn,prod_range_succ,
      ←ewensFixedRatio_product n 2 θ hθ (by omega)]
    simp only [Nat.cast_sub (show 2≤n by omega),Nat.cast_sub (show 1≤n-2 by omega),Nat.cast_ofNat,Nat.cast_one]
    have he : θ+((n:ℝ)-2-1)=(n:ℝ)+θ-3 := by ring
    rw [he]
    ring
  rw [h,h1,h3]
  ring

/-- Genuine strictly positive factor R_n(2) throughout the source range.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensShortRatio_two_pos (n : ℕ) (θ : ℝ) (hθ : 0<θ) (hn : 3≤n) :
    0<ewensFixedRatio n 2 θ := by
  rw [ewensFixedRatio,if_pos (show 2≤n by omega)]
  have h : 0<n.descFactorial 2 := Nat.descFactorial_pos.mpr (by omega)
  exact div_pos (mul_pos (by exact_mod_cast h) (ewensTotalWeight_pos _ θ hθ))
    (ewensTotalWeight_pos _ θ hθ)

/-- Covariance expressed as a strictly positive factor times 1−θ.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensShortCovariance_sign_factor (n : ℕ) (θ : ℝ) (hθ : 0<θ) (hn : 3≤n) :
    ewensShortCovariance n θ hθ =
      (θ^2*ewensFixedRatio n 2 θ/(((n:ℝ)+θ-3)*((n:ℝ)+θ-1)))*(1-θ) := by
  rw [(ewensShortCovariance_formula n θ hθ hn).2]
  have hc : (3:ℝ)≤n := by exact_mod_cast hn
  have h1 : 0<(n:ℝ)+θ-3 := by linarith
  have h2 : 0<(n:ℝ)+θ-1 := by linarith
  field_simp
  ring

/-- Full positive, zero, negative trichotomy, including the iff statements.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensShortCovariance_sign (n : ℕ) (θ : ℝ) (hθ : 0<θ) (hn : 3≤n) :
    (0<ewensShortCovariance n θ hθ ↔ θ<1) ∧
    (ewensShortCovariance n θ hθ=0 ↔ θ=1) ∧
    (ewensShortCovariance n θ hθ<0 ↔ 1<θ) := by
  rw [ewensShortCovariance_sign_factor n θ hθ hn]
  have hc : (3:ℝ)≤n := by exact_mod_cast hn
  have h1 : 0<(n:ℝ)+θ-3 := by linarith
  have h2 : 0<(n:ℝ)+θ-1 := by linarith
  have hp : 0<θ^2*ewensFixedRatio n 2 θ/(((n:ℝ)+θ-3)*((n:ℝ)+θ-1)) :=
    div_pos (mul_pos (pow_pos hθ _) (ewensShortRatio_two_pos n θ hθ hn)) (mul_pos h1 h2)
  rw [mul_pos_iff_of_pos_left hp,mul_eq_zero,mul_neg_iff]
  simp [hp,hp.ne',not_lt_of_ge hp.le,sub_pos,sub_neg,eq_comm]
  constructor
  · intro hz
    linarith
  · intro hz
    linarith

/-- Actual finite event probability for a test of a full circle profile.
Math Workspace anchor: h-f03b781008ce14e9 -/
def ewensProfileEventProbability (n : ℕ) (θ : ℝ) (hθ : 0<θ) (P : (ℕ →₀ ℕ) → Prop) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), if P (cycleProfile σ) then (ewensPermutationPMF n θ hθ σ).toReal else 0

/-- A feasible profile with the desired property gives strictly positive
actual event probability (not merely a symbolic possible count).
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensProfileEvent_pos (n : ℕ) (θ : ℝ) (hθ : 0<θ) (P : (ℕ →₀ ℕ) → Prop)
    (m : ℕ →₀ ℕ) (hm : m∈feasibleCycleProfiles n) (hP : P m) :
    0<ewensProfileEventProbability n θ hθ P := by
  unfold feasibleCycleProfiles at hm
  obtain ⟨σ,hσ,he⟩ := mem_image.mp hm
  unfold ewensProfileEventProbability
  have hpos : 0<(if P (cycleProfile σ) then (ewensPermutationPMF n θ hθ σ).toReal else 0) := by
    rw [he,if_pos hP,ewensPermutationPMF_real]
    exact div_pos (pow_pos hθ _) (ewensTotalWeight_pos n θ hθ)
  exact sum_pos' (fun τ _ => by split_ifs <;> positivity) ⟨σ,mem_univ _,hpos⟩

/-- Three fixed points and one two-cycle cannot coexist on three labels.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensThree_fixed_two_incompatible (σ : Equiv.Perm (Fin 3)) :
    ¬ (cycleProfile σ 1=3 ∧ cycleProfile σ 2=1) := by
  rintro ⟨h1,h2⟩
  have hle : Finsupp.single 1 3 + Finsupp.single 2 1≤cycleProfile σ := by
    intro j
    by_cases h : j=1
    · subst j
      simp [Finsupp.add_apply,h1]
    · by_cases hh : j=2
      · subst j
        simp [Finsupp.add_apply,h2]
      · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne hh]
        simp
  have h := cycleProfileWeight_mono hle
  rw [cycleProfileWeight_add,cycleProfileWeight_single_general,cycleProfileWeight_single_general,
    cycleProfileWeight_actual,Fintype.card_fin] at h
  norm_num at h

/-- Uniform θ=1 has covariance zero yet two actual positive-probability
marginal events with empty intersection, so finite independence is false.
Math Workspace anchor: h-f03b781008ce14e9 -/
theorem ewensThree_zero_cov_not_independent :
    ewensShortCovariance 3 1 (by norm_num)=0 ∧
    0<ewensProfileEventProbability 3 1 (by norm_num) (fun m => m 1=3) ∧
    0<ewensProfileEventProbability 3 1 (by norm_num) (fun m => m 2=1) ∧
    ewensProfileEventProbability 3 1 (by norm_num) (fun m => m 1=3 ∧ m 2=1)=0 := by
  refine ⟨(ewensShortCovariance_sign 3 1 (by norm_num) (by decide)).2.1.mpr rfl,?_,?_,?_⟩
  · apply ewensProfileEvent_pos 3 1 (by norm_num) _ (Finsupp.single 1 3)
    · rw [feasibleCycleProfiles_iff,cycleProfileWeight_single_general]
      norm_num
    · simp
  · apply ewensProfileEvent_pos 3 1 (by norm_num) _ (Finsupp.single 1 1+Finsupp.single 2 1)
    · rw [feasibleCycleProfiles_iff,cycleProfileWeight_add,cycleProfileWeight_single_general,cycleProfileWeight_single_general]
      norm_num [Finsupp.add_apply]
    · simp [Finsupp.add_apply]
  · unfold ewensProfileEventProbability
    simp_rw [if_neg (ewensThree_fixed_two_incompatible _)]
    simp
end
end MathLibrary.AnalyticCombinatorics
