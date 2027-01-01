import MathLibrary.ApproximationTheory.PrimeLatticeRMSAsymptotic

namespace MathLibrary.ApproximationTheory.PrimeLatticeExerciseOne
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeRMSAsymptotic
open scoped Classical BigOperators
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_generator_counts :
    Fintype.card (Fin 2 → ZMod 5)=25 ∧ Fintype.card (lPrimeGenerator 5 2)=24 := by
  constructor
  · rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]; norm_num
  · rw [l_prime_generator_card]; norm_num

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_kernel_counts (k : lFrequency 2) (hk : ¬∀ i,(5:ℤ)∣k i) :
    Nat.card (LinearMap.ker (lPrimeDot 5 k))=5 ∧
      Fintype.card (lPrimeCollisionEvent (p:=5) k)=4 := by
  constructor
  · rw [l_prime_kernel_card k hk]; norm_num
  · rw [l_prime_event_card_nondivisible k hk]; norm_num

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_q : lPrimeQ 5 2=1/6 := by
  norm_num [lPrimeQ]

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_probability (k : lFrequency 2) :
    lPrimeCollisionProbability (p:=5) (by decide : 0<2) k =
      if ∀ i,(5:ℤ)∣k i then 1 else 1/6 := by
  rw [l_prime_collision_probability,l_ex80_1_q,Nat.cast_ofNat]

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_min_smooth :
    lPrimeMinSmooth (by decide : 0<2) (fun _ : Fin 2 => (1:ℝ))=1 := by
  obtain ⟨i,hi⟩ := (l_prime_min_spec (by decide : 0<2) (fun _ : Fin 2 => (1:ℝ))).1
  exact hi.symm

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_power : (5:ℝ)^(-(2*(1:ℝ)))=1/25 := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤5),
    show (2:ℝ)*1=(2:ℕ) by norm_num,Real.rpow_natCast]; norm_num

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_weight_lower {k : lFrequency 2} (hk : k≠0)
    (hdiv : ∀ i,(5:ℤ)∣k i) : 25≤lWeight (fun _ : Fin 2 => (1:ℝ)) k := by
  have H := l_prime_divisible_inv_bound (p:=5) (by decide : 0<2)
    (s:=fun _ : Fin 2 => (1:ℝ)) (show ∀ i : Fin 2, (1:ℝ)/2<1 from fun _=>by norm_num) hk hdiv
  rw [l_ex80_1_min_smooth,Nat.cast_ofNat,l_ex80_1_power] at H
  apply (inv_le_inv₀ (l_weight_pos _ k) (by norm_num : (0:ℝ)<25)).mp
  simpa only [one_div] using H

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_weight_attained :
    ∃ k : lFrequency 2, k≠0 ∧ (∀ i,(5:ℤ)∣k i) ∧
      lWeight (fun _ : Fin 2 => (1:ℝ)) k=25 := by
  refine ⟨Pi.single (0:Fin 2) (5:ℤ),l_prime_axis_nonzero _ (by norm_num),?_,?_⟩
  · intro i
    by_cases hi : i=0
    · subst i
      simpa only [Pi.single_eq_same] using (dvd_refl (5:ℤ))
    · rw [Pi.single_eq_of_ne hi]
      exact dvd_zero _
  · rw [l_prime_axis_weight]
    unfold lFactor
    rw [show (2:ℝ)*1=(2:ℕ) by norm_num,Real.rpow_natCast]; norm_num

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_bound :
    lPrimeWorstBound 5 (by decide : 0<2) (fun _ : Fin 2 => (1:ℝ))=1/6 := by
  rw [lPrimeWorstBound,l_ex80_1_q,l_ex80_1_min_smooth,Nat.cast_ofNat,l_ex80_1_power,max_eq_left (by norm_num : (1:ℝ)/25≤1/6)]

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_worst_square :
    lPrimeWorstRisk (p:=5) (by decide : 0<2) (fun _ : Fin 2 => (1:ℝ))=1/6 := by
  rw [l_prime_worst_risk_exact (by decide : 0<2) (show ∀ i : Fin 2, (1:ℝ)/2<1 from fun _=>by norm_num),
    l_ex80_1_q,l_ex80_1_min_smooth,Nat.cast_ofNat,l_ex80_1_power,max_eq_left (by norm_num : (1:ℝ)/25≤1/6)]

/-- Math Workspace anchor: h-343a16a7bf2d7c60 -/
theorem l_ex80_1_worst_rms :
    lPrimeWorstRMS (p:=5) (by decide : 0<2) (fun _ : Fin 2 => (1:ℝ))=1/Real.sqrt 6 := by
  rw [l_prime_worst_rms_eq (by decide : 0<2) (show ∀ i : Fin 2, (1:ℝ)/2<1 from fun _=>by norm_num),
    l_ex80_1_bound,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]

end
end MathLibrary.ApproximationTheory.PrimeLatticeExerciseOne
