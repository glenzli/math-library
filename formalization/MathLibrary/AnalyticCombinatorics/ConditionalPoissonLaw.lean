import MathLibrary.AnalyticCombinatorics.DegreeTwoMeanRate

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter
open scoped Classical Topology ENNReal
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
def actualWordOccupancy (n m : ℕ) (f : Fin m→Fin n) (i : Fin n) : ℕ :=
  (univ.filter (fun r : Fin m => f r=i)).card

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem actualWordOccupancy_sum (n m : ℕ) (f : Fin m→Fin n) :
    ∑ i : Fin n, actualWordOccupancy n m f i=m := by
  unfold actualWordOccupancy
  simp_rw [card_eq_sum_ones]
  rw [sum_fiberwise]
  simp

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
def actualWordExponent (n m : ℕ) (f : Fin m→Fin n) : Fin n→₀ℕ :=
  Finsupp.indicator univ (fun i _ => actualWordOccupancy n m f i)

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem actualWordExponent_apply (n m : ℕ) (f : Fin m→Fin n) (i : Fin n) :
    actualWordExponent n m f i=actualWordOccupancy n m f i := by
  simp [actualWordExponent]

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem actualWordExponent_mem (n m : ℕ) (f : Fin m→Fin n) :
    actualWordExponent n m f∈finsuppAntidiag (univ : Finset (Fin n)) m := by
  rw [mem_finsuppAntidiag]
  exact ⟨by simp_rw [actualWordExponent_apply]; exact actualWordOccupancy_sum n m f,subset_univ _⟩

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
def wordOccupancyFiber (n m : ℕ) (l : Fin n→₀ℕ) : Finset (Fin m→Fin n) :=
  univ.filter (fun f => actualWordExponent n m f=l)

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem actualWord_weight_polynomial (n m : ℕ) :
    (∑ f : Fin m→Fin n,∏ v : Fin n,(MvPolynomial.X v : MvPolynomial (Fin n) ℕ)^(actualWordOccupancy n m f v))=
      (∑ v : Fin n,MvPolynomial.X v)^m := by
  have he (f : Fin m→Fin n) :
      (∏ v : Fin n,(MvPolynomial.X v : MvPolynomial (Fin n) ℕ)^(actualWordOccupancy n m f v))=
      ∏ i : Fin m,MvPolynomial.X (f i) := by
    simp_rw [actualWordOccupancy,←prod_const]
    exact Finset.prod_fiberwise' univ f MvPolynomial.X
  simp_rw [he]
  exact (Finset.sum_pow' (univ : Finset (Fin n)) MvPolynomial.X m).symm.trans (by simp)

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem wordOccupancyFiber_card (n m : ℕ) (l : Fin n→₀ℕ)
    (hl : l∈finsuppAntidiag (univ : Finset (Fin n)) m) :
    (wordOccupancyFiber n m l).card=m.factorial/(∏ i : Fin n,(l i).factorial) := by
  have h := congrArg (MvPolynomial.coeff l) (actualWord_weight_polynomial n m)
  rw [MvPolynomial.coeff_sum,MvPolynomial.coeff_sum_X_pow_of_fintype] at h
  simp_rw [MvPolynomial.coeff_prod_X_pow] at h
  change (∑ f : Fin m→Fin n, if l=actualWordExponent n m f then 1 else 0) = _ at h
  simp_rw [eq_comm (a:=l)] at h
  have hlSum : l.sum (fun _ k => k)=m := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (mem_finsuppAntidiag.mp hl).1
  rw [if_pos hlSum,Finsupp.multinomial_eq_of_support_subset (subset_univ _),Nat.multinomial,
    show ∑ i : Fin n,l i=m from (mem_finsuppAntidiag.mp hl).1] at h
  simp only [Nat.cast_id] at h
  rw [Finset.sum_boole] at h
  simpa [wordOccupancyFiber] using h

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem wordOccupancyFiber_card_sum (n m : ℕ) :
    ∑ l∈finsuppAntidiag (univ : Finset (Fin n)) m,(wordOccupancyFiber n m l).card=n^m := by
  unfold wordOccupancyFiber
  simp_rw [card_eq_sum_ones]
  rw [sum_fiberwise_of_maps_to (fun f _ => actualWordExponent_mem n m f)]
  simp

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
def wordOccupancyMass (n m : ℕ) (a : Fin n→ℕ) : ℝ :=
  ((wordOccupancyFiber n m (Finsupp.equivFunOnFinite.symm a)).card:ℝ)/(n:ℝ)^m

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
def actualPoissonTotalMass (n m : ℕ) : ℝ :=
  ∑' a : Fin n→ℕ, if (∑ i,a i)=m then jointPoissonMass n a else 0

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem wordOccupancyFiber_empty_of_sum_ne (n m : ℕ) (l : Fin n→₀ℕ)
    (hl : (∑ i,l i)≠m) : (wordOccupancyFiber n m l).card=0 := by
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro f hf
  have he : actualWordExponent n m f=l := (mem_filter.mp hf).2
  apply hl
  rw [←he]
  exact (mem_finsuppAntidiag.mp (actualWordExponent_mem n m f)).1

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem poissonMass_fiber_relation (n m : ℕ) (l : Fin n→₀ℕ)
    (hl : l∈finsuppAntidiag (univ : Finset (Fin n)) m) :
    jointPoissonMass n l=(Real.exp (-(n:ℝ))/(m.factorial:ℝ))*((wordOccupancyFiber n m l).card:ℝ) := by
  rw [jointPoissonMass_formula,wordOccupancyFiber_card n m l hl]
  have hdiv := Nat.prod_factorial_dvd_factorial_sum (univ : Finset (Fin n)) l
  rw [(mem_finsuppAntidiag.mp hl).1] at hdiv
  have hne : ((∏ i : Fin n,(l i).factorial:ℕ):ℝ)≠0 := by positivity
  rw [Nat.cast_div hdiv hne,Nat.cast_prod]
  have hfact : (m.factorial:ℝ)≠0 := by positivity
  field_simp

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem actualPoissonTotalMass_exact (n m : ℕ) :
    actualPoissonTotalMass n m=Real.exp (-(n:ℝ))*(n:ℝ)^m/(m.factorial:ℝ) := by
  rw [actualPoissonTotalMass,←(Finsupp.equivFunOnFinite (α:=Fin n) (M:=ℕ)).tsum_eq]
  change (∑' l : Fin n→₀ℕ, if (∑ i,l i)=m then jointPoissonMass n l else 0)=_
  rw [tsum_eq_sum (s:=finsuppAntidiag (univ : Finset (Fin n)) m) (by
    intro l hl
    have hh : (∑ i,l i)≠m := fun h => hl (mem_finsuppAntidiag.mpr ⟨h,subset_univ _⟩)
    exact if_neg hh)]
  have he (l : Fin n→₀ℕ) (hl : l∈finsuppAntidiag (univ : Finset (Fin n)) m) :
      (if (∑ i,l i)=m then jointPoissonMass n l else 0)=
        (Real.exp (-(n:ℝ))/(m.factorial:ℝ))*((wordOccupancyFiber n m l).card:ℝ) := by
    rw [if_pos (mem_finsuppAntidiag.mp hl).1,poissonMass_fiber_relation n m l hl]
  rw [sum_congr rfl he,←mul_sum,←Nat.cast_sum,wordOccupancyFiber_card_sum,Nat.cast_pow]
  ring

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem actualPoissonTotalMass_positive (n m : ℕ) (hn : 0<n) :
    0<actualPoissonTotalMass n m := by
  rw [actualPoissonTotalMass_exact]
  positivity

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
def conditionalPoissonOccupancyMass (n m : ℕ) (a : Fin n→ℕ) : ℝ :=
  if (∑ i,a i)=m then jointPoissonMass n a/actualPoissonTotalMass n m else 0

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem wordOccupancyMass_eq_conditionalPoisson (n m : ℕ) (hn : 0<n) (a : Fin n→ℕ) :
    wordOccupancyMass n m a=conditionalPoissonOccupancyMass n m a := by
  let l : Fin n→₀ℕ := Finsupp.equivFunOnFinite.symm a
  have hla : (l : Fin n→ℕ)=a := rfl
  by_cases hsum : (∑ i,a i)=m
  · have hl : l∈finsuppAntidiag (univ : Finset (Fin n)) m :=
      mem_finsuppAntidiag.mpr ⟨hsum,subset_univ _⟩
    rw [wordOccupancyMass,conditionalPoissonOccupancyMass,if_pos hsum,←hla,poissonMass_fiber_relation n m l hl,
      actualPoissonTotalMass_exact]
    change ((wordOccupancyFiber n m l).card:ℝ)/(n:ℝ)^m=_
    have hn0 : (n:ℝ)≠0 := by positivity
    have hf : (m.factorial:ℝ)≠0 := by positivity
    have he : Real.exp (-(n:ℝ))≠0 := Real.exp_ne_zero _
    field_simp
  · rw [wordOccupancyMass,conditionalPoissonOccupancyMass,if_neg hsum]
    change ((wordOccupancyFiber n m l).card:ℝ)/(n:ℝ)^m=_
    rw [wordOccupancyFiber_empty_of_sum_ne n m l hsum,Nat.cast_zero,zero_div]

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem wordOccupancyMass_conditional_formula (n m : ℕ) (hn : 0<n) (a : Fin n→ℕ)
    (ha : (∑ i,a i)=m) :
    conditionalPoissonOccupancyMass n m a=(m.factorial:ℝ)/((n:ℝ)^m*∏ i : Fin n,((a i).factorial:ℝ)) := by
  rw [conditionalPoissonOccupancyMass,if_pos ha,jointPoissonMass_formula,actualPoissonTotalMass_exact]
  have hn0 : (n:ℝ)≠0 := by positivity
  have hf : (m.factorial:ℝ)≠0 := by positivity
  have he : Real.exp (-(n:ℝ))≠0 := Real.exp_ne_zero _
  have hprod : (∏ i : Fin n,((a i).factorial:ℝ))≠0 := by positivity
  field_simp

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
def treeOccupancyMass (n : ℕ) (a : Fin n→ℕ) : ℝ :=
  (uniformTreeProb n (fun T => ∀ i,T.val.degree i-1=a i):ℝ)

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem treeOccupancyMass_word_eq (n : ℕ) (hn : 2≤n) (a : Fin n→ℕ) :
    treeOccupancyMass n a=wordOccupancyMass n (n-2) a := by
  let l : Fin n→₀ℕ := Finsupp.equivFunOnFinite.symm a
  have he (T : LabelledTree (Fin n)) :
      (∀ i,T.val.degree i-1=a i) ↔ actualWordExponent n (n-2) (pruferBijection n hn T)=l := by
    constructor
    · intro h
      ext i
      rw [actualWordExponent_apply,actualWordOccupancy,pruferBijection_occurrences n hn T,h]
      rfl
    · intro h i
      have hh := DFunLike.congr_fun h i
      rw [actualWordExponent_apply,actualWordOccupancy,pruferBijection_occurrences n hn T] at hh
      exact hh
  let e : {T : LabelledTree (Fin n) // ∀ i,T.val.degree i-1=a i} ≃
      {f : Fin (n-2)→Fin n // actualWordExponent n (n-2) f=l} :=
    Equiv.subtypeEquiv (pruferBijection n hn) he
  rw [treeOccupancyMass,uniformTreeProb,Nat.card_congr e,cayley_unrooted n hn,
    Nat.card_eq_fintype_card,Fintype.card_subtype,wordOccupancyMass,wordOccupancyFiber]
  push_cast
  rfl

/-- Math Workspace anchor: h-2c455ec46b24a754 -/
theorem treeOccupancyMass_eq_conditionalPoisson (n : ℕ) (hn : 2≤n) (a : Fin n→ℕ) :
    treeOccupancyMass n a=conditionalPoissonOccupancyMass n (n-2) a := by
  rw [treeOccupancyMass_word_eq n hn a,wordOccupancyMass_eq_conditionalPoisson n (n-2) (by omega)]

end
end MathLibrary.AnalyticCombinatorics
