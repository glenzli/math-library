import MathLibrary.AnalyticCombinatorics.CycleMarkedEGF
import Mathlib.Tactic.FieldSimp

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv
open scoped Classical

/-- The actual finite set of profiles realized by a permutation of n labels. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
noncomputable def feasibleCycleProfiles (n : ℕ) : Finset (ℕ →₀ ℕ) :=
  (univ : Finset (Equiv.Perm (Fin n))).image cycleProfile

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem feasibleCycleProfiles_iff (n : ℕ) (m : ℕ →₀ ℕ) :
    m ∈ feasibleCycleProfiles n ↔ m 0=0 ∧ cycleProfileWeight m=n := by
  unfold feasibleCycleProfiles
  constructor
  · intro hm
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hm
    exact ⟨cycleProfile_zero_index σ,by rw [cycleProfileWeight_actual,Fintype.card_fin]⟩
  · rintro ⟨hm0,hmw⟩
    have hcard := cycleProfile_card_mul n m hm0 hmw
    have hpos : 0 < cycleProfileCard n m := by
      by_contra hn
      rw [Nat.eq_zero_of_not_pos hn,zero_mul] at hcard
      exact (Nat.factorial_ne_zero n) hcard.symm
    unfold cycleProfileCard at hpos
    obtain ⟨σ,hσ⟩ := Finset.card_pos.mp hpos
    exact mem_image.mpr ⟨σ,mem_univ _,(mem_filter.mp hσ).2⟩

/-- Actual uniform expectation over all permutations on n labels. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
noncomputable def cycleProfileExpectation (n : ℕ) (f : (ℕ →₀ ℕ) → ℚ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), f (cycleProfile σ))/(n.factorial:ℚ)

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleProfileExpectation_group (n : ℕ) (f : (ℕ →₀ ℕ) → ℚ) :
    cycleProfileExpectation n f =
      ∑ m ∈ feasibleCycleProfiles n, normalizedCycleProfile n m * f m := by
  have hg := Finset.sum_fiberwise_of_maps_to'
    (s := (univ : Finset (Equiv.Perm (Fin n)))) (t := feasibleCycleProfiles n)
    (g := cycleProfile) (fun σ hσ => mem_image_of_mem _ hσ) f
  unfold cycleProfileExpectation
  rw [← hg,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold normalizedCycleProfile
  change ((cycleProfileCard n m:ℚ)*f m)/(n.factorial:ℚ) = _
  ring

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleProfileExpectation_one (n : ℕ) :
    cycleProfileExpectation n (fun _ => 1) = 1 := by
  unfold cycleProfileExpectation
  simp [Fintype.card_perm,Nat.factorial_ne_zero]

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleProfileWeight_mono {k m : ℕ →₀ ℕ} (h : k ≤ m) :
    cycleProfileWeight k ≤ cycleProfileWeight m := by
  have h' : m-k+k=m := tsub_add_cancel_of_le h
  have hw := congrArg cycleProfileWeight h'
  rw [cycleProfileWeight_add] at hw
  omega

/-- Product of the actual falling factorials of the full cycle counts. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
noncomputable def cycleFactorialProduct (m k : ℕ →₀ ℕ) : ℕ :=
  ∏ j ∈ k.support, (m j).descFactorial (k j)

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleFactorialProduct_zero_orders (m : ℕ →₀ ℕ) :
    cycleFactorialProduct m 0=1 := by simp [cycleFactorialProduct]

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleFactorialProduct_zero_of_not_le {m k : ℕ →₀ ℕ} (h : ¬ k ≤ m) :
    cycleFactorialProduct m k=0 := by
  have h' : ¬ ∀ j, k j ≤ m j := fun hall => h hall
  push Not at h'
  obtain ⟨j,hj⟩ := h'
  have hjk : j ∈ k.support := Finsupp.mem_support_iff.mpr (by omega)
  unfold cycleFactorialProduct
  exact Finset.prod_eq_zero hjk (Nat.descFactorial_eq_zero_iff_lt.mpr hj)

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleFactorialProduct_add_order (m k : ℕ →₀ ℕ) (j : ℕ) :
    cycleFactorialProduct m (k+Finsupp.single j 1) =
      m j * cycleFactorialProduct (m-Finsupp.single j 1) k := by
  let a := m-Finsupp.single j 1
  let b := k+Finsupp.single j 1
  have hjs : j ∈ b.support := by
    apply Finsupp.mem_support_iff.mpr
    simp [b,Finsupp.add_apply]
  have hk : k.support ⊆ b.support := by
    intro i hi
    apply Finsupp.mem_support_iff.mpr
    have he := Finsupp.mem_support_iff.mp hi
    simp only [b,Finsupp.add_apply]
    omega
  have hprod : cycleFactorialProduct a k =
      ∏ i ∈ b.support, (a i).descFactorial (k i) := by
    change k.prod (fun i e => (a i).descFactorial e)=_
    exact Finsupp.prod_of_support_subset k hk _ (by intro i _; simp)
  have hother :
      (∏ i ∈ b.support.erase j, (m i).descFactorial (b i)) =
        ∏ i ∈ b.support.erase j, (a i).descFactorial (k i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne := (mem_erase.mp hi).1
    simp [a,b,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne hne]
  have hjstep : (m j).descFactorial (k j+1) =
      m j*(m j-1).descFactorial (k j) := by
    cases hm : m j with
    | zero => simp
    | succ z => rw [Nat.succ_descFactorial_succ,Nat.add_sub_cancel]
  change cycleFactorialProduct m b = m j * cycleFactorialProduct a k
  rw [cycleFactorialProduct,hprod,
    ← Finset.prod_erase_mul _ (fun i => (m i).descFactorial (b i)) hjs,
    ← Finset.prod_erase_mul _ (fun i => (a i).descFactorial (k i)) hjs,hother]
  simp only [b,a,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,hjstep]
  ring

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
noncomputable def cycleJointFactorialMoment (n : ℕ) (k : ℕ →₀ ℕ) : ℚ :=
  cycleProfileExpectation n (fun m => (cycleFactorialProduct m k:ℚ))

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleJointFactorialMoment_group (n : ℕ) (k : ℕ →₀ ℕ) :
    cycleJointFactorialMoment n k =
      ∑ m ∈ feasibleCycleProfiles n, normalizedCycleProfile n m * (cycleFactorialProduct m k:ℚ) :=
  cycleProfileExpectation_group n _

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleJointFactorialMoment_zero_orders (n : ℕ) :
    cycleJointFactorialMoment n 0=1 := by
  simp_rw [cycleJointFactorialMoment,cycleFactorialProduct_zero_orders,Nat.cast_one]
  exact cycleProfileExpectation_one n

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleJointFactorialMoment_overweight (n : ℕ) (k : ℕ →₀ ℕ)
    (hk : n<cycleProfileWeight k) : cycleJointFactorialMoment n k=0 := by
  rw [cycleJointFactorialMoment_group]
  apply Finset.sum_eq_zero
  intro m hm
  have hmw := (feasibleCycleProfiles_iff n m).mp hm |>.2
  have hnot : ¬ k≤m := fun h => by
    have h' := cycleProfileWeight_mono h
    omega
  rw [cycleFactorialProduct_zero_of_not_le hnot,Nat.cast_zero,mul_zero]

/-- Full possible profiles with at least one j-cycle are exactly the image
of all actual profiles on n-j labels after adding a single j-cycle marker. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
theorem feasibleCycleProfiles_add_single (n j : ℕ) (hj0 : 0<j) (hjn : j≤n) :
    (feasibleCycleProfiles (n-j)).image (fun a => a+Finsupp.single j 1) =
      (feasibleCycleProfiles n).filter (fun m => 0 < m j) := by
  ext m
  simp only [mem_image,mem_filter,feasibleCycleProfiles_iff]
  constructor
  · rintro ⟨a,⟨ha0,haw⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [Finsupp.add_apply,ha0,Finsupp.single_eq_of_ne (ne_of_lt hj0)]
    · rw [cycleProfileWeight_add,cycleProfileWeight_single,haw,Nat.sub_add_cancel hjn]
    · simp [Finsupp.add_apply]
  · rintro ⟨⟨hm0,hmw⟩,hmj⟩
    refine ⟨m-Finsupp.single j 1,⟨?_,?_⟩,?_⟩
    · simp [Finsupp.tsub_apply,Finsupp.single_eq_of_ne (ne_of_lt hj0),hm0]
    · have hw := cycleProfileWeight_remove m j hmj
      omega
    · exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))

/-- Genuine expectation recurrence obtained by reindexing the actual
finite profile set, using the actual normalized fiber-count ratio. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
theorem cycleJointFactorialMoment_remove_order (n j : ℕ) (hj0 : 0<j) (hjn : j≤n)
    (k : ℕ →₀ ℕ) :
    cycleJointFactorialMoment n (k+Finsupp.single j 1) =
      (j:ℚ)⁻¹ * cycleJointFactorialMoment (n-j) k := by
  rw [cycleJointFactorialMoment_group,cycleJointFactorialMoment_group]
  have hfilter :
      (∑ m ∈ feasibleCycleProfiles n,
        normalizedCycleProfile n m * (cycleFactorialProduct m (k+Finsupp.single j 1):ℚ)) =
      ∑ m ∈ (feasibleCycleProfiles n).filter (fun m => 0<m j),
        normalizedCycleProfile n m * (cycleFactorialProduct m (k+Finsupp.single j 1):ℚ) := by
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro m hm hnot
    have hz : m j=0 := by
      by_contra hh
      apply hnot
      exact mem_filter.mpr ⟨hm,Nat.pos_of_ne_zero hh⟩
    rw [cycleFactorialProduct_add_order,hz,zero_mul,Nat.cast_zero,mul_zero]
  rw [hfilter,← feasibleCycleProfiles_add_single n j hj0 hjn,
    Finset.sum_image (fun a _ b _ h => add_right_cancel h),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hmj : 0 < ((a+Finsupp.single j 1 : ℕ →₀ ℕ) j) := by simp [Finsupp.add_apply]
  have hsub : a+Finsupp.single j 1-Finsupp.single j 1=a := add_tsub_cancel_right _ _
  have hcount := normalizedCycleProfile_remove n j hjn hj0 (a+Finsupp.single j 1) hmj
  rw [hsub] at hcount
  rw [cycleFactorialProduct_add_order,hsub,hcount,Nat.cast_mul,Nat.cast_mul]
  have hjq : (j:ℚ)≠0 := Nat.cast_ne_zero.mpr (ne_of_gt hj0)
  field_simp

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
noncomputable def cycleFactorialMomentTarget (k : ℕ →₀ ℕ) : ℚ :=
  ∏ j ∈ k.support, ((j:ℚ)⁻¹)^(k j)

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleFactorialMomentTarget_add_order (k : ℕ →₀ ℕ) (j : ℕ) :
    cycleFactorialMomentTarget (k+Finsupp.single j 1) =
      (j:ℚ)⁻¹*cycleFactorialMomentTarget k := by
  change (k+Finsupp.single j 1).prod (fun a b => ((a:ℚ)⁻¹)^b) =
    (j:ℚ)⁻¹ * k.prod (fun a b => ((a:ℚ)⁻¹)^b)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun a b : ℕ => ((a:ℚ)⁻¹)^b) (pow_zero _),pow_one,mul_comm]

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleJointFactorialMoment_feasible (W : ℕ) :
    ∀ (n : ℕ) (k : ℕ →₀ ℕ), cycleProfileWeight k=W → k 0=0 → W≤n →
      cycleJointFactorialMoment n k = cycleFactorialMomentTarget k := by
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro n k hw hk0 hle
    by_cases he : k=0
    · subst k
      rw [cycleJointFactorialMoment_zero_orders]
      simp [cycleFactorialMomentTarget]
    · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => he (Finsupp.support_eq_empty.mp h))
      have hjp : 0<k j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hj0 : 0<j := by
        by_contra h
        have hjz : j=0 := by omega
        subst j
        rw [hk0] at hjp
        omega
      let a := k-Finsupp.single j 1
      have hwa : cycleProfileWeight a+j=W := by
        rw [← hw]
        exact cycleProfileWeight_remove k j hjp
      have hlt : cycleProfileWeight a<W := by omega
      have ha0 : a 0=0 := by
        simp [a,Finsupp.tsub_apply,Finsupp.single_eq_of_ne (ne_of_lt hj0),hk0]
      have haeq : a+Finsupp.single j 1=k := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
      have hja : j≤n := by omega
      have hwa' : cycleProfileWeight a≤n-j := by omega
      have hsm := ih (cycleProfileWeight a) hlt (n-j) a rfl ha0 hwa'
      rw [← haeq,cycleJointFactorialMoment_remove_order n j hj0 hja,
        hsm,cycleFactorialMomentTarget_add_order]

/-- Exact mixed factorial moments for arbitrary finitely supported orders on
positive lengths, including the infeasible-label-mass case. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
theorem cycleJointFactorialMoment_exact (n : ℕ) (k : ℕ →₀ ℕ) (hk : k 0=0) :
    cycleJointFactorialMoment n k =
      if cycleProfileWeight k≤n then cycleFactorialMomentTarget k else 0 := by
  split_ifs with h
  · exact cycleJointFactorialMoment_feasible _ n k rfl hk h
  · exact cycleJointFactorialMoment_overweight n k (by omega)


/-- Arbitrary supplied orders k_1,...,k_r, with precisely the original
positive-index range, encoded as finitely supported orders. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
noncomputable def boundedCycleMomentOrders (r : ℕ) (k : ℕ → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Icc 1 r) (fun j => if j ∈ Icc 1 r then k j else 0) (by
    intro j hj
    by_contra hn
    exact hj (if_neg hn))

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem boundedCycleMomentOrders_apply (r : ℕ) (k : ℕ → ℕ) (j : ℕ) :
    boundedCycleMomentOrders r k j = if j ∈ Icc 1 r then k j else 0 := rfl

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem boundedCycleMomentOrders_support (r : ℕ) (k : ℕ → ℕ) :
    (boundedCycleMomentOrders r k).support ⊆ Icc 1 r :=
  Finsupp.support_onFinset_subset

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem boundedCycleMomentOrders_weight (r : ℕ) (k : ℕ → ℕ) :
    cycleProfileWeight (boundedCycleMomentOrders r k) = ∑ j ∈ Icc 1 r, j*k j := by
  let a := boundedCycleMomentOrders r k
  have hs : a.support ⊆ Icc 1 r := boundedCycleMomentOrders_support r k
  change a.sum (fun j i => j*i)=_
  rw [Finsupp.sum_of_support_subset a hs _ (by intro _ _; simp)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show a j=k j by simp [a,boundedCycleMomentOrders_apply,hj]]

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem boundedCycleMomentOrders_product (r : ℕ) (k : ℕ → ℕ) (m : ℕ →₀ ℕ) :
    cycleFactorialProduct m (boundedCycleMomentOrders r k) =
      ∏ j ∈ Icc 1 r, (m j).descFactorial (k j) := by
  let a := boundedCycleMomentOrders r k
  have hs : a.support ⊆ Icc 1 r := boundedCycleMomentOrders_support r k
  change a.prod (fun j i => (m j).descFactorial i)=_
  rw [Finsupp.prod_of_support_subset a hs _ (by intro _ _; simp)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [show a j=k j by simp [a,boundedCycleMomentOrders_apply,hj]]

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem boundedCycleMomentOrders_target (r : ℕ) (k : ℕ → ℕ) :
    cycleFactorialMomentTarget (boundedCycleMomentOrders r k) =
      ∏ j ∈ Icc 1 r, ((j:ℚ)⁻¹)^(k j) := by
  let a := boundedCycleMomentOrders r k
  have hs : a.support ⊆ Icc 1 r := boundedCycleMomentOrders_support r k
  change a.prod (fun j i => ((j:ℚ)⁻¹)^i)=_
  rw [Finsupp.prod_of_support_subset a hs _ (by intro _ _; simp)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [show a j=k j by simp [a,boundedCycleMomentOrders_apply,hj]]

/-- Exact original proposition 7.4 for every fixed r and every vector of
orders k_1,...,k_r. The expectation is the genuine finite uniform average
of falling factorials of the actual complete permutation cycles. 
Math Workspace anchor: h-e3a36f1cd5938de7
-/
theorem cycleJointFactorialMoment_bounded (n r : ℕ) (k : ℕ → ℕ) :
    (∑ σ : Equiv.Perm (Fin n),
      ((∏ j ∈ Icc 1 r, (cycleProfile σ j).descFactorial (k j) : ℕ):ℚ))/(n.factorial:ℚ) =
      if (∑ j ∈ Icc 1 r, j*k j)≤n then
        ∏ j ∈ Icc 1 r, ((j:ℚ)⁻¹)^(k j) else 0 := by
  have h0 : boundedCycleMomentOrders r k 0=0 := by
    rw [boundedCycleMomentOrders_apply,if_neg (by simp)]
  have h := cycleJointFactorialMoment_exact n (boundedCycleMomentOrders r k) h0
  rw [boundedCycleMomentOrders_weight,boundedCycleMomentOrders_target,cycleJointFactorialMoment,
    cycleProfileExpectation] at h
  simp_rw [boundedCycleMomentOrders_product] at h
  exact h

/-- Math Workspace anchor: h-e3a36f1cd5938de7 -/
theorem cycleExpectedCount (n j : ℕ) (hj : 0<j) :
    cycleProfileExpectation n (fun m => (m j:ℚ)) =
      if j≤n then (j:ℚ)⁻¹ else 0 := by
  have h0 : (Finsupp.single j (1:ℕ): ℕ →₀ ℕ) 0=0 :=
    Finsupp.single_eq_of_ne (ne_of_lt hj)
  have h := cycleJointFactorialMoment_exact n (Finsupp.single j 1) h0
  have htarget : cycleFactorialMomentTarget (Finsupp.single j 1) = (j:ℚ)⁻¹ := by
    change (Finsupp.single j 1).prod (fun a b : ℕ => ((a:ℚ)⁻¹)^b)=_
    rw [Finsupp.prod_single_index (h := fun a b : ℕ => ((a:ℚ)⁻¹)^b) (pow_zero _),pow_one]
  have hprod (m : ℕ →₀ ℕ) : cycleFactorialProduct m (Finsupp.single j 1)=m j := by
    change (Finsupp.single j 1).prod (fun a b : ℕ => (m a).descFactorial b)=_
    rw [Finsupp.prod_single_index (h := fun a b : ℕ => (m a).descFactorial b) (Nat.descFactorial_zero _),Nat.descFactorial_one]
  rw [cycleProfileWeight_single,htarget,cycleJointFactorialMoment] at h
  simp_rw [hprod] at h
  exact h

end MathLibrary.AnalyticCombinatorics
