import MathLibrary.StochasticControl.PoissonEquation

/-! Closed communicating classes of a finite stochastic kernel. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.AverageCost.Kernel

noncomputable section

variable {S : Type*} [Fintype S]

theorem power_expect_add (P : Kernel S) (m n : ℕ) (f : S → ℝ) :
    (P.power (m + n)).expect f = (P.power m).expect ((P.power n).expect f) := by
  simp only [power_expect_iterate, Function.iterate_add_apply]

theorem power_weight_add (P : Kernel S) (m n : ℕ) (x y : S) :
    (P.power (m + n) x).weight y =
      ∑ z, (P.power m x).weight z * (P.power n z).weight y := by
  have h := congrFun (P.power_expect_add m n (atom y)) x
  simp only [Kernel.expect, mean_atom] at h
  have hrow : (P.power n).expect (atom y) = fun z => (P.power n z).weight y :=
    funext fun z => mean_atom (P.power n z) y
  rw [hrow] at h
  exact h

/-- Accessibility by a finite path of positive probability, including the length-zero path. -/
def Reaches (P : Kernel S) (x y : S) : Prop :=
  ∃ n, 0 < (P.power n x).weight y

theorem reaches_refl (P : Kernel S) (x : S) : P.Reaches x x := by
  refine ⟨0, ?_⟩
  have h : (P.power 0 x).weight x = 1 := by
    rw [← mean_atom]
    change (P.power 0).expect (atom x) x = 1
    rw [power_zero_expect]
    simp [atom]
  linarith

theorem reaches_trans {P : Kernel S} {x y z : S}
    (hxy : P.Reaches x y) (hyz : P.Reaches y z) : P.Reaches x z := by
  obtain ⟨m, hm⟩ := hxy
  obtain ⟨n, hn⟩ := hyz
  refine ⟨m + n, ?_⟩
  rw [power_weight_add]
  exact (mul_pos hm hn).trans_le
    (Finset.single_le_sum
      (fun w _ => mul_nonneg ((P.power m x).nonneg w) ((P.power n w).nonneg z))
      (Finset.mem_univ y))

theorem power_one_weight (P : Kernel S) (x y : S) :
    (P.power 1 x).weight y = (P x).weight y := by
  simp only [← mean_atom (P.power 1 x) y, ← mean_atom (P x) y]
  change (P.power (0 + 1)).expect (atom y) x = P.expect (atom y) x
  rw [power_succ_expect, power_zero_expect]

/-- A finite set is closed if no positive one-step transition leaves it. -/
def IsClosed (P : Kernel S) (A : Finset S) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, 0 < (P x).weight y → y ∈ A

theorem IsClosed.power_weight_zero {P : Kernel S} {A : Finset S}
    (hA : P.IsClosed A) {x y : S} (hx : x ∈ A) (hy : y ∉ A) (n : ℕ) :
    (P.power n x).weight y = 0 := by
  induction n generalizing x with
  | zero =>
      have hxy : x ≠ y := by rintro rfl; exact hy hx
      rw [← mean_atom]
      change (P.power 0).expect (atom y) x = 0
      rw [power_zero_expect]
      simp [atom, hxy]
  | succ n ih =>
      rw [show n + 1 = 1 + n by omega, power_weight_add]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z ∈ A
      · rw [ih hz, mul_zero]
      · have hzero : (P x).weight z = 0 := le_antisymm
          (le_of_not_gt fun hp => hz (hA hx hp)) ((P x).nonneg z)
        rw [power_one_weight, hzero, zero_mul]

theorem IsClosed.mem_of_reaches {P : Kernel S} {A : Finset S} (hA : P.IsClosed A)
    {x y : S} (hx : x ∈ A) (h : P.Reaches x y) : y ∈ A := by
  obtain ⟨n, hn⟩ := h
  by_contra hy
  rw [hA.power_weight_zero hx hy n] at hn
  exact (lt_irrefl 0) hn

/-- The restriction of a kernel to a closed set retains every row's total mass. -/
def restrict (P : Kernel S) {A : Finset S} (hA : P.IsClosed A) : Kernel ↥A :=
  fun x =>
    { weight := fun y => (P x).weight y
      nonneg := fun y => (P x).nonneg y
      sum_eq_one := by
        rw [← Finset.sum_subtype A (fun _ => Iff.rfl)]
        rw [← (P x).sum_eq_one]
        exact Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun y _ hy => by
          rw [← P.power_one_weight x y]
          exact hA.power_weight_zero x.property hy 1) }

theorem restrict_expect (P : Kernel S) {A : Finset S} (hA : P.IsClosed A) (f : S → ℝ) :
    (P.restrict hA).expect (fun x : ↥A => f x) = fun x : ↥A => P.expect f x := by
  funext x
  change (∑ y : ↥A, (P x).weight y * f y) = ∑ y, (P x).weight y * f y
  rw [← Finset.sum_subtype A (fun _ => Iff.rfl) (fun y => (P x).weight y * f y)]
  exact Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun y _ hy => by
    rw [← P.power_one_weight x y, hA.power_weight_zero x.property hy 1, zero_mul])

theorem restrict_power_expect (P : Kernel S) {A : Finset S} (hA : P.IsClosed A)
    (n : ℕ) (f : S → ℝ) :
    ((P.restrict hA).power n).expect (fun x : ↥A => f x) =
      fun x : ↥A => (P.power n).expect f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [power_succ_expect, power_succ_expect, ih, restrict_expect]

theorem restrict_power_weight (P : Kernel S) {A : Finset S} (hA : P.IsClosed A)
    (n : ℕ) (x y : ↥A) : ((P.restrict hA).power n x).weight y = (P.power n x).weight y := by
  have he : (fun z : ↥A => atom (y : S) z) = atom y := by
    funext z
    by_cases h : z = y
    · subst z
      simp [atom]
    · have hv : (z : S) ≠ y := fun e => h (Subtype.ext e)
      simp [atom, h, hv]
  have h := congrFun (P.restrict_power_expect hA n (atom (y : S))) x
  rw [he] at h
  simpa only [Kernel.expect, mean_atom] using h

/-- A closed communicating class is a nonempty closed set whose states communicate. -/
def IsClosedClass (P : Kernel S) (A : Finset S) : Prop :=
  A.Nonempty ∧ P.IsClosed A ∧ ∀ x ∈ A, ∀ y ∈ A, P.Reaches x y

/-- The finite family of all closed communicating classes of the kernel. -/
def ClosedClass (P : Kernel S) := {A : Finset S // P.IsClosedClass A}

instance (P : Kernel S) : Fintype P.ClosedClass := by
  unfold ClosedClass
  exact Fintype.ofFinite _

/-- Math Workspace anchor: h-28bae21641ef9850

Distinct closed communicating classes are disjoint. -/
theorem ClosedClass.eq_of_mem {P : Kernel S} {C D : P.ClosedClass} {x : S}
    (hxC : x ∈ C.val) (hxD : x ∈ D.val) : C = D := by
  apply Subtype.ext
  exact Finset.Subset.antisymm
    (fun y hy => D.property.2.1.mem_of_reaches hxD (C.property.2.2 x hxC y hy))
    (fun y hy => C.property.2.1.mem_of_reaches hxC (D.property.2.2 x hxD y hy))

private def reachableSet (P : Kernel S) (x : S) : Finset S := by
  classical
  exact Finset.univ.filter (P.Reaches x)

private theorem mem_reachableSet {P : Kernel S} {x y : S} :
    y ∈ reachableSet P x ↔ P.Reaches x y := by
  classical
  simp [reachableSet]

private theorem reachableSet_subset {P : Kernel S} {x y : S} (h : P.Reaches x y) :
    reachableSet P y ⊆ reachableSet P x :=
  fun _ hz => mem_reachableSet.mpr (reaches_trans h (mem_reachableSet.mp hz))

/-- Math Workspace anchor: h-28bae21641ef9850

Every initial state reaches some closed communicating class. -/
theorem reaches_closedClass (P : Kernel S) (x : S) :
    ∃ C : P.ClosedClass, ∃ y ∈ C.val, P.Reaches x y := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (reachableSet P x)
    (fun z => (reachableSet P z).card) ⟨x, mem_reachableSet.mpr (P.reaches_refl x)⟩
  have hsame (z : S) (hz : z ∈ reachableSet P y) : reachableSet P z = reachableSet P y :=
    Finset.eq_of_subset_of_card_le (reachableSet_subset (mem_reachableSet.mp hz))
      (hmin z (reachableSet_subset (mem_reachableSet.mp hy) hz))
  have hyy : y ∈ reachableSet P y := mem_reachableSet.mpr (P.reaches_refl y)
  have hclosed : P.IsClosed (reachableSet P y) := by
    intro z hz w hw
    exact mem_reachableSet.mpr (reaches_trans (mem_reachableSet.mp hz)
      ⟨1, by rwa [power_one_weight]⟩)
  refine ⟨⟨reachableSet P y, ⟨y, hyy⟩, hclosed, ?_⟩, y, hyy, mem_reachableSet.mp hy⟩
  intro z hz w hw
  exact mem_reachableSet.mp ((hsame z hz).symm ▸ hw)

instance {P : Kernel S} (C : P.ClosedClass) : Nonempty ↥C.val :=
  ⟨⟨C.property.1.choose, C.property.1.choose_spec⟩⟩

theorem ClosedClass.irreducible {P : Kernel S} (C : P.ClosedClass) :
    (P.restrict C.property.2.1).Irreducible := by
  intro x y
  obtain ⟨n, hn⟩ := C.property.2.2 x x.property y y.property
  exact ⟨n, (P.restrict_power_weight C.property.2.1 n x y).symm ▸ hn⟩

/-- Each closed class carries its own unique stationary law. -/
def ClosedClass.stationaryLaw {P : Kernel S} (C : P.ClosedClass) : Distribution ↥C.val :=
  Classical.choose (stationary_exists_unique (P.restrict C.property.2.1) C.irreducible)

theorem ClosedClass.stationaryLaw_spec {P : Kernel S} (C : P.ClosedClass) :
    (P.restrict C.property.2.1).Stationary C.stationaryLaw :=
  (Classical.choose_spec (stationary_exists_unique (P.restrict C.property.2.1) C.irreducible)).1

/-- Math Workspace anchor: h-28bae21641ef9850

The stationary law of the restricted kernel is unique. -/
theorem ClosedClass.stationaryLaw_unique {P : Kernel S} (C : P.ClosedClass)
    {ρ : Distribution ↥C.val} (h : (P.restrict C.property.2.1).Stationary ρ) : ρ = C.stationaryLaw :=
  (Classical.choose_spec (stationary_exists_unique (P.restrict C.property.2.1) C.irreducible)).2 ρ h

end

end MathLibrary.StochasticControl.AverageCost.Kernel
