import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Burnside marks for cyclic prime-power groups

The orbit coefficients are indexed by the orders of the stabilizers. We use actual
left-coset actions to identify their marks and then invert the resulting triangular sum.
-/

open scoped BigOperators
open Finset

namespace MathLibrary.AbstractAlgebra.CyclicMarks

universe u

variable {G : Type*} [CommGroup G]

/-- The mark of the left-coset action at the testing subgroup. -/
noncomputable def cosetMark (H K : Subgroup G) : ℕ :=
  Nat.card (MulAction.fixedPoints H (G ⧸ K))

private theorem coset_smul_eq_self_iff {K : Subgroup G} (g : G) (q : G ⧸ K) :
    g • q = q ↔ g ∈ K := by
  refine Quotient.inductionOn' q fun x => ?_
  change QuotientGroup.mk' K (g * x) = QuotientGroup.mk' K x ↔ g ∈ K
  rw [map_mul, ← QuotientGroup.eq_one_iff g]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  · intro h
    change QuotientGroup.mk' K g = 1 at h
    rw [h, one_mul]

private theorem mem_coset_fixed_points_iff (H K : Subgroup G) (q : G ⧸ K) :
    q ∈ MulAction.fixedPoints H (G ⧸ K) ↔ H ≤ K := by
  rw [MulAction.mem_fixedPoints]
  exact ⟨fun h g hg => (coset_smul_eq_self_iff g q).1 (h ⟨g, hg⟩),
    fun h g => (coset_smul_eq_self_iff (g : G) q).2 (h g.property)⟩

open scoped Classical in
/-- In an abelian group a testing subgroup fixes every coset or no coset. -/
theorem coset_mark_eq_index (H K : Subgroup G) :
    cosetMark H K = if H ≤ K then K.index else 0 := by
  by_cases h : H ≤ K
  · have hfixed : MulAction.fixedPoints H (G ⧸ K) = Set.univ :=
      Set.eq_univ_of_forall fun q => (mem_coset_fixed_points_iff H K q).2 h
    rw [if_pos h, cosetMark, hfixed, K.index_eq_card]
    exact Nat.card_congr (Equiv.Set.univ (G ⧸ K))
  · have hfixed : MulAction.fixedPoints H (G ⧸ K) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun q hq => h ((mem_coset_fixed_points_iff H K q).1 hq)
    rw [if_neg h, cosetMark, hfixed]
    simp

/-- The subgroup of elements annihilated by the power p^i. -/
def primePowerSubgroup (G : Type*) [CommGroup G] (p i : ℕ) : Subgroup G :=
  (powMonoidHom (p ^ i) : G →* G).ker

theorem prime_power_subgroup_zero (p : ℕ) : primePowerSubgroup G p 0 = ⊥ := by
  ext g
  simp [primePowerSubgroup, MonoidHom.mem_ker, powMonoidHom_apply]

section PrimePower

variable [Finite G] [IsCyclic G] {p n : ℕ}
variable (hp : p.Prime) (hG : Nat.card G = p ^ n)

include hG in
theorem card_prime_power_subgroup (i : Fin (n + 1)) :
    Nat.card (primePowerSubgroup G p i) = p ^ (i : ℕ) := by
  have hi : (i : ℕ) ≤ n := i.le_last
  rw [primePowerSubgroup, IsCyclic.card_powMonoidHom_ker, hG]
  exact Nat.gcd_eq_right (pow_dvd_pow p hi)

include hG in
theorem prime_power_subgroup_last : primePowerSubgroup G p (Fin.last n) = ⊤ := by
  apply (Subgroup.card_eq_iff_eq_top _).1
  rw [card_prime_power_subgroup hG, hG, Fin.val_last]

include hp hG in
theorem prime_power_subgroup_le_iff (i j : Fin (n + 1)) :
    primePowerSubgroup G p i ≤ primePowerSubgroup G p j ↔ i ≤ j := by
  constructor
  · intro h
    have hc := Subgroup.card_le_of_le h
    rw [card_prime_power_subgroup hG i, card_prime_power_subgroup hG j] at hc
    exact (pow_le_pow_iff_right₀ hp.one_lt).1 hc
  · intro h g hg
    have hg' : g ^ (p ^ (i : ℕ)) = 1 := hg
    obtain ⟨a, ha⟩ := pow_dvd_pow p (show (i : ℕ) ≤ j from h)
    change g ^ (p ^ (j : ℕ)) = 1
    rw [ha, pow_mul, hg', one_pow]

include hp hG in
/-- Math Workspace anchor: h-714bbcb0b625ae28

The chain by subgroup order enumerates every subgroup once. -/
theorem prime_power_subgroup_bijective :
    Function.Bijective (fun i : Fin (n + 1) => primePowerSubgroup G p i) := by
  constructor
  · intro i j hij
    exact le_antisymm ((prime_power_subgroup_le_iff hp hG i j).1 hij.le)
      ((prime_power_subgroup_le_iff hp hG j i).1 hij.ge)
  · intro H
    have hdiv : Nat.card H ∣ p ^ n := hG ▸ H.card_subgroup_dvd_card
    obtain ⟨i, hi, hcard⟩ := (Nat.dvd_prime_pow hp).1 hdiv
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    refine ⟨j, (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm⟩
    · intro g hg
      change g ^ (p ^ i) = 1
      rw [← hcard]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨g, hg⟩ : H)))
    · rw [card_prime_power_subgroup hG j]
      exact hcard.ge

include hp hG in
theorem index_prime_power_subgroup (j : Fin (n + 1)) :
    (primePowerSubgroup G p j).index = p ^ (n - (j : ℕ)) := by
  have hj : (j : ℕ) ≤ n := j.le_last
  have h := (primePowerSubgroup G p j).index_mul_card
  rw [card_prime_power_subgroup hG j, hG] at h
  have hpowers : p ^ (n - (j : ℕ)) * p ^ (j : ℕ) = p ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (h.trans hpowers.symm)

include hp hG in
/-- Math Workspace anchor: h-714bbcb0b625ae28

The mark matrix in the subgroup-order coordinates. -/
theorem prime_power_coset_mark (i j : Fin (n + 1)) :
    cosetMark (primePowerSubgroup G p i) (primePowerSubgroup G p j) =
      if i ≤ j then p ^ (n - (j : ℕ)) else 0 := by
  rw [coset_mark_eq_index, prime_power_subgroup_le_iff hp hG i j, index_prime_power_subgroup hp hG j]
  split <;> simp_all

end PrimePower

/-- Marks in the orbit basis, with one coefficient for each stabilizer order. -/
def markCoordinates (p n : ℕ) (c : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : ℤ :=
  ∑ j ∈ Ici i, c j * (p : ℤ) ^ (n - (j : ℕ))

/-- Math Workspace anchor: h-714bbcb0b625ae28

The triangular sum computes the virtual marks of the actual coset actions. -/
theorem mark_coordinates_eq_coset_sum [Finite G] [IsCyclic G] {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (c : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    markCoordinates p n c i = ∑ j : Fin (n + 1), c j *
      (cosetMark (primePowerSubgroup G p i) (primePowerSubgroup G p j) : ℤ) := by
  calc
    markCoordinates p n c i =
        ∑ j ∈ univ.filter (fun j => i ≤ j), c j * (p : ℤ) ^ (n - (j : ℕ)) := by
      have h : Ici i = univ.filter (fun j => i ≤ j) := by
        ext j
        simp
      rw [markCoordinates, h]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i ≤ j <;> simp [prime_power_coset_mark hp hG i j, h]

private theorem ici_cast_succ {n : ℕ} (i : Fin n) :
    Ici i.castSucc = insert i.castSucc (Ici i.succ) := by
  ext j
  simp only [mem_Ici, mem_insert, Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
  omega

theorem mark_coordinates_last (p n : ℕ) (c : Fin (n + 1) → ℤ) :
    markCoordinates p n c (Fin.last n) = c (Fin.last n) := by
  have h : Ici (Fin.last n) = {Fin.last n} := by
    ext j
    simp
  simp [markCoordinates, h]

theorem mark_coordinates_step (p n : ℕ) (c : Fin (n + 1) → ℤ) (i : Fin n) :
    markCoordinates p n c i.castSucc =
      c i.castSucc * (p : ℤ) ^ (n - (i : ℕ)) + markCoordinates p n c i.succ := by
  rw [markCoordinates, ici_cast_succ, sum_insert]
  · rfl
  · simp [Fin.le_def]

/-- Coefficients recovered by the top mark and the weighted adjacent differences. -/
def orbitCoefficients (p n : ℕ) (u : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : ℤ :=
  if h : (i : ℕ) < n then
    (u i - u ⟨(i : ℕ) + 1, Nat.succ_lt_succ h⟩) / (p : ℤ) ^ (n - (i : ℕ))
  else u i

theorem orbit_coefficients_last (p n : ℕ) (u : Fin (n + 1) → ℤ) :
    orbitCoefficients p n u (Fin.last n) = u (Fin.last n) := by
  simp [orbitCoefficients]

theorem orbit_coefficients_cast_succ (p n : ℕ) (u : Fin (n + 1) → ℤ) (i : Fin n) :
    orbitCoefficients p n u i.castSucc =
      (u i.castSucc - u i.succ) / (p : ℤ) ^ (n - (i : ℕ)) := by
  simp [orbitCoefficients, i.isLt]
  rfl

/-- Math Workspace anchor: h-714bbcb0b625ae28

Multiplicity of each orbit is forced by the adjacent differences. -/
theorem orbit_coefficients_of_marks {p n : ℕ} (hp : p ≠ 0) (c : Fin (n + 1) → ℤ) :
    orbitCoefficients p n (markCoordinates p n c) = c := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [orbit_coefficients_last, mark_coordinates_last]
  · rw [orbit_coefficients_cast_succ, mark_coordinates_step, add_sub_cancel_right,
      Int.mul_ediv_cancel _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp))]

/-- Math Workspace anchor: h-714bbcb0b625ae28

The indicated divisibilities suffice, with the displayed coefficients. -/
theorem marks_of_orbit_coefficients {p n : ℕ} (u : Fin (n + 1) → ℤ)
    (hdiv : ∀ i : Fin n, (p : ℤ) ^ (n - (i : ℕ)) ∣ u i.castSucc - u i.succ) :
    markCoordinates p n (orbitCoefficients p n u) = u := by
  funext i
  induction i using Fin.reverseInduction with
  | last => rw [mark_coordinates_last, orbit_coefficients_last]
  | cast j ih =>
      rw [mark_coordinates_step, ih, orbit_coefficients_cast_succ, Int.ediv_mul_cancel (hdiv j),
        sub_add_cancel]

/-- Math Workspace anchor: h-714bbcb0b625ae28

The prime-power cyclic mark criterion, including uniqueness in the orbit basis. -/
theorem cyclic_prime_power_mark_criterion {p n : ℕ} (hp : p.Prime)
    (u : Fin (n + 1) → ℤ) :
    (∃! c, markCoordinates p n c = u) ↔
      ∀ i : Fin n, (p : ℤ) ^ (n - (i : ℕ)) ∣ u i.castSucc - u i.succ := by
  constructor
  · rintro ⟨c, rfl, _⟩ i
    rw [mark_coordinates_step, add_sub_cancel_right]
    exact dvd_mul_left _ _
  · intro h
    exact ⟨orbitCoefficients p n u, marks_of_orbit_coefficients u h, fun c hc => by
      rw [← hc, orbit_coefficients_of_marks hp.ne_zero]⟩

section ActualActions

variable {X : Type*} [MulAction G X]

/-- The number of points of a finite action fixed by the testing subgroup. -/
noncomputable def actionMark (H : Subgroup G) (X : Type*) [MulAction G X] : ℕ :=
  Nat.card (MulAction.fixedPoints H X)

private def fixedPointsSigmaEquiv {I : Type*} (X : I → Type*) [∀ i, MulAction G (X i)]
    (H : Subgroup G) :
    MulAction.fixedPoints H (Σ i, X i) ≃ Σ i, MulAction.fixedPoints H (X i) where
  toFun := fun ⟨⟨i, x⟩, hx⟩ => ⟨i, ⟨x, fun h => sigma_mk_injective (hx h)⟩⟩
  invFun := fun ⟨i, ⟨x, hx⟩⟩ => ⟨⟨i, x⟩, fun h => congrArg (Sigma.mk i) (hx h)⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl

theorem action_mark_sigma {I : Type*} [Fintype I] (X : I → Type*) [∀ i, MulAction G (X i)]
    [∀ i, Finite (X i)] (H : Subgroup G) :
    actionMark H (Σ i, X i) = ∑ i, actionMark H (X i) := by
  unfold actionMark
  rw [Nat.card_congr (fixedPointsSigmaEquiv X H), Nat.card_sigma]

private def fixedPointsEquivOfActionEquiv {Y : Type*} [MulAction G Y] (e : Y ≃ X)
    (he : ∀ (g : G) y, e (g • y) = g • e y) (H : Subgroup G) :
    MulAction.fixedPoints H Y ≃ MulAction.fixedPoints H X :=
  e.subtypeEquiv fun y => by
    simp only [MulAction.mem_fixedPoints]
    constructor
    · intro hy h
      exact (he h y).symm.trans (congrArg e (hy h))
    · intro hy h
      apply e.injective
      exact (he h y).trans (hy h)

private theorem orbit_coset_decomposition_equivariant (g : G)
    (z : Σ o : MulAction.orbitRel.Quotient G X, G ⧸ MulAction.stabilizer G o.out) :
    (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm (g • z) =
      g • (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm z := by
  rcases z with ⟨o, q⟩
  refine Quotient.inductionOn' q fun x => ?_
  change (g * x) • o.out = g • x • o.out
  rw [mul_smul]

/-- Each actual action has nonnegative orbit multiplicities in the subgroup-order basis. -/
theorem action_has_nonnegative_orbit_coordinates [Finite G] [IsCyclic G] [Finite X] {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    ∃ c : Fin (n + 1) → ℤ, (∀ j, 0 ≤ c j) ∧
      ∀ i, markCoordinates p n c i = (actionMark (primePowerSubgroup G p i) X : ℤ) := by
  classical
  let I := MulAction.orbitRel.Quotient G X
  letI : Fintype I := Fintype.ofFinite I
  let subgroupEquiv : Fin (n + 1) ≃ Subgroup G :=
    Equiv.ofBijective _ (prime_power_subgroup_bijective hp hG)
  let subgroupIndex (o : I) := subgroupEquiv.symm (MulAction.stabilizer G o.out)
  have hstab (o : I) : primePowerSubgroup G p (subgroupIndex o) =
      MulAction.stabilizer G o.out :=
    subgroupEquiv.apply_symm_apply _
  let c : Fin (n + 1) → ℤ := fun j => ((univ.filter (fun o => subgroupIndex o = j)).card : ℤ)
  refine ⟨c, fun j => Int.natCast_nonneg _, fun i => ?_⟩
  let H := primePowerSubgroup G p i
  let orbits (o : I) := G ⧸ MulAction.stabilizer G o.out
  have hsplit : actionMark H X = ∑ o : I, cosetMark H (MulAction.stabilizer G o.out) := by
    let e := fixedPointsEquivOfActionEquiv
      (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm
      orbit_coset_decomposition_equivariant H
    calc
      actionMark H X = actionMark H (Σ o : I, orbits o) := (Nat.card_congr e).symm
      _ = _ := action_mark_sigma orbits H
  change markCoordinates p n c i = (actionMark H X : ℤ)
  rw [mark_coordinates_eq_coset_sum hp hG, hsplit, Nat.cast_sum]
  let f (j : Fin (n + 1)) : ℤ := cosetMark H (primePowerSubgroup G p j)
  calc
    (∑ j, c j * f j) = ∑ j, ∑ _o ∈ univ.filter (fun o => subgroupIndex o = j), f j := by
      apply Finset.sum_congr rfl
      intro j _
      simp [c, sum_const]
    _ = ∑ o : I, f (subgroupIndex o) := sum_fiberwise' univ subgroupIndex f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      simp only [f, hstab]

/-- Disjoint copies of the transitive coset actions realize nonnegative coefficients. -/
def OrbitCopies (G : Type*) [CommGroup G] (p n : ℕ) (c : Fin (n + 1) → ℤ) :=
  Σ j : Fin (n + 1), Σ _ : Fin (c j).toNat, G ⧸ primePowerSubgroup G p j

instance orbitCopies_mulAction (p n : ℕ) (c : Fin (n + 1) → ℤ) :
    MulAction G (OrbitCopies G p n c) := by
  unfold OrbitCopies
  infer_instance

instance orbitCopies_finite [Finite G] (p n : ℕ) (c : Fin (n + 1) → ℤ) :
    Finite (OrbitCopies G p n c) := by
  unfold OrbitCopies
  infer_instance

theorem orbit_copies_mark [Finite G] [IsCyclic G] {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (c : Fin (n + 1) → ℤ)
    (hc : ∀ j, 0 ≤ c j) (i : Fin (n + 1)) :
    (actionMark (primePowerSubgroup G p i) (OrbitCopies G p n c) : ℤ) =
      markCoordinates p n c i := by
  let H := primePowerSubgroup G p i
  change (actionMark H (Σ j : Fin (n + 1), Σ _ : Fin (c j).toNat,
    G ⧸ primePowerSubgroup G p j) : ℤ) = _
  rw [action_mark_sigma, Nat.cast_sum, mark_coordinates_eq_coset_sum hp hG]
  apply Finset.sum_congr rfl
  intro j _
  rw [action_mark_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  change ((c j).toNat : ℤ) * (cosetMark H (primePowerSubgroup G p j) : ℤ) =
    c j * (cosetMark H (primePowerSubgroup G p j) : ℤ)
  rw [Int.toNat_of_nonneg (hc j)]

/-- Math Workspace anchor: h-714bbcb0b625ae28

For a realizable virtual mark vector, actual actions are exactly the nonnegative solutions. -/
theorem nonnegative_iff_actual_cyclic_marks {G : Type u} [CommGroup G] [Finite G] [IsCyclic G]
    {p n : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n) (c : Fin (n + 1) → ℤ) :
    (∀ j, 0 ≤ c j) ↔ ∃ (X : Type u) (_ : Finite X) (act : MulAction G X),
      ∀ i : Fin (n + 1), letI := act
           (actionMark (primePowerSubgroup G p i) X : ℤ) = markCoordinates p n c i := by
  constructor
  · intro hc
    exact ⟨OrbitCopies G p n c, inferInstance, inferInstance, orbit_copies_mark hp hG c hc⟩
  · rintro ⟨X, hfin, act, hmark⟩
    letI := hfin
    letI := act
    obtain ⟨d, hd, hcoords⟩ := action_has_nonnegative_orbit_coordinates (X := X) hp hG
    have hsame : markCoordinates p n d = markCoordinates p n c :=
      funext fun i => (hcoords i).trans (hmark i)
    have hd_eq := congrArg (orbitCoefficients p n) hsame
    rw [orbit_coefficients_of_marks hp.ne_zero, orbit_coefficients_of_marks hp.ne_zero] at hd_eq
    simpa only [hd_eq] using hd

end ActualActions

section OrderFour

/-- The proposed mark vector that fails the first divisibility. -/
def orderFourBadMarks : Fin 3 → ℤ := ![5, 3, 1]

/-- The proposed mark vector for the union of the three transitive actions. -/
def orderFourGoodMarks : Fin 3 → ℤ := ![7, 3, 1]

/-- Math Workspace anchor: h-e250cf795d914936

The first difference is 2 and therefore cannot be a multiple of 4. -/
theorem order_four_bad_marks_impossible :
    orderFourBadMarks 0 - orderFourBadMarks 1 = 2 ∧
      ¬ ∃ c, markCoordinates 2 2 c = orderFourBadMarks := by
  refine ⟨by decide, ?_⟩
  rintro ⟨c, hc⟩
  let i : Fin 2 := 0
  have hd : (2 : ℤ) ^ (2 - (i : ℕ)) ∣
      markCoordinates 2 2 c i.castSucc - markCoordinates 2 2 c i.succ := by
    rw [mark_coordinates_step, add_sub_cancel_right]
    exact dvd_mul_left _ _
  rw [hc] at hd
  exact (by decide : ¬ (2 : ℤ) ^ (2 - (i : ℕ)) ∣
    orderFourBadMarks i.castSucc - orderFourBadMarks i.succ) hd

/-- Math Workspace anchor: h-e250cf795d914936

The second vector has differences 4 and 2 and its unique coefficients are all one. -/
theorem order_four_good_marks_unique :
    orderFourGoodMarks 0 - orderFourGoodMarks 1 = 4 ∧
    orderFourGoodMarks 1 - orderFourGoodMarks 2 = 2 ∧
    markCoordinates 2 2 (fun _ => 1) = orderFourGoodMarks ∧
    ∀ c, markCoordinates 2 2 c = orderFourGoodMarks → c = fun _ => 1 := by
  have hc : orbitCoefficients 2 2 orderFourGoodMarks = fun _ => 1 := by
    funext i
    fin_cases i <;> decide
  have hd : ∀ i : Fin 2, (2 : ℤ) ^ (2 - (i : ℕ)) ∣
      orderFourGoodMarks i.castSucc - orderFourGoodMarks i.succ := by
    intro i
    fin_cases i <;> decide
  refine ⟨by decide, by decide, hc ▸ marks_of_orbit_coefficients _ hd, ?_⟩
  intro c h
  have h' := congrArg (orbitCoefficients 2 2) h
  rwa [orbit_coefficients_of_marks (by decide : (2 : ℕ) ≠ 0), hc] at h'

/-- Math Workspace anchor: h-e250cf795d914936

The actual action consists of one copy of each coset action. -/
theorem order_four_good_marks_actual :
    ∀ i : Fin 3, (actionMark (primePowerSubgroup (Multiplicative (ZMod 4)) 2 i)
      (OrbitCopies (Multiplicative (ZMod 4)) 2 2 (fun _ => 1)) : ℤ) = orderFourGoodMarks i := by
  have hG : Nat.card (Multiplicative (ZMod 4)) = 2 ^ 2 := by
    change Nat.card (ZMod 4) = 2 ^ 2
    simp [Nat.card_eq_fintype_card]
  intro i
  rw [orbit_copies_mark Nat.prime_two hG _ (fun _ => by decide), order_four_good_marks_unique.2.2.1]

/-- Math Workspace anchor: h-e250cf795d914936

The disjoint union in the good vector has seven points. -/
theorem order_four_good_action_card :
    Nat.card (OrbitCopies (Multiplicative (ZMod 4)) 2 2 (fun _ => 1)) = 7 := by
  let G := Multiplicative (ZMod 4)
  have hG : Nat.card G = 2 ^ 2 := by
    change Nat.card (ZMod 4) = 2 ^ 2
    simp [Nat.card_eq_fintype_card]
  change Nat.card (Σ j : Fin 3, Σ _ : Fin ((1 : ℤ).toNat),
    G ⧸ primePowerSubgroup G 2 j) = 7
  rw [Nat.card_sigma]
  calc
    (∑ j : Fin 3, Nat.card (Σ _ : Fin ((1 : ℤ).toNat), G ⧸ primePowerSubgroup G 2 j)) =
        ∑ j : Fin 3, 2 ^ (2 - (j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.card_sigma, sum_const, card_univ, Fintype.card_fin]
      change 1 * Nat.card (G ⧸ primePowerSubgroup G 2 j) = _
      rw [one_mul, ← Subgroup.index_eq_card, index_prime_power_subgroup Nat.prime_two hG j]
    _ = _ := by decide

end OrderFour

section NormalizerCongruences

/-- Lift the cyclic subgroup generated by a coset to the ambient abelian group. -/
def generatedOver (H : Subgroup G) (a : G ⧸ H) : Subgroup G :=
  (Subgroup.zpowers a).comap (QuotientGroup.mk' H)

theorem generated_over_mk (H : Subgroup G) (g : G) :
    generatedOver H (QuotientGroup.mk' H g) = H ⊔ Subgroup.zpowers g := by
  rw [generatedOver, ← MonoidHom.map_zpowers, Subgroup.comap_map_eq,
    QuotientGroup.ker_mk', sup_comm]

theorem generated_over_one (H : Subgroup G) :
    generatedOver H 1 = H := by
  rw [← (QuotientGroup.mk' H).map_one, generated_over_mk, Subgroup.zpowers_one_eq_bot, sup_bot_eq]

theorem le_generated_over (H : Subgroup G) (a : G ⧸ H) : H ≤ generatedOver H a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H a
  rw [generated_over_mk]
  exact le_sup_left

private theorem generated_over_le_iff {H K : Subgroup G} (hHK : H ≤ K) (a : G ⧸ H) :
    generatedOver H a ≤ K ↔ a ∈ K.map (QuotientGroup.mk' H) := by
  let f := QuotientGroup.mk' H
  have hc : (K.map f).comap f = K := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hHK]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective H a
    have hgin : g ∈ generatedOver H a := by
      change f g ∈ Subgroup.zpowers a
      exact hg.symm ▸ Subgroup.mem_zpowers a
    exact ⟨g, h hgin, hg⟩
  · intro h
    exact hc ▸ Subgroup.comap_mono (Subgroup.zpowers_le_of_mem h)

private theorem generated_over_eq_self_iff (H : Subgroup G) (a : G ⧸ H) :
    generatedOver H a = H ↔ a = 1 := by
  constructor
  · intro h
    have ha := (generated_over_le_iff (H := H) (K := H) le_rfl a).1 h.le
    obtain ⟨g, hg, rfl⟩ := ha
    exact (QuotientGroup.eq_one_iff g).2 hg
  · rintro rfl
    exact generated_over_one H

variable [Finite G]

/-- The sum indexed by the actual quotient elements in the normalizer congruence.
For an abelian group the normalizer of every subgroup is the whole group. -/
noncomputable def normalizerSum (H : Subgroup G) (u : Subgroup G → ℤ) : ℤ :=
  letI := Fintype.ofFinite (G ⧸ H)
  ∑ a : G ⧸ H, u (generatedOver H a)

open scoped Classical in
/-- The normalizer sum of a coset mark is the index times the number of quotient orbits. -/
theorem normalizer_sum_coset_mark (H K : Subgroup G) :
    normalizerSum H (fun L => cosetMark L K) =
      if H ≤ K then (H.index : ℤ) else 0 := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  by_cases hHK : H ≤ K
  · let f := QuotientGroup.mk' H
    have hi : (K.map f).index = K.index :=
      K.index_map_eq (QuotientGroup.mk'_surjective H) (by rwa [QuotientGroup.ker_mk'])
    have hcard : (univ.filter (fun a : G ⧸ H => a ∈ K.map f)).card = Nat.card (K.map f) := by
      letI : Fintype (K.map f) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype _ (by simp)).symm
    have hmul := (K.map f).index_mul_card
    rw [hi, ← Subgroup.index_eq_card] at hmul
    simp only [normalizerSum, coset_mark_eq_index, generated_over_le_iff hHK,
      Nat.cast_ite, Nat.cast_zero, if_pos hHK]
    change (∑ a : G ⧸ H, if a ∈ K.map f then (K.index : ℤ) else 0) = _
    rw [← sum_filter, sum_const, hcard, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, hmul]
  · have hz (a : G ⧸ H) : ¬ generatedOver H a ≤ K :=
      fun h => hHK ((le_generated_over H a).trans h)
    simp [normalizerSum, coset_mark_eq_index, hz, hHK]

/-- Math Workspace anchor: h-ffc32a51b4ea4d8c

Every abelian virtual coset combination satisfies all normalizer congruences. -/
theorem normalizer_sum_dvd_virtual_marks {I : Type*} [Fintype I] (S : I → Subgroup G)
    (c : I → ℤ) (H : Subgroup G) :
    (H.index : ℤ) ∣ normalizerSum H (fun L => ∑ j, c j * (cosetMark L (S j) : ℤ)) := by
  have hsum : normalizerSum H (fun L => ∑ j, c j * (cosetMark L (S j) : ℤ)) =
      ∑ j, c j * normalizerSum H (fun L => cosetMark L (S j)) := by
    unfold normalizerSum
    rw [sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  rw [hsum]
  apply Finset.dvd_sum
  intro j _
  rw [normalizer_sum_coset_mark]
  split
  · exact dvd_mul_left _ _
  · simp

/-- Math Workspace anchor: h-714bbcb0b625ae28

The quotient-element normalizer sums give exactly the adjacent-difference
criterion for prime-power cyclic groups. -/
theorem cyclic_prime_power_normalizer_average_iff [IsCyclic G] {p n : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ n) (u : Fin (n + 1) → ℤ) :
    (∀ H : Subgroup G, (H.index : ℤ) ∣ normalizerSum H
      (u ∘ (Equiv.ofBijective _ (prime_power_subgroup_bijective hp hG)).symm)) ↔
    ∀ k : Fin n, (p : ℤ) ^ (n - (k : ℕ)) ∣ u k.castSucc - u k.succ := by
  let E : Fin (n + 1) ≃ Subgroup G :=
    Equiv.ofBijective _ (prime_power_subgroup_bijective hp hG)
  let c := orbitCoefficients p n u
  let v := markCoordinates p n c
  have hV (H : Subgroup G) : (H.index : ℤ) ∣ normalizerSum H (v ∘ E.symm) := by
    have hform : v ∘ E.symm =
        fun L => ∑ j : Fin (n + 1), c j * (cosetMark L (primePowerSubgroup G p j) : ℤ) := by
      funext L
      change markCoordinates p n c (E.symm L) = _
      rw [mark_coordinates_eq_coset_sum hp hG]
      have hL : primePowerSubgroup G p (E.symm L) = L := E.apply_symm_apply L
      rw [hL]
    rw [hform]
    exact normalizer_sum_dvd_virtual_marks _ c H
  change (∀ H : Subgroup G, (H.index : ℤ) ∣ normalizerSum H (u ∘ E.symm)) ↔ _
  constructor
  · intro hU
    have hmatch (i : Fin (n + 1)) : ∀ j, i ≤ j → v j = u j := by
      induction i using Fin.reverseInduction with
      | last =>
          intro j hj
          rw [Fin.last_le_iff.mp hj]
          exact (mark_coordinates_last _ _ _).trans (orbit_coefficients_last _ _ _)
      | cast k ih =>
          intro j hj
          by_cases hj' : j = k.castSucc
          · subst j
            let i := k.castSucc
            let H := E i
            have hsum : normalizerSum H ((u - v) ∘ E.symm) = u i - v i := by
              unfold normalizerSum
              rw [sum_eq_single (1 : G ⧸ H)]
              · rw [generated_over_one]
                change u (E.symm (E i)) - v (E.symm (E i)) = _
                rw [E.symm_apply_apply]
              · intro a _ ha
                let t := E.symm (generatedOver H a)
                have ht : primePowerSubgroup G p t = generatedOver H a := E.apply_symm_apply _
                have hi : primePowerSubgroup G p i = H := rfl
                have hle : i ≤ t := (prime_power_subgroup_le_iff hp hG i t).1
                  (by rw [hi, ht]; exact le_generated_over H a)
                have hlt : i < t := lt_of_le_of_ne hle fun h => ha <|
                  (generated_over_eq_self_iff H a).1 (ht.symm.trans (congrArg E h.symm))
                have hs : k.succ ≤ t := by
                  exact (show (k : ℕ) + 1 ≤ (t : ℕ) from hlt)
                exact sub_eq_zero.mpr (ih t hs).symm
              · simp
            have hdiff : (H.index : ℤ) ∣ u i - v i := by
              rw [← hsum]
              simpa only [normalizerSum, Function.comp_apply, Pi.sub_apply, sum_sub_distrib] using
                dvd_sub (hU H) (hV H)
            change ((primePowerSubgroup G p i).index : ℤ) ∣ u i - v i at hdiff
            rw [index_prime_power_subgroup hp hG, Nat.cast_pow] at hdiff
            have hstep : v i = c i * (p : ℤ) ^ (n - (k : ℕ)) + u k.succ :=
              (mark_coordinates_step p n c k).trans (congrArg (_ + ·) (ih k.succ le_rfl))
            have hadj : (p : ℤ) ^ (n - (k : ℕ)) ∣ u i - u k.succ := by
              have hd := dvd_add hdiff (dvd_mul_left ((p : ℤ) ^ (n - (k : ℕ))) (c i))
              rw [hstep] at hd
              convert hd using 1
              omega
            change v i = u i
            rw [hstep]
            change orbitCoefficients p n u k.castSucc * _ + u k.succ = u k.castSucc
            rw [orbit_coefficients_cast_succ, Int.ediv_mul_cancel hadj, sub_add_cancel]
          · have hlt : k.castSucc < j := lt_of_le_of_ne hj (Ne.symm hj')
            exact ih j (show (k : ℕ) + 1 ≤ (j : ℕ) from hlt)
    have hsame : v = u := funext fun i => hmatch i i le_rfl
    rw [← hsame]
    exact (cyclic_prime_power_mark_criterion hp v).1 ⟨c, rfl, fun d h => by
      have h' := congrArg (orbitCoefficients p n) h
      rwa [orbit_coefficients_of_marks hp.ne_zero, orbit_coefficients_of_marks hp.ne_zero] at h'⟩
  · intro h H
    have hsame : v = u := marks_of_orbit_coefficients u h
    simpa only [hsame] using hV H

end NormalizerCongruences

end MathLibrary.AbstractAlgebra.CyclicMarks
