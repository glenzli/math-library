import MathLibrary.AbstractAlgebra.BurnsideIdempotents
import MathLibrary.AbstractAlgebra.CyclicMarks
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Units in two cyclic Burnside rings

The cyclic subgroup-order coordinates are identified with the integral mark
ring. The adjacent divisibilities then determine its possible unit marks.
-/

open scoped BigOperators Pointwise
open MathLibrary.AbstractAlgebra.BurnsideIdempotents
open MathLibrary.AbstractAlgebra.BurnsideMarkCriterion
open MathLibrary.AbstractAlgebra.CyclicMarks

namespace MathLibrary.AbstractAlgebra.CyclicBurnsideUnits

section Units

variable {G : Type*} [Group G] [Finite G]

@[simp] private theorem mark_one (H : Subgroup G) : mark (1 : BurnsideRing G) H = 1 := rfl

@[simp] private theorem mark_neg_one (H : Subgroup G) : mark (-1 : BurnsideRing G) H = -1 :=
  rfl

@[simp] private theorem mark_mul (x y : BurnsideRing G) (H : Subgroup G) :
    mark (x * y) H = mark x H * mark y H := rfl

theorem unit_mark_sign (u : (BurnsideRing G)ˣ) (H : Subgroup G) :
    mark (u : BurnsideRing G) H = 1 ∨ mark (u : BurnsideRing G) H = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one
    (v := mark (↑(u⁻¹) : BurnsideRing G) H)
  exact congrArg (fun x : BurnsideRing G => mark x H) (Units.mul_inv u)

private theorem mul_self_of_sign_marks (x : BurnsideRing G)
    (h : ∀ H : Subgroup G, mark x H = 1 ∨ mark x H = -1) : x * x = 1 := by
  apply ext_marks
  intro H
  rw [mark_mul, mark_one]
  rcases h H with hx | hx <;> rw [hx] <;> decide

/-- The negative of the one-point G-set as a unit. -/
noncomputable def negativeUnit (G : Type*) [Group G] [Finite G] : (BurnsideRing G)ˣ :=
  ⟨-1, -1, by simp, by simp⟩

private noncomputable def chooseNegative (G : Type*) [Group G] [Finite G] (s : Bool) : (BurnsideRing G)ˣ :=
  if s then negativeUnit G else 1

private def sign (s : Bool) : ℤ := if s then -1 else 1

private theorem sign_injective : Function.Injective sign := by
  intro a b
  cases a <;> cases b <;> decide

private theorem sign_ne_zero (s : Bool) : sign s ≠ 0 := by
  cases s <;> decide

private theorem exists_sign {a : ℤ} (h : a = 1 ∨ a = -1) : ∃ s, sign s = a := by
  rcases h with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

private theorem mark_choose_negative (s : Bool) (H : Subgroup G) :
    mark (chooseNegative G s : BurnsideRing G) H = sign s := by
  cases s <;> rfl

end Units

section CyclicMarks

variable {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]

local instance finiteSubgroup : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

noncomputable local instance : Fintype (SubgroupClass G) := Fintype.ofFinite _

omit [Finite G] [IsCyclic G] in
private theorem commutative_class_bijective :
    Function.Bijective (classOf (G := G)) := by
  constructor
  · intro H K h
    obtain ⟨g, hg⟩ := exists_conj_of_class_eq h
    exact hg.symm.trans (K.normal_of_comm.conjAct g)
  · intro j
    exact ⟨j.out, class_of_out j⟩

omit [IsCyclic G] in
private theorem mark_coset_action (H K : Subgroup G) :
    mark (ofAction (G := G) (G ⧸ K)) H = (CyclicMarks.cosetMark H K : ℤ) := by
  rw [of_action_cosets]
  change orbitMarks (singleCoeff (classOf K) 1) (classOf H) = _
  rw [orbit_marks_single, one_mul, mark_entry_of_subgroups]
  rfl

private theorem mark_in_subgroup_order {p n : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ n) (c : VirtualGSet G) (i : Fin (n + 1)) :
    mark (ofOrbitCoefficients c) (primePowerSubgroup G p i) =
      markCoordinates p n (fun j => c (classOf (primePowerSubgroup G p j))) i := by
  classical
  let e : Fin (n + 1) ≃ SubgroupClass G :=
    (Equiv.ofBijective _ (prime_power_subgroup_bijective hp hG)).trans
      (Equiv.ofBijective classOf commutative_class_bijective)
  have he (j : Fin (n + 1)) : e j = classOf (primePowerSubgroup G p j) := rfl
  rw [mark_coordinates_eq_coset_sum hp hG]
  change (∑ j : SubgroupClass G, c j *
      (markEntry (classOf (primePowerSubgroup G p i)) j : ℤ)) = _
  symm
  apply Fintype.sum_equiv e
  intro j
  rw [he j, mark_entry_of_subgroups]
  rfl

/-- The cyclic adjacent-difference condition, in the integral mark ring. -/
theorem cyclic_mark_difference_dvd {p n : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (x : BurnsideRing G) (i : Fin n) :
    (p : ℤ) ^ (n - (i : ℕ)) ∣
      mark x (primePowerSubgroup G p i.castSucc) -
        mark x (primePowerSubgroup G p i.succ) := by
  obtain ⟨c, rfl⟩ := of_orbit_coefficients_bijective.surjective x
  rw [mark_in_subgroup_order hp hG, mark_in_subgroup_order hp hG,
    mark_coordinates_step, add_sub_cancel_right]
  exact dvd_mul_left _ _

private theorem eq_of_signs_of_dvd {a b m : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hm : 2 < m) (hd : m ∣ a - b) :
    a = b := by
  have hab : (a - b).natAbs ≤ 2 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
  have hm' : 2 < m.natAbs := by
    have hc : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by omega)
    omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (hab.trans_lt hm'))

private theorem unit_adjacent_marks_eq {p n : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (u : (BurnsideRing G)ˣ) (i : Fin n) (hm : (2 : ℤ) < (p : ℤ) ^ (n - (i : ℕ))) :
    mark (u : BurnsideRing G) (primePowerSubgroup G p i.castSucc) =
      mark (u : BurnsideRing G) (primePowerSubgroup G p i.succ) :=
  eq_of_signs_of_dvd (unit_mark_sign u _) (unit_mark_sign u _) hm
    (cyclic_mark_difference_dvd hp hG u i)

end CyclicMarks

abbrev C81 := Multiplicative (ZMod 81)
abbrev C16 := Multiplicative (ZMod 16)

private theorem card_c81 : Nat.card C81 = 3 ^ 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  decide

private theorem card_c16 : Nat.card C16 = 2 ^ 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  decide

private def subgroup81 (i : Fin 5) : Subgroup C81 := primePowerSubgroup C81 3 i

def subgroup16 (i : Fin 5) : Subgroup C16 := primePowerSubgroup C16 2 i

/-- The unique order-eight subgroup of the actual cyclic group of order sixteen. -/
def orderEightSubgroup : Subgroup C16 := subgroup16 3

theorem order_eight_subgroup_iff (H : Subgroup C16) :
    Nat.card H = 8 ↔ H = orderEightSubgroup := by
  have h := prime_power_subgroup_bijective Nat.prime_two card_c16
  obtain ⟨i, rfl⟩ := h.surjective H
  change Nat.card (primePowerSubgroup C16 2 i) = 8 ↔
    primePowerSubgroup C16 2 i = primePowerSubgroup C16 2 (3 : Fin 5)
  rw [card_prime_power_subgroup card_c16 i, h.injective.eq_iff]
  fin_cases i <;> decide

private theorem c81_all_unit_marks (u : (BurnsideRing C81)ˣ) (i : Fin 5) :
    mark (u : BurnsideRing C81) (subgroup81 i) = mark u (subgroup81 0) := by
  let v (j : Fin 5) := mark (u : BurnsideRing C81) (subgroup81 j)
  have hm (j : Fin 4) : v j.castSucc = v j.succ :=
    unit_adjacent_marks_eq Nat.prime_three card_c81 u j (by fin_cases j <;> decide)
  change v i = v 0
  fin_cases i
  · rfl
  · exact (hm 0).symm
  · exact ((hm 0).trans (hm 1)).symm
  · exact ((hm 0).trans ((hm 1).trans (hm 2))).symm
  · exact ((hm 0).trans ((hm 1).trans ((hm 2).trans (hm 3)))).symm

private theorem c16_proper_unit_marks (u : (BurnsideRing C16)ˣ) (i : Fin 4) :
    mark (u : BurnsideRing C16) (subgroup16 i.castSucc) = mark u (subgroup16 0) := by
  let v (j : Fin 5) := mark (u : BurnsideRing C16) (subgroup16 j)
  have hm (j : Fin 3) : v j.castSucc.castSucc = v j.castSucc.succ :=
    unit_adjacent_marks_eq Nat.prime_two card_c16 u j.castSucc (by fin_cases j <;> decide)
  change v i.castSucc = v 0
  fin_cases i
  · rfl
  · exact (hm 0).symm
  · exact ((hm 0).trans (hm 1)).symm
  · exact ((hm 0).trans ((hm 1).trans (hm 2))).symm

private theorem c81_unit_ext {u v : (BurnsideRing C81)ˣ}
    (h : mark (u : BurnsideRing C81) (subgroup81 0) = mark v (subgroup81 0)) : u = v := by
  apply Units.ext
  apply ext_marks
  intro H
  obtain ⟨i, rfl⟩ := (prime_power_subgroup_bijective Nat.prime_three card_c81).surjective H
  exact (c81_all_unit_marks u i).trans (h.trans (c81_all_unit_marks v i).symm)

private theorem c16_unit_ext {u v : (BurnsideRing C16)ˣ}
    (h0 : mark (u : BurnsideRing C16) (subgroup16 0) = mark v (subgroup16 0))
    (h4 : mark (u : BurnsideRing C16) (subgroup16 (Fin.last 4)) =
      mark v (subgroup16 (Fin.last 4))) : u = v := by
  apply Units.ext
  apply ext_marks
  intro H
  obtain ⟨i, rfl⟩ := (prime_power_subgroup_bijective Nat.prime_two card_c16).surjective H
  exact Fin.lastCases h4 (fun j =>
    (c16_proper_unit_marks u j).trans (h0.trans (c16_proper_unit_marks v j).symm)) i

/-- The nonconstant generator in the order-sixteen Burnside ring. -/
noncomputable def b16 : BurnsideRing C16 := 1 - ofAction (G := C16) (C16 ⧸ orderEightSubgroup)

theorem mark_b16 (i : Fin 5) :
    mark b16 (subgroup16 i) = if i = Fin.last 4 then 1 else -1 := by
  change 1 - mark (ofAction (G := C16) (C16 ⧸ orderEightSubgroup)) (subgroup16 i) = _
  rw [mark_coset_action]
  change 1 - (CyclicMarks.cosetMark (primePowerSubgroup C16 2 i)
    (primePowerSubgroup C16 2 (3 : Fin 5)) : ℤ) = _
  rw [prime_power_coset_mark Nat.prime_two card_c16]
  fin_cases i <;> decide

private theorem b16_self_mul : b16 * b16 = 1 := by
  apply mul_self_of_sign_marks
  intro H
  obtain ⟨i, rfl⟩ := (prime_power_subgroup_bijective Nat.prime_two card_c16).surjective H
  change mark b16 (subgroup16 i) = 1 ∨ mark b16 (subgroup16 i) = -1
  rw [mark_b16]
  split_ifs <;> simp

noncomputable def b16Unit : (BurnsideRing C16)ˣ := ⟨b16, b16, b16_self_mul, b16_self_mul⟩

private noncomputable def chooseEven (s t : Bool) : (BurnsideRing C16)ˣ :=
  chooseNegative C16 s * (if t then b16Unit else 1)

private theorem mark_choose_even_zero (s t : Bool) :
    mark (chooseEven s t : BurnsideRing C16) (subgroup16 0) = sign s * sign t := by
  change mark (chooseNegative C16 s : BurnsideRing C16) (subgroup16 0) *
    mark (↑(if t then b16Unit else 1) : BurnsideRing C16) (subgroup16 0) = _
  rw [mark_choose_negative]
  congr 1
  cases t
  · rfl
  · exact (mark_b16 0).trans (by decide)

private theorem mark_choose_even_top (s t : Bool) :
    mark (chooseEven s t : BurnsideRing C16) (subgroup16 (Fin.last 4)) = sign s := by
  change mark (chooseNegative C16 s : BurnsideRing C16) (subgroup16 (Fin.last 4)) *
    mark (↑(if t then b16Unit else 1) : BurnsideRing C16) (subgroup16 (Fin.last 4)) = _
  rw [mark_choose_negative]
  have h : mark (↑(if t then b16Unit else 1) : BurnsideRing C16) (subgroup16 (Fin.last 4)) = 1 := by
    cases t
    · rfl
    · change mark b16 (subgroup16 (Fin.last 4)) = 1
      rw [mark_b16, if_pos rfl]
  rw [h, mul_one]

/-- All units in the order-eighty-one Burnside ring are the two constant signs. -/
noncomputable def c81Units : Bool ≃ (BurnsideRing C81)ˣ :=
  Equiv.ofBijective (chooseNegative C81) ⟨by
    intro s t h
    apply sign_injective
    have hm := congrArg (fun u : (BurnsideRing C81)ˣ => mark (u : BurnsideRing C81) (subgroup81 0)) h
    simpa only [mark_choose_negative] using hm,
    by
      intro u
      obtain ⟨s, hs⟩ := exists_sign (unit_mark_sign u (subgroup81 0))
      exact ⟨s, c81_unit_ext ((mark_choose_negative s (subgroup81 0)).trans hs)⟩⟩

private theorem sign_switch (s t : Bool) : sign s * sign (if s then !t else t) = sign t := by
  cases s <;> cases t <;> decide

/-- The four units in the order-sixteen Burnside ring are the products of the two generators. -/
noncomputable def c16Units : (Bool × Bool) ≃ (BurnsideRing C16)ˣ :=
  Equiv.ofBijective (fun s => chooseEven s.1 s.2) ⟨by
    intro s t h
    have h4 := congrArg (fun u : (BurnsideRing C16)ˣ =>
      mark (u : BurnsideRing C16) (subgroup16 (Fin.last 4))) h
    have h0 := congrArg (fun u : (BurnsideRing C16)ˣ => mark (u : BurnsideRing C16) (subgroup16 0)) h
    have hs : s.1 = t.1 := sign_injective (by simpa only [mark_choose_even_top] using h4)
    have ht : sign s.1 * sign s.2 = sign t.1 * sign t.2 := by
      simpa only [mark_choose_even_zero] using h0
    rw [hs] at ht
    exact Prod.ext hs (sign_injective (mul_left_cancel₀ (sign_ne_zero t.1) ht)),
    by
      intro u
      obtain ⟨s, hs⟩ := exists_sign (unit_mark_sign u (subgroup16 (Fin.last 4)))
      obtain ⟨t, ht⟩ := exists_sign (unit_mark_sign u (subgroup16 0))
      refine ⟨(s, if s then !t else t), c16_unit_ext ?_ ?_⟩
      · rw [mark_choose_even_zero, sign_switch, ht]
      · exact (mark_choose_even_top _ _).trans hs⟩

/-- Math Workspace anchor: h-49e4e3dc8367412b. There are two units in the Burnside ring of the cyclic group of order 81. -/
theorem c81_unit_count : Nat.card ((BurnsideRing C81)ˣ) = 2 := by
  rw [Nat.card_congr c81Units.symm, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Math Workspace anchor: h-49e4e3dc8367412b. There are four units in the Burnside ring of the cyclic group of order 16. -/
theorem c16_unit_count : Nat.card ((BurnsideRing C16)ˣ) = 4 := by
  rw [Nat.card_congr c16Units.symm, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool]

theorem c81_unit_cases (u : (BurnsideRing C81)ˣ) : u = 1 ∨ u = negativeUnit C81 := by
  obtain ⟨s, rfl⟩ := c81Units.surjective u
  change chooseNegative C81 s = 1 ∨ chooseNegative C81 s = negativeUnit C81
  cases s <;> simp [chooseNegative]

theorem c16_unit_cases (u : (BurnsideRing C16)ˣ) :
    u = 1 ∨ u = negativeUnit C16 ∨ u = b16Unit ∨ u = negativeUnit C16 * b16Unit := by
  obtain ⟨⟨s, t⟩, rfl⟩ := c16Units.surjective u
  change chooseEven s t = 1 ∨ chooseEven s t = negativeUnit C16 ∨
    chooseEven s t = b16Unit ∨ chooseEven s t = negativeUnit C16 * b16Unit
  cases s <;> cases t <;> simp [chooseEven, chooseNegative]

/-- Math Workspace anchor: h-49e4e3dc8367412b. The constant negative unit generates all the units for order 81. -/
theorem c81_unit_generators :
    Subgroup.closure ({negativeUnit C81} : Set (BurnsideRing C81)ˣ) = ⊤ := by
  apply top_unique
  intro u _
  rcases c81_unit_cases u with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (Set.mem_singleton _)

/-- Math Workspace anchor: h-49e4e3dc8367412b. The constant negative unit and the index-two orbit difference generate all the units. -/
theorem c16_unit_generators :
    Subgroup.closure ({negativeUnit C16, b16Unit} : Set (BurnsideRing C16)ˣ) = ⊤ := by
  let S := Subgroup.closure ({negativeUnit C16, b16Unit} : Set (BurnsideRing C16)ˣ)
  have hminus : negativeUnit C16 ∈ S := Subgroup.subset_closure (by simp)
  have hb : b16Unit ∈ S := Subgroup.subset_closure (by simp)
  apply top_unique
  intro u _
  rcases c16_unit_cases u with rfl | rfl | rfl | rfl
  · exact S.one_mem
  · exact hminus
  · exact hb
  · exact S.mul_mem hminus hb

theorem c16_generators_distinct : negativeUnit C16 ≠ b16Unit := by
  intro h
  have hm := congrArg (fun u : (BurnsideRing C16)ˣ =>
    mark (u : BurnsideRing C16) (subgroup16 (Fin.last 4))) h
  change (-1 : ℤ) = mark b16 (subgroup16 (Fin.last 4)) at hm
  rw [mark_b16, if_pos rfl] at hm
  omega

/-- Math Workspace anchor: h-49e4e3dc8367412b. Both generators for order 16 have order two. -/
theorem c16_generator_orders : orderOf (negativeUnit C16) = 2 ∧ orderOf b16Unit = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · apply orderOf_eq_prime
    · rw [pow_two]
      apply Units.ext
      change (-1 : BurnsideRing C16) * -1 = 1
      simp
    · intro h
      have hm := congrArg (fun u : (BurnsideRing C16)ˣ => mark (u : BurnsideRing C16) (subgroup16 0)) h
      change (-1 : ℤ) = 1 at hm
      omega
  · apply orderOf_eq_prime
    · rw [pow_two]
      exact Units.ext b16_self_mul
    · intro h
      have hm := congrArg (fun u : (BurnsideRing C16)ˣ => mark (u : BurnsideRing C16) (subgroup16 0)) h
      change mark b16 (subgroup16 0) = 1 at hm
      rw [mark_b16] at hm
      have hn : (0 : Fin 5) ≠ Fin.last 4 := by decide
      rw [if_neg hn] at hm
      omega

private theorem top_coset_c16 :
    ofAction (G := C16) (C16 ⧸ (⊤ : Subgroup C16)) = 1 := by
  apply ext_marks
  intro H
  rw [mark_coset_action, coset_mark_eq_index, if_pos le_top, Subgroup.index_top, mark_one, Nat.cast_one]

/-- Math Workspace anchor: h-49e4e3dc8367412b

The generator is the difference of the actual one-point and order-eight stabilizer orbits. -/
theorem b16_orbit_difference :
    b16 = ofOrbitCoefficients
      (singleCoeff (classOf (⊤ : Subgroup C16)) 1 - singleCoeff (classOf orderEightSubgroup) 1) := by
  rw [b16, ← top_coset_c16, of_action_cosets (⊤ : Subgroup C16),
    of_action_cosets orderEightSubgroup]
  apply Subtype.ext
  exact (orbit_marks_sub _ _).symm

end MathLibrary.AbstractAlgebra.CyclicBurnsideUnits
