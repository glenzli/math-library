import MathLibrary.AbstractAlgebra.CyclicMarks
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.Divisors

/-!
# Normalizer mark computations

We evaluate sums over the group quotients in the Burnside mark criterion and
identify the marks of concrete transitive actions.
-/

open scoped BigOperators
open Finset
open MathLibrary.AbstractAlgebra.CyclicMarks

namespace MathLibrary.AbstractAlgebra.NormalizerMarkExamples

universe u v

section Cyclic

variable {G : Type u} [CommGroup G] [Finite G] [IsCyclic G]

/-- The subgroup of a cyclic group of order d, whenever d divides the group order. -/
def orderSubgroup (G : Type u) [CommGroup G] (d : ℕ) : Subgroup G :=
  (powMonoidHom d : G →* G).ker

theorem card_order_subgroup {d : ℕ} (hd : d ∣ Nat.card G) :
    Nat.card (orderSubgroup G d) = d := by
  rw [orderSubgroup, IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]

theorem order_subgroup_card (H : Subgroup G) : orderSubgroup G (Nat.card H) = H := by
  refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · intro g hg
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨g, hg⟩ : H)))
  · rw [card_order_subgroup H.card_subgroup_dvd_card]

omit [IsCyclic G] in
theorem card_generated_over (H : Subgroup G) (a : G ⧸ H) :
    Nat.card (generatedOver H a) = Nat.card H * orderOf a := by
  let K := generatedOver H a
  let f := QuotientGroup.mk' H
  have hm : K.map f = Subgroup.zpowers a :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) _
  have hi : (K.map f).index = K.index :=
    K.index_map_eq (QuotientGroup.mk'_surjective H) (by
      rw [QuotientGroup.ker_mk']
      exact le_generated_over H a)
  have hq := (K.map f).index_mul_card
  rw [hi, hm, Nat.card_zpowers, ← H.index_eq_card] at hq
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K)))
  calc
    K.index * Nat.card K = Nat.card G := K.index_mul_card
    _ = H.index * Nat.card H := H.index_mul_card.symm
    _ = K.index * (Nat.card H * orderOf a) := by rw [← hq]; ac_rfl

/-- A cyclic quotient has exactly the totient of d elements of each possible order d. -/
theorem normalizer_sum_cyclic (H : Subgroup G) (u : Subgroup G → ℤ) :
    normalizerSum H u = ∑ d ∈ H.index.divisors,
      (Nat.totient d : ℤ) * u (orderSubgroup G (Nat.card H * d)) := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  letI : IsCyclic (G ⧸ H) :=
    isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  let f (d : ℕ) := u (orderSubgroup G (Nat.card H * d))
  have hdiv (a : G ⧸ H) : orderOf a ∈ H.index.divisors :=
    Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard a, Subgroup.index_ne_zero_of_finite⟩
  unfold normalizerSum
  calc
    (∑ a : G ⧸ H, u (generatedOver H a)) = ∑ a : G ⧸ H, f (orderOf a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← order_subgroup_card (generatedOver H a), card_generated_over]
    _ = ∑ d ∈ H.index.divisors, ∑ _a ∈ univ.filter (fun a : G ⧸ H => orderOf a = d), f d :=
      (Finset.sum_fiberwise_of_maps_to' (g := orderOf) (fun a _ => hdiv a) f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hcard : Fintype.card (G ⧸ H) = H.index := Nat.card_eq_fintype_card.symm
      have hd' : d ∣ Fintype.card (G ⧸ H) := hcard.symm ▸ Nat.dvd_of_mem_divisors hd
      rw [sum_const, IsCyclic.card_orderOf_eq_totient hd']
      rfl

/-- Math Workspace anchor: h-cfccb445305fded3

The subgroups of the order-six cyclic group are exactly its four order kernels. -/
theorem order_six_subgroups (hG : Nat.card G = 6) (H : Subgroup G) :
    H = orderSubgroup G 1 ∨ H = orderSubgroup G 2 ∨
    H = orderSubgroup G 3 ∨ H = orderSubgroup G 6 := by
  have hd : Nat.card H ∈ (6 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide] at hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with hd | hd | hd | hd
  · exact Or.inl (hd ▸ (order_subgroup_card H).symm)
  · exact Or.inr (Or.inl (hd ▸ (order_subgroup_card H).symm))
  · exact Or.inr (Or.inr (Or.inl (hd ▸ (order_subgroup_card H).symm)))
  · exact Or.inr (Or.inr (Or.inr (hd ▸ (order_subgroup_card H).symm)))

private theorem cyclic_subgroup_index {d : ℕ} (hd : d ∣ Nat.card G) (hd0 : 0 < d) :
    (orderSubgroup G d).index = Nat.card G / d := by
  have h := (orderSubgroup G d).index_mul_card
  rw [card_order_subgroup hd] at h
  exact (Nat.div_eq_of_eq_mul_left hd0 h.symm).symm

theorem order_six_indices (hG : Nat.card G = 6) :
    (orderSubgroup G 1).index = 6 ∧ (orderSubgroup G 2).index = 3 ∧
    (orderSubgroup G 3).index = 2 ∧ (orderSubgroup G 6).index = 1 := by
  have h (d : ℕ) (hd : d ∣ 6) (hd0 : 0 < d) : (orderSubgroup G d).index = 6 / d := by
    rw [cyclic_subgroup_index (hG.symm ▸ hd) hd0, hG]
  exact ⟨h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), h 6 (by decide) (by decide)⟩

/-- Math Workspace anchor: h-cfccb445305fded3

The four normalizer sums, including the trivial top-subgroup congruence. -/
theorem order_six_normalizer_sums (hG : Nat.card G = 6) (u : Subgroup G → ℤ) :
    normalizerSum (orderSubgroup G 1) u =
      u (orderSubgroup G 1) + u (orderSubgroup G 2) + 2 * u (orderSubgroup G 3) +
        2 * u (orderSubgroup G 6) ∧
    normalizerSum (orderSubgroup G 2) u = u (orderSubgroup G 2) + 2 * u (orderSubgroup G 6) ∧
    normalizerSum (orderSubgroup G 3) u = u (orderSubgroup G 3) + u (orderSubgroup G 6) ∧
    normalizerSum (orderSubgroup G 6) u = u (orderSubgroup G 6) := by
  obtain ⟨h1, h2, h3, h6⟩ := order_six_indices hG
  have hc (d : ℕ) (hd : d ∣ 6) : Nat.card (orderSubgroup G d) = d :=
    card_order_subgroup (hG.symm ▸ hd)
  have d6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have d3 : (3 : ℕ).divisors = {1, 3} := by decide
  have d2 : (2 : ℕ).divisors = {1, 2} := by decide
  have t3 : Nat.totient 3 = 2 := by decide
  have t6 : Nat.totient 6 = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normalizer_sum_cyclic, h1, d6, hc 1 (by decide)]
    norm_num [Finset.sum_insert, t3, t6, add_assoc]
  · rw [normalizer_sum_cyclic, h2, d3, hc 2 (by decide)]
    norm_num [Finset.sum_insert, t3]
  · rw [normalizer_sum_cyclic, h3, d2, hc 3 (by decide)]
    norm_num [Finset.sum_insert]
  · rw [normalizer_sum_cyclic, h6, Nat.divisors_one, hc 6 (by decide)]
    norm_num

/-- Math Workspace anchor: h-cfccb445305fded3

The congruences for all subgroups are precisely the three displayed tests. -/
theorem order_six_all_congruences (hG : Nat.card G = 6) (u : Subgroup G → ℤ) :
    (∀ H, (H.index : ℤ) ∣ normalizerSum H u) ↔
      (6 : ℤ) ∣ u (orderSubgroup G 1) + u (orderSubgroup G 2) +
        2 * u (orderSubgroup G 3) + 2 * u (orderSubgroup G 6) ∧
      (3 : ℤ) ∣ u (orderSubgroup G 2) + 2 * u (orderSubgroup G 6) ∧
      (2 : ℤ) ∣ u (orderSubgroup G 3) + u (orderSubgroup G 6) := by
  obtain ⟨hi1, hi2, hi3, hi6⟩ := order_six_indices hG
  obtain ⟨hs1, hs2, hs3, hs6⟩ := order_six_normalizer_sums hG u
  constructor
  · intro h
    exact ⟨by simpa only [hi1, hs1] using h (orderSubgroup G 1),
      by simpa only [hi2, hs2] using h (orderSubgroup G 2),
      by simpa only [hi3, hs3] using h (orderSubgroup G 3)⟩
  · rintro ⟨h1, h2, h3⟩ H
    rcases order_six_subgroups hG H with rfl | rfl | rfl | rfl
    · simpa only [hi1, hs1] using h1
    · simpa only [hi2, hs2] using h2
    · simpa only [hi3, hs3] using h3
    · rw [hi6, Nat.cast_one, hs6]; exact one_dvd _

theorem order_six_sample_formulas (hG : Nat.card G = 6) (u : Subgroup G → ℤ)
    (hu1 : u (orderSubgroup G 1) = 10) (hu2 : u (orderSubgroup G 2) = 4)
    (hu3 : u (orderSubgroup G 3) = 3) (hu6 : u (orderSubgroup G 6) = 1) :
    normalizerSum (orderSubgroup G 1) u = 22 ∧
    normalizerSum (orderSubgroup G 2) u = 6 ∧
    normalizerSum (orderSubgroup G 3) u = 4 ∧
    ¬ (6 : ℤ) ∣ normalizerSum (orderSubgroup G 1) u ∧
    (3 : ℤ) ∣ normalizerSum (orderSubgroup G 2) u ∧
    (2 : ℤ) ∣ normalizerSum (orderSubgroup G 3) u := by
  obtain ⟨hs1, hs2, hs3, _⟩ := order_six_normalizer_sums hG u
  norm_num [hs1, hs2, hs3, hu1, hu2, hu3, hu6]

/-- Math Workspace anchor: h-cfccb445305fded3

The sample marks fail the six-quotient congruence for every virtual coset combination. -/
theorem order_six_sample_no_virtual_action (hG : Nat.card G = 6) (u : Subgroup G → ℤ)
    (hu1 : u (orderSubgroup G 1) = 10) (hu2 : u (orderSubgroup G 2) = 4)
    (hu3 : u (orderSubgroup G 3) = 3) (hu6 : u (orderSubgroup G 6) = 1)
    {I : Type v} [Fintype I] (S : I → Subgroup G) (c : I → ℤ) :
    ¬ ∀ H, u H = ∑ i, c i * (cosetMark H (S i) : ℤ) := by
  intro h
  have heq : u = fun H => ∑ i, c i * (cosetMark H (S i) : ℤ) := funext h
  have hdvd := normalizer_sum_dvd_virtual_marks S c (orderSubgroup G 1)
  rw [← heq, (order_six_indices hG).1] at hdvd
  exact (order_six_sample_formulas hG u hu1 hu2 hu3 hu6).2.2.2.1 hdvd

end Cyclic

namespace DihedralEight

open DihedralGroup

abbrev D := DihedralGroup 4

def Z : Subgroup D := Subgroup.zpowers (r 2)
def C : Subgroup D := Subgroup.zpowers (r 1)
def A : Subgroup D := Subgroup.zpowers (sr 0)
def B : Subgroup D := Subgroup.zpowers (r 1 * sr 0)
def V : Subgroup D := Z ⊔ A
def W : Subgroup D := Z ⊔ B

private theorem reflection_zpowers_mem (i : ZMod 4) (g : D) :
    g ∈ Subgroup.zpowers (sr i) ↔ g = 1 ∨ g = sr i := by
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_sr]
  rw [show Finset.range 2 = {0, 1} by decide]
  simp only [Finset.image_insert, Finset.image_singleton, pow_zero, pow_one, mem_insert, mem_singleton]

private theorem mem_A (g : D) : g ∈ A ↔ g = 1 ∨ g = sr 0 :=
  reflection_zpowers_mem 0 g

/-- Math Workspace anchor: h-0dc41f900a5e910d

Rotations give one representative for each of the left cosets of A. -/
noncomputable def rotationCosetEquiv : ZMod 4 ≃ D ⧸ A := by
  refine Equiv.ofBijective (fun i => (r i : D)) ⟨?_, ?_⟩
  · intro i j hij
    have h := (mem_A _).1 (QuotientGroup.eq.1 hij)
    rw [inv_r, r_mul_r] at h
    rcases h with h | h
    · rw [one_def, r.injEq, neg_add_eq_zero] at h
      exact h
    · cases h
  · intro q
    refine Quotient.inductionOn' q fun x => ?_
    cases x with
    | r i => exact ⟨i, rfl⟩
    | sr i =>
        refine ⟨-i, QuotientGroup.eq.2 ?_⟩
        simp only [inv_r, neg_neg, r_mul_sr, sub_self]
        exact (mem_A _).2 (Or.inr rfl)

private theorem fixed_coset_iff (H : Subgroup D) (i : ZMod 4) :
    (rotationCosetEquiv i) ∈ MulAction.fixedPoints H (D ⧸ A) ↔
      H ≤ Subgroup.zpowers (sr (-(2 * i))) := by
  have hgo : rotationCosetEquiv i = r i • ((1 : D) : D ⧸ A) := by
    change ((r i : D) : D ⧸ A) = ((r i * 1 : D) : D ⧸ A)
    rw [mul_one]
  have hconj : (MulAut.conj (r i)).toMonoidHom (sr 0) = sr (-(2 * i)) := by
    change (r i * sr 0 * (r i)⁻¹ : D) = _
    simp only [r_mul_sr, inv_r, sr_mul_r, zero_sub, two_mul, neg_add]
  have hfix : rotationCosetEquiv i ∈ MulAction.fixedPoints H (D ⧸ A) ↔
      H ≤ MulAction.stabilizer D (rotationCosetEquiv i) :=
    ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.property⟩
  rw [hfix, hgo, MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient,
    A, MonoidHom.map_zpowers, hconj]

/-- The ordinary mark of the transitive action D/A. -/
noncomputable def mark (H : Subgroup D) : ℕ :=
  Nat.card (MulAction.fixedPoints H (D ⧸ A))

theorem mark_eq_rotation_count (H : Subgroup D) :
    mark H = Nat.card {i : ZMod 4 // H ≤ Subgroup.zpowers (sr (-(2 * i)))} :=
  (Nat.card_congr (rotationCosetEquiv.subtypeEquiv (fun i => (fixed_coset_iff H i).symm))).symm

private theorem member_zpowers_le {g : D} {H : Subgroup D} :
    Subgroup.zpowers g ≤ H ↔ g ∈ H :=
  ⟨fun h => h (Subgroup.mem_zpowers g), Subgroup.zpowers_le_of_mem⟩

private theorem mark_zero_of_Z_le {H : Subgroup D} (hZ : Z ≤ H) : mark H = 0 := by
  have hnot (i : ZMod 4) : ¬ H ≤ Subgroup.zpowers (sr (-(2 * i))) := by
    intro h
    have hm := member_zpowers_le.1 (hZ.trans h)
    rcases (reflection_zpowers_mem _ _).1 hm with hm | hm
    · exact (by decide : (r (2 : ZMod 4) : D) ≠ 1) hm
    · cases hm
  have he : ({i : ZMod 4 | H ≤ Subgroup.zpowers (sr (-(2 * i)))} : Set (ZMod 4)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr hnot
  rw [mark_eq_rotation_count]
  change Nat.card (↑({i : ZMod 4 | H ≤ Subgroup.zpowers (sr (-(2 * i)))} : Set _) : Type) = 0
  simp [he]

private theorem z_le_c : Z ≤ C := by
  apply member_zpowers_le.2
  change r (2 : ZMod 4) ∈ Subgroup.zpowers (r 1)
  exact r_one_pow (n := 4) 2 ▸
    (Subgroup.zpowers (r (1 : ZMod 4))).pow_mem (Subgroup.mem_zpowers _) 2

theorem mark_A : mark A = 2 := by
  have he : ({i : ZMod 4 | A ≤ Subgroup.zpowers (sr (-(2 * i)))} : Set (ZMod 4)) =
      {0, 2} := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, A, member_zpowers_le,
      reflection_zpowers_mem, one_def, reduceCtorEq, false_or, sr.injEq]
    fin_cases i
    · exact iff_of_true (by decide) (Or.inl rfl)
    · exact iff_of_false (by decide) (fun h => h.elim
        (by decide : (1 : ZMod 4) ≠ 0) (by decide : (1 : ZMod 4) ≠ 2))
    · exact iff_of_true (by decide) (Or.inr rfl)
    · exact iff_of_false (by decide) (fun h => h.elim
        (by decide : (3 : ZMod 4) ≠ 0) (by decide : (3 : ZMod 4) ≠ 2))
  rw [mark_eq_rotation_count]
  change Nat.card (↑({i : ZMod 4 | A ≤ Subgroup.zpowers (sr (-(2 * i)))} : Set _) : Type) = 2
  rw [he, Nat.card_coe_set_eq, Set.ncard_pair (by decide : (0 : ZMod 4) ≠ 2)]

theorem mark_B : mark B = 0 := by
  have he : ({i : ZMod 4 | B ≤ Subgroup.zpowers (sr (-(2 * i)))} : Set (ZMod 4)) = ∅ := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, B, member_zpowers_le,
      reflection_zpowers_mem, r_mul_sr]
    fin_cases i <;> decide
  rw [mark_eq_rotation_count]
  change Nat.card (↑({i : ZMod 4 | B ≤ Subgroup.zpowers (sr (-(2 * i)))} : Set _) : Type) = 0
  simp [he]

/-- Math Workspace anchor: h-0dc41f900a5e910d

All eight marks, ordered by the subgroup representatives in the statement. -/
theorem marks :
    mark ⊥ = 4 ∧ mark Z = 0 ∧ mark C = 0 ∧ mark A = 2 ∧
      mark B = 0 ∧ mark V = 0 ∧ mark W = 0 ∧ mark ⊤ = 0 := by
  refine ⟨?_, mark_zero_of_Z_le le_rfl, mark_zero_of_Z_le z_le_c, mark_A, mark_B,
    mark_zero_of_Z_le le_sup_left, mark_zero_of_Z_le le_sup_left, mark_zero_of_Z_le le_top⟩
  rw [mark_eq_rotation_count]
  simp [Nat.card_eq_fintype_card]

theorem central_rotation_commutes (g : D) :
    (r (2 : ZMod 4) : D) * g = g * r 2 := by
  cases g with
  | r i => simp only [r_mul_r, add_comm]
  | sr i =>
      rw [r_mul_sr, sr_mul_r, sr.injEq, sub_eq_add_neg]
      congr 1

theorem Z_ne_A : Z ≠ A := by
  intro h
  have hm : (r (2 : ZMod 4) : D) ∈ A := h ▸ Subgroup.mem_zpowers _
  exact (by decide : ¬ ((r (2 : ZMod 4) : D) = 1 ∨ r 2 = sr 0)) ((mem_A _).1 hm)

private theorem normalizes_A_iff (g : D) :
    g ∈ Subgroup.normalizer (A : Set D) ↔ g * sr 0 * g⁻¹ = sr 0 := by
  let e := MulAut.conj g
  change g ∈ Subgroup.normalizer (A : Set D) ↔ e (sr 0) = sr 0
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hg
    rcases (mem_A _).1 ((hg (sr 0)).1 ((mem_A _).2 (Or.inr rfl))) with hm | hm
    · have hs : (sr 0 : D) = 1 := e.injective (hm.trans (map_one e).symm)
      exact False.elim ((by decide : (sr 0 : D) ≠ 1) hs)
    · exact hm
  · intro h x
    change x ∈ A ↔ e x ∈ A
    rw [mem_A, mem_A]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (map_one e)
      · exact Or.inr h
    · rintro (h1 | h2)
      · exact Or.inl (e.injective (h1.trans (map_one e).symm))
      · exact Or.inr (e.injective (h2.trans h.symm))

theorem normalizer_A_card : Nat.card (Subgroup.normalizer (A : Set D)) = 4 := by
  have hset : (Subgroup.normalizer (A : Set D) : Set D) = {r 0, r 2, sr 0, sr 2} := by
    ext g
    rw [SetLike.mem_coe, normalizes_A_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases g with ⟨i⟩ | ⟨i⟩ <;> fin_cases i <;> decide
  change Nat.card (↑(Subgroup.normalizer (A : Set D) : Set D) : Type) = 4
  rw [hset, Nat.card_coe_set_eq]
  have h0 : (r 0 : D) ∉ ({r 2, sr 0, sr 2} : Set D) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have h2 : (r 2 : D) ∉ ({sr 0, sr 2} : Set D) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hs0 : (sr 0 : D) ∉ ({sr 2} : Set D) := by
    simp only [Set.mem_singleton_iff]
    decide
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem hs0, Set.ncard_singleton]

/-- Math Workspace anchor: h-0dc41f900a5e910d

The nonzero reflection mark is the normalizer index, 4 divided by 2. -/
theorem reflection_mark_eq_normalizer_index :
    mark A = A.relIndex (Subgroup.normalizer (A : Set D)) ∧
    Nat.card (Subgroup.normalizer (A : Set D)) = 4 ∧ Nat.card A = 2 := by
  have ha : Nat.card A = 2 := by rw [A, Nat.card_zpowers, orderOf_sr]
  let N := Subgroup.normalizer (A : Set D)
  let e := Subgroup.subgroupOfEquivOfLe A.le_normalizer
  have hs : Nat.card (A.subgroupOf N) = 2 := (Nat.card_congr e.toEquiv).trans ha
  have hi := (A.subgroupOf N).index_mul_card
  rw [hs, normalizer_A_card] at hi
  refine ⟨?_, normalizer_A_card, ha⟩
  rw [mark_A]
  change 2 = (A.subgroupOf N).index
  omega

/-- Left sides of the seven explicit normalizer congruences. -/
noncomputable def congruenceLeftSides : Fin 7 → ℤ :=
  ![(mark ⊥ : ℤ) + mark Z + 2 * mark C + 2 * mark A + 2 * mark B,
    (mark Z : ℤ) + mark C + mark V + mark W,
    (mark A : ℤ) + mark V, (mark B : ℤ) + mark W, (mark C : ℤ) + mark ⊤,
    (mark V : ℤ) + mark ⊤, (mark W : ℤ) + mark ⊤]

def congruenceModuli : Fin 7 → ℤ := ![8, 4, 2, 2, 2, 2, 2]

/-- Math Workspace anchor: h-0dc41f900a5e910d

Substituting the eight computed marks gives all seven required divisibilities. -/
theorem congruence_substitution :
    congruenceLeftSides = ![8, 0, 2, 0, 0, 0, 0] ∧
    ∀ i, congruenceModuli i ∣ congruenceLeftSides i := by
  obtain ⟨hO, hZ, hC, hA, hB, hV, hW, hG⟩ := marks
  have he : congruenceLeftSides = ![8, 0, 2, 0, 0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [congruenceLeftSides, hO, hZ, hC, hA, hB, hV, hW, hG]
  refine ⟨he, ?_⟩
  rw [he]
  intro i
  fin_cases i <;> decide

end DihedralEight

end MathLibrary.AbstractAlgebra.NormalizerMarkExamples
