import MathLibrary.AbstractAlgebra.NormalizerCosetMarks
import Mathlib.Data.Finset.Max

/-!
# The integral Burnside mark criterion

A virtual finite set is represented by its integer coefficients in the
transitive orbit basis. Its marks are computed using actual left-coset actions.
-/

open scoped BigOperators Pointwise
open MathLibrary.AbstractAlgebra.NormalizerCosetMarks

namespace MathLibrary.AbstractAlgebra.BurnsideMarkCriterion

variable {G : Type*} [Group G]

abbrev SubgroupClass (G : Type*) [Group G] :=
  MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)

abbrev VirtualGSet (G : Type*) [Group G] := SubgroupClass G → ℤ

def classOf (H : Subgroup G) : SubgroupClass G := Quotient.mk'' H

@[simp]
theorem class_of_out (i : SubgroupClass G) : classOf i.out = i :=
  Quotient.out_eq' i

@[simp]
theorem class_of_conj (g : ConjAct G) (H : Subgroup G) :
    classOf (g • H) = classOf H :=
  Quotient.sound ⟨g, rfl⟩

theorem exists_conj_of_class_eq {H K : Subgroup G} (h : classOf H = classOf K) :
    ∃ g : ConjAct G, g • K = H :=
  Quotient.exact h

noncomputable def subgroupOrder (i : SubgroupClass G) : ℕ := Nat.card i.out

@[simp]
theorem subgroup_order_of (H : Subgroup G) : subgroupOrder (classOf H) = Nat.card H := by
  obtain ⟨g, hg⟩ := exists_conj_of_class_eq (class_of_out (classOf H))
  rw [subgroupOrder, ← hg]
  exact (Nat.card_congr (Subgroup.equivSMul g H).toEquiv).symm

/-- Entry of the table of marks in the orbit basis. -/
noncomputable def markEntry (i j : SubgroupClass G) : ℕ := cosetMark i.out j.out

theorem mark_entry_of (H : Subgroup G) (j : SubgroupClass G) :
    markEntry (classOf H) j = cosetMark H j.out := by
  obtain ⟨g, hg⟩ := exists_conj_of_class_eq (class_of_out (classOf H))
  change actionMark (classOf H).out (G ⧸ j.out) = actionMark H (G ⧸ j.out)
  rw [← hg, action_mark_conj]

theorem mark_entry_of_subgroups (H K : Subgroup G) :
    markEntry (classOf H) (classOf K) = cosetMark H K := by
  rw [mark_entry_of]
  obtain ⟨g, hg⟩ := exists_conj_of_class_eq (class_of_out (classOf K))
  rw [← hg]
  exact coset_mark_conj_right H K (ConjAct.ofConjAct g)

noncomputable def diagonalSize (i : SubgroupClass G) : ℕ :=
  Nat.card (NormalizerQuotient i.out)

section Finite

variable [Finite G]

local instance : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

noncomputable local instance : Fintype (SubgroupClass G) := Fintype.ofFinite _

theorem diagonal_size_pos (i : SubgroupClass G) : 0 < diagonalSize i := Nat.card_pos

theorem diagonal_entry (i : SubgroupClass G) : markEntry i i = diagonalSize i :=
  diagonal_coset_mark i.out

/-- A nonzero entry is above the diagonal by subgroup order, with equality only in its class. -/
theorem order_le_of_entry_ne_zero {i j : SubgroupClass G} (h : markEntry i j ≠ 0) :
    subgroupOrder i ≤ subgroupOrder j ∧ (subgroupOrder i = subgroupOrder j → i = j) := by
  let H := i.out
  let K := j.out
  obtain ⟨g, hle⟩ := conjugate_contains_of_mark_ne_zero H K h
  let a := ConjAct.toConjAct g
  have hc : Nat.card (a • K : Subgroup G) = Nat.card K :=
    (Nat.card_congr (Subgroup.equivSMul a K).toEquiv).symm
  have horder := Subgroup.card_le_of_le hle
  change Nat.card H ≤ Nat.card (a • K : Subgroup G) at horder
  rw [hc] at horder
  refine ⟨horder, fun hEq => ?_⟩
  have hEq' : H = a • K := Subgroup.eq_of_le_of_card_ge hle (hc.trans hEq.symm).le
  calc
    i = classOf H := (class_of_out i).symm
    _ = classOf (a • K) := congrArg classOf hEq'
    _ = j := (class_of_conj a K).trans (class_of_out j)

theorem mark_entry_eq_zero_of_order {i j : SubgroupClass G}
    (h : subgroupOrder j ≤ subgroupOrder i) (hne : i ≠ j) : markEntry i j = 0 := by
  by_contra hmark
  have ⟨hle, heq⟩ := order_le_of_entry_ne_zero hmark
  exact hne (heq (le_antisymm hle h))

/-- Evaluate a virtual finite set by summing the marks of its transitive coset actions. -/
noncomputable def orbitMarks (c : VirtualGSet G) (i : SubgroupClass G) : ℤ :=
  ∑ j, c j * (markEntry i j : ℤ)

theorem orbit_marks_add (a b : VirtualGSet G) :
    orbitMarks (a + b) = orbitMarks a + orbitMarks b := by
  funext i
  simp [orbitMarks, add_mul, Finset.sum_add_distrib]

theorem orbit_marks_sub (a b : VirtualGSet G) :
    orbitMarks (a - b) = orbitMarks a - orbitMarks b := by
  funext i
  simp [orbitMarks, sub_mul, Finset.sum_sub_distrib]

open scoped Classical in
/-- A single orbit class with a specified coefficient. -/
noncomputable def singleCoeff (i : SubgroupClass G) (q : ℤ) : VirtualGSet G :=
  fun j => if j = i then q else 0

theorem orbit_marks_single (i j : SubgroupClass G) (q : ℤ) :
    orbitMarks (singleCoeff i q) j = q * (markEntry j i : ℤ) := by
  classical
  unfold orbitMarks
  rw [Finset.sum_eq_single i]
  · simp [singleCoeff]
  · intro j _ hj
    simp [singleCoeff, hj]
  · simp

/-- The divisibility tests of the normalizer quotient criterion. -/
def SatisfiesAverages (u : SubgroupClass G → ℤ) : Prop :=
  ∀ H : Subgroup G, (Nat.card (NormalizerQuotient H) : ℤ) ∣ normalizerSum H (u ∘ classOf)

theorem averages_sub {u v : SubgroupClass G → ℤ}
    (hu : SatisfiesAverages u) (hv : SatisfiesAverages v) : SatisfiesAverages (u - v) := by
  intro H
  simpa only [normalizerSum, Function.comp_apply, Pi.sub_apply, Finset.sum_sub_distrib] using
    dvd_sub (hu H) (hv H)

/-- The normalizer congruences of any integer combination of transitive actions. -/
theorem orbit_marks_satisfy_averages (c : VirtualGSet G) : SatisfiesAverages (orbitMarks c) := by
  intro H
  have hsum : normalizerSum H (orbitMarks c ∘ classOf) =
      ∑ j : SubgroupClass G, c j * normalizerSum H (fun K => cosetMark K j.out) := by
    unfold normalizerSum
    simp_rw [Function.comp_apply, orbitMarks, mark_entry_of]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  rw [hsum]
  apply Finset.dvd_sum
  intro j _
  exact dvd_mul_of_dvd_right (normalizer_sum_action_mark (X := G ⧸ j.out) H) (c j)

/-- Math Workspace anchor: h-ffc32a51b4ea4d8c

When all higher-order residual marks vanish, the diagonal entry divides this mark. -/
theorem maximal_residual_dvd (u : SubgroupClass G → ℤ) (hu : SatisfiesAverages u)
    (i : SubgroupClass G) (hbig : ∀ j, subgroupOrder i < subgroupOrder j → u j = 0) :
    (diagonalSize i : ℤ) ∣ u i := by
  have h := hu i.out
  have hsum : normalizerSum i.out (u ∘ classOf) = u i := by
    unfold normalizerSum
    rw [Finset.sum_eq_single 1]
    · simp [lifted_cyclic_one]
    · intro a _ ha
      apply hbig
      rw [subgroup_order_of]
      have hlt := lt_lifted_cyclic i.out a ha
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) (fun hEq => hlt.ne ?_)
      exact Subgroup.eq_of_le_of_card_ge hlt.le hEq.ge
    · simp
  rw [hsum] at h
  exact h

private theorem marks_reconstruct_on (s : Finset (SubgroupClass G)) :
    ∀ u : SubgroupClass G → ℤ, SatisfiesAverages u →
      (∀ j ∉ s, u j = 0) →
      (∀ i ∈ s, ∀ j ∉ s, subgroupOrder i ≤ subgroupOrder j) →
      ∃ c, orbitMarks c = u := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u hu hz hcut
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := s.exists_max_image subgroupOrder hs
      have hdiv := maximal_residual_dvd u hu i fun j hj =>
        hz j (fun hm => (not_lt_of_ge (hmax j hm)) hj)
      let q := u i / (diagonalSize i : ℤ)
      have hmul : q * (diagonalSize i : ℤ) = u i := Int.ediv_mul_cancel hdiv
      let a := singleCoeff i q
      let v := u - orbitMarks a
      have hv : SatisfiesAverages v := averages_sub hu (orbit_marks_satisfy_averages a)
      have hz' (j : SubgroupClass G) (hj : j ∉ s.erase i) : v j = 0 := by
        by_cases hji : j = i
        · subst j
          change u i - orbitMarks (singleCoeff i q) i = 0
          rw [orbit_marks_single, diagonal_entry, hmul, sub_self]
        · have hj' : j ∉ s := fun hm => hj (Finset.mem_erase.2 ⟨hji, hm⟩)
          change u j - orbitMarks (singleCoeff i q) j = 0
          rw [hz j hj', orbit_marks_single, mark_entry_eq_zero_of_order (hcut i hi j hj') hji,
            Nat.cast_zero, mul_zero, sub_self]
      have hcut' (k : SubgroupClass G) (hk : k ∈ s.erase i)
          (j : SubgroupClass G) (hj : j ∉ s.erase i) : subgroupOrder k ≤ subgroupOrder j := by
        by_cases hji : j = i
        · rw [hji]
          exact hmax k (Finset.mem_of_mem_erase hk)
        · exact hcut k (Finset.mem_of_mem_erase hk) j (fun hm => hj (Finset.mem_erase.2 ⟨hji, hm⟩))
      obtain ⟨b, hb⟩ := ih (s.erase i) (Finset.erase_ssubset hi) v hv hz' hcut'
      refine ⟨b + a, ?_⟩
      rw [orbit_marks_add, hb]
      exact sub_add_cancel u (orbitMarks a)
    · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
      refine ⟨0, ?_⟩
      funext j
      have hj : j ∉ s := by simp [hs']
      simp [orbitMarks, hz j hj]

/-- The row of a maximal remaining orbit class recovers its coefficient by division. -/
theorem maximal_order_coefficient (c : VirtualGSet G) (i : SubgroupClass G)
    (hbig : ∀ j, subgroupOrder i < subgroupOrder j → c j = 0) :
    orbitMarks c i = c i * (diagonalSize i : ℤ) := by
  classical
  unfold orbitMarks
  rw [Finset.sum_eq_single i]
  · rw [diagonal_entry]
  · intro j _ hji
    by_cases h : subgroupOrder i < subgroupOrder j
    · rw [hbig j h, zero_mul]
    · rw [mark_entry_eq_zero_of_order (le_of_not_gt h) hji.symm, Nat.cast_zero, mul_zero]
  · simp

/-- Math Workspace anchor: h-ffc32a51b4ea4d8c

Divide the current maximal-order mark by the diagonal quotient size. -/
theorem maximal_order_coefficient_eq_div (c : VirtualGSet G) (i : SubgroupClass G)
    (hbig : ∀ j, subgroupOrder i < subgroupOrder j → c j = 0) :
    c i = orbitMarks c i / (diagonalSize i : ℤ) := by
  rw [maximal_order_coefficient c i hbig,
    Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr (diagonal_size_pos i).ne')]

/-- Math Workspace anchor: h-ffc32a51b4ea4d8c

The subgroup marks distinguish virtual finite sets. -/
theorem orbit_marks_injective : Function.Injective (orbitMarks (G := G)) := by
  classical
  intro a b hab
  let d := a - b
  have hd : orbitMarks d = 0 := by
    change orbitMarks (a - b) = 0
    rw [orbit_marks_sub, hab, sub_self]
  apply sub_eq_zero.mp
  change d = 0
  funext i
  change d i = 0
  by_contra hi
  let s := Finset.univ.filter (fun j => d j ≠ 0)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image subgroupOrder hs
  have hbig (j : SubgroupClass G) (hj : subgroupOrder k < subgroupOrder j) : d j = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩))) hj
  have hzero : orbitMarks d k = 0 := congrFun hd k
  rw [maximal_order_coefficient d k hbig] at hzero
  exact (Finset.mem_filter.1 hk).2 <|
    (mul_eq_zero.1 hzero).resolve_right (Int.natCast_ne_zero.mpr (diagonal_size_pos k).ne')

/-- Math Workspace anchor: h-ffc32a51b4ea4d8c

The quotient normalizer congruences characterize integral orbit coefficients. -/
theorem integral_mark_criterion (u : SubgroupClass G → ℤ) :
    (∃! c, orbitMarks c = u) ↔ SatisfiesAverages u := by
  classical
  constructor
  · rintro ⟨c, rfl, _⟩
    exact orbit_marks_satisfy_averages c
  · intro h
    obtain ⟨c, hc⟩ := marks_reconstruct_on Finset.univ u h
      (fun j hj => False.elim (hj (Finset.mem_univ j)))
      (fun _ _ j hj => False.elim (hj (Finset.mem_univ j)))
    exact ⟨c, hc, fun d hd => orbit_marks_injective (hd.trans hc.symm)⟩

/-- Math Workspace anchor: h-ffc32a51b4ea4d8c

The textbook form, for a conjugacy-invariant family on all subgroups. -/
theorem integral_mark_criterion_on_subgroups (u : Subgroup G → ℤ)
    (hu : ∀ (g : ConjAct G) (H : Subgroup G), u (g • H) = u H) :
    (∃! c, ∀ H, orbitMarks c (classOf H) = u H) ↔
      (∀ H, (Nat.card (NormalizerQuotient H) : ℤ) ∣ normalizerSum H u) := by
  let v (i : SubgroupClass G) := u i.out
  have hclass (H : Subgroup G) : v (classOf H) = u H := by
    obtain ⟨g, hg⟩ := exists_conj_of_class_eq (class_of_out (classOf H))
    change u (classOf H).out = u H
    rw [← hg, hu]
  have hv : v ∘ classOf = u := funext hclass
  have hcoeff (c : VirtualGSet G) : (∀ H, orbitMarks c (classOf H) = u H) ↔ orbitMarks c = v := by
    constructor
    · intro hc
      funext i
      simpa only [class_of_out] using hc i.out
    · intro hc H
      rw [hc, hclass]
  have hcong : (∀ H, (Nat.card (NormalizerQuotient H) : ℤ) ∣ normalizerSum H u) ↔
      SatisfiesAverages v := by
    unfold SatisfiesAverages
    rw [hv]
  rw [hcong, ← integral_mark_criterion v]
  simp only [hcoeff]

end Finite

end MathLibrary.AbstractAlgebra.BurnsideMarkCriterion
