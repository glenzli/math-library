import MathLibrary.Combinatorics.LatinSquares.AffineIncidence.FromArray
import MathLibrary.Combinatorics.LatinSquares.OrthogonalArrays
import Mathlib.Data.Finite.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Orthogonal arrays from affine planes

The columns are the actual parallel classes of the lines. Each row records
the lines through one point, using a separate labelling in each class.
-/

namespace MathLibrary.Combinatorics.LatinSquares.ArrayFromPlane

open AffineIncidence

universe u

variable {P : Type u} {lines : Set (Set P)} {n : ℕ}

/-- A line is a member of the given collection of point sets. -/
abbrev Line (lines : Set (Set P)) := ↥lines

/-- Parallel lines are equal or disjoint as subsets of points. -/
def Parallel (l m : Line lines) : Prop := l = m ∨ Disjoint l.val m.val

variable (h : IsAffinePlaneOfOrder lines n)

/-- The parallel axiom makes equality or disjointness an equivalence relation on lines. -/
def parallelSetoid : Setoid (Line lines) where
  r := Parallel
  iseqv := by
    refine ⟨fun l => Or.inl rfl, ?_, ?_⟩
    · intro l m hlm
      exact hlm.elim (fun e => Or.inl e.symm) (fun hd => Or.inr hd.symm)
    · intro l m k hlm hmk
      rcases hlm with rfl | hlm
      · exact hmk
      rcases hmk with rfl | hmk
      · exact Or.inr hlm
      by_cases hlk : Disjoint l.val k.val
      · exact Or.inr hlk
      obtain ⟨p, hpl, hpk⟩ := Set.not_disjoint_iff.mp hlk
      have hpm : p ∉ m.val := fun hp => Set.disjoint_left.mp hlm hpl hp
      exact Or.inl (Subtype.ext
        ((h.parallel_unique m.val m.property p hpm).unique
          ⟨l.property, hpl, hlm.symm⟩ ⟨k.property, hpk, hmk⟩))

/-- A direction is an actual parallel class. -/
abbrev Direction := Quotient (parallelSetoid h)

/-- The direction of a line. -/
def direction (l : Line lines) : Direction h := Quotient.mk (parallelSetoid h) l

theorem direction_eq_iff_parallel {l m : Line lines} :
    direction h l = direction h m ↔ Parallel l m := by
  change Quotient.mk (parallelSetoid h) l = Quotient.mk (parallelSetoid h) m ↔
    (parallelSetoid h).r l m
  exact ⟨Quotient.exact, Quotient.sound⟩

/-- Each direction partitions the points by its lines. -/
theorem unique_line_in_direction (d : Direction h) (p : P) :
    ∃! l : Line lines, direction h l = d ∧ p ∈ l.val := by
  classical
  refine Quotient.inductionOn d ?_
  intro l
  by_cases hp : p ∈ l.val
  · refine ⟨l, ⟨rfl, hp⟩, ?_⟩
    intro m hm
    rcases (direction_eq_iff_parallel h).mp hm.1 with heq | hd
    · exact heq
    · exact (Set.disjoint_left.mp hd hm.2 hp).elim
  · obtain ⟨m, ⟨hm, hpm, hdis⟩, uniq⟩ := h.parallel_unique l.val l.property p hp
    refine ⟨⟨m, hm⟩, ⟨(direction_eq_iff_parallel h).mpr (Or.inr hdis.symm), hpm⟩, ?_⟩
    intro k hk
    rcases (direction_eq_iff_parallel h).mp hk.1 with hkl | hd
    · exact (hp (hkl ▸ hk.2)).elim
    · exact Subtype.ext (uniq k.val ⟨k.property, hk.2, hd.symm⟩)

/-- The lines of one actual direction. -/
abbrev ClassLine (d : Direction h) := {l : Line lines // direction h l = d}

/-- The unique line of a direction through a point. -/
noncomputable def lineAt (d : Direction h) (p : P) : ClassLine h d :=
  ⟨(unique_line_in_direction h d p).choose, (unique_line_in_direction h d p).choose_spec.1.1⟩

theorem mem_lineAt (d : Direction h) (p : P) : p ∈ (lineAt h d p).val.val :=
  (unique_line_in_direction h d p).choose_spec.1.2

theorem lineAt_eq_of_mem {d : Direction h} (l : ClassLine h d) {p : P} (hp : p ∈ l.val.val) :
    lineAt h d p = l :=
  Subtype.ext ((unique_line_in_direction h d p).unique
    ⟨(lineAt h d p).property, mem_lineAt h d p⟩ ⟨l.property, hp⟩)

/-- Two lines in different directions meet in exactly one point. -/
theorem different_directions_meet {l m : Line lines} (hne : direction h l ≠ direction h m) :
    ∃! p : P, p ∈ l.val ∧ p ∈ m.val := by
  have hmeet : ¬ Disjoint l.val m.val :=
    fun hd => hne ((direction_eq_iff_parallel h).mpr (Or.inr hd))
  obtain ⟨p, hp⟩ := Set.not_disjoint_iff.mp hmeet
  refine ⟨p, hp, ?_⟩
  intro q hq
  by_contra! hqp
  have heq := (h.pair_unique q p hqp).unique
    ⟨l.property, hq.1, hp.1⟩ ⟨m.property, hq.2, hp.2⟩
  exact hne (congrArg (direction h) (Subtype.ext heq))

private theorem directions_of_class_lines_ne {d e : Direction h} (hne : d ≠ e)
    (l : ClassLine h d) (m : ClassLine h e) : direction h l.val ≠ direction h m.val := by
  simpa only [l.property, m.property] using hne

/-- A noncollinear triple produces two distinct directions. -/
theorem exists_two_directions : ∃ d e : Direction h, d ≠ e := by
  obtain ⟨p, q, r, hpq, hpr, _, hncol⟩ := h.noncollinear
  obtain ⟨l, ⟨hl, hpl, hql⟩⟩ := (h.pair_unique p q hpq).exists
  obtain ⟨m, ⟨hm, hpm, hrm⟩⟩ := (h.pair_unique p r hpr).exists
  let L : Line lines := ⟨l, hl⟩
  let M : Line lines := ⟨m, hm⟩
  refine ⟨direction h L, direction h M, ?_⟩
  intro hd
  rcases (direction_eq_iff_parallel h).mp hd with heq | hdis
  · have he : l = m := congrArg Subtype.val heq
    exact hncol l hl ⟨hpl, hql, he.symm ▸ hrm⟩
  · exact Set.disjoint_left.mp hdis hpl hpm

/-- A line in another direction is in bijection with the lines of a class. -/
noncomputable def transversalEquiv (d : Direction h) (m : Line lines) (hne : d ≠ direction h m) :
    ↥m.val ≃ ClassLine h d := by
  refine Equiv.ofBijective (fun p : ↥m.val => lineAt h d p.val) ⟨?_, ?_⟩
  · intro p q heq
    change lineAt h d p.val = lineAt h d q.val at heq
    apply Subtype.ext
    have hneq : direction h (lineAt h d p.val).val ≠ direction h m := by
      rwa [(lineAt h d p.val).property]
    exact (different_directions_meet h hneq).unique
      ⟨mem_lineAt h d p.val, p.property⟩
      ⟨by simpa only [heq] using mem_lineAt h d q.val, q.property⟩
  · intro l
    have hneq : direction h l.val ≠ direction h m := by rwa [l.property]
    obtain ⟨p, hp⟩ := (different_directions_meet h hneq).exists
    exact ⟨⟨p, hp.2⟩, lineAt_eq_of_mem h l hp.1⟩

/-- Each parallel class contains exactly as many lines as a single line has points. -/
theorem class_line_count (d : Direction h) : Nat.card (ClassLine h d) = n := by
  obtain ⟨a, b, hab⟩ := exists_two_directions h
  have ho : ∃ e : Direction h, d ≠ e := by
    by_cases hd : d = a
    · exact ⟨b, hd ▸ hab⟩
    · exact ⟨a, hd⟩
  obtain ⟨e, he⟩ := ho
  obtain ⟨m, rfl⟩ := Quotient.exists_rep e
  exact (Nat.card_congr (transversalEquiv h d m he)).symm.trans (h.line_card m.val m.property)

/-- The pair of lines through a point in two fixed directions determines that point. -/
noncomputable def pointPairEquiv (d e : Direction h) (hne : d ≠ e) :
    P ≃ ClassLine h d × ClassLine h e := by
  refine Equiv.ofBijective (fun p => (lineAt h d p, lineAt h e p)) ⟨?_, ?_⟩
  · intro p q heq
    have h1 : lineAt h d p = lineAt h d q := congrArg Prod.fst heq
    have h2 : lineAt h e p = lineAt h e q := congrArg Prod.snd heq
    exact (different_directions_meet h
      (directions_of_class_lines_ne h hne (lineAt h d p) (lineAt h e p))).unique
      ⟨mem_lineAt h d p, mem_lineAt h e p⟩
      ⟨by simpa only [h1] using mem_lineAt h d q, by simpa only [h2] using mem_lineAt h e q⟩
  · rintro ⟨l, m⟩
    obtain ⟨p, hp⟩ := (different_directions_meet h (directions_of_class_lines_ne h hne l m)).exists
    exact ⟨p, Prod.ext (lineAt_eq_of_mem h l hp.1) (lineAt_eq_of_mem h m hp.2)⟩

include h in
theorem point_count : Nat.card P = n * n := by
  obtain ⟨d, e, hne⟩ := exists_two_directions h
  rw [Nat.card_congr (pointPairEquiv h d e hne), Nat.card_prod, class_line_count h d,
    class_line_count h e]

/-- The other points on the line through the given base point in one direction. -/
def pointsWithDirection (p : P) (d : Direction h) : Set {q : P // q ≠ p} :=
  {q | q.val ∈ (lineAt h d p).val.val}

theorem other_points_partition (p : P) (q : {x : P // x ≠ p}) :
    ∃! d : Direction h, q ∈ pointsWithDirection h p d := by
  have hpair := h.pair_unique p q.val q.property.symm
  obtain ⟨l, ⟨hl, hpl, hql⟩⟩ := hpair.exists
  let L : Line lines := ⟨l, hl⟩
  let M : ClassLine h (direction h L) := ⟨L, rfl⟩
  have hM : lineAt h (direction h L) p = M := lineAt_eq_of_mem h M hpl
  refine ⟨direction h L, ?_, ?_⟩
  · change q.val ∈ (lineAt h (direction h L) p).val.val
    rw [hM]
    exact hql
  · intro d hq
    have heq : (lineAt h d p).val = L := Subtype.ext
      (hpair.unique ⟨(lineAt h d p).val.property, mem_lineAt h d p, hq⟩ ⟨hl, hpl, hql⟩)
    exact (lineAt h d p).property.symm.trans (congrArg (direction h) heq)

private theorem nat_card_away_from {A : Type*} [Finite A] (a : A) :
    Nat.card {b : A // b ≠ a} = Nat.card A - 1 := by
  change Nat.card ↥({b : A | b ≠ a} : Set A) = Nat.card A - 1
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype ↥({b : A | b ≠ a} : Set A) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using Set.card_ne_eq a

theorem other_points_in_class_count (p : P) (d : Direction h) :
    Nat.card ↥(pointsWithDirection h p d) = n - 1 := by
  let L := (lineAt h d p).val
  let base : ↥L.val := ⟨p, mem_lineAt h d p⟩
  have hL := h.line_card L.val L.property
  have hn := h.order_ge_two
  letI : Finite ↥L.val := Nat.finite_of_card_ne_zero (by
    rw [hL]
    omega)
  let equiv : ↥(pointsWithDirection h p d) ≃ {q : ↥L.val // q ≠ base} :=
    { toFun := fun ⟨⟨q, hq⟩, hmem⟩ => ⟨⟨q, hmem⟩, fun he => hq (congrArg Subtype.val he)⟩
      invFun := fun ⟨⟨q, hmem⟩, hq⟩ => ⟨⟨q, fun he => hq (Subtype.ext he)⟩, hmem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv, nat_card_away_from base, hL]

/-- The directions are counted by the partition of all points except one base point. -/
theorem direction_count : Nat.card (Direction h) = n + 1 := by
  obtain ⟨p, _⟩ := h.noncollinear
  have hn := h.order_ge_two
  letI : Finite P := Nat.finite_of_card_ne_zero (by
    rw [point_count h]
    exact Nat.mul_ne_zero (by omega) (by omega))
  let labels (d : Direction h) : ↥(pointsWithDirection h p d) ≃ Fin (n - 1) := by
    have hcount := other_points_in_class_count h p d
    letI : Finite ↥(pointsWithDirection h p d) := Nat.finite_of_card_ne_zero (by
      rw [hcount]
      omega)
    exact Finite.equivFinOfCardEq hcount
  have partition := Set.sigmaEquiv (pointsWithDirection h p) (other_points_partition h p)
  have hf := Nat.card_congr (partition.symm.trans (Equiv.sigmaEquivProdOfEquiv labels))
  rw [nat_card_away_from p, point_count h, Nat.card_prod, Nat.card_fin] at hf
  apply Nat.mul_right_cancel (show 0 < n - 1 by omega)
  have hfactor : n * n - 1 = (n + 1) * (n - 1) := by
    let k := n - 1
    have hk : n = k + 1 := by
      dsimp [k]
      omega
    have hk' : (n + 1) * k + 1 = n * n := by
      rw [hk]
      ring
    change n * n - 1 = (n + 1) * k
    omega
  exact hf.symm.trans hfactor

/-- With any labelling of the lines in each class, the array records the line through a point. -/
noncomputable def array (label : ∀ d : Direction h, ClassLine h d ≃ Fin n) : P → Direction h → Fin n :=
  fun p d => label d (lineAt h d p)

theorem array_is_orthogonal (label : ∀ d : Direction h, ClassLine h d ≃ Fin n) :
    IsOrthogonalArray (array h label) := by
  intro d e hne
  exact ((pointPairEquiv h d e hne).trans ((label d).prodCongr (label e))).bijective

include h in
/-- Relabel the points and directions to obtain the stated finite sizes of the rows and columns. -/
theorem exists_standard_array : ∃ A : Fin (n * n) → Fin (n + 1) → Fin n, IsOrthogonalArray A := by
  have hn := h.order_ge_two
  letI : Finite P := Nat.finite_of_card_ne_zero (by
    rw [point_count h]
    exact Nat.mul_ne_zero (by omega) (by omega))
  letI : Finite (Direction h) := Nat.finite_of_card_ne_zero (by
    rw [direction_count h]
    omega)
  let row := (Finite.equivFinOfCardEq (point_count h)).symm
  let col := (Finite.equivFinOfCardEq (direction_count h)).symm
  let labels (d : Direction h) : ClassLine h d ≃ Fin n := by
    letI : Finite (ClassLine h d) := Nat.finite_of_card_ne_zero (by
      rw [class_line_count h d]
      omega)
    exact Finite.equivFinOfCardEq (class_line_count h d)
  refine ⟨fun p d => array h labels (row p) (col d), ?_⟩
  intro d e hne
  exact (array_is_orthogonal h labels (col d) (col e) (fun he => hne (col.injective he))).comp row.bijective

end MathLibrary.Combinatorics.LatinSquares.ArrayFromPlane
