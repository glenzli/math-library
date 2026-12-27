import MathLibrary.Topology.SimplicialPrism.FacePrism
import Mathlib.Data.List.Sort
import Lean.Elab.Tactic.Omega

/-!
# Increasing simplex words as a basis of normalized oriented chains
-/

namespace MathLibrary.Topology.SimplicialNormalization

open SimplicialPrism

variable {V : Type*} [LinearOrder V]

/-- The number of pairs of vertices occurring in decreasing order. -/
def inversionCount : List V → ℕ
  | [] => 0
  | a :: xs => (xs.filter (fun b => decide (b < a))).length + inversionCount xs

private theorem swap_increases_inversions (before after : List V) {a b : V} (h : b < a) :
    inversionCount (before ++ a :: b :: after) =
      inversionCount (before ++ b :: a :: after) + 1 := by
  induction before with
  | nil =>
    simp [inversionCount, h, not_lt_of_gt h]
    omega
  | cons a₀ before ih =>
    have perm : List.Perm (before ++ a :: b :: after) (before ++ b :: a :: after) :=
      (List.Perm.swap b a after).append_left before
    have equal_count := (perm.filter (fun x => decide (x < a₀))).length_eq
    simp only [List.cons_append, inversionCount, ih, equal_count, Nat.add_assoc]

private theorem inversionCount_ordered {xs : List V} (ordered : xs.Pairwise (· < ·)) :
    inversionCount xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨initial, tail⟩ := List.pairwise_cons.mp ordered
    have filter_zero : xs.filter (fun b => decide (b < a)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      simp [not_lt_of_gt (initial b hb)]
    simp [inversionCount, filter_zero, ih tail]

private theorem mergeSort_perm_eq {xs ys : List V} (p : xs.Perm ys) :
    xs.mergeSort = ys.mergeSort :=
  ((List.mergeSort_perm xs _).trans (p.trans (List.mergeSort_perm ys _).symm)).eq_of_pairwise'
    (List.pairwise_mergeSort' (· ≤ ·) xs) (List.pairwise_mergeSort' (· ≤ ·) ys)

private theorem mergeSort_eq_ordered {xs : List V} (ordered : xs.Pairwise (· < ·)) :
    xs.mergeSort = xs :=
  (List.mergeSort_perm xs _).eq_of_pairwise' (List.pairwise_mergeSort' (· ≤ ·) xs) (ordered.imp le_of_lt)

/-- Sort a word, with the sign of the sorting permutation; repeated words give zero.

Math Workspace anchor: h-bfdae12f57bff8ba -/
def sortWord (xs : List V) : Chains V :=
  if xs.Nodup then ((-1 : ℤ) ^ inversionCount xs) • word xs.mergeSort else 0

private theorem sortWord_repeated {xs : List V} (h : ¬xs.Nodup) : sortWord xs = 0 :=
  if_neg h

private theorem sortWord_ordered {xs : List V} (h : xs.Pairwise (· < ·)) :
    sortWord xs = word xs := by
  simp [sortWord, h.nodup, inversionCount_ordered h, mergeSort_eq_ordered h]

private theorem sortWord_swap (before after : List V) (a b : V) :
    sortWord (before ++ a :: b :: after) = -sortWord (before ++ b :: a :: after) := by
  have perm : List.Perm (before ++ a :: b :: after) (before ++ b :: a :: after) :=
    (List.Perm.swap b a after).append_left before
  by_cases distinct : (before ++ a :: b :: after).Nodup
  · have other := perm.nodup_iff.mp distinct
    have ne : a ≠ b := by
      intro he
      subst b
      simpa using (List.nodup_append'.mp distinct).2.1
    by_cases h : a < b
    · simp only [sortWord, if_pos distinct, if_pos other, mergeSort_perm_eq perm,
        swap_increases_inversions before after h, pow_succ, mul_neg, mul_one, neg_zsmul, neg_neg]
    · have reverse := lt_of_le_of_ne (le_of_not_gt h) ne.symm
      simp only [sortWord, if_pos distinct, if_pos other, mergeSort_perm_eq perm,
        swap_increases_inversions before after reverse, pow_succ, mul_neg, mul_one, neg_zsmul]
  · have other : ¬(before ++ b :: a :: after).Nodup := fun h => distinct (perm.nodup_iff.mpr h)
    simp [sortWord, distinct, other]

private def signedSort : Chains V →+ Chains V :=
  FreeAbelianGroup.lift sortWord

private theorem signedSort_respects_orientation :
    orientationRelations V ≤ (signedSort : Chains V →+ Chains V).ker := by
  apply (AddSubgroup.closure_le _).2
  intro x hx
  change signedSort x = 0
  cases hx with
  | duplicate before a after =>
    have repeated : ¬(before ++ a :: a :: after).Nodup := by simp [List.nodup_append']
    simp [signedSort, sortWord_repeated repeated]
  | swap before a b after =>
    rw [map_add]
    simp [signedSort, sortWord_swap before after a b]

/-- The signed sorting map defined using only the normalized orientation class. -/
def sortedRepresentative : OrientedChains V →+ Chains V :=
  QuotientAddGroup.lift _ signedSort signedSort_respects_orientation

private theorem sortedRepresentative_normalize (c : Chains V) :
    sortedRepresentative (normalize c) = signedSort c := rfl

private theorem signedSort_ordered (K : PreAbstractSimplicialComplex V) (m : ℕ)
    {c : Chains V} (hc : c ∈ orderedFaceChains K m) : signedSort c = c := by
  have fixes : orderedFaceChains K m ≤ ((signedSort : Chains V →+ Chains V) - AddMonoidHom.id _).ker := by
    apply (AddSubgroup.closure_le _).2
    rintro c ⟨xs, _, order, _, rfl⟩
    change signedSort (word xs) - word xs = 0
    simp [signedSort, sortWord_ordered order]
  exact sub_eq_zero.mp (fixes hc)

/-- The orientation quotient identifies no two different chains in the increasing basis.

Math Workspace anchor: h-bfdae12f57bff8ba -/
theorem normalize_injective_ordered (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    Function.Injective (fun c : orderedFaceChains K m => normalize c.val) := by
  intro c d h
  apply Subtype.ext
  have q := congrArg sortedRepresentative h
  rw [sortedRepresentative_normalize, sortedRepresentative_normalize,
    signedSort_ordered K m c.property, signedSort_ordered K m d.property] at q
  exact q

omit [LinearOrder V] in
private theorem normalize_perm_with_prefix {xs ys : List V} (p : xs.Perm ys) (before : List V) :
    normalize (word (before ++ xs)) = normalize (word (before ++ ys)) ∨
      normalize (word (before ++ xs)) = -normalize (word (before ++ ys)) := by
  induction p generalizing before with
  | nil => exact Or.inl rfl
  | cons a _ ih =>
    simpa only [List.append_assoc, List.singleton_append] using ih (before ++ [a])
  | swap a b rest => exact Or.inr (normalize_word_swap before b a rest)
  | trans _ _ left right =>
    rcases left before with l | l <;> rcases right before with r | r
    · exact Or.inl (l.trans r)
    · exact Or.inr (l.trans r)
    · exact Or.inr (l.trans (congrArg Neg.neg r))
    · exact Or.inl (l.trans ((congrArg Neg.neg r).trans (neg_neg _)))

private theorem mergeSort_strict {xs : List V} (h : xs.Nodup) :
    xs.mergeSort.Pairwise (· < ·) := by
  have weak := List.pairwise_mergeSort' (· ≤ ·) xs
  have distinct : xs.mergeSort.Nodup := (List.mergeSort_perm xs _).nodup_iff.mpr h
  exact (List.pairwise_and_iff.mpr ⟨weak, distinct⟩).imp
    (fun q => lt_of_le_of_ne q.1 q.2)

private theorem mergeSort_support (K : PreAbstractSimplicialComplex V) {xs : List V}
    (hx : supportedWord K xs) : supportedWord K xs.mergeSort := by
  obtain h | h := hx
  · subst xs
    exact Or.inl (by simp)
  · right
    have same : xs.mergeSort.toFinset = xs.toFinset := by
      ext v
      simp only [List.mem_toFinset]
      exact (List.mergeSort_perm xs _).mem_iff
    simpa only [same] using h

/-- The quotient map restricted to the increasing face generators. -/
def normalizeOrdered (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    orderedFaceChains K m →+ OrientedChains V :=
  normalize.comp (orderedFaceChains K m).subtype

/-- Every oriented face chain has a representative on the increasing face words.

Math Workspace anchor: h-bfdae12f57bff8ba -/
theorem normalizeOrdered_range (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    (normalizeOrdered K m).range = orientedFaceChains K m := by
  apply le_antisymm
  · have contained : orderedFaceChains K m ≤ (orientedFaceChains K m).comap normalize := by
      apply (AddSubgroup.closure_le _).2
      rintro c ⟨xs, size, _, support, rfl⟩
      exact AddSubgroup.subset_closure ⟨xs, size, support, rfl⟩
    rintro c ⟨d, rfl⟩
    exact contained d.property
  · apply (AddSubgroup.closure_le _).2
    rintro c ⟨xs, size, support, rfl⟩
    by_cases hn : xs.Nodup
    · let ys := xs.mergeSort
      have hs : ys.length = m := (List.mergeSort_perm xs _).length_eq.trans size
      have sorted_mem : word ys ∈ orderedFaceChains K m :=
        AddSubgroup.subset_closure ⟨ys, hs, mergeSort_strict hn, mergeSort_support K support, rfl⟩
      have represents :
          normalize (word xs) = normalize (word ys) ∨ normalize (word xs) = -normalize (word ys) := by
        simpa only [List.nil_append] using (normalize_perm_with_prefix (List.mergeSort_perm xs _).symm [])
      rcases represents with same | negative
      · exact ⟨⟨word ys, sorted_mem⟩, same.symm⟩
      · refine ⟨-⟨word ys, sorted_mem⟩, ?_⟩
        rw [map_neg]
        exact negative.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, normalize_word_repeated xs hn]

/-- Normalization identifies the increasing-word basis with the normalized oriented chains.

Math Workspace anchor: h-bfdae12f57bff8ba -/
noncomputable def orderedOrientationEquiv (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    orderedFaceChains K m ≃+ orientedFaceChains K m := by
  let normalized := (normalizeOrdered K m).codRestrict (orientedFaceChains K m) (fun c => by
    rw [← normalizeOrdered_range K m]
    exact ⟨c, rfl⟩)
  refine AddEquiv.ofBijective normalized ⟨?_, ?_⟩
  · intro c d eq
    exact normalize_injective_ordered K m (congrArg Subtype.val eq)
  · intro c
    have mem : c.val ∈ (normalizeOrdered K m).range := by
      rw [normalizeOrdered_range]
      exact c.property
    obtain ⟨d, hd⟩ := mem
    exact ⟨d, Subtype.ext hd⟩

theorem orderedOrientationEquiv_apply (K : PreAbstractSimplicialComplex V) (m : ℕ)
    (c : orderedFaceChains K m) : (orderedOrientationEquiv K m c).val = normalize c.val :=
  rfl

end MathLibrary.Topology.SimplicialNormalization
