import MathLibrary.Topology.SimplicialPrism.WordPrism
import Mathlib.Algebra.BigOperators.Fin

/-!
# The indexed prism sum and its support
-/

open scoped BigOperators

namespace MathLibrary.Topology.SimplicialPrism

variable {V W A B : Type*}

/-- The unsigned terms in the prism, in increasing order of the switch index. -/
def prismWords (f g : V → W) : List V → List (List W)
  | [] => []
  | a :: xs => (f a :: g a :: xs.map g) :: (prismWords f g xs).map (List.cons (f a))

@[simp] theorem prismWords_length (f g : V → W) (xs : List V) :
    (prismWords f g xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [prismWords, ih]

/-- Term i maps the source prefix through vertex i by f and the suffix from i by g. -/
theorem prismWords_getElem (f g : V → W) (xs : List V) (i : ℕ) (hi : i < xs.length) :
    (prismWords f g xs)[i]'(by simpa using hi) =
      (xs.take (i + 1)).map f ++ (xs.drop i).map g := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp [prismWords]
    | succ i =>
      have h : i < xs.length := by simpa using hi
      simp [prismWords, ih i h]

/-- Each prism word uses only vertices in the union of the two image lists. -/
theorem prismWords_vertices (f g : V → W) (xs : List V) {ys : List W}
    (term : ys ∈ prismWords f g xs) {v : W} (vertex : v ∈ ys) :
    v ∈ xs.map f ∨ v ∈ xs.map g := by
  induction xs generalizing ys with
  | nil => simp [prismWords] at term
  | cons a xs ih =>
    rw [prismWords, List.mem_cons] at term
    rcases term with rfl | tail
    · simp only [List.mem_cons] at vertex
      rcases vertex with rfl | rfl | hv
      · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
      · exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
      · exact Or.inr (List.mem_cons.mpr (Or.inr hv))
    · obtain ⟨ws, hw, rfl⟩ := List.mem_map.mp tail
      rcases List.mem_cons.mp vertex with rfl | hv
      · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
      · rcases ih hw hv with hm | hm
        · exact Or.inl (List.mem_cons.mpr (Or.inr hm))
        · exact Or.inr (List.mem_cons.mpr (Or.inr hm))

/-- Every term increases the word length by exactly one.

Math Workspace anchor: h-18bcd464a6bffbb1 -/
theorem prismWords_term_length (f g : V → W) (xs : List V) {ys : List W}
    (term : ys ∈ prismWords f g xs) : ys.length = xs.length + 1 := by
  induction xs generalizing ys with
  | nil => simp [prismWords] at term
  | cons a xs ih =>
    rw [prismWords, List.mem_cons] at term
    rcases term with rfl | tail
    · simp
    · obtain ⟨ws, hw, rfl⟩ := List.mem_map.mp tail
      simp [ih hw]

/-- The deletion faces, ordered by the deleted position. -/
def faceWords : List V → List (List V)
  | [] => []
  | a :: xs => xs :: (faceWords xs).map (List.cons a)

theorem faceWords_sublist_length {xs ys : List V} (face : ys ∈ faceWords xs) :
    List.Sublist ys xs ∧ ys.length + 1 = xs.length := by
  induction xs generalizing ys with
  | nil => simp [faceWords] at face
  | cons a rest ih =>
    rw [faceWords, List.mem_cons] at face
    rcases face with rfl | shorter
    · exact ⟨List.sublist_cons_self .., rfl⟩
    · obtain ⟨ws, hw, rfl⟩ := List.mem_map.mp shorter
      obtain ⟨sub, length_eq⟩ := ih hw
      exact ⟨List.Sublist.cons_cons a sub, congrArg Nat.succ length_eq⟩

section Alternating

variable [AddCommGroup A] [AddCommGroup B]

/-- The sign starts positive and changes at each successive term. -/
def alternating : List A → A
  | [] => 0
  | a :: rest => a - alternating rest

theorem alternating_map (f : A →+ B) (xs : List A) :
    alternating (xs.map f) = f (alternating xs) := by
  induction xs with
  | nil => simp [alternating]
  | cons a xs ih => simp [alternating, ih]

theorem alternating_eq_sum (xs : List A) :
    alternating xs = ∑ i : Fin xs.length, ((-1 : ℤ) ^ i.val) • xs[i.val] := by
  induction xs with
  | nil => simp [alternating]
  | cons a xs ih =>
    change alternating (a :: xs) =
      ∑ i : Fin (xs.length + 1), ((-1 : ℤ) ^ i.val) • (a :: xs)[i.val]
    rw [Fin.sum_univ_succ]
    simp only [alternating, Fin.val_zero, pow_zero, List.getElem_cons_zero, one_zsmul,
      Fin.val_succ, List.getElem_cons_succ, pow_succ, mul_neg, mul_one, neg_zsmul,
      Finset.sum_neg_distrib, ih, sub_eq_add_neg]

theorem alternating_mem (H : AddSubgroup A) (xs : List A) (contained : ∀ x ∈ xs, x ∈ H) :
    alternating xs ∈ H := by
  induction xs with
  | nil => exact H.zero_mem
  | cons a rest ih =>
    exact H.sub_mem (contained a (List.mem_cons_self ..))
      (ih (fun x hx => contained x (List.mem_cons_of_mem _ hx)))

end Alternating

theorem prismOn_alternating (f g : V → W) (xs : List V) :
    prismOn f g xs = alternating ((prismWords f g xs).map word) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [prismOn, prismWords, List.map_cons, alternating, ih, List.map_map]
    rw [← alternating_map (cone (f a))]
    simp only [List.map_map, Function.comp_def, cone_word]

theorem boundaryOn_alternating (xs : List V) :
    boundaryOn xs = alternating ((faceWords xs).map word) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [boundaryOn, faceWords, List.map_cons, alternating, ih, List.map_map]
    rw [← alternating_map (cone a)]
    simp only [List.map_map, Function.comp_def, cone_word]

/-- The recursive prism is the alternating sum with exactly the textbook signs.

Math Workspace anchor: h-528ed72130dda7c9 -/
theorem prismOn_indexed (f g : V → W) (xs : List V) :
    prismOn f g xs = ∑ i : Fin xs.length, ((-1 : ℤ) ^ i.val) •
      word ((xs.take (i.val + 1)).map f ++ (xs.drop i.val).map g) := by
  rw [prismOn_alternating, alternating_eq_sum]
  have length_eq : ((prismWords f g xs).map word).length = xs.length := by simp
  apply Finset.sum_bij (fun i _ => Fin.cast length_eq i)
  · intro i h
    exact Finset.mem_univ _
  · intro i _ j _ h
    exact Fin.ext (congrArg (fun k : Fin xs.length => k.val) h)
  · intro j _
    refine ⟨Fin.cast length_eq.symm j, Finset.mem_univ _, ?_⟩
    rfl
  · intro i _
    have hi : i.val < xs.length := length_eq ▸ i.isLt
    simp only [List.getElem_map, Fin.val_cast]
    rw [prismWords_getElem f g xs i.val hi]

end MathLibrary.Topology.SimplicialPrism
