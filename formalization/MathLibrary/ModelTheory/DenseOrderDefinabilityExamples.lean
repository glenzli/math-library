import MathLibrary.ModelTheory.DenseOrderDefinableFunctions
import Mathlib.Data.Real.Archimedean
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Set.Infinite

/-!
# Definable functions and nondefinable choices in dense orders

The examples distinguish endpoints, coordinate selections and genuinely new
points. The rational square-root cut witnesses the need to restrict the language.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe w

private local instance {M : Type w} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

/-- Math Workspace anchor: h-e75509d4b5b06983 (The four selected cells).
The first exercise selects exactly the four unary cells from the point b onwards. -/
theorem dense_order_formula_selects_right_cells {M : Type w} [LinearOrder M] [DenselyOrdered M]
    {a b c : M} (ab : a < b) (bc : b < c) :
    {x : M | (∃ y, a < y ∧ y < x) ∧ ¬ (∃ z, x < z ∧ z ≤ b)} =
      {b} ∪ Set.Ioo b c ∪ {c} ∪ Set.Ioi c := by
  ext x
  have means : ((∃ y, a < y ∧ y < x) ∧ ¬ (∃ z, x < z ∧ z ≤ b)) ↔ b ≤ x := by
    constructor
    · intro h
      exact le_of_not_gt fun xb => h.2 ⟨b,xb,le_rfl⟩
    · intro bx
      obtain ⟨y, ay, yx⟩ := exists_between (ab.trans_le bx)
      exact ⟨⟨y,ay,yx⟩, fun ⟨z,xz,zb⟩ => (xz.not_ge (zb.trans bx))⟩
  rw [Set.mem_setOf_eq, means]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · intro bx
    rcases eq_or_lt_of_le bx with eq | gt
    · exact Or.inl (Or.inl (Or.inl eq.symm))
    · rcases lt_trichotomy x c with lt | eq | lt
      · exact Or.inl (Or.inl (Or.inr ⟨gt,lt⟩))
      · exact Or.inl (Or.inr eq)
      · exact Or.inr lt
  · rintro (((eq | inc) | eq) | beyond)
    · exact eq.symm.le
    · exact inc.1.le
    · exact eq ▸ bc.le
    · exact bc.le.trans beyond.le

/-- Math Workspace anchor: h-e75509d4b5b06983 (A two-element definable set).
Two distinct named points form a definable set of cardinality two. -/
theorem dense_order_definable_pair {M : Type w} [LinearOrder M]
    {A : Set M} {a c : M} (ha : a ∈ A) (hc : c ∈ A) (different : a ≠ c) :
    A.Definable₁ Language.order ({a,c} : Set M) ∧ ({a,c} : Set M).ncard = 2 := by
  constructor
  · have combined := Set.Definable.union
      (singleton_definable_in_order_of_mem ha) (singleton_definable_in_order_of_mem hc)
    exact combined
  · exact Set.ncard_pair different

/-- Math Workspace anchor: h-572bf044b59054bf (Diagonal values and surjectivity).
A parameter-free total binary definable function is the identity on diagonal inputs and is surjective. -/
theorem parameter_free_binary_function_diagonal_and_surjective {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (f : (Fin 2 → M) → M)
    (defined : (∅ : Set M).Definable Language.order (partialFunctionGraph fun a => some (f a))) :
    (∀ x : M, f (fun _ => x) = x) ∧ Function.Surjective f := by
  have diagonal (x : M) : f (fun _ => x) = x := by
    have defined' : (↑(∅ : Finset M) : Set M).Definable Language.order
        (partialFunctionGraph fun a => some (f a)) := by simpa only [Finset.coe_empty] using defined
    obtain ⟨label, equal⟩ :=
      definable_partial_function_value_is_parameter_or_coordinate ∅ defined'
        (a := fun _ => x) (x := f (fun _ => x)) rfl
    cases label with
    | inl p =>
      have outside := p.property
      simp at outside
    | inr _ => exact equal.symm
  exact ⟨diagonal, fun x => ⟨fun _ => x, diagonal x⟩⟩

/-- Math Workspace anchor: h-572bf044b59054bf (Infinite range).
The diagonal behavior also forces the range of a total parameter-free binary function to be infinite. -/
theorem parameter_free_binary_function_has_infinite_range {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (f : (Fin 2 → M) → M)
    (defined : (∅ : Set M).Definable Language.order (partialFunctionGraph fun a => some (f a))) :
    (Set.range f).Infinite := by
  letI : NoMaxOrder M := ⟨fun x => by
    obtain ⟨y, higher⟩ := exists_not_le x
    exact ⟨y,lt_of_not_ge higher⟩⟩
  rw [Set.range_eq_univ.mpr (parameter_free_binary_function_diagonal_and_surjective f defined).2]
  exact Set.infinite_univ

private def choosesExtremum {M : Type w}
    (lower : Bool) (t : OrderComparisonTable ((↑(∅ : Finset M) : Set M) ⊕ Fin 2)) :
    Option ((↑(∅ : Finset M) : Set M) ⊕ Fin 2) :=
  some (Sum.inr (if t (Sum.inr 0, Sum.inr 1) = lower then 0 else 1))

/-- Math Workspace anchor: h-572bf044b59054bf (Definable minima and maxima).
Minimum and maximum have parameter-free definable graphs. -/
theorem min_max_graphs_definable_without_parameters {M : Type w} [LinearOrder M] :
    (∅ : Set M).Definable Language.order (partialFunctionGraph fun a : Fin 2 → M => some (min (a 0) (a 1))) ∧
      (∅ : Set M).Definable Language.order
        (partialFunctionGraph fun a : Fin 2 → M => some (max (a 0) (a 1))) := by
  have both (lower : Bool) :
      (∅ : Set M).Definable Language.order
        (partialFunctionGraph fun a : Fin 2 → M => some
          (if lower then min (a 0) (a 1) else max (a 0) (a 1))) := by
    have instanceOfCellChoice := partial_function_graph_definable_from_order_cell_choices
      (∅ : Finset M) (choosesExtremum lower)
    have outputs (a : Fin 2 → M) :
        some (if lower then min (a 0) (a 1) else max (a 0) (a 1)) =
        (choosesExtremum lower (orderComparisonTable (parameterAndInputAssignment ∅ a))).map
          (parameterAndInputAssignment ∅ a) := by
      cases lower <;> by_cases le : a 0 ≤ a 1
      · simp [choosesExtremum, orderComparisonTable, parameterAndInputAssignment, le]
      · have reverse : a 1 ≤ a 0 := le_of_not_ge le
        simp [choosesExtremum, orderComparisonTable, parameterAndInputAssignment, le, reverse]
      · simp [choosesExtremum, orderComparisonTable, parameterAndInputAssignment, le]
      · have reverse : a 1 ≤ a 0 := le_of_not_ge le
        simp [choosesExtremum, orderComparisonTable, parameterAndInputAssignment, le, reverse]
    simpa only [← outputs, Finset.coe_empty] using instanceOfCellChoice
  exact ⟨both true, both false⟩

/-- Math Workspace anchor: h-572bf044b59054bf (Neither is a fixed projection).
Neither the minimum nor the maximum is a fixed projection in a nonempty order with no top. -/
theorem min_max_not_fixed_projections {M : Type w} [LinearOrder M] [NoTopOrder M] [Nonempty M]
    (i : Fin 2) :
    (¬ ∀ a : Fin 2 → M, min (a 0) (a 1) = a i) ∧
      ¬ ∀ a : Fin 2 → M, max (a 0) (a 1) = a i := by
  classical
  let x : M := Classical.choice ‹Nonempty M›
  obtain ⟨y, higher⟩ := exists_not_le x
  have xy := lt_of_not_ge higher
  fin_cases i
  · exact ⟨fun all => xy.ne (by simpa [min_eq_right xy.le] using all ![y,x]),
      fun all => xy.ne (by simpa [max_eq_right xy.le] using (all ![x,y]).symm)⟩
  · exact ⟨fun all => xy.ne (by simpa [min_eq_left xy.le] using all ![x,y]),
      fun all => xy.ne (by simpa [max_eq_left xy.le] using (all ![y,x]).symm)⟩

private theorem exists_between_avoiding_finset {M : Type w} [LinearOrder M] [DenselyOrdered M]
    [NoTopOrder M] (P : Finset M) {a b : M} (ab : a < b) :
    ∃ y, a < y ∧ y < b ∧ y ∉ P := by
  classical
  obtain ⟨y,ay,separates⟩ := exists_above_without_crossing_finitely_many_marks (insert b P) a
  have yb := (separates b (Finset.mem_insert_self _ _)).resolve_left ab.not_ge
  have outside (hy : y ∈ P) : False :=
    (lt_irrefl _) ((separates y (Finset.mem_insert_of_mem hy)).resolve_left ay.not_ge)
  exact ⟨y,ay,yb,outside⟩

/-- Math Workspace anchor: h-bf2be89f6c6b7a6e (Strictly increasing maps are identities).
Strictly increasing total pure-order definable self-maps are identities. -/
theorem strictly_increasing_definable_selfmap_eq_id {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (P : Finset M) (f : M → M) (increasing : StrictMono f)
    (defined : (↑P : Set M).Definable Language.order (partialFunctionGraph fun a : Fin 1 → M => some (f (a 0)))) :
    f = id := by
  classical
  have fixOutside (x : M) (outside : x ∉ P) : f x = x := by
    rcases definable_partial_function_constant_choice_on_order_cell P defined (fun _ => x) with none | ⟨symbol, choices⟩
    · cases none (fun _ => x) (fun _ _ => Iff.rfl)
    · cases symbol with
      | inr i =>
        exact Option.some.inj (choices (fun _ => x) (fun _ _ => Iff.rfl))
      | inl p =>
        obtain ⟨y,xy,separates⟩ := exists_above_without_crossing_finitely_many_marks P x
        have same := (unary_same_order_type_iff (P := (↑P : Set M)) (x := x) (y := y)).mpr
          ⟨fun mem => (outside mem).elim, fun _ _ ax => ax.trans xy,
            fun a ha xa => (separates a ha).resolve_left xa.not_ge⟩
        have atX : f x = p.val := Option.some.inj (choices (fun _ => x) (fun _ _ => Iff.rfl))
        have atY : f y = p.val := Option.some.inj (choices (fun _ => y) same)
        exact ((increasing xy).ne (atX.trans atY.symm)).elim
  funext x
  rcases lt_trichotomy (f x) x with low | fixed | high
  · obtain ⟨y, fy, yx, outside⟩ := exists_between_avoiding_finset P low
    have contrary := increasing yx
    rw [fixOutside y outside] at contrary
    exact (fy.asymm contrary).elim
  · exact fixed
  · obtain ⟨y, xy, yf, outside⟩ := exists_between_avoiding_finset P high
    have contrary := increasing xy
    rw [fixOutside y outside] at contrary
    exact (yf.asymm contrary).elim

private def leftOfClosedInterval {M : Type w} [LinearOrder M] (a : Fin 2 → M) : Option M :=
  if a 0 ≤ a 1 then some (a 0) else none

/-- Math Workspace anchor: h-e53967742f3587b2 (Closed interval choice).
The left endpoint is a parameter-free choice on every nonempty closed interval. -/
theorem closed_interval_left_endpoint_definable {M : Type w} [LinearOrder M] :
    (∅ : Set M).Definable Language.order (partialFunctionGraph (leftOfClosedInterval (M := M))) ∧
      (∀ a b : M, a ≤ b → leftOfClosedInterval ![a,b] = some a ∧ a ∈ Set.Icc a b) := by
  constructor
  · let chooseLeft (t : OrderComparisonTable ((↑(∅ : Finset M) : Set M) ⊕ Fin 2)) :
        Option ((↑(∅ : Finset M) : Set M) ⊕ Fin 2) :=
      if t (Sum.inr 0,Sum.inr 1) then some (Sum.inr 0) else none
    have defined := partial_function_graph_definable_from_order_cell_choices (∅ : Finset M) chooseLeft
    have same (a : Fin 2 → M) : leftOfClosedInterval a =
        (chooseLeft (orderComparisonTable (parameterAndInputAssignment ∅ a))).map
          (parameterAndInputAssignment ∅ a) := by
      by_cases h : a 0 ≤ a 1 <;> simp [leftOfClosedInterval, chooseLeft, orderComparisonTable,
        parameterAndInputAssignment, h]
    simpa only [← same, Finset.coe_empty] using defined
  · exact fun a b h => ⟨by simp [leftOfClosedInterval,h], ⟨le_rfl,h⟩⟩

/-- Math Workspace anchor: h-e53967742f3587b2 (No definable point in the displayed open interval).
For any finite old parameter set, a suitable open interval contains points
but no singleton definable over the old parameters and both endpoints. -/
theorem open_interval_has_no_named_definable_interior_point {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M] (P : Finset M) :
    ∃ a b : M, a < b ∧ (Set.Ioo a b).Nonempty ∧ ∀ y ∈ Set.Ioo a b,
      ¬ (((↑P : Set M) ∪ {a,b}).Definable₁ Language.order {y}) := by
  classical
  obtain ⟨a, above, _⟩ := exists_between_finsets P ∅ (by simp)
  obtain ⟨b, higher⟩ := exists_not_le a
  have ab := lt_of_not_ge higher
  refine ⟨a,b,ab,exists_between ab, fun y hy defined => ?_⟩
  have belonging := finite_definable_unary_subset_of_parameters defined (Set.finite_singleton y)
    (show y ∈ ({y} : Set M) from rfl)
  rcases belonging with old | boundaries
  · exact hy.1.asymm (above y old)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at boundaries
    rcases boundaries with eq | eq
    · exact hy.1.ne eq.symm
    · exact hy.2.ne eq

/-- Math Workspace anchor: h-724eca81ef71005e (An undefinable rational cut).
The cut below the real square root of two is nonempty and bounded, but it has no rational supremum. -/
theorem rational_sqrt_two_cut_not_definable (A : Set ℚ) :
    ¬ A.Definable₁ Language.order {q : ℚ | (q : ℝ) < Real.sqrt 2} := by
  let S : Set ℚ := {q : ℚ | (q : ℝ) < Real.sqrt 2}
  have rootPositive : 0 < Real.sqrt (2 : ℝ) := by positivity
  have rootUpper : Real.sqrt (2 : ℝ) < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  intro defined
  obtain ⟨P, _, finite⟩ := Set.definable_iff_finitely_definable.mp defined
  have inhabited : S.Nonempty := ⟨0,by simp [S,rootPositive]⟩
  have bounded : BddAbove S := ⟨2,fun q hq => by
    have lt : (q : ℝ) < 2 := (show (q : ℝ) < Real.sqrt 2 from hq).trans rootUpper
    exact_mod_cast lt.le⟩
  obtain ⟨r, _, lub⟩ := bounded_definable_unary_has_lub_in_parameters P finite inhabited bounded
  rcases lt_trichotomy (r : ℝ) (Real.sqrt 2) with lower | equal | higher
  · obtain ⟨q,rq,qRoot⟩ := exists_rat_btwn lower
    have rq' : r < q := by exact_mod_cast rq
    exact rq'.not_ge (lub.1 (show q ∈ S from qRoot))
  · exact irrational_sqrt_two ⟨r,equal⟩
  · obtain ⟨q,rootQ,qr⟩ := exists_rat_btwn higher
    have qBound : q ∈ upperBounds S := fun x xs => by
      have xq : (x : ℝ) < (q : ℝ) := (show (x : ℝ) < Real.sqrt 2 from xs).trans rootQ
      exact_mod_cast xq.le
    have qr' : q < r := by exact_mod_cast qr
    exact qr'.not_ge (lub.2 qBound)

/-- Math Workspace anchor: h-724eca81ef71005e (The positive polynomial root).
The ordered real field can specify the square root of two by a positive polynomial root. -/
theorem real_sqrt_two_unique_positive_root : ∃! x : ℝ, 0 < x ∧ x^2 = 1+1 := by
  refine ⟨Real.sqrt 2, ⟨by positivity, ?_⟩, fun y hy => ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) hy.1.le).mpr (by linarith [hy.2])).symm

end MathLibrary.ModelTheory
