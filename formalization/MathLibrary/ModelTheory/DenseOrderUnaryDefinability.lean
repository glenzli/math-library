import MathLibrary.ModelTheory.OrderTypeCells

/-!
# Unary definability in a pure dense linear order

A named point is its own cell. Every other cell is the open gap bounded by
the nearest available parameters, with either endpoint allowed to be absent.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe w

private local instance {M : Type w} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

/-- The parameters followed by one free point, as an assignment of labels. -/
def unaryOrderAssignment {M : Type w} (P : Set M) (x : M) : P ⊕ Fin 1 → M :=
  Sum.elim Subtype.val (fun _ => x)

theorem unary_same_order_type_iff {M : Type w} [LinearOrder M] {P : Set M} {x y : M} :
    SameOrderType (unaryOrderAssignment P x) (unaryOrderAssignment P y) ↔
      (x ∈ P → y = x) ∧
        (∀ a ∈ P, a < x → a < y) ∧ (∀ a ∈ P, x < a → y < a) := by
  constructor
  · intro same
    refine ⟨fun mem => ?_, ?_, ?_⟩
    · let a : P := ⟨x,mem⟩
      exact (same.eq_iff (Sum.inr 0) (Sum.inl a)).mp rfl
    · exact fun a ha => (same.lt_iff (Sum.inl ⟨a,ha⟩) (Sum.inr 0)).mp
    · exact fun a ha => (same.lt_iff (Sum.inr 0) (Sum.inl ⟨a,ha⟩)).mp
  · rintro ⟨fixed, above, below⟩
    by_cases named : x ∈ P
    · obtain rfl := fixed named
      exact fun _ _ => Iff.rfl
    · intro i j
      cases i with
      | inl a =>
        cases j with
        | inl b => rfl
        | inr _ =>
          rcases lt_or_gt_of_ne (fun eq : a.val = x => named (eq ▸ a.property)) with hi | hi
          · exact iff_of_true hi.le (above a.val a.property hi).le
          · exact iff_of_false hi.not_ge (below a.val a.property hi).not_ge
      | inr _ =>
        cases j with
        | inl a =>
          rcases lt_or_gt_of_ne (fun eq : a.val = x => named (eq ▸ a.property)) with hi | hi
          · exact iff_of_false hi.not_ge (above a.val a.property hi).not_ge
          · exact iff_of_true hi.le (below a.val a.property hi).le
        | inr _ => exact iff_of_true le_rfl le_rfl

/-- Math Workspace anchor: h-8e29d2d089f106be (Named singletons).
The unary order cell of a named point is exactly its singleton. -/
theorem named_unary_order_type_cell {M : Type w} [LinearOrder M] {P : Set M} {x : M}
    (named : x ∈ P) :
    {y | SameOrderType (unaryOrderAssignment P x) (unaryOrderAssignment P y)} = {x} := by
  ext y
  rw [Set.mem_setOf_eq, Set.mem_singleton_iff, unary_same_order_type_iff]
  exact ⟨fun h => h.1 named, fun eq => ⟨fun _ => eq, by simp [eq], by simp [eq]⟩⟩

/-- Math Workspace anchor: h-8e29d2d089f106be (Open parameter gaps).
At an unnamed point the unary cell is an open gap, with any finite endpoint a parameter. -/
theorem unnamed_unary_order_type_cell_is_gap {M : Type w} [LinearOrder M]
    (P : Finset M) {x : M} (unnamed : x ∉ P) :
    ∃ left right : Option M, (∀ a, left = some a → a ∈ P) ∧ (∀ b, right = some b → b ∈ P) ∧
      {y | SameOrderType (unaryOrderAssignment (↑P : Set M) x) (unaryOrderAssignment (↑P : Set M) y)} =
        {y | (left.elim True (fun a => a < y)) ∧ (right.elim True (fun b => y < b))} := by
  classical
  let lo := P.filter (· < x)
  let hi := P.filter (x < ·)
  let left : Option M := if h : lo.Nonempty then some (lo.max' h) else none
  let right : Option M := if h : hi.Nonempty then some (hi.min' h) else none
  have leftBound (y : M) :
      left.elim True (fun a => a < y) ↔ ∀ a ∈ P, a < x → a < y := by
    by_cases present : lo.Nonempty
    · simp only [left, dif_pos present, Option.elim_some]
      refine ⟨fun h a ha ax => lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha,ax⟩)) h,
        fun all => ?_⟩
      have mem := Finset.mem_filter.mp (Finset.max'_mem lo present)
      exact all _ mem.1 mem.2
    · simp only [left, dif_neg present, Option.elim_none, true_iff]
      exact fun a ha ax => (present ⟨a,Finset.mem_filter.mpr ⟨ha,ax⟩⟩).elim
  have rightBound (y : M) :
      right.elim True (fun b => y < b) ↔ ∀ a ∈ P, x < a → y < a := by
    by_cases present : hi.Nonempty
    · simp only [right, dif_pos present, Option.elim_some]
      refine ⟨fun h a ha xa => lt_of_lt_of_le h (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ha,xa⟩)),
        fun all => ?_⟩
      have mem := Finset.mem_filter.mp (Finset.min'_mem hi present)
      exact all _ mem.1 mem.2
    · simp only [right, dif_neg present, Option.elim_none, true_iff]
      exact fun a ha xa => (present ⟨a,Finset.mem_filter.mpr ⟨ha,xa⟩⟩).elim
  refine ⟨left,right,?_,?_,?_⟩
  · intro a ha
    by_cases yes : lo.Nonempty
    · have equal : lo.max' yes = a := by simpa [left,yes] using ha
      exact equal ▸ (Finset.mem_filter.mp (Finset.max'_mem lo yes)).1
    · simp [left,yes] at ha
  · intro a ha
    by_cases yes : hi.Nonempty
    · have equal : hi.min' yes = a := by simpa [right,yes] using ha
      exact equal ▸ (Finset.mem_filter.mp (Finset.min'_mem hi yes)).1
    · simp [right,yes] at ha
  · ext y
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, unary_same_order_type_iff, leftBound, rightBound]
    exact ⟨And.right, fun hy => ⟨fun hx => (unnamed hx).elim, hy⟩⟩

/-- For a finite family of marks, there is a point just to the right of x
that does not pass any mark strictly to its right. -/
theorem exists_above_without_crossing_finitely_many_marks {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoTopOrder M] (F : Finset M) (x : M) :
    ∃ y, x < y ∧ ∀ a ∈ F, a ≤ x ∨ y < a := by
  classical
  let higher := F.filter (x < ·)
  by_cases present : higher.Nonempty
  · let first := higher.min' present
    have xFirst : x < first := (Finset.mem_filter.mp (Finset.min'_mem higher present)).2
    obtain ⟨y,xy,yFirst⟩ := exists_between xFirst
    refine ⟨y,xy,fun a ha => ?_⟩
    by_cases above : x < a
    · exact Or.inr (yFirst.trans_le (Finset.min'_le higher a (Finset.mem_filter.mpr ⟨ha,above⟩)))
    · exact Or.inl (le_of_not_gt above)
  · obtain ⟨y,xy⟩ := exists_not_le x
    refine ⟨y,lt_of_not_ge xy,fun a ha => Or.inl (le_of_not_gt fun above => ?_)⟩
    exact present ⟨a,Finset.mem_filter.mpr ⟨ha,above⟩⟩

/-- All points in a finite-parameter definable finite set are named parameters. -/
theorem finite_definable_unary_subset_of_parameters {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    {A S : Set M} (defined : A.Definable₁ Language.order S) (finiteS : S.Finite) :
    S ⊆ A := by
  classical
  obtain ⟨P, subset, h⟩ := Set.definable_iff_finitely_definable.mp defined
  intro x hx
  by_contra outside
  have unnamed : x ∉ P := fun hP => outside (subset hP)
  obtain ⟨y,xy,avoids⟩ := exists_above_without_crossing_finitely_many_marks (P ∪ finiteS.toFinset) x
  have same : SameOrderType (unaryOrderAssignment (↑P : Set M) x) (unaryOrderAssignment (↑P : Set M) y) :=
    unary_same_order_type_iff.mpr ⟨fun hm => (unnamed hm).elim,
      fun _ _ ax => ax.trans xy,
      fun a ha xa => (avoids a (Finset.mem_union.mpr (Or.inl ha))).resolve_left xa.not_ge⟩
  have hy : y ∈ S := (definable_mem_iff_of_same_order_type P.finite_toSet h same).mp hx
  exact (lt_irrefl y) ((avoids y (Finset.mem_union.mpr (Or.inr (finiteS.mem_toFinset.mpr hy)))).resolve_left
    xy.not_ge)

/-- A parameter names its own singleton by equality. -/
theorem singleton_definable_in_order_of_mem {M : Type w} [LE M] {A : Set M} {a : M}
    (named : a ∈ A) : A.Definable₁ Language.order {a} := by
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨(Term.var (Sum.inr 0)).equal (Term.var (Sum.inl ⟨a,named⟩)), ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Formula.realize_equal, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]

/-- Math Workspace anchor: h-8e29d2d089f106be (Both closures equal the parameters).
In a pure dense linear order, algebraic and definable closure both equal the parameter set. -/
theorem algebraic_and_definable_points_eq_parameters {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (A : Set M) :
    {x | ∃ S : Set M, S.Finite ∧ x ∈ S ∧ A.Definable₁ Language.order S} = A ∧
      {x | A.Definable₁ Language.order {x}} = A := by
  constructor
  · ext x
    exact ⟨fun ⟨S,finite,belongs,defined⟩ => finite_definable_unary_subset_of_parameters defined finite belongs,
      fun mem => ⟨{x}, Set.finite_singleton _, rfl, singleton_definable_in_order_of_mem mem⟩⟩
  · ext x
    exact ⟨fun defined => finite_definable_unary_subset_of_parameters defined (Set.finite_singleton x) rfl,
      singleton_definable_in_order_of_mem⟩

private theorem exists_above_finite_non_upper_bounds {M : Type w} [LinearOrder M]
    {S : Set M} (nonempty : S.Nonempty) (F : Finset M)
    (none : ∀ a ∈ F, a ∉ upperBounds S) : ∃ x ∈ S, ∀ a ∈ F, a < x := by
  classical
  by_cases present : F.Nonempty
  · let last := F.max' present
    have notBound := none last (Finset.max'_mem _ _)
    have point : ∃ x ∈ S, last < x := by
      by_contra absent
      apply notBound
      exact fun y hy => le_of_not_gt fun gt => absent ⟨y,hy,gt⟩
    obtain ⟨x,xs,last_lt⟩ := point
    exact ⟨x,xs,fun a ha => lt_of_le_of_lt (Finset.le_max' _ _ ha) last_lt⟩
  · obtain ⟨x,xs⟩ := nonempty
    exact ⟨x,xs,fun a ha => (present ⟨a,ha⟩).elim⟩

/-- Math Workspace anchor: h-8e29d2d089f106be (A least upper bound in the model).
A nonempty bounded definable set in a pure dense linear order has a least
upper bound, and that bound is one of any finite set of defining parameters. -/
theorem bounded_definable_unary_has_lub_in_parameters {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (P : Finset M) {S : Set M} (defined : (↑P : Set M).Definable₁ Language.order S)
    (nonempty : S.Nonempty) (bounded : BddAbove S) : ∃ r ∈ P, IsLUB S r := by
  classical
  let upper := P.filter (· ∈ upperBounds S)
  have upperNonempty : upper.Nonempty := by
    by_contra none
    have noBound (p : M) (hp : p ∈ P) (ub : p ∈ upperBounds S) : False :=
      none ⟨p, Finset.mem_filter.mpr ⟨hp,ub⟩⟩
    obtain ⟨x,xs,above⟩ := exists_above_finite_non_upper_bounds nonempty P noBound
    obtain ⟨z,zub⟩ := bounded
    obtain ⟨y,aboveMax⟩ := exists_not_le (max x z)
    have xy := lt_of_le_of_lt (le_max_left x z) (lt_of_not_ge aboveMax)
    have zy := lt_of_le_of_lt (le_max_right x z) (lt_of_not_ge aboveMax)
    have same : SameOrderType (unaryOrderAssignment (↑P : Set M) x) (unaryOrderAssignment (↑P : Set M) y) :=
      unary_same_order_type_iff.mpr ⟨fun hp => (lt_irrefl x (above x hp)).elim,
        fun a ha ax => ax.trans xy, fun a ha xa => (xa.asymm (above a ha)).elim⟩
    exact zy.not_ge (zub ((definable_mem_iff_of_same_order_type P.finite_toSet defined same).mp xs))
  let r := upper.min' upperNonempty
  have rm := Finset.mem_filter.mp (Finset.min'_mem upper upperNonempty)
  refine ⟨r,rm.1,rm.2,fun z zub => ?_⟩
  by_contra! zr
  let below := P.filter (· < r)
  have notBounds (p : M) (hp : p ∈ below) (bound : p ∈ upperBounds S) : False := by
    obtain ⟨pIn,pr⟩ := Finset.mem_filter.mp hp
    exact pr.not_ge (Finset.min'_le upper p (Finset.mem_filter.mpr ⟨pIn,bound⟩))
  obtain ⟨x,xs,above⟩ := exists_above_finite_non_upper_bounds nonempty below notBounds
  have xz := zub xs
  have xr := xz.trans_lt zr
  obtain ⟨y,zy,yr⟩ := exists_between zr
  have xy := xz.trans_lt zy
  have same : SameOrderType (unaryOrderAssignment (↑P : Set M) x) (unaryOrderAssignment (↑P : Set M) y) :=
    unary_same_order_type_iff.mpr ⟨fun h => (lt_irrefl x (above x (Finset.mem_filter.mpr ⟨h,xr⟩))).elim,
      fun _ _ ax => ax.trans xy, fun a ha xa => by
        have ra : r ≤ a := by
          by_contra! ar
          exact xa.asymm (above a (Finset.mem_filter.mpr ⟨ha,ar⟩))
        exact yr.trans_le ra⟩
  exact zy.not_ge (zub ((definable_mem_iff_of_same_order_type P.finite_toSet defined same).mp xs))

end MathLibrary.ModelTheory
