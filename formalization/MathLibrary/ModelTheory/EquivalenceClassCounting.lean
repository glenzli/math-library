import MathLibrary.ModelTheory.EquivalenceClassBackAndForth

/-!
# Formulas saying an equivalence class has a specified size

A finite block of witnesses lists all members of a class, with distinctness,
membership, and exhaustion asserted in the matrix.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Structure

namespace MathLibrary.ModelTheory

open CountableInfinitaryFormula

private def finiteAnd {L : Language} {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → CountableInfinitaryFormula L n) → CountableInfinitaryFormula L n
  | 0, _ => truth
  | _ + 1, formulas => both (formulas 0) (finiteAnd (fun j => formulas j.succ))

private def finiteOr {L : Language} {n m : ℕ} (formulas : Fin m → CountableInfinitaryFormula L n) :
    CountableInfinitaryFormula L n :=
  neg (finiteAnd (fun j => neg (formulas j)))

private theorem realizes_finite_and {L : Language} {M : Type} [L.Structure M] {n m : ℕ}
    (formulas : Fin m → CountableInfinitaryFormula L n) (a : Fin n → M) :
    (finiteAnd formulas).Realize a ↔ ∀ j, (formulas j).Realize a := by
  induction m with
  | zero => simp [finiteAnd, Realize]
  | succ m ih => simp only [finiteAnd, Realize, ih, Fin.forall_fin_succ]

private theorem realizes_finite_or {L : Language} {M : Type} [L.Structure M] {n m : ℕ}
    (formulas : Fin m → CountableInfinitaryFormula L n) (a : Fin n → M) :
    (finiteOr formulas).Realize a ↔ ∃ j, (formulas j).Realize a := by
  classical
  change ¬ (finiteAnd (fun j => neg (formulas j))).Realize a ↔ _
  rw [realizes_finite_and]
  simp only [Realize, not_forall, not_not]

private def existsAtEnd {L : Language} {n : ℕ} :
    ∀ m : ℕ, CountableInfinitaryFormula L (n + m) → CountableInfinitaryFormula L n
  | 0, φ => φ
  | m + 1, φ => existsAtEnd m (ex φ)

private theorem realizes_exists_at_end {L : Language} {M : Type} [L.Structure M] {n : ℕ}
    (m : ℕ) (φ : CountableInfinitaryFormula L (n + m)) (a : Fin n → M) :
    (existsAtEnd m φ).Realize a ↔ ∃ witnesses : Fin m → M, φ.Realize (Fin.append a witnesses) := by
  induction m with
  | zero =>
    change φ.Realize a ↔ _
    constructor
    · intro holds
      exact ⟨Fin.elim0, by simpa [Fin.append_elim0] using holds⟩
    · rintro ⟨witnesses, holds⟩
      rwa [Fin.append_right_nil _ _ rfl] at holds
  | succ m ih =>
    rw [existsAtEnd, ih]
    change (∃ xs : Fin m → M, ∃ x : M, φ.Realize (Fin.snoc (Fin.append a xs) x)) ↔ _
    constructor
    · rintro ⟨xs, x, holds⟩
      exact ⟨Fin.snoc xs x, by rwa [Fin.append_snoc]⟩
    · rintro ⟨xs, holds⟩
      refine ⟨Fin.init xs, xs (Fin.last m), ?_⟩
      rwa [← Fin.append_snoc, Fin.snoc_init_self]

/-- The binary symbol is interpreted as class membership in these examples. -/
def ClassRel {M : Type} [Language.graph.Structure M] (x y : M) : Prop :=
  RelMap adj ![x, y]

/-- Atomic class membership of two slots. -/
def classAtom {n : ℕ} (i j : Fin n) : CountableInfinitaryFormula Language.graph n :=
  quantifierFree (adj.formula₂ (.var i) (.var j)) (BoundedFormula.IsAtomic.rel _ _).isQF

private def vertexAtom {n : ℕ} (i j : Fin n) : CountableInfinitaryFormula Language.graph n :=
  quantifierFree ((Term.var i).equal (.var j)) (BoundedFormula.IsAtomic.equal _ _).isQF

theorem realizes_class_atom {M : Type} [Language.graph.Structure M] {n : ℕ}
    (a : Fin n → M) (i j : Fin n) : (classAtom i j).Realize a ↔ ClassRel (a i) (a j) := by
  simp only [classAtom, Realize, Formula.realize_rel₂, Term.realize_var, ClassRel]

private theorem realizes_vertex_atom {M : Type} [Language.graph.Structure M] {n : ℕ}
    (a : Fin n → M) (i j : Fin n) : (vertexAtom i j).Realize a ↔ a i = a j :=
  Iff.rfl

private def distinctVertices {n m : ℕ} (positions : Fin m → Fin n) :
    CountableInfinitaryFormula Language.graph n :=
  finiteAnd (fun i => finiteAnd (fun j =>
    if i = j then truth else neg (vertexAtom (positions i) (positions j))))

private theorem realizes_distinct_vertices {M : Type} [Language.graph.Structure M] {n m : ℕ}
    (positions : Fin m → Fin n) (a : Fin n → M) :
    (distinctVertices positions).Realize a ↔ Function.Injective (a ∘ positions) := by
  simp only [distinctVertices, realizes_finite_and]
  constructor
  · intro holds i j equal
    by_contra different
    have x := holds i j
    rw [if_neg different] at x
    exact x equal
  · intro inj i j
    by_cases same : i = j
    · simp [same, Realize]
    · rw [if_neg same]
      exact fun h => same (inj h)

private def exactClassMatrix {n : ℕ} (ref : Fin n) (m : ℕ) :
    CountableInfinitaryFormula Language.graph (n + m) :=
  let names := Fin.natAdd n (m := m)
  let point := Fin.castAdd m ref
  both (distinctVertices names)
    (both (finiteAnd (fun i => classAtom point (names i)))
      (all (implies (classAtom point.castSucc (Fin.last (n + m)))
        (finiteOr (fun i => vertexAtom (names i).castSucc (Fin.last (n + m)))))))

/-- A formula saying that the class at this slot has exactly the given size.
The quantifier block and the matrix use only finitary connectives. -/
def exactClassSizeFormula {n : ℕ} (ref : Fin n) (m : ℕ) :
    CountableInfinitaryFormula Language.graph n :=
  existsAtEnd m (exactClassMatrix ref m)

/-- An explicit bijection with the class at the specified point. -/
def HasClassSize {M : Type} [Language.graph.Structure M] (x : M) (m : ℕ) : Prop :=
  Nonempty (Fin m ≃ {y : M // ClassRel x y})

private theorem realizes_exact_class_matrix {M : Type} [Language.graph.Structure M]
    {n m : ℕ} (ref : Fin n) (a : Fin n → M) (b : Fin m → M) :
    (exactClassMatrix ref m).Realize (Fin.append a b) ↔
      Function.Injective b ∧ (∀ i, ClassRel (a ref) (b i)) ∧
        ∀ x, ClassRel (a ref) x → ∃ i, b i = x := by
  change ((distinctVertices (Fin.natAdd n (m := m))).Realize (Fin.append a b) ∧
    (finiteAnd (fun i : Fin m => classAtom (Fin.castAdd m ref) (Fin.natAdd n i))).Realize
      (Fin.append a b) ∧
    (∀ x : M, (classAtom (Fin.castAdd m ref).castSucc (Fin.last (n + m))).Realize
      (Fin.snoc (Fin.append a b) x) →
      (finiteOr (fun i : Fin m => vertexAtom (Fin.natAdd n i).castSucc (Fin.last (n + m)))).Realize
        (Fin.snoc (Fin.append a b) x))) ↔ _
  simp only [realizes_distinct_vertices, realizes_finite_and, realizes_finite_or, realizes_class_atom,
    realizes_vertex_atom, Function.comp_def, Fin.append_right, Fin.append_left,
    Fin.snoc_castSucc, Fin.snoc_last]

theorem realizes_exact_class_size_formula {M : Type} [Language.graph.Structure M]
    {n : ℕ} (ref : Fin n) (a : Fin n → M) (m : ℕ) :
    (exactClassSizeFormula ref m).Realize a ↔ HasClassSize (a ref) m := by
  classical
  rw [exactClassSizeFormula, realizes_exists_at_end]
  simp only [realizes_exact_class_matrix]
  constructor
  · rintro ⟨b, inj, classes, exhausts⟩
    let f (i : Fin m) : {x : M // ClassRel (a ref) x} := ⟨b i, classes i⟩
    refine ⟨_root_.Equiv.ofBijective f ⟨fun _ _ eq => inj (congrArg Subtype.val eq), ?_⟩⟩
    intro x
    obtain ⟨i, eq⟩ := exhausts x.val x.property
    exact ⟨i, Subtype.ext eq⟩
  · rintro ⟨e⟩
    let b := Subtype.val ∘ e
    refine ⟨b, Subtype.val_injective.comp e.injective, fun i => (e i).property, ?_⟩
    intro x inClass
    obtain ⟨i, eq⟩ := e.surjective ⟨x, inClass⟩
    exact ⟨i, congrArg Subtype.val eq⟩

end MathLibrary.ModelTheory
