import MathLibrary.ModelTheory.ScottSentenceConstruction
import Mathlib.ModelTheory.Graph
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite and transfinite games on equivalence classes

Below a fixed finite round budget, pair the small classes by size. Pair the
large finite classes with a shifted list of large classes and the added
infinite class. A matched large class always has an unused point.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Structure
open scoped Ordinal

namespace MathLibrary.ModelTheory

/-- One class of each nonzero finite size, with no infinite class. -/
def FiniteClassVertices := Σ j : ℕ, Fin (j + 1)

/-- The finite fibers together with one countably infinite fiber. -/
def ExtraClassFiber : Option ℕ → Type
  | none => ℕ
  | some j => Fin (j + 1)

def ExtraClassVertices := Σ j, ExtraClassFiber j

instance : Language.graph.Structure FiniteClassVertices where
  RelMap | .adj => fun x => (x 0).1 = (x 1).1

instance : Language.graph.Structure ExtraClassVertices where
  RelMap | .adj => fun x => (x 0).1 = (x 1).1

private def classPairing (k : ℕ) : ℕ ≃ Option ℕ where
  toFun j := if j < k then some j else if j = k then none else some (j - 1)
  invFun
    | none => k
    | some j => if j < k then j else j + 1
  left_inv j := by
    by_cases low : j < k
    · simp [low]
    by_cases exactK : j = k
    · simp [exactK]
    have lower : ¬ j - 1 < k := by omega
    simp [low, exactK, lower]
    omega
  right_inv o := by
    cases o with
    | none => simp
    | some j =>
      by_cases low : j < k
      · simp [low]
      have higher : ¬ j + 1 < k := by omega
      have diff : j + 1 ≠ k := by omega
      simp [low, higher, diff]

private theorem small_class_pairing {k j : ℕ} (small : j < k) :
    classPairing k j = some j := by
  simp [classPairing, small]

private theorem large_class_pairing {k j t : ℕ} (large : k ≤ j)
    (label : classPairing k j = some t) : k ≤ t + 1 := by
  by_cases same : j = k
  · simp [classPairing, same] at label
  have notSmall : ¬ j < k := not_lt_of_ge large
  simp [classPairing, notSmall, same] at label
  omega

private def copyFiniteVertex (x : FiniteClassVertices) : ExtraClassVertices :=
  ⟨some x.1, x.2⟩

private theorem copyFiniteVertex_injective : Function.Injective copyFiniteVertex := by
  rintro ⟨i, x⟩ ⟨j, y⟩ agreement
  have same : i = j := Option.some.inj (congrArg Sigma.fst agreement)
  subst j
  have positions : x = y := eq_of_heq (Sigma.mk.inj_iff.mp agreement).2
  subst y
  rfl

private theorem finite_vertex_of_finite_label {y : ExtraClassVertices} {i : ℕ}
    (tag : y.1 = some i) : ∃ x : FiniteClassVertices, copyFiniteVertex x = y ∧ x.1 = i := by
  obtain ⟨j, b⟩ := y
  change j = some i at tag
  subst j
  exact ⟨⟨i, b⟩, rfl, rfl⟩

private def finiteClassEmbedding {k j : ℕ} (large : k ≤ j + 1) : Fin k ↪ FiniteClassVertices :=
  ⟨fun p => ⟨j, Fin.castLE large p⟩, fun _ _ eq =>
    Fin.castLE_injective large (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)⟩

private def extraClassEmbedding (k : ℕ) (o : Option ℕ)
    (large : ∀ j, o = some j → k ≤ j + 1) : Fin k ↪ ExtraClassVertices := by
  let e : Fin k ↪ ExtraClassFiber o := by
    cases o with
    | none => exact ⟨Fin.val, Fin.val_injective⟩
    | some j => exact Fin.castLEEmb (large j rfl)
  exact ⟨fun p => ⟨o, e p⟩, fun _ _ same =>
    e.injective (eq_of_heq (Sigma.mk.inj_iff.mp same).2)⟩

private theorem unused_point_in_large_fiber {V : Type} {k n : ℕ}
    (room : n < k) (b : Fin n → V) (e : Fin k ↪ V) : ∃ p, e p ∉ Set.range b := by
  classical
  by_contra none
  have all (i : Fin k) : ∃ j : Fin n, b j = e i := by
    by_contra notFound
    exact none ⟨i, notFound⟩
  choose j found using all
  have inj : Function.Injective j := by
    intro x y same
    apply e.injective
    rw [← found x, ← found y, same]
  exact (not_le_of_gt room) (by simpa using Fintype.card_le_of_injective j inj)

private structure ClassGameMatch (k : ℕ) {n : ℕ} (a : Fin n → FiniteClassVertices)
    (b : Fin n → ExtraClassVertices) : Prop where
  equality : ∀ i j, a i = a j ↔ b i = b j
  labels : ∀ i, classPairing k (a i).1 = (b i).1
  smallCopies : ∀ i, (a i).1 < k → b i = copyFiniteVertex (a i)

namespace ClassGameMatch

variable {k n : ℕ} {a : Fin n → FiniteClassVertices} {b : Fin n → ExtraClassVertices}

private theorem snoc (h : ClassGameMatch k a b) {x : FiniteClassVertices} {y : ExtraClassVertices}
    (equal : ∀ i, a i = x ↔ b i = y) (labels : classPairing k x.1 = y.1)
    (small : x.1 < k → y = copyFiniteVertex x) :
    ClassGameMatch k (Fin.snoc a x) (Fin.snoc b y) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact eq_comm.trans ((equal j).trans eq_comm)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using equal i
      · simpa only [Fin.snoc_castSucc] using h.equality i j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using labels
    · simpa only [Fin.snoc_castSucc] using h.labels j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using small
    · simpa only [Fin.snoc_castSucc] using h.smallCopies j

private theorem extend_left (h : ClassGameMatch k a b) (room : n < k) (x : FiniteClassVertices) :
    ∃ y : ExtraClassVertices, ClassGameMatch k (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  by_cases used : x ∈ Set.range a
  · obtain ⟨i, rfl⟩ := used
    exact ⟨b i, h.snoc (fun j => h.equality j i) (h.labels i) (h.smallCopies i)⟩
  by_cases small : x.1 < k
  · refine ⟨copyFiniteVertex x, h.snoc ?_ (small_class_pairing small) (fun _ => rfl)⟩
    intro i
    refine iff_of_false (fun eq => used ⟨i, eq⟩) (fun eq => ?_)
    have equalTag : classPairing k (a i).1 = classPairing k x.1 :=
      (h.labels i).trans ((congrArg Sigma.fst eq).trans (small_class_pairing small).symm)
    have equalClass := (classPairing k).injective equalTag
    have equalCopy := (h.smallCopies i (equalClass.symm ▸ small)).symm.trans eq
    exact used ⟨i, copyFiniteVertex_injective equalCopy⟩
  · let e := extraClassEmbedding k (classPairing k x.1) (fun j label =>
      large_class_pairing (le_of_not_gt small) label)
    obtain ⟨p, unused⟩ := unused_point_in_large_fiber room b e
    refine ⟨e p, h.snoc ?_ rfl (fun small' => (small small').elim)⟩
    intro i
    exact iff_of_false (fun eq => used ⟨i, eq⟩) (fun eq => unused ⟨i, eq⟩)

private theorem extend_right (h : ClassGameMatch k a b) (room : n < k) (y : ExtraClassVertices) :
    ∃ x : FiniteClassVertices, ClassGameMatch k (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  by_cases used : y ∈ Set.range b
  · obtain ⟨i, rfl⟩ := used
    exact ⟨a i, h.snoc (fun j => h.equality j i) (h.labels i) (h.smallCopies i)⟩
  let j := (classPairing k).symm y.1
  have paired : classPairing k j = y.1 := (classPairing k).apply_symm_apply y.1
  by_cases small : j < k
  · have label : y.1 = some j := paired.symm.trans (small_class_pairing small)
    obtain ⟨x, eqCopy, eqClass⟩ := finite_vertex_of_finite_label label
    refine ⟨x, h.snoc ?_ (eqClass.symm ▸ paired) (fun _ => eqCopy.symm)⟩
    intro i
    refine iff_of_false (fun eq => ?_) (fun eq => used ⟨i, eq⟩)
    have isSmall : (a i).1 < k := by rw [eq, eqClass]; exact small
    exact used ⟨i, (h.smallCopies i isSmall).trans ((congrArg copyFiniteVertex eq).trans eqCopy)⟩
  · let e := finiteClassEmbedding (by omega : k ≤ j + 1)
    obtain ⟨p, unused⟩ := unused_point_in_large_fiber room a e
    refine ⟨e p, h.snoc ?_ paired (fun small' => (small small').elim)⟩
    intro i
    exact iff_of_false (fun eq => unused ⟨i, eq⟩) (fun eq => used ⟨i, eq⟩)

end ClassGameMatch

private def classTermVariable {α : Type} : Language.graph.Term α → α
  | .var i => i
  | .func symbol _ => Empty.elim symbol

private theorem realize_class_term {M : Type} [Language.graph.Structure M]
    {α : Type} (t : Language.graph.Term α) (a : α → M) :
    t.realize a = a (classTermVariable t) := by
  cases t with
  | var _ => rfl
  | func symbol _ => exact Empty.elim symbol

private theorem qf_agrees_on_vertex_and_class_data {α : Type} {n : ℕ}
    (a : α → FiniteClassVertices) (b : α → ExtraClassVertices)
    (xs : Fin n → FiniteClassVertices) (ys : Fin n → ExtraClassVertices)
    (pointData : ∀ i j, Sum.elim a xs i = Sum.elim a xs j ↔ Sum.elim b ys i = Sum.elim b ys j)
    (classData : ∀ i j, (Sum.elim a xs i).1 = (Sum.elim a xs j).1 ↔
      (Sum.elim b ys i).1 = (Sum.elim b ys j).1)
    {φ : Language.graph.BoundedFormula α n} (qf : φ.IsQF) : φ.Realize a xs ↔ φ.Realize b ys := by
  induction qf with
  | falsum => rfl
  | of_isAtomic atom =>
    cases atom with
    | equal s t =>
      change s.realize (Sum.elim a xs) = t.realize (Sum.elim a xs) ↔
        s.realize (Sum.elim b ys) = t.realize (Sum.elim b ys)
      simp only [realize_class_term]
      exact pointData _ _
    | rel r terms =>
      cases r
      change ((terms 0).realize (Sum.elim a xs)).1 = ((terms 1).realize (Sum.elim a xs)).1 ↔
        ((terms 0).realize (Sum.elim b ys)).1 = ((terms 1).realize (Sum.elim b ys)).1
      simp only [realize_class_term]
      exact classData _ _
  | imp _ _ hp hq => exact imp_congr hp hq

private theorem classGameMatch_agrees_qf {k n : ℕ} {a : Fin n → FiniteClassVertices}
    {b : Fin n → ExtraClassVertices} (h : ClassGameMatch k a b) :
    QuantifierFreeTupleAgreement (L := Language.graph) a b := by
  intro φ qf
  apply qf_agrees_on_vertex_and_class_data a b default default ?_ ?_ qf
  · rintro (i | i) (j | j)
    · exact h.equality i j
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  · rintro (i | i) (j | j)
    · change (a i).1 = (a j).1 ↔ (b i).1 = (b j).1
      rw [← h.labels i, ← h.labels j]
      exact (classPairing k).injective.eq_iff.symm
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

private theorem qf_agreement_gives_equality {n : ℕ} {a : Fin n → FiniteClassVertices}
    {b : Fin n → ExtraClassVertices} (qf : QuantifierFreeTupleAgreement (L := Language.graph) a b)
    (i j : Fin n) : a i = a j ↔ b i = b j :=
  qf ((Term.var i).equal (.var j)) (BoundedFormula.IsAtomic.equal _ _).isQF

private theorem qf_agreement_gives_class_equality {n : ℕ} {a : Fin n → FiniteClassVertices}
    {b : Fin n → ExtraClassVertices} (qf : QuantifierFreeTupleAgreement (L := Language.graph) a b)
    (i j : Fin n) : (a i).1 = (a j).1 ↔ (b i).1 = (b j).1 := by
  let x : Language.graph.Term (Fin n) := .var i
  let y : Language.graph.Term (Fin n) := .var j
  change RelMap adj ![a i, a j] ↔ RelMap adj ![b i, b j]
  simpa only [Formula.realize_rel₂, Term.realize_var, x, y] using
    qf (adj.formula₂ x y) (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem game_profile_implies_finite_rank (k r : ℕ) {n : ℕ}
    {a : Fin n → FiniteClassVertices} {b : Fin n → ExtraClassVertices}
    (room : n + r ≤ k) (profile : ClassGameMatch k a b) :
    BackAndForthMatches (L := Language.graph) (r : Ordinal.{0}) a b := by
  induction r generalizing n with
  | zero =>
    exact (back_and_forth_zero_iff a b).mpr (classGameMatch_agrees_qf profile)
  | succ r ih =>
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    refine (back_and_forth_successor_iff _ a b).mpr ⟨classGameMatch_agrees_qf profile, ?_, ?_⟩
    · intro x
      obtain ⟨y, next⟩ := profile.extend_left (by omega) x
      exact ⟨y, ih (by omega) next⟩
    · intro y
      obtain ⟨x, next⟩ := profile.extend_right (by omega) y
      exact ⟨x, ih (by omega) next⟩

/-- Before the game starts, the two equivalence-relation structures match at
every finite rank. -/
theorem equivalence_class_examples_match_at_finite_ranks (r : ℕ) :
    BackAndForthMatches (L := Language.graph) (r : Ordinal.{0})
      (default : Fin 0 → FiniteClassVertices) (default : Fin 0 → ExtraClassVertices) :=
  game_profile_implies_finite_rank r r (by simp)
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Math Workspace anchor: h-3f672d797882f330 (有限类与额外的无限类).
The finite game strategies give an empty-tuple match at the first limit rank. -/
theorem equivalence_class_examples_match_at_omega :
    BackAndForthMatches (L := Language.graph) ω
      (default : Fin 0 → FiniteClassVertices) (default : Fin 0 → ExtraClassVertices) := by
  apply (back_and_forth_unfold ω _ _).mpr
  refine ⟨(equivalence_class_examples_match_at_finite_ranks 0).quantifierFree, ?_⟩
  intro β lower
  obtain ⟨r, rfl⟩ := Ordinal.lt_omega0.mp lower
  have atSuccessor := equivalence_class_examples_match_at_finite_ranks (r + 1)
  rw [Nat.cast_succ, ← Order.succ_eq_add_one] at atSuccessor
  exact ((back_and_forth_successor_iff (r : Ordinal.{0}) _ _).mp atSuccessor).2

private theorem snoc_injective_of_fresh {V : Type} {n : ℕ} {a : Fin n → V}
    (injective : Function.Injective a) {x : V} (fresh : x ∉ Set.range a) :
    Function.Injective (Fin.snoc a x : Fin (n + 1) → V) := by
  intro i
  refine Fin.lastCases ?_ (fun p => ?_) i
  · intro j
    refine Fin.lastCases ?_ (fun q => ?_) j
    · intro _
      rfl
    · intro eq
      exact (fresh ⟨q, by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using eq.symm⟩).elim
  · intro j
    refine Fin.lastCases ?_ (fun q => ?_) j
    · intro eq
      exact (fresh ⟨p, by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using eq⟩).elim
    · intro eq
      exact congrArg Fin.castSucc (injective (by simpa only [Fin.snoc_castSucc] using eq))

private theorem class_bound_of_injective_tuple {n j : ℕ} {a : Fin n → FiniteClassVertices}
    (injective : Function.Injective a) (sameClass : ∀ i, (a i).1 = j) : n ≤ j + 1 := by
  classical
  let e := finiteClassEmbedding (j := j) (le_refl (j + 1))
  have represented (i : Fin n) : ∃ p : Fin (j + 1), e p = a i := by
    have tag := sameClass i
    match value : a i with
    | ⟨l, p⟩ =>
      rw [value] at tag
      change l = j at tag
      subst l
      exact ⟨p, rfl⟩
  choose p rep using represented
  have pinj : Function.Injective p := by
    intro i l same
    apply injective
    rw [← rep i, ← rep l, same]
  simpa using Fintype.card_le_of_injective p pinj

private theorem finite_class_cannot_match_more_points {j : ℕ} (r : ℕ) {n : ℕ}
    (nonempty : 0 < n) (tooMany : j + 1 < n + r)
    {a : Fin n → FiniteClassVertices} {b : Fin n → ExtraClassVertices}
    (sameA : ∀ i, (a i).1 = j) (sameB : ∀ i, (b i).1 = none)
    (injA : Function.Injective a) (injB : Function.Injective b) :
    ¬ BackAndForthMatches (L := Language.graph) (r : Ordinal.{0}) a b := by
  induction r generalizing n with
  | zero =>
    exact fun _ => (not_le_of_gt (by simpa using tooMany : j + 1 < n))
      (class_bound_of_injective_tuple injA sameA)
  | succ r ih =>
    intro agreement
    rw [Nat.cast_succ, ← Order.succ_eq_add_one] at agreement
    let fiber := extraClassEmbedding (n + 1) none (fun _ h => by cases h)
    obtain ⟨p, fresh⟩ := unused_point_in_large_fiber (n.lt_succ_self) b fiber
    let y := fiber p
    obtain ⟨x, newAgreement⟩ := ((back_and_forth_successor_iff _ a b).mp agreement).2.2 y
    have compare := newAgreement.quantifierFree
    have yClass : y.1 = none := rfl
    let i : Fin n := ⟨0, nonempty⟩
    have rightComparison : ((Fin.snoc b y : Fin (n + 1) → ExtraClassVertices) (Fin.last n)).1 =
        ((Fin.snoc b y : Fin (n + 1) → ExtraClassVertices) i.castSucc).1 := by
      simp only [Fin.snoc_last, Fin.snoc_castSucc, yClass, sameB]
    have xClass : x.1 = j := by
      have oneClass := (qf_agreement_gives_class_equality compare (Fin.last n) i.castSucc).mpr
        rightComparison
      simpa only [Fin.snoc_last, Fin.snoc_castSucc, sameA] using oneClass
    have allA (p : Fin (n + 1)) : ((Fin.snoc a x : Fin (n + 1) → FiniteClassVertices) p).1 = j :=
      Fin.lastCases (by simpa only [Fin.snoc_last] using xClass)
        (fun q => by simpa only [Fin.snoc_castSucc] using sameA q) p
    have allB (p : Fin (n + 1)) : ((Fin.snoc b y : Fin (n + 1) → ExtraClassVertices) p).1 = none :=
      Fin.lastCases (by simpa only [Fin.snoc_last] using yClass)
        (fun q => by simpa only [Fin.snoc_castSucc] using sameB q) p
    have nextInjB := snoc_injective_of_fresh injB (show y ∉ Set.range b from fresh)
    have nextInjA : Function.Injective (Fin.snoc a x : Fin (n + 1) → FiniteClassVertices) :=
      fun i j agree => nextInjB ((qf_agreement_gives_equality compare i j).mp agree)
    exact ih (by omega) (by omega) allA allB nextInjA nextInjB newAgreement

/-- Math Workspace anchor: h-3f672d797882f330 (有限类与额外的无限类).
In the successor game, the first point chosen in the extra infinite class
cannot be matched by a point from any of the finite classes. -/
theorem equivalence_class_examples_separate_at_omega_succ :
    ¬ BackAndForthMatches (L := Language.graph) (Order.succ (ω : Ordinal.{0}))
      (default : Fin 0 → FiniteClassVertices) (default : Fin 0 → ExtraClassVertices) := by
  intro successor
  let y : ExtraClassVertices := ⟨none, (0 : ℕ)⟩
  obtain ⟨x, survives⟩ := ((back_and_forth_successor_iff ω _ _).mp successor).2.2 y
  have bad := finite_class_cannot_match_more_points (j := x.1) (n := 1) (x.1 + 1) (by decide)
    (by omega : x.1 + 1 < 1 + (x.1 + 1))
    (a := Fin.snoc default x) (b := Fin.snoc default y)
    (fun i => by rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last])
    (fun i => by rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last])
    (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
  exact bad (survives.mono (Ordinal.natCast_lt_omega0 (x.1 + 1)).le)

end MathLibrary.ModelTheory
