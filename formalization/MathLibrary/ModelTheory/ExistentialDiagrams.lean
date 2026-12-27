import MathLibrary.ModelTheory.FiniteRealization
import Mathlib.ModelTheory.Complexity

/-!
# Existential facts and finite parts of a diagram

A finite family of quantifier-free facts about named elements can be
expressed as a single existential formula about the designated parameters.
Restricting its free variables makes the list of witnesses finite.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory

namespace MathLibrary.ModelTheory

universe u v w z t

private theorem isQF_restrictFreeVar {L : Language.{u,v}} {α : Type w} {β : Type z}
    [DecidableEq α] {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsQF) :
    ∀ e : φ.freeVarFinset → β, (φ.restrictFreeVar e).IsQF := by
  induction h with
  | falsum => exact fun _ => BoundedFormula.IsQF.falsum
  | of_isAtomic atomic =>
    cases atomic with
    | equal => exact fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel => exact fun _ => (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ihLeft ihRight =>
    exact fun e => (ihLeft (e ∘ Set.inclusion Finset.subset_union_left)).imp
      (ihRight (e ∘ Set.inclusion Finset.subset_union_right))

private theorem isExistential_exs {L : Language.{u,v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsExistential) : φ.exs.IsExistential := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.ex

/-- Existentially binding a finite family of variables in a quantifier-free
formula gives an existential formula in the syntactic sense. -/
theorem existential_formula_iExs_of_quantifier_free {L : Language.{u,v}} {α : Type w}
    {β : Type z} [Finite β] {φ : L.Formula (α ⊕ β)} (h : φ.IsQF) :
    (Formula.iExs β φ).IsExistential := by
  unfold Formula.iExs
  exact isExistential_exs (h.relabel _).isExistential

private theorem conjunction_isQF {L : Language.{u,v}} {α : Type w} {ι : Type z} [Finite ι]
    (f : ι → L.Formula α) (h : ∀ j, (f j).IsQF) :
    (Formula.iInf f).IsQF := by
  letI : Fintype ι := Fintype.ofFinite ι
  change (((Finset.univ : Finset ι).toList.map f).foldr (· ⊓ ·) ⊤).IsQF
  generalize (Finset.univ : Finset ι).toList = js
  induction js with
  | nil => exact BoundedFormula.IsQF.top
  | cons j tail ih => exact (h j).inf ih

/-- Every existential formula true at a given tuple in the first structure is true
at the designated tuple in the second structure. -/
def ExistentialFactsIncluded {L : Language.{u,v}} {A : Type w} {B : Type z}
    [L.Structure A] [L.Structure B] {α : Type t} (a : α → A) (b : α → B) : Prop :=
  ∀ φ : L.Formula α, φ.IsExistential → φ.Realize a → φ.Realize b

/-- A finite quantifier-free fragment over arbitrary old names has a joint
assignment in B if all the existential facts about the designated tuple transfer. -/
theorem realizes_finite_named_fragment_of_existential_facts
    {L : Language.{u,v}} {A : Type w} {B : Type z} [L.Structure A] [L.Structure B] [Nonempty B]
    {α : Type t} {a : α → A} {b : α → B} (facts : ExistentialFactsIncluded (L := L) a b)
    (Γ : Finset (L.Formula (α ⊕ A))) (quantifierFree : ∀ φ ∈ Γ, φ.IsQF)
    (holds : ∀ φ ∈ Γ, φ.Realize (Sum.elim a id)) :
    ∃ names : A → B, ∀ φ ∈ Γ, φ.Realize (Sum.elim b names) := by
  classical
  let conj := Formula.iInf (fun φ : Γ => φ.val)
  have qfConj : conj.IsQF :=
    conjunction_isQF (fun φ : Γ => φ.val) (fun φ => quantifierFree φ.val φ.property)
  let privateNames := conj.freeVarFinset.toRight
  let relabel (i : conj.freeVarFinset) : α ⊕ privateNames :=
    match i with
    | ⟨Sum.inl j,_⟩ => Sum.inl j
    | ⟨Sum.inr x,hx⟩ => Sum.inr ⟨x, Finset.mem_toRight.mpr hx⟩
  let restricted : L.Formula (α ⊕ privateNames) := conj.restrictFreeVar relabel
  let existential := Formula.iExs privateNames restricted
  have qfRestricted : restricted.IsQF := isQF_restrictFreeVar qfConj relabel
  have form : existential.IsExistential := existential_formula_iExs_of_quantifier_free qfRestricted
  have hasA : existential.Realize a := by
    apply Formula.realize_iExs.mpr
    refine ⟨Subtype.val, ?_⟩
    have compares (i : conj.freeVarFinset) :
        Sum.elim a Subtype.val (relabel i) = Sum.elim a id i.val := by
      obtain ⟨i,hi⟩ := i
      cases i <;> rfl
    exact (BoundedFormula.realize_restrictFreeVar (φ := conj) (f := relabel) (xs := default)
      (Sum.elim a id) compares).mpr (Formula.realize_iInf.mpr (fun φ => holds φ.val φ.property))
  obtain ⟨witnesses, realized⟩ := Formula.realize_iExs.mp (facts existential form hasA)
  let names (x : A) : B := if h : x ∈ privateNames then witnesses ⟨x,h⟩ else Classical.choice ‹Nonempty B›
  have compares (i : conj.freeVarFinset) :
      Sum.elim b witnesses (relabel i) = Sum.elim b names i.val := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | inl j => rfl
    | inr x =>
      have used : x ∈ privateNames := Finset.mem_toRight.mpr hi
      change witnesses ⟨x,used⟩ = names x
      simp [names,used]
  have simultaneous : conj.Realize (Sum.elim b names) :=
    (BoundedFormula.realize_restrictFreeVar (φ := conj) (f := relabel) (xs := default)
      (Sum.elim b names) compares).mp realized
  exact ⟨names, fun φ belongs => Formula.realize_iInf.mp simultaneous ⟨φ,belongs⟩⟩

/-- Math Workspace anchor: h-be4de51b3663d005 (An elementary extension realizing the diagram).
If all existential facts at the source tuple transfer to the target tuple,
the named diagram embeds in an elementary extension of the target. The
extension here is the ultrapower indexed by finite fragments of the diagram. -/
theorem embedding_into_elementary_extension_of_existential_facts
    {L : Language.{u,v}} {A : Type w} {B : Type z}
    [L.Structure A] [L.Structure B] [Nonempty B] {α : Type t}
    {a : α → A} {b : α → B} (truths : ExistentialFactsIncluded (L := L) a b) :
    ∃ (N : Bundled.{max u v w z t} L.Structure)
      (e : A ↪[L] N) (j : B ↪ₑ[L] N), ∀ i, e (a i) = j (b i) := by
  classical
  let D := {φ : L.Formula (α ⊕ A) // φ.IsQF ∧ φ.Realize (Sum.elim a id)}
  let I := Finset D
  have realizations (Γ : I) : ∃ names : A → B, ∀ φ ∈ Γ, φ.val.Realize (Sum.elim b names) := by
    let raw := Γ.image Subtype.val
    have belongs (φ : L.Formula (α ⊕ A)) (h : φ ∈ raw) :
        φ.IsQF ∧ φ.Realize (Sum.elim a id) := by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
      exact f.property
    obtain ⟨names, realizes⟩ := realizes_finite_named_fragment_of_existential_facts truths raw
      (fun φ h => (belongs φ h).1) (fun φ h => (belongs φ h).2)
    exact ⟨names,fun φ inΓ => realizes φ.val (Finset.mem_image_of_mem Subtype.val inΓ)⟩
  choose names valid using realizations
  let U := Ultrafilter.of (atTop : Filter I)
  let P := (U : Filter I).Product (fun _ : I => B)
  have holdEventually (φ : L.Formula (α ⊕ A)) (qf : φ.IsQF)
      (truth : φ.Realize (Sum.elim a id)) :
      ∀ᶠ Γ : I in U, φ.Realize (Sum.elim b (names Γ)) := by
    let literal : D := ⟨φ,qf,truth⟩
    apply Ultrafilter.of_le (atTop : Filter I)
    filter_upwards [eventually_ge_atTop ({literal} : I)] with Γ included
    exact valid Γ literal (Finset.singleton_subset_iff.mp included)
  let imageOf (x : A) : P := ↑(fun Γ : I => names Γ x)
  let atomOf (x : A) : L.Term (α ⊕ A) := .var (Sum.inr x)
  let e : A ↪[L] P :=
    { toFun := imageOf
      inj' := by
        intro x y equal
        by_contra different
        let φ := ((atomOf x).equal (atomOf y)).not
        have qf : φ.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF.not
        have disagree : ∀ᶠ Γ : I in U, names Γ x ≠ names Γ y := by
          simpa [φ,atomOf] using holdEventually φ qf (by simpa [φ,atomOf] using different)
        have agree : ∀ᶠ Γ : I in U, names Γ x = names Γ y := Quotient.exact' equal
        have impossible : ∀ᶠ _Γ : I in U, False := by
          filter_upwards [agree, disagree] with Γ same different
          exact different same
        exact eventually_const.mp impossible
      map_fun' := by
        intro n f args
        let φ := (atomOf (funMap f args)).equal (Term.func f (fun i => atomOf (args i)))
        have qf : φ.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
        have agree : ∀ᶠ Γ : I in U,
            names Γ (funMap f args) = funMap f (names Γ ∘ args) := by
          simpa [φ,atomOf,Term.realize,Function.comp_def] using holdEventually φ qf (by
            simp [φ,atomOf,Term.realize])
        change imageOf (funMap f args) = funMap f (imageOf ∘ args)
        calc
          _ = (↑(fun Γ : I => funMap f (names Γ ∘ args)) : P) := Quotient.sound' agree
          _ = _ := (Ultraproduct.funMap_cast (M := fun _ : I => B) (u := U)
            f (fun i Γ => names Γ (args i))).symm
      map_rel' := by
        intro n r args
        let φ := Relations.formula (L := L) r (fun i => atomOf (args i))
        have qf : φ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
        have transfers : RelMap r (imageOf ∘ args) ↔
            ∀ᶠ Γ : I in U, RelMap r (names Γ ∘ args) :=
          relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ => B)) r (fun i Γ => names Γ (args i))
        by_cases truth : RelMap r args
        · exact iff_of_true (transfers.mpr (by
            simpa [φ,atomOf,Function.comp_def] using holdEventually φ qf (by simpa [φ,atomOf] using truth)))
            truth
        · refine iff_of_false (fun lifted => ?_) truth
          have absent : ∀ᶠ Γ : I in U, ¬ RelMap r (names Γ ∘ args) := by
            simpa [φ,atomOf,Function.comp_def] using holdEventually φ.not qf.not (by
              simpa [φ,atomOf] using truth)
          have impossible : ∀ᶠ _Γ : I in U, False := by
            filter_upwards [transfers.mp lifted, absent] with Γ there notThere
            exact notThere there
          exact eventually_const.mp impossible }
  let j := ultrapowerDiagonal (L := L) (M := B) U
  refine ⟨Bundled.of P, e, j, fun i => ?_⟩
  let φ := (atomOf (a i)).equal (.var (Sum.inl i))
  have qf : φ.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF
  have eventualEq : ∀ᶠ Γ : I in U, names Γ (a i) = b i := by
    simpa [φ,atomOf] using holdEventually φ qf (by simp [φ,atomOf])
  change imageOf (a i) = (↑(fun _ : I => b i) : P)
  exact Quotient.sound' eventualEq

end MathLibrary.ModelTheory
