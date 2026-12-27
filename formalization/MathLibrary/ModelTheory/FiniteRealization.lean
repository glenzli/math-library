import Mathlib.ModelTheory.Satisfiability

/-!
# Finitely realized unary types

An ultrapower of the original structure realizes a finitely realized family.
The finite-conjunction argument gives the converse for every elementary extension.
The language can contain a name for every point of the original structure.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Filter CategoryTheory
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u v w z

/-- A family of unary formulas is realized at a point when all its formulas hold there. -/
def RealizesUnaryFamily {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (p : Set (L.BoundedFormula Empty 1)) (x : M) : Prop :=
  ∀ φ ∈ p, φ.Realize default (fun _ => x)

/-- Finite realization tests all finite subfamilies, including the empty one. -/
def FinitelyRealizable {L : Language.{u, v}} (M : Type w) [L.Structure M]
    (p : Set (L.BoundedFormula Empty 1)) : Prop :=
  ∀ Γ : Finset p, ∃ x : M, ∀ φ ∈ Γ, φ.val.Realize default (fun _ => x)

/-- Math Workspace anchor: h-60efc5617171fc61 (The diagonal embedding).
Constant sequences define an elementary embedding into the ultrapower. -/
def ultrapowerDiagonal {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {ι : Type z} (U : Ultrafilter ι) :
    M ↪ₑ[L] ((U : Filter ι).Product (fun _ => M)) where
  toFun x := ((fun _ : ι => x) : (U : Filter ι).Product (fun _ => M))
  map_formula' _ φ xs :=
    (Ultraproduct.realize_formula_cast (M := fun _ : ι => M) (u := U) φ (fun j _ => xs j)).trans
      eventually_const

private theorem finite_from_extension {L : Language.{u, v}} {M : Type w} {N : Type z}
    [L.Structure M] [L.Structure N] {p : Set (L.BoundedFormula Empty 1)}
    (e : M ↪ₑ[L] N) {x : N} (realizes : RealizesUnaryFamily p x) :
    FinitelyRealizable M p := by
  intro Γ
  let conj := BoundedFormula.iInf (fun φ : Γ => φ.val.val)
  have all : conj.Realize default (fun _ => x) :=
    BoundedFormula.realize_iInf.mpr fun φ => realizes φ.val.val φ.val.property
  have existential : conj.ex.Realize (e ∘ (default : Empty → M))
      (e ∘ (default : Fin 0 → M)) := by
    rw [BoundedFormula.realize_ex, Unique.eq_default (e ∘ (default : Empty → M))]
    refine ⟨x, ?_⟩
    rwa [Fin.snoc_zero]
  obtain ⟨y, hy⟩ := BoundedFormula.realize_ex.mp
    ((e.map_boundedFormula conj.ex default default).mp existential)
  rw [Fin.snoc_zero] at hy
  exact ⟨y, fun φ belongs => BoundedFormula.realize_iInf.mp hy ⟨φ, belongs⟩⟩

/-- A unary type is finitely realized if and only if some elementary extension realizes it. -/
theorem finitelyRealizable_iff_exists_elementary_extension
    {L : Language.{u, v}} (M : Type w) [L.Structure M] [Nonempty M]
    (p : Set (L.BoundedFormula Empty 1)) :
    FinitelyRealizable M p ↔
      ∃ (N : Bundled (L.Structure : Type (max u v w) → Type (max u v w)))
        (_ : M ↪ₑ[L] N) (b : N), RealizesUnaryFamily p b := by
  classical
  constructor
  · intro finite
    let ι := Finset p
    let U := Ultrafilter.of (atTop : Filter ι)
    let N := (U : Filter ι).Product (fun _ => M)
    choose witnesses realizes using finite
    refine ⟨Bundled.of N, ultrapowerDiagonal U, (witnesses : N), ?_⟩
    intro φ hφ
    change φ.Realize default (fun _ => (witnesses : N))
    have los := Ultraproduct.boundedFormula_realize_cast (M := fun _ : ι => M) (u := U) φ
      default (fun _ => witnesses)
    rw [Unique.eq_default (fun i : Empty => (((default : Empty → ι → M) i) : N))] at los
    apply los.mpr
    refine (Ultrafilter.of_le (atTop : Filter ι)) ?_
    let formula : p := ⟨φ, hφ⟩
    filter_upwards [eventually_ge_atTop ({formula} : ι)] with Γ hΓ
    rw [Unique.eq_default (fun i : Empty => (default : Empty → ι → M) i Γ)]
    exact realizes Γ formula (Finset.singleton_subset_iff.mp hΓ)
  · rintro ⟨N, e, b, hb⟩
    exact finite_from_extension e hb

/-- Math Workspace anchor: h-955f58bbc2793cbe (Finite realization and extensions).
In the language naming the old domain, the original-language reduct is elementary
and sends each old point to the value of its designated name. -/
theorem finitelyRealizable_named_iff_exists
    {L : Language.{u, v}} (M : Type w) [L.Structure M] [Nonempty M]
    (p : Set (L[[M]].BoundedFormula Empty 1)) :
    FinitelyRealizable M p ↔
      ∃ (N : Bundled (L[[M]].Structure : Type (max u v w) → Type (max u v w)))
        (e : M ↪ₑ[L[[M]]] N) (b : N), RealizesUnaryFamily p b ∧
        (∀ a : M, e a = constantMap (L := L[[M]]) (M := N) (Sum.inr a)) ∧
        (letI : L.Structure N := (L.lhomWithConstants M).reduct N
         ∃ e₀ : M ↪ₑ[L] N, ∀ a, e₀ a = e a) := by
  constructor
  · intro finite
    obtain ⟨N, e, b, realizes⟩ :=
      (finitelyRealizable_iff_exists_elementary_extension M p).mp finite
    refine ⟨N, e, b, realizes, fun a => e.map_constants (Sum.inr a), ?_⟩
    let i := L.lhomWithConstants M
    letI : L.Structure N := i.reduct N
    letI : i.IsExpansionOn N := Language.LHom.isExpansionOn_reduct i N
    let e₀ : M ↪ₑ[L] N :=
      { toFun := e
        map_formula' := fun _ φ xs =>
          (i.realize_onFormula φ).symm.trans
            ((e.map_formula (i.onFormula φ) xs).trans (i.realize_onFormula φ)) }
    exact ⟨e₀, fun _ => rfl⟩
  · rintro ⟨N, e, b, realizes, _, _⟩
    exact finite_from_extension e realizes

/-- Finite satisfiability is forced by realization in any elementary extension after
interpreting the old names by the images of the old elements. -/
theorem finitelyRealizable_of_realization_along
    {L : Language.{u, v}} {M : Type w} {N : Type z} [L.Structure M] [L.Structure N]
    (e : M ↪ₑ[L] N) {p : Set (L[[M]].BoundedFormula Empty 1)} {b : N}
    (realizes :
      letI : (constantsOn M).Structure N := constantsOn.structure e
      RealizesUnaryFamily p b) : FinitelyRealizable M p := by
  letI : (constantsOn M).Structure N := constantsOn.structure e
  let e' : M ↪ₑ[L[[M]]] N :=
    { toFun := e
      map_formula' := fun _ φ xs => by
        let φ₀ := BoundedFormula.constantsVarsEquiv φ
        have transfers := e.map_boundedFormula φ₀ (Sum.elim id xs) default
        rw [Sum.comp_elim, Unique.eq_default (e ∘ default)] at transfers
        have namedN : φ₀.Realize (Sum.elim e (e ∘ xs)) default ↔ BoundedFormula.Realize φ (e ∘ xs) default :=
          BoundedFormula.realize_constantsVarsEquiv
        have namedM : φ₀.Realize (Sum.elim id xs) default ↔ BoundedFormula.Realize φ xs default :=
          BoundedFormula.realize_constantsVarsEquiv
        exact namedN.symm.trans (transfers.trans namedM) }
  exact finite_from_extension e' realizes

/-- Math Workspace anchor: h-6cb74ec2d887e6fd (Finite domain, realization).
In a finite domain, finite realization already gives a common witness. -/
theorem exists_realization_of_finite_domain
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Finite M]
    {p : Set (L.BoundedFormula Empty 1)} (finite : FinitelyRealizable M p) :
    ∃ b : M, RealizesUnaryFamily p b := by
  classical
  by_contra none
  have obstruction : ∀ x : M, ∃ φ : p, ¬ φ.val.Realize default (fun _ => x) := by
    intro x
    have fails : ¬ RealizesUnaryFamily p x := fun all => none ⟨x, all⟩
    unfold RealizesUnaryFamily at fails
    push Not at fails
    obtain ⟨φ, in_p, misses⟩ := fails
    exact ⟨⟨φ, in_p⟩, misses⟩
  choose exclude misses using obstruction
  letI : Fintype M := Fintype.ofFinite M
  obtain ⟨x, hx⟩ := finite (Finset.univ.image exclude)
  exact misses x (hx (exclude x) (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))

/-- Math Workspace anchor: h-6cb74ec2d887e6fd (Finite domain, extensions).
Every elementary embedding out of a finite structure is onto. -/
theorem elementaryEmbedding_surjective_of_finite
    {L : Language.{u, v}} {M : Type w} {N : Type z}
    [L.Structure M] [L.Structure N] [Finite M]
    (e : M ↪ₑ[L] N) : Function.Surjective e := by
  classical
  intro b
  by_contra outside
  let avoid (m : M) : L.BoundedFormula M 1 :=
    (BoundedFormula.equal (Term.var (Sum.inl m)) (Term.var (Sum.inr 0))).not
  let avoidAll := BoundedFormula.iInf avoid
  have all : avoidAll.Realize (e ∘ id) (fun _ => b) := by
    apply BoundedFormula.realize_iInf.mpr
    intro m
    simpa [avoid, BoundedFormula.realize_not, BoundedFormula.Realize] using
      (fun equal : e m = b => outside ⟨m, equal⟩)
  have ex : avoidAll.ex.Realize (e ∘ id) (e ∘ (default : Fin 0 → M)) := by
    rw [BoundedFormula.realize_ex]
    refine ⟨b, ?_⟩
    rwa [Fin.snoc_zero]
  obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.mp
    ((e.map_boundedFormula avoidAll.ex id default).mp ex)
  have avoids_self := BoundedFormula.realize_iInf.mp ha a
  simp [avoid, BoundedFormula.Realize, Fin.snoc_zero] at avoids_self

/-- Math Workspace anchor: h-db74085b260e9f61 (Cardinal bound from a finite fragment).
If a theory has no infinite model, already a finite subset enforces
a uniform finite upper bound on all nonempty models. -/
theorem exists_finite_fragment_with_card_bound
    {L : Language.{u, v}} (T : L.Theory)
    (no_infinite : ∀ N : Theory.ModelType.{u, v, max u v} T, ¬ Infinite N) :
    ∃ T₀ : Finset L.Sentence, (T₀ : L.Theory) ⊆ T ∧
      ∃ m : ℕ, 0 < m ∧ ∀ (N : Type w) [L.Structure N] [Nonempty N],
        N ⊨ (T₀ : L.Theory) → #N < (m : Cardinal.{w}) := by
  classical
  have no_model : ¬ (T ∪ L.infiniteTheory).IsSatisfiable := by
    rintro ⟨N⟩
    obtain ⟨modelT, modelInfinite⟩ := Theory.model_union_iff.mp N.is_model
    letI := modelT
    exact no_infinite (Theory.ModelType.of T N) ((L.model_infiniteTheory_iff).mp modelInfinite)
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable, Theory.IsFinitelySatisfiable] at no_model
  push Not at no_model
  obtain ⟨Γ, hΓ, Γ_unsat⟩ := no_model
  have has_index : ∀ φ : Γ, ∃ n : ℕ, φ.val ∈ T ∨ Sentence.cardGe L n = φ.val := by
    intro φ
    rcases hΓ φ.property with inT | inInfinite
    · exact ⟨0, Or.inl inT⟩
    · obtain ⟨n, hn⟩ := inInfinite
      exact ⟨n, Or.inr hn⟩
  choose index hindex using has_index
  let m := Finset.univ.sup index + 1
  refine ⟨Γ.filter (· ∈ T), fun φ hφ => (Finset.mem_filter.mp hφ).2,
    m, Nat.succ_pos _, ?_⟩
  intro N _ _ hN
  by_contra too_large
  have enough : (m : Cardinal.{w}) ≤ #N := le_of_not_gt too_large
  haveI : N ⊨ (Γ : L.Theory) := (Theory.model_iff (M := N) (T := (Γ : L.Theory))).mpr fun φ hφ => by
    rcases hindex ⟨φ, hφ⟩ with inT | eq_index
    · exact hN.realize_of_mem φ (Finset.mem_filter.mpr ⟨hφ, inT⟩)
    · change Sentence.cardGe L (index ⟨φ, hφ⟩) = φ at eq_index
      rw [← eq_index, Sentence.realize_cardGe]
      exact (Nat.cast_le.mpr
        ((Finset.le_sup (f := index) (Finset.mem_univ ⟨φ, hφ⟩)).trans (Nat.le_succ _))).trans
        enough
  exact Γ_unsat (Theory.Model.isSatisfiable N)

end MathLibrary.ModelTheory
