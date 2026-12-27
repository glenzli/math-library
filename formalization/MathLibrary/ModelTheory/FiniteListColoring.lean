import MathLibrary.ModelTheory.ColoringTheory

/-!
# Graph coloring with finite vertex-specific palettes

Finite lists can be expressed as finite disjunctions of equalities with color
names. If the center of a star can choose any natural color, its fixed-color leaves
supply every finite approximation and rule out a global coloring.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u w z

private abbrev ListLanguage (V : Type u) (C : Type w) := constantsOn (V ⊕ C)

private inductive ListConstraint {V : Type u} (C : Type w) (E : V → V → Prop)
  | distinctColors (c d : C) (different : c ≠ d)
  | allowedAt (v : V)
  | separates (v w : V) (edge : E v w)

private def listName {V : Type u} {C : Type w} (x : V ⊕ C) :
    (ListLanguage V C).Term Empty :=
  Constants.term (L := ListLanguage V C) x

private noncomputable def listSentence {V : Type u} {C : Type w} {E : V → V → Prop}
    (palette : V → Finset C) : ListConstraint C E → (ListLanguage V C).Sentence
  | .distinctColors c d _ => ((listName (Sum.inr c)).equal (listName (Sum.inr d))).not
  | .allowedAt v => Formula.iSup (fun c : palette v =>
      (listName (Sum.inl v)).equal (listName (Sum.inr c.val)))
  | .separates v w _ => ((listName (Sum.inl v)).equal (listName (Sum.inl w))).not

private def listSupport {V : Type u} {C : Type w} {E : V → V → Prop}
    [DecidableEq V] : ListConstraint C E → Finset V
  | .distinctColors _ _ _ => ∅
  | .allowedAt v => {v}
  | .separates v w _ => {v,w}

private def listValue {V : Type u} {C : Type w} {N : Type z}
    [(ListLanguage V C).Structure N] (x : V ⊕ C) : N :=
  constantMap (L := ListLanguage V C) x

private theorem realize_listSentence {V : Type u} {C : Type w} {E : V → V → Prop}
    {N : Type z} [(ListLanguage V C).Structure N] (palette : V → Finset C)
    (q : ListConstraint C E) :
    N ⊨ listSentence palette q ↔
      match q with
      | .distinctColors c d _ =>
          (listValue (V := V) (Sum.inr c) : N) ≠ listValue (V := V) (Sum.inr d)
      | .allowedAt v =>
          ∃ c : palette v, (listValue (C := C) (Sum.inl v) : N) = listValue (V := V) (Sum.inr c.val)
      | .separates v w _ =>
          (listValue (C := C) (Sum.inl v) : N) ≠ listValue (C := C) (Sum.inl w) := by
  cases q <;> simp only [listSentence, Sentence.Realize, Formula.realize_iSup, Formula.realize_not,
    Formula.realize_equal, listName, Term.realize_constants, listValue]

/-- Math Workspace anchor: h-3eee5687cd280580 (Compactness for finite lists).
Finite local list colorings give a global list coloring. The first-order theory
names the vertex values and every ambient color, distinguishes the color names,
and requires each vertex to equal one of the names in its list. -/
theorem finite_list_coloring_of_all_finite_induced {V : Type u} {C : Type w} [Nonempty C]
    (E : V → V → Prop) (palette : V → Finset C)
    (locallyColorable : ∀ F : Finset V, ∃ χ : F → C,
      (∀ v : F, χ v ∈ palette v.val) ∧ ProperVertexColoring (fun v w : F => E v.val w.val) χ) :
    ∃ χ : V → C, (∀ v : V, χ v ∈ palette v) ∧ ProperVertexColoring E χ := by
  classical
  let T : (ListLanguage V C).Theory := Set.range (listSentence palette (E := E))
  have finite : T.IsFinitelySatisfiable := by
    intro Γ included
    have originals (q : Γ) : ∃ s : ListConstraint C E, listSentence palette s = q.val :=
      included q.property
    choose constraints equality using originals
    let F := Finset.univ.biUnion (fun q : Γ => listSupport (constraints q))
    obtain ⟨colors, admissible, proper⟩ := locallyColorable F
    let names (v : V) := if h : v ∈ F then colors ⟨v,h⟩ else Classical.choice ‹Nonempty C›
    letI := constantsOn.structure (Sum.elim names id)
    haveI : C ⊨ (Γ : (ListLanguage V C).Theory) := by
      constructor
      intro φ belongs
      let q : Γ := ⟨φ,belongs⟩
      have namesSentence : listSentence palette (constraints q) = φ := equality q
      rw [← namesSentence, realize_listSentence]
      have supported (v : V) (hv : v ∈ listSupport (constraints q)) : v ∈ F :=
        Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hv⟩
      cases h : constraints q with
      | distinctColors c d ne =>
        exact ne
      | allowedAt v =>
        have hv := supported v (by simp [h, listSupport])
        let vF : F := ⟨v,hv⟩
        refine ⟨⟨colors vF, admissible vF⟩, ?_⟩
        change names v = colors vF
        simp [names,hv,vF]
      | separates v w edge =>
        have hv := supported v (by simp [h, listSupport])
        have hw := supported w (by simp [h, listSupport])
        change names v ≠ names w
        simpa only [names, dif_pos hv, dif_pos hw] using
          proper (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) edge
    exact Theory.Model.isSatisfiable (M := C) (T := (Γ : (ListLanguage V C).Theory))
  obtain ⟨N⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr finite
  have model (q : ListConstraint C E) : N ⊨ listSentence palette q :=
    N.is_model.realize_of_mem _ ⟨q,rfl⟩
  have each (v : V) : ∃! c : palette v,
      (listValue (C := C) (Sum.inl v) : N) = listValue (V := V) (Sum.inr c.val) := by
    obtain ⟨c, hc⟩ := (realize_listSentence palette (.allowedAt v)).mp (model (.allowedAt v))
    refine ⟨c, hc, fun d hd => ?_⟩
    apply Subtype.ext
    by_contra different
    let q : ListConstraint C E := .distinctColors d.val c.val different
    exact ((realize_listSentence palette q).mp (model q)) (hd.symm.trans hc)
  choose χ has using fun v => (each v).exists
  refine ⟨fun v => (χ v).val, fun v => (χ v).property, fun {v w} edge equal => ?_⟩
  have separates := (realize_listSentence palette (.separates v w edge)).mp (model (.separates v w edge))
  have coincide : (listValue (V := V) (Sum.inr (χ v).val) : N) =
      listValue (V := V) (Sum.inr (χ w).val) := congrArg (fun c : C => listValue (V := V) (Sum.inr c)) equal
  exact separates ((has v).trans (coincide.trans (has w).symm))

private def starEdge : Option ℕ → Option ℕ → Prop
  | none, some _ => True
  | some _, none => True
  | _, _ => False

private def starPalette : Option ℕ → Set ℕ
  | none => Set.univ
  | some n => {n}

/-- Math Workspace anchor: h-3eee5687cd280580 (The infinite-list counterexample).
Infinite lists can satisfy all finite tests without a global solution. -/
theorem countable_star_infinite_list_obstruction :
    (∀ F : Finset (Option ℕ), ∃ χ : F → ℕ,
      (∀ v : F, χ v ∈ starPalette v.val) ∧
        ProperVertexColoring (fun v w : F => starEdge v.val w.val) χ) ∧
      ¬ ∃ χ : Option ℕ → ℕ, (∀ v, χ v ∈ starPalette v) ∧ ProperVertexColoring starEdge χ := by
  constructor
  · intro F
    obtain ⟨unused, fresh⟩ := (F.image (fun a => a.getD 0)).exists_notMem
    let color : Option ℕ → ℕ := fun x => x.getD unused
    refine ⟨fun v => color v.val, fun v => ?_, fun {v w} edge => ?_⟩
    · cases hv : v.val <;> simp [hv, color, starPalette]
    · cases hv : v.val with
      | none =>
        cases hw : w.val with
        | none => simp [hv,hw,starEdge] at edge
        | some n =>
          have nUsed : n ∈ F.image (fun a => a.getD 0) := by
            simpa [hw] using Finset.mem_image_of_mem (fun a => a.getD 0) w.property
          exact fun equal => fresh ((show unused = n by simpa [color,hv,hw] using equal).symm ▸ nUsed)
      | some n =>
        cases hw : w.val with
        | none =>
          have nUsed : n ∈ F.image (fun a => a.getD 0) := by
            simpa [hv] using Finset.mem_image_of_mem (fun a => a.getD 0) v.property
          exact fun equal => fresh ((show n = unused by simpa [color,hv,hw] using equal) ▸ nUsed)
        | some j => simp [hv,hw,starEdge] at edge
  · rintro ⟨χ,membership,proper⟩
    let c := χ none
    have forced : χ (some c) = c := membership (some c)
    exact proper (v := none) (w := some c) trivial forced.symm

end MathLibrary.ModelTheory
