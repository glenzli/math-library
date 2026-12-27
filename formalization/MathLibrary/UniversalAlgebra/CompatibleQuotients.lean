import MathLibrary.UniversalAlgebra.MalcevPermutability

namespace MathLibrary.UniversalAlgebra

open FirstOrder

universe u v w z

variable {L : Language.{u,v}} {A : Type w} [L.Structure A]

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 languageQuotientStructure. -/
@[reducible] noncomputable def languageQuotientStructure (r : Setoid A) :
    L.Structure (Quotient r) where
  funMap f q := Quotient.mk r (Language.Structure.funMap f (fun i => (q i).out))
  RelMap _ _ := False

attribute [local instance] languageQuotientStructure

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 language_quotient_funMap_mk. -/
theorem language_quotient_funMap_mk {r : Setoid A} (hr : IsLanguageCongruence L r)
    {n : ℕ} (f : L.Functions n) (x : Fin n → A) :
    Language.Structure.funMap f (fun i => Quotient.mk r (x i)) =
      Quotient.mk r (Language.Structure.funMap f x) := by
  apply Quotient.sound
  exact hr.compatible _ _ ⟨f,rfl⟩ _ _ (fun i => Quotient.exact (Quotient.out_eq (Quotient.mk r (x i))))

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 languageQuotientProjection. -/
noncomputable def languageQuotientProjection (hL : L.IsAlgebraic) {r : Setoid A}
    (hr : IsLanguageCongruence L r) : A →[L] Quotient r where
  toFun := Quotient.mk r
  map_fun' := fun f x => (language_quotient_funMap_mk hr f x).symm
  map_rel' := fun r _ _ => (hL _).elim r

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 language_quotient_projection_surjective. -/
theorem language_quotient_projection_surjective (hL : L.IsAlgebraic) {r : Setoid A}
    (hr : IsLanguageCongruence L r) :
    Function.Surjective (languageQuotientProjection hL hr) :=
  Quotient.mk_surjective

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 quotient_coarsen_preserves. -/
theorem quotient_coarsen_preserves {r s : Setoid A} (hr : IsLanguageCongruence L r)
    (hs : IsLanguageCongruence L s) (hle : r ≤ s)
    {n : ℕ} (f : L.Functions n) (q : Fin n → Quotient r) :
    Setoid.map_of_le hle (Language.Structure.funMap f q) =
      Language.Structure.funMap f (fun i => Setoid.map_of_le hle (q i)) := by
  let x : Fin n → A := fun i => (q i).out
  have hq : q = fun i => Quotient.mk r (x i) := funext fun i => (Quotient.out_eq (q i)).symm
  rw [hq, language_quotient_funMap_mk hr]
  change Quotient.mk s (Language.Structure.funMap f x) =
    Language.Structure.funMap f (fun i => Quotient.mk s (x i))
  exact (language_quotient_funMap_mk hs f x).symm

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 quotientCoarseningHom. -/
noncomputable def quotientCoarseningHom {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) (hle : r ≤ s) :
    (Quotient r) →[L] (Quotient s) where
  toFun := Setoid.map_of_le hle
  map_fun' := quotient_coarsen_preserves hr hs hle
  map_rel' := fun _ _ h => h

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 algebraProductStructure. -/
@[reducible] def algebraProductStructure (A : Type w) (B : Type z) [L.Structure A] [L.Structure B] :
    L.Structure (A × B) where
  funMap f x := (Language.Structure.funMap f (fun i => (x i).1),
    Language.Structure.funMap f (fun i => (x i).2))
  RelMap r x := Language.Structure.RelMap r (fun i => (x i).1) ∧
    Language.Structure.RelMap r (fun i => (x i).2)

attribute [local instance] algebraProductStructure

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatibleQuotientSubstructure. -/
noncomputable def compatibleQuotientSubstructure {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) :
    L.Substructure (Quotient r × Quotient s) where
  carrier := {q | Setoid.map_of_le (show r ≤ r ⊔ s from le_sup_left) q.1 =
    Setoid.map_of_le (show s ≤ r ⊔ s from le_sup_right) q.2}
  fun_mem f x hx := by
    let hγ := language_congruence_sup hr hs
    change Setoid.map_of_le (show r ≤ r ⊔ s from le_sup_left)
      (Language.Structure.funMap f (fun i => (x i).1)) =
      Setoid.map_of_le (show s ≤ r ⊔ s from le_sup_right)
      (Language.Structure.funMap f (fun i => (x i).2))
    rw [quotient_coarsen_preserves hr hγ, quotient_coarsen_preserves hs hγ]
    congr 1
    exact funext hx

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatible_quotient_pair_iff. -/
theorem compatible_quotient_pair_iff {r s : Setoid A} (hr : IsLanguageCongruence L r)
    (hs : IsLanguageCongruence L s) (a b : A) :
    (Quotient.mk r a, Quotient.mk s b) ∈ compatibleQuotientSubstructure hr hs ↔ (r ⊔ s) a b := by
  change Quotient.mk (r ⊔ s) a = Quotient.mk (r ⊔ s) b ↔ _
  exact ⟨Quotient.exact,Quotient.sound⟩

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatibleQuotientMap. -/
noncomputable def compatibleQuotientMap {r s : Setoid A} (hr : IsLanguageCongruence L r)
    (hs : IsLanguageCongruence L s) :
    Quotient (r ⊓ s) → ↥(compatibleQuotientSubstructure hr hs) :=
  fun q => ⟨(Setoid.map_of_le (show r ⊓ s ≤ r from inf_le_left) q,
    Setoid.map_of_le (show r ⊓ s ≤ s from inf_le_right) q),
    by
      refine Quotient.inductionOn q ?_
      intro a
      exact (compatible_quotient_pair_iff hr hs a a).2 ((r ⊔ s).refl' a)⟩

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatible_quotient_nonempty. -/
theorem compatible_quotient_nonempty {r s : Setoid A} (hr : IsLanguageCongruence L r)
    (hs : IsLanguageCongruence L s) (hA : Nonempty A) :
    Nonempty (↥(compatibleQuotientSubstructure hr hs)) := by
  obtain ⟨a⟩ := hA
  exact ⟨compatibleQuotientMap hr hs (Quotient.mk (r ⊓ s) a)⟩

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatible_quotient_map_mk. -/
theorem compatible_quotient_map_mk {r s : Setoid A} (hr : IsLanguageCongruence L r)
    (hs : IsLanguageCongruence L s) (a : A) :
    (compatibleQuotientMap hr hs (Quotient.mk (r ⊓ s) a)).val =
      (Quotient.mk r a, Quotient.mk s a) := rfl

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatible_quotient_map_injective. -/
theorem compatible_quotient_map_injective {r s : Setoid A} (hr : IsLanguageCongruence L r)
    (hs : IsLanguageCongruence L s) : Function.Injective (compatibleQuotientMap hr hs) := by
  intro q q' h
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective q'
  have hpair := congrArg Subtype.val h
  rw [compatible_quotient_map_mk,compatible_quotient_map_mk] at hpair
  have ha : r a b := Quotient.exact (congrArg Prod.fst hpair)
  have hb : s a b := Quotient.exact (congrArg Prod.snd hpair)
  exact Quotient.sound ⟨ha,hb⟩

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatibleQuotientHom. -/
noncomputable def compatibleQuotientHom {r s : Setoid A} (hr : IsLanguageCongruence L r)
    (hs : IsLanguageCongruence L s) :
    Quotient (r ⊓ s) →[L] ↥(compatibleQuotientSubstructure hr hs) where
  toFun := compatibleQuotientMap hr hs
  map_fun' := by
    intro n f q
    apply Subtype.ext
    apply Prod.ext
    · exact quotient_coarsen_preserves (language_congruence_inf hr hs) hr inf_le_left f q
    · exact quotient_coarsen_preserves (language_congruence_inf hr hs) hs inf_le_right f q
  map_rel' := by intro n f q h; exact False.elim h

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatible_quotient_map_surjective_iff_permutes. -/
theorem compatible_quotient_map_surjective_iff_permutes {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) :
    Function.Surjective (compatibleQuotientMap hr hs) ↔ SetoidPermutes r s := by
  constructor
  · intro h
    apply (setoid_permutes_iff_comp_eq_sup r s).2
    funext a c
    exact propext ⟨setoid_comp_le_sup r s a c, fun hac => by
      let p : ↥(compatibleQuotientSubstructure hr hs) :=
        ⟨(Quotient.mk r a, Quotient.mk s c),(compatible_quotient_pair_iff hr hs a c).2 hac⟩
      obtain ⟨q,hq⟩ := h p
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
      have hpair := congrArg Subtype.val hq
      rw [compatible_quotient_map_mk] at hpair
      have hab : r b a := Quotient.exact (congrArg Prod.fst hpair)
      have hbc : s b c := Quotient.exact (congrArg Prod.snd hpair)
      exact ⟨b,r.symm' hab,hbc⟩⟩
  · intro h p
    have hcomp := (setoid_permutes_iff_comp_eq_sup r s).1 h
    obtain ⟨a,ha⟩ := Quotient.mk_surjective p.val.1
    obtain ⟨c,hc⟩ := Quotient.mk_surjective p.val.2
    have hpval : (Quotient.mk r a,Quotient.mk s c) = p.val := Prod.ext ha hc
    have hp : (Quotient.mk r a,Quotient.mk s c) ∈ compatibleQuotientSubstructure hr hs :=
      hpval.symm ▸ p.property
    have hac := (compatible_quotient_pair_iff hr hs a c).1 hp
    change (r ⊔ s).r a c at hac
    rw [← hcomp] at hac
    obtain ⟨b,hab,hbc⟩ := hac
    refine ⟨Quotient.mk (r ⊓ s) b,?_⟩
    apply Subtype.ext
    rw [compatible_quotient_map_mk,← hpval]
    exact Prod.ext (Quotient.sound (r.symm' hab)) (Quotient.sound hbc)

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatible_quotient_map_bijective_iff_permutes. -/
theorem compatible_quotient_map_bijective_iff_permutes {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) :
    Function.Bijective (compatibleQuotientMap hr hs) ↔ SetoidPermutes r s :=
  ⟨fun h => (compatible_quotient_map_surjective_iff_permutes hr hs).1 h.2,
    fun h => ⟨compatible_quotient_map_injective hr hs,
      (compatible_quotient_map_surjective_iff_permutes hr hs).2 h⟩⟩

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatibleQuotientEquiv. -/
noncomputable def compatibleQuotientEquiv {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) (h : SetoidPermutes r s) :
    Quotient (r ⊓ s) ≃[L] ↥(compatibleQuotientSubstructure hr hs) where
  toEquiv := Equiv.ofBijective (compatibleQuotientMap hr hs)
    ((compatible_quotient_map_bijective_iff_permutes hr hs).2 h)
  map_fun' := (compatibleQuotientHom hr hs).map_fun'
  map_rel' := by intro n f q; change (False ∧ False) ↔ False; simp

/-- Math Workspace anchor: h-eaccc62f80d3dcc0 compatible_quotient_isomorphism_iff_permutes. -/
theorem compatible_quotient_isomorphism_iff_permutes {r s : Setoid A}
    (hr : IsLanguageCongruence L r) (hs : IsLanguageCongruence L s) :
    (∃ e : Quotient (r ⊓ s) ≃[L] ↥(compatibleQuotientSubstructure hr hs),
      ∀ q, e q = compatibleQuotientMap hr hs q) ↔ SetoidPermutes r s := by
  constructor
  · rintro ⟨e,he⟩
    apply (compatible_quotient_map_bijective_iff_permutes hr hs).1
    have heq : (fun q => e q) = compatibleQuotientMap hr hs := funext he
    rw [← heq]
    exact e.toEquiv.bijective
  · intro h
    exact ⟨compatibleQuotientEquiv hr hs h,fun _ => rfl⟩

end MathLibrary.UniversalAlgebra
