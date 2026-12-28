import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Comparison of Ext algorithms and genuine extension classes

Work in an arbitrary abelian category with the indicated Ext universe. In
particular, the assertions apply to left modules over arbitrary unital rings.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Category
open CochainComplex HomComplex

namespace MathLibrary.HomologicalAlgebra.ExtensionClassification

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The comparison through the very same Ext group, not through an isomorphic
group chosen independently of its resolution representatives. -/
noncomputable def resolutionComparison {A B : C} (P : ProjectiveResolution A)
    (I : InjectiveResolution B) (n : ℕ) :
    CohomologyClass P.cochainComplex ((singleFunctor C 0).obj B) n ≃+
    CohomologyClass ((singleFunctor C 0).obj A) I.cochainComplex n :=
  P.extAddEquivCohomologyClass.symm.trans I.extAddEquivCohomologyClass

/-- The comparison carries the genuine Ext representative on one side to
the same Ext class on the other. -/
theorem resolutionComparison_ext {A B : C} (P : ProjectiveResolution A)
    (I : InjectiveResolution B) (n : ℕ) (x : Ext A B n) :
    resolutionComparison P I n (P.extAddEquivCohomologyClass x) =
      I.extAddEquivCohomologyClass x := by
  simp [resolutionComparison]

/-- Pointwise naturality on arbitrary cycle representatives for a map of
first variables and any actual projective-resolution lift. In the injective
algorithm the same operation is simply precomposition. -/
theorem comparison_first_variable {A A' B : C} (P : ProjectiveResolution A)
    (P' : ProjectiveResolution A') (I : InjectiveResolution B)
    {a : A' ⟶ A} (lift : ProjectiveResolution.Hom P' P a) {n : ℕ}
    (f : P.complex.X n ⟶ B) (g : A ⟶ I.cocomplex.X n)
    (hf : P.complex.d (n+1) n ≫ f = 0)
    (hg : g ≫ I.cocomplex.d n (n+1) = 0)
    (ident : P.extMk f (n+1) rfl hf = I.extMk g (n+1) rfl hg) :
    resolutionComparison P' I n
      (P'.extAddEquivCohomologyClass
        (P'.extMk (lift.hom.f n ≫ f) (n+1) rfl
          (by simp [← lift.hom.comm_assoc,hf]))) =
    I.extAddEquivCohomologyClass
      (I.extMk (a ≫ g) (n+1) rfl (by simp [hg])) := by
  rw [resolutionComparison_ext,
    ← P.mk₀_comp_extMk f (n+1) rfl hf lift,ident,
    I.mk₀_comp_extMk g (n+1) rfl hg a]

/-- Pointwise naturality on arbitrary cycle representatives for a map of
second variables and any actual injective-resolution lift. In the projective
algorithm the same operation is simply postcomposition. -/
theorem comparison_second_variable {A B B' : C} (P : ProjectiveResolution A)
    (I : InjectiveResolution B) (I' : InjectiveResolution B')
    {b : B ⟶ B'} (lift : InjectiveResolution.Hom I I' b) {n : ℕ}
    (f : P.complex.X n ⟶ B) (g : A ⟶ I.cocomplex.X n)
    (hf : P.complex.d (n+1) n ≫ f = 0)
    (hg : g ≫ I.cocomplex.d n (n+1) = 0)
    (ident : P.extMk f (n+1) rfl hf = I.extMk g (n+1) rfl hg) :
    resolutionComparison P I' n
      (P.extAddEquivCohomologyClass
        (P.extMk (f ≫ b) (n+1) rfl (by simp [reassoc_of% hf]))) =
    I'.extAddEquivCohomologyClass
      (I'.extMk (g ≫ lift.hom.f n) (n+1) rfl
        (by simp [reassoc_of% hg])) := by
  rw [resolutionComparison_ext,
    ← P.extMk_comp_mk₀ f (n+1) rfl hf b,ident,
    InjectiveResolution.extMk_comp_mk₀ g (n+1) rfl hg lift]

/-- Both algorithms have actual cycle representatives for every class. Thus
the two pointwise naturality statements apply to *all* cohomology classes,
not only an assumed subclass with convenient representatives. -/
theorem comparison_representatives {A B : C} (P : ProjectiveResolution A)
    (I : InjectiveResolution B) (n : ℕ)
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj B) n) :
    ∃ (f : P.complex.X n ⟶ B) (g : A ⟶ I.cocomplex.X n)
      (hf : P.complex.d (n+1) n ≫ f = 0) (hg : g ≫ I.cocomplex.d n (n+1) = 0),
      P.extAddEquivCohomologyClass (P.extMk f (n+1) rfl hf) = x ∧
      I.extAddEquivCohomologyClass (I.extMk g (n+1) rfl hg) =
        resolutionComparison P I n x ∧
      P.extMk f (n+1) rfl hf = I.extMk g (n+1) rfl hg := by
  let z := P.extAddEquivCohomologyClass.symm x
  obtain ⟨f,hf,hf'⟩ := P.extMk_surjective z (n+1) rfl
  obtain ⟨g,hg,hg'⟩ := I.extMk_surjective z (n+1) rfl
  refine ⟨f,g,hf,hg,?_,?_,hf'.trans hg'.symm⟩
  · rw [hf']; exact P.extAddEquivCohomologyClass.apply_symm_apply x
  · rw [hg']; rfl

/-- The equivalences respect the same *actual derived* connecting arrow.
The explicit total-bicomplex proof of this fact is not needed for the
comparison through Mathlib's derived-category Ext. -/
theorem comparison_connecting {A : C} (P : ProjectiveResolution A)
    (S : ShortComplex C) (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) (n : ℕ)
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj S.X₃) n) :
    resolutionComparison P I₁ (n+1)
      (P.extAddEquivCohomologyClass
        ((P.extAddEquivCohomologyClass.symm x).comp hS.extClass rfl)) =
    I₁.extAddEquivCohomologyClass
      ((I₃.extAddEquivCohomologyClass.symm (resolutionComparison P I₃ n x)).comp hS.extClass rfl) := by
  rw [resolutionComparison_ext]
  congr 1
  rw [resolutionComparison, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

-- Existence of the actual comparison maps in the precise Hom structures
-- used by comparison_first_variable and comparison_second_variable.
noncomputable example {A A' : C} (P : ProjectiveResolution A)
    (P' : ProjectiveResolution A') (a : A' ⟶ A) :
    ProjectiveResolution.Hom P' P a :=
  ⟨ProjectiveResolution.lift a P' P,
    by simpa using ProjectiveResolution.lift_commutes_zero a P' P⟩

noncomputable example {B B' : C} (I : InjectiveResolution B)
    (I' : InjectiveResolution B') (b : B ⟶ B') :
    InjectiveResolution.Hom I I' b :=
  ⟨InjectiveResolution.desc b I' I,
    by simpa using InjectiveResolution.desc_commutes_zero b I' I⟩

/-- An extension with its two endpoints fixed literally. -/
structure Extension (B A : C) where
  E : C
  i : B ⟶ E
  p : E ⟶ A
  zero : i ≫ p = 0
  exact : (ShortComplex.mk i p zero).ShortExact

namespace Extension

variable {A B D A' B' : C}

abbrev row (S : Extension B A) : ShortComplex C := ShortComplex.mk S.i S.p S.zero

instance (S : Extension B A) : Mono S.i := S.exact.mono_f
instance (S : Extension B A) : Epi S.p := S.exact.epi_g

/-- The actual Mathlib derived-category extension class. -/
noncomputable abbrev classOf (S : Extension B A) : Ext A B 1 := S.exact.extClass

/-- A true map of extensions with specified end maps. -/
structure Map (S : Extension B A) (T : Extension B' A') (b : B ⟶ B') (a : A ⟶ A') where
  middle : S.E ⟶ T.E
  left : S.i ≫ middle = b ≫ T.i
  right : middle ≫ T.p = S.p ≫ a

def Map.toRowMap {S : Extension B A} {T : Extension B' A'} {b : B ⟶ B'} {a : A ⟶ A'}
    (f : Map S T b a) : S.row ⟶ T.row :=
  ShortComplex.homMk b f.middle a f.left.symm f.right

/-- The genuine naturality equation for arbitrary endpoint maps. -/
theorem Map.class_naturality {S : Extension B A} {T : Extension B' A'}
    {b : B ⟶ B'} {a : A ⟶ A'} (f : Map S T b a) :
    S.classOf.comp (Ext.mk₀ b) (add_zero 1) =
      (Ext.mk₀ a).comp T.classOf (zero_add 1) :=
  S.exact.extClass_naturality T.exact f.toRowMap

/-- Endpoint-identity maps are isomorphisms by the actual short five lemma. -/
theorem Map.middle_isIso {S T : Extension B A}
    (f : Map S T (𝟙 B) (𝟙 A)) : IsIso f.middle := by
  let F := f.toRowMap
  have h₁ : IsIso F.τ₁ := by change IsIso (𝟙 B); infer_instance
  have h₃ : IsIso F.τ₃ := by change IsIso (𝟙 A); infer_instance
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' F S.exact T.exact h₁ h₃

/-- Pushout of the original inclusion along the chosen coefficient map, with
the actual universal square and fixed quotient endpoint. -/
noncomputable def push (S : Extension B A) (b : B ⟶ D) : Extension D A := by
  let q : pushout S.i b ⟶ A := pushout.desc S.p 0 (by simp [S.zero])
  have hz : pushout.inr S.i b ≫ q = 0 := by exact pushout.inr_desc _ _ _
  let T := ShortComplex.mk (pushout.inr S.i b) q hz
  have isco : IsColimit (CokernelCofork.ofπ T.g T.zero) := by
    refine Cofork.IsColimit.mk _ (fun s =>
      S.exact.exact.desc (pushout.inl S.i b ≫ s.π) ?_) ?_ ?_
    · change S.i ≫ pushout.inl S.i b ≫ s.π = 0
      rw [← assoc, pushout.condition, assoc]
      change b ≫ T.f ≫ s.π = 0
      rw [show T.f ≫ s.π = 0 from by simpa using Cofork.condition s]
      simp
    · intro s
      apply pushout.hom_ext
      · change pushout.inl S.i b ≫ q ≫ _ = _
        rw [← assoc]
        simp only [q, pushout.inl_desc]
        exact S.exact.exact.g_desc _ _
      · change pushout.inr S.i b ≫ q ≫ _ = _
        rw [← assoc, hz, zero_comp]
        exact (show T.f ≫ s.π = 0 from by simpa using Cofork.condition s).symm
    · intro s m hm
      apply (cancel_epi S.p).mp
      rw [S.exact.exact.g_desc]
      have hh := congrArg (fun f => pushout.inl S.i b ≫ f) hm
      change pushout.inl S.i b ≫ (q ≫ m) = _ at hh
      rw [← assoc, show pushout.inl S.i b ≫ q = S.p from pushout.inl_desc _ _ _] at hh
      exact hh
  have h := (T.exact_and_epi_g_iff_g_is_cokernel).mpr ⟨isco⟩
  exact ⟨_,T.f,T.g,T.zero,ShortComplex.ShortExact.mk' h.1
    (by change Mono (pushout.inr S.i b); infer_instance) h.2⟩

noncomputable def pushMap (S : Extension B A) (b : B ⟶ D) :
    Map S (S.push b) b (𝟙 A) where
  middle := pushout.inl S.i b
  left := pushout.condition
  right := by change pushout.inl S.i b ≫ pushout.desc S.p 0 _ = _; rw [pushout.inl_desc, comp_id]

theorem push_class (S : Extension B A) (b : B ⟶ D) :
    (S.push b).classOf = S.classOf.comp (Ext.mk₀ b) (add_zero 1) := by
  simpa using (S.pushMap b).class_naturality.symm

/-- Pullback of the original quotient along a map on the first Ext variable. -/
noncomputable def pull (S : Extension B A) (a : A' ⟶ A) : Extension B A' := by
  let j : B ⟶ pullback S.p a := pullback.lift S.i 0 (by simp [S.zero])
  have hz : j ≫ pullback.snd S.p a = 0 := by exact pullback.lift_snd _ _ _
  let T := ShortComplex.mk j (pullback.snd S.p a) hz
  have isk : IsLimit (KernelFork.ofι T.f T.zero) := by
    refine Fork.IsLimit.mk _ (fun s =>
      S.exact.exact.lift (s.ι ≫ pullback.fst S.p a) ?_) ?_ ?_
    · change (s.ι ≫ pullback.fst S.p a) ≫ S.p = 0
      rw [assoc, pullback.condition, ← assoc]
      change (s.ι ≫ T.g) ≫ a = 0
      rw [show s.ι ≫ T.g = 0 from by simpa using Fork.condition s, zero_comp]
    · intro s
      apply pullback.hom_ext
      · change (_ ≫ j) ≫ pullback.fst S.p a = _
        simp only [assoc, j, pullback.lift_fst]
        exact S.exact.exact.lift_f _ _
      · change (_ ≫ j) ≫ pullback.snd S.p a = _
        simp only [assoc, hz, comp_zero]
        exact (show s.ι ≫ T.g = 0 from by simpa using Fork.condition s).symm
    · intro s m hm
      apply (cancel_mono S.i).mp
      rw [S.exact.exact.lift_f]
      have hh := congrArg (fun f => f ≫ pullback.fst S.p a) hm
      change (m ≫ j) ≫ pullback.fst S.p a = _ at hh
      calc
        m ≫ S.i = m ≫ (j ≫ pullback.fst S.p a) := by
          congr 1
          exact (pullback.lift_fst _ _ _).symm
        _ = (m ≫ j) ≫ pullback.fst S.p a := (assoc _ _ _).symm
        _ = _ := hh
  have h := (T.exact_and_mono_f_iff_f_is_kernel).mpr ⟨isk⟩
  exact ⟨_,T.f,T.g,T.zero,ShortComplex.ShortExact.mk' h.1 h.2
    (by change Epi (pullback.snd S.p a); infer_instance)⟩

noncomputable def pullMap (S : Extension B A) (a : A' ⟶ A) :
    Map (S.pull a) S (𝟙 B) a where
  middle := pullback.fst S.p a
  left := by change pullback.lift S.i 0 _ ≫ pullback.fst S.p a = _; rw [pullback.lift_fst, id_comp]
  right := pullback.condition

theorem pull_class (S : Extension B A) (a : A' ⟶ A) :
    (S.pull a).classOf = (Ext.mk₀ a).comp S.classOf (zero_add 1) := by
  simpa using (S.pullMap a).class_naturality

/-- A specified projective epimorphism supplies a genuine kernel extension. -/
noncomputable abbrev presentation {P : C} (p : P ⟶ A) [Epi p] :
    Extension (kernel p) A :=
  ⟨P,kernel.ι p,p,kernel.condition p,
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p))
      inferInstance inferInstance⟩

/-- Lift a prescribed projective presentation through an arbitrary extension. -/
noncomputable def presentationMap {P : C} (p : P ⟶ A) [Epi p] [Projective P]
    (S : Extension B A) :
    Σ h : kernel p ⟶ B, Map (presentation p) S h (𝟙 A) := by
  let l := Projective.factorThru p S.p
  have hl : l ≫ S.p = p := Projective.factorThru_comp p S.p
  have hz : (kernel.ι p ≫ l) ≫ S.p = 0 := by simp [assoc, hl]
  let h := S.exact.exact.lift (kernel.ι p ≫ l) hz
  exact ⟨h,⟨l,(S.exact.exact.lift_f _ _).symm,by simpa using hl⟩⟩

/-- The naturality computation for an arbitrary actual lift, not just a
selected lift. -/
theorem coordinate_class {P : C} (p : P ⟶ A) [Epi p]
    (S : Extension B A) {h : kernel p ⟶ B}
    (f : Map (presentation p) S h (𝟙 A)) :
    S.classOf = (presentation p).classOf.comp (Ext.mk₀ h) (add_zero 1) := by
  simpa using f.class_naturality.symm

/-- From a presentation lift, the actual universal pushout maps to the
original extension by an isomorphism fixing both endpoints. -/
noncomputable def pushComparison {P : C} (p : P ⟶ A) [Epi p]
    (S : Extension B A) {h : kernel p ⟶ B}
    (f : Map (presentation p) S h (𝟙 A)) :
    Map ((presentation p).push h) S (𝟙 B) (𝟙 A) where
  middle := pushout.desc f.middle S.i f.left
  left := by
    change pushout.inr (kernel.ι p) h ≫ pushout.desc f.middle S.i _ = _
    rw [pushout.inr_desc, id_comp]
  right := by
    have hr : f.middle ≫ S.p = p := by simpa using f.right
    change pushout.desc f.middle S.i _ ≫ S.p =
      pushout.desc p 0 _ ≫ 𝟙 A
    apply pushout.hom_ext
    · simp only [presentation, ← assoc, pushout.inl_desc, comp_id, hr]
    · simp only [presentation, ← assoc, pushout.inr_desc, comp_id, S.zero]

/-- Reverse a map that fixes the endpoints by the actual middle inverse. -/
noncomputable def Map.reverse {S T : Extension B A} (f : Map S T (𝟙 B) (𝟙 A)) :
    Map T S (𝟙 B) (𝟙 A) := by
  have := f.middle_isIso
  refine ⟨inv f.middle, ?_, ?_⟩
  · apply (cancel_mono f.middle).mp
    simpa [assoc] using f.left.symm
  · apply (cancel_epi f.middle).mp
    simpa [← assoc] using f.right.symm

/-- Composition of endpoint-identity maps. -/
def Map.trans {S T U : Extension B A} (f : Map S T (𝟙 B) (𝟙 A))
    (g : Map T U (𝟙 B) (𝟙 A)) : Map S U (𝟙 B) (𝟙 A) where
  middle := f.middle ≫ g.middle
  left := by rw [← assoc, f.left, assoc, g.left, id_comp]
  right := by rw [assoc, g.right, ← assoc, f.right, comp_id]

/-- Every actual Ext¹ class is the pushout of a projective presentation. -/
theorem class_surjective_of_presentation {P : C} (p : P ⟶ A) [Epi p] [Projective P] :
    Function.Surjective (classOf : Extension B A → Ext A B 1) := by
  intro x
  have hz : (Ext.mk₀ p).comp x (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨h,hh⟩ := Ext.contravariant_sequence_exact₃ (presentation p).exact B x hz
    (n₀ := 0) (by omega)
  obtain ⟨b,rfl⟩ := (Ext.mk₀_bijective (kernel p) B).2 h
  exact ⟨(presentation p).push b, by simpa [push_class] using hh⟩

/-- Two presentation coordinates yield the same Ext class if and only if
their difference is the restriction of an actual map on the projective term. -/
theorem coordinate_eq_iff {P : C} (p : P ⟶ A) [Epi p] (h k : kernel p ⟶ B) :
    (presentation p).classOf.comp (Ext.mk₀ h) (add_zero 1) =
    (presentation p).classOf.comp (Ext.mk₀ k) (add_zero 1) ↔
    ∃ t : P ⟶ B, kernel.ι p ≫ t = h - k := by
  constructor
  · intro he
    have hz : (presentation p).classOf.comp (Ext.mk₀ (h-k)) (add_zero 1) = 0 := by
      rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg, he, add_neg_cancel]
    obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₁ (presentation p).exact B
      (Ext.mk₀ (h-k)) (n₁ := 1) (by omega) hz
    obtain ⟨t,rfl⟩ := (Ext.mk₀_bijective P B).2 x
    refine ⟨t,(Ext.mk₀_bijective (kernel p) B).1 ?_⟩
    simpa [presentation, Ext.mk₀_comp_mk₀] using hx
  · rintro ⟨t,ht⟩
    have hz : (presentation p).classOf.comp (Ext.mk₀ (h-k)) (add_zero 1) = 0 := by
      rw [← ht, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (by omega)]
      have H : (presentation p).classOf.comp (Ext.mk₀ (kernel.ι p)) (add_zero 1) = 0 :=
        (presentation p).exact.extClass_comp
      rw [H, Ext.zero_comp]
    rw [sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg,
      ← sub_eq_add_neg, sub_eq_zero] at hz
    exact hz

/-- Actual map between the two extensions from equal Ext classes.  The
correction is made on the projective lift using the restriction formula. -/
noncomputable def mapOfClassEq {P : C} (p : P ⟶ A) [Epi p] [Projective P]
    (S T : Extension B A) (eq : S.classOf = T.classOf) :
    Map S T (𝟙 B) (𝟙 A) := by
  let ⟨h,F⟩ := presentationMap p S
  let ⟨k,G⟩ := presentationMap p T
  have he : (presentation p).classOf.comp (Ext.mk₀ h) (add_zero 1) =
      (presentation p).classOf.comp (Ext.mk₀ k) (add_zero 1) :=
    (coordinate_class p S F).symm.trans (eq.trans (coordinate_class p T G))
  let t := ((coordinate_eq_iff p h k).mp he).choose
  have ht := ((coordinate_eq_iff p h k).mp he).choose_spec
  let G' : Map (presentation p) T h (𝟙 A) :=
    ⟨G.middle + t ≫ T.i, by
      change kernel.ι p ≫ (G.middle + t ≫ T.i) = h ≫ T.i
      rw [Preadditive.comp_add, ← assoc, ht]
      have hG : kernel.ι p ≫ G.middle = k ≫ T.i := G.left
      rw [hG, ← Preadditive.add_comp]
      congr 1
      abel,
      by
        rw [Preadditive.add_comp, assoc, T.zero, comp_zero, add_zero]
        exact G.right⟩
  exact (pushComparison p S F).reverse.trans (pushComparison p T G')

/-- The actual equivalence relation generated here is already existence of
an endpoint-identity map, since every such map is an isomorphism. -/
def equivalence (B A : C) : Setoid (Extension B A) where
  r S T := Nonempty (Map S T (𝟙 B) (𝟙 A))
  iseqv := ⟨fun S => ⟨⟨𝟙 _,by simp,by simp⟩⟩,
    fun ⟨f⟩ => ⟨f.reverse⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- Classification of actual extension equivalence classes by actual Ext¹. -/
noncomputable def quotientEquiv (B A : C) [EnoughProjectives C] :
    Quotient (equivalence B A) ≃ Ext A B 1 := by
  let f : Quotient (equivalence B A) → Ext A B 1 :=
    Quotient.lift classOf (fun S T ⟨f⟩ => by simpa using f.class_naturality)
  let p := Projective.π A
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro S T hs
    apply Quotient.sound
    exact ⟨mapOfClassEq p S T hs⟩
  · intro x
    obtain ⟨S,hS⟩ := class_surjective_of_presentation (B := B) p x
    exact ⟨Quotient.mk _ S,hS⟩

/-- The zero class is exactly an actual split extension, with a section of p. -/
theorem class_zero_iff_split (S : Extension B A) :
    S.classOf = 0 ↔ ∃ s : A ⟶ S.E, s ≫ S.p = 𝟙 A := by
  constructor
  · intro hz
    have hc : (Ext.mk₀ (𝟙 A)).comp S.classOf (zero_add 1) = 0 := by simp [hz]
    obtain ⟨x,hx⟩ := Ext.covariant_sequence_exact₃ A S.exact
      (Ext.mk₀ (𝟙 A)) (n₁ := 1) (by omega) hc
    obtain ⟨s,rfl⟩ := (Ext.mk₀_bijective A S.E).2 x
    exact ⟨s,(Ext.mk₀_bijective A A).1 (by simpa [Ext.mk₀_comp_mk₀] using hx)⟩
  · rintro ⟨s,hs⟩
    have hzero : (Ext.mk₀ S.p).comp S.classOf (zero_add 1) = 0 := S.exact.comp_extClass
    calc
      S.classOf = (Ext.mk₀ (𝟙 A)).comp S.classOf (zero_add 1) := by simp
      _ = (Ext.mk₀ (s ≫ S.p)).comp S.classOf (zero_add 1) := by rw [hs]
      _ = (Ext.mk₀ s).comp ((Ext.mk₀ S.p).comp S.classOf (zero_add 1)) (zero_add 1) :=
        Ext.mk₀_comp_mk₀_assoc _ _ _ |>.symm
      _ = 0 := by rw [hzero, Ext.comp_zero]

/-- Direct sum of actual extensions, with the literal biproduct arrows. -/
noncomputable def sum (S : Extension B A) (T : Extension B' A') :
    Extension (B ⊞ B') (A ⊞ A') := by
  let i := biprod.map S.i T.i
  let p := biprod.map S.p T.p
  have hz : i ≫ p = 0 := by
    apply biprod.hom_ext
    · simp [i,p,assoc,S.zero]
    · simp [i,p,assoc,T.zero]
  let U := ShortComplex.mk i p hz
  have isk : IsLimit (KernelFork.ofι U.f U.zero) := by
    have hs₁ (s : Fork U.g 0) : (s.ι ≫ biprod.fst) ≫ S.p = 0 := by
      have h : s.ι ≫ p = 0 := by simpa only [comp_zero] using Fork.condition s
      calc
        (s.ι ≫ biprod.fst) ≫ S.p = s.ι ≫ p ≫ biprod.fst := by simp [p,assoc]
        _ = 0 := by rw [← assoc,h,zero_comp]
    have hs₂ (s : Fork U.g 0) : (s.ι ≫ biprod.snd) ≫ T.p = 0 := by
      have h : s.ι ≫ p = 0 := by simpa only [comp_zero] using Fork.condition s
      calc
        (s.ι ≫ biprod.snd) ≫ T.p = s.ι ≫ p ≫ biprod.snd := by simp [p,assoc]
        _ = 0 := by rw [← assoc,h,zero_comp]
    refine Fork.IsLimit.mk _ (fun s =>
      biprod.lift (S.exact.exact.lift (s.ι ≫ biprod.fst) (hs₁ s))
        (T.exact.exact.lift (s.ι ≫ biprod.snd) (hs₂ s))) ?_ ?_
    · intro s
      apply biprod.hom_ext
      · change (_ ≫ i) ≫ biprod.fst = _
        rw [assoc, biprod.map_fst, ← assoc,biprod.lift_fst]
        exact S.exact.exact.lift_f _ _
      · change (_ ≫ i) ≫ biprod.snd = _
        rw [assoc, biprod.map_snd, ← assoc,biprod.lift_snd]
        exact T.exact.exact.lift_f _ _
    · intro s m hm
      apply biprod.hom_ext
      · rw [biprod.lift_fst]
        apply (cancel_mono S.i).mp
        rw [S.exact.exact.lift_f]
        have h := congrArg (fun f => f ≫ biprod.fst) hm
        simpa [U,i,assoc] using h
      · rw [biprod.lift_snd]
        apply (cancel_mono T.i).mp
        rw [T.exact.exact.lift_f]
        have h := congrArg (fun f => f ≫ biprod.snd) hm
        simpa [U,i,assoc] using h
  have h := (U.exact_and_mono_f_iff_f_is_kernel).mpr ⟨isk⟩
  exact ⟨_,U.f,U.g,U.zero,ShortComplex.ShortExact.mk' h.1 h.2
    (by change Epi (biprod.map S.p T.p); infer_instance)⟩

noncomputable def sumInl (S : Extension B A) (T : Extension B' A') :
    Map S (S.sum T) biprod.inl biprod.inl where
  middle := biprod.inl
  left := (biprod.inl_map _ _).symm
  right := biprod.inl_map _ _

noncomputable def sumInr (S : Extension B A) (T : Extension B' A') :
    Map T (S.sum T) biprod.inr biprod.inr where
  middle := biprod.inr
  left := (biprod.inr_map _ _).symm
  right := biprod.inr_map _ _

/-- Baer sum is literally direct sum, diagonal pullback, codiagonal pushout. -/
noncomputable def baer (S T : Extension B A) : Extension B A :=
  (((S.sum T).pull (biprod.lift (𝟙 A) (𝟙 A))).push (biprod.desc (𝟙 B) (𝟙 B)))

/-- This actual Baer construction realizes addition in the genuine Ext
group, not a reassigned operation on the quotient. -/
theorem baer_class (S T : Extension B A) :
    (S.baer T).classOf = S.classOf + T.classOf := by
  let U := S.sum T
  have hd : biprod.lift (𝟙 A) (𝟙 A) =
      (biprod.inl : A ⟶ A ⊞ A) + biprod.inr := by
    apply biprod.hom_ext <;> simp [Preadditive.add_comp]
  have hS := (S.sumInl T).class_naturality
  have hT := (S.sumInr T).class_naturality
  change S.classOf.comp (Ext.mk₀ biprod.inl) (add_zero 1) =
    (Ext.mk₀ biprod.inl).comp U.classOf (zero_add 1) at hS
  change T.classOf.comp (Ext.mk₀ biprod.inr) (add_zero 1) =
    (Ext.mk₀ biprod.inr).comp U.classOf (zero_add 1) at hT
  rw [baer,push_class,pull_class,hd,Ext.mk₀_add,Ext.add_comp,← hS,← hT,Ext.add_comp]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    biprod.inl_desc, biprod.inr_desc, Ext.comp_mk₀_id]

/-- Classification and the actual Baer operation agree on representatives. -/
theorem quotientEquiv_baer [EnoughProjectives C] (S T : Extension B A) :
    quotientEquiv B A (Quotient.mk _ (S.baer T)) =
      quotientEquiv B A (Quotient.mk _ S) + quotientEquiv B A (Quotient.mk _ T) :=
  baer_class S T

/-- Naturality of extension classification under the actual pushout. -/
theorem quotientEquiv_push [EnoughProjectives C] (S : Extension B A) (b : B ⟶ D) :
    quotientEquiv D A (Quotient.mk _ (S.push b)) =
      (quotientEquiv B A (Quotient.mk _ S)).comp (Ext.mk₀ b) (add_zero 1) :=
  push_class S b

/-- Naturality of extension classification under the actual pullback. -/
theorem quotientEquiv_pull [EnoughProjectives C] (S : Extension B A) (a : A' ⟶ A) :
    quotientEquiv B A' (Quotient.mk _ (S.pull a)) =
      (Ext.mk₀ a).comp (quotientEquiv B A (Quotient.mk _ S)) (zero_add 1) :=
  pull_class S a

end Extension
/-!
## Longer extensions

Index n denotes length n+1. Splitting an exact sequence at the images of
its consecutive maps gives these adjacent short exact rows. Every seam is
the actual composite of an epimorphism and a monomorphism.
-/

/-- A chain of consecutive short exact rows with common endpoints.
The parameter n counts the number of rows after the first. -/
inductive LongExtension (B : C) : C → ℕ → Type (max u v)
  | one {A : C} (r : Extension B A) : LongExtension B A 0
  | cons {A K : C} {n : ℕ} (r : Extension K A)
      (tail : LongExtension B K n) : LongExtension B A (n+1)

namespace LongExtension

variable {A B D A' B' : C}

/-- Actual iterated Yoneda composition of the classes attached to the rows. -/
noncomputable def classOf : {A : C} → {n : ℕ} → LongExtension B A n → Ext A B (n+1)
  | _, _, .one r => r.classOf
  | _, _, .cons (n := n) r tail => r.classOf.comp (classOf tail) (show 1+(n+1)=n+2 by omega)

/-- A chain map of long extensions with designated maps on both endpoints,
including the actual intermediate maps on every seam. -/
inductive Map {B B' : C} (b : B ⟶ B') :
    {A A' : C} → {n : ℕ} → (a : A ⟶ A') →
      LongExtension B A n → LongExtension B' A' n → Type (max u v)
  | one {A A' : C} {a : A ⟶ A'} {S : Extension B A} {T : Extension B' A'}
      (m : Extension.Map S T b a) : Map b a (.one S) (.one T)
  | cons {A A' K K' : C} {n : ℕ} {a : A ⟶ A'} {k : K ⟶ K'}
      {S : Extension K A} {T : Extension K' A'}
      {U : LongExtension B K n} {V : LongExtension B' K' n}
      (head : Extension.Map S T k a) (tail : Map b k U V) :
      Map b a (.cons S U) (.cons T V)

/-- The class of the long chain is natural for every actual chain map. -/
theorem Map.naturality {n : ℕ} {a : A ⟶ A'} {b : B ⟶ B'}
    {S : LongExtension B A n} {T : LongExtension B' A' n}
    (m : Map b a S T) :
    S.classOf.comp (Ext.mk₀ b) (add_zero (n+1)) =
      (Ext.mk₀ a).comp T.classOf (zero_add (n+1)) := by
  induction m with
  | one m => exact m.class_naturality
  | @cons A A' K K' n a k S T U V head tail ih =>
    simp only [classOf]
    rw [Ext.comp_assoc S.classOf U.classOf _ (show 1+(n+1)=n+2 by omega) (add_zero (n+1)) (show 1+(n+1)+0=n+2 by omega)]
    rw [ih]
    rw [← Ext.comp_assoc S.classOf _ V.classOf (add_zero 1) (zero_add (n+1)) (show 1+0+(n+1)=n+2 by omega)]
    rw [head.class_naturality]
    exact Ext.comp_assoc _ _ _ (zero_add 1) (show 1+(n+1)=n+2 by omega) (show 0+1+(n+1)=n+2 by omega)

/-- Pullback at the final endpoint; earlier rows remain fixed. -/
noncomputable def pull {n : ℕ} : LongExtension B A n → (A' ⟶ A) → LongExtension B A' n
  | .one S, a => .one (S.pull a)
  | .cons S U, a => .cons (S.pull a) U

/-- Identity chain map. -/
noncomputable def idMap {n : ℕ} (S : LongExtension B A n) : Map (𝟙 B) (𝟙 A) S S := by
  induction S with
  | one r => exact .one ⟨𝟙 _,by simp,by simp⟩
  | cons r U ih => exact .cons ⟨𝟙 _,by simp,by simp⟩ ih

/-- The actual map from a pullback long extension to the starting one. -/
noncomputable def pullMap {n : ℕ} (S : LongExtension B A n) (a : A' ⟶ A) :
    Map (𝟙 B) a (S.pull a) S := by
  cases S with
  | one r => exact .one (r.pullMap a)
  | cons r U => exact .cons (r.pullMap a) U.idMap

theorem pull_class {n : ℕ} (S : LongExtension B A n) (a : A' ⟶ A) :
    (S.pull a).classOf = (Ext.mk₀ a).comp S.classOf (zero_add (n+1)) := by
  simpa using (S.pullMap a).naturality

/-- Actual finite zigzags of maps with identity endpoints; intermediate
components are not required to be isomorphisms. -/
def relation {n : ℕ} (S T : LongExtension B A n) : Prop :=
  Nonempty (Map (𝟙 B) (𝟙 A) S T)

abbrev equivalence (B A : C) (n : ℕ) : Setoid (LongExtension B A n) where
  r := Relation.EqvGen relation
  iseqv := ⟨Relation.EqvGen.refl, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩

theorem class_of_equivalent {n : ℕ} {S T : LongExtension B A n}
    (h : Relation.EqvGen relation S T) : S.classOf = T.classOf := by
  induction h with
  | rel _ _ h => obtain ⟨f⟩ := h; simpa using f.naturality
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- Actual dimension shift, using an arbitrary projective epimorphism:
every positive class on its kernel is uniquely determined by its
composition with the presentation extension class. -/
theorem shift_bijective {P : C} (p : P ⟶ A) [Projective P] [Epi p] (n : ℕ) :
    Function.Bijective (fun x : Ext (kernel p) B (n+1) =>
      (Extension.presentation p).classOf.comp x (show 1+(n+1)=n+2 by omega)) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    have hz : (Extension.presentation p).classOf.comp (x-y) (show 1+(n+1)=n+2 by omega) = 0 := by
      rw [sub_eq_add_neg,Ext.comp_add,Ext.comp_neg,hxy,add_neg_cancel]
    obtain ⟨z,hz'⟩ := Ext.contravariant_sequence_exact₁ (Extension.presentation p).exact B
      (x-y) (n₁ := n+2) (by omega) hz
    have he : z = 0 := Ext.eq_zero_of_projective z
    rw [he,Ext.comp_zero] at hz'
    exact sub_eq_zero.mp hz'.symm
  · intro x
    have hz : (Ext.mk₀ p).comp x (zero_add (n+2)) = 0 := Ext.eq_zero_of_projective _
    exact Ext.contravariant_sequence_exact₃ (Extension.presentation p).exact B x hz
      (n₀ := n+1) (by omega)

/-- The full projective normalization maps to the original extension:
the tail is truly pulled back along the lift's kernel map. -/
noncomputable def normalMap {P : C} (p : P ⟶ A) [Projective P] [Epi p]
    {K : C} {n : ℕ} (S : Extension K A) (U : LongExtension B K n) :
    Σ V : LongExtension B (kernel p) n,
      Map (𝟙 B) (𝟙 A) (.cons (Extension.presentation p) V) (.cons S U) := by
  let ⟨h,f⟩ := Extension.presentationMap p S
  exact ⟨U.pull h,.cons f (U.pullMap h)⟩

/-- Prefixing a fixed extension carries a zigzag to a zigzag. -/
theorem cons_equivalent {K : C} {n : ℕ} (r : Extension K A)
    {S T : LongExtension B K n} (h : Relation.EqvGen relation S T) :
    Relation.EqvGen relation (.cons r S) (.cons r T) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨f⟩ := h
    exact .rel _ _ ⟨.cons ⟨𝟙 _,by simp,by simp⟩ f⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- Actual adjacent seam arrows preserve exactness at each middle term.
Replacing the incoming inclusion by an epi followed by it and the outgoing
projection by it followed by a mono leaves exactness unchanged. -/
theorem seam_exact {X Y : C} (S : Extension B A) (e : X ⟶ B) (m : A ⟶ Y)
    [Epi e] [Mono m] :
    (ShortComplex.mk (e ≫ S.i) (S.p ≫ m) (by rw [← assoc, assoc e, S.zero, comp_zero, zero_comp])).Exact := by
  let T := ShortComplex.mk (e ≫ S.i) S.p (by simp [assoc,S.zero])
  let U := ShortComplex.mk (e ≫ S.i) (S.p ≫ m) (by rw [← assoc, assoc e, S.zero, comp_zero, zero_comp])
  let f : T ⟶ S.row := ShortComplex.homMk e (𝟙 _) (𝟙 _) (by simp [T]) (by simp [T])
  let g : T ⟶ U := ShortComplex.homMk (𝟙 _) (𝟙 _) m (by simp [T,U]) (by simp [T,U])
  have ef : Epi f.τ₁ := by change Epi e; infer_instance
  have fi : IsIso f.τ₂ := by change IsIso (𝟙 _); infer_instance
  have fm : Mono f.τ₃ := by change Mono (𝟙 _); infer_instance
  have ge : Epi g.τ₁ := by change Epi (𝟙 _); infer_instance
  have gi : IsIso g.τ₂ := by change IsIso (𝟙 _); infer_instance
  have gm : Mono g.τ₃ := by change Mono m; infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono g).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mpr S.exact.exact)

/-- Concrete image factorization for an exact pair: split at the actual
kernel of the outgoing differential, obtaining the surjective restriction
of the incoming differential. -/
noncomputable def seamFactor {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : f ≫ g = 0} (he : (ShortComplex.mk f g h).Exact) :
    { e : X ⟶ kernel g // (e ≫ kernel.ι g = f) ∧ Epi e } := by
  let e := kernel.lift g f h
  have hf : e ≫ kernel.ι g = f := kernel.lift_ι _ _ _
  refine ⟨e,⟨hf,?_⟩⟩
  let S := ShortComplex.mk f g h
  -- Use the actual epi-to-cycles result for exactness, transferring along
  -- the cycles-kernel isomorphism.
  have : Epi S.toCycles := he.epi_toCycles
  let iso : S.cycles ≅ kernel g := (IsLimit.conePointUniqueUpToIso S.cyclesIsKernel
    (kernelIsKernel g) : (KernelFork.ofι S.iCycles S.iCycles_g).pt ≅ (KernelFork.ofι (kernel.ι g) (kernel.condition g)).pt)
  have H : S.toCycles ≫ iso.hom = e := by
    apply (cancel_mono (kernel.ι g)).mp
    rw [assoc]
    have H' : iso.hom ≫ kernel.ι g = S.iCycles := by
      exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
    rw [H']
    rw [hf]
    exact S.toCycles_i
  rw [← H]
  infer_instance

/-- Splice actual consecutive chains. Since each seam is shared literally,
the new arrows are exactly those of the original rows. -/
noncomputable def splice {A : C} {n m : ℕ} :
    {K : C} → LongExtension K A n → LongExtension B K m → LongExtension B A (m+n+1)
  | _, .one S, T => LongExtension.cons S T
  | _, .cons S U, T => LongExtension.cons S (splice U T)
termination_by n

/-- Its actual derived class is the Yoneda product in the stated order. -/
theorem splice_class {n m : ℕ} {K : C} (S : LongExtension K A n)
    (T : LongExtension B K m) :
    (splice S T).classOf = S.classOf.comp T.classOf (show (n+1)+(m+1)=m+n+2 by omega) := by
  induction S with
  | one S => simp [splice,classOf]
  | @cons A K n S U ih =>
    rw [splice,classOf,ih,classOf]
    exact (Ext.comp_assoc S.classOf U.classOf T.classOf
      (show 1+(n+1)=n+2 by omega) (show (n+1)+(m+1)=m+n+2 by omega)
      (show 1+(n+1)+(m+1)=m+(n+1)+2 by omega)).symm

/-- The actual map on a shared image/kernel is forced by the chain maps on
adjacent middle terms. This verifies that passing to the short exact rows
does not replace the source's chain-map equivalence by an isomorphism
condition. -/
noncomputable def seamMap {K K' : C} {r : Extension K A} {r' : Extension K' A'}
    {s : Extension B K} {s' : Extension B' K'} (u : r.E ⟶ r'.E) (v : s.E ⟶ s'.E)
    (h : v ≫ s'.p ≫ r'.i = s.p ≫ r.i ≫ u) :
    { k : K ⟶ K' // r.i ≫ u = k ≫ r'.i ∧ v ≫ s'.p = s.p ≫ k } := by
  have hzero : (r.i ≫ u) ≫ r'.p = 0 := by
    apply (cancel_epi s.p).mp
    rw [comp_zero]
    calc
      s.p ≫ (r.i ≫ u) ≫ r'.p = (s.p ≫ r.i ≫ u) ≫ r'.p := by simp [assoc]
      _ = (v ≫ s'.p ≫ r'.i) ≫ r'.p := by rw [h]
      _ = 0 := by rw [assoc, assoc, r'.zero, comp_zero, comp_zero]
  let k := r'.exact.exact.lift (r.i ≫ u) hzero
  have hk : k ≫ r'.i = r.i ≫ u := r'.exact.exact.lift_f _ _
  refine ⟨k,hk.symm,?_⟩
  apply (cancel_mono r'.i).mp
  calc
    (v ≫ s'.p) ≫ r'.i = v ≫ s'.p ≫ r'.i := assoc _ _ _
    _ = s.p ≫ r.i ≫ u := h
    _ = s.p ≫ k ≫ r'.i := by rw [hk]
    _ = (s.p ≫ k) ≫ r'.i := (assoc _ _ _).symm

/-- Pushout at the initial endpoint of the long string. -/
noncomputable def push : {A : C} → {n : ℕ} →
    LongExtension B A n → (B ⟶ D) → LongExtension D A n
  | _, _, .one S, b => .one (S.push b)
  | _, _, .cons S U, b => .cons S (push U b)

noncomputable def pushMap {n : ℕ} (S : LongExtension B A n) (b : B ⟶ D) :
    Map b (𝟙 A) S (S.push b) := by
  induction S with
  | one S => exact .one (S.pushMap b)
  | cons S U ih => exact .cons ⟨𝟙 _,by simp,by simp⟩ ih

theorem push_class {n : ℕ} (S : LongExtension B A n) (b : B ⟶ D) :
    (S.push b).classOf = S.classOf.comp (Ext.mk₀ b) (add_zero (n+1)) := by
  simpa using (S.pushMap b).naturality.symm

/-- Literal direct sum of rows, hence direct sum of the original long
exact strings. -/
noncomputable def sum : {A A' : C} → {n : ℕ} →
    LongExtension B A n → LongExtension B' A' n → LongExtension (B ⊞ B') (A ⊞ A') n
  | _, _, _, .one S, .one T => .one (S.sum T)
  | _, _, _, .cons S U, .cons T V => .cons (S.sum T) (sum U V)

noncomputable def sumInl {n : ℕ} (S : LongExtension B A n) (T : LongExtension B' A' n) :
    Map biprod.inl biprod.inl S (S.sum T) := by
  induction S generalizing A' with
  | one S =>
    cases T with
    | one T => exact .one (S.sumInl T)
  | cons S U ih =>
    cases T with
    | cons T V => exact .cons (S.sumInl T) (ih V)

noncomputable def sumInr {n : ℕ} (S : LongExtension B A n) (T : LongExtension B' A' n) :
    Map biprod.inr biprod.inr T (S.sum T) := by
  induction S generalizing A' with
  | one S =>
    cases T with
    | one T => exact .one (S.sumInr T)
  | cons S U ih =>
    cases T with
    | cons T V => exact .cons (S.sumInr T) (ih V)

/-- Actual Baer construction in all positive degrees. -/
noncomputable def baer {n : ℕ} (S T : LongExtension B A n) : LongExtension B A n :=
  (((S.sum T).pull (biprod.lift (𝟙 A) (𝟙 A))).push (biprod.desc (𝟙 B) (𝟙 B)))

theorem baer_class {n : ℕ} (S T : LongExtension B A n) :
    (S.baer T).classOf = S.classOf + T.classOf := by
  let U := S.sum T
  have hd : biprod.lift (𝟙 A) (𝟙 A) =
      (biprod.inl : A ⟶ A ⊞ A) + biprod.inr := by
    apply biprod.hom_ext <;> simp [Preadditive.add_comp]
  have hS := (S.sumInl T).naturality
  have hT := (S.sumInr T).naturality
  change S.classOf.comp (Ext.mk₀ biprod.inl) (add_zero (n+1)) =
    (Ext.mk₀ biprod.inl).comp U.classOf (zero_add (n+1)) at hS
  change T.classOf.comp (Ext.mk₀ biprod.inr) (add_zero (n+1)) =
    (Ext.mk₀ biprod.inr).comp U.classOf (zero_add (n+1)) at hT
  rw [baer,push_class,pull_class,hd,Ext.mk₀_add,Ext.add_comp,← hS,← hT,Ext.add_comp]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    biprod.inl_desc, biprod.inr_desc, Ext.comp_mk₀_id]

/-- The actual sequence for a short exact row defines the next Ext class by
splicing on its left. This is literally the connecting arrow in Mathlib's
actual long exact Ext sequence. -/
theorem splice_short_connecting {n : ℕ} (S : LongExtension B A n) (T : Extension D B) :
    (splice S (.one T)).classOf =
      S.classOf.comp T.classOf (show n+1+1=0+n+2 by omega) := by
  exact splice_class S (.one T)

variable [EnoughProjectives C]

/-- Every class in every positive Ext degree comes from a genuine chain of
short exact rows. -/
theorem class_surjective (n : ℕ) (B A : C) :
    Function.Surjective (classOf : LongExtension B A n → Ext A B (n+1)) := by
  induction n generalizing A with
  | zero =>
    intro x
    obtain ⟨S,hS⟩ := Extension.class_surjective_of_presentation
      (B := B) (Projective.π A) x
    exact ⟨.one S,hS⟩
  | succ n ih =>
    intro x
    let p := Projective.π A
    obtain ⟨z,hz⟩ := (shift_bijective (B := B) p n).2 x
    obtain ⟨T,hT⟩ := ih (kernel p) z
    exact ⟨.cons (Extension.presentation p) T,by simpa [classOf,hT] using hz⟩

/-- Any two representatives of equal genuine Ext classes are related by an
actual zigzag of endpoint-identity chain maps. -/
theorem equivalent_of_class (n : ℕ) (B A : C)
    (S T : LongExtension B A n) (hh : S.classOf = T.classOf) :
    Relation.EqvGen relation S T := by
  induction n generalizing A with
  | zero =>
    cases S with
    | one r =>
      cases T with
      | one s =>
        exact .rel _ _ ⟨.one (Extension.mapOfClassEq (Projective.π A) r s hh)⟩
  | succ n ih =>
    cases S with
    | cons r U =>
      cases T with
      | cons s V =>
        let p := Projective.π A
        obtain ⟨U',f⟩ := normalMap p r U
        obtain ⟨V',g⟩ := normalMap p s V
        have h₁ := class_of_equivalent (.rel _ _ ⟨f⟩)
        have h₂ := class_of_equivalent (.rel _ _ ⟨g⟩)
        have he : U'.classOf = V'.classOf := (shift_bijective (B := B) p n).1
          (by simpa only [classOf] using h₁.trans (hh.trans h₂.symm))
        have h₃ := cons_equivalent (Extension.presentation p) (ih (kernel p) U' V' he)
        exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨f⟩)) (.trans _ _ _ h₃ (.rel _ _ ⟨g⟩))

/-- Genuine equivalence classes of longer extensions agree with Ext in
each positive degree. Both directions use actual exact rows. -/
noncomputable def quotientEquiv (B A : C) (n : ℕ) :
    Quotient (equivalence B A n) ≃ Ext A B (n+1) := by
  let f : Quotient (equivalence B A n) → Ext A B (n+1) :=
    Quotient.lift classOf (fun _ _ h => class_of_equivalent h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro S T hs
    exact Quotient.sound (equivalent_of_class n B A S T hs)
  · intro x
    obtain ⟨S,hS⟩ := class_surjective n B A x
    exact ⟨Quotient.mk _ S,hS⟩

/-- Splicing is independent of both genuine zigzag equivalence classes,
with no requirement that the maps in the zigzag be invertible. -/
theorem splice_equivalent {K : C} {n m : ℕ}
    {S S' : LongExtension K A n} {T T' : LongExtension B K m}
    (h : Relation.EqvGen relation S S') (k : Relation.EqvGen relation T T') :
    Relation.EqvGen relation (splice S T) (splice S' T') := by
  apply equivalent_of_class _ _ _
  rw [splice_class,splice_class,class_of_equivalent h,class_of_equivalent k]

/-- Baer sum is independent of genuine zigzag equivalence classes. -/
theorem baer_equivalent {n : ℕ} {S S' T T' : LongExtension B A n}
    (h : Relation.EqvGen relation S S') (k : Relation.EqvGen relation T T') :
    Relation.EqvGen relation (S.baer T) (S'.baer T') := by
  apply equivalent_of_class _ _ _
  rw [baer_class,baer_class,class_of_equivalent h,class_of_equivalent k]

/-- The classification of long extension classes sends literal splicing
to composition in Ext. -/
theorem quotientEquiv_splice {K : C} {n m : ℕ}
    (S : LongExtension K A n) (T : LongExtension B K m) :
    quotientEquiv B A (m+n+1) (Quotient.mk _ (splice S T)) =
    (quotientEquiv K A n (Quotient.mk _ S)).comp
      (quotientEquiv B K m (Quotient.mk _ T)) (show (n+1)+(m+1)=m+n+2 by omega) :=
  splice_class S T

end LongExtension

section ArbitraryModules

variable (R : Type u) [Ring R]

-- The abelian-category hypotheses used above are supplied for arbitrary
-- unital rings, not restricted to commutative rings or finite dimensions.
example : HasExt.{u} (ModuleCat.{u} R) := inferInstance
example : EnoughProjectives (ModuleCat.{u} R) := inferInstance
example : EnoughInjectives (ModuleCat.{u} R) := inferInstance

noncomputable example (A B : ModuleCat.{u} R) :
    Quotient (Extension.equivalence B A) ≃ Ext A B 1 :=
  Extension.quotientEquiv B A

noncomputable example (A B : ModuleCat.{u} R) (n : ℕ) :
    Quotient (LongExtension.equivalence B A n) ≃ Ext A B (n+1) :=
  LongExtension.quotientEquiv B A n

noncomputable example (A B : ModuleCat.{u} R) (P : ProjectiveResolution A)
    (I : InjectiveResolution B) (n : ℕ) :
    CohomologyClass P.cochainComplex ((singleFunctor (ModuleCat.{u} R) 0).obj B) n ≃+
      CohomologyClass ((singleFunctor (ModuleCat.{u} R) 0).obj A) I.cochainComplex n :=
  resolutionComparison P I n

end ArbitraryModules

end MathLibrary.HomologicalAlgebra.ExtensionClassification
