import MathLibrary.HomologicalAlgebra.CartanEilenbergConstruction
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Theorem 30.1: actual finite-band total complexes of the CE bicomplex
and the derived comparisons. Each band is a true cochain complex. -/
namespace MathLibrary.HomologicalAlgebra.GrothendieckSpectralConstruction
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex HomologicalComplex₂
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

abbrev upN := ComplexShape.up ℕ
abbrev Bi (C : Type u) [Category.{v} C] [HasZeroMorphisms C] := HomologicalComplex₂ C upN upN

local instance cochainTensorSigns : ComplexShape.TensorSigns upN where
  ε' := MonoidHom.mk' (fun (i:ℕ) => (-1:ℤˣ)^i) (pow_add (-1:ℤˣ))
  rel_add p q r h := by change p+1=q at h; change p+r+1=q+r; omega
  add_rel p q r h := by change p+1=q at h; change r+p+1=r+q; omega
  ε'_succ p q h := by
    change p+1=q at h
    subst q
    change (-1:ℤˣ)^(p+1)= -((-1:ℤˣ)^p)
    rw [pow_succ,mul_neg,mul_one]


local instance cochainTotalSymmetry : TotalComplexShapeSymmetry upN upN upN where
  symm p q := add_comm q p
  σ p q := (-1:ℤˣ)^(p*q)
  σ_ε₁ := by
    intro p p' h q
    obtain rfl : p+1=p' := h
    change (-1:ℤˣ)^(p*q)*1=(-1:ℤˣ)^q*(-1:ℤˣ)^((p+1)*q)
    rw [mul_one,Nat.add_mul,one_mul,pow_add,mul_comm ((-1:ℤˣ)^(p*q)),
      ← mul_assoc,Int.units_mul_self,one_mul]
  σ_ε₂ := by
    intro p q q' h
    obtain rfl : q+1=q' := h
    change (-1:ℤˣ)^(p*q)*(-1:ℤˣ)^p=1*(-1:ℤˣ)^(p*(q+1))
    rw [one_mul,Nat.mul_add,mul_one,pow_add]

instance totalExists (J : Bi C) : J.HasTotal upN := by
  intro n
  haveI : Finite ↑((ComplexShape.π upN upN upN) ⁻¹' {n}) := by
    let f : ↑((ComplexShape.π upN upN upN) ⁻¹' {n}) → Fin (n+1) :=
      fun x => ⟨x.val.1,by have h : x.val.1+x.val.2=n := x.2; omega⟩
    apply Finite.of_injective f
    intro x y h
    have h₁ : x.val.1 = y.val.1 := congrArg Fin.val h
    have hx : x.val.1+x.val.2=n := x.2
    have hy : y.val.1+y.val.2=n := y.2
    exact Subtype.ext (Prod.ext h₁ (by omega))
  infer_instance

@[reassoc]
theorem totalSigned (J : Bi C) (n q p : ℕ) (h : q+p=n) :
    J.ιTotal upN q p n h ≫ (J.total upN).d n (n+1) =
    ((J.d q (q+1)).f p ≫ J.ιTotal upN (q+1) p (n+1) (by change q+1+p=n+1; omega)) +
      ((-1:ℤˣ)^q) • ((J.X q).d p (p+1) ≫ J.ιTotal upN q (p+1) (n+1) (by change q+(p+1)=n+1; omega)) := by
  rw [HomologicalComplex₂.total_d,Preadditive.comp_add,J.ι_D₁,J.ι_D₂,
    J.d₁_eq upN (show upN.Rel q (q+1) from rfl) p (n+1)
      (by change q+1+p=n+1; omega),
    J.d₂_eq upN q (show upN.Rel p (p+1) from rfl) (n+1)
      (by change q+(p+1)=n+1; omega)]
  have s1 : ComplexShape.ε₁ upN upN upN (q,p) = 1 := rfl
  have s2 : ComplexShape.ε₂ upN upN upN (q,p) = (-1:ℤˣ)^q := rfl
  rw [s1,s2,one_smul]

section Mask

open Classical in
/-- Masking a summand by zero; between retained summands the original
morphism itself is used, up to the literal object equality. -/
def masked (A : C) (P : Prop) : C := if P then A else 0

def keptIso (A : C) {P : Prop} (h : P) : masked A P ≅ A :=
  eqToIso (by simp [masked,h])

open Classical in
def maskedHom {A B : C} (P Q : Prop) (f : A ⟶ B) : masked A P ⟶ masked B Q :=
  if h : P ∧ Q then (keptIso A h.1).hom ≫ f ≫ (keptIso B h.2).inv else 0

@[simp]
lemma maskedHom_kept {A B : C} {P Q : Prop} (f : A ⟶ B) (hP : P) (hQ : Q) :
    maskedHom P Q f = (keptIso A hP).hom ≫ f ≫ (keptIso B hQ).inv := by
  simp [maskedHom,hP,hQ]

@[simp]
lemma maskedHom_off {A B : C} {P Q : Prop} (f : A ⟶ B) (h : ¬(P∧Q)) :
    maskedHom P Q f = 0 := by simp [maskedHom,h]

lemma maskedZero (A : C) {P : Prop} (h : ¬P) : IsZero (masked A P) := by
  simp [masked,h]; exact isZero_zero _

@[simp]
lemma maskedHom_zero {A B : C} (P Q : Prop) :
    maskedHom P Q (0 : A ⟶ B) = 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [maskedHom,hP,hQ]

lemma maskedHom_id (A : C) (P : Prop) : maskedHom P P (𝟙 A) = 𝟙 (masked A P) := by
  by_cases h : P
  · simp [h]
  · rw [maskedHom_off _ (by tauto)]
    exact (maskedZero A h).eq_of_src _ _

lemma maskedHom_comp {A B D : C} (P Q R : Prop) (f : A ⟶ B) (g : B ⟶ D)
    (h : P → R → Q) :
    maskedHom P Q f ≫ maskedHom Q R g = maskedHom P R (f ≫ g) := by
  by_cases hP : P <;> by_cases hR : R
  · have hQ := h hP hR
    simp [maskedHom,hP,hR,hQ]
  all_goals by_cases hQ : Q <;> simp [maskedHom,hP,hR,hQ]

lemma maskedHom_sq {A B D : C} (P Q R : Prop) (f : A ⟶ B) (g : B ⟶ D)
    (h : f≫g=0) : maskedHom P Q f ≫ maskedHom Q R g = 0 := by
  by_cases hP : P <;> by_cases hR : R <;> by_cases hQ : Q <;> simp [maskedHom,hP,hR,hQ]
  rw [← assoc,h,zero_comp]

end Mask

section Band
variable (J : Bi C)

/-- The band corresponding to the interval (i,j] of the increasing
filtration indexed oppositely to the vertical cochain degree. -/
def active (i j : ℤ) (p : ℕ) : Prop := -j ≤ (p:ℤ) ∧ (p:ℤ) < -i

def bandX (i j : ℤ) (q p : ℕ) : C := masked ((J.X q).X p) (active i j p)

def bandH (i j : ℤ) (q q' p : ℕ) : bandX J i j q p ⟶ bandX J i j q' p :=
  maskedHom (active i j p) (active i j p) ((J.d q q').f p)

def bandV (i j : ℤ) (q p p' : ℕ) : bandX J i j q p ⟶ bandX J i j q p' :=
  maskedHom (active i j p) (active i j p') ((J.X q).d p p')

/-- Actual band bicomplex with both actual differentials, zeroing only
the summands outside the chosen vertical interval. -/
def band (i j : ℤ) : Bi C :=
  HomologicalComplex₂.ofGradedObject upN upN (fun qp => bandX J i j qp.1 qp.2)
    (bandH J i j) (bandV J i j)
    (by intro q q' h p; simp [bandH,J.shape _ _ h])
    (by intro q p p' h; simp [bandV,(J.X q).shape _ _ h])
    (by
      intro q q' q'' p
      apply maskedHom_sq
      exact congrArg (fun f : J.X q ⟶ J.X q'' => f.f p) (J.d_comp_d q q' q''))
    (by intro q p p' p''; apply maskedHom_sq; exact (J.X q).d_comp_d p p' p'')
    (by
      intro q q' p p'
      rw [bandH,bandV,bandV,bandH,maskedHom_comp _ _ _ _ _ (by tauto),
        maskedHom_comp _ _ _ _ _ (by tauto),(J.d q q').comm p p'])

def bandMapAt (i j i' j' : ℤ) (q p : ℕ) : bandX J i j q p ⟶ bandX J i' j' q p :=
  maskedHom (active i j p) (active i' j' p) (𝟙 _)

/-- Increasing the interval endpoints includes the lower portion and
projects away the upper portion. The overlap map commutes with both
differentials; preservation of the vertical differential uses the
monotonicity of the interval endpoints. -/
def bandMap (i j i' j' : ℤ) (hi : i ≤ i') (hj : j ≤ j') : band J i j ⟶ band J i' j' :=
  HomologicalComplex₂.homMk
    (fun qp => bandMapAt J i j i' j' qp.1 qp.2)
    (by
      intro q q' p _
      change bandMapAt J i j i' j' q p ≫ bandH J i' j' q q' p =
        bandH J i j q q' p ≫ bandMapAt J i j i' j' q' p
      rw [bandMapAt,bandH,bandH,bandMapAt,maskedHom_comp _ _ _ _ _ (by tauto),
        maskedHom_comp _ _ _ _ _ (by tauto),id_comp,comp_id])
    (by
      intro q p p' h
      change p+1=p' at h
      change bandMapAt J i j i' j' q p ≫ bandV J i' j' q p p' =
        bandV J i j q p p' ≫ bandMapAt J i j i' j' q p'
      rw [bandMapAt,bandV,bandV,bandMapAt,
        maskedHom_comp _ _ _ _ _ (by unfold active; omega),
        maskedHom_comp _ _ _ _ _ (by unfold active; omega),id_comp,comp_id])

@[simp]
lemma bandMap_id (i j : ℤ) : bandMap J i j i j le_rfl le_rfl = 𝟙 _ := by
  ext q p : 2
  change bandMapAt J i j i j q p = 𝟙 _
  exact maskedHom_id _ _

lemma bandMap_comp (i j i' j' i'' j'' : ℤ)
    (hi : i ≤ i') (hj : j ≤ j') (hi' : i' ≤ i'') (hj' : j' ≤ j'') :
    bandMap J i j i' j' hi hj ≫ bandMap J i' j' i'' j'' hi' hj' =
      bandMap J i j i'' j'' (hi.trans hi') (hj.trans hj') := by
  ext q p : 2
  change bandMapAt J i j i' j' q p ≫ bandMapAt J i' j' i'' j'' q p = bandMapAt J i j i'' j'' q p
  rw [bandMapAt,bandMapAt,bandMapAt,maskedHom_comp _ _ _ _ _ (by unfold active; omega),comp_id]

def bandTotal (i j : ℤ) : CochainComplex C ℕ := (band J i j).total upN

def bandTotalMap (i j i' j' : ℤ) (hi : i ≤ i') (hj : j ≤ j') :
    bandTotal J i j ⟶ bandTotal J i' j' := total.map (bandMap J i j i' j' hi hj) upN

@[simp]
lemma bandTotalMap_id (i j : ℤ) : bandTotalMap J i j i j le_rfl le_rfl = 𝟙 _ := by
  simp [bandTotalMap,bandTotal]

lemma bandTotalMap_comp (i j i' j' i'' j'' : ℤ)
    (hi : i ≤ i') (hj : j ≤ j') (hi' : i' ≤ i'') (hj' : j' ≤ j'') :
    bandTotalMap J i j i' j' hi hj ≫ bandTotalMap J i' j' i'' j'' hi' hj' =
      bandTotalMap J i j i'' j'' (hi.trans hi') (hj.trans hj') := by
  simp only [bandTotalMap,← total.map_comp,bandMap_comp]

/-- A degreewise band map, defined even for reverse interval arrows.
These reverse maps will be used only for the degreewise splittings,
not falsely asserted to be chain maps. -/
def degreeMap (i j i' j' : ℤ) (n : ℕ) : (bandTotal J i j).X n ⟶ (bandTotal J i' j').X n :=
  (band J i j).totalDesc (fun q p h => bandMapAt J i j i' j' q p ≫ (band J i' j').ιTotal upN q p n h)

@[reassoc (attr := simp)]
lemma in_degreeMap (i j i' j' : ℤ) (n q p : ℕ) (h : q+p=n) :
    (band J i j).ιTotal upN q p n h ≫ degreeMap J i j i' j' n =
      bandMapAt J i j i' j' q p ≫ (band J i' j').ιTotal upN q p n h :=
  (band J i j).ι_totalDesc _ q p h

lemma totalMap_degreeMap (i j i' j' : ℤ) (hi : i ≤ i') (hj : j≤j') (n : ℕ) :
    (bandTotalMap J i j i' j' hi hj).f n = degreeMap J i j i' j' n := by
  apply HomologicalComplex₂.total.hom_ext (K := band J i j) (c₁₂ := upN)
  intro q p h
  rw [in_degreeMap]
  exact ιTotal_map _ _ _ _ _ _ _ _

lemma degreeMap_id (i j : ℤ) (n : ℕ) : degreeMap J i j i j n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext (K := band J i j) (c₁₂ := upN)
  intro q p h
  rw [in_degreeMap,bandMapAt,maskedHom_id]
  change 𝟙 ((band J i j).X q |>.X p) ≫ _ = _ ≫ 𝟙 ((band J i j).total upN |>.X n)
  rw [id_comp,comp_id]

lemma degreeMap_comp (i j i' j' i'' j'' : ℤ) (n : ℕ)
    (h : ∀ p : ℕ, active i j p → active i'' j'' p → active i' j' p) :
    degreeMap J i j i' j' n ≫ degreeMap J i' j' i'' j'' n = degreeMap J i j i'' j'' n := by
  apply HomologicalComplex₂.total.hom_ext (K := band J i j) (c₁₂ := upN)
  intro q p hp
  rw [in_degreeMap_assoc,in_degreeMap,← assoc,in_degreeMap,bandMapAt,bandMapAt,bandMapAt,
    maskedHom_comp _ _ _ _ _ (h p),comp_id]

lemma bandSequence_zero (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
    bandTotalMap J i j i k le_rfl hjk ≫ bandTotalMap J i k j k hij le_rfl = 0 := by
  ext n : 1
  change (bandTotalMap J i j i k le_rfl hjk).f n ≫ (bandTotalMap J i k j k hij le_rfl).f n = 0
  rw [totalMap_degreeMap,totalMap_degreeMap,degreeMap_comp _ _ _ _ _ _ _ _ (by
    intro p h h'; unfold active at *; omega)]
  apply HomologicalComplex₂.total.hom_ext (K := band J i j) (c₁₂ := upN)
  intro q p h
  rw [in_degreeMap,bandMapAt,maskedHom_off _ (by unfold active; omega),zero_comp,comp_zero]

def bandSequence (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (bandTotalMap J i j i k le_rfl hjk) (bandTotalMap J i k j k hij le_rfl)
    (bandSequence_zero J i j k hij hjk)

def bandSplit (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) (n : ℕ) :
    ((bandSequence J i j k hij hjk).map (eval C upN n)).Splitting where
  r := degreeMap J i k i j n
  s := degreeMap J j k i k n
  f_r := by
    change (bandTotalMap J i j i k le_rfl hjk).f n ≫ _ = _
    rw [totalMap_degreeMap,degreeMap_comp _ _ _ _ _ _ _ _ (by
      intro p h h'; unfold active at *; omega),degreeMap_id]
    rfl
  s_g := by
    change _ ≫ (bandTotalMap J i k j k hij le_rfl).f n = _
    rw [totalMap_degreeMap,degreeMap_comp _ _ _ _ _ _ _ _ (by
      intro p h h'; unfold active at *; omega),degreeMap_id]
    rfl
  id := by
    change degreeMap J i k i j n ≫ (bandTotalMap J i j i k le_rfl hjk).f n +
      (bandTotalMap J i k j k hij le_rfl).f n ≫ degreeMap J j k i k n = 𝟙 _
    rw [totalMap_degreeMap,totalMap_degreeMap]
    apply HomologicalComplex₂.total.hom_ext (K := band J i k) (c₁₂ := upN)
    intro q p hp
    change _ = _ ≫ 𝟙 ((band J i k).total upN |>.X n)
    rw [comp_id,Preadditive.comp_add, in_degreeMap_assoc,in_degreeMap,
      in_degreeMap_assoc,in_degreeMap]
    by_cases hl : active i j p
    · have ht : active i k p := by unfold active at *; omega
      have hr : ¬active j k p := by unfold active at *; omega
      simp [bandMapAt,maskedHom,hl,ht,hr]
    · by_cases hr : active j k p
      · have ht : active i k p := by unfold active at *; omega
        simp [bandMapAt,maskedHom,hl,ht,hr]
      · have ht : ¬active i k p := by unfold active at *; omega
        exact (maskedZero _ ht).eq_of_src _ _

theorem bandSequenceExact (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
    (bandSequence J i j k hij hjk).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun n => (bandSplit J i j k hij hjk n).shortExact)

open CategoryTheory.ComposableArrows

abbrev upZ := ComplexShape.up ℤ
abbrev natExtend := ComplexShape.embeddingUpNat
abbrev extensionFunctor := natExtend.extendFunctor C

/-- The band functor into actual integer cochain complexes, extended by
zero in negative degrees to use the full long exact homology sequence. -/
def bands : ComposableArrows ℤ 1 ⥤ CochainComplex C ℕ where
  obj D := bandTotal J (D.obj 0) (D.obj 1)
  map {D E} f := bandTotalMap J (D.obj 0) (D.obj 1) (E.obj 0) (E.obj 1)
    (leOfHom (f.app 0)) (leOfHom (f.app 1))
  map_id D := bandTotalMap_id _ _ _
  map_comp f g := (bandTotalMap_comp _ _ _ _ _ _ _ _ _ _ _).symm

def bandsZ : ComposableArrows ℤ 1 ⥤ CochainComplex C ℤ := bands J ⋙ extensionFunctor (C := C)

/-- Extend a true short exact sequence of nonnegative complexes by zero. -/
lemma extendShortExact (S : ShortComplex (CochainComplex C ℕ)) (hS : S.ShortExact) :
    (S.map (extensionFunctor (C := C))).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  by_cases h : 0 ≤ n
  · obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le h
    have hEq : natExtend.f i = n := hi.symm
    let e₁ := S.X₁.extendXIso natExtend hEq
    let e₂ := S.X₂.extendXIso natExtend hEq
    let e₃ := S.X₃.extendXIso natExtend hEq
    let e : ((S.map (extensionFunctor (C := C))).map (eval C upZ n)) ≅ (S.map (eval C upN i)) :=
      ShortComplex.isoMk e₁ e₂ e₃
        (by change e₁.hom ≫ S.f.f i = (extendMap S.f natExtend).f n ≫ e₂.hom
            rw [extendMap_f _ _ hEq]; simp [e₁,e₂])
        (by change e₂.hom ≫ S.g.f i = (extendMap S.g natExtend).f n ≫ e₃.hom
            rw [extendMap_f _ _ hEq]; simp [e₂,e₃])
    exact (ShortComplex.shortExact_iff_of_iso e).2 ((shortExact_iff_degreewise_shortExact _).1 hS i)
  · have hnone : ∀ i : ℕ, natExtend.f i ≠ n := by
      intro i hi
      change (i:ℤ)=n at hi
      omega
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · exact ShortComplex.exact_of_isZero_X₂ _ (S.X₂.isZero_extend_X natExtend n hnone)
    · exact (S.X₁.isZero_extend_X natExtend n hnone).mono _
    · exact (S.X₃.isZero_extend_X natExtend n hnone).epi _

def bandsSequence (D : ComposableArrows ℤ 2) : ShortComplex (CochainComplex C ℤ) :=
  (bandSequence J (D.obj 0) (D.obj 1) (D.obj 2) (leOfHom (D.map' 0 1))
    (leOfHom (D.map' 1 2))).map (extensionFunctor (C := C))

lemma bandsSequenceExact (D : ComposableArrows ℤ 2) : (bandsSequence J D).ShortExact :=
  extendShortExact _ (bandSequenceExact _ _ _ _ _ _)

def bandsSequenceNat (D : ComposableArrows ℤ 2) : ShortComplex (CochainComplex C ℕ) :=
  bandSequence J (D.obj 0) (D.obj 1) (D.obj 2) (leOfHom (D.map' 0 1)) (leOfHom (D.map' 1 2))

def bandsSequenceMapNat {D E : ComposableArrows ℤ 2} (f : D ⟶ E) :
    bandsSequenceNat J D ⟶ bandsSequenceNat J E where
  τ₁ := bandTotalMap J (D.obj 0) (D.obj 1) (E.obj 0) (E.obj 1) (leOfHom (f.app 0)) (leOfHom (f.app 1))
  τ₂ := bandTotalMap J (D.obj 0) (D.obj 2) (E.obj 0) (E.obj 2) (leOfHom (f.app 0)) (leOfHom (f.app 2))
  τ₃ := bandTotalMap J (D.obj 1) (D.obj 2) (E.obj 1) (E.obj 2) (leOfHom (f.app 1)) (leOfHom (f.app 2))
  comm₁₂ := by
    change _ ≫ bandTotalMap J (E.obj 0) (E.obj 1) (E.obj 0) (E.obj 2) le_rfl _ =
      bandTotalMap J (D.obj 0) (D.obj 1) (D.obj 0) (D.obj 2) le_rfl _ ≫ _
    rw [bandTotalMap_comp,bandTotalMap_comp]
  comm₂₃ := by
    change _ ≫ bandTotalMap J (E.obj 0) (E.obj 2) (E.obj 1) (E.obj 2) _ le_rfl =
      bandTotalMap J (D.obj 0) (D.obj 2) (D.obj 1) (D.obj 2) _ le_rfl ≫ _
    rw [bandTotalMap_comp,bandTotalMap_comp]

def bandsSequenceMap {D E : ComposableArrows ℤ 2} (f : D ⟶ E) :
    bandsSequence J D ⟶ bandsSequence J E :=
  (extensionFunctor (C := C)).mapShortComplex.map (bandsSequenceMapNat J f)

/-- Naturality of the actual homology connecting morphisms follows by
constructing the genuine morphism of the two snake diagrams. -/
def bandSnakeMap {D E : ComposableArrows ℤ 2} (f : D ⟶ E) (n n' : ℤ) (hn : n+1=n') :
    HomologicalComplex.HomologySequence.snakeInput (bandsSequenceExact J D) n n' hn ⟶
      HomologicalComplex.HomologySequence.snakeInput (bandsSequenceExact J E) n n' hn where
  f₀ := (homologyFunctor C upZ n).mapShortComplex.map (bandsSequenceMap J f)
  f₁ := (opcyclesFunctor C upZ n).mapShortComplex.map (bandsSequenceMap J f)
  f₂ := (cyclesFunctor C upZ n').mapShortComplex.map (bandsSequenceMap J f)
  f₃ := (homologyFunctor C upZ n').mapShortComplex.map (bandsSequenceMap J f)
  comm₀₁ := by
    ext <;> apply (natTransHomologyι C upZ n).naturality
  comm₁₂ := by
    ext <;> apply (natTransOpCyclesToCycles C upZ n n').naturality
  comm₂₃ := by
    ext <;> apply (natTransHomologyπ C upZ n').naturality

/-- The true spectral object of the finite-band quotients of the signed
total complex. The three exactness axioms are actual long exact homology,
not formal assumptions of a spectral sequence. -/
def spectralObject : Abelian.SpectralObject C ℤ where
  H n := bandsZ J ⋙ homologyFunctor C upZ n
  δ' n n' hn :=
    { app D := (bandsSequenceExact J D).δ n n' hn
      naturality D E f := (ShortComplex.SnakeInput.naturality_δ (bandSnakeMap J f n n' hn)).symm }
  exact₁' n n' hn D := ((bandsSequenceExact J D).homology_exact₁ n n' hn).exact_toComposableArrows
  exact₂' n D := ((bandsSequenceExact J D).homology_exact₂ n).exact_toComposableArrows
  exact₃' n n' hn D := ((bandsSequenceExact J D).homology_exact₃ n n' hn).exact_toComposableArrows


/-- Cohomological differential of bidegree (r,1-r). -/
def pageShape (r : ℤ) : ComplexShape (ℤ × ℤ) := ComplexShape.up' (r,1-r)

/-- Integer-indexed pages give both predecessor and successor at every
bidegree, even at the boundary of the first quadrant. -/
def pageData : Abelian.SpectralObject.SpectralSequenceDataCore ℤ pageShape 1 where
  deg z := z.1+z.2
  i₀ r z _ := -z.1-r
  i₁ z := -z.1-1
  i₂ z := -z.1
  i₃ r z _ := -z.1+r-1
  le₀₁ r z hr := by omega
  le₁₂ z := by omega
  le₂₃ r z hr := by omega
  hc r z z' h _ := by
    change z + (r,1-r) = z' at h
    obtain rfl := h.symm
    change z.1+z.2+1=(z.1+r)+(z.2+(1-r))
    omega
  hc₀₂ r z z' h _ := by
    change z + (r,1-r) = z' at h
    obtain rfl := h.symm
    change -z.1-r= -(z.1+r)
    omega
  hc₁₃ r z z' h _ := by
    change z + (r,1-r) = z' at h
    obtain rfl := h.symm
    change -z.1-1= -(z.1+r)+r-1
    omega
  antitone_i₀ r r' z _ h := by omega
  monotone_i₃ r r' z _ h := by omega
  i₀_prev r r' z z' h hrr' _ := by
    change z + (r,1-r) = z' at h
    obtain rfl := h.symm
    change -z.1-r'= -(z.1+r)-1
    omega
  i₃_next r r' z z' h hrr' _ := by
    change z + (r,1-r) = z' at h
    obtain rfl := h.symm
    change -(z.1+r)+r'-1= -z.1
    omega

abbrev Page (r : ℤ) (hr : 1≤r) :=
  Abelian.SpectralObject.SpectralSequence.page (spectralObject J) pageData r hr

def previous (r : ℤ) (z : ℤ×ℤ) : ℤ×ℤ := (z.1-r,z.2-(1-r))
def following (r : ℤ) (z : ℤ×ℤ) : ℤ×ℤ := (z.1+r,z.2+(1-r))

lemma previous_rel (r : ℤ) (z : ℤ×ℤ) : (pageShape r).Rel (previous r z) z := by
  change (z.1-r+r,z.2-(1-r)+(1-r)) = z
  exact Prod.ext (by omega) (by omega)

lemma following_rel (r : ℤ) (z : ℤ×ℤ) : (pageShape r).Rel z (following r z) := rfl

/-- True homology comparison E_r -> E_(r+1) derived from the exact
couple, with no assumption of page stabilization or of desired pages. -/
def nextPageIso (r : ℤ) (hr : 1≤r) (z : ℤ×ℤ) :
    (Page J r hr).homology z ≅ (Page J (r+1) (by omega)).X z := by
  let U := spectralObject J
  let a := previous r z
  let b := following r z
  have ha : (pageShape r).Rel a z := previous_rel r z
  have hb : (pageShape r).Rel z b := following_rel r z
  let n := pageData.deg z
  let e := Abelian.SpectralObject.SpectralSequence.shortComplexIso U pageData r hr a z b ha hb
    (n-2) (n-1) n (n+1) (n+2) (by omega) (by omega) (by omega) (by omega) rfl
  let h' := ShortComplex.homologyMapIso e
  refine (Page J r hr).homologyIsoSc' a z b
    ((pageShape r).prev_eq' ha) ((pageShape r).next_eq' hb) ≪≫ h' ≪≫ ?_
  -- Enlarge the two outer endpoints by one filtration step.
  let f₂₃ : pageData.i₁ b ⟶ pageData.i₃ r b := homOfLE (by
    dsimp [pageData,b,following]; omega)
  let f₅₆ : pageData.i₀ r a ⟶ pageData.i₂ a := homOfLE (by
    dsimp [pageData,a,previous]; omega)
  refine U.dHomologyIso _ _ _ _ _ _ _ f₂₃ (Subsingleton.elim _ _)
    f₅₆ (Subsingleton.elim _ _) (n-2) (n-1) n (n+1) (n+2)
    (by omega) (by omega) (by omega) (by omega) ≪≫ ?_
  exact (Abelian.SpectralObject.SpectralSequence.pageXIso U pageData (r+1)
    (by omega) z (pageData.i₁ b) (pageData.i₃ r b) (pageData.i₀ r a) (pageData.i₂ a)
    (by dsimp [pageData,b,following]; omega)
    (by dsimp [pageData,b,following]; omega)
    (by dsimp [pageData,a,previous]; omega)
    (by dsimp [pageData,a,previous]; omega)
    (n-1) n (n+1) rfl (by omega) (by omega)).symm

def actualSpectralSequence : CategoryTheory.SpectralSequence C pageShape 1 where
  page := Page J
  iso r r' z h hr := by
    subst r'
    exact nextPageIso J r hr z


lemma bandTotalZero (i j : ℤ) (n : ℕ)
    (h : ∀ p : ℕ, p≤n → ¬active i j p) : IsZero ((bandTotal J i j).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex₂.total.hom_ext (K := band J i j) (c₁₂ := upN)
  intro q p hp
  have hpn : p≤n := by change q+p=n at hp; omega
  exact (maskedZero _ (h p hpn)).eq_of_src _ _

lemma layerHomologyZero (p q : ℤ) (hout : p < 0 ∨ q < 0) :
    IsZero (((bandTotal J (-p-1) (-p)).extend natExtend).homology (p+q)) := by
  let H := (bandTotal J (-p-1) (-p)).extend natExtend
  have h0 : IsZero (H.X (p+q)) := by
    by_cases hn : 0 ≤ p+q
    · obtain ⟨n,hn'⟩ := Int.eq_ofNat_of_zero_le hn
      have heq : natExtend.f n = p+q := hn'.symm
      refine IsZero.of_iso ?_ ((bandTotal J (-p-1) (-p)).extendXIso natExtend heq)
      apply bandTotalZero
      intro t ht h
      unfold active at h
      omega
    · apply isZero_extend_X
      intro i hi
      change (i:ℤ)=p+q at hi
      omega
  exact ShortComplex.isZero_homology_of_isZero_X₂ (S:=H.sc (p+q)) h0

lemma page_first_quadrant (r : ℤ) (hr : 1≤r) (p q : ℤ) (hout : p<0 ∨ q<0) :
    IsZero ((Page J r hr).X (p,q)) := by
  change IsZero ((spectralObject J).E
    (homOfLE (pageData.le₀₁ r (p,q))) (homOfLE (pageData.le₁₂ (p,q)))
    (homOfLE (pageData.le₂₃ r (p,q))) (p+q-1) (p+q) (p+q+1))
  exact (spectralObject J).isZero_E_of_isZero_H _ _ _ _ _ _
    (layerHomologyZero J p q hout) (by omega) (by omega)

/-- The initial page is the actual cohomology of the single-layer band.
The outer bands are identities at r=1. -/
def firstPageLayerIso (p q : ℤ) :
    (Page J 1 le_rfl).X (p,q) ≅
      ((bandTotal J (-p-1) (-p)).extend natExtend).homology (p+q) := by
  let U := spectralObject J
  let f : (-p-1 : ℤ) ⟶ -p := homOfLE (by omega)
  let e := U.EIsoH f (p+q-1) (p+q) (p+q+1)
  change (Page J 1 le_rfl).X (p,q) ≅ (U.H (p+q)).obj (mk₁ f)
  exact (Abelian.SpectralObject.SpectralSequence.pageXIso U pageData 1 le_rfl
    (p,q) (-p-1) (-p-1) (-p) (-p) rfl rfl rfl (by dsimp [pageData]; omega)
    (p+q-1) (p+q) (p+q+1) rfl) ≪≫ e



abbrev layer (p : ℕ) := band J (-((p+1:ℕ):ℤ)) (-(p:ℤ))
abbrev shiftBy (p : ℕ) := ComplexShape.embeddingUp'Add (1:ℕ) p
abbrev shiftedRow (p : ℕ) := (J.flip.X p).extend (shiftBy p)

lemma layer_active (p t : ℕ) : active (-((p+1:ℕ):ℤ)) (-(p:ℤ)) t ↔ t=p := by
  unfold active
  omega

def layerKeep (p q : ℕ) : ((layer J p).X q).X p ≅ (J.flip.X p).X q :=
  keptIso _ ((layer_active p p).2 rfl)

open Classical in
/-- On each retained summand the projection to the shifted row is the
actual identity with the extension isomorphism; all other summands are zero. -/
def layerProjection (p n : ℕ) : ((layer J p).total upN).X n ⟶ (shiftedRow J p).X n :=
  (layer J p).totalDesc (fun q t h =>
    if htp : t=p then
      by subst t
         exact (layerKeep J p q).hom ≫ ((J.flip.X p).extendXIso (shiftBy p) (show q+p=n from h)).inv
    else 0)


@[reassoc]
lemma layerProjection_retained (p q n : ℕ) (h : q+p=n) :
    (layer J p).ιTotal upN q p n h ≫ layerProjection J p n =
      (layerKeep J p q).hom ≫ ((J.flip.X p).extendXIso (shiftBy p) h).inv := by
  rw [layerProjection,HomologicalComplex₂.ι_totalDesc]
  simp

lemma layerProjection_off (p q t n : ℕ) (h : q+t=n) (ht : t≠p) :
    (layer J p).ιTotal upN q t n h ≫ layerProjection J p n = 0 :=
  (maskedZero _ (mt (layer_active p t).1 ht)).eq_of_src _ _

open Classical in
def layerInclusion (p n : ℕ) : (shiftedRow J p).X n ⟶ ((layer J p).total upN).X n :=
  if h : p≤n then
    ((J.flip.X p).extendXIso (shiftBy p) (show n-p+p=n by omega)).hom ≫
      (layerKeep J p (n-p)).inv ≫ (layer J p).ιTotal upN (n-p) p n (by change n-p+p=n; omega)
  else 0

lemma layerInclusion_eq (p q n : ℕ) (h : q+p=n) :
    layerInclusion J p n = ((J.flip.X p).extendXIso (shiftBy p) h).hom ≫
      (layerKeep J p q).inv ≫ (layer J p).ιTotal upN q p n h := by
  have hp : p≤n := by omega
  rw [layerInclusion,dif_pos hp]
  obtain rfl : n-p=q := by omega
  rfl

def layerDegreeIso (p n : ℕ) :
    ((layer J p).total upN).X n ≅ (shiftedRow J p).X n where
  hom := layerProjection J p n
  inv := layerInclusion J p n
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext (K:=layer J p) (c₁₂:=upN)
    intro q t h
    change q+t=n at h
    by_cases ht : t=p
    · subst t
      rw [comp_id,layerProjection_retained_assoc J p q n h,layerInclusion_eq J p q n h]
      simp
    · exact (maskedZero _ (mt (layer_active p t).1 ht)).eq_of_src _ _
  inv_hom_id := by
    by_cases h : p≤n
    · have hn : n-p+p=n := by omega
      rw [layerInclusion_eq J p (n-p) n hn,assoc,assoc,layerProjection_retained J p (n-p) n hn]
      simp
    · have hz : IsZero ((shiftedRow J p).X n) := (J.flip.X p).isZero_extend_X (shiftBy p) n (by
        intro i hi
        change i+p=n at hi
        omega)
      exact hz.eq_of_src _ _

/-- Actual horizontal row identified with the one-layer total, shifted
in cochain degree by the sum index p. -/
def layerShiftIso (p : ℕ) : (layer J p).total upN ≅ shiftedRow J p :=
  HomologicalComplex.Hom.isoOfComponents (layerDegreeIso J p) (by
    intro n n' h
    obtain rfl : n+1=n' := h
    apply HomologicalComplex₂.total.hom_ext (K:=layer J p) (c₁₂:=upN)
    intro q t ht
    change q+t=n at ht
    by_cases hp : t=p
    · subst t
      change (layer J p).ιTotal upN q p n ht ≫
        (layerProjection J p n ≫ (shiftedRow J p).d n (n+1)) =
        (layer J p).ιTotal upN q p n ht ≫
          (((layer J p).total upN).d n (n+1) ≫ layerProjection J p (n+1))
      rw [← assoc,layerProjection_retained J p q n ht,← assoc,
        totalSigned (layer J p) n q p ht, Preadditive.add_comp]
      have hz : ((layer J p).X q).d p (p+1) = 0 :=
        maskedHom_off _ (by intro h; have := (layer_active p (p+1)).1 h.2; omega)
      rw [hz,zero_comp,smul_zero,zero_comp,add_zero]
      rw [Category.assoc ((layer J p).d q (q+1) |>.f p),layerProjection_retained J p (q+1) (n+1) (by omega)]
      change _ = bandH J (-((p+1:ℕ):ℤ)) (-(p:ℤ)) q (q+1) p ≫ _
      rw [bandH,maskedHom_kept _ ((layer_active p p).2 rfl) ((layer_active p p).2 rfl)]
      rw [(J.flip.X p).extend_d_eq (shiftBy p) ht (show (q+1)+p=n+1 by omega)]
      simp [layerKeep]
    · exact (maskedZero _ (mt (layer_active p t).1 hp)).eq_of_src _ _)


abbrev intLayer (p : ℕ) := ((layer J p).total upN).extend natExtend


def layerHomologyIsoAt (p q : ℕ) (m : ℤ) (hm : ((q+p:ℕ):ℤ)=m) :
    (intLayer J p).homology m ≅ (J.flip.X p).homology q :=
  ((layer J p).total upN).extendHomologyIso natExtend hm ≪≫
    homologyMapIso (layerShiftIso J p) (q+p) ≪≫ (J.flip.X p).extendHomologyIso (shiftBy p) rfl

def layerCyclesIsoAt (p q : ℕ) (m : ℤ) (hm : ((q+p:ℕ):ℤ)=m) :
    (intLayer J p).cycles m ≅ (J.flip.X p).cycles q :=
  ((layer J p).total upN).extendCyclesIso natExtend hm ≪≫
    cyclesMapIso (layerShiftIso J p) (q+p) ≪≫ (J.flip.X p).extendCyclesIso (shiftBy p) rfl

abbrev layerHomologyIso (p q : ℕ) := layerHomologyIsoAt J p q ((p:ℤ)+(q:ℤ)) (by omega)
abbrev layerCyclesIso (p q : ℕ) := layerCyclesIsoAt J p q ((p:ℤ)+(q:ℤ)) (by omega)

lemma layerHomologyIso_π (p q : ℕ) (m : ℤ) (hm : ((q+p:ℕ):ℤ)=m) :
    (layerCyclesIsoAt J p q m hm).inv ≫ (intLayer J p).homologyπ m =
      (J.flip.X p).homologyπ q ≫ (layerHomologyIsoAt J p q m hm).inv := by
  simp [layerCyclesIsoAt,layerHomologyIsoAt,homologyMapIso,cyclesMapIso]

/-- Inclusion with explicit diagonal index, keeping all transports
within the actual coproduct and extension isomorphism. -/
def intBandInclusionAt (i j : ℤ) (q p n : ℕ) (m : ℤ) (h : active i j p)
    (hn : q+p=n) (hm : (n:ℤ)=m) :
    (J.X q).X p ⟶ ((bandTotal J i j).extend natExtend).X m :=
  (keptIso _ h).inv ≫ (band J i j).ιTotal upN q p n hn ≫
    ((bandTotal J i j).extendXIso natExtend hm).inv

abbrev intBandInclusion (i j : ℤ) (q p : ℕ) (h : active i j p) :=
  intBandInclusionAt J i j q p (q+p) ((p:ℤ)+(q:ℤ)) h rfl (by omega)

@[reassoc]
lemma layerCyclesIso_i (p q n : ℕ) (m : ℤ) (hn : q+p=n) (hm : (n:ℤ)=m) :
    (layerCyclesIsoAt J p q m (by omega)).inv ≫ (intLayer J p).iCycles m =
      (J.flip.X p).iCycles q ≫ intBandInclusionAt J (-((p+1:ℕ):ℤ)) (-(p:ℤ)) q p n m
        ((layer_active p p).2 rfl) hn hm := by
  subst n
  change (layerCyclesIsoAt J p q m hm).inv ≫ (((layer J p).total upN).extend natExtend).iCycles m = _
  simp [layerCyclesIsoAt,cyclesMapIso,layerShiftIso,layerDegreeIso,layerInclusion_eq J p q (q+p) rfl,
    intBandInclusionAt,layerKeep]
  rfl

abbrev intBand (i j : ℤ) := (bandTotal J i j).extend natExtend

def intBandMap (i j i2 j2 : ℤ) (hi : i ≤ i2) (hj : j ≤ j2) :
    intBand J i j ⟶ intBand J i2 j2 :=
  extendMap (bandTotalMap J i j i2 j2 hi hj) natExtend

lemma intBandInclusion_map (i j i2 j2 : ℤ) (hi : i ≤ i2) (hj : j ≤ j2)
    (q p n : ℕ) (m : ℤ) (hn : q+p=n) (hm : (n:ℤ)=m)
    (h : active i j p) (h' : active i2 j2 p) :
    intBandInclusionAt J i j q p n m h hn hm ≫ (intBandMap J i j i2 j2 hi hj).f m =
      intBandInclusionAt J i2 j2 q p n m h' hn hm := by
  unfold intBandInclusionAt intBandMap
  rw [extendMap_f _ _ hm]
  simp only [assoc,Iso.inv_hom_id_assoc]
  rw [totalMap_degreeMap,in_degreeMap_assoc,bandMapAt,maskedHom_kept _ h h']
  simp

/-- On an adjacent two-layer band the differential on the lower layer
is exactly the horizontal part plus the signed vertical part. -/
lemma intBandInclusion_d (i j : ℤ) (q p n : ℕ) (m : ℤ)
    (hn : q+p=n) (hm : (n:ℤ)=m) (h : active i j p) (h' : active i j (p+1)) :
    intBandInclusionAt J i j q p n m h hn hm ≫ (intBand J i j).d m (m+1) =
      ((J.d q (q+1)).f p ≫
        intBandInclusionAt J i j (q+1) p (n+1) (m+1) h (by omega) (by omega)) +
      ((-1:ℤˣ)^q) • ((J.X q).d p (p+1) ≫
        intBandInclusionAt J i j q (p+1) (n+1) (m+1) h' (by omega) (by omega)) := by
  have h1 : ((n+1:ℕ):ℤ)=m+1 := by omega
  unfold intBandInclusionAt
  rw [(bandTotal J i j).extend_d_eq natExtend hm h1]
  simp only [assoc,Iso.inv_hom_id_assoc]
  dsimp only [bandTotal]
  rw [totalSigned_assoc (band J i j) n q p hn]
  simp only [Preadditive.comp_add,Preadditive.add_comp]
  change _ = _
  simp [band,bandH,bandV,maskedHom,h,h',assoc,Linear.comp_units_smul,Linear.units_smul_comp]


/-- The connecting map of the two-layer exact sequence agrees on
cohomology with the signed, genuine vertical cochain map. -/
def adjacentBands (p : ℕ) : ShortComplex (CochainComplex C ℤ) :=
  bandsSequence J (mk₂ (homOfLE (show -((p+1+1:ℕ):ℤ) ≤ -((p+1:ℕ):ℤ) by omega))
    (homOfLE (show -((p+1:ℕ):ℤ) ≤ -(p:ℤ) by omega)))

lemma adjacentBandsExact (p : ℕ) : (adjacentBands J p).ShortExact :=
  bandsSequenceExact J _

lemma adjacentBands_f (p : ℕ) :
    (adjacentBands J p).f = intBandMap J (-((p+1+1:ℕ):ℤ)) (-((p+1:ℕ):ℤ))
      (-((p+1+1:ℕ):ℤ)) (-(p:ℤ)) le_rfl (by omega) := rfl

lemma adjacentBands_g (p : ℕ) :
    (adjacentBands J p).g = intBandMap J (-((p+1+1:ℕ):ℤ)) (-(p:ℤ))
      (-((p+1:ℕ):ℤ)) (-(p:ℤ)) (by omega) le_rfl := rfl

lemma signedVerticalConnecting (p q : ℕ) (m : ℤ) (hm : ((q+p:ℕ):ℤ)=m) :
    (layerHomologyIsoAt J p q m hm).inv ≫
      (adjacentBandsExact J p).δ m (m+1) rfl ≫
      (layerHomologyIsoAt J (p+1) q (m+1) (by omega)).hom =
      ((-1:ℤˣ)^q) • homologyMap (J.flip.d p (p+1)) q := by
  let n := q+p
  let S := adjacentBands J p
  have hS := adjacentBandsExact J p
  let R := J.flip.X p
  let R' := J.flip.X (p+1)
  let v := J.flip.d p (p+1)
  have h0 : active (-((p+1:ℕ):ℤ)) (-(p:ℤ)) p := (layer_active p p).2 rfl
  have h1 : active (-((p+1+1:ℕ):ℤ)) (-((p+1:ℕ):ℤ)) (p+1) := by unfold active; omega
  have h2 : active (-((p+1+1:ℕ):ℤ)) (-(p:ℤ)) p := by unfold active; omega
  have h3 : active (-((p+1+1:ℕ):ℤ)) (-(p:ℤ)) (p+1) := by unfold active; omega
  let c₃ : R.cycles q ⟶ S.X₃.cycles m := (layerCyclesIsoAt J p q m hm).inv
  let c₁ : R.cycles q ⟶ S.X₁.cycles (m+1) :=
    ((-1:ℤˣ)^q) • (cyclesMap v q ≫ (layerCyclesIsoAt J (p+1) q (m+1) (by omega)).inv)
  let x₂ : R.cycles q ⟶ S.X₂.X m :=
    R.iCycles q ≫ intBandInclusionAt J (-((p+1+1:ℕ):ℤ)) (-(p:ℤ)) q p n m h2 rfl hm
  have hx₂ : x₂ ≫ S.g.f m = c₃ ≫ S.X₃.iCycles m := by
    change x₂ ≫ (adjacentBands J p).g.f m = _
    rw [adjacentBands_g]
    dsimp [x₂,c₃]
    rw [assoc,intBandInclusion_map]
    exact (layerCyclesIso_i J p q n m rfl hm).symm
  have hx₁ : c₁ ≫ S.X₁.iCycles (m+1) ≫ S.f.f (m+1) = x₂ ≫ S.X₂.d m (m+1) := by
    change _ = x₂ ≫ (intBand J (-((p+1+1:ℕ):ℤ)) (-(p:ℤ))).d m (m+1)
    dsimp only [c₁,x₂,S]
    change _ ≫ (intLayer J (p+1)).iCycles (m+1) ≫ (adjacentBands J p).f.f (m+1) =
      (R.iCycles q ≫ intBandInclusionAt J _ _ q p n m h2 rfl hm) ≫
        (intBand J (-((p+1+1:ℕ):ℤ)) (-(p:ℤ))).d m (m+1)
    rw [Linear.units_smul_comp,assoc,layerCyclesIso_i_assoc J (p+1) q (n+1) (m+1) (by omega) (by omega),
      adjacentBands_f,intBandInclusion_map]
    rw [cyclesMap_i_assoc,assoc (R.iCycles q),intBandInclusion_d J _ _ q p n m rfl hm h2 h3,
      Preadditive.comp_add,Linear.comp_units_smul]
    have hz : R.iCycles q ≫ ((J.d q (q+1)).f p) = 0 :=
      R.iCycles_d q (q+1)
    rw [reassoc_of% hz,zero_comp,zero_add]
    rfl
  let x₃ := c₃ ≫ S.X₃.homologyπ m
  let y₂ := x₂ ≫ S.X₂.pOpcycles m
  have h₂ : y₂ ≫ opcyclesMap S.g m = x₃ ≫ S.X₃.homologyι m := by
    simp only [y₂,x₃,assoc,p_opcyclesMap,homology_π_ι,← reassoc_of% hx₂]
  have h₁ : c₁ ≫ cyclesMap S.f (m+1) = y₂ ≫ S.X₂.opcyclesToCycles m (m+1) := by
    apply (cancel_mono (S.X₂.iCycles (m+1))).mp
    simp only [assoc,cyclesMap_i,y₂,opcyclesToCycles_iCycles,p_fromOpcycles]
    exact hx₁
  have hδ := hS.δ_eq' m (m+1) rfl x₃ y₂ c₁ h₂ h₁
  apply (cancel_epi (R.homologyπ q)).mp
  rw [← assoc,← layerHomologyIso_π J p q m hm]
  rw [← assoc]
  change ((x₃ ≫ hS.δ m (m+1) rfl) ≫ _) = _
  rw [hδ]
  change (c₁ ≫ (intLayer J (p+1)).homologyπ (m+1)) ≫ _ = _
  dsimp [c₁]
  rw [Linear.units_smul_comp,assoc,layerHomologyIso_π J (p+1) q (m+1) (by omega),
    Linear.units_smul_comp]
  simp [Linear.comp_units_smul,homologyπ_naturality,v]



def firstPageBandIsoThree (p q : ℕ) (m₀ m m₂ : ℤ)
    (h₀ : m₀+1=m) (h₂ : m+1=m₂) (hm : ((q+p:ℕ):ℤ)=m) :
    (Page J 1 le_rfl).X ((p:ℤ),(q:ℤ)) ≅
      (intLayer J p).homology m := by
  let U := spectralObject J
  let f : (-((p+1:ℕ):ℤ)) ⟶ -(p:ℤ) := homOfLE (by omega)
  exact (Abelian.SpectralObject.SpectralSequence.pageXIso U pageData 1 le_rfl
    ((p:ℤ),(q:ℤ)) (-((p+1:ℕ):ℤ)) (-((p+1:ℕ):ℤ)) (-(p:ℤ)) (-(p:ℤ))
    (by dsimp [pageData]; omega) (by dsimp [pageData]; omega) rfl (by dsimp [pageData]; omega)
    m₀ m m₂ (by dsimp [pageData]; omega) h₀ h₂) ≪≫ U.EIsoH f m₀ m m₂ h₀ h₂

def firstPageBandIsoAt (p q : ℕ) (m : ℤ) (hm : ((q+p:ℕ):ℤ)=m) :=
  firstPageBandIsoThree J p q (m-1) m (m+1) (by omega) (by omega) hm

lemma firstPageBandIsoAt_eq (p q : ℕ) (m₀ m m₂ : ℤ) (h₀ : m₀+1=m) (h₂ : m+1=m₂)
    (hm : ((q+p:ℕ):ℤ)=m) :
    firstPageBandIsoAt J p q m hm = firstPageBandIsoThree J p q m₀ m m₂ h₀ h₂ hm := by
  obtain rfl : m₀=m-1 := by omega
  obtain rfl : m₂=m+1 := h₂.symm
  rfl

/-- A true first-page object is the horizontal homology of the actual row. -/
def firstPageRowIsoAt (p q : ℕ) (m : ℤ) (hm : ((q+p:ℕ):ℤ)=m) :
    (Page J 1 le_rfl).X ((p:ℤ),(q:ℤ)) ≅ (J.flip.X p).homology q :=
  firstPageBandIsoAt J p q m hm ≪≫ layerHomologyIsoAt J p q m hm

abbrev firstPageRowIso (p q : ℕ) :=
  firstPageRowIsoAt J p q ((p:ℤ)+(q:ℤ)) (by omega)

/-- The actual page-one differential is the connecting map of the two
adjacent layers, not a freely chosen differential. -/
@[reassoc]
lemma firstPage_d_band (p q : ℕ) (m : ℤ) (hm : ((q+p:ℕ):ℤ)=m) :
    (Page J 1 le_rfl).d ((p:ℤ),(q:ℤ)) (((p+1:ℕ):ℤ),(q:ℤ)) ≫
      (firstPageBandIsoAt J (p+1) q (m+1) (by omega)).hom =
    (firstPageBandIsoAt J p q m hm).hom ≫ (adjacentBandsExact J p).δ m (m+1) rfl := by
  let U := spectralObject J
  let f : (-((p+1+1:ℕ):ℤ)) ⟶ -((p+1:ℕ):ℤ) := homOfLE (by omega)
  let g : (-((p+1:ℕ):ℤ)) ⟶ -(p:ℤ) := homOfLE (by omega)
  have hrel : (pageShape 1).Rel ((p:ℤ),(q:ℤ)) (((p+1:ℕ):ℤ),(q:ℤ)) := by
    change ((p:ℤ)+1,(q:ℤ)+(1-1)) = (((p+1:ℕ):ℤ),(q:ℤ))
    exact Prod.ext (by omega) (by omega)
  have hd := Abelian.SpectralObject.SpectralSequence.pageD_eq U pageData 1 le_rfl
    ((p:ℤ),(q:ℤ)) (((p+1:ℕ):ℤ),(q:ℤ)) hrel
    (𝟙 _) f (𝟙 _) g (𝟙 _)
    (by dsimp [pageData]; omega) (by dsimp [pageData]; omega)
    (by dsimp [pageData]; omega) (by dsimp [pageData]; omega)
    rfl (by dsimp [pageData]; omega)
    (m-1) m (m+1) (m+2) (by dsimp [pageData]; omega) (by omega) (by omega) (by omega)
  change Abelian.SpectralObject.SpectralSequence.pageD U pageData 1 _ _ le_rfl ≫ _ = _
  let e₁ := Abelian.SpectralObject.SpectralSequence.pageXIso U pageData 1 le_rfl
    ((p:ℤ),(q:ℤ)) (-((p+1:ℕ):ℤ)) (-((p+1:ℕ):ℤ)) (-(p:ℤ)) (-(p:ℤ))
    (by dsimp [pageData]; omega) (by dsimp [pageData]; omega) rfl (by dsimp [pageData]; omega)
    (m-1) m (m+1) (by dsimp [pageData]; omega) (by omega) (by omega)
  let e₂ := Abelian.SpectralObject.SpectralSequence.pageXIso U pageData 1 le_rfl
    (((p+1:ℕ):ℤ),(q:ℤ)) (-((p+1+1:ℕ):ℤ)) (-((p+1+1:ℕ):ℤ)) (-((p+1:ℕ):ℤ)) (-((p+1:ℕ):ℤ))
    (by dsimp [pageData]; omega) (by dsimp [pageData]; omega) rfl (by dsimp [pageData]; omega)
    m (m+1) (m+2) (by dsimp [pageData]; omega) (by omega) (by omega)
  rw [hd,firstPageBandIsoAt_eq J (p+1) q m (m+1) (m+2) (by omega) (by omega)]
  change (e₁.hom ≫ U.d (𝟙 _) f (𝟙 _) g (𝟙 _) (m-1) m (m+1) (m+2) ≫ e₂.inv) ≫
      (e₂.hom ≫ (U.EIsoH f m (m+1) (m+2)).hom) =
    (e₁.hom ≫ (U.EIsoH g (m-1) m (m+1)).hom) ≫ U.δ f g m (m+1) rfl
  simp only [assoc,Iso.inv_hom_id_assoc]
  rw [U.d_EIsoH_hom f g (m-1) m (m+1) (m+2) (by omega) (by omega) (by omega)]

lemma firstPage_d_row (p q : ℕ) :
    (firstPageRowIso J p q).inv ≫
      (Page J 1 le_rfl).d ((p:ℤ),(q:ℤ)) (((p+1:ℕ):ℤ),(q:ℤ)) ≫
      (firstPageRowIso J (p+1) q).hom =
      ((-1:ℤˣ)^q) • homologyMap (J.flip.d p (p+1)) q := by
  let m := (p:ℤ)+(q:ℤ)
  have hm : ((q+p:ℕ):ℤ)=m := by omega
  have hm' : ((q+(p+1):ℕ):ℤ)=m+1 := by omega
  have hEq (t t' : ℤ) (ht : ((q+(p+1):ℕ):ℤ)=t) (ht' : ((q+(p+1):ℕ):ℤ)=t') :
      firstPageRowIsoAt J (p+1) q t ht = firstPageRowIsoAt J (p+1) q t' ht' := by
    obtain rfl : t=t' := ht.symm.trans ht'
    rfl
  change (firstPageRowIsoAt J p q m hm).inv ≫ _ ≫
    (firstPageRowIsoAt J (p+1) q (((p+1:ℕ):ℤ)+(q:ℤ)) (by omega)).hom = _
  rw [hEq _ (m+1) _ hm']
  simp only [firstPageRowIsoAt,Iso.trans_inv,Iso.trans_hom,assoc]
  rw [firstPage_d_band_assoc J p q m hm,Iso.inv_hom_id_assoc]
  exact signedVerticalConnecting J p q m hm


/-- The vertical cochain complex of actual row cohomology. -/
abbrev rowCohomology (q : ℕ) : CochainComplex C ℕ :=
  ((homologyFunctor C upN q).mapHomologicalComplex upN).obj J.flip

/-- Restriction of the actual first page to fixed horizontal cochain degree. -/
def pageOneAxis (q : ℕ) : CochainComplex C ℤ where
  X p := (Page J 1 le_rfl).X (p,(q:ℤ))
  d p p' := (Page J 1 le_rfl).d (p,(q:ℤ)) (p',(q:ℤ))
  shape p p' h := (Page J 1 le_rfl).shape _ _ (by
    intro hr
    change (p+1,(q:ℤ)+(1-1))=(p',(q:ℤ)) at hr
    exact h (congrArg Prod.fst hr))
  d_comp_d' p p' p'' _ _ := (Page J 1 le_rfl).d_comp_d _ _ _

/-- The scalar sign is removed by multiplying the p-th component by
((-1)^q)^p, an actual unit multiple of its isomorphism. -/
def pageAxisComponentNat (q p : ℕ) :
    (pageOneAxis J q).X (p:ℤ) ≅ ((rowCohomology J q).extend natExtend).X (p:ℤ) :=
  (((-1:ℤˣ)^q)^p) • (firstPageRowIso J p q ≪≫
    ((rowCohomology J q).extendXIso natExtend (show natExtend.f p=(p:ℤ) from rfl)).symm)

open Classical in
def pageAxisComponent (q : ℕ) (p : ℤ) :
    (pageOneAxis J q).X p ≅ ((rowCohomology J q).extend natExtend).X p :=
  if hp : 0≤p then
    by
      have h := Int.toNat_of_nonneg hp
      exact eqToIso (congrArg (pageOneAxis J q).X h.symm) ≪≫
        pageAxisComponentNat J q p.toNat ≪≫ eqToIso (congrArg ((rowCohomology J q).extend natExtend).X h)
  else IsZero.iso (page_first_quadrant J 1 le_rfl p (q:ℤ) (Or.inl (by omega)))
    ((rowCohomology J q).isZero_extend_X natExtend p (by
      intro a ha; change (a:ℤ)=p at ha; omega))

lemma pageAxisComponent_nat (q p : ℕ) :
    pageAxisComponent J q (p:ℤ) = pageAxisComponentNat J q p := by
  simp [pageAxisComponent]

/-- A true chain isomorphism from each first-page axis to the twice
read cohomology complex. This accounts for the sign in the differential. -/
def pageAxisIso (q : ℕ) : pageOneAxis J q ≅ (rowCohomology J q).extend natExtend :=
  HomologicalComplex.Hom.isoOfComponents (pageAxisComponent J q) (by
    intro i j h
    obtain rfl : i+1=j := h
    by_cases hi : 0 ≤ i
    case pos =>
      obtain ⟨p, hp₀⟩ := Int.eq_ofNat_of_zero_le hi
      subst i
      have hp : (p:ℤ)+1=((p+1:ℕ):ℤ) := by omega
      change (pageAxisComponent J q (p:ℤ)).hom ≫
        ((rowCohomology J q).extend natExtend).d (p:ℤ) ((p+1:ℕ):ℤ) =
        (Page J 1 le_rfl).d ((p:ℤ),(q:ℤ)) (((p+1:ℕ):ℤ),(q:ℤ)) ≫ (pageAxisComponent J q ((p+1:ℕ):ℤ)).hom
      rw [pageAxisComponent_nat,pageAxisComponent_nat]
      have hd := firstPage_d_row J p q
      have hd' := congrArg (fun x => (firstPageRowIso J p q).hom ≫ x) hd
      simp only [← assoc,Iso.hom_inv_id,id_comp] at hd'
      dsimp [pageAxisComponentNat]
      rw [(rowCohomology J q).extend_d_eq natExtend (show natExtend.f p=(p:ℤ) from rfl)
        (show natExtend.f (p+1)=(p:ℤ)+1 from rfl)]
      simp only [Preadditive.smul_iso_hom,Linear.units_smul_comp,Linear.comp_units_smul,assoc,Iso.inv_hom_id_assoc]
      change _ = (((-1:ℤˣ)^q)^(p+1)) •
        ((Page J 1 le_rfl).d ((p:ℤ),(q:ℤ)) (((p+1:ℕ):ℤ),(q:ℤ)) ≫
          (firstPageRowIso J (p+1) q).hom ≫ _)
      rw [← assoc (Page J 1 le_rfl |>.d ((p:ℤ),(q:ℤ)) (((p+1:ℕ):ℤ),(q:ℤ))),hd',Linear.comp_units_smul,Linear.units_smul_comp,pow_succ,smul_smul]
      have hs : ((-1:ℤˣ)^q)*((-1:ℤˣ)^q)=1 := by
        rw [← mul_pow]; norm_num
      rw [mul_assoc,hs,mul_one,assoc]
      rfl
    case neg => exact (page_first_quadrant J 1 le_rfl i (q:ℤ) (Or.inl (by omega))).eq_of_src _ _)

/-- At any bidegree the first page has the same short complex as its
constant-q axis. -/
def pageAxisHomologyIso (p : ℤ) (q : ℕ) :
    (Page J 1 le_rfl).homology (p,(q:ℤ)) ≅ (pageOneAxis J q).homology p := by
  let a : ℤ×ℤ := (p-1,(q:ℤ))
  let b : ℤ×ℤ := (p+1,(q:ℤ))
  have ha : (pageShape 1).Rel a (p,(q:ℤ)) := by
    change (p-1+1,(q:ℤ)+(1-1))=(p,(q:ℤ))
    exact Prod.ext (by omega) (by omega)
  have hb : (pageShape 1).Rel (p,(q:ℤ)) b := by
    change (p+1,(q:ℤ)+(1-1))=(p+1,(q:ℤ)); simp
  have ha' : upZ.Rel (p-1) p := by change p-1+1=p; omega
  have hb' : upZ.Rel p (p+1) := rfl
  exact (Page J 1 le_rfl).homologyIsoSc' a _ b ((pageShape 1).prev_eq' ha)
    ((pageShape 1).next_eq' hb) ≪≫
      ShortComplex.homologyMapIso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [pageOneAxis,a]) (by simp [pageOneAxis,b])) ≪≫
      ((pageOneAxis J q).homologyIsoSc' (p-1) p (p+1) (upZ.prev_eq' ha') (upZ.next_eq' hb')).symm

/-- The actual second page, constructed from the spectral object,
is the iterated horizontal-then-vertical homology. -/
def secondPageRowIso (p q : ℕ) :
    (Page J 2 (by norm_num)).X ((p:ℤ),(q:ℤ)) ≅ (rowCohomology J q).homology p :=
  (nextPageIso J 1 le_rfl ((p:ℤ),(q:ℤ))).symm ≪≫
    pageAxisHomologyIso J (p:ℤ) q ≪≫ homologyMapIso (pageAxisIso J q) (p:ℤ) ≪≫
      (rowCohomology J q).extendHomologyIso natExtend rfl

/-- A finite bound for stability at any bidegree, proved using actual
first-quadrant vanishing. This is an isomorphism with the next page, not
yet an identification of the stable page with an abutment quotient. -/
def stablePageIso (p q r : ℤ) (hr : 1≤r) (hp : p<r) (hq : q+1<r) :
    (Page J r hr).X (p,q) ≅ (Page J (r+1) (by omega)).X (p,q) := by
  let z := (p,q)
  let a := previous r z
  let b := following r z
  have ha : (pageShape r).Rel a z := previous_rel r z
  have hb : (pageShape r).Rel z b := following_rel r z
  let Q := (Page J r hr).sc' a z b
  have hA : IsZero Q.X₁ := page_first_quadrant J r hr (p-r) (q-(1-r)) (Or.inl (by omega))
  have hB : IsZero Q.X₃ := page_first_quadrant J r hr (p+r) (q+(1-r)) (Or.inr (by omega))
  let e := (ShortComplex.HomologyData.ofZeros Q (hA.eq_of_src Q.f 0) (hB.eq_of_tgt Q.g 0)).left.homologyIso
  exact e.symm ≪≫ ((Page J r hr).homologyIsoSc' a z b
    ((pageShape r).prev_eq' ha) ((pageShape r).next_eq' hb)).symm ≪≫ nextPageIso J r hr z


/-- Every page is the image of the natural band-to-band map, using the
actual kernel and cokernel factors of the spectral object. -/
def pageImageIso (r : ℤ) (hr : 1≤r) (z : ℤ×ℤ) :
    (Page J r hr).X z ≅ Limits.image
      ((spectralObject J).H (pageData.deg z) |>.map
        (homMk₁ (homOfLE (pageData.le₀₁ r z)) (homOfLE (pageData.le₂₃ r z)) (Subsingleton.elim _ _)
          : mk₁ (homOfLE (show pageData.i₀ r z ≤ pageData.i₂ z from le_trans (pageData.le₀₁ r z) (pageData.le₁₂ z))) ⟶
            mk₁ (homOfLE (show pageData.i₁ z ≤ pageData.i₃ r z from le_trans (pageData.le₁₂ z) (pageData.le₂₃ r z))))) := by
  let U := spectralObject J
  let a := homOfLE (pageData.le₀₁ r z)
  let b := homOfLE (pageData.le₁₂ z)
  let c := homOfLE (pageData.le₂₃ r z)
  let n := pageData.deg z
  let ab : pageData.i₀ r z ⟶ pageData.i₂ z := a≫b
  let bc : pageData.i₁ z ⟶ pageData.i₃ r z := b≫c
  let e := U.toCycles a b ab rfl n ≫ U.πE a b c (n-1) n (n+1)
  let m := U.ιE a b c (n-1) n (n+1) ≫ U.fromOpcycles b c bc rfl n
  haveI : Epi e := by dsimp [e]; infer_instance
  haveI : StrongEpi e := strongEpi_of_epi e
  haveI : Mono m := by dsimp [m]; infer_instance
  refine Limits.image.isoStrongEpiMono e m ?_
  dsimp [e,m]
  rw [assoc,U.πE_ιE_assoc a b c (n-1) n (n+1) (by omega) (by omega),U.toCycles_i_assoc,U.p_fromOpcycles,← Functor.map_comp]
  congr 1


/-- Two band masks agreeing on the finite diagonal have inverse
degreewise maps even if the reverse arrow is not a chain map. -/
def degreeAgreementIso (i j i2 j2 : ℤ) (n : ℕ)
    (h : ∀ p : ℕ, p≤n → (active i j p ↔ active i2 j2 p)) :
    (bandTotal J i j).X n ≅ (bandTotal J i2 j2).X n where
  hom := degreeMap J i j i2 j2 n
  inv := degreeMap J i2 j2 i j n
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext (K:=band J i j) (c₁₂:=upN)
    intro q p hn
    change q+p=n at hn
    rw [in_degreeMap_assoc,in_degreeMap,← assoc,bandMapAt,bandMapAt,
      maskedHom_comp _ _ _ _ _ (fun hp _ => (h p (by omega)).1 hp),comp_id,maskedHom_id]
    change 𝟙 ((band J i j).X q |>.X p) ≫ _ = _ ≫ 𝟙 ((band J i j).total upN |>.X n)
    rw [id_comp,comp_id]
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext (K:=band J i2 j2) (c₁₂:=upN)
    intro q p hn
    change q+p=n at hn
    rw [in_degreeMap_assoc,in_degreeMap,← assoc,bandMapAt,bandMapAt,
      maskedHom_comp _ _ _ _ _ (fun hp _ => (h p (by omega)).2 hp),comp_id,maskedHom_id]
    change 𝟙 ((band J i2 j2).X q |>.X p) ≫ _ = _ ≫ 𝟙 ((band J i2 j2).total upN |>.X n)
    rw [id_comp,comp_id]

lemma bandMapDegreeIsIso (i j i2 j2 : ℤ) (hi : i ≤ i2) (hj : j ≤ j2) (n : ℕ)
    (h : ∀ p : ℕ, p≤n → (active i j p ↔ active i2 j2 p)) :
    IsIso ((bandTotalMap J i j i2 j2 hi hj).f n) := by
  rw [totalMap_degreeMap]
  exact (degreeAgreementIso J i j i2 j2 n h).isIso_hom

lemma intBandMapDegreeIsIso (i j i2 j2 : ℤ) (hi : i ≤ i2) (hj : j ≤ j2) (n : ℤ)
    (h : ∀ p : ℕ, (p:ℤ)≤n → (active i j p ↔ active i2 j2 p)) :
    IsIso ((intBandMap J i j i2 j2 hi hj).f n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le hn
    subst n
    haveI := bandMapDegreeIsIso J i j i2 j2 hi hj t (fun p hp => h p (by omega))
    unfold intBandMap
    rw [extendMap_f _ _ (show natExtend.f t=(t:ℤ) from rfl)]
    infer_instance
  · have he : ∀ t : ℕ, natExtend.f t ≠ n := by intro t ht; change (t:ℤ)=n at ht; omega
    let e := ((bandTotal J i j).isZero_extend_X natExtend n he).iso
      ((bandTotal J i2 j2).isZero_extend_X natExtend n he)
    have hEq : (intBandMap J i j i2 j2 hi hj).f n = e.hom :=
      ((bandTotal J i j).isZero_extend_X natExtend n he).eq_of_src _ _
    rw [hEq]
    infer_instance

/-- A band map is an isomorphism on actual cohomology at any degree
whose three relevant diagonals agree. -/
lemma bandMapHomologyIsIso (i j i2 j2 : ℤ) (hi : i ≤ i2) (hj : j ≤ j2) (n : ℤ)
    (h : ∀ p : ℕ, (p:ℤ)≤n+1 → (active i j p ↔ active i2 j2 p)) :
    IsIso (homologyMap (intBandMap J i j i2 j2 hi hj) n) := by
  let φ := (shortComplexFunctor C upZ n).map (intBandMap J i j i2 j2 hi hj)
  have hp : upZ.prev n=n-1 := upZ.prev_eq' (show upZ.Rel (n-1) n by change n-1+1=n; omega)
  have hn : upZ.next n=n+1 := upZ.next_eq' (show upZ.Rel n (n+1) from rfl)
  haveI : IsIso φ.τ₁ := intBandMapDegreeIsIso J i j i2 j2 hi hj (upZ.prev n) (by
    rw [hp]; intro p hp'; exact h p (by omega))
  haveI : IsIso φ.τ₂ := intBandMapDegreeIsIso J i j i2 j2 hi hj n (fun p hp' => h p (by omega))
  haveI : IsIso φ.τ₃ := intBandMapDegreeIsIso J i j i2 j2 hi hj (upZ.next n) (by
    rw [hn]; exact h)
  haveI : IsIso φ := ShortComplex.isIso_of_isIso φ
  change IsIso (ShortComplex.homologyMap φ)
  infer_instance


open Classical in
def projectionAt (l : ℤ) (q p : ℕ) : (J.X q).X p ⟶ bandX J l 0 q p :=
  if h : active l 0 p then (keptIso _ h).inv else 0

/-- Projection of the actual total to the finite upper-cut band. -/
def fullProjection (l : ℤ) : J ⟶ band J l 0 :=
  HomologicalComplex₂.homMk (fun qp => projectionAt J l qp.1 qp.2)
    (by
      intro q q' p _
      change projectionAt J l q p ≫ bandH J l 0 q q' p =
        (J.d q q').f p ≫ projectionAt J l q' p
      by_cases h : active l 0 p <;> simp [projectionAt,bandH,maskedHom,h])
    (by
      intro q p p' hp
      change p+1=p' at hp
      change projectionAt J l q p ≫ bandV J l 0 q p p' =
        (J.X q).d p p' ≫ projectionAt J l q p'
      by_cases h' : active l 0 p'
      · have h : active l 0 p := by unfold active at *; omega
        simp [projectionAt,bandV,maskedHom,h,h']
      · by_cases h : active l 0 p <;> simp [projectionAt,bandV,maskedHom,h,h'])

abbrev totalProjection (l : ℤ) := total.map (fullProjection J l) upN

open Classical in
def totalProjectionInverseAt (l : ℤ) (n : ℕ) :
    (bandTotal J l 0).X n ⟶ (J.total upN).X n :=
  (band J l 0).totalDesc (fun q p h =>
    if hp : active l 0 p then (keptIso _ hp).hom ≫ J.ιTotal upN q p n h else 0)

lemma totalProjectionDegreeIsIso (l : ℤ) (n : ℕ) (hn : (n:ℤ) < -l) :
    IsIso ((totalProjection J l).f n) := by
  let inv := totalProjectionInverseAt J l n
  refine ⟨inv, ?_, ?_⟩
  · apply HomologicalComplex₂.total.hom_ext (K:=J) (c₁₂:=upN)
    intro q p h
    change q+p=n at h
    have hp : active l 0 p := by unfold active; omega
    rw [ιTotal_map_assoc]
    change projectionAt J l q p ≫ _ ≫ inv = _
    dsimp [inv,totalProjectionInverseAt]
    rw [ι_totalDesc,dif_pos hp]
    simp [projectionAt,hp]
  · apply HomologicalComplex₂.total.hom_ext (K:=band J l 0) (c₁₂:=upN)
    intro q p h
    change q+p=n at h
    have hp : active l 0 p := by unfold active; omega
    change _ ≫ inv ≫ _ = _
    dsimp [inv,totalProjectionInverseAt]
    rw [ι_totalDesc_assoc,dif_pos hp,assoc,ιTotal_map]
    change _ ≫ projectionAt J l q p ≫ _ = _
    simp [projectionAt,hp]

lemma intTotalProjectionDegreeIsIso (l : ℤ) (n : ℤ) (hn : n < -l) :
    IsIso ((extendMap (totalProjection J l) natExtend).f n) := by
  by_cases hp : 0 ≤ n
  · obtain ⟨t,ht⟩ := Int.eq_ofNat_of_zero_le hp
    subst n
    haveI := totalProjectionDegreeIsIso J l t hn
    rw [extendMap_f _ _ (show natExtend.f t=(t:ℤ) from rfl)]
    infer_instance
  · have he : ∀ t : ℕ, natExtend.f t ≠ n := by intro t ht; change (t:ℤ)=n at ht; omega
    let e := ((J.total upN).isZero_extend_X natExtend n he).iso
      ((bandTotal J l 0).isZero_extend_X natExtend n he)
    have hEq : (extendMap (totalProjection J l) natExtend).f n = e.hom :=
      ((J.total upN).isZero_extend_X natExtend n he).eq_of_src _ _
    rw [hEq]
    infer_instance

/-- Only finitely many layers can contribute in degree n and the
adjacent degrees; the projection from the actual total is a true
cohomology isomorphism for every sufficiently large finite cut. -/
def totalCutHomologyIso (l n : ℤ) (hl : n+1 < -l) :
    ((J.total upN).extend natExtend).homology n ≅ (intBand J l 0).homology n := by
  let φ := extendMap (totalProjection J l) natExtend
  let ψ := (shortComplexFunctor C upZ n).map φ
  have hp : upZ.prev n=n-1 := upZ.prev_eq' (show upZ.Rel (n-1) n by change n-1+1=n; omega)
  have hn : upZ.next n=n+1 := upZ.next_eq' (show upZ.Rel n (n+1) from rfl)
  haveI : IsIso ψ.τ₁ := intTotalProjectionDegreeIsIso J l (upZ.prev n) (by rw [hp]; omega)
  haveI : IsIso ψ.τ₂ := intTotalProjectionDegreeIsIso J l n (by omega)
  haveI : IsIso ψ.τ₃ := intTotalProjectionDegreeIsIso J l (upZ.next n) (by rw [hn]; exact hl)
  haveI : IsIso ψ := ShortComplex.isIso_of_isIso ψ
  exact asIso (ShortComplex.homologyMap ψ)


abbrev HBand (n a b : ℤ) := (intBand J a b).homology n
abbrev HBandMap (n a b a2 b2 : ℤ) (ha : a ≤ a2) (hb : b ≤ b2) :=
  homologyMap (intBandMap J a b a2 b2 ha hb) n

lemma HBandMap_comp (n a b a2 b2 a3 b3 : ℤ)
    (ha : a ≤ a2) (hb : b ≤ b2) (ha2 : a2 ≤ a3) (hb2 : b2 ≤ b3) :
    HBandMap J n a b a2 b2 ha hb ≫ HBandMap J n a2 b2 a3 b3 ha2 hb2 =
      HBandMap J n a b a3 b3 (ha.trans ha2) (hb.trans hb2) := by
  rw [← homologyMap_comp]
  unfold intBandMap
  rw [← extendMap_comp,bandTotalMap_comp]
  rfl

/-- Each large-page term is isomorphic to the image taken between a
fixed, sufficiently large upper-cut subcomplex and the appropriate
quotient. Both cut comparisons are genuine cohomology isomorphisms. -/
def stableBandImageIso (n p r : ℤ) (hr : n+2≤r) (hp : 0≤p) (hpn : p≤n) :
    (Page J r (by omega)).X (p,n-p) ≅
      Limits.image (HBandMap J n (-n-2) (-p) (-p-1) 0 (by omega) (by omega)) := by
  let a := HBandMap J n (-p-r) (-p) (-n-2) (-p) (by omega) le_rfl
  let b := HBandMap J n (-p-1) 0 (-p-1) (-p+r-1) le_rfl (by omega)
  let g := HBandMap J n (-n-2) (-p) (-p-1) 0 (by omega) (by omega)
  let f := HBandMap J n (-p-r) (-p) (-p-1) (-p+r-1) (by omega) (by omega)
  haveI : IsIso a := bandMapHomologyIsIso J _ _ _ _ _ _ n (by
    intro t ht; unfold active; omega)
  haveI : IsIso b := bandMapHomologyIsIso J _ _ _ _ _ _ n (by
    intro t ht; unfold active; omega)
  have hcomp : a ≫ g ≫ b = f := by
    dsimp [a,g,b,f]
    rw [← assoc,HBandMap_comp,HBandMap_comp]
  have hpage : pageData.deg (p,n-p)=n := by dsimp [pageData]; omega
  let e := pageImageIso J r (by omega) (p,n-p)
  refine ?_ ≪≫ (Limits.image.eqToIso hcomp.symm) ≪≫
    (asIso (Limits.image.preComp a (g≫b))) ≪≫ (Limits.image.compIso g b).symm
  -- Passing to the common representative of the total degree changes
  -- no band map or endpoint.
  let m := pageData.deg (p,n-p)
  have em : m=n := hpage
  have e' : (Page J r (by omega)).X (p,n-p) ≅
      Limits.image (HBandMap J m (-p-r) (-p) (-p-1) (-p+r-1) (by omega) (by omega)) := e
  exact e' ≪≫ eqToIso (congrArg (fun t => Limits.image (HBandMap J t (-p-r) (-p) (-p-1) (-p+r-1) (by omega) (by omega))) em)


/-- The descending filtration, indexed by t=-p, consists of actual
images in the cohomology of the same finite cut. -/
def filtrationObject (n t : ℤ) (ht : t≤0) :
    C := Limits.image (HBandMap J n (-n-2) t (-n-2) 0 le_rfl ht)

def filtrationInclusion (n t s : ℤ) (hts : t ≤ s) (hs : s≤0) :
    filtrationObject J n t (hts.trans hs) ⟶ filtrationObject J n s hs :=
  Limits.image.eqToHom (HBandMap_comp J n (-n-2) t (-n-2) s (-n-2) 0
    le_rfl hts le_rfl hs).symm ≫ Limits.image.preComp
      (HBandMap J n (-n-2) t (-n-2) s le_rfl hts) (HBandMap J n (-n-2) s (-n-2) 0 le_rfl hs)

instance filtrationInclusionMono (n t s : ℤ) (hts : t ≤ s) (hs : s≤0) :
    Mono (filtrationInclusion J n t s hts hs) := by
  unfold filtrationInclusion
  infer_instance


lemma filtrationInclusion_comm (n t s : ℤ) (hts : t ≤ s) (hs : s≤0) :
    filtrationInclusion J n t s hts hs ≫ Limits.image.ι (HBandMap J n (-n-2) s (-n-2) 0 le_rfl hs) =
      Limits.image.ι (HBandMap J n (-n-2) t (-n-2) 0 le_rfl (hts.trans hs)) := by
  unfold filtrationInclusion
  simp only [assoc,Limits.image.preComp_ι]
  exact (Limits.image.eq_fac (HBandMap_comp J n (-n-2) t (-n-2) s (-n-2) 0 le_rfl hts le_rfl hs).symm).symm

/-- General abelian categorical image-quotient computation, using
the actual exact pair (k,h), not an assumption of the desired quotient. -/
def quotientImageIso {U V T Q : C} (k : U ⟶ T) (g : V ⟶ T) (h : T ⟶ Q)
    (hk : k≫h=0) (hex : (ShortComplex.mk k h hk).Exact)
    (u : Limits.image k ⟶ Limits.image g)
    (hu : u ≫ Limits.image.ι g = Limits.image.ι k) :
    cokernel u ≅ Limits.image (g≫h) := by
  let w := Limits.image.ι g ≫ h
  have hw : u≫w=0 := by
    rw [← assoc,hu,← cancel_epi (factorThruImage k),comp_zero,Limits.image.fac_assoc,hk]
  let S := ShortComplex.mk u w hw
  have he : S.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    have hx' : (x ≫ Limits.image.ι g) ≫ h = 0 := by simpa [S,w,assoc] using hx
    obtain ⟨A',π,hπ,y,hy⟩ := hex.exact_up_to_refinements (x≫Limits.image.ι g) hx'
    refine ⟨A',π,hπ,y≫factorThruImage k,?_⟩
    change π≫x = (y≫factorThruImage k)≫u
    apply (cancel_mono (Limits.image.ι g)).mp
    rw [assoc,assoc,hu,assoc,Limits.image.fac]
    exact hy
  let e := factorThruImage g ≫ cokernel.π u
  let m := cokernel.desc u w hw
  haveI : Epi e := by dsimp [e]; infer_instance
  haveI : StrongEpi e := strongEpi_of_epi e
  haveI : Mono m := S.exact_iff_mono_cokernel_desc.1 he
  refine Limits.image.isoStrongEpiMono e m ?_
  simp [e,m,w,assoc]

/-- The large page is the actual associated graded of the finite
filtration of the cut total cohomology. -/
def stableAssociatedGradedIso (n p r : ℤ) (hr : n+2≤r) (hp : 0≤p) (hpn : p≤n) :
    (Page J r (by omega)).X (p,n-p) ≅
      cokernel (filtrationInclusion J n (-p-1) (-p) (by omega) (by omega)) := by
  let l := -n-2
  let k := HBandMap J n l (-p-1) l 0 le_rfl (by omega)
  let g := HBandMap J n l (-p) l 0 le_rfl (by omega)
  let h := HBandMap J n l 0 (-p-1) 0 (by omega) le_rfl
  let u := filtrationInclusion J n (-p-1) (-p) (by omega) (by omega)
  let S := bandsSequence J (mk₂ (homOfLE (show l ≤ -p-1 by omega)) (homOfLE (show -p-1 ≤ (0:ℤ) by omega)))
  have hS : S.ShortExact := bandsSequenceExact J _
  have hk : k≫h=0 := by
    change homologyMap S.f n ≫ homologyMap S.g n=0
    rw [← homologyMap_comp,S.zero,homologyMap_zero]
  have hex : (ShortComplex.mk k h hk).Exact := hS.homology_exact₂ n
  let e := quotientImageIso k g h hk hex u (filtrationInclusion_comm J n (-p-1) (-p) (by omega) (by omega))
  have hc : g≫h=HBandMap J n l (-p) (-p-1) 0 (by omega) (by omega) := by dsimp [g,h]; rw [HBandMap_comp]
  exact stableBandImageIso J n p r hr hp hpn ≪≫ Limits.image.eqToIso hc.symm ≪≫ e.symm


lemma HBandMap_id (n i j : ℤ) : HBandMap J n i j i j le_rfl le_rfl = 𝟙 _ := by
  unfold HBandMap intBandMap
  rw [bandTotalMap_id,extendMap_id,homologyMap_id]

/-- The zeroth filtration step is all of the actual cut's cohomology. -/
def filtrationTopIso (n : ℤ) :
    filtrationObject J n 0 le_rfl ≅ (intBand J (-n-2) 0).homology n := by
  haveI : IsIso (HBandMap J n (-n-2) 0 (-n-2) 0 le_rfl le_rfl) := by rw [HBandMap_id]; infer_instance
  exact Limits.imageMonoIsoSource _

lemma filtrationZero (n : ℕ) (t : ℤ) (ht : t < -(n:ℤ)) :
    IsZero (filtrationObject J (n:ℤ) t (by omega)) := by
  have hz : IsZero (HBand J (n:ℤ) (-(n:ℤ)-2) t) := by
    have hterm : IsZero ((intBand J (-(n:ℤ)-2) t).X (n:ℤ)) := by
      refine IsZero.of_iso ?_ ((bandTotal J (-(n:ℤ)-2) t).extendXIso natExtend
        (show natExtend.f n=(n:ℤ) from rfl))
      apply bandTotalZero
      intro p hp h
      unfold active at h
      omega
    exact ShortComplex.isZero_homology_of_isZero_X₂ (S:=(intBand J (-(n:ℤ)-2) t).sc (n:ℤ)) hterm
  exact IsZero.of_epi (factorThruImage _) hz

/-- If an associated graded is zero, its actual monomorphism between
successive filtration image objects is also epi, hence an iso. -/
lemma filtrationInclusionIsoOfZero (n t s : ℤ) (hts : t≤s) (hs : s≤0)
    (h : IsZero (cokernel (filtrationInclusion J n t s hts hs))) :
    IsIso (filtrationInclusion J n t s hts hs) := by
  haveI := Preadditive.epi_of_isZero_cokernel _ h
  exact isIso_of_mono_of_epi _

section AxisCollapse
variable (hz : ∀ p q : ℤ, q≠0 → IsZero ((Page J 2 (by norm_num)).X (p,q)))
include hz

/-- Collapse of the pages when they are supported on q=0: no other
bidegree can have an incoming or outgoing differential for r≥2.
The result is actual page-to-page isomorphisms. -/
lemma collapsedPageZero (r : ℕ) (hr : 2≤r) (p q : ℤ) (hq : q≠0) :
    IsZero ((Page J (r:ℤ) (by omega)).X (p,q)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r+1=2
    · obtain rfl : r=1 := by omega
      exact hz p q hq
    · have hr' : 2≤r := by omega
      have h := ih hr'
      let P := Page J (r:ℤ) (by omega)
      have hz' : IsZero (P.homology (p,q)) :=
        ShortComplex.isZero_homology_of_isZero_X₂ (S:=P.sc (p,q)) h
      exact IsZero.of_iso hz' (nextPageIso J (r:ℤ) (by omega) (p,q)).symm

def collapsedNextIso (r : ℕ) (hr : 2≤r) (p : ℤ) :
    (Page J (r:ℤ) (by omega)).X (p,0) ≅ (Page J ((r+1:ℕ):ℤ) (by omega)).X (p,0) := by
  let z := (p,(0:ℤ))
  let a := previous (r:ℤ) z
  let b := following (r:ℤ) z
  have ha : (pageShape r).Rel a z := previous_rel r z
  have hb : (pageShape r).Rel z b := following_rel r z
  let P := Page J (r:ℤ) (by omega)
  let Q := P.sc' a z b
  have hA : IsZero Q.X₁ := collapsedPageZero J hz r hr a.1 a.2 (by dsimp [a,previous,z]; omega)
  have hB : IsZero Q.X₃ := collapsedPageZero J hz r hr b.1 b.2 (by dsimp [b,following,z]; omega)
  let e := (ShortComplex.HomologyData.ofZeros Q (hA.eq_of_src Q.f 0) (hB.eq_of_tgt Q.g 0)).left.homologyIso
  exact e.symm ≪≫ (P.homologyIsoSc' a z b ((pageShape r).prev_eq' ha)
    ((pageShape r).next_eq' hb)).symm ≪≫ nextPageIso J (r:ℤ) (by omega) z

def collapsedPageIso (r : ℕ) (hr : 2≤r) (p : ℤ) :
    (Page J 2 (by norm_num)).X (p,0) ≅ (Page J (r:ℤ) (by omega)).X (p,0) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r+1=2
    · obtain rfl : r=1 := by omega
      exact Iso.refl _
    · have hr' : 2≤r := by omega
      exact ih hr' ≪≫ collapsedNextIso J hz r hr' p

/-- For fixed n, every filtration step from p=0 up to p=n
is actually isomorphic to the top one by collapse away from q=0. -/
def collapsedFiltrationIso (n p : ℕ) (hp : p≤n) :
    filtrationObject J (n:ℤ) (-(p:ℤ)) (by omega) ≅
      filtrationObject J (n:ℤ) 0 le_rfl := by
  induction p with
  | zero => exact Iso.refl _
  | succ p ih =>
    have hz' : IsZero ((Page J ((n+2:ℕ):ℤ) (by omega)).X ((p:ℤ),((n:ℤ)-(p:ℤ)))) :=
      collapsedPageZero J hz (n+2) (by omega) p ((n:ℤ)-(p:ℤ)) (by omega)
    let e := stableAssociatedGradedIso J (n:ℤ) (p:ℤ) ((n+2:ℕ):ℤ) (by omega) (by omega) (by omega)
    have hz'' := IsZero.of_iso hz' e.symm
    have ht : -(p:ℤ)-1 ≤ -(p:ℤ) := by omega
    have hs : -(p:ℤ) ≤ 0 := by omega
    let u := filtrationInclusion J (n:ℤ) (-(p:ℤ)-1) (-(p:ℤ)) ht hs
    haveI : IsIso u := filtrationInclusionIsoOfZero J (n:ℤ) (-(p:ℤ)-1) (-(p:ℤ)) ht hs hz''
    let i := asIso u
    have hneg : -((p+1:ℕ):ℤ)=-(p:ℤ)-1 := by omega
    have hobj (t1 t2 : ℤ) (h1 : t1≤0) (h2 : t2≤0) (hq : t1=t2) :
        filtrationObject J (n:ℤ) t1 h1 = filtrationObject J (n:ℤ) t2 h2 := by subst t2; rfl
    exact eqToIso (hobj _ _ (by omega) (by omega) hneg) ≪≫ i ≪≫ ih (by omega)

/-- The stable survivor in total degree n is the full cohomology:
the next step is zero, the other successive steps are isomorphic.
This is an actual convergence/absence-of-extension theorem. -/
def collapsedAbutmentIso (n : ℕ) :
    (Page J 2 (by norm_num)).X ((n:ℤ),0) ≅ (J.total upN).homology n := by
  let u := filtrationInclusion J (n:ℤ) (-(n:ℤ)-1) (-(n:ℤ)) (by omega) (by omega)
  have hz' : IsZero (filtrationObject J (n:ℤ) (-(n:ℤ)-1) (by omega)) :=
    filtrationZero J n (-(n:ℤ)-1) (by omega)
  have hu : u=0 := hz'.eq_of_src _ _
  let e := stableAssociatedGradedIso J (n:ℤ) (n:ℤ) ((n+2:ℕ):ℤ) (by omega) (by omega) le_rfl
  let e' := collapsedPageIso J hz (n+2) (by omega) (n:ℤ)
  have ee : (Page J ((n+2:ℕ):ℤ) (by omega)).X ((n:ℤ),0) =
      (Page J ((n+2:ℕ):ℤ) (by omega)).X ((n:ℤ),(n:ℤ)-(n:ℤ)) := by rw [sub_self]
  refine e' ≪≫ eqToIso ee ≪≫ e ≪≫ ?_
  change cokernel u ≅ _
  haveI : IsIso (cokernel.π u) := by
    rw [hu]
    infer_instance
  exact (asIso (cokernel.π u)).symm ≪≫ collapsedFiltrationIso J hz n n le_rfl ≪≫
    filtrationTopIso J (n:ℤ) ≪≫ (totalCutHomologyIso J (-(n:ℤ)-2) (n:ℤ) (by omega)).symm ≪≫
      (J.total upN).extendHomologyIso natExtend rfl

end AxisCollapse

end Band

section DerivedReadings
open MathLibrary.HomologicalAlgebra.CartanEilenbergConstruction
variable {A B D : Type*} [Category A] [Abelian A] [EnoughInjectives A]
  [Category B] [Abelian B] [EnoughInjectives B] [Category D] [Abelian D]
  (F : A ⥤ B) [F.Additive] (G : B ⥤ D) [G.Additive]
  {X : A} (I : InjectiveResolution X)

abbrev mappedResolution : CochainComplex B ℕ := (F.mapHomologicalComplex upN).obj I.cocomplex
abbrev chosenEnds := endResolutions (mappedResolution F I)

/-- The actual bicomplex obtained by applying G to the constructed CE resolution. -/
def mappedCE : Bi D := ((G.mapHomologicalComplex upN).mapHomologicalComplex upN).obj
  (bicomplex (mappedResolution F I) (chosenEnds F I))

/-- The genuine spectral sequence of the CE bicomplex. -/
def CESpectralSequence : CategoryTheory.SpectralSequence D pageShape 1 :=
  actualSpectralSequence (mappedCE F G I)

def firstReading (p q : ℕ) : D :=
  (verticalHomologyComplex (mappedResolution F I) (chosenEnds F I) G q).homology p

/-- The iterated cohomology of the actual horizontal row homologies
is the composition of right derived functors, computed by resolutions.
Its identification with E2 of the constructed filtered total is an
additional compatibility, not an assumption used here. -/
def firstReadingIso (p q : ℕ) :
    firstReading F G I p q ≅ (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  homologyMapIso (verticalHomologyComplexIso (mappedResolution F I) (chosenEnds F I) G q) p ≪≫
    (((chosenEnds F I).WR q).isoRightDerivedObj G p).symm ≪≫
    (G.rightDerived p).mapIso ((I.isoRightDerivedObj F q).symm)

def secondReading (p q : ℕ) : D := ((mappedCE F G I).X q).homology p

/-- The actual second page of the constructed CE spectral sequence is
the stated composition of right derived functors. -/
def CESecondPageIso (p q : ℕ) :
    ((CESpectralSequence F G I).page 2 (by norm_num)).X ((p:ℤ),(q:ℤ)) ≅
      (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  secondPageRowIso (mappedCE F G I) p q ≪≫ firstReadingIso F G I p q

/-- The genuine vertical cohomology of a column computes the derived
functor of the corresponding F(I) term of the original resolution. -/
def secondReadingIso (p q : ℕ) :
    secondReading F G I p q ≅ (G.rightDerived p).obj ((mappedResolution F I).X q) :=
  ((JR (mappedResolution F I) (chosenEnds F I) q).isoRightDerivedObj G p).symm

/-- The hypothesis in the theorem kills every positive column cohomology. -/
lemma secondReadingPositiveZero
    (acyclic : ∀ (Y : A), Injective Y → ∀ n : ℕ, IsZero ((G.rightDerived (n+1)).obj (F.obj Y)))
    (p q : ℕ) : IsZero (secondReading F G I (p+1) q) :=
  IsZero.of_iso (acyclic (I.cocomplex.X q) (I.injective q) p)
    (secondReadingIso F G I (p+1) q)

/-- At degree zero, the column cohomology is the actual left exact functor G. -/
def secondReadingZeroIso [PreservesFiniteLimits G] (q : ℕ) :
    secondReading F G I 0 q ≅ G.obj ((mappedResolution F I).X q) :=
  secondReadingIso F G I 0 q ≪≫ G.rightDerivedZeroIsoSelf.app _

/-- Cohomology of G(F(I)) is the target derived functor. This does not
assert that the CE total comparison has already been proved. -/
def derivedTargetIso (n : ℕ) :
    ((G.mapHomologicalComplex upN).obj (mappedResolution F I)).homology n ≅
      ((F ⋙ G).rightDerived n).obj X :=
  (I.isoRightDerivedObj (F ⋙ G) n).symm


/-- For the flipped double complex, column degree zero is not just
termwise isomorphic to G(K); the isomorphism is a genuine chain map. -/
def columnZeroComplexIso [PreservesFiniteLimits G] :
    rowCohomology (mappedCE F G I).flip 0 ≅ (G.mapHomologicalComplex upN).obj (mappedResolution F I) :=
  HomologicalComplex.Hom.isoOfComponents (secondReadingZeroIso F G I) (by
    intro q q' h
    obtain rfl : q+1=q' := h
    let K := mappedResolution F I
    let T := chosenEnds F I
    have hc : (JR K T q).ι.f 0 ≫ ((bicomplex K T).d q (q+1)).f 0 =
        K.d q (q+1) ≫ (JR K T (q+1)).ι.f 0 := by
      rw [bicomplex_d]
      exact aug_horizontal K T q
    have hn := InjectiveResolution.isoRightDerivedObj_inv_naturality (K.d q (q+1))
      (JR K T q) (JR K T (q+1)) ((bicomplex K T).d q (q+1)) hc G 0
    have hnat := G.rightDerivedZeroIsoSelf.hom.naturality (K.d q (q+1))
    change (((JR K T q).isoRightDerivedObj G 0).inv ≫ G.rightDerivedZeroIsoSelf.hom.app (K.X q)) ≫
        G.map (K.d q (q+1)) =
      (G.mapHomologicalComplex upN ⋙ homologyFunctor D upN 0).map ((bicomplex K T).d q (q+1)) ≫
        (((JR K T (q+1)).isoRightDerivedObj G 0).inv ≫ G.rightDerivedZeroIsoSelf.hom.app (K.X (q+1)))
    rw [assoc,← hnat,← assoc,hn,assoc])

/-- The second page of the flipped actual spectral sequence is zero
off q=0 under precisely the G-acyclicity hypothesis of the theorem. -/
lemma flippedSecondPageZero
    (acyclic : ∀ (Y : A), Injective Y → ∀ n : ℕ, IsZero ((G.rightDerived (n+1)).obj (F.obj Y)))
    (p q : ℤ) (hq : q≠0) :
    IsZero ((Page (mappedCE F G I).flip 2 (by norm_num)).X (p,q)) := by
  by_cases hneg : p<0 ∨ q<0
  · exact page_first_quadrant _ _ _ _ _ hneg
  · have hp : 0≤p := by omega
    have hq' : 0≤q := by omega
    obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le hp
    obtain ⟨b,hb⟩ := Int.eq_ofNat_of_zero_le hq'
    subst p q
    cases b with
    | zero => exfalso; exact hq rfl
    | succ b =>
      let e := secondPageRowIso (mappedCE F G I).flip a (b+1)
      have hterm : IsZero ((rowCohomology (mappedCE F G I).flip (b+1)).X a) :=
        secondReadingPositiveZero F G I acyclic b a
      exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂
        (S:=(rowCohomology (mappedCE F G I).flip (b+1)).sc a) hterm) e

/-- The actual total cohomology identifies with the derived functor of
the composite, via the flipped filtration's unique stable survivor. -/
def actualDerivedAbutment [PreservesFiniteLimits G]
    (acyclic : ∀ (Y : A), Injective Y → ∀ n : ℕ, IsZero ((G.rightDerived (n+1)).obj (F.obj Y)))
    (n : ℕ) : ((mappedCE F G I).total upN).homology n ≅ ((F ⋙ G).rightDerived n).obj X :=
  (homologyMapIso ((mappedCE F G I).totalFlipIso upN) n).symm ≪≫
    (collapsedAbutmentIso (mappedCE F G I).flip (flippedSecondPageZero F G I acyclic) n).symm ≪≫
    secondPageRowIso (mappedCE F G I).flip n 0 ≪≫
    homologyMapIso (columnZeroComplexIso F G I) n ≪≫ derivedTargetIso F G I n


section Grothendieck
variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]
  (acyclic : ∀ (Y : A), Injective Y → ∀ n : ℕ, IsZero ((G.rightDerived (n+1)).obj (F.obj Y)))

/-- The common finite cut used for every filtration step in total
degree n identifies to the actual derived target. -/
def CECutTargetIso (n : ℕ) :
    (intBand (mappedCE F G I) (-(n:ℤ)-2) 0).homology (n:ℤ) ≅ ((F ⋙ G).rightDerived n).obj X :=
  (totalCutHomologyIso (mappedCE F G I) (-(n:ℤ)-2) (n:ℤ) (by omega)).symm ≪≫
    ((mappedCE F G I).total upN).extendHomologyIso natExtend rfl ≪≫
      actualDerivedAbutment F G I acyclic n

/-- The actual monomorphisms of the finite decreasing filtration into
the derived target (the filtration index is t=-p). -/
def CEFiltrationEmbedding (n : ℕ) (t : ℤ) (ht : t≤0) :
    filtrationObject (mappedCE F G I) (n:ℤ) t ht ⟶ ((F ⋙ G).rightDerived n).obj X :=
  Limits.image.ι (HBandMap (mappedCE F G I) (n:ℤ) (-(n:ℤ)-2) t (-(n:ℤ)-2) 0 le_rfl ht) ≫
    (CECutTargetIso F G I acyclic n).hom

instance CEFiltrationEmbeddingMono (n : ℕ) (t : ℤ) (ht : t≤0) :
    Mono (CEFiltrationEmbedding F G I acyclic n t ht) := by unfold CEFiltrationEmbedding; infer_instance

lemma CEFiltrationEmbedding_comm (n : ℕ) (t s : ℤ) (hts : t≤s) (hs : s≤0) :
    filtrationInclusion (mappedCE F G I) (n:ℤ) t s hts hs ≫ CEFiltrationEmbedding F G I acyclic n s hs =
      CEFiltrationEmbedding F G I acyclic n t (hts.trans hs) := by
  simp only [CEFiltrationEmbedding,← assoc,filtrationInclusion_comm]

def CEFiltrationTopIso (n : ℕ) :
    filtrationObject (mappedCE F G I) (n:ℤ) 0 le_rfl ≅ ((F ⋙ G).rightDerived n).obj X :=
  filtrationTopIso (mappedCE F G I) (n:ℤ) ≪≫ CECutTargetIso F G I acyclic n


lemma CEFiltrationTopIso_hom (n : ℕ) :
    (CEFiltrationTopIso F G I acyclic n).hom = CEFiltrationEmbedding F G I acyclic n 0 le_rfl := by
  let J := mappedCE F G I
  let f := HBandMap J (n:ℤ) (-(n:ℤ)-2) 0 (-(n:ℤ)-2) 0 le_rfl le_rfl
  have hf : f=𝟙 _ := HBandMap_id J (n:ℤ) (-(n:ℤ)-2) 0
  haveI : IsIso f := by rw [hf]; infer_instance
  have h := Limits.imageMonoIsoSource_hom_self f
  have h' : (filtrationTopIso J (n:ℤ)).hom = Limits.image.ι f := calc
    _ = (imageMonoIsoSource f).hom ≫ 𝟙 _ := by rw [comp_id]; rfl
    _ = (imageMonoIsoSource f).hom ≫ f := congrArg (fun k => (imageMonoIsoSource f).hom ≫ k) hf.symm
    _ = _ := h
  change (filtrationTopIso J (n:ℤ)).hom ≫ (CECutTargetIso F G I acyclic n).hom =
    Limits.image.ι f ≫ (CECutTargetIso F G I acyclic n).hom
  rw [h']

lemma CEFiltrationBottomZero (n : ℕ) :
    IsZero (filtrationObject (mappedCE F G I) (n:ℤ) (-(n:ℤ)-1) (by omega)) :=
  filtrationZero (mappedCE F G I) n (-(n:ℤ)-1) (by omega)

/-- The stable page of this actual spectral sequence is the associated
graded of the constructed filtration of the actual derived target. -/
def CEStableAssociatedGradedIso (n : ℕ) (p r : ℤ) (hp : 0≤p) (hpn : p≤(n:ℤ)) (hr : (n:ℤ)+2≤r) :
    ((CESpectralSequence F G I).page r (by omega)).X (p,(n:ℤ)-p) ≅
      cokernel (filtrationInclusion (mappedCE F G I) (n:ℤ) (-p-1) (-p) (by omega) (by omega)) :=
  stableAssociatedGradedIso (mappedCE F G I) (n:ℤ) p r hr hp hpn

end Grothendieck
end DerivedReadings
end
end MathLibrary.HomologicalAlgebra.GrothendieckSpectralConstruction
