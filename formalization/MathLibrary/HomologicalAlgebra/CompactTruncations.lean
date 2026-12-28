import MathLibrary.HomologicalAlgebra.InfiniteFreeNotCompact
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Pretriangulated HomologicalComplex ZeroObject
open scoped BigOperators
open MathLibrary.HomologicalAlgebra.NilpotentShiftTelescope

namespace MathLibrary.HomologicalAlgebra.CompactTruncations

universe u
variable {R : Type u} [CommRing R]

local notation "A" => NilpotentShiftTelescope.ModCat R
local notation "K" => CochainComplex A ℤ
local notation "J" => Discrete ℕ
attribute [local instance] HasDerivedCategory.standard
local notation "D" => DerivedCategory A
local notation "Q" => DerivedCategory.Q (C := A)
local notation "q" => HomotopyCategory.quotient A (ComplexShape.up ℤ)
local notation "Qh" => DerivedCategory.Qh (C := A)

/-- The map of any countable family of cochain complexes. -/
noncomputable def familyMapGeneral (X Y : ℕ → K) (f : ∀ n, X n ⟶ Y n) :
    family X ⟶ family Y where
  f i := Discrete.natTrans (fun n => (f n.as).f i)
  comm' i j _ := by
    apply NatTrans.ext
    funext n
    exact (f n.as).comm i j

noncomputable def sumMapGeneral (X Y : ℕ → K) (f : ∀ n, X n ⟶ Y n) :
    sumComplex X ⟶ sumComplex Y :=
  (coproductFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map (familyMapGeneral X Y f)

@[reassoc] theorem sumMapGeneral_inclusion (X Y : ℕ → K) (f : ∀ n, X n ⟶ Y n) (n : ℕ) :
    inclusion X n ≫ sumMapGeneral X Y f = f n ≫ inclusion Y n := by
  ext i : 1
  exact ι_colimMap ((familyMapGeneral X Y f).f i) ⟨n⟩

theorem sumMapGeneral_quasiIso (X Y : ℕ → K) (f : ∀ n, X n ⟶ Y n)
    (hf : ∀ n, QuasiIso (f n)) : QuasiIso (sumMapGeneral X Y f) := by
  letI : QuasiIso (familyMapGeneral X Y f) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).2 (fun n => hf n.as)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

/-- The calculus of fractions gives a genuine quasi-isomorphism refinement
of an equality of two derived chain maps, after which they are homotopic. -/
theorem equalAfter (X Y : K) (f g : X ⟶ Y) (h : (Q).map f = (Q).map g) :
    ∃ (Z : K) (s : Z ⟶ X), QuasiIso s ∧ Nonempty (Homotopy (s ≫ f) (s ≫ g)) := by
  let e := DerivedCategory.quotientCompQhIso A
  have h' : (Qh).map ((q).map f) = (Qh).map ((q).map g) := by
    apply (cancel_mono (e.hom.app Y)).1
    change (q ⋙ Qh).map f ≫ e.hom.app Y = (q ⋙ Qh).map g ≫ e.hom.app Y
    rw [e.hom.naturality,e.hom.naturality,h]
  obtain ⟨Z,s,hs,hsg⟩ :=
    ((HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).map_eq_iff_precomp Qh ((q).map f) ((q).map g)).1 h'
  obtain ⟨Z,rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨s,rfl⟩ := (q).map_surjective s
  haveI : IsIso ((Qh).map ((q).map s)) := (DerivedCategory.isIso_Qh_map_iff _).2 hs
  have hqi : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso A _).1
    ((NatIso.isIso_map_iff e s).1 (by change IsIso ((Qh).map ((q).map s)); infer_instance))
  refine ⟨Z,s,hqi,⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  simpa only [Functor.map_comp] using hsg

noncomputable abbrev derivedSum (X : ℕ → K) : D := (Q).obj (sumComplex X)
noncomputable abbrev derivedIn (X : ℕ → K) (n : ℕ) : (Q).obj (X n) ⟶ derivedSum X :=
  (Q).map (inclusion X n)

/-- Actual derived coproduct existence, using separate roofs for the
individual morphisms and exactness of the countable sum of quasi-isomorphisms. -/
theorem derivedDesc_exists (X : ℕ → K) (Y : D) (f : ∀ n, (Q).obj (X n) ⟶ Y) :
    ∃ g : derivedSum X ⟶ Y, ∀ n, derivedIn X n ≫ g = f n := by
  let L := (Q).objPreimage Y
  let e : (Q).obj L ≅ Y := (Q).objObjPreimageIso Y
  have h (n : ℕ) := DerivedCategory.right_fac (f n ≫ e.inv)
  choose W s hs g hg using h
  letI (n : ℕ) : IsIso ((Q).map (s n)) := hs n
  letI : QuasiIso (sumMapGeneral W X s) := sumMapGeneral_quasiIso W X s
    (fun n => (DerivedCategory.isIso_Q_map_iff_quasiIso A (s n)).1 inferInstance)
  let t := sumMapGeneral W X s
  let k := sumDesc W g
  refine ⟨inv ((Q).map t) ≫ (Q).map k ≫ e.hom,?_⟩
  intro n
  apply (cancel_epi ((Q).map (s n))).1
  have h1 : (Q).map (s n) ≫ derivedIn X n = derivedIn W n ≫ (Q).map t := by
    rw [← Functor.map_comp,← Functor.map_comp,sumMapGeneral_inclusion]
  rw [← assoc,h1,assoc,IsIso.hom_inv_id_assoc,← (Q).map_comp_assoc,inclusion_desc]
  have h2 := hg n
  rw [← cancel_epi ((Q).map (s n)),IsIso.hom_inv_id_assoc] at h2
  rw [← h2]
  simp [assoc]

/-- Two refinements combine the commutative roof square and its zero
composition into actual chain homotopies. -/
theorem refine_component (X Z Y : K) (s : Z ⟶ X) [QuasiIso s] (g : Z ⟶ Y)
    (W : K) (a : W ⟶ X) (h : (Q).map a ≫ inv ((Q).map s) ≫ (Q).map g = 0) :
    ∃ (V : K) (t : V ⟶ W) (b : V ⟶ Z),
      QuasiIso t ∧ Nonempty (Homotopy (t ≫ a) (b ≫ s)) ∧ Nonempty (Homotopy (b ≫ g) 0) := by
  obtain ⟨W',c,hc,b,hb⟩ := DerivedCategory.right_fac ((Q).map a ≫ inv ((Q).map s))
  letI : IsIso ((Q).map c) := hc
  letI : QuasiIso c := (DerivedCategory.isIso_Q_map_iff_quasiIso A c).1 hc
  have h1 : (Q).map (c ≫ a) = (Q).map (b ≫ s) := by
    rw [Functor.map_comp,Functor.map_comp]
    have h' := congrArg (fun k => (Q).map c ≫ k ≫ (Q).map s) hb
    simpa only [assoc,IsIso.inv_hom_id,comp_id,IsIso.hom_inv_id_assoc] using h'
  have h2 : (Q).map (b ≫ g) = (Q).map (0 : W' ⟶ Y) := by
    have h' := congrArg (fun k => (Q).map c ≫ k ≫ (Q).map g) hb
    rw [Functor.map_zero,Functor.map_comp]
    simpa only [assoc,h,comp_zero,IsIso.hom_inv_id_assoc] using h'.symm
  obtain ⟨U,d,hd,Hd⟩ := equalAfter _ _ _ _ h1
  have h2' : (Q).map (d ≫ b ≫ g) = (Q).map (0 : U ⟶ Y) := by
    rw [Functor.map_comp,h2,Functor.map_zero,comp_zero,Functor.map_zero]
  obtain ⟨V,e,he,He⟩ := equalAfter _ _ _ _ h2'
  letI : QuasiIso d := hd
  letI : QuasiIso e := he
  refine ⟨V,e ≫ d ≫ c,e ≫ d ≫ b,inferInstance,?_,?_⟩
  · exact ⟨Homotopy.ofEq (by simp [assoc]) |>.trans (Hd.some.compLeft e) |>.trans
      (Homotopy.ofEq (by simp [assoc]))⟩
  · exact ⟨(Homotopy.ofEq (by simp [assoc])).trans (He.some.trans (Homotopy.ofEq (by simp)))⟩

/-- Joint monicity of the derived inclusions on maps out, without assuming a
K-projective replacement of every unbounded summand. -/
theorem derivedSum_zero (X : ℕ → K) (Y : D) (f : derivedSum X ⟶ Y)
    (hf : ∀ n, derivedIn X n ≫ f = 0) : f = 0 := by
  let L := (Q).objPreimage Y
  let e : (Q).obj L ≅ Y := (Q).objObjPreimageIso Y
  obtain ⟨Z,s,hs,g,hg⟩ := DerivedCategory.right_fac (f ≫ e.inv)
  letI : IsIso ((Q).map s) := hs
  letI : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso A s).1 hs
  have h (n : ℕ) : (Q).map (inclusion X n) ≫ inv ((Q).map s) ≫ (Q).map g = 0 := by
    rw [← hg,← assoc,hf,zero_comp]
  choose V a b ha hab hbg using (fun n => refine_component _ _ _ s g _ (inclusion X n) (h n))
  letI (n : ℕ) : QuasiIso (a n) := ha n
  let t := sumMapGeneral V X a
  let k := sumDesc V b
  letI : QuasiIso t := sumMapGeneral_quasiIso V X a ha
  have h1 : Nonempty (Homotopy t (k ≫ s)) := by
    refine ⟨InfiniteFreeNotCompact.sumHomotopy V (fun n => ?_)⟩
    exact (Homotopy.ofEq (sumMapGeneral_inclusion V X a n)).trans
      ((hab n).some.trans (Homotopy.ofEq (by rw [inclusion_desc_assoc])))
  have h2 : Nonempty (Homotopy (k ≫ g) 0) := by
    refine ⟨InfiniteFreeNotCompact.sumHomotopy V (fun n => ?_)⟩
    exact (Homotopy.ofEq (by rw [inclusion_desc_assoc])).trans
      ((hbg n).some.trans (Homotopy.ofEq (by simp)))
  apply (cancel_mono e.inv).1
  apply (cancel_epi ((Q).map t)).1
  rw [hg,DerivedCategory.Q_map_eq_of_homotopy A h1.some,Functor.map_comp,assoc,
    IsIso.hom_inv_id_assoc,← Functor.map_comp,DerivedCategory.Q_map_eq_of_homotopy A h2.some]
  simp

theorem derivedSum_hom_ext (X : ℕ → K) (Y : D) (f g : derivedSum X ⟶ Y)
    (h : ∀ n, derivedIn X n ≫ f = derivedIn X n ≫ g) : f = g := by
  apply sub_eq_zero.mp
  apply derivedSum_zero X Y
  intro n
  rw [Preadditive.comp_sub,h,sub_self]

/-- Genuine universal property for arbitrary countable families of
unbounded complexes in the actual derived category. -/
noncomputable def derivedSumIsColimit (X : ℕ → K) :
    IsColimit (Cofan.mk (derivedSum X) (derivedIn X)) :=
  mkCofanColimit _ (fun c => (derivedDesc_exists X c.pt c.inj).choose)
    (fun c n => (derivedDesc_exists X c.pt c.inj).choose_spec n)
    (fun c f hf => derivedSum_hom_ext X c.pt f _
      (fun n => (hf n).trans ((derivedDesc_exists X c.pt c.inj).choose_spec n).symm))


section Difference

open scoped DirectSum
attribute [local instance 10000] DirectSum.instModule

/-- Actual coordinate projections of the degreewise coproduct complex. -/
noncomputable def project (X : ℕ → K) (n : ℕ) : sumComplex X ⟶ X n :=
  sumDesc X (fun k => if h : k=n then eqToHom (by rw [h]) else 0)

@[reassoc] theorem inclusion_project (X : ℕ → K) (k n : ℕ) :
    inclusion X k ≫ project X n = if h : k=n then eqToHom (by rw [h]) else 0 :=
  inclusion_desc X _ k

theorem shift_project_zero (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1)) :
    shift X v ≫ project X 0 = 0 := by
  apply sum_hom_ext
  intro k
  rw [shift_inclusion_assoc,inclusion_project,dif_neg (by omega),comp_zero,comp_zero]

theorem shift_project_succ (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1)) (n : ℕ) :
    shift X v ≫ project X (n+1) = project X n ≫ v n := by
  apply sum_hom_ext
  intro k
  rw [shift_inclusion_assoc,inclusion_project,← assoc,inclusion_project]
  by_cases h : k=n
  · subst k; simp
  · rw [dif_neg h,dif_neg (by omega),zero_comp,comp_zero]

theorem difference_eq (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1)) :
    (difference X v : sumComplex X ⟶ sumComplex X) =
      (𝟙 (sumComplex X) - (show sumComplex X ⟶ sumComplex X from shift X v)) := rfl

theorem difference_project_zero (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1)) :
    difference X v ≫ project X 0 = project X 0 := by
  rw [difference_eq,Preadditive.sub_comp,id_comp,shift_project_zero,sub_zero]

theorem difference_project_succ (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1)) (n : ℕ) :
    difference X v ≫ project X (n+1) = project X (n+1) - project X n ≫ v n := by
  rw [difference_eq,Preadditive.sub_comp,id_comp,shift_project_succ]

noncomputable def degreeIso (X : ℕ → K) (j : ℤ) :
    (sumComplex X).X j ≅ ModuleCat.of R (⨁ n, (X n).X j) :=
  ModuleCat.coprodIsoDirectSum (fun n => (X n).X j)

@[reassoc] theorem degreeIso_inclusion (X : ℕ → K) (j : ℤ) (n : ℕ) :
    (inclusion X n).f j ≫ (degreeIso X j).hom =
      ModuleCat.ofHom (DirectSum.lof R ℕ (fun n => (X n).X j) n) :=
  ModuleCat.ι_coprodIsoDirectSum_hom _ _

theorem degreeIso_project (X : ℕ → K) (j : ℤ) (n : ℕ) :
    (degreeIso X j).hom ≫ ModuleCat.ofHom (DirectSum.component R ℕ (fun k => (X k).X j) n) =
      (project X n).f j := by
  apply colimit.hom_ext
  intro k
  have h : colimit.ι ((family X).X j) k = (inclusion X k.as).f j := rfl
  rw [h,degreeIso_inclusion_assoc,← HomologicalComplex.comp_f,inclusion_project]
  by_cases he : k.as=n
  · subst n
    rw [dif_pos rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp
  · rw [dif_neg he]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (DirectSum.lof R ℕ (fun k => (X k).X j) k.as x) n = 0
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)

theorem degree_project_detect (X : ℕ → K) (j : ℤ) (x : (sumComplex X).X j)
    (hx : ∀ n, (project X n).f j x = 0) : x = 0 := by
  apply (ModuleCat.mono_iff_injective (degreeIso X j).hom).mp inferInstance
  rw [map_zero]
  apply DirectSum.ext_component R
  intro n
  have h := congrArg (fun f : (sumComplex X).X j ⟶ (X n).X j => f x)
    (degreeIso_project X j n)
  exact h.trans (hx n)

/-- The source's countable difference map is monic in every degree. -/
theorem difference_f_mono (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1)) (j : ℤ) :
    Mono ((difference X v).f j) := by
  rw [ModuleCat.mono_iff_injective]
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : (difference X v).f j x = 0 := hx
  apply degree_project_detect X j x
  intro n
  induction n with
  | zero =>
    have h := congrArg (fun f : sumComplex X ⟶ X 0 => f.f j x) (difference_project_zero X v)
    change (project X 0).f j ((difference X v).f j x) = (project X 0).f j x at h
    rw [hx',map_zero] at h
    exact h.symm
  | succ n ih =>
    have h := congrArg (fun f : sumComplex X ⟶ X (n+1) => f.f j x)
      (difference_project_succ X v n)
    change (project X (n+1)).f j ((difference X v).f j x) =
      (project X (n+1)).f j x - (v n).f j ((project X n).f j x) at h
    rw [hx',map_zero,ih,map_zero,sub_zero] at h
    exact h.symm

end Difference


section Telescope

variable (X : ℕ → CochainComplex (NilpotentShiftTelescope.ModCat R) ℤ) (v : ∀ n, X n ⟶ X (n+1))
variable {Y : CochainComplex (NilpotentShiftTelescope.ModCat R) ℤ} (p : ∀ n, X n ⟶ Y)
variable (hp : ∀ n, v n ≫ p (n+1) = p n)

noncomputable def sequenceCocone : Cocone (Functor.ofSequence v) where
  pt := Y
  ι := NatTrans.ofSequence p (by
    intro n
    simp only [Functor.ofSequence_map_homOfLE_succ,Functor.const_obj_map]
    exact hp n)

/-- A sequence of complexes which is eventually identified with Y in
each degree has actual colimit Y. -/
noncomputable def sequenceCoconeIsColimit
    (he : ∀ j : ℤ, ∃ N : ℕ, ∀ n : ℕ, N≤n → IsIso ((p n).f j)) :
    IsColimit (sequenceCocone X v p hp) := by
  apply HomologicalComplex.isColimitOfEval
  intro j
  let F := Functor.ofSequence v ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) j
  let c : Cocone F := (HomologicalComplex.eval A (ComplexShape.up ℤ) j).mapCocone (sequenceCocone X v p hp)
  let N := (he j).choose
  have hN := (he j).choose_spec
  have hconst : F.IsEventuallyConstantFrom N := by
    intro n f
    letI : IsIso (c.ι.app N) := hN N le_rfl
    letI : IsIso (c.ι.app n) := hN n (leOfHom f)
    exact IsIso.of_isIso_fac_right (c.w f)
  letI : IsIso (c.ι.app N) := hN N le_rfl
  exact hconst.isColimitOfIsIso c

include hp in
theorem difference_comp_sumDesc_zero : difference X v ≫ sumDesc X p = 0 := by
  apply sum_hom_ext
  intro n
  rw [difference_eq,Preadditive.sub_comp,Preadditive.comp_sub,id_comp,inclusion_desc,shift_inclusion_assoc,
    inclusion_desc,hp,sub_self,comp_zero]

/-- Actual short exact sequence of the telescope: the target is the true
colimit by degreewise eventual stability. -/
noncomputable def telescopeSequence : ShortComplex K :=
  ShortComplex.mk (difference X v) (sumDesc X p) (difference_comp_sumDesc_zero X v p hp)

noncomputable def telescopeCokernel
    (he : ∀ j : ℤ, ∃ N : ℕ, ∀ n : ℕ, N≤n → IsIso ((p n).f j)) :
    IsColimit (CokernelCofork.ofπ (telescopeSequence X v p hp).g
      (telescopeSequence X v p hp).zero) := by
  let hc := sequenceCoconeIsColimit X v p hp he
  let f := (telescopeSequence X v p hp).f
  let c := CokernelCofork.ofπ (telescopeSequence X v p hp).g (telescopeSequence X v p hp).zero
  let cocone (s : CokernelCofork f) : Cocone (Functor.ofSequence v) :=
    sequenceCocone X v (fun n => inclusion X n ≫ s.π) (by
      intro n
      have h := congrArg (fun k => inclusion X n ≫ k) s.condition
      change inclusion X n ≫ difference X v ≫ s.π = inclusion X n ≫ 0 at h
      rw [difference_eq,Preadditive.sub_comp,Preadditive.comp_sub,id_comp,shift_inclusion_assoc,comp_zero] at h
      exact (sub_eq_zero.mp h).symm)
  refine Cofork.IsColimit.mk c (fun s => hc.desc (cocone s)) ?_ ?_
  · intro s
    apply sum_hom_ext
    intro n
    change inclusion X n ≫ sumDesc X p ≫ _ = _
    rw [inclusion_desc_assoc]
    exact hc.fac (cocone s) n
  · intro s m hm
    apply hc.hom_ext
    intro n
    rw [hc.fac]
    change p n ≫ m = inclusion X n ≫ s.π
    rw [← inclusion_desc X p n,assoc]
    exact congrArg (fun k => inclusion X n ≫ k) hm

theorem telescopeSequence_shortExact
    (he : ∀ j : ℤ, ∃ N : ℕ, ∀ n : ℕ, N≤n → IsIso ((p n).f j)) :
    (telescopeSequence X v p hp).ShortExact := by
  have h := telescopeCokernel X v p hp he
  exact ShortComplex.ShortExact.mk' ((telescopeSequence X v p hp).exact_of_g_is_cokernel h)
    (mono_of_mono_f _ (difference_f_mono X v)) (epi_of_isColimit_cofork h)

/-- The source's actual cone identifies with the eventual colimit complex by
the canonical chain map, not merely an abstract object of the same cohomology. -/
noncomputable def telescopeComparison :
    telescope X v ⟶ Y :=
  CochainComplex.mappingCone.descShortComplex (telescopeSequence X v p hp)

theorem telescopeComparison_quasiIso
    (he : ∀ j : ℤ, ∃ N : ℕ, ∀ n : ℕ, N≤n → IsIso ((p n).f j)) :
    QuasiIso (telescopeComparison X v p hp) :=
  CochainComplex.mappingCone.quasiIso_descShortComplex (telescopeSequence_shortExact X v p hp he)

end Telescope


section Truncations

/-- Actual subcomplexes given degreewise by submodules and closed under
the actual differential. -/
noncomputable def subcomplex (X : K) (U : ∀ j, Submodule R (X.X j))
    (hU : ∀ i j (x : X.X i), x ∈ U i → (X.d i j) x ∈ U j) : K where
  X i := ModuleCat.of R (U i)
  d i j := ModuleCat.ofHom (((X.d i j).hom.comp (U i).subtype).codRestrict (U j)
    (fun x => hU i j x.val x.property))
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (X.d i j) x.val = 0
    rw [X.shape i j h]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : X.X i ⟶ X.X k => f x.val) (X.d_comp_d i j k)

noncomputable def subIncl (X : K) (U : ∀ j, Submodule R (X.X j))
    (hU : ∀ i j (x : X.X i), x ∈ U i → (X.d i j) x ∈ U j) :
    subcomplex X U hU ⟶ X where
  f j := ModuleCat.ofHom (U j).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

noncomputable def subMap (X : K) (U V : ∀ j, Submodule R (X.X j))
    (hU : ∀ i j (x : X.X i), x ∈ U i → (X.d i j) x ∈ U j)
    (hV : ∀ i j (x : X.X i), x ∈ V i → (X.d i j) x ∈ V j)
    (h : ∀ j, U j ≤ V j) : subcomplex X U hU ⟶ subcomplex X V hV where
  f j := ModuleCat.ofHom (Submodule.inclusion (h j))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

theorem subMap_comp (X : K) (U V : ∀ j, Submodule R (X.X j))
    (hU : ∀ i j (x : X.X i), x ∈ U i → (X.d i j) x ∈ U j)
    (hV : ∀ i j (x : X.X i), x ∈ V i → (X.d i j) x ∈ V j)
    (h : ∀ j, U j ≤ V j) :
    subMap X U V hU hV h ≫ subIncl X V hV = subIncl X U hU := by
  ext j : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem subIncl_iso_of_top (X : K) (U : ∀ j, Submodule R (X.X j))
    (hU : ∀ i j (x : X.X i), x ∈ U i → (X.d i j) x ∈ U j)
    (j : ℤ) (h : U j=⊤) : IsIso ((subIncl X U hU).f j) := by
  letI : Mono ((subIncl X U hU).f j) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  letI : Epi ((subIncl X U hU).f j) := (ModuleCat.epi_iff_surjective _).2
    (fun x => ⟨⟨x,by rw [h]; trivial⟩,rfl⟩)
  exact isIso_of_mono_of_epi _

theorem subcomplex_zero_of_bot (X : K) (U : ∀ j, Submodule R (X.X j))
    (hU : ∀ i j (x : X.X i), x ∈ U i → (X.d i j) x ∈ U j)
    (j : ℤ) (h : U j=⊥) : IsZero ((subcomplex X U hU).X j) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  apply Subtype.ext
  have hle : U j ≤ ⊥ := h.le
  have hx : x.val = 0 := by simpa using hle x.property
  have hy : y.val = 0 := by simpa using hle y.property
  exact hx.trans hy.symm

/-- Intelligent upper truncation: closed elements at the boundary, all
lower terms, zero above. -/
noncomputable def upperSub (X : K) (a j : ℤ) : Submodule R (X.X j) :=
  if j<a then ⊤ else if j=a then LinearMap.ker (X.d j (j+1)).hom else ⊥

theorem upperClosed (X : K) (a : ℤ) :
    ∀ i j (x : X.X i), x ∈ upperSub X a i → (X.d i j) x ∈ upperSub X a j := by
  intro i j x hx
  by_cases h : (ComplexShape.up ℤ).Rel i j
  · change i+1=j at h
    subst j
    by_cases hi : i<a
    · by_cases hj : i+1<a
      · simp [upperSub,hj]
      · have hja : i+1=a := by omega
        have hd := congrArg (fun f : X.X i ⟶ X.X (i+1+1) => f x)
          (X.d_comp_d i (i+1) (i+1+1))
        change (X.d (i+1) (i+1+1)) ((X.d i (i+1)) x) = 0 at hd
        simp only [upperSub,if_neg hj,if_pos hja,LinearMap.mem_ker]
        exact hd
    · by_cases ha : i=a
      · have hx0 : (X.d i (i+1)) x = 0 := by
          simpa [upperSub,hi,ha,LinearMap.mem_ker] using hx
        rw [hx0]
        exact Submodule.zero_mem _
      · have hx0 : x = 0 := by simpa [upperSub,hi,ha] using hx
        rw [hx0,map_zero]
        exact Submodule.zero_mem _
  · rw [X.shape i j h]
    exact Submodule.zero_mem _

theorem upper_mono (X : K) (a b : ℤ) (hab : a≤b) (j : ℤ) :
    upperSub X a j ≤ upperSub X b j := by
  unfold upperSub
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- Brutal lower truncation, exactly as in the exercise. -/
noncomputable def lowerSub (X : K) (a j : ℤ) : Submodule R (X.X j) :=
  if -a≤j then ⊤ else ⊥

theorem lowerClosed (X : K) (a : ℤ) :
    ∀ i j (x : X.X i), x ∈ lowerSub X a i → (X.d i j) x ∈ lowerSub X a j := by
  intro i j x hx
  by_cases h : (ComplexShape.up ℤ).Rel i j
  · change i+1=j at h
    subst j
    by_cases hi : (-a) ≤ i
    · simp [lowerSub,show (-a) ≤ i+1 by omega]
    · have hx0 : x = 0 := by simpa [lowerSub,hi] using hx
      rw [hx0,map_zero]
      exact Submodule.zero_mem _
  · rw [X.shape i j h]
    exact Submodule.zero_mem _

theorem lower_mono (X : K) (a b : ℤ) (hab : a≤b) (j : ℤ) :
    lowerSub X a j ≤ lowerSub X b j := by
  unfold lowerSub
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

noncomputable abbrev upper (X : K) (a : ℕ) : K := subcomplex X (upperSub X a) (upperClosed X a)
noncomputable abbrev lower (X : K) (a : ℕ) : K := subcomplex X (lowerSub X a) (lowerClosed X a)
noncomputable abbrev upperInclusion (X : K) (a : ℕ) : upper X a ⟶ X :=
  subIncl X (upperSub X a) (upperClosed X a)
noncomputable abbrev lowerInclusion (X : K) (a : ℕ) : lower X a ⟶ X :=
  subIncl X (lowerSub X a) (lowerClosed X a)
noncomputable def upperStep (X : K) (a : ℕ) : upper X a ⟶ upper X (a+1) :=
  subMap X (upperSub X a) (upperSub X (a+1)) (upperClosed X a) (upperClosed X (a+1))
    (upper_mono X a (a+1) (by omega))
noncomputable def lowerStep (X : K) (a : ℕ) : lower X a ⟶ lower X (a+1) :=
  subMap X (lowerSub X a) (lowerSub X (a+1)) (lowerClosed X a) (lowerClosed X (a+1))
    (lower_mono X a (a+1) (by omega))

theorem upperStep_comp (X : K) (a : ℕ) :
    upperStep X a ≫ upperInclusion X (a+1) = upperInclusion X a :=
  subMap_comp _ _ _ _ _ _

theorem lowerStep_comp (X : K) (a : ℕ) :
    lowerStep X a ≫ lowerInclusion X (a+1) = lowerInclusion X a :=
  subMap_comp _ _ _ _ _ _

theorem upperEventual (X : K) (j : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → IsIso ((upperInclusion X n).f j) := by
  refine ⟨j.toNat+1,?_⟩
  intro n hn
  exact subIncl_iso_of_top _ _ _ _ (by simp [upperSub,show j<(n:ℤ) by omega])

theorem lowerEventual (X : K) (j : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → IsIso ((lowerInclusion X n).f j) := by
  refine ⟨(-j).toNat+1,?_⟩
  intro n hn
  exact subIncl_iso_of_top _ _ _ _ (by simp [lowerSub,show -(n:ℤ)≤j by omega])

theorem upper_zero_above (X : K) (a : ℕ) (j : ℤ) (hj : (a:ℤ)<j) :
    IsZero ((upper X a).X j) :=
  subcomplex_zero_of_bot _ _ _ _ (by simp [upperSub,show ¬j<(a:ℤ) by omega,show j≠(a:ℤ) by omega])

theorem lower_zero_below (X : K) (a : ℕ) (j : ℤ) (hj : j< -(a:ℤ)) :
    IsZero ((lower X a).X j) :=
  subcomplex_zero_of_bot _ _ _ _ (by simp [lowerSub,show ¬ -(a:ℤ)≤j by omega])

end Truncations



section Factorization

open scoped DirectSum

/-- The surjectivity consequence of standard compactness for all countable
coproducts, formulated in the actual derived category. This weaker hypothesis
is sufficient for the textbook conclusion. -/
def CountablyCompact (C : D) : Prop :=
  ∀ (F : J ⥤ D) (c : Cocone F), IsColimit c →
    ∀ f : C ⟶ c.pt, ∃ (s : Finset ℕ) (g : ∀ n : ℕ, C ⟶ F.obj ⟨n⟩),
      f = ∑ n ∈ s, g n ≫ c.ι.app ⟨n⟩

noncomputable abbrev derivedProjection (X : ℕ → K) (n : ℕ) :
    derivedSum X ⟶ (Q).obj (X n) := (Q).map (project X n)

theorem derivedIn_project_same (X : ℕ → K) (n : ℕ) :
    derivedIn X n ≫ derivedProjection X n = 𝟙 _ := by
  rw [← (Q).map_comp,inclusion_project,dif_pos rfl]
  simp

theorem derivedIn_project_ne (X : ℕ → K) (k n : ℕ) (h : k≠n) :
    derivedIn X k ≫ derivedProjection X n = 0 := by
  rw [← (Q).map_comp,inclusion_project,dif_neg h,Functor.map_zero]

local notation "S" => shiftFunctor D (1:ℤ)

/-- Injectivity of the shifted difference on maps out of a countably compact
object; this uses the actual countable coproduct, not an assumed direct-sum
description of the Hom group. -/
theorem shiftedDifferenceHom_injective_zero (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1))
    (C : D) (hc : CountablyCompact C)
    (f : C ⟶ (S).obj (derivedSum X))
    (hz : f ≫ (S).map ((Q).map (difference X v)) = 0) : f = 0 := by
  let π (n : ℕ) := (S).map (derivedProjection X n)
  have hproj : ∀ n, f ≫ π n = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : (S).map ((Q).map (difference X v)) ≫ π 0 = π 0 := by
        change (S).map ((Q).map (difference X v)) ≫ (S).map ((Q).map (project X 0)) = _
        rw [← (S).map_comp,← (Q).map_comp,difference_project_zero]
      rw [← h0,← assoc,hz,zero_comp]
    | succ n ih =>
      have hs : (S).map ((Q).map (difference X v)) ≫ π (n+1) =
          π (n+1) - π n ≫ (S).map ((Q).map (v n)) := by
        change (S).map ((Q).map (difference X v)) ≫ (S).map ((Q).map (project X (n+1))) =
          (S).map ((Q).map (project X (n+1))) -
          (S).map ((Q).map (project X n)) ≫ (S).map ((Q).map (v n))
        rw [← (S).map_comp,← (Q).map_comp,difference_project_succ]
        simp only [Functor.map_sub,Functor.map_comp]
      have h := congrArg (fun k => f ≫ k) hs
      change f ≫ ((S).map ((Q).map (difference X v)) ≫ π (n+1)) = f ≫ (π (n+1) - π n ≫ (S).map ((Q).map (v n))) at h
      rw [← assoc,hz,zero_comp,Preadditive.comp_sub,← assoc,ih,zero_comp,sub_zero] at h
      exact h.symm
  let c := Cofan.mk (derivedSum X) (derivedIn X)
  obtain ⟨s,g,hf⟩ := hc _ ((S).mapCocone c)
    (isColimitOfPreserves (S) (derivedSumIsColimit X)) f
  change f = ∑ n ∈ s, g n ≫ (S).map (derivedIn X n) at hf
  have hcoeff : ∀ n ∈ s, g n = 0 := by
    intro n hn
    have hsum : (∑ k ∈ s, (g k ≫ (S).map (derivedIn X k)) ≫ π n) = g n := by
      rw [Finset.sum_eq_single n]
      · change (g n ≫ (S).map (derivedIn X n)) ≫ (S).map (derivedProjection X n) = _
        rw [assoc,← (S).map_comp,derivedIn_project_same]
        have hI : (S).map (𝟙 ((Q).obj (X n))) = 𝟙 ((S).obj ((Q).obj (X n))) := (S).map_id _
        exact (congrArg (fun k => g n ≫ k) hI).trans (comp_id _)
      · intro k _ hkn
        change (g k ≫ (S).map (derivedIn X k)) ≫ (S).map (derivedProjection X n) = _
        rw [assoc,← (S).map_comp,derivedIn_project_ne X k n hkn,Functor.map_zero,comp_zero]
      · intro h
        exact False.elim (h hn)
    rw [← hsum,← Preadditive.sum_comp,← hf,hproj n]
  rw [hf]
  apply Finset.sum_eq_zero
  intro n hn
  rw [hcoeff n hn,zero_comp]

/-- The honest derived telescope triangle plus compactness implies
factorization through one finite stage of any degreewise stable sequence. -/
theorem compact_factorization (X : ℕ → K) (v : ∀ n, X n ⟶ X (n+1))
    {Y : K} (p : ∀ n, X n ⟶ Y) (hp : ∀ n, v n ≫ p (n+1) = p n)
    (he : ∀ j : ℤ, ∃ N : ℕ, ∀ n : ℕ, N≤n → IsIso ((p n).f j))
    (C : D) (hc : CountablyCompact C) (f : C ⟶ (Q).obj Y) :
    ∃ (N : ℕ) (g : C ⟶ (Q).obj (X N)), f = g ≫ (Q).map (p N) := by
  let hS := telescopeSequence_shortExact X v p hp he
  let T := DerivedCategory.triangleOfSES hS
  have hT : T ∈ distTriang D := DerivedCategory.triangleOfSES_distinguished hS
  have hzero : (f ≫ T.mor₃) ≫ (S).map ((Q).map (difference X v)) = 0 := by
    change (f ≫ T.mor₃) ≫ T.mor₁⟦(1:ℤ)⟧' = 0
    rw [assoc,comp_distTriang_mor_zero₃₁ T hT,comp_zero]
  obtain ⟨b,hbEq⟩ := T.coyoneda_exact₃ hT f
    (shiftedDifferenceHom_injective_zero X v C hc (f ≫ T.mor₃) hzero)
  obtain ⟨s,g,hb⟩ := hc _ (Cofan.mk (derivedSum X) (derivedIn X)) (derivedSumIsColimit X) b
  change b = ∑ n ∈ s, g n ≫ derivedIn X n at hb
  let N := s.sup id
  let lift (n : ℕ) : X n ⟶ X N :=
    if hn : n≤N then (Functor.ofSequence v).map (homOfLE hn) else 0
  have hcompat : ∀ n ∈ s, lift n ≫ p N = p n := by
    intro n hn
    have hle : n≤N := Finset.le_sup (f := id) hn
    dsimp [lift]
    rw [dif_pos hle]
    exact (sequenceCocone X v p hp).w (homOfLE hle)
  refine ⟨N,∑ n ∈ s, g n ≫ (Q).map (lift n),?_⟩
  change f = _ ≫ (Q).map (p N)
  change f = b ≫ (Q).map (sumDesc X p) at hbEq
  rw [hbEq,hb,Preadditive.sum_comp,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro n hn
  rw [assoc,← (Q).map_comp,inclusion_desc,assoc,← (Q).map_comp,hcompat n hn]

/-- Each actual good upper truncation telescope is canonically isomorphic
to the original complex in the derived category. -/
noncomputable def upper_telescope_iso (X : K) :
    (Q).obj (telescope (upper X) (upperStep X)) ≅ (Q).obj X := by
  let f := telescopeComparison (upper X) (upperStep X) (upperInclusion X) (upperStep_comp X)
  letI : QuasiIso f := telescopeComparison_quasiIso _ _ _ _ (upperEventual X)
  exact asIso ((Q).map f)

/-- Each actual brutal lower truncation telescope is canonically isomorphic
to the original complex in the derived category. -/
noncomputable def lower_telescope_iso (X : K) :
    (Q).obj (telescope (lower X) (lowerStep X)) ≅ (Q).obj X := by
  let f := telescopeComparison (lower X) (lowerStep X) (lowerInclusion X) (lowerStep_comp X)
  letI : QuasiIso f := telescopeComparison_quasiIso _ _ _ _ (lowerEventual X)
  exact asIso ((Q).map f)

theorem cohomology_zero_of_degree_zero (X : K) (j : ℤ) (h : IsZero (X.X j)) :
    IsZero ((DerivedCategory.homologyFunctor A j).obj ((Q).obj X)) := by
  have hH : IsZero (X.homology j) :=
    ShortComplex.isZero_homology_of_isZero_X₂ (X.sc j) h
  exact hH.of_iso ((DerivedCategory.homologyFunctorFactors A j).app X)

theorem factor_cohomology_zero {C : D} {X Y : K} (e : (Q).obj X ≅ C)
    (p : Y ⟶ X) (t : C ⟶ (Q).obj Y) (ht : e.inv = t ≫ (Q).map p)
    (j : ℤ) (hz : IsZero (Y.X j)) :
    IsZero ((DerivedCategory.homologyFunctor A j).obj C) := by
  let F := DerivedCategory.homologyFunctor A j
  have hH := cohomology_zero_of_degree_zero Y j hz
  have hId : t ≫ (Q).map p ≫ e.hom = 𝟙 C := by
    rw [← assoc,← ht,e.inv_hom_id]
  have hmap := congrArg (fun k => F.map k) hId
  change F.map (t ≫ (Q).map p ≫ e.hom) = F.map (𝟙 C) at hmap
  rw [Functor.map_comp,Functor.map_comp,CategoryTheory.Functor.map_id,hH.eq_of_tgt (F.map t) 0,zero_comp] at hmap
  exact (IsZero.iff_id_eq_zero _).2 hmap.symm

/-- Exercise 14.5: compactness implies bounded cohomology in the actual
derived category D(R). In fact countable compactness suffices. -/
theorem compact_bounded (C : D) (hc : CountablyCompact C) :
    ∃ a b : ℕ, ∀ j : ℤ, ((a:ℤ)<j ∨ j< -(b:ℤ)) →
      IsZero ((DerivedCategory.homologyFunctor A j).obj C) := by
  let X := (Q).objPreimage C
  let e := (Q).objObjPreimageIso C
  obtain ⟨a,t,ht⟩ := compact_factorization (upper X) (upperStep X) (upperInclusion X)
    (upperStep_comp X) (upperEventual X) C hc e.inv
  obtain ⟨b,t',ht'⟩ := compact_factorization (lower X) (lowerStep X) (lowerInclusion X)
    (lowerStep_comp X) (lowerEventual X) C hc e.inv
  refine ⟨a,b,?_⟩
  intro j hj
  rcases hj with h | h
  · exact factor_cohomology_zero e (upperInclusion X a) t ht j (upper_zero_above X a j h)
  · exact factor_cohomology_zero e (lowerInclusion X b) t' ht' j (lower_zero_below X b j h)

/-- The actual canonical direct-sum comparison in the definition of
compactness. It is a homomorphism of the actual derived Hom groups. -/
noncomputable def compactComparison {I : Type*} [DecidableEq I] (C : D) (F : Discrete I ⥤ D)
    (c : Cocone F) : (⨁ i : I, (C ⟶ F.obj ⟨i⟩)) →+ (C ⟶ c.pt) :=
  DirectSum.toAddMonoid (fun i => Preadditive.rightComp C (c.ι.app ⟨i⟩))

/-- The textbook all-small-index compactness condition (for small indices;
the same definition is universe-polymorphic). -/
def Compact (C : D) : Prop :=
  ∀ (I : Type) [DecidableEq I] (F : Discrete I ⥤ D) (c : Cocone F), IsColimit c →
    Function.Bijective (compactComparison C F c)

theorem countablyCompact_of_compact (C : D) (hC : Compact C) : CountablyCompact C := by
  classical
  intro F c hc f
  obtain ⟨x,hx⟩ := (hC ℕ F c hc).2 f
  refine ⟨x.support, fun n => x n, ?_⟩
  calc
    f = compactComparison C F c x := hx.symm
    _ = compactComparison C F c (∑ n ∈ x.support, DirectSum.of _ n (x n)) := by rw [DirectSum.sum_support_of]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      exact DirectSum.toAddMonoid_of (fun i : ℕ => Preadditive.rightComp C (c.ι.app ⟨i⟩)) n (x n)

theorem compact_bounded_of_standard (C : D) (hc : Compact C) :
    ∃ a b : ℕ, ∀ j : ℤ, ((a:ℤ)<j ∨ j< -(b:ℤ)) →
      IsZero ((DerivedCategory.homologyFunctor A j).obj C) :=
  compact_bounded C (countablyCompact_of_compact C hc)

end Factorization

end MathLibrary.HomologicalAlgebra.CompactTruncations
