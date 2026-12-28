import MathLibrary.HomologicalAlgebra.FilteredExtensionSpectrum
import Mathlib.Algebra.Homology.Double

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex ZeroObject
open MathLibrary.HomologicalAlgebra.FilteredExtensionSpectrum
namespace MathLibrary.HomologicalAlgebra.FilteredTwoTermSpectrum

abbrev A := ModuleCat.{0} ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev S (m : ℕ) := ModuleCat.of ℤ (ZMod m)

def mulMap (m : ℕ) : Z ⟶ Z :=
  ModuleCat.ofHom ((m:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

theorem mul_mono (m : ℕ) (hm : m ≠ 0) : Mono (mulMap m) :=
  (cyclicIntegerSequence_shortExact hm).mono_f

theorem mul_ker (m : ℕ) (hm : m ≠ 0) : LinearMap.ker (mulMap m).hom = ⊥ :=
  LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp (mul_mono m hm))

noncomputable def X (n : ℤ) : A := if n=1 ∨ n=0 then Z else 0

noncomputable def d (m : ℕ) (i j : ℤ) : X i ⟶ X j :=
  if h : i=1 ∧ j=0 then
    eqToHom (by rw [h.1]; rfl) ≫ mulMap m ≫ eqToHom (by rw [h.2]; rfl)
  else 0

theorem d_main (m : ℕ) : d m 1 0 = mulMap m := by
  unfold d
  rw [dif_pos (by decide)]
  simp

theorem d_else (m : ℕ) (i j : ℤ) (h : ¬ (i=1 ∧ j=0)) : d m i j = 0 := dif_neg h

/-- Actual two-term chain complex with literal multiplication map. -/
noncomputable def T (m : ℕ) : ChainComplex A ℤ where
  X := X
  d := d m
  shape i j hij := d_else m i j (by
    rintro ⟨rfl,rfl⟩
    exact hij rfl)
  d_comp_d' i j k _ _ := by
    by_cases h : i=1 ∧ j=0
    · rcases h with ⟨rfl,rfl⟩
      rw [d_else m 0 k (by omega),comp_zero]
    · rw [d_else m i j h,zero_comp]

theorem T_outside (m : ℕ) (n : ℤ) (hn0 : n≠0) (hn1 : n≠1) :
    IsZero ((T m).X n) := by
  change IsZero (if n=1 ∨ n=0 then Z else 0)
  rw [if_neg (by omega)]
  exact isZero_zero _

/-- F_p includes the whole degree n iff n≤p. For degrees outside the two
terms the underlying module is the zero object. -/
noncomputable def Fil (p n : ℤ) : Submodule ℤ (X n) :=
  if n≤p then ⊤ else ⊥

theorem Fil_mono (n : ℤ) : Monotone (fun p => Fil p n) := by
  intro p q hpq
  change (if n≤p then (⊤ : Submodule ℤ (X n)) else ⊥) ≤ (if n≤q then ⊤ else ⊥)
  split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega

theorem Fil_closed (m : ℕ) (p n : ℤ) :
    (Fil p n).map ((T m).d n (n-1)).hom ≤ Fil p (n-1) := by
  by_cases h : n≤p
  · have hh : n-1≤p := by omega
    simp [Fil,hh]
  · simp [Fil,h]

theorem Fil_low (m : ℕ) (p n : ℤ) (hp : p<0) : Fil p n = ⊥ := by
  by_cases h : n=0 ∨ n=1
  · have hn : ¬ n≤p := by omega
    simp [Fil,hn]
  · letI : Subsingleton (X n) := ModuleCat.isZero_iff_subsingleton.mp (T_outside m n (by omega) (by omega))
    ext x
    simp [Subsingleton.elim x 0]

theorem Fil_high (m : ℕ) (p n : ℤ) (hp : 1≤p) : Fil p n = ⊤ := by
  by_cases h : n=0 ∨ n=1
  · have hn : n≤p := by omega
    simp [Fil,hn]
  · letI : Subsingleton (X n) := ModuleCat.isZero_iff_subsingleton.mp (T_outside m n (by omega) (by omega))
    ext x
    simp [Subsingleton.elim x 0]

/-- Literal cycle and boundary submodules in the cited source formulas. -/
noncomputable def Zr (m : ℕ) (r p n : ℤ) : Submodule ℤ (X n) :=
  Fil p n ⊓ (Fil (p-r) (n-1)).comap ((T m).d n (n-1)).hom

noncomputable def Br (m : ℕ) (r p n : ℤ) : Submodule ℤ (X n) :=
  Fil p n ⊓ (Fil (p+r) (n+1)).map ((T m).d (n+1) n).hom

theorem Z_degree_one (m : ℕ) (hm : m≠0) (r p : ℤ) :
    Zr m r p 1 = if 1≤p ∧ 0≤p-r then ⊤ else ⊥ := by
  unfold Zr Fil
  change (if 1≤p then ⊤ else ⊥) ⊓
    (if 0≤p-r then (⊤ : Submodule ℤ (X 0)) else ⊥).comap (d m 1 0).hom = _
  rw [d_main]
  split_ifs <;> (simp_all [mul_ker m hm]; try omega)

theorem Z_degree_zero (m : ℕ) (r p : ℤ) :
    Zr m r p 0 = Fil p 0 := by
  unfold Zr
  change _ ⊓ (Fil (p-r) (-1)).comap (d m 0 (-1)).hom = _
  rw [d_else m 0 (-1) (by decide)]
  simp

theorem B_degree_one (m : ℕ) (r p : ℤ) :
    Br m r p 1 = ⊥ := by
  unfold Br
  change _ ⊓ (Fil (p+r) 2).map (d m 2 1).hom = _
  rw [d_else m 2 1 (by decide)]
  simp

theorem B_degree_zero (m : ℕ) (r p : ℤ) :
    Br m r p 0 = if 0≤p ∧ 1≤p+r then LinearMap.range (mulMap m).hom else ⊥ := by
  unfold Br Fil
  change (if 0≤p then ⊤ else ⊥) ⊓
    (if 1≤p+r then (⊤ : Submodule ℤ (X 1)) else ⊥).map (d m 1 0).hom = _
  rw [d_main]
  split_ifs <;> simp_all

noncomputable def num (m : ℕ) (r p n : ℤ) : Submodule ℤ (X n) :=
  if r=0 then Fil p n else Zr m r p n

noncomputable def den (m : ℕ) (r p n : ℤ) : Submodule ℤ (X n) :=
  if r=0 then Fil (p-1) n else Zr m (r-1) (p-1) n ⊔ Br m (r-1) p n

noncomputable def term (m : ℕ) (r p q : ℤ) : A :=
  subQuot (X (p+q)) (num m r p (p+q)) (den m r p (p+q))

theorem den_le_num (m : ℕ) (hm : m≠0) (r p n : ℤ) (_hr : 0≤r) :
    den m r p n ≤ num m r p n := by
  by_cases h : r=0
  · simp [num,den,h,Fil_mono n (show p-1≤p by omega)]
  · by_cases hn : n=1
    · subst n
      simp [num,den,h,Z_degree_one m hm,B_degree_one]
      split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega
    · by_cases hn' : n=0
      · subst n
        simp [num,den,h,Z_degree_zero]
        exact ⟨Fil_mono 0 (show p-1≤p by omega),inf_le_left⟩
      · letI : Subsingleton (X n) := ModuleCat.isZero_iff_subsingleton.mp (T_outside m n hn' hn)
        intro x hx
        rw [Subsingleton.elim x (0 : X n)]
        exact Submodule.zero_mem _

noncomputable def topBotIso (M : A) : subQuot M ⊤ ⊥ ≅ M := by
  let U : Submodule ℤ M := ⊤
  letI : Module ℤ U := U.module
  let e := Submodule.topEquiv (R := ℤ) (M := M)
  exact subQuotBot M ⊤ ≪≫ moduleAddIso e.toAddEquiv

theorem range_reduction_ker (m : ℕ) (hm : m≠0) :
    LinearMap.range (mulMap m).hom = LinearMap.ker (cyclicIntegerSequence m).g.hom := by
  ext x
  change (∃ y : ℤ, (m:ℤ)*y=x) ↔ (x : ZMod m) = 0
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (cyclicIntegerSequence_shortExact hm).exact x).symm

noncomputable def topRangeIso (m : ℕ) (hm : m≠0) :
    subQuot Z ⊤ (LinearMap.range (mulMap m).hom) ≅ S m :=
  subQuotTop Z _ ≪≫
    (((Submodule.quotEquivOfEq _ _ (range_reduction_ker m hm)).trans
      ((cyclicIntegerSequence m).g.hom.quotKerEquivOfSurjective ZMod.intCast_surjective))).toModuleIso

theorem early_num_one (m : ℕ) (hm : m≠0) (r : ℤ) (hr : 0≤r) (hr1 : r≤1) :
    num m r 1 1 = ⊤ := by
  obtain rfl | rfl : r=0 ∨ r=1 := by omega
  · simp [num,Fil]
  · simp [num, Z_degree_one m hm]

theorem early_den_one (m : ℕ) (hm : m≠0) (r : ℤ) (hr : 0≤r) (hr1 : r≤1) :
    den m r 1 1 = ⊥ := by
  obtain rfl | rfl : r=0 ∨ r=1 := by omega
  · simp [den,Fil]
  · simp [den,Z_degree_one m hm,B_degree_one]

theorem early_num_zero (m : ℕ) (r : ℤ) :
    num m r 0 0 = ⊤ := by
  simp [num, Z_degree_zero,Fil]

theorem early_den_zero (m : ℕ) (r : ℤ) (hr : 0≤r) (hr1 : r≤1) :
    den m r 0 0 = ⊥ := by
  obtain rfl | rfl : r=0 ∨ r=1 := by omega
  · simp [den,Fil]
  · simp [den, Z_degree_zero, B_degree_zero,Fil]

theorem late_den_zero (m : ℕ) (r : ℤ) (hr : 2≤r) :
    den m r 0 0 = LinearMap.range (mulMap m).hom := by
  have h : r≠0 := by omega
  have h' : ¬ r-1 < 1 := by omega
  simp [den,h,Z_degree_zero,B_degree_zero,Fil,h']

theorem early_one_eq (m : ℕ) (hm : m≠0) (r : ℤ) (hr : 0≤r) (hr1 : r≤1) :
    term m r 1 0 = subQuot Z ⊤ ⊥ := by
  change subQuot Z (num m r 1 1) (den m r 1 1) = _
  exact congrArg₂ (subQuot Z) (early_num_one m hm r hr hr1) (early_den_one m hm r hr hr1)

noncomputable def early_one (m : ℕ) (hm : m≠0) (r : ℤ) (hr : 0≤r) (hr1 : r≤1) :
    term m r 1 0 ≅ Z :=
  eqToIso (early_one_eq m hm r hr hr1) ≪≫ topBotIso Z

theorem early_zero_eq (m : ℕ) (r : ℤ) (hr : 0≤r) (hr1 : r≤1) :
    term m r 0 0 = subQuot Z ⊤ ⊥ := by
  change subQuot Z (num m r 0 0) (den m r 0 0) = _
  exact congrArg₂ (subQuot Z) (early_num_zero m r) (early_den_zero m r hr hr1)

noncomputable def early_zero (m : ℕ) (r : ℤ) (hr : 0≤r) (hr1 : r≤1) :
    term m r 0 0 ≅ Z :=
  eqToIso (early_zero_eq m r hr hr1) ≪≫ topBotIso Z

noncomputable def late_zero (m : ℕ) (hm : m≠0) (r : ℤ) (hr : 2≤r) :
    term m r 0 0 ≅ S m := by
  have h : term m r 0 0 = subQuot Z ⊤ (LinearMap.range (mulMap m).hom) := by
    change subQuot Z (num m r 0 0) (den m r 0 0) = _
    exact congrArg₂ (subQuot Z) (early_num_zero m r) (late_den_zero m r hr)
  exact eqToIso h ≪≫ topRangeIso m hm

theorem num_eq_den_one (m : ℕ) (hm : m≠0) (r p : ℤ) (hr : 0≤r)
    (h : p≠1 ∨ 2≤r) : num m r p 1 = den m r p 1 := by
  by_cases hr0 : r=0
  · simp [num,den,hr0,Fil]
    split_ifs <;> first | rfl | omega
  · simp [num,den,hr0,Z_degree_one m hm,B_degree_one]
    split_ifs <;> first | rfl | omega

theorem num_eq_den_zero (m : ℕ) (r p : ℤ) (hp : p≠0) :
    num m r p 0 = den m r p 0 := by
  by_cases hr0 : r=0
  · simp [num,den,hr0,Fil]
    split_ifs <;> first | rfl | omega
  · simp [num,den,hr0,Z_degree_zero,B_degree_zero,Fil]
    split_ifs <;> simp <;> omega

theorem term_outside (m : ℕ) (hm : m≠0) (r p q : ℤ) (hr : 0≤r)
    (h0 : (p,q)≠(0,0)) (h1 : (p,q)≠(1,0) ∨ 2≤r) :
    IsZero (term m r p q) := by
  have he : num m r p (p+q) = den m r p (p+q) := by
    by_cases hn : p+q=1
    · rw [hn]
      apply num_eq_den_one m hm r p hr
      by_cases hp : p=1
      · right
        rcases h1 with hh|hh
        · exact False.elim (hh (Prod.ext hp (by omega)))
        · exact hh
      · exact Or.inl hp
    · by_cases hn' : p+q=0
      · rw [hn']
        apply num_eq_den_zero
        intro hp
        exact h0 (Prod.ext hp (by omega))
      · letI : Subsingleton (X (p+q)) :=
          ModuleCat.isZero_iff_subsingleton.mp (T_outside m (p+q) hn' hn)
        ext x
        rw [Subsingleton.elim x (0 : X (p+q))]
        simp
  unfold term
  rw [← he]
  exact subQuotSelfZero _ _


noncomputable def topClass (M : A) (x : M) : subQuot M ⊤ ⊥ := by
  let P : Submodule ℤ M := ⊤
  letI : Module ℤ P := P.module
  exact Submodule.Quotient.mk (⟨x,by simp [P]⟩ : P)

theorem topBotIso_class (M : A) (x : M) : (topBotIso M).hom (topClass M x) = x := rfl

theorem topBotIso_inv_class (M : A) (x : M) : (topBotIso M).inv x = topClass M x := by
  apply (ModuleCat.mono_iff_injective (topBotIso M).hom).mp inferInstance
  rw [Iso.inv_hom_id_apply,topBotIso_class]

noncomputable def oneClass (m : ℕ) (hm : m≠0) (x : ℤ) : term m 1 1 0 :=
  (eqToIso (early_one_eq m hm 1 (by decide) (by decide))).inv (topClass Z x)

noncomputable def zeroClass (m : ℕ) (x : ℤ) : term m 1 0 0 :=
  (eqToIso (early_zero_eq m 1 (by decide) (by decide))).inv (topClass Z x)

/-- The actual first page differential on the two literal quotients. -/
noncomputable def D1 (m : ℕ) (hm : m≠0) : term m 1 1 0 ⟶ term m 1 0 0 :=
  (early_one m hm 1 (by decide) (by decide)).hom ≫
    mulMap m ≫ (early_zero m 1 (by decide) (by decide)).inv

theorem D1_on_class (m : ℕ) (hm : m≠0) (x : ℤ) :
    D1 m hm (oneClass m hm x) = zeroClass m ((T m).d 1 0 x) := by
  have h : (early_one m hm 1 (by decide) (by decide)).hom (oneClass m hm x) = x := by
    unfold early_one oneClass
    change (topBotIso Z).hom ((eqToIso (early_one_eq m hm 1 (by decide) (by decide))).hom
      ((eqToIso (early_one_eq m hm 1 (by decide) (by decide))).inv (topClass Z x))) = x
    rw [Iso.inv_hom_id_apply,topBotIso_class]
  change (early_zero m 1 (by decide) (by decide)).inv (mulMap m
    ((early_one m hm 1 (by decide) (by decide)).hom (oneClass m hm x))) =
    zeroClass m (d m 1 0 x)
  rw [h,d_main]
  unfold early_zero zeroClass
  change (eqToIso (early_zero_eq m 1 (by decide) (by decide))).inv
    ((topBotIso Z).inv (mulMap m x)) =
      (eqToIso (early_zero_eq m 1 (by decide) (by decide))).inv (topClass Z (mulMap m x))
  rw [topBotIso_inv_class]

theorem D1_mono (m : ℕ) (hm : m≠0) : Mono (D1 m hm) := by
  letI := mul_mono m hm
  unfold D1
  infer_instance

noncomputable def pageD (m : ℕ) (hm : m≠0) (r : ℤ) (i j : ℤ × ℤ) :
    term m r i.1 i.2 ⟶ term m r j.1 j.2 :=
  if h : r=1 ∧ i=(1,0) ∧ j=(0,0) then by
    rcases h with ⟨rfl,rfl,rfl⟩
    exact D1 m hm
  else 0

theorem pageD_main (m : ℕ) (hm : m≠0) : pageD m hm 1 (1,0) (0,0) = D1 m hm := by
  unfold pageD
  rw [dif_pos ⟨rfl,rfl,rfl⟩]

theorem pageD_else (m : ℕ) (hm : m≠0) (r : ℤ) (i j : ℤ × ℤ)
    (h : ¬ (r=1 ∧ i=(1,0) ∧ j=(0,0))) : pageD m hm r i j = 0 := dif_neg h

/-- Actual page chain complex, with every object the actual source's
quotient of cycle and boundary submodules. -/
noncomputable def page (m : ℕ) (hm : m≠0) (r : ℤ) :
    HomologicalComplex A (FilteredExtensionSpectrum.shape r) where
  X i := term m r i.1 i.2
  d := pageD m hm r
  shape i j hij := pageD_else m hm r i j (by
    rintro ⟨rfl,rfl,rfl⟩
    exact hij (by change ((0,0):ℤ×ℤ)+(1,0)=(1,0); decide))
  d_comp_d' i j k _ _ := by
    by_cases h : r=1 ∧ i=(1,0) ∧ j=(0,0)
    · rcases h with ⟨rfl,rfl,rfl⟩
      rw [pageD_else m hm 1 (0,0) k (by simp),comp_zero]
    · rw [pageD_else m hm r i j h,zero_comp]

theorem page_d_class (m : ℕ) (hm : m≠0) (x : ℤ) :
    ((page m hm 1).d (1,0) (0,0)) (oneClass m hm x) =
      zeroClass m ((T m).d 1 0 x) := by
  change pageD m hm 1 (1,0) (0,0) _ = _
  rw [pageD_main,D1_on_class]


noncomputable def mulCoker (m : ℕ) (hm : m≠0) : cokernel (mulMap m) ≅ S m :=
  ModuleCat.cokernelIsoRangeQuotient (mulMap m) ≪≫
    ((Submodule.quotEquivOfEq _ _ (range_reduction_ker m hm)).trans
      ((cyclicIntegerSequence m).g.hom.quotKerEquivOfSurjective
        ZMod.intCast_surjective)).toModuleIso

noncomputable def D1Coker (m : ℕ) (hm : m≠0) : cokernel (D1 m hm) ≅ S m := by
  let e := early_one m hm 1 (by decide) (by decide)
  let e' := early_zero m 1 (by decide) (by decide)
  let f := mulMap m ≫ e'.inv
  have hf : e.hom ≫ f = D1 m hm := by unfold D1 e f e'; rfl
  let e0 : cokernel (D1 m hm) ≅ cokernel f :=
    IsColimit.coconePointUniqueUpToIso (cokernel.ofIsoComp (D1 m hm) f e hf)
      (colimit.isColimit (parallelPair f 0))
  exact e0 ≪≫ cokernelCompIsIso (mulMap m) e'.inv ≪≫ mulCoker m hm

noncomputable def page1H0 (m : ℕ) (hm : m≠0) : (page m hm 1).homology (0,0) ≅ S m := by
  let P := page m hm 1
  let C := P.sc' (1,0) (0,0) (-1,0)
  have hg : C.g = 0 := pageD_else m hm 1 (0,0) (-1,0) (by decide)
  have hf : C.f = D1 m hm := pageD_main m hm
  have hi : (FilteredExtensionSpectrum.shape 1).prev (0,0) = (1,0) :=
    ComplexShape.prev_eq' _ (by change ((0,0):ℤ×ℤ)+(1,0)=(1,0); decide)
  have hk : (FilteredExtensionSpectrum.shape 1).next (0,0) = (-1,0) :=
    ComplexShape.next_eq' _ (by change ((-1,0):ℤ×ℤ)+(1,0)=(0,0); decide)
  exact P.homologyIsoSc' (1,0) (0,0) (-1,0) hi hk ≪≫
    (ShortComplex.HomologyData.ofHasCokernel C hg).left.homologyIso ≪≫
      cokernelIsoOfEq hf ≪≫ D1Coker m hm

theorem page1H1Zero (m : ℕ) (hm : m≠0) : IsZero ((page m hm 1).homology (1,0)) := by
  let P := page m hm 1
  let C := P.sc' (2,0) (1,0) (0,0)
  have hf : C.f = 0 := pageD_else m hm 1 (2,0) (1,0) (by decide)
  have hg : C.g = D1 m hm := pageD_main m hm
  have hi : (FilteredExtensionSpectrum.shape 1).prev (1,0) = (2,0) :=
    ComplexShape.prev_eq' _ (by change ((1,0):ℤ×ℤ)+(1,0)=(2,0); decide)
  have hk : (FilteredExtensionSpectrum.shape 1).next (1,0) = (0,0) :=
    ComplexShape.next_eq' _ (by change ((0,0):ℤ×ℤ)+(1,0)=(1,0); decide)
  letI : Mono (D1 m hm) := D1_mono m hm
  exact (isZero_kernel_of_mono (D1 m hm)).of_iso
    (P.homologyIsoSc' (2,0) (1,0) (0,0) hi hk ≪≫
      (ShortComplex.HomologyData.ofHasKernel C hf).left.homologyIso ≪≫ kernelIsoOfEq hg)

noncomputable def pageHomologyZeroD (m : ℕ) (hm : m≠0) (r : ℤ) (h : r≠1) (i : ℤ×ℤ) :
    (page m hm r).homology i ≅ term m r i.1 i.2 :=
  (ShortComplex.HomologyData.ofZeros ((page m hm r).sc i)
    (pageD_else m hm r _ _ (by tauto))
    (pageD_else m hm r _ _ (by tauto))).left.homologyIso

theorem page1HomologyOutside (m : ℕ) (hm : m≠0) (i : ℤ×ℤ) (h0 : i≠(0,0)) (h1 : i≠(1,0)) :
    IsZero ((page m hm 1).homology i) := by
  let P := page m hm 1
  let e : P.homology i ≅ term m 1 i.1 i.2 :=
    (ShortComplex.HomologyData.ofZeros (P.sc i)
      (pageD_else m hm 1 _ i (by tauto))
      (pageD_else m hm 1 i _ (by tauto))).left.homologyIso
  exact (term_outside m hm 1 i.1 i.2 (by decide) h0 (Or.inl h1)).of_iso e

theorem page1HomologyNonzeroOnly (m : ℕ) (hm : m≠0) (i : ℤ×ℤ) (hi : i≠(0,0)) :
    IsZero ((page m hm 1).homology i) := by
  by_cases h1 : i=(1,0)
  · subst i; exact page1H1Zero m hm
  · exact page1HomologyOutside m hm i hi h1

noncomputable def earlyTermsIso (m : ℕ) (hm : m≠0) (r r' : ℤ)
    (hr : 0≤r) (hr' : 0≤r') (hr1 : r≤1) (hr1' : r'≤1) (i : ℤ×ℤ) :
    term m r i.1 i.2 ≅ term m r' i.1 i.2 := by
  by_cases h0 : i=(0,0)
  · subst i
    exact early_zero m r hr hr1 ≪≫ (early_zero m r' hr' hr1').symm
  · by_cases h1 : i=(1,0)
    · subst i
      exact early_one m hm r hr hr1 ≪≫ (early_one m hm r' hr' hr1').symm
    · exact (term_outside m hm r i.1 i.2 hr h0 (Or.inl h1)).iso
        (term_outside m hm r' i.1 i.2 hr' h0 (Or.inl h1))

noncomputable def lateTermsIso (m : ℕ) (hm : m≠0) (r r' : ℤ)
    (hr : 2≤r) (hr' : 2≤r') (i : ℤ×ℤ) :
    term m r i.1 i.2 ≅ term m r' i.1 i.2 := by
  by_cases h0 : i=(0,0)
  · subst i
    exact late_zero m hm r hr ≪≫ (late_zero m hm r' hr').symm
  · exact (term_outside m hm r i.1 i.2 (by omega) h0 (Or.inr hr)).iso
      (term_outside m hm r' i.1 i.2 (by omega) h0 (Or.inr hr'))

/-- Actual spectral sequence of the specified filtered two-term complex, in
the sense of the exact source quotient formulas and the actual representative
differential verified above. All successive page isomorphisms are calculated. -/
noncomputable def spectral (m : ℕ) (hm : m≠0) : SpectralSequence A FilteredExtensionSpectrum.shape 0 where
  page r _ := page m hm r
  iso r r' i hrr' hr := by
    obtain rfl : r'=r+1 := hrr'.symm
    by_cases h : r=1
    · subst r
      by_cases h0 : i=(0,0)
      · subst i
        exact page1H0 m hm ≪≫ (late_zero m hm 2 (by decide)).symm
      · exact (page1HomologyNonzeroOnly m hm i h0).iso
          (term_outside m hm 2 i.1 i.2 (by decide) h0 (Or.inr (by decide)))
    · by_cases h0 : r=0
      · subst r
        exact pageHomologyZeroD m hm 0 (by decide) i ≪≫
          earlyTermsIso m hm 0 1 (by decide) (by decide) (by decide) (by decide) i
      · exact pageHomologyZeroD m hm r h i ≪≫
          lateTermsIso m hm r (r+1) (by omega) (by omega) i

end MathLibrary.HomologicalAlgebra.FilteredTwoTermSpectrum
