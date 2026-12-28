import MathLibrary.HomologicalAlgebra.DyadicLocalizationExt
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.Double

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite ZeroObject HomologicalComplex

namespace MathLibrary.HomologicalAlgebra.DyadicTowerLimit

section GeneralTower

variable {R : Type} [Ring R] (M : ℕ → ModuleCat.{0} R) (u : ∀ n, M (n+1) ⟶ M n)

/-- Actual categorical countable inverse tower. -/
def tower : ℕᵒᵖ ⥤ ModuleCat.{0} R := Functor.ofOpSequence u

/-- The literal product difference map of the source's inverse-limit model. -/
def delta : (∀ n, M n) →ₗ[R] (∀ n, M n) where
  toFun a n := a n - u n (a (n+1))
  map_add' a b := by
    funext n
    change a n + b n - (u n).hom (a (n+1)+b (n+1)) =
      (a n - (u n).hom (a (n+1))) + (b n - (u n).hom (b (n+1)))
    rw [map_add]
    abel
  map_smul' r a := by
    funext n
    change r • a n - (u n).hom (r • a (n+1)) = r • (a n - (u n).hom (a (n+1)))
    rw [map_smul, smul_sub]

abbrev prodModule := ModuleCat.of R (∀ n, M n)

abbrev kernelModule := ModuleCat.of R (LinearMap.ker (delta M u))

theorem compatible (a : LinearMap.ker (delta M u)) (n : ℕ) :
    u n (a.val (n+1)) = a.val n := by
  have h := congrFun a.property n
  change a.val n - u n (a.val (n+1)) = 0 at h
  exact (sub_eq_zero.mp h).symm

def projection (n : ℕ) : kernelModule M u ⟶ M n :=
  ModuleCat.ofHom ((LinearMap.proj n :
    (∀ n, M n) →ₗ[R] M n).comp (LinearMap.ker (delta M u)).subtype)

theorem projection_compatible (n : ℕ) :
    projection M u (n+1) ≫ u n = projection M u n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact compatible M u a n

/-- Actual cone consisting of all compatible elements. -/
def kernelCone : Cone (tower M u) where
  pt := kernelModule M u
  π := NatTrans.ofOpSequence (projection M u) (by
    intro n
    simp only [Functor.const_obj_map,tower,Functor.ofOpSequence_map_homOfLE_succ]
    exact (projection_compatible M u n).symm)

def coneValue (s : Cone (tower M u)) (n : ℕ) : s.pt ⟶ M n := s.π.app ⟨n⟩

theorem coneAdjacent (s : Cone (tower M u)) (n : ℕ) (x : s.pt) :
    u n (coneValue M u s (n+1) x) = coneValue M u s n x := by
  have h := s.w (homOfLE (Nat.le_add_right n 1)).op
  rw [show (tower M u).map (homOfLE (Nat.le_add_right n 1)).op = u n from
    Functor.ofOpSequence_map_homOfLE_succ u n] at h
  exact congrArg (fun f : s.pt ⟶ M n => f x) h

def coneLift (s : Cone (tower M u)) : s.pt ⟶ kernelModule M u :=
  ModuleCat.ofHom {
    toFun x := ⟨fun n => coneValue M u s n x, by
      funext n
      change coneValue M u s n x - u n (coneValue M u s (n+1) x) = 0
      rw [coneAdjacent M u s n x,sub_self]⟩
    map_add' a b := by
      apply Subtype.ext
      funext n
      exact map_add (coneValue M u s n).hom a b
    map_smul' r a := by
      apply Subtype.ext
      funext n
      exact map_smul (coneValue M u s n).hom r a }

/-- Universal property, not merely a concrete set of compatible sequences. -/
def kernelConeIsLimit : IsLimit (kernelCone M u) where
  lift := coneLift M u
  fac s j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  uniq s f hf := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact congrArg (fun g : s.pt ⟶ M n => g x) (hf ⟨n⟩)

noncomputable def actualLimitIso : limit (tower M u) ≅ kernelModule M u :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (kernelConeIsLimit M u)

/-- The actual difference map is surjective whenever every transition is. -/
theorem delta_surjective (h : ∀ n, Function.Surjective (u n)) :
    Function.Surjective (delta M u) := by
  classical
  intro b
  choose pre hp using h
  let a : ∀ n, M n := fun n => Nat.rec (motive := fun i => M i) 0
    (fun k x => pre k (x-b k)) n
  refine ⟨a,?_⟩
  funext n
  change a n - u n (a (n+1)) = b n
  have hh : a (n+1) = pre n (a n-b n) := rfl
  rw [hh,hp]
  abel

theorem delta_cokernel_zero (h : ∀ n, Function.Surjective (u n)) :
    IsZero (cokernel (ModuleCat.ofHom (delta M u))) := by
  letI : Epi (ModuleCat.ofHom (delta M u)) := (ModuleCat.epi_iff_surjective _).mpr (delta_surjective M u h)
  exact isZero_cokernel_of_epi _


abbrev deltaArrow := ModuleCat.ofHom (delta M u)

/-- The literal two-term Δ model, placed in cochain degrees 0 and 1.
No general comparison with the right derived inverse-limit functor is assumed. -/
noncomputable def deltaComplex : CochainComplex (ModuleCat.{0} R) ℤ :=
  HomologicalComplex.double (deltaArrow M u)
    (show (ComplexShape.up ℤ).Rel 0 1 from rfl)

noncomputable def deltaX0 : (deltaComplex M u).X 0 ≅ prodModule M :=
  doubleXIso₀ _ _

noncomputable def deltaX1 : (deltaComplex M u).X 1 ≅ prodModule M :=
  doubleXIso₁ _ _ (by decide)

theorem delta_d_coordinate :
    (deltaComplex M u).d 0 1 ≫ (deltaX1 M u).hom =
      (deltaX0 M u).hom ≫ deltaArrow M u := by
  change (double _ _).d 0 1 ≫ _ = _
  rw [double_d _ _ (by decide)]
  simp [deltaX0,deltaX1]

noncomputable def H0_kernel : (deltaComplex M u).homology 0 ≅ kernel (deltaArrow M u) := by
  let T := deltaComplex M u
  let S := T.sc' (-1) 0 1
  have hf : S.f=0 := double_d_eq_zero₀ (deltaArrow M u) (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (-1) 0 (by decide)
  have hi : (ComplexShape.up ℤ).prev 0 = -1 :=
    ComplexShape.prev_eq' _ (by rfl)
  have hk : (ComplexShape.up ℤ).next 0 = 1 :=
    ComplexShape.next_eq' _ (by rfl)
  exact T.homologyIsoSc' (-1) 0 1 hi hk ≪≫
    (ShortComplex.HomologyData.ofHasKernel S hf).left.homologyIso ≪≫
      kernel.mapIso S.g (deltaArrow M u) (deltaX0 M u) (deltaX1 M u) (delta_d_coordinate M u)

noncomputable def H1_cokernel : (deltaComplex M u).homology 1 ≅ cokernel (deltaArrow M u) := by
  let T := deltaComplex M u
  let S := T.sc' 0 1 2
  have hg : S.g=0 := double_d_eq_zero₀ (deltaArrow M u) (show (ComplexShape.up ℤ).Rel 0 1 from rfl) 1 2 (by decide)
  have hi : (ComplexShape.up ℤ).prev 1 = 0 :=
    ComplexShape.prev_eq' _ (by rfl)
  have hk : (ComplexShape.up ℤ).next 1 = 2 :=
    ComplexShape.next_eq' _ (by rfl)
  exact T.homologyIsoSc' 0 1 2 hi hk ≪≫
    (ShortComplex.HomologyData.ofHasCokernel S hg).left.homologyIso ≪≫
      cokernel.mapIso S.f (deltaArrow M u) (deltaX0 M u) (deltaX1 M u) (delta_d_coordinate M u)

noncomputable def H0_actual_limit : (deltaComplex M u).homology 0 ≅ limit (tower M u) :=
  H0_kernel M u ≪≫ ModuleCat.kernelIsoKer (deltaArrow M u) ≪≫ (actualLimitIso M u).symm

theorem H_outside (n : ℤ) (hn0 : n≠0) (hn1 : n≠1) :
    IsZero ((deltaComplex M u).homology n) := by
  let T := deltaComplex M u
  let S := T.sc n
  have hf : S.f=0 := double_d_eq_zero₁ (deltaArrow M u) (show (ComplexShape.up ℤ).Rel 0 1 from rfl) _ n hn1
  have hg : S.g=0 := double_d_eq_zero₀ (deltaArrow M u) (show (ComplexShape.up ℤ).Rel 0 1 from rfl) n _ hn0
  exact (isZero_double_X (deltaArrow M u) (show (ComplexShape.up ℤ).Rel 0 1 from rfl) n hn0 hn1).of_iso
    ((ShortComplex.HomologyData.ofZeros S hf hg).left.homologyIso)

end GeneralTower


section DyadicTower

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev res (n : ℕ) := ModuleCat.of ℤ (ZMod (2^(n+1)))
noncomputable abbrev P2 := ModuleCat.of ℤ ℤ_[2]

def reduce (n : ℕ) : res (n+1) ⟶ res n :=
  ModuleCat.ofHom ((ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n+1))) (ZMod (2^(n+1)))).toAddMonoidHom.toIntLinearMap)

theorem reduce_surjective (n : ℕ) : Function.Surjective (reduce n) :=
  ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ (n+1)))

theorem reduce_cast (n : ℕ) (x : ℤ) :
    reduce n (x : ZMod (2^(n+2))) = (x : ZMod (2^(n+1))) := by
  change (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n+1))) (ZMod (2^(n+1))))
    (x : ZMod (2^(n+2))) = _
  simp

/-- Compatible reduction coordinates of an actual 2-adic integer. -/
noncomputable def padicMap : ℤ_[2] →+ LinearMap.ker (delta res reduce) where
  toFun x := ⟨fun n => PadicInt.toZModPow (n+1) x, by
    funext n
    change PadicInt.toZModPow (n+1) x - reduce n (PadicInt.toZModPow (n+2) x) = 0
    have h := congrArg (fun (f : ℤ_[2] →+* ZMod (2^(n+1))) => f x)
      (PadicInt.zmod_cast_comp_toZModPow (n+1) (n+2) (by omega))
    exact sub_eq_zero.mpr h.symm⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero (PadicInt.toZModPow (n+1))
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add (PadicInt.toZModPow (n+1)) x y

theorem padicMap_injective : Function.Injective padicMap := by
  intro x y h
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
    letI : Subsingleton (ZMod (2^0)) := by norm_num; infer_instance
    exact Subsingleton.elim _ _
  | succ k => exact congrArg (fun a : LinearMap.ker (delta res reduce) => a.val k) h

/-- Choose the least nonnegative integer representatives of compatible
residue classes, with the missing modulus 2⁰ supplied by zero. -/
def repr (a : LinearMap.ker (delta res reduce)) : ℕ → ℤ
  | 0 => 0
  | n+1 => (a.val n : ZMod (2^(n+1))).val

theorem repr_step (a : LinearMap.ker (delta res reduce)) (n : ℕ) :
    (2:ℤ)^n ∣ repr a (n+1) - repr a n := by
  cases n with
  | zero => simp
  | succ k =>
    have hc := compatible res reduce a k
    have hcast : ((repr a (k+2)-repr a (k+1):ℤ) : ZMod (2^(k+1))) = 0 := by
      change (((((a.val (k+1)).val : ℤ) - ((a.val k).val : ℤ) : ℤ)) : ZMod (2^(k+1))) = 0
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
      have h : ((a.val (k+1)).val : ZMod (2^(k+1))) = a.val k := by
        calc
          _ = reduce k (((a.val (k+1)).val : ℕ) : ZMod (2^(k+2))) := by
            change _ = (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k+1))) (ZMod (2^(k+1)))) _
            simp
          _ = reduce k (a.val (k+1)) := by rw [ZMod.natCast_zmod_val]
          _ = _ := hc
      exact sub_eq_zero.mpr h
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

theorem padicMap_surjective : Function.Surjective padicMap := by
  intro a
  let x := PadicInt.ofIntSeq (repr a) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (repr a) 2 (repr_step a))
  refine ⟨x,?_⟩
  apply Subtype.ext
  funext n
  change PadicInt.toZModPow (n+1) x = a.val n
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (repr a) 2 (repr_step a) (n+1)]
  change (((a.val n).val : ℤ) : ZMod (2^(n+1))) = a.val n
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

noncomputable def compatiblePadicEquiv :
    ℤ_[2] ≃+ LinearMap.ker (delta res reduce) :=
  AddEquiv.ofBijective padicMap ⟨padicMap_injective,padicMap_surjective⟩

/-- Actual categorical inverse limit of the residue tower is P2. -/
noncomputable def residueLimitIso : limit (tower res reduce) ≅ P2 :=
  actualLimitIso res reduce ≪≫ compatiblePadicEquiv.symm.toIntLinearEquiv.toModuleIso

theorem residue_delta_surjective : Function.Surjective (delta res reduce) :=
  delta_surjective res reduce reduce_surjective

theorem residue_delta_cokernel_zero :
    IsZero (cokernel (ModuleCat.ofHom (delta res reduce))) :=
  delta_cokernel_zero res reduce reduce_surjective

/-- The integer multiplication-two tower, with its actual inverse limit. -/
abbrev integerTerm (_ : ℕ) := ModuleCat.of ℤ ℤ

def integerU (n : ℕ) : integerTerm (n+1) ⟶ integerTerm n :=
  ModuleCat.ofHom ((2:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

theorem integer_delta_eq :
    (delta integerTerm integerU).toAddMonoidHom = DyadicLocalizationExt.delta := by
  ext a n
  rfl

theorem integer_delta_injective : Function.Injective (delta integerTerm integerU) := by
  change Function.Injective (delta integerTerm integerU).toAddMonoidHom
  rw [integer_delta_eq]
  exact DyadicLocalizationExt.delta_injective

theorem integer_limit_zero : IsZero (limit (tower integerTerm integerU)) := by
  apply IsZero.of_iso _ (actualLimitIso integerTerm integerU)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  apply Subtype.ext
  exact integer_delta_injective (x.property.trans y.property.symm)

/-- The actual categorical cokernel of the integer difference map is the
nontrivial additive quotient of the 2-adic integers by the embedded integers. -/
noncomputable def integer_cokernel_eq :
    ↑(cokernel (ModuleCat.ofHom (delta integerTerm integerU)) : ModuleCat.{0} ℤ) ≃+ DyadicLocalizationExt.adicQuotient := by
  let e := ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom (delta integerTerm integerU))
  let e' : ↑(cokernel (ModuleCat.ofHom (delta integerTerm integerU)) : ModuleCat.{0} ℤ) ≃+
      ((ℕ → ℤ) ⧸ (delta integerTerm integerU).toAddMonoidHom.range) := e.toLinearEquiv.toAddEquiv
  exact e'.trans (by rw [integer_delta_eq]; exact DyadicLocalizationExt.deltaCokernel)


noncomputable def residue_model_H0 : (deltaComplex res reduce).homology 0 ≅ P2 :=
  H0_actual_limit res reduce ≪≫ residueLimitIso

theorem residue_model_H1_zero : IsZero ((deltaComplex res reduce).homology 1) :=
  residue_delta_cokernel_zero.of_iso (H1_cokernel res reduce)

theorem integer_model_H0_zero : IsZero ((deltaComplex integerTerm integerU).homology 0) :=
  integer_limit_zero.of_iso (H0_actual_limit integerTerm integerU)

noncomputable def integer_model_H1 :
    ↑((deltaComplex integerTerm integerU).homology 1) ≃+ DyadicLocalizationExt.adicQuotient :=
  (H1_cokernel integerTerm integerU).toLinearEquiv.toAddEquiv.trans integer_cokernel_eq

end DyadicTower

end MathLibrary.HomologicalAlgebra.DyadicTowerLimit
