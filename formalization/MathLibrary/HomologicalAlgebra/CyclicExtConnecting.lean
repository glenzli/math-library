import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Algebra.Homology.HomologySequence

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace MathLibrary.HomologicalAlgebra

local notation "IntModule" => ModuleCat.of ℤ ℤ

/-- Evaluation at 1 gives the Hom coordinate on each free term. -/
def cyclicHomEvaluation (B : ModuleCat ℤ) : (IntModule ⟶ B) ≃+ B :=
  ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ B).toAddEquiv

/-- In this coordinate, precomposing with the differential is multiplication
by the modulus. -/
theorem cyclicHomEvaluation_precomp (B : ModuleCat ℤ) (m : ℕ) (f : IntModule ⟶ B) :
    cyclicHomEvaluation B ((cyclicIntegerSequence m).f ≫ f) =
      (m : ℤ) • cyclicHomEvaluation B f := by
  change f.hom ((m : ℤ) • (1 : ℤ)) = (m : ℤ) • f.hom 1
  exact map_zsmul f.hom.toAddMonoidHom (m : ℤ) 1

private noncomputable def cyclicHomObjects (B : ModuleCat ℤ) : ℕ → ModuleCat ℤ
  | 0 | 1 => B
  | _ + 2 => 0

private noncomputable def cyclicHomDifferential (m : ℕ) (B : ModuleCat ℤ) :
    ∀ i, cyclicHomObjects B i ⟶ cyclicHomObjects B (i + 1)
  | 0 => (m : ℤ) • 𝟙 B
  | _ + 1 => 0

/-- Applying Hom to the indicated two-term free resolution gives B in degrees
zero and one, with one differential multiplication by m. -/
noncomputable def cyclicHomComplex (m : ℕ) (B : ModuleCat ℤ) :
    CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (cyclicHomObjects B) (cyclicHomDifferential m B) (by
    intro i
    cases i <;> simp [cyclicHomDifferential])

private noncomputable def cyclicHomComponents {B C : ModuleCat ℤ} (f : B ⟶ C) :
    ∀ i, cyclicHomObjects B i ⟶ cyclicHomObjects C i
  | 0 | 1 => f
  | _ + 2 => 0

private noncomputable def cyclicHomMap (m : ℕ) {B C : ModuleCat ℤ} (f : B ⟶ C) :
    cyclicHomComplex m B ⟶ cyclicHomComplex m C :=
  CochainComplex.ofHom _ _ _ _ _ _ (cyclicHomComponents f) (by
    intro i
    cases i with
    | zero =>
      change f ≫ ((m : ℤ) • 𝟙 C) = ((m : ℤ) • 𝟙 B) ≫ f
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
    | succ i => simp [cyclicHomDifferential])

private noncomputable def cyclicHomFunctor (m : ℕ) : ModuleCat ℤ ⥤ CochainComplex (ModuleCat ℤ) ℕ where
  obj := cyclicHomComplex m
  map f := cyclicHomMap m f
  map_id B := by
    ext i : 1
    obtain (_ | _ | i) := i
    · rfl
    · rfl
    · change (0 : (0 : ModuleCat ℤ) ⟶ 0) = 𝟙 _
      exact (isZero_zero (ModuleCat ℤ)).eq_of_tgt _ _
  map_comp {B C D} f g := by
    ext i : 1
    obtain (_ | _ | i) := i
    · rfl
    · rfl
    · change (0 : (0 : ModuleCat ℤ) ⟶ 0) = 0 ≫ 0
      exact (isZero_zero (ModuleCat ℤ)).eq_of_tgt _ _

private instance (m : ℕ) : (cyclicHomFunctor m).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext i : 1
    obtain (_ | _ | i) := i <;> rfl

/-- The coefficient extension after applying the two-term Hom complex. -/
noncomputable def cyclicHomSequence (m : ℕ) : ShortComplex (CochainComplex (ModuleCat ℤ) ℕ) :=
  (cyclicIntegerSequence m).map (cyclicHomFunctor m)

/-- The coefficient sequence of Hom complexes is degreewise short exact. -/
theorem cyclicHomSequence_shortExact (m : ℕ) (hm : m ≠ 0) :
    (cyclicHomSequence m).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain (_ | _ | i) := i
  · exact cyclicIntegerSequence_shortExact hm
  · exact cyclicIntegerSequence_shortExact hm
  · let T := ShortComplex.mk (0 : (0 : ModuleCat ℤ) ⟶ 0) (0 : (0 : ModuleCat ℤ) ⟶ 0)
        (by simp)
    change T.ShortExact
    exact { exact := ShortComplex.exact_of_isZero_X₂ T (isZero_zero (ModuleCat ℤ))
            mono_f := (isZero_zero (ModuleCat ℤ)).mono _
            epi_g := (isZero_zero (ModuleCat ℤ)).epi _ }

private theorem cyclicHomIdentity_cycle (m : ℕ) :
    (cyclicIntegerSequence m).g ≫ (cyclicHomSequence m).X₃.d 0 1 = 0 := by
  have h := (cyclicHomSequence m).g.comm 0 1
  change (cyclicIntegerSequence m).g ≫ (cyclicHomSequence m).X₃.d 0 1 =
    (cyclicIntegerSequence m).f ≫ (cyclicIntegerSequence m).g at h
  exact h.trans (cyclicIntegerSequence m).zero

/-- The identity of the cyclic module is represented in degree zero by the
reduction map from the free module. -/
noncomputable def cyclicHomIdentityCycle (m : ℕ) :
    IntModule ⟶ (cyclicHomSequence m).X₃.homology 0 :=
  (cyclicHomSequence m).X₃.liftCycles (i := 0) (cyclicIntegerSequence m).g 1 (by simp)
    (cyclicHomIdentity_cycle m) ≫ (cyclicHomSequence m).X₃.homologyπ 0

private noncomputable def cyclicHomOpcyclesCoordinate (m : ℕ) (hm : m ≠ 0) :
    (cyclicHomSequence m).X₁.opcycles 1 ≅ ModuleCat.of ℤ (ZMod m) :=
  IsColimit.coconePointUniqueUpToIso
    ((cyclicHomSequence m).X₁.opcyclesIsCokernel (i := 0) (j := 1) (by simp))
    (cyclicIntegerSequence_shortExact hm).gIsCokernel

/-- The degree-one homology of the integral coefficient complex is its
cokernel, with coordinate given by reduction modulo m. -/
noncomputable def cyclicHomDegreeOneCoordinate (m : ℕ) (hm : m ≠ 0) :
    (cyclicHomSequence m).X₁.homology 1 ≅ ModuleCat.of ℤ (ZMod m) :=
  (cyclicHomSequence m).X₁.isoHomologyι 1 2 (by simp) (by rfl) ≪≫ cyclicHomOpcyclesCoordinate m hm

private theorem cyclicHomDegreeOneCoordinate_identity (m : ℕ) (hm : m ≠ 0) :
    (cyclicHomSequence m).X₁.liftCycles (𝟙 IntModule) 2 (by simp) (by rfl) ≫
      (cyclicHomSequence m).X₁.homologyπ 1 ≫ (cyclicHomDegreeOneCoordinate m hm).hom =
      (cyclicIntegerSequence m).g := by
  let K := (cyclicHomSequence m).X₁
  let e := cyclicHomOpcyclesCoordinate m hm
  change K.liftCycles (𝟙 IntModule) 2 (by simp) (by rfl) ≫ K.homologyπ 1 ≫
    (K.homologyι 1 ≫ e.hom) = (cyclicIntegerSequence m).g
  rw [HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.liftCycles_i_assoc]
  exact (Category.id_comp (K.pOpcycles 1 ≫ e.hom)).trans
    (IsColimit.comp_coconePointUniqueUpToIso_hom
      (K.opcyclesIsCokernel (i := 0) (j := 1) (by simp))
      (cyclicIntegerSequence_shortExact hm).gIsCokernel WalkingParallelPair.one)

/-- The cochain connecting map takes the identity cycle to the class of 1.
This uses the lift, its differential, and the preimage along the left arrow
in the actual homology connecting map. -/
theorem cyclicHomConnecting_coordinate (m : ℕ) (hm : m ≠ 0) :
    cyclicHomIdentityCycle m ≫ (cyclicHomSequence_shortExact m hm).δ 0 1 (by simp) ≫
      (cyclicHomDegreeOneCoordinate m hm).hom = (cyclicIntegerSequence m).g := by
  have h := (cyclicHomSequence_shortExact m hm).δ_eq 0 1 (by simp)
    (cyclicIntegerSequence m).g (cyclicHomIdentity_cycle m)
    (𝟙 IntModule) (by
      change 𝟙 IntModule ≫ (cyclicIntegerSequence m).g = (cyclicIntegerSequence m).g
      simp)
    (𝟙 IntModule) (by rfl) 2 (by simp)
  have hpost := congrArg (fun f : IntModule ⟶ (cyclicHomSequence m).X₁.homology 1 =>
    f ≫ (cyclicHomDegreeOneCoordinate m hm).hom) h
  simpa only [cyclicHomIdentityCycle, Category.assoc] using
    hpost.trans (by simpa only [Category.assoc] using cyclicHomDegreeOneCoordinate_identity m hm)

/-- The degree-one projective-resolution Ext coordinate with integral
coefficients, expressed as the additive group of residues. -/
noncomputable def cyclicIntegralExtCoordinate (m : ℕ) (hm : m ≠ 0) :
    Abelian.Ext (ModuleCat.of ℤ (ZMod m)) IntModule 1 ≃+ ZMod m := by
  let f := Int.castAddHom (ZMod m)
  have hk : ((m : ℤ) • AddMonoidHom.id ℤ).range = f.ker := by
    ext x
    change (∃ y : ℤ, (m : ℤ) * y = x) ↔ (x : ZMod m) = 0
    exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (cyclicIntegerSequence_shortExact hm).exact x).symm
  exact (zmod_ext_one_cokernel IntModule hm).trans
    ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f ZMod.intCast_surjective))

/-- The cochain connecting morphism with its target read in the
projective-resolution Ext coordinate. -/
noncomputable def cyclicHomConnectingExt (m : ℕ) (hm : m ≠ 0) :
    (cyclicHomSequence m).X₃.homology 0 →+
      Abelian.Ext (ModuleCat.of ℤ (ZMod m)) IntModule 1 :=
  (cyclicIntegralExtCoordinate m hm).symm.toAddMonoidHom.comp
    ((cyclicHomSequence_shortExact m hm).δ 0 1 (by simp) ≫
      (cyclicHomDegreeOneCoordinate m hm).hom).hom.toAddMonoidHom

/-- In the cochain convention, the identity has connecting value [1] modulo m
in the actual projective-resolution Ext group. -/
theorem cyclicHomConnectingExt_identity (m : ℕ) (hm : m ≠ 0) :
    cyclicIntegralExtCoordinate m hm
      (cyclicHomConnectingExt m hm ((cyclicHomIdentityCycle m).hom (1 : ℤ))) = (1 : ZMod m) := by
  change cyclicIntegralExtCoordinate m hm ((cyclicIntegralExtCoordinate m hm).symm _) = _
  rw [AddEquiv.apply_symm_apply]
  change (cyclicHomIdentityCycle m ≫ (cyclicHomSequence_shortExact m hm).δ 0 1 (by simp) ≫
    (cyclicHomDegreeOneCoordinate m hm).hom).hom (1 : ℤ) = 1
  rw [cyclicHomConnecting_coordinate]
  change ((1 : ℤ) : ZMod m) = 1
  exact Int.cast_one

end MathLibrary.HomologicalAlgebra
