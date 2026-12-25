import MathLibrary.HomologicalAlgebra.CyclicExtConnecting
import MathLibrary.HomologicalAlgebra.CyclicTorConnecting
import MathLibrary.HomologicalAlgebra.IntegerSmithTor
import Mathlib.CategoryTheory.Abelian.Ext

/-!
# The two natural splitting obstructions for the universal coefficient sequences

The same integral chain automorphism acts by the identity on integral homology,
by upper shear on integral cohomology, and by lower shear on homology with
cyclic coefficients. The two quotient maps therefore have no equivariant sections.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex Opposite ZeroObject
open scoped TensorProduct

namespace MathLibrary.HomologicalAlgebra.UniversalCoefficientShear

local notation "Mod" => ModuleCat ℤ
local notation "IntModule" => ModuleCat.of ℤ ℤ
local notation "IntPair" => ModuleCat.of ℤ (ℤ × ℤ)

private abbrev residue (m : ℕ) : Mod := ModuleCat.of ℤ (ZMod m)
private abbrev first : IntPair ⟶ IntModule := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private abbrev second : IntPair ⟶ IntModule := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private abbrev includeSecond : IntModule ⟶ IntPair := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)

private noncomputable def objects : ℕ → Mod
  | 0 => IntModule
  | 1 => IntPair
  | _ + 2 => 0

private noncomputable def differential (m : ℕ) : ∀ i, objects (i + 1) ⟶ objects i
  | 0 => first ≫ (cyclicIntegerSequence m).f
  | _ + 1 => 0

/-- The only differential is `(x,y) ↦ m*x` in degree one. -/
noncomputable def chain (m : ℕ) : ChainComplex Mod ℕ :=
  ChainComplex.of objects (differential m) (by
    intro i
    cases i <;> simp [differential])

private theorem chain_d₁₀ (m : ℕ) : (chain m).d 1 0 = first ≫ (cyclicIntegerSequence m).f := rfl
private theorem chain_d₂₁ (m : ℕ) : (chain m).d 2 1 = 0 := rfl

/-- The basis coefficient of `e` is multiplied by `m`, while `f` maps to zero. -/
theorem chain_differential_values (m : ℕ) (x y : ℤ) :
    (chain m).d 1 0 (x, y) = (m : ℤ) * x := rfl

private def shearComponent (s : ℤ) : IntPair ⟶ IntPair :=
  ModuleCat.ofHom (first.hom.prod (second.hom + s • first.hom))

private theorem shearComponent_apply (s x y : ℤ) :
    shearComponent s (x, y) = (x, y + s * x) := rfl

private noncomputable def components (s : ℤ) : ∀ i, objects i ⟶ objects i
  | 0 => 𝟙 IntModule
  | 1 => shearComponent s
  | _ + 2 => 𝟙 _

private noncomputable def shearMap (m : ℕ) (s : ℤ) : chain m ⟶ chain m :=
  ChainComplex.ofHom _ _ _ _ _ _ (components s) (by
    intro i
    cases i with
    | zero =>
      change shearComponent s ≫ (first ≫ (cyclicIntegerSequence m).f) = _ ≫ 𝟙 IntModule
      rw [comp_id, ← assoc]
      rfl
    | succ i => simp [differential])

private theorem shearMap_cancel (m : ℕ) (s : ℤ) : shearMap m s ≫ shearMap m (-s) = 𝟙 _ := by
  ext i : 1
  obtain (_ | _ | i) := i
  · change (𝟙 IntModule) ≫ 𝟙 IntModule = 𝟙 IntModule
    simp
  · change shearComponent s ≫ shearComponent (-s) = 𝟙 IntPair
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (x, y + s * x + -s * x) = (x, y)
    simp [add_assoc]
  · change (𝟙 (0 : Mod)) ≫ 𝟙 _ = 𝟙 _
    simp

/-- The chain automorphism sends `e` to `e+f`, fixes `f`, and fixes `g`. -/
noncomputable def shear (m : ℕ) : chain m ≅ chain m where
  hom := shearMap m 1
  inv := shearMap m (-1)
  hom_inv_id := by simpa using shearMap_cancel m 1
  inv_hom_id := by simpa using shearMap_cancel m (-1)

theorem shear_degree_zero (m : ℕ) : (shear m).hom.f 0 = 𝟙 IntModule := rfl

theorem shear_degree_one (m : ℕ) (x y : ℤ) :
    (shear m).hom.f 1 (x, y) = (x, y + x) := by
  change (x, y + 1 * x) = (x, y + x)
  rw [one_mul]

private theorem cycle_first_zero {m : ℕ} (hm : m ≠ 0) {A : Mod}
    (k : A ⟶ (chain m).X 1) (hk : k ≫ (chain m).d 1 0 = 0) (x : A) :
    (k x).1 = 0 := by
  have h := congrArg (fun a : A ⟶ IntModule => a x) hk
  change (m : ℤ) * (k x).1 = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hm)

/-- The shear acts by the identity on every integral homology object. -/
theorem shear_integral_homology {m : ℕ} (hm : m ≠ 0) (i : ℕ) :
    homologyMap (shear m).hom i = 𝟙 _ := by
  apply (cancel_epi ((chain m).homologyπ i)).1
  rw [homologyπ_naturality, comp_id]
  have h : cyclesMap (shear m).hom i = 𝟙 _ := by
    apply (cancel_mono ((chain m).iCycles i)).1
    rw [cyclesMap_i, id_comp]
    obtain (_ | _ | i) := i
    · change _ ≫ 𝟙 IntModule = _
      simp
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change shearComponent 1 ((chain m).iCycles 1 x) = (chain m).iCycles 1 x
      generalize hy : (chain m).iCycles 1 x = y
      have hzero := cycle_first_zero hm ((chain m).iCycles 1) ((chain m).iCycles_d 1 0) x
      rw [hy] at hzero
      obtain ⟨a,b⟩ := y
      change a = 0 at hzero
      subst a
      change (0, b + 1 * 0) = (0, b)
      simp
    · exact (isZero_zero Mod).eq_of_tgt _ _
  rw [h, id_comp]

private theorem includeSecond_cycle (m : ℕ) : includeSecond ≫ (chain m).d 1 0 = 0 := by
  change includeSecond ≫ first ≫ (cyclicIntegerSequence m).f = 0
  have h : includeSecond ≫ first = 0 := rfl
  calc
    _ = (includeSecond ≫ first) ≫ (cyclicIntegerSequence m).f := (assoc _ _ _).symm
    _ = 0 := by rw [h, zero_comp]

private noncomputable def secondCyclesFork {m : ℕ} (hm : m ≠ 0) :
    IsLimit (KernelFork.ofι includeSecond (includeSecond_cycle m)) := by
  haveI : Mono includeSecond := by
    rw [ModuleCat.mono_iff_injective]
    intro x y h
    exact congrArg Prod.snd h
  apply KernelFork.IsLimit.ofι' _ _
  intro A k hk
  refine ⟨k ≫ second, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (0, (k x).2) = k x
  exact Prod.ext (cycle_first_zero hm k hk x).symm rfl

private noncomputable def integralCycleCoordinate {m : ℕ} (hm : m ≠ 0) :
    (chain m).cycles 1 ≅ IntModule :=
  ((chain m).cyclesIsKernel 1 0 (ChainComplex.next_nat_succ 0)).conePointUniqueUpToIso
    (secondCyclesFork hm)

private theorem integralCycleCoordinate_comm {m : ℕ} (hm : m ≠ 0) :
    (integralCycleCoordinate hm).hom ≫ includeSecond = (chain m).iCycles 1 :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The absolute degree-one homology coordinate is the free generator `f`. -/
noncomputable def integralH1 {m : ℕ} (hm : m ≠ 0) : (chain m).homology 1 ≅ IntModule :=
  ((chain m).isoHomologyπ 2 1 (by simp [ComplexShape.prev]) (chain_d₂₁ m)).symm ≪≫
    integralCycleCoordinate hm

private theorem integralH1_inverse_cycle {m : ℕ} (hm : m ≠ 0) :
    (integralCycleCoordinate hm).inv ≫ (chain m).iCycles 1 = includeSecond := by
  calc
    _ = (integralCycleCoordinate hm).inv ≫ ((integralCycleCoordinate hm).hom ≫ includeSecond) :=
      congrArg ((integralCycleCoordinate hm).inv ≫ ·) (integralCycleCoordinate_comm hm).symm
    _ = includeSecond := Iso.inv_hom_id_assoc _ _

private noncomputable def integralAugmentation (m : ℕ) : (chain m).X 0 ⟶ residue m :=
  (cyclicIntegerSequence m).g

private noncomputable def integralH0Sequence (m : ℕ) : ShortComplex Mod :=
  ShortComplex.mk ((chain m).d 1 0) (integralAugmentation m) (by
    change (first ≫ (cyclicIntegerSequence m).f) ≫ (cyclicIntegerSequence m).g = 0
    calc
      _ = first ≫ ((cyclicIntegerSequence m).f ≫ (cyclicIntegerSequence m).g) := assoc _ _ _
      _ = first ≫ 0 := congrArg (first ≫ ·) (cyclicIntegerSequence m).zero
      _ = 0 := comp_zero)

private theorem integralH0Sequence_exact (m : ℕ) : (integralH0Sequence m).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change ∀ x : ℤ, (x : ZMod m) = 0 ↔ ∃ p : ℤ × ℤ, (m : ℤ) * p.1 = x
  intro x
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(y, 0), hy.symm⟩
  · rintro ⟨⟨y, _⟩, hy⟩
    exact ⟨y, hy.symm⟩

private noncomputable def integralOpcyclesCoordinate {m : ℕ} (hm : m ≠ 0) :
    (chain m).opcycles 0 ≅ residue m := by
  haveI : Epi (integralH0Sequence m).g := (cyclicIntegerSequence_shortExact hm).epi_g
  exact ((chain m).opcyclesIsCokernel (i := 1) (j := 0) (by simp [ComplexShape.prev])).coconePointUniqueUpToIso
    (integralH0Sequence_exact m).gIsCokernel

/-- The degree-zero homology is generated by `g` with relation `m*g=0`. -/
noncomputable def integralH0 {m : ℕ} (hm : m ≠ 0) : (chain m).homology 0 ≅ residue m :=
  (chain m).isoHomologyι₀ ≪≫ integralOpcyclesCoordinate hm

private theorem integralOpcyclesCoordinate_comm {m : ℕ} (hm : m ≠ 0) :
    (chain m).pOpcycles 0 ≫ (integralOpcyclesCoordinate hm).hom = integralAugmentation m := by
  haveI : Epi (integralH0Sequence m).g := (cyclicIntegerSequence_shortExact hm).epi_g
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((chain m).opcyclesIsCokernel (i := 1) (j := 0) (by simp [ComplexShape.prev]))
    (integralH0Sequence_exact m).gIsCokernel WalkingParallelPair.one


section Cohomology

private abbrev integralHomFunctor : Modᵒᵖ ⥤ Mod := (linearYoneda ℤ Mod).obj IntModule

/-- The textbook integral dual, with differential given by precomposition. -/
noncomputable def cochains (m : ℕ) : CochainComplex Mod ℕ :=
  (chain m).linearYonedaObj ℤ IntModule

/-- The induced pullback is degreewise precomposition by the chain shear. -/
noncomputable def cochainShear (m : ℕ) : cochains m ⟶ cochains m :=
  (HomologicalComplex.unopFunctor Mod (ComplexShape.down ℕ)).map
    ((integralHomFunctor.rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).map (shear m).hom).op

private def cochainValues : (IntPair ⟶ IntModule) ≃+ ℤ × ℤ :=
  ModuleCat.homAddEquiv.trans ((LinearMap.coprodEquiv (R := ℤ) ℕ).symm.toAddEquiv.trans
    ((LinearMap.ringLmapEquivSelf ℤ ℕ ℤ).toAddEquiv.prodCongr
      (LinearMap.ringLmapEquivSelf ℤ ℕ ℤ).toAddEquiv))

private theorem cochainValues_apply (φ : IntPair ⟶ IntModule) :
    cochainValues φ = (φ (1, 0), φ (0, 1)) := rfl

private theorem cochains_d₀₁_apply (m : ℕ) (φ : IntModule ⟶ IntModule) :
    cochainValues ((cochains m).d 0 1 φ) = ((m : ℤ) * φ 1, 0) := by
  change (φ ((m : ℤ) * 1), φ ((m : ℤ) * 0)) = _
  simp only [mul_one, mul_zero, map_zero]
  refine Prod.ext ?_ rfl
  simpa only [zsmul_eq_mul, mul_one] using (map_zsmul φ.hom.toAddMonoidHom (m : ℤ) (1 : ℤ))

private theorem cochains_d₁₂ (m : ℕ) : (cochains m).d 1 2 = 0 := by
  change integralHomFunctor.map ((chain m).d 2 1).op = 0
  rw [chain_d₂₁, op_zero, Functor.map_zero]

private abbrev cohomologyValues (m : ℕ) : Mod := ModuleCat.of ℤ (ZMod m × ℤ)

private noncomputable def cohomologyReduce (m : ℕ) : (cochains m).X 1 ⟶ cohomologyValues m :=
  cochainValues.toIntLinearEquiv.toModuleIso.hom ≫
    ModuleCat.ofHom (((cyclicIntegerSequence m).g.hom.comp first.hom).prod second.hom)

private theorem cohomologyReduce_apply (m : ℕ) (φ : (cochains m).X 1) :
    cohomologyReduce m φ = (((cochainValues φ).1 : ZMod m), (cochainValues φ).2) := rfl

private noncomputable def cohomologyPresentation (m : ℕ) : ShortComplex Mod :=
  ShortComplex.mk ((cochains m).d 0 1) (cohomologyReduce m) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    let f : IntModule ⟶ IntModule := φ
    change cohomologyReduce m ((cochains m).d 0 1 f) = 0
    rw [cohomologyReduce_apply, cochains_d₀₁_apply]
    change ((((m : ℤ) * f 1 : ℤ) : ZMod m), (0 : ℤ)) = (0, 0)
    exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_mul_right _ _)) rfl)

private theorem cohomologyPresentation_exact (m : ℕ) : (cohomologyPresentation m).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change ∀ φ : (cochains m).X 1, cohomologyReduce m φ = 0 ↔ ∃ ψ : (cochains m).X 0,
    (cochains m).d 0 1 ψ = φ
  intro φ
  rw [cohomologyReduce_apply]
  constructor
  · intro h
    have ha : (((cochainValues φ).1 : ℤ) : ZMod m) = 0 := congrArg Prod.fst h
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ha
    have hb : (cochainValues φ).2 = 0 := congrArg Prod.snd h
    let ψ : IntModule ⟶ IntModule := ModuleCat.ofHom (y • LinearMap.id)
    refine ⟨ψ, cochainValues.injective ?_⟩
    rw [cochains_d₀₁_apply]
    change ((m : ℤ) * (y * 1), (0 : ℤ)) = cochainValues φ
    exact Prod.ext (by simpa only [mul_one] using hy.symm) hb.symm
  · rintro ⟨ψ, rfl⟩
    rw [cochains_d₀₁_apply]
    exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_mul_right _ _)) rfl

private theorem cohomologyPresentation_epi (m : ℕ) : Epi (cohomologyPresentation m).g := by
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective (cohomologyReduce m)
  rintro ⟨a, b⟩
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective a
  refine ⟨cochainValues.symm (i, b), ?_⟩
  rw [cohomologyReduce_apply, cochainValues.apply_symm_apply]
  exact Prod.ext hi rfl

private noncomputable def cohomologyOpcycles (m : ℕ) :
    (cochains m).opcycles 1 ≅ cohomologyValues m := by
  haveI := cohomologyPresentation_epi m
  exact ((cochains m).opcyclesIsCokernel (i := 0) (j := 1) (by simp)).coconePointUniqueUpToIso
    (cohomologyPresentation_exact m).gIsCokernel

/-- The integral degree-one cohomology is read by `e` modulo `m` and `f` over the integers. -/
noncomputable def integralCohomology (m : ℕ) : (cochains m).homology 1 ≅ cohomologyValues m :=
  (cochains m).isoHomologyι 1 2 (by simp) (cochains_d₁₂ m) ≪≫ cohomologyOpcycles m

private theorem cohomologyOpcycles_comm (m : ℕ) :
    (cochains m).pOpcycles 1 ≫ (cohomologyOpcycles m).hom = cohomologyReduce m := by
  haveI := cohomologyPresentation_epi m
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((cochains m).opcyclesIsCokernel (i := 0) (j := 1) (by simp))
    (cohomologyPresentation_exact m).gIsCokernel WalkingParallelPair.one

private noncomputable def cochainCycles (m : ℕ) : (cochains m).cycles 1 ≅ (cochains m).X 1 :=
  (cochains m).iCyclesIso 1 2 (by simp) (cochains_d₁₂ m)

/-- The map taking a degree-one integral cochain to its cohomology class. -/
noncomputable def cohomologyClass (m : ℕ) : (cochains m).X 1 ⟶ (cochains m).homology 1 :=
  (cochainCycles m).inv ≫ (cochains m).homologyπ 1

private instance (m : ℕ) : Epi (cohomologyClass m) :=
  inferInstanceAs (Epi ((cochainCycles m).inv ≫ (cochains m).homologyπ 1))

/-- The quotient reads the two evaluations on a literal degree-one cochain. -/
theorem cohomologyClass_coordinate (m : ℕ) :
    cohomologyClass m ≫ (integralCohomology m).hom = cohomologyReduce m := by
  simp only [cohomologyClass, integralCohomology, Iso.trans_hom, isoHomologyι_hom,
    assoc, homology_π_ι_assoc, cohomologyOpcycles_comm]
  exact Iso.inv_hom_id_assoc (cochainCycles m) _

private theorem cohomologyClass_natural (m : ℕ) :
    cohomologyClass m ≫ homologyMap (cochainShear m) 1 =
      (cochainShear m).f 1 ≫ cohomologyClass m := by
  have hc : (cochainCycles m).inv ≫ cyclesMap (cochainShear m) 1 =
      (cochainShear m).f 1 ≫ (cochainCycles m).inv := by
    apply (cancel_mono (cochainCycles m).hom).1
    change (_ ≫ cyclesMap (cochainShear m) 1) ≫ (cochains m).iCycles 1 =
      (_ ≫ _) ≫ (cochains m).iCycles 1
    rw [assoc, cyclesMap_i, ← assoc]
    change ((cochainCycles m).inv ≫ (cochainCycles m).hom) ≫ (cochainShear m).f 1 =
      ((cochainShear m).f 1 ≫ (cochainCycles m).inv) ≫ (cochainCycles m).hom
    simp only [Iso.inv_hom_id, id_comp, assoc, Iso.inv_hom_id, comp_id]
  simp only [cohomologyClass, assoc, homologyπ_naturality]
  exact (reassoc_of% hc) _

private theorem cochains_shear_values (m : ℕ) (φ : IntPair ⟶ IntModule) :
    cochainValues ((cochainShear m).f 1 φ) =
      ((cochainValues φ).1 + (cochainValues φ).2, (cochainValues φ).2) := by
  change (φ (1, 1), φ (0, 1)) = (φ (1,0) + φ (0,1), φ (0,1))
  exact Prod.ext (φ.hom.map_add (1, 0) (0, 1)) rfl

/-- Pullback acts in actual degree-one cohomology by `(a,b) ↦ (a+b,b)`. -/
theorem cohomology_shear_coordinate (m : ℕ) (x : (cochains m).homology 1) :
    (integralCohomology m).hom (homologyMap (cochainShear m) 1 x) =
      (((integralCohomology m).hom x).1 + ((integralCohomology m).hom x).2,
        ((integralCohomology m).hom x).2) := by
  have hs := (ModuleCat.epi_iff_surjective (cohomologyClass m)).1 inferInstance
  obtain ⟨φ, rfl⟩ := hs x
  have hmap : homologyMap (cochainShear m) 1 (cohomologyClass m φ) =
      cohomologyClass m ((cochainShear m).f 1 φ) :=
    congrArg (fun f => f φ) (cohomologyClass_natural m)
  have hval (f : (cochains m).X 1) :
      (integralCohomology m).hom (cohomologyClass m f) = cohomologyReduce m f :=
    congrArg (fun g => g f) (cohomologyClass_coordinate m)
  rw [hmap, hval, hval, cohomologyReduce_apply, cohomologyReduce_apply, cochains_shear_values]
  exact Prod.ext (Int.cast_add _ _) rfl


/-- An integral degree-one homology class mapped to the free term through its cycle inclusion. -/
noncomputable def integralCycleRepresentative (m : ℕ) : (chain m).homology 1 ⟶ (chain m).X 1 :=
  ((chain m).isoHomologyπ 2 1 (by simp [ComplexShape.prev]) (chain_d₂₁ m)).inv ≫
    (chain m).iCycles 1

private theorem integralCycleRepresentative_comm {m : ℕ} (hm : m ≠ 0) :
    (integralH1 hm).inv ≫ integralCycleRepresentative m = includeSecond := by
  simpa only [integralH1, integralCycleRepresentative, Iso.trans_inv, Iso.symm_inv, assoc,
    Iso.hom_inv_id_assoc] using integralH1_inverse_cycle hm

/-- The actual integral Hom out of the degree-one homology. -/
noncomputable abbrev cohomologyTarget (m : ℕ) : Mod :=
  integralHomFunctor.obj (Opposite.op ((chain m).homology 1))

private noncomputable def homTargetCoordinate {m : ℕ} (hm : m ≠ 0) :
    cohomologyTarget m ≅ IntModule :=
  integralHomFunctor.mapIso (integralH1 hm).op.symm ≪≫
    (cyclicHomEvaluation IntModule).toIntLinearEquiv.toModuleIso

/-- Restriction to the absolute homology gives the right arrow of the cohomology example. -/
noncomputable def cohomologyToHom {m : ℕ} (hm : m ≠ 0) :
    (cochains m).homology 1 ⟶ cohomologyTarget m :=
  (integralCohomology m).hom ≫ ModuleCat.ofHom (LinearMap.snd ℤ (ZMod m) ℤ) ≫
    (homTargetCoordinate hm).inv

private theorem cohomologyToHom_coordinate {m : ℕ} (hm : m ≠ 0) (x : (cochains m).homology 1) :
    (homTargetCoordinate hm).hom (cohomologyToHom hm x) = ((integralCohomology m).hom x).2 :=
  (homTargetCoordinate hm).inv_hom_id_apply _

/-- On every cochain, the right arrow is restriction to literal integral cycles. -/
theorem cohomologyToHom_representative {m : ℕ} (hm : m ≠ 0) (φ : IntPair ⟶ IntModule) :
    cohomologyToHom hm (cohomologyClass m φ) = integralCycleRepresentative m ≫ φ := by
  apply (ModuleCat.mono_iff_injective (homTargetCoordinate hm).hom).1 inferInstance
  rw [cohomologyToHom_coordinate]
  have hφ : (integralCohomology m).hom (cohomologyClass m φ) = cohomologyReduce m φ :=
    ConcreteCategory.congr_hom (cohomologyClass_coordinate m) φ
  rw [hφ, cohomologyReduce_apply]
  have h := ConcreteCategory.congr_hom (integralCycleRepresentative_comm hm) (1 : ℤ)
  change integralCycleRepresentative m ((integralH1 hm).inv 1) = (0, 1) at h
  change φ (0, 1) = φ (integralCycleRepresentative m ((integralH1 hm).inv 1))
  rw [h]

/-- Pullback preserves the restriction to absolute degree-one homology. -/
theorem cohomologyToHom_shear {m : ℕ} (hm : m ≠ 0) :
    homologyMap (cochainShear m) 1 ≫ cohomologyToHom hm = cohomologyToHom hm := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (ModuleCat.mono_iff_injective (homTargetCoordinate hm).hom).1 inferInstance
  change (homTargetCoordinate hm).hom (cohomologyToHom hm (homologyMap (cochainShear m) 1 x)) =
    (homTargetCoordinate hm).hom (cohomologyToHom hm x)
  rw [cohomologyToHom_coordinate, cohomology_shear_coordinate, cohomologyToHom_coordinate]

/-- All integral Hom classes have lifts in the concrete cohomology sequence. -/
theorem cohomologyToHom_surjective {m : ℕ} (hm : m ≠ 0) : Function.Surjective (cohomologyToHom hm) := by
  intro f
  refine ⟨(integralCohomology m).inv (0, (homTargetCoordinate hm).hom f), ?_⟩
  apply (ModuleCat.mono_iff_injective (homTargetCoordinate hm).hom).1 inferInstance
  rw [cohomologyToHom_coordinate, (integralCohomology m).inv_hom_id_apply]

/-- A lift of the Hom class that takes `f` to 1 always moves under the shear. -/
theorem no_cohomology_invariant_lift {m : ℕ} (hm : 2 ≤ m) (x : (cochains m).homology 1)
    (hx : cohomologyToHom (show m ≠ 0 by omega) x = (integralH1 (show m ≠ 0 by omega)).hom) :
    homologyMap (cochainShear m) 1 x ≠ x := by
  let mNonzero : m ≠ 0 := by omega
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have hb : ((integralCohomology m).hom x).2 = 1 := by
    rw [← cohomologyToHom_coordinate mNonzero, hx]
    exact (integralH1 mNonzero).inv_hom_id_apply 1
  intro hfix
  have h := cohomology_shear_coordinate m x
  rw [hfix, hb] at h
  have hcast : ((integralCohomology m).hom x).1 + 1 = ((integralCohomology m).hom x).1 + 0 := by
    simpa only [Int.cast_one, add_zero] using (congrArg Prod.fst h).symm
  exact one_ne_zero (add_left_cancel hcast)

/-- A natural section would commute with the shear, which fixes the Hom target. -/
theorem no_cohomology_natural_section {m : ℕ} (hm : 2 ≤ m)
    (s : cohomologyTarget m ⟶ (cochains m).homology 1)
    (hs : s ≫ cohomologyToHom (show m ≠ 0 by omega) = 𝟙 _) :
    s ≫ homologyMap (cochainShear m) 1 ≠ s := by
  let f : cohomologyTarget m := (integralH1 (show m ≠ 0 by omega)).hom
  intro hfix
  exact no_cohomology_invariant_lift hm (s f) (ConcreteCategory.congr_hom hs f)
    (ConcreteCategory.congr_hom hfix f)

end Cohomology


section TensorHomology

/-- The chain projection discards `f` and keeps the free resolution of the cyclic degree-zero homology. -/
noncomputable def resolutionProjection {m : ℕ} (hm : m ≠ 0) :
    chain m ⟶ (cyclicTorLeftResolution hm).complex where
  f i := match i with
    | 0 => 𝟙 IntModule
    | 1 => first
    | _ + 2 => 0
  comm' := by
    intro i j hij
    rw [ComplexShape.down_Rel] at hij
    subst i
    cases j with
    | zero =>
      change first ≫ (cyclicIntegerSequence m).f = (first ≫ (cyclicIntegerSequence m).f) ≫ 𝟙 _
      exact (comp_id _).symm
    | succ j => exact (isZero_zero Mod).eq_of_src _ _

private noncomputable def resolutionOpcycles {m : ℕ} (hm : m ≠ 0) :
    (cyclicTorLeftResolution hm).complex.opcycles 0 ≅ residue m :=
  ((cyclicTorLeftResolution hm).complex.opcyclesIsCokernel (i := 1) (j := 0)
    (by simp [ComplexShape.prev])).coconePointUniqueUpToIso (cyclicIntegerSequence_shortExact hm).gIsCokernel

private theorem resolutionOpcycles_comm {m : ℕ} (hm : m ≠ 0) :
    (cyclicTorLeftResolution hm).complex.pOpcycles 0 ≫ (resolutionOpcycles hm).hom =
      (cyclicIntegerSequence m).g :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((cyclicTorLeftResolution hm).complex.opcyclesIsCokernel (i := 1) (j := 0)
      (by simp [ComplexShape.prev]))
    (cyclicIntegerSequence_shortExact hm).gIsCokernel WalkingParallelPair.one

/-- The projection to the resolution induces the chosen mod-`m` identification in degree zero. -/
theorem resolutionProjection_homology_zero {m : ℕ} (hm : m ≠ 0) :
    homologyMap (resolutionProjection hm) 0 ≫
        ((cyclicTorLeftResolution hm).complex.isoHomologyι₀ ≪≫ resolutionOpcycles hm).hom =
      (integralH0 hm).hom := by
  have h₀ : opcyclesMap (resolutionProjection hm) 0 ≫ (resolutionOpcycles hm).hom =
      (integralOpcyclesCoordinate hm).hom := by
    apply (cancel_epi ((chain m).pOpcycles 0)).1
    rw [p_opcyclesMap_assoc, resolutionOpcycles_comm, integralOpcyclesCoordinate_comm]
    change 𝟙 IntModule ≫ (cyclicIntegerSequence m).g = _
    exact id_comp _
  simp only [integralH0, Iso.trans_hom, isoHomologyι_hom, homologyι_naturality_assoc, h₀]

private theorem tensor_multiplication_zero (m : ℕ) :
    (tensorRight (residue m)).map (cyclicIntegerSequence m).f = 0 := by
  let F := tensorRight (residue m)
  have hId : F.map (𝟙 IntModule) = 𝟙 (F.obj IntModule) := F.map_id _
  change F.map ((m : ℤ) • 𝟙 IntModule) = 0
  calc
    _ = (m : ℤ) • F.map (𝟙 IntModule) := F.map_zsmul (f := 𝟙 IntModule) (r := (m : ℤ))
    _ = (m : ℤ) • 𝟙 (F.obj IntModule) := congrArg ((m : ℤ) • ·) hId
    _ = 0 := ?_
  let u := (λ_ (residue m)).hom
  have hu : (m : ℤ) • u = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change (m : ℤ) • u t = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  apply (cancel_mono u).1
  calc
    _ = (m : ℤ) • (𝟙 (F.obj IntModule) ≫ u) := Preadditive.zsmul_comp _ _ _
    _ = (m : ℤ) • u := congrArg ((m : ℤ) • ·) (id_comp u)
    _ = 0 := hu
    _ = 0 ≫ u := zero_comp.symm

/-- The original chain complex tensored termwise with the cyclic coefficients. -/
noncomputable def tensorChains (m : ℕ) : ChainComplex Mod ℕ :=
  ((tensorRight (residue m)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (chain m)

/-- The actual coefficient chain map induced by the integral shear. -/
noncomputable def tensorShear (m : ℕ) : tensorChains m ⟶ tensorChains m :=
  ((tensorRight (residue m)).mapHomologicalComplex (ComplexShape.down ℕ)).map (shear m).hom

private theorem tensorChains_d₁₀ (m : ℕ) : (tensorChains m).d 1 0 = 0 := by
  let F := tensorRight (residue m)
  change F.map (first ≫ (cyclicIntegerSequence m).f) = 0
  calc
    _ = F.map first ≫ F.map (cyclicIntegerSequence m).f := F.map_comp _ _
    _ = F.map first ≫ 0 := congrArg (F.map first ≫ ·) (tensor_multiplication_zero m)
    _ = 0 := comp_zero

/-- All differentials vanish after tensoring with the cyclic coefficients. -/
theorem tensor_differential_zero (m i j : ℕ) : (tensorChains m).d i j = 0 := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · rw [ComplexShape.down_Rel] at h
    subst i
    cases j with
    | zero => exact tensorChains_d₁₀ m
    | succ j =>
      have hd : (chain m).d (j + 1 + 1) (j + 1) = 0 :=
        ChainComplex.of_d objects (differential m) _ (j + 1)
      change (tensorRight (residue m)).map ((chain m).d (j + 1 + 1) (j + 1)) = 0
      rw [hd, Functor.map_zero]
  · exact (tensorChains m).shape i j h

private theorem tensorChains_d₂₁ (m : ℕ) : (tensorChains m).d 2 1 = 0 :=
  tensor_differential_zero m 2 1

private noncomputable def tensorResolution {m : ℕ} (hm : m ≠ 0) : ChainComplex Mod ℕ :=
  ((tensorRight (residue m)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (cyclicTorLeftResolution hm).complex

private noncomputable def tensorProjection {m : ℕ} (hm : m ≠ 0) :
    tensorChains m ⟶ tensorResolution hm :=
  ((tensorRight (residue m)).mapHomologicalComplex (ComplexShape.down ℕ)).map (resolutionProjection hm)

private theorem tensorResolution_d₁₀ {m : ℕ} (hm : m ≠ 0) : (tensorResolution hm).d 1 0 = 0 :=
  tensor_multiplication_zero m

private theorem tensorResolution_d₂₁ {m : ℕ} (hm : m ≠ 0) : (tensorResolution hm).d 2 1 = 0 :=
  (tensorRight (residue m)).map_zero _ _

private noncomputable def tensorDegreeOne (K : ChainComplex Mod ℕ) (hin : K.d 2 1 = 0)
    (hout : K.d 1 0 = 0) : K.homology 1 ≅ K.X 1 :=
  (K.isoHomologyπ 2 1 (by simp [ComplexShape.prev]) hin).symm ≪≫
    K.iCyclesIso 1 0 (ChainComplex.next_nat_succ 0) hout

@[reassoc]
private theorem tensorDegreeOne_natural {K L : ChainComplex Mod ℕ} (φ : K ⟶ L)
    (hKin : K.d 2 1 = 0) (hKout : K.d 1 0 = 0) (hLin : L.d 2 1 = 0) (hLout : L.d 1 0 = 0) :
    homologyMap φ 1 ≫ (tensorDegreeOne L hLin hLout).hom =
      (tensorDegreeOne K hKin hKout).hom ≫ φ.f 1 := by
  apply (cancel_epi (K.homologyπ 1)).1
  simp only [tensorDegreeOne, Iso.trans_hom, Iso.symm_hom, assoc, homologyπ_naturality_assoc,
    isoHomologyπ_hom_inv_id_assoc, iCyclesIso_hom, cyclesMap_i]

private abbrev residuePair (m : ℕ) : Mod := ModuleCat.of ℤ (ZMod m × ZMod m)

private noncomputable def tensorPairCoordinate (m : ℕ) : (tensorChains m).X 1 ≅ residuePair m :=
  (IntegerSmithTor.tensorCoordinates (residue m)).toModuleIso

/-- With cyclic coefficients, the actual degree-one homology is freely read in the `e,f` coordinates. -/
noncomputable def tensorH1 (m : ℕ) : (tensorChains m).homology 1 ≅ residuePair m :=
  tensorDegreeOne _ (tensorChains_d₂₁ m) (tensorChains_d₁₀ m) ≪≫ tensorPairCoordinate m

private def residueFirst (m : ℕ) : residuePair m ⟶ residue m :=
  ModuleCat.ofHom (LinearMap.fst ℤ (ZMod m) (ZMod m))

private def residueShear (m : ℕ) : residuePair m ⟶ residuePair m :=
  ModuleCat.ofHom ((residueFirst m).hom.prod (LinearMap.snd ℤ (ZMod m) (ZMod m) +
    (residueFirst m).hom))

private theorem tensorShear_degreeOne (m : ℕ) :
    (tensorShear m).f 1 ≫ (tensorPairCoordinate m).hom =
      (tensorPairCoordinate m).hom ≫ residueShear m := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  rintro ⟨x, y⟩ z
  change IntegerSmithTor.tensorCoordinates (residue m) (shearComponent 1 (x, y) ⊗ₜ[ℤ] z) =
    residueShear m (IntegerSmithTor.tensorCoordinates (residue m) ((x, y) ⊗ₜ[ℤ] z))
  rw [shearComponent_apply, IntegerSmithTor.tensorCoordinates_tmul, IntegerSmithTor.tensorCoordinates_tmul]
  change (x • z, (y + 1 * x) • z) = (x • z, y • z + x • z)
  simp only [one_mul, add_zsmul]

/-- The induced map on actual degree-one homology is `(a,b) ↦ (a,b+a)`. -/
theorem tensor_shear_coordinate (m : ℕ) (x : (tensorChains m).homology 1) :
    (tensorH1 m).hom (homologyMap (tensorShear m) 1 x) = (((tensorH1 m).hom x).1,
      ((tensorH1 m).hom x).2 + ((tensorH1 m).hom x).1) := by
  have h : homologyMap (tensorShear m) 1 ≫ (tensorH1 m).hom =
      (tensorH1 m).hom ≫ residueShear m := by
    let e := tensorDegreeOne (tensorChains m) (tensorChains_d₂₁ m) (tensorChains_d₁₀ m)
    let p := tensorPairCoordinate m
    change homologyMap (tensorShear m) 1 ≫ (e.hom ≫ p.hom) = (e.hom ≫ p.hom) ≫ residueShear m
    rw [← assoc, tensorDegreeOne_natural (tensorShear m) (tensorChains_d₂₁ m)
      (tensorChains_d₁₀ m) (tensorChains_d₂₁ m) (tensorChains_d₁₀ m), assoc, tensorShear_degreeOne, ← assoc]
  exact ConcreteCategory.congr_hom h x

private theorem tensorProjection_degreeOne {m : ℕ} (hm : m ≠ 0) :
    (tensorProjection hm).f 1 ≫ (λ_ (residue m)).hom = (tensorPairCoordinate m).hom ≫ residueFirst m := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  rintro ⟨x, y⟩ z
  change (λ_ (residue m)).hom (x ⊗ₜ[ℤ] z) =
    (IntegerSmithTor.tensorCoordinates (residue m) ((x, y) ⊗ₜ[ℤ] z)).1
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, IntegerSmithTor.tensorCoordinates_tmul]

/-- The e-coordinate in the genuine first-variable derived tensor with cyclic coefficients. -/
noncomputable def torCoordinate {m : ℕ} (hm : m ≠ 0) :
    ((Tor' Mod 1).obj (residue m)).obj (residue m) ≅ residue m :=
  (cyclicTorLeftResolution hm).isoLeftDerivedObj (tensorRight (residue m)) 1 ≪≫
    tensorDegreeOne _ (tensorResolution_d₂₁ hm) (tensorResolution_d₁₀ hm) ≪≫ λ_ (residue m)

/-- The right arrow to Tor is induced by the augmentation-compatible chain projection. -/
noncomputable def tensorToTor {m : ℕ} (hm : m ≠ 0) :
    (tensorChains m).homology 1 ⟶ ((Tor' Mod 1).obj (residue m)).obj (residue m) :=
  homologyMap (tensorProjection hm) 1 ≫
    ((cyclicTorLeftResolution hm).isoLeftDerivedObj (tensorRight (residue m)) 1).inv

/-- The right arrow to actual Tor reads the coefficient of the cycle `e`. -/
theorem tensorToTor_coordinate {m : ℕ} (hm : m ≠ 0) :
    tensorToTor hm ≫ (torCoordinate hm).hom = (tensorH1 m).hom ≫ residueFirst m := by
  let e := (cyclicTorLeftResolution hm).isoLeftDerivedObj (tensorRight (residue m)) 1
  let r := tensorDegreeOne (tensorResolution hm) (tensorResolution_d₂₁ hm) (tensorResolution_d₁₀ hm)
  let c := tensorDegreeOne (tensorChains m) (tensorChains_d₂₁ m) (tensorChains_d₁₀ m)
  change (homologyMap (tensorProjection hm) 1 ≫ e.inv) ≫ (e.hom ≫ r.hom ≫ (λ_ (residue m)).hom) =
    (c.hom ≫ (tensorPairCoordinate m).hom) ≫ residueFirst m
  simp only [assoc]
  calc
    _ = homologyMap (tensorProjection hm) 1 ≫ r.hom ≫ (λ_ (residue m)).hom :=
      congrArg (homologyMap (tensorProjection hm) 1 ≫ ·) (e.inv_hom_id_assoc _)
    _ = c.hom ≫ (tensorProjection hm).f 1 ≫ (λ_ (residue m)).hom :=
      tensorDegreeOne_natural_assoc (tensorProjection hm) (tensorChains_d₂₁ m) (tensorChains_d₁₀ m)
        (tensorResolution_d₂₁ hm) (tensorResolution_d₁₀ hm) _
    _ = _ := congrArg (c.hom ≫ ·) (tensorProjection_degreeOne hm)

/-- The shear preserves the projection onto the actual Tor target. -/
theorem tensorToTor_shear {m : ℕ} (hm : m ≠ 0) :
    homologyMap (tensorShear m) 1 ≫ tensorToTor hm = tensorToTor hm := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (ModuleCat.mono_iff_injective (torCoordinate hm).hom).1 inferInstance
  have h (y : (tensorChains m).homology 1) :
      (torCoordinate hm).hom (tensorToTor hm y) = ((tensorH1 m).hom y).1 :=
    ConcreteCategory.congr_hom (tensorToTor_coordinate hm) y
  change (torCoordinate hm).hom (tensorToTor hm (homologyMap (tensorShear m) 1 x)) =
    (torCoordinate hm).hom (tensorToTor hm x)
  rw [h, tensor_shear_coordinate, h]

/-- Every class in the actual Tor target has a lift. -/
theorem tensorToTor_surjective {m : ℕ} (hm : m ≠ 0) : Function.Surjective (tensorToTor hm) := by
  intro a
  refine ⟨(tensorH1 m).inv ((torCoordinate hm).hom a, 0), ?_⟩
  apply (ModuleCat.mono_iff_injective (torCoordinate hm).hom).1 inferInstance
  have h := ConcreteCategory.congr_hom (tensorToTor_coordinate hm) ((tensorH1 m).inv ((torCoordinate hm).hom a, 0))
  change _ = ((tensorH1 m).hom ((tensorH1 m).inv ((torCoordinate hm).hom a, 0))).1 at h
  rw [(tensorH1 m).inv_hom_id_apply] at h
  exact h

/-- Every lift of the generator of the actual Tor target moves under the shear. -/
theorem no_tensor_invariant_lift {m : ℕ} (hm : 2 ≤ m) (x : (tensorChains m).homology 1)
    (hx : tensorToTor (show m ≠ 0 by omega) x = (torCoordinate (show m ≠ 0 by omega)).inv 1) :
    homologyMap (tensorShear m) 1 x ≠ x := by
  let mNonzero : m ≠ 0 := by omega
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have h := ConcreteCategory.congr_hom (tensorToTor_coordinate mNonzero) x
  change (torCoordinate mNonzero).hom (tensorToTor mNonzero x) = ((tensorH1 m).hom x).1 at h
  rw [hx, (torCoordinate mNonzero).inv_hom_id_apply] at h
  intro hfix
  have hshear := tensor_shear_coordinate m x
  rw [hfix, ← h] at hshear
  have hcast : ((tensorH1 m).hom x).2 + 1 = ((tensorH1 m).hom x).2 + 0 := by
    simpa only [add_zero] using (congrArg Prod.snd hshear).symm
  exact one_ne_zero (add_left_cancel hcast)

/-- A section of the arrow to actual Tor cannot commute with the chain shear. -/
theorem no_tensor_natural_section {m : ℕ} (hm : 2 ≤ m)
    (s : ((Tor' Mod 1).obj (residue m)).obj (residue m) ⟶ (tensorChains m).homology 1)
    (hs : s ≫ tensorToTor (show m ≠ 0 by omega) = 𝟙 _) :
    s ≫ homologyMap (tensorShear m) 1 ≠ s := by
  let a := (torCoordinate (show m ≠ 0 by omega)).inv 1
  intro hfix
  exact no_tensor_invariant_lift hm (s a) (ConcreteCategory.congr_hom hs a)
    (ConcreteCategory.congr_hom hfix a)

end TensorHomology

end MathLibrary.HomologicalAlgebra.UniversalCoefficientShear
