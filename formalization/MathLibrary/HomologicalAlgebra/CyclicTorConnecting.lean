import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologySequence

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.MonoidalCategory CategoryTheory.Limits HomologicalComplex ZeroObject

local notation "C" => ModuleCat ℤ
local notation "I" => ModuleCat.of ℤ ℤ

namespace MathLibrary.HomologicalAlgebra

/-- The free resolution of the fixed left module in the second tensor argument. -/
noncomputable def cyclicTorLeftResolution {n : ℕ} (hn : n ≠ 0) :
    ProjectiveResolution (ModuleCat.of ℤ (ZMod n)) := by
  let S := cyclicIntegerSequence n
  letI : Projective S.X₁ := by change Projective I; infer_instance
  letI : Projective S.X₂ := by change Projective I; infer_instance
  exact twoTermProjectiveResolution S (cyclicIntegerSequence_shortExact hn)

/-- Tensor each first factor with the chosen resolution of the fixed left module. -/
noncomputable def cyclicTorTensorChains {n : ℕ} (hn : n ≠ 0) :
    C ⥤ ChainComplex C ℕ where
  obj M := ((tensorLeft M).mapHomologicalComplex _).obj (cyclicTorLeftResolution hn).complex
  map f := ((NatTrans.mapHomologicalComplex ((tensoringLeft C).map f) _).app
    (cyclicTorLeftResolution hn).complex)
  map_id M := by ext i; simp
  map_comp f g := by ext i; simp

instance {n : ℕ} (hn : n ≠ 0) : (cyclicTorTensorChains hn).PreservesZeroMorphisms where
  map_zero _ _ := by
    ext i
    simp [cyclicTorTensorChains]
    rfl

noncomputable abbrev cyclicTorTensorSequence {n : ℕ} (hn : n ≠ 0) : ShortComplex (ChainComplex C ℕ) :=
  (cyclicIntegerSequence n).map (cyclicTorTensorChains hn)

private noncomputable def tensorAtUnits {n : ℕ} (hn : n ≠ 0) (M : C) (i : ℕ) (hi : i = 0 ∨ i = 1) :
    ((cyclicTorTensorChains hn).obj M).X i ≅ M := by
  obtain (_ | _ | i) := i
  · exact ρ_ M
  · exact ρ_ M
  · exact False.elim (by omega)

theorem cyclicTorTensorSequence_shortExact {n : ℕ} (hn : n ≠ 0) : (cyclicTorTensorSequence hn).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  by_cases hi : i = 0 ∨ i = 1
  · let S := cyclicIntegerSequence n
    let e₁ := tensorAtUnits hn S.X₁ i hi
    let e₂ := tensorAtUnits hn S.X₂ i hi
    let e₃ := tensorAtUnits hn S.X₃ i hi
    refine ShortComplex.shortExact_of_iso ?_ (cyclicIntegerSequence_shortExact hn)
    exact (ShortComplex.isoMk e₁ e₂ e₃
      (by obtain (rfl | rfl) := hi <;> exact (rightUnitor_naturality S.f).symm)
      (by obtain (rfl | rfl) := hi <;> exact (rightUnitor_naturality S.g).symm)).symm
  · obtain (_ | _ | i) := i
    · exact (hi (Or.inl rfl)).elim
    · exact (hi (Or.inr rfl)).elim
    · let S := (cyclicTorTensorSequence hn).map (eval C (ComplexShape.down ℕ) (i+2))
      have h₁ : IsZero S.X₁ := (tensorLeft I).map_isZero (isZero_zero C)
      have h₂ : IsZero S.X₂ := (tensorLeft I).map_isZero (isZero_zero C)
      have h₃ : IsZero S.X₃ := (tensorLeft (ModuleCat.of ℤ (ZMod n))).map_isZero (isZero_zero C)
      change S.ShortExact
      exact {
        exact := S.exact_of_isZero_X₂ h₂
        mono_f := h₁.mono S.f
        epi_g := h₃.epi S.g
      }

private abbrev N (n : ℕ) := ModuleCat.of ℤ (ZMod n)

private theorem sequence_f (n : ℕ) :
    (cyclicIntegerSequence n).f = (n : ℤ) • 𝟙 I := rfl

private theorem cyclicTorTensor_d₁₀ {n : ℕ} (hn : n ≠ 0) (M : C) :
    ((cyclicTorTensorChains hn).obj M).d 1 0 = (n : ℤ) • 𝟙 (M ⊗ I) := by
  change (tensorLeft M).map ((cyclicTorLeftResolution hn).complex.d 1 0) = _
  have hd : (cyclicTorLeftResolution hn).complex.d 1 0 = (cyclicIntegerSequence n).f :=
    by rfl
  rw [hd, sequence_f]
  have hid : (tensorLeft M).map (𝟙 I) = 𝟙 (M ⊗ I) := (tensorLeft M).map_id I
  exact ((tensorLeft M).map_zsmul (f := 𝟙 I) (r := (n : ℤ))).trans
    (congrArg (fun d => (n : ℤ) • d) hid)

private noncomputable def rightUnitRepresentative (M : C) (f : I ⟶ M) : I ⟶ M ⊗ I :=
  f ≫ (ρ_ M).inv

private theorem cycle_at_right {n : ℕ} (hn : n ≠ 0) :
    rightUnitRepresentative (N n) (cyclicIntegerSequence n).g ≫ ((cyclicTorTensorSequence hn).X₃).d 1 0 = 0 := by
  change rightUnitRepresentative (N n) (cyclicIntegerSequence n).g ≫ ((cyclicTorTensorChains hn).obj (N n)).d 1 0 = 0
  have h := (cyclicIntegerSequence n).zero
  rw [sequence_f] at h
  have hz : (n : ℤ) • (cyclicIntegerSequence n).g = 0 := by
    calc
      (n : ℤ) • (cyclicIntegerSequence n).g =
          ((n : ℤ) • 𝟙 I) ≫ (cyclicIntegerSequence n).g := by
        simpa only [id_comp] using
          (Preadditive.zsmul_comp (𝟙 I) (cyclicIntegerSequence n).g (n : ℤ)).symm
      _ = 0 := h
  rw [cyclicTorTensor_d₁₀, rightUnitRepresentative]
  have hcomp := Preadditive.comp_zsmul
    ((cyclicIntegerSequence n).g ≫ (ρ_ (N n)).inv) (𝟙 (N n ⊗ I)) (n : ℤ)
  calc
    _ = (n : ℤ) • ((cyclicIntegerSequence n).g ≫ (ρ_ (N n)).inv) := by
      simpa only [comp_id] using hcomp
    _ = ((n : ℤ) • (cyclicIntegerSequence n).g) ≫ (ρ_ (N n)).inv :=
      (Preadditive.zsmul_comp (cyclicIntegerSequence n).g (ρ_ (N n)).inv (n : ℤ)).symm
    _ = 0 := by rw [hz, zero_comp]

private theorem lift_in_middle {n : ℕ} (hn : n ≠ 0) :
    (ρ_ I).inv ≫ (cyclicTorTensorSequence hn).g.f 1 = rightUnitRepresentative (N n) (cyclicIntegerSequence n).g :=
  (rightUnitor_inv_naturality (cyclicIntegerSequence n).g).symm

private theorem preimage_on_left {n : ℕ} (hn : n ≠ 0) :
    (ρ_ I).inv ≫ (cyclicTorTensorSequence hn).f.f 0 = (ρ_ I).inv ≫ (cyclicTorTensorSequence hn).X₂.d 1 0 := by
  trans (cyclicIntegerSequence n).f ≫ (ρ_ I).inv
  · exact (rightUnitor_inv_naturality (cyclicIntegerSequence n).f).symm
  · change _ = (ρ_ I).inv ≫ ((cyclicTorTensorChains hn).obj I).d 1 0
    rw [cyclicTorTensor_d₁₀, sequence_f]
    calc
      _ = (n : ℤ) • (ρ_ I).inv := by
        simpa only [id_comp] using Preadditive.zsmul_comp (𝟙 I) (ρ_ I).inv (n : ℤ)
      _ = _ := by
        simpa only [comp_id] using (Preadditive.comp_zsmul (ρ_ I).inv (𝟙 (I ⊗ I)) (n : ℤ)).symm

noncomputable def cyclicTorRightCycle {n : ℕ} (hn : n ≠ 0) : I ⟶ (cyclicTorTensorSequence hn).X₃.cycles 1 :=
  (cyclicTorTensorSequence hn).X₃.liftCycles (rightUnitRepresentative (N n) (cyclicIntegerSequence n).g) 0
    (ChainComplex.next_nat_succ 0) (cycle_at_right hn)

noncomputable def cyclicTorLeftCycle {n : ℕ} (hn : n ≠ 0) : I ⟶ (cyclicTorTensorSequence hn).X₁.cycles 0 :=
  (cyclicTorTensorSequence hn).X₁.liftCycles (ρ_ I).inv 0
    ChainComplex.next_nat_zero (by rw [HomologicalComplex.shape _ _ _ (by decide), comp_zero])

theorem cyclicTorConnecting_cycles {n : ℕ} (hn : n ≠ 0) :
    cyclicTorRightCycle hn ≫ (cyclicTorTensorSequence hn).X₃.homologyπ 1 ≫
      (cyclicTorTensorSequence_shortExact hn).δ 1 0 (by decide) =
    cyclicTorLeftCycle hn ≫ (cyclicTorTensorSequence hn).X₁.homologyπ 0 := by
  exact (cyclicTorTensorSequence_shortExact hn).δ_eq 1 0 (by decide)
    (rightUnitRepresentative (N n) (cyclicIntegerSequence n).g) (cycle_at_right hn)
    (ρ_ I).inv (lift_in_middle hn) (ρ_ I).inv (preimage_on_left hn) 0 ChainComplex.next_nat_zero

private theorem cyclicTorLeftResolution_π₀ {n : ℕ} (hn : n ≠ 0) :
    (cyclicTorLeftResolution hn).π.f 0 = (cyclicIntegerSequence n).g := by
  simp [cyclicTorLeftResolution, twoTermProjectiveResolution]

/-- The augmenting comparison from degree-zero homology to the underived tensor. -/
noncomputable def cyclicTorDegreeZeroTensorIso {n : ℕ} (hn : n ≠ 0) :
    (cyclicTorTensorSequence hn).X₁.homology 0 ≅ I ⊗ N n :=
  ((cyclicTorLeftResolution hn).isoLeftDerivedObj (tensorLeft I) 0).symm ≪≫
    ((tensorLeft I).leftDerivedZeroIsoSelf).app (N n)

private noncomputable abbrev cyclicTorDegreeZeroTensor {n : ℕ} (hn : n ≠ 0) :
    (cyclicTorTensorSequence hn).X₁.homology 0 ⟶ I ⊗ N n :=
  (cyclicTorDegreeZeroTensorIso hn).hom

set_option backward.isDefEq.respectTransparency false in
private theorem cyclicTorDegreeZeroTensor_eq {n : ℕ} (hn : n ≠ 0) :
    cyclicTorDegreeZeroTensor hn =
    (cyclicTorTensorSequence hn).X₁.homologyι 0 ≫ (cyclicTorLeftResolution hn).fromLeftDerivedZero' (tensorLeft I) := by
  change ((cyclicTorLeftResolution hn).isoLeftDerivedObj (tensorLeft I) 0).inv ≫
    (tensorLeft I).fromLeftDerivedZero.app (N n) = _
  rw [(cyclicTorLeftResolution hn).fromLeftDerivedZero_eq (tensorLeft I), Iso.inv_hom_id_assoc]
  rfl

/-- The image of the cycle represented by the class of one, in the actual derived tensor. -/
noncomputable def cyclicTorOneGenerator {n : ℕ} (hn : n ≠ 0) :
    I ⟶ ((Tor C 1).obj (N n)).obj (N n) :=
  cyclicTorRightCycle hn ≫ (cyclicTorTensorSequence hn).X₃.homologyπ 1 ≫
    ((cyclicTorLeftResolution hn).isoLeftDerivedObj (tensorLeft (N n)) 1).inv

/-- The chain connecting map, transported to the degree-one Tor object and the actual tensor. -/
noncomputable def cyclicTorConnecting {n : ℕ} (hn : n ≠ 0) :
    ((Tor C 1).obj (N n)).obj (N n) ⟶ I ⊗ N n :=
  ((cyclicTorLeftResolution hn).isoLeftDerivedObj (tensorLeft (N n)) 1).hom ≫
    (cyclicTorTensorSequence_shortExact hn).δ 1 0 (by decide) ≫ cyclicTorDegreeZeroTensor hn

set_option backward.isDefEq.respectTransparency false in
/-- In the left-resolution coordinates, the connecting map sends the class of one to one. -/
theorem cyclicTorConnecting_generator {n : ℕ} (hn : n ≠ 0) :
    cyclicTorOneGenerator hn ≫ cyclicTorConnecting hn ≫ (λ_ (N n)).hom = (cyclicIntegerSequence n).g := by
  unfold cyclicTorOneGenerator cyclicTorConnecting
  simp only [assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% cyclicTorConnecting_cycles hn, cyclicTorDegreeZeroTensor_eq]
  simp only [assoc, HomologicalComplex.homology_π_ι_assoc, cyclicTorLeftCycle,
    HomologicalComplex.liftCycles_i_assoc]
  have hp : (cyclicTorTensorSequence hn).X₁.pOpcycles 0 ≫
      (cyclicTorLeftResolution hn).fromLeftDerivedZero' (tensorLeft I) =
      (tensorLeft I).map (cyclicIntegerSequence n).g :=
    (ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero' (cyclicTorLeftResolution hn) (tensorLeft I)).trans
      (congrArg (tensorLeft I).map (cyclicTorLeftResolution_π₀ hn))
  rw [reassoc_of% hp]
  have hu : (ρ_ I) = (λ_ I) := Iso.ext (@unitors_equal (ModuleCat ℤ) _ _).symm
  rw [hu]
  exact (id_whiskerLeft_symm (cyclicIntegerSequence n).g).symm

private theorem scalar_zero_of_iso {n : ℕ} {M : C} (e : M ≅ N n) :
    (n : ℤ) • 𝟙 M = 0 := by
  have hz : (n : ℤ) • 𝟙 (N n) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (n : ℤ) • x = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  apply (cancel_mono e.hom).1
  calc
    _ = (n : ℤ) • e.hom := by
      simpa only [id_comp] using Preadditive.zsmul_comp (𝟙 M) e.hom (n : ℤ)
    _ = e.hom ≫ ((n : ℤ) • 𝟙 (N n)) := by
      simpa only [comp_id] using (Preadditive.comp_zsmul e.hom (𝟙 (N n)) (n : ℤ)).symm
    _ = _ := by rw [hz, comp_zero, zero_comp]

private theorem d_to_one_zero {n : ℕ} (hn : n ≠ 0) : (cyclicTorTensorSequence hn).X₃.d 2 1 = 0 := by
  have h : IsZero ((tensorLeft (N n)).obj (0 : C)) :=
    (tensorLeft (N n)).map_isZero (isZero_zero C)
  exact h.eq_of_src _ _

private theorem d_from_one_zero {n : ℕ} (hn : n ≠ 0) : (cyclicTorTensorSequence hn).X₃.d 1 0 = 0 := by
  change ((cyclicTorTensorChains hn).obj (N n)).d 1 0 = _
  rw [cyclicTorTensor_d₁₀]
  exact scalar_zero_of_iso (ρ_ (N n))

/-- The degree-one coordinate is the cycle in the tensor with the first free term. -/
noncomputable def cyclicTorOneCoordinate {n : ℕ} (hn : n ≠ 0) :
    ((Tor C 1).obj (N n)).obj (N n) ≅ N n :=
  (cyclicTorLeftResolution hn).isoLeftDerivedObj (tensorLeft (N n)) 1 ≪≫
    ((cyclicTorTensorSequence hn).X₃.isoHomologyπ 2 1 (by simp [ComplexShape.prev])
      (d_to_one_zero hn)).symm ≪≫
    (cyclicTorTensorSequence hn).X₃.iCyclesIso 1 0 (ChainComplex.next_nat_succ 0) (d_from_one_zero hn) ≪≫
    ρ_ (N n)

set_option backward.isDefEq.respectTransparency false in
theorem cyclicTorOneGenerator_coordinate {n : ℕ} (hn : n ≠ 0) :
    cyclicTorOneGenerator hn ≫ (cyclicTorOneCoordinate hn).hom = (cyclicIntegerSequence n).g := by
  simp only [cyclicTorOneGenerator, cyclicTorOneCoordinate, Iso.trans_hom, Iso.symm_hom,
    assoc, Iso.inv_hom_id_assoc, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.iCyclesIso_hom,
    cyclicTorRightCycle, HomologicalComplex.liftCycles_i_assoc, rightUnitRepresentative, Iso.inv_hom_id, comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Under the explicit cycle and tensor coordinates the connecting map is the identity. -/
theorem cyclicTorConnecting_coordinate {n : ℕ} (hn : n ≠ 0) :
    cyclicTorConnecting hn ≫ (λ_ (N n)).hom = (cyclicTorOneCoordinate hn).hom := by
  let E := cyclicTorOneCoordinate hn
  haveI : Epi (cyclicTorOneGenerator hn ≫ E.hom) := by
    change Epi (cyclicTorOneGenerator hn ≫ (cyclicTorOneCoordinate hn).hom)
    rw [cyclicTorOneGenerator_coordinate hn]
    exact (cyclicIntegerSequence_shortExact hn).epi_g
  haveI : Epi (cyclicTorOneGenerator hn) := by
    have hc : Epi ((cyclicTorOneGenerator hn ≫ E.hom) ≫ E.inv) := inferInstance
    simpa only [assoc, Iso.hom_inv_id, comp_id] using hc
  apply (cancel_epi (cyclicTorOneGenerator hn)).1
  rw [cyclicTorConnecting_generator hn, cyclicTorOneGenerator_coordinate hn]

set_option backward.isDefEq.respectTransparency false in
/-- The actual tensor map following the connecting map is multiplication by the modulus and is zero. -/
theorem cyclicTorConnecting_next_zero {n : ℕ} :
    (tensorRight (N n)).map (cyclicIntegerSequence n).f = 0 := by
  let F := tensorRight (N n)
  have hid : F.map (𝟙 I) = 𝟙 (I ⊗ N n) := F.map_id I
  rw [sequence_f]
  calc
    _ = (n : ℤ) • 𝟙 (I ⊗ N n) :=
      (F.map_zsmul (f := 𝟙 I) (r := (n : ℤ))).trans (congrArg (fun d => (n : ℤ) • d) hid)
    _ = 0 := scalar_zero_of_iso (λ_ (N n))

set_option backward.isDefEq.respectTransparency false in
/-- The cyclic connecting map reaches the entire kernel at the first tensor term. -/
theorem cyclicTorConnecting_exact {n : ℕ} (hn : n ≠ 0) :
    (ShortComplex.mk (cyclicTorConnecting hn)
      ((tensorRight (N n)).map (cyclicIntegerSequence n).f)
      (by rw [cyclicTorConnecting_next_zero, comp_zero])).Exact := by
  have he : cyclicTorConnecting hn =
      (cyclicTorOneCoordinate hn).hom ≫ (λ_ (N n)).inv := by
    apply (cancel_mono (λ_ (N n)).hom).1
    rw [cyclicTorConnecting_coordinate hn, assoc, Iso.inv_hom_id, comp_id]
  refine (ShortComplex.exact_iff_epi _ (cyclicTorConnecting_next_zero (n := n))).2 ?_
  change Epi (cyclicTorConnecting hn)
  rw [he]
  infer_instance

end MathLibrary.HomologicalAlgebra
