import MathLibrary.AlgebraicTopology.SingularConstantEdge
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvarianceTopCat

namespace MathLibrary.AlgebraicTopology.TwoIntervalsHomology

open CategoryTheory CategoryTheory.Limits Opposite Simplicial Topology unitInterval
open _root_.AlgebraicTopology
open SingularConstantEdge (chains integerCoefficients constantGenerator constantSimplex)
open scoped DirectSum

noncomputable section

/-- The topological disjoint union of two closed unit intervals. -/
abbrev TwoIntervals : TopCat := TopCat.of (I ⊕ I)

private abbrev TwoPoints : TopCat := TopCat.of (Fin 2)

/-- The left interval has label zero and the right interval has label one. -/
def componentLabel : TwoIntervals → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

private def component : TwoIntervals ⟶ TwoPoints :=
  TopCat.ofHom ⟨componentLabel, continuous_const.sumElim continuous_const⟩

/-- The two labels give exactly the path components. -/
theorem joined_iff_componentLabel (x y : TwoIntervals) :
    Joined x y ↔ componentLabel x = componentLabel y := by
  letI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  constructor
  · rintro ⟨p⟩
    let f : C(I, Fin 2) := ⟨fun t => componentLabel (p t), component.hom.continuous.comp p.continuous⟩
    have h := TotallyDisconnectedSpace.eq_of_continuous f f.continuous (0 : I) 1
    change componentLabel (p 0) = componentLabel (p 1) at h
    simpa only [Path.source, Path.target] using h
  · rcases x with x | x <;> rcases y with y | y
    · exact fun _ => ⟨(PathConnectedSpace.joined x y).somePath.map continuous_inl⟩
    · simp [componentLabel]
    · simp [componentLabel]
    · exact fun _ => ⟨(PathConnectedSpace.joined x y).somePath.map continuous_inr⟩

/-- Every singular simplex lies entirely in one interval. -/
theorem simplex_componentLabel (n : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), TwoIntervals))
    (u v : stdSimplex ℝ (Fin (n + 1))) : componentLabel (f u) = componentLabel (f v) :=
  TotallyDisconnectedSpace.eq_of_continuous _ (component.hom.continuous.comp f.continuous) u v

private def endpoints : TwoPoints ⟶ TwoIntervals :=
  TopCat.ofHom ⟨fun i => if i = 0 then Sum.inl 0 else Sum.inr 0, continuous_of_discreteTopology⟩

private theorem endpoints_component : endpoints ≫ component = 𝟙 _ := by
  ext i
  fin_cases i <;> rfl

private def shrink : C(I × I, I) :=
  ⟨fun p => p.1 * p.2, (show Continuous (fun p : I × I => (p.1 : ℝ) * (p.2 : ℝ)) from
      (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

private def shrinkIntervals : TopCat.Homotopy (component ≫ endpoints) (𝟙 TwoIntervals) where
  toContinuousMap :=
    ⟨fun p => Sum.elim (Sum.inl ∘ shrink) (Sum.inr ∘ shrink) (Homeomorph.prodSumDistrib p),
      ((continuous_inl.comp shrink.continuous).sumElim
        (continuous_inr.comp shrink.continuous)).comp Homeomorph.prodSumDistrib.continuous⟩
  map_zero_left := by
    rintro (x | x)
    · change Sum.inl ((0 : I) * x) = (Sum.inl 0 : I ⊕ I)
      rw [zero_mul]
    · change Sum.inr ((0 : I) * x) = (Sum.inr 0 : I ⊕ I)
      rw [zero_mul]
  map_one_left := by
    rintro (x | x)
    · change Sum.inl ((1 : I) * x) = (Sum.inl x : I ⊕ I)
      rw [one_mul]
    · change Sum.inr ((1 : I) * x) = (Sum.inr x : I ⊕ I)
      rw [one_mul]

private abbrev integerHomology (n : ℕ) : TopCat ⥤ ModuleCat ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) n).obj integerCoefficients

private def componentHomologyIso (n : ℕ) : (chains TwoIntervals).homology n ≅ (chains TwoPoints).homology n := by
  let F := integerHomology n
  have h := shrinkIntervals.congr_homologyMap_singularChainComplexFunctor integerCoefficients n
  change F.map (component ≫ endpoints) = F.map (𝟙 TwoIntervals) at h
  exact {
    hom := F.map component
    inv := F.map endpoints
    hom_inv_id := (F.map_comp component endpoints).symm.trans (h.trans (F.map_id _))
    inv_hom_id := (F.map_comp endpoints component).symm.trans
      ((congrArg (fun f : TwoPoints ⟶ TwoPoints => F.map f) endpoints_component).trans (F.map_id _)) }

/-- The first integer singular homology of the two intervals vanishes. -/
theorem firstHomology_isZero : IsZero ((chains TwoIntervals).homology 1) :=
  (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) 1
    integerCoefficients TwoPoints (by decide)).of_iso (componentHomologyIso 1)

private abbrev integerChains : TopCat ⥤ ChainComplex (ModuleCat ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj integerCoefficients

@[reassoc]
private theorem constantGenerator_naturality {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) (x : X) :
    constantGenerator X n x ≫ (integerChains.map f).f n = constantGenerator Y n (f x) := by
  let degreeMap := (TopCat.toSSet.map f).app (op ⦋n⦌)
  change Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => integerCoefficients)
      (constantSimplex X n x) ≫ (sigmaConst.obj integerCoefficients).map degreeMap = _
  rw [sigmaConst_obj_map]
  have h := Sigma.ι_comp_map'
    (f := fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => integerCoefficients)
    (g := fun _ : (TopCat.toSSet.obj Y) _⦋n⦌ => integerCoefficients)
    degreeMap (fun _ => 𝟙 integerCoefficients) (constantSimplex X n x)
  rw [Category.id_comp] at h
  exact h

private def pointClassMap (X : TopCat) (x : X) : integerCoefficients ⟶ (chains X).homology 0 :=
  constantGenerator X 0 x ≫ (chains X).pOpcycles 0 ≫ (chains X).isoHomologyι₀.inv

/-- The degree-zero homology class of the point `x` in integer singular homology. -/
def pointClass (X : TopCat) (x : X) : (chains X).homology 0 := pointClassMap X x ⟨1⟩

private theorem pointClassMap_naturality {X Y : TopCat} (f : X ⟶ Y) (x : X) :
    pointClassMap X x ≫ (integerHomology 0).map f = pointClassMap Y (f x) := by
  change (constantGenerator X 0 x ≫ (chains X).pOpcycles 0 ≫ (chains X).isoHomologyι₀.inv) ≫
    HomologicalComplex.homologyMap (integerChains.map f) 0 = _
  simp only [Category.assoc, ChainComplex.isoHomologyι₀_inv_naturality,
    HomologicalComplex.p_opcyclesMap_assoc, constantGenerator_naturality_assoc, pointClassMap]

private theorem differentialOnPoints : (chains TwoPoints).d 1 0 = 0 := by
  let Z := ∐ fun _ : TwoPoints => integerCoefficients
  let K := ChainComplex.alternatingConst.obj Z
  let e : chains TwoPoints ≅ K :=
    singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat ℤ) integerCoefficients TwoPoints
  haveI : IsIso (e.hom.f 0) := inferInstanceAs
    (IsIso ((HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) 0).map e.hom))
  have hd : K.d 1 0 = 0 := by
    simp [K]
    rfl
  have h := e.hom.comm 1 0
  rw [hd, comp_zero] at h
  apply (cancel_mono (e.hom.f 0)).mp
  rw [zero_comp]
  exact h.symm

private def degreeZeroSimplexEquiv : (TopCat.toSSet.obj TwoPoints) _⦋0⦌ ≃ Fin 2 :=
  (TwoPoints.toSSetObjEquiv (op ⦋0⦌)).trans
    { toFun := fun f => f default
      invFun := fun i => ContinuousMap.const _ i
      left_inv := by
        intro f
        apply ContinuousMap.ext
        intro z
        exact congrArg f (Subsingleton.elim default z)
      right_inv := fun _ => rfl }

private def pointsDegreeZeroIso : (chains TwoPoints).X 0 ≅ ∐ fun _ : Fin 2 => integerCoefficients :=
  (sigmaConst.obj integerCoefficients).mapIso (Equiv.toIso degreeZeroSimplexEquiv)

private theorem pointsDegreeZeroIso_generator (i : Fin 2) :
    constantGenerator TwoPoints 0 i ≫ pointsDegreeZeroIso.hom =
      Sigma.ι (fun _ : Fin 2 => integerCoefficients) i := by
  change Sigma.ι (fun _ : (TopCat.toSSet.obj TwoPoints) _⦋0⦌ => integerCoefficients)
      (constantSimplex TwoPoints 0 i) ≫
    (sigmaConst.obj integerCoefficients).map (Equiv.toIso degreeZeroSimplexEquiv).hom = _
  rw [sigmaConst_obj_map]
  have h := Sigma.ι_comp_map'
    (f := fun _ : (TopCat.toSSet.obj TwoPoints) _⦋0⦌ => integerCoefficients)
    (g := fun _ : Fin 2 => integerCoefficients)
    degreeZeroSimplexEquiv (fun _ => 𝟙 integerCoefficients) (constantSimplex TwoPoints 0 i)
  rw [Category.id_comp] at h
  exact h

private def pointsOpcyclesIso : (chains TwoPoints).opcycles 0 ≅ (chains TwoPoints).X 0 :=
  ((chains TwoPoints).pOpcyclesIso 1 0 (ChainComplex.prev ℕ 0) differentialOnPoints).symm

private def directSumCoordinates : (⨁ _ : Fin 2, ULift ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (DirectSum.linearEquivFunOnFintype ℤ (Fin 2) (fun _ => ULift ℤ)).trans
    (LinearEquiv.piCongrRight fun _ => ULift.moduleEquiv)

private def pointsCoordinates : (chains TwoPoints).homology 0 ≅ ModuleCat.of ℤ (Fin 2 → ℤ) :=
  (chains TwoPoints).isoHomologyι₀ ≪≫ pointsOpcyclesIso ≪≫ pointsDegreeZeroIso ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : Fin 2 => integerCoefficients) ≪≫
    LinearEquiv.toModuleIso directSumCoordinates

private theorem pointsCoordinates_point (i : Fin 2) :
    pointsCoordinates.hom (pointClass TwoPoints i) = Pi.single i 1 := by
  let pair : Fin 2 → ModuleCat ℤ := fun _ => integerCoefficients
  have h : pointClassMap TwoPoints i ≫ pointsCoordinates.hom =
      Sigma.ι pair i ≫ (ModuleCat.coprodIsoDirectSum pair).hom ≫
        (LinearEquiv.toModuleIso directSumCoordinates).hom := by
    simp only [pointsCoordinates, Iso.trans_hom, pointClassMap, Category.assoc, Iso.inv_hom_id_assoc,
      pointsOpcyclesIso, Iso.symm_hom, HomologicalComplex.pOpcyclesIso_hom_inv_id_assoc]
    simpa only [Category.assoc] using congrArg (fun f => f ≫ (ModuleCat.coprodIsoDirectSum pair).hom ≫
      (LinearEquiv.toModuleIso directSumCoordinates).hom) (pointsDegreeZeroIso_generator i)
  rw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom] at h
  have hv := congrArg (fun f : integerCoefficients ⟶ ModuleCat.of ℤ (Fin 2 → ℤ) => f ⟨1⟩) h
  change pointsCoordinates.hom (pointClass TwoPoints i) =
    directSumCoordinates (DirectSum.lof ℤ (Fin 2) (fun _ => ULift ℤ) i ⟨1⟩) at hv
  rw [hv]
  change (LinearEquiv.piCongrRight fun _ : Fin 2 => (ULift.moduleEquiv : ULift ℤ ≃ₗ[ℤ] ℤ))
    ((DirectSum.linearEquivFunOnFintype ℤ (Fin 2) (fun _ => ULift ℤ))
      (DirectSum.lof ℤ (Fin 2) (fun _ => ULift ℤ) i ⟨1⟩)) = _
  rw [DirectSum.linearEquivFunOnFintype_lof]
  funext j
  change ULift.down ((Pi.single i (ULift.up (1 : ℤ)) : Fin 2 → ULift ℤ) j) =
    (Pi.single i (1 : ℤ) : Fin 2 → ℤ) j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hji]

/-- The degree-zero integer homology has one coordinate for each interval. -/
def zeroHomologyEquiv : (chains TwoIntervals).homology 0 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (componentHomologyIso 0 ≪≫ pointsCoordinates).toLinearEquiv

/-- The class of a point is the unit vector for its component. -/
theorem zeroHomologyEquiv_point (x : TwoIntervals) :
    zeroHomologyEquiv (pointClass TwoIntervals x) = Pi.single (componentLabel x) 1 := by
  have h := congrArg (fun f : integerCoefficients ⟶ (chains TwoPoints).homology 0 => f ⟨1⟩)
    (pointClassMap_naturality component x)
  change (integerHomology 0).map component (pointClass TwoIntervals x) =
    pointClass TwoPoints (component x) at h
  change pointsCoordinates.hom ((integerHomology 0).map component (pointClass TwoIntervals x)) = _
  rw [h, pointsCoordinates_point]
  rfl

/-- The augmentation on `H₀` takes the sum of the two component coefficients. -/
def augmentation : (chains TwoIntervals).homology 0 →ₗ[ℤ] ℤ where
  toFun z := zeroHomologyEquiv z 0 + zeroHomologyEquiv z 1
  map_add' x y := by
    simp only [map_add, Pi.add_apply]
    abel
  map_smul' a x := by simp [Int.mul_add]

/-- Each point augments to one. -/
theorem augmentation_point (x : TwoIntervals) : augmentation (pointClass TwoIntervals x) = 1 := by
  change zeroHomologyEquiv (pointClass TwoIntervals x) 0 +
    zeroHomologyEquiv (pointClass TwoIntervals x) 1 = 1
  rw [zeroHomologyEquiv_point]
  cases x <;> simp [componentLabel]

/-- Reduced zeroth homology is the kernel of the augmentation. -/
abbrev ReducedZeroHomology := LinearMap.ker augmentation

private def oppositeCoefficients (a : ℤ) : Fin 2 → ℤ := fun i => if i = 0 then a else -a

/-- The reduced zeroth homology of the two intervals is `ℤ`. -/
def reducedZeroHomologyEquiv : ℤ ≃ₗ[ℤ] ReducedZeroHomology where
  toFun a := ⟨zeroHomologyEquiv.symm (oppositeCoefficients a), by
    change augmentation (zeroHomologyEquiv.symm (oppositeCoefficients a)) = 0
    change zeroHomologyEquiv (zeroHomologyEquiv.symm (oppositeCoefficients a)) 0 +
      zeroHomologyEquiv (zeroHomologyEquiv.symm (oppositeCoefficients a)) 1 = 0
    simp [oppositeCoefficients]⟩
  invFun z := zeroHomologyEquiv z.val 0
  left_inv _ := by simp [oppositeCoefficients]
  right_inv z := by
    apply Subtype.ext
    apply zeroHomologyEquiv.injective
    change zeroHomologyEquiv (zeroHomologyEquiv.symm (oppositeCoefficients (zeroHomologyEquiv z.val 0))) = _
    rw [LinearEquiv.apply_symm_apply]
    have hz : zeroHomologyEquiv z.val 0 + zeroHomologyEquiv z.val 1 = 0 := z.property
    funext i
    fin_cases i
    · rfl
    · change -zeroHomologyEquiv z.val 0 = zeroHomologyEquiv z.val 1
      omega
  map_add' a b := by
    apply Subtype.ext
    apply zeroHomologyEquiv.injective
    change zeroHomologyEquiv (zeroHomologyEquiv.symm (oppositeCoefficients (a + b))) =
      zeroHomologyEquiv (zeroHomologyEquiv.symm (oppositeCoefficients a) +
        zeroHomologyEquiv.symm (oppositeCoefficients b))
    simp only [map_add, LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i
    · rfl
    · change -(a + b) = -a + -b
      omega
  map_smul' a b := by
    apply Subtype.ext
    apply zeroHomologyEquiv.injective
    change zeroHomologyEquiv (zeroHomologyEquiv.symm (oppositeCoefficients (a • b))) =
      zeroHomologyEquiv (a • zeroHomologyEquiv.symm (oppositeCoefficients b))
    simp only [LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp [oppositeCoefficients]

/-- Math Workspace anchor: h-ae41d6664c4966aa. The difference of a left point and a
right point generates the reduced zeroth homology. -/
theorem reducedZeroHomologyEquiv_one (x y : I) :
    (reducedZeroHomologyEquiv 1 : (chains TwoIntervals).homology 0) =
      pointClass TwoIntervals (Sum.inl x) - pointClass TwoIntervals (Sum.inr y) := by
  apply zeroHomologyEquiv.injective
  change zeroHomologyEquiv (zeroHomologyEquiv.symm (oppositeCoefficients 1)) = _
  rw [LinearEquiv.apply_symm_apply, map_sub, zeroHomologyEquiv_point, zeroHomologyEquiv_point]
  funext i
  fin_cases i <;> simp [oppositeCoefficients, componentLabel]

end

end MathLibrary.AlgebraicTopology.TwoIntervalsHomology
