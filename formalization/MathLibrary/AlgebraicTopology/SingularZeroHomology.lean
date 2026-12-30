import MathLibrary.AlgebraicTopology.SingularConstantEdge
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp

namespace MathLibrary.AlgebraicTopology.SingularZeroHomology

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open _root_.AlgebraicTopology
open SingularConstantEdge (chains integerCoefficients constantSimplex constantGenerator)
open scoped Classical DirectSum

universe u

noncomputable section

private abbrev Simplex (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

private def vertex (X : TopCat.{u}) {n : ℕ} (s : Simplex X n) (i : Fin (n + 1)) : X :=
  X.toSSetObjEquiv (op ⦋n⦌) s (stdSimplex.vertex (S := ℝ) i)

private theorem vertex_constant (X : TopCat.{u}) (n : ℕ) (x : X) (i : Fin (n + 1)) :
    vertex X (constantSimplex X n x) i = x := rfl

private theorem zeroSimplex_eq_constant (X : TopCat.{u}) (s : Simplex X 0) :
    s = constantSimplex X 0 (vertex X s 0) := by
  apply (X.toSSetObjEquiv (op ⦋0⦌)).injective
  apply ContinuousMap.ext
  intro t
  change X.toSSetObjEquiv (op ⦋0⦌) s t = X.toSSetObjEquiv (op ⦋0⦌) s (stdSimplex.vertex 0)
  exact congrArg _ (Subsingleton.elim (α := ↥(stdSimplex ℝ (Fin 1))) t (stdSimplex.vertex 0))

private theorem vertex_face (X : TopCat.{u}) (n : ℕ) (s : Simplex X (n + 1)) (i : Fin (n + 2))
    (j : Fin (n + 1)) :
    vertex X ((TopCat.toSSet.obj X).δ i s) j = vertex X s (i.succAbove j) := by
  change X.toSSetObjEquiv (op ⦋n + 1⦌) s
    (stdSimplex.map (SimplexCategory.δ i) (stdSimplex.vertex j)) = _
  rw [stdSimplex.map_vertex]
  rfl

/-- The singular one-simplex parameterized by the path from vertex zero to vertex one. -/
def pathSimplex (X : TopCat.{u}) {x y : X} (p : Path x y) : Simplex X 1 :=
  (X.toSSetObjEquiv (op ⦋1⦌)).symm (p.toContinuousMap.comp
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩)

private theorem pathSimplex_face_zero (X : TopCat.{u}) {x y : X} (p : Path x y) :
    (TopCat.toSSet.obj X).δ (0 : Fin 2) (pathSimplex X p) = constantSimplex X 0 y := by
  rw [zeroSimplex_eq_constant X ((TopCat.toSSet.obj X).δ (0 : Fin 2) (pathSimplex X p)), vertex_face]
  congr 1
  change X.toSSetObjEquiv (op ⦋1⦌) ((X.toSSetObjEquiv (op ⦋1⦌)).symm _) (stdSimplex.vertex 1) = y
  rw [Equiv.apply_symm_apply]
  change p (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = y
  rw [stdSimplexHomeomorphUnitInterval_one, Path.target]

private theorem pathSimplex_face_one (X : TopCat.{u}) {x y : X} (p : Path x y) :
    (TopCat.toSSet.obj X).δ (1 : Fin 2) (pathSimplex X p) = constantSimplex X 0 x := by
  rw [zeroSimplex_eq_constant X ((TopCat.toSSet.obj X).δ (1 : Fin 2) (pathSimplex X p)), vertex_face]
  congr 1
  change X.toSSetObjEquiv (op ⦋1⦌) ((X.toSSetObjEquiv (op ⦋1⦌)).symm _) (stdSimplex.vertex 0) = x
  rw [Equiv.apply_symm_apply]
  change p (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = x
  rw [stdSimplexHomeomorphUnitInterval_zero, Path.source]

private theorem faces_joined (X : TopCat.{u}) (s : Simplex X 1) :
    Joined (vertex X ((TopCat.toSSet.obj X).δ (0 : Fin 2) s) 0)
      (vertex X ((TopCat.toSSet.obj X).δ (1 : Fin 2) s) 0) := by
  rw [vertex_face, vertex_face]
  change Joined (X.toSSetObjEquiv (op ⦋1⦌) s (stdSimplex.vertex 1))
    (X.toSSetObjEquiv (op ⦋1⦌) s (stdSimplex.vertex 0))
  exact ⟨(PathConnectedSpace.joined (stdSimplex.vertex 1) (stdSimplex.vertex 0)).somePath.map
    (X.toSSetObjEquiv (op ⦋1⦌) s).continuous⟩

private abbrev singularSimplicialModule (X : TopCat.{u}) : SimplicialObject (ModuleCat.{u} ℤ) :=
  TopCat.toSSet.obj X ⋙ sigmaConst.obj integerCoefficients

/-- The inclusion of the coefficient module corresponding to one singular simplex. -/
def simplexGenerator (X : TopCat.{u}) (n : ℕ) (s : Simplex X n) :
    integerCoefficients ⟶ (chains X).X n :=
  Sigma.ι (fun _ : Simplex X n => integerCoefficients) s

private theorem simplexGenerator_face (X : TopCat.{u}) (n : ℕ) (s : Simplex X (n + 1))
    (i : Fin (n + 2)) : simplexGenerator X (n + 1) s ≫ (singularSimplicialModule X).δ i =
      simplexGenerator X n ((TopCat.toSSet.obj X).δ i s) := by
  change Sigma.ι (fun _ : Simplex X (n + 1) => integerCoefficients) s ≫
    (sigmaConst.obj integerCoefficients).map ((TopCat.toSSet.obj X).δ i) = _
  rw [sigmaConst_obj_map]
  have h := Sigma.ι_comp_map' (f := fun _ : Simplex X (n + 1) => integerCoefficients)
    (g := fun _ : Simplex X n => integerCoefficients) ((TopCat.toSSet.obj X).δ i)
    (fun _ => 𝟙 integerCoefficients) s
  rw [Category.id_comp] at h
  exact h

private theorem simplexGenerator_boundary (X : TopCat.{u}) (s : Simplex X 1) :
    simplexGenerator X 1 s ≫ (chains X).d 1 0 =
      simplexGenerator X 0 ((TopCat.toSSet.obj X).δ (0 : Fin 2) s) -
        simplexGenerator X 0 ((TopCat.toSSet.obj X).δ (1 : Fin 2) s) := by
  change simplexGenerator X 1 s ≫ (AlternatingFaceMapComplex.obj (singularSimplicialModule X)).d 1 0 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  refine (Preadditive.comp_sum Finset.univ (simplexGenerator X 1 s)
    (fun i : Fin 2 => (-1 : ℤ) ^ (i : ℕ) • (singularSimplicialModule X).δ i)).trans ?_
  calc
    _ = ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • simplexGenerator X 0 ((TopCat.toSSet.obj X).δ i s) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Preadditive.comp_zsmul (simplexGenerator X 1 s) ((singularSimplicialModule X).δ i) _).trans
        (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (simplexGenerator_face X 0 s i))
    _ = _ := by norm_num [Fin.sum_univ_two, sub_eq_add_neg]

/-- In the integer singular complex, the boundary of an oriented path is its finish minus its start. -/
theorem pathBoundary (X : TopCat.{u}) {x y : X} (p : Path x y) :
    simplexGenerator X 1 (pathSimplex X p) ≫ (chains X).d 1 0 =
      constantGenerator X 0 y - constantGenerator X 0 x := by
  rw [simplexGenerator_boundary, pathSimplex_face_zero, pathSimplex_face_one]
  rfl

/-- The label of a point in the quotient by path connectedness. -/
abbrev component (X : TopCat.{u}) (x : X) : ZerothHomotopy X := Quotient.mk (pathSetoid X) x

private abbrev componentModule (X : TopCat.{u}) : ModuleCat.{u} ℤ :=
  ∐ fun _ : ZerothHomotopy X => integerCoefficients

private def componentsOfChains (X : TopCat.{u}) : (chains X).X 0 ⟶ componentModule X :=
  Sigma.desc fun s : Simplex X 0 => Sigma.ι (fun _ : ZerothHomotopy X => integerCoefficients)
    (component X (vertex X s 0))

private theorem generator_componentsOfChains (X : TopCat.{u}) (s : Simplex X 0) :
    simplexGenerator X 0 s ≫ componentsOfChains X =
      Sigma.ι (fun _ : ZerothHomotopy X => integerCoefficients) (component X (vertex X s 0)) :=
  Sigma.ι_desc _ _

private theorem boundary_componentsOfChains (X : TopCat.{u}) :
    (chains X).d 1 0 ≫ componentsOfChains X = 0 := by
  apply Sigma.hom_ext
  intro s
  change simplexGenerator X 1 s ≫ ((chains X).d 1 0 ≫ componentsOfChains X) = simplexGenerator X 1 s ≫ 0
  rw [← Category.assoc, simplexGenerator_boundary, Preadditive.sub_comp,
    generator_componentsOfChains, generator_componentsOfChains, comp_zero]
  rw [show component X (vertex X ((TopCat.toSSet.obj X).δ (0 : Fin 2) s) 0) =
      component X (vertex X ((TopCat.toSSet.obj X).δ (1 : Fin 2) s) 0)
    from Quotient.sound (faces_joined X s), sub_self]

private def componentsOfOpcycles (X : TopCat.{u}) : (chains X).opcycles 0 ⟶ componentModule X :=
  (chains X).descOpcycles (componentsOfChains X) 1 (ChainComplex.prev ℕ 0) (boundary_componentsOfChains X)

private theorem p_componentsOfOpcycles (X : TopCat.{u}) :
    (chains X).pOpcycles 0 ≫ componentsOfOpcycles X = componentsOfChains X :=
  (chains X).p_descOpcycles _ _ _ _

private def pointOpcycles (X : TopCat.{u}) (x : X) : integerCoefficients ⟶ (chains X).opcycles 0 :=
  constantGenerator X 0 x ≫ (chains X).pOpcycles 0

private theorem pointOpcycles_of_joined (X : TopCat.{u}) {x y : X} (h : Joined x y) :
    pointOpcycles X x = pointOpcycles X y := by
  rcases h with ⟨p⟩
  have hzero : (constantGenerator X 0 y - constantGenerator X 0 x) ≫ (chains X).pOpcycles 0 = 0 := by
    rw [← pathBoundary X p, Category.assoc, (chains X).d_pOpcycles, comp_zero]
  rw [Preadditive.sub_comp] at hzero
  exact (sub_eq_zero.mp hzero).symm

private def opcyclesOfComponents (X : TopCat.{u}) : componentModule X ⟶ (chains X).opcycles 0 :=
  Sigma.desc (Quotient.lift (pointOpcycles X) (fun _ _ h => pointOpcycles_of_joined X h))

private theorem component_ι_opcycles (X : TopCat.{u}) (x : X) :
    Sigma.ι (fun _ : ZerothHomotopy X => integerCoefficients) (component X x) ≫ opcyclesOfComponents X =
      pointOpcycles X x := Sigma.ι_desc _ _

private theorem pointOpcycles_components (X : TopCat.{u}) (x : X) :
    pointOpcycles X x ≫ componentsOfOpcycles X =
      Sigma.ι (fun _ : ZerothHomotopy X => integerCoefficients) (component X x) := by
  change (simplexGenerator X 0 (constantSimplex X 0 x) ≫ (chains X).pOpcycles 0) ≫ componentsOfOpcycles X = _
  rw [Category.assoc, p_componentsOfOpcycles, generator_componentsOfChains, vertex_constant]

private def opcycleComponentIso (X : TopCat.{u}) : (chains X).opcycles 0 ≅ componentModule X where
  hom := componentsOfOpcycles X
  inv := opcyclesOfComponents X
  hom_inv_id := by
    apply (cancel_epi ((chains X).pOpcycles 0)).mp
    rw [← Category.assoc, p_componentsOfOpcycles, Category.comp_id]
    apply Sigma.hom_ext
    intro s
    change simplexGenerator X 0 s ≫ (componentsOfChains X ≫ opcyclesOfComponents X) =
      simplexGenerator X 0 s ≫ (chains X).pOpcycles 0
    rw [← Category.assoc, generator_componentsOfChains, component_ι_opcycles]
    change simplexGenerator X 0 (constantSimplex X 0 (vertex X s 0)) ≫ _ = _
    exact congrArg (fun t => simplexGenerator X 0 t ≫ (chains X).pOpcycles 0) (zeroSimplex_eq_constant X s).symm
  inv_hom_id := by
    apply Sigma.hom_ext
    intro c
    refine Quotient.inductionOn c fun x => ?_
    change Sigma.ι (fun _ : ZerothHomotopy X => integerCoefficients) (component X x) ≫
      (opcyclesOfComponents X ≫ componentsOfOpcycles X) = _
    rw [← Category.assoc, component_ι_opcycles, pointOpcycles_components, Category.comp_id]

/-- The zeroth singular homology is the coproduct of one integer module per path component. -/
def componentCoproductIso (X : TopCat.{u}) : (chains X).homology 0 ≅ componentModule X :=
  (chains X).isoHomologyι₀ ≪≫ opcycleComponentIso X

/-- The canonical coproduct description sends a point class to its component's summand. -/
theorem componentCoproductIso_point (X : TopCat.{u}) (x : X) :
    (constantGenerator X 0 x ≫ (chains X).pOpcycles 0 ≫ (chains X).isoHomologyι₀.inv) ≫
      (componentCoproductIso X).hom =
      Sigma.ι (fun _ : ZerothHomotopy X => integerCoefficients) (component X x) := by
  simp only [componentCoproductIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, opcycleComponentIso]
  exact pointOpcycles_components X x

private noncomputable def componentCoordinates (X : TopCat.{u}) :
    (⨁ _ : ZerothHomotopy X, ULift.{u} ℤ) ≃ₗ[ℤ] (ZerothHomotopy X →₀ ℤ) := by
  classical
  exact (finsuppLEquivDirectSum ℤ (ULift.{u} ℤ) (ZerothHomotopy X)).symm.trans
    (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)

/-- Math Workspace anchor: h-066b75ab3aa1773a. Integer singular `H₀` is the free abelian
group on the set of path components. -/
def zeroHomologyEquiv (X : TopCat.{u}) : (chains X).homology 0 ≃ₗ[ℤ] (ZerothHomotopy X →₀ ℤ) :=
  (componentCoproductIso X ≪≫ ModuleCat.coprodIsoDirectSum
    (fun _ : ZerothHomotopy X => integerCoefficients) ≪≫
    LinearEquiv.toModuleIso (componentCoordinates X)).toLinearEquiv

/-- Under the free abelian group description, a point class is the unit vector at its component. -/
theorem zeroHomologyEquiv_point (X : TopCat.{u}) (x : X) :
    zeroHomologyEquiv X
      ((constantGenerator X 0 x ≫ (chains X).pOpcycles 0 ≫ (chains X).isoHomologyι₀.inv) ⟨1⟩) =
        Finsupp.single (component X x) (1 : ℤ) := by
  let family : ZerothHomotopy X → ModuleCat.{u} ℤ := fun _ => integerCoefficients
  let toSum := ModuleCat.coprodIsoDirectSum family
  have h := (componentCoproductIso_point X x)
  have hpoint := congrArg (fun f : integerCoefficients ⟶ componentModule X => f ⟨1⟩) h
  change componentCoordinates X (toSum.hom ((componentCoproductIso X).hom
    ((constantGenerator X 0 x ≫ (chains X).pOpcycles 0 ≫ (chains X).isoHomologyι₀.inv) ⟨1⟩))) = _
  rw [show (componentCoproductIso X).hom
      ((constantGenerator X 0 x ≫ (chains X).pOpcycles 0 ≫ (chains X).isoHomologyι₀.inv) ⟨1⟩) =
    Sigma.ι family (component X x) ⟨1⟩ from hpoint]
  have hs := congrArg (fun f : integerCoefficients ⟶ _ => f ⟨1⟩)
    (ModuleCat.ι_coprodIsoDirectSum_hom family (component X x))
  change toSum.hom (Sigma.ι family (component X x) ⟨1⟩) =
    DirectSum.lof ℤ (ZerothHomotopy X) (fun _ => ULift.{u} ℤ) (component X x) ⟨1⟩ at hs
  rw [hs]
  change Finsupp.mapRange.linearEquiv ULift.moduleEquiv
    ((finsuppLEquivDirectSum ℤ (ULift.{u} ℤ) (ZerothHomotopy X)).symm
      (DirectSum.lof ℤ (ZerothHomotopy X) (fun _ => ULift.{u} ℤ) (component X x) ⟨1⟩)) = _
  rw [finsuppLEquivDirectSum_symm_lof]
  simp

end

end MathLibrary.AlgebraicTopology.SingularZeroHomology
