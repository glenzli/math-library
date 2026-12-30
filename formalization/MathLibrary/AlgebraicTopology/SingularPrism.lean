import MathLibrary.AlgebraicTopology.SingularZeroHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvarianceTopCat

namespace MathLibrary.AlgebraicTopology.SingularPrism

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal Opposite Simplicial unitInterval
open _root_.AlgebraicTopology
open SingularConstantEdge (chains integerCoefficients)
open SingularZeroHomology (simplexGenerator)

universe u

noncomputable section

private abbrev Simplex (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

private abbrev GeometricSimplex (n : ℕ) := ↥(stdSimplex ℝ (Fin (n + 1)))

private def timeIndex {n : ℕ} (i : Fin (n + 1)) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objMk₁.{0} i.succ.castSucc)

/-- The `i`th prism simplex repeats the spatial vertex `i`, and switches from time zero
to time one between the two copies of that vertex. -/
def prismSimplex (n : ℕ) (i : Fin (n + 1)) : C(GeometricSimplex (n + 1), GeometricSimplex n × I) :=
  ⟨fun z => (stdSimplex.map (SimplexCategory.σ i) z,
      stdSimplexHomeomorphUnitInterval (stdSimplex.map (timeIndex i) z)),
    (stdSimplex.continuous_map (SimplexCategory.σ i)).prodMk
      (stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map (timeIndex i)))⟩

/-- On the vertices, the affine prism parameterization gives the prescribed ordered list. -/
theorem prismSimplex_vertex (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    prismSimplex n i (stdSimplex.vertex j) =
      (stdSimplex.vertex (i.predAbove j), if j ≤ i.castSucc then (0 : I) else 1) := by
  change (stdSimplex.map (SimplexCategory.σ i) (stdSimplex.vertex j),
    stdSimplexHomeomorphUnitInterval (stdSimplex.map (timeIndex i) (stdSimplex.vertex j))) = _
  simp only [stdSimplex.map_vertex]
  refine Prod.ext rfl ?_
  by_cases h : j ≤ i.castSucc
  · have hj : j.castSucc < i.succ.castSucc := by
      change (j : ℕ) < (i : ℕ) + 1
      change (j : ℕ) ≤ (i : ℕ) at h
      omega
    have htime : timeIndex i j = 0 := SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} _ _ hj
    rw [htime, if_pos h]
    exact stdSimplexHomeomorphUnitInterval_zero
  · have hj : i.succ.castSucc ≤ j.castSucc := by
      change (i : ℕ) + 1 ≤ (j : ℕ)
      change ¬ (j : ℕ) ≤ (i : ℕ) at h
      omega
    have htime : timeIndex i j = 1 := SSet.stdSimplex.objMk₁_of_le_castSucc.{0} _ _ hj
    rw [htime, if_neg h]
    exact stdSimplexHomeomorphUnitInterval_one

private theorem toSSetObjI_eval (m : ℕ) (a : ⦋m⦌ ⟶ ⦋1⦌) (z : GeometricSimplex m) :
    TopCat.I.{u}.toSSetObjEquiv (op ⦋m⦌)
      (SSet.stdSimplex.toSSetObjI.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm a)) z =
        TopCat.stdSimplexHomeomorphI (stdSimplex.map a z) := by
  have he : SSet.stdSimplex.toSSetObjI.{u}.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm a) =
      ULift.up (SSet.toTopSimplex.inv.app ⦋m⦌ ≫ SSet.toTop.map (SSet.stdSimplex.map a) ≫
        SSet.stdSimplex.toTopObjIsoI.hom) := by
    exact CategoryTheory.Presheaf.uliftYonedaAdjunction_homEquiv_app
      (CategoryTheory.uliftYoneda.{u}.leftKanExtension SimplexCategory.toTop.{u})
      (CategoryTheory.uliftYoneda.{u}.leftKanExtensionUnit SimplexCategory.toTop.{u})
      SSet.stdSimplex.toTopObjIsoI.hom (SSet.stdSimplex.objEquiv.symm a)
  rw [he]
  change TopCat.stdSimplexHomeomorphI (⦋1⦌.toTopHomeo
    (SSet.toTop.map (SSet.stdSimplex.map a) (⦋m⦌.toTopHomeo.symm z))) = _
  rw [← SimplexCategory.toTopHomeo_symm_naturality_apply, Homeomorph.apply_symm_apply]
  rfl

private theorem toSSet_product_eval (X Y : TopCat.{u}) (m : ℕ) (s : Simplex X m) (t : Simplex Y m)
    (z : GeometricSimplex m) :
    (X ⊗ Y).toSSetObjEquiv (op ⦋m⦌) ((μ TopCat.toSSet X Y).app (op ⦋m⦌) (s, t)) z =
      (X.toSSetObjEquiv (op ⦋m⦌) s z, Y.toSSetObjEquiv (op ⦋m⦌) t z) := by
  apply Prod.ext
  · have h := congrArg (fun k : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj X =>
       X.toSSetObjEquiv (op ⦋m⦌) (k.app (op ⦋m⦌) (s, t)) z)
      (Functor.Monoidal.μ_fst TopCat.toSSet X Y)
    exact h
  · have h := congrArg (fun k : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj Y =>
       Y.toSSetObjEquiv (op ⦋m⦌) (k.app (op ⦋m⦌) (s, t)) z)
      (Functor.Monoidal.μ_snd TopCat.toSSet X Y)
    exact h

private abbrev combinatorialHomotopy {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :=
  H.toSSet.toSimplicialObjectHomotopy

/-- Mathlib's combinatorial homotopy evaluates on precisely the geometric prism simplex. -/
theorem prismSummand_eval {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (n : ℕ) (i : Fin (n + 1)) (s : Simplex X n) (z : GeometricSimplex (n + 1)) :
    Y.toSSetObjEquiv (op ⦋n + 1⦌) ((combinatorialHomotopy H).h i s) z =
      H ((prismSimplex n i z).2, X.toSSetObjEquiv (op ⦋n⦌) s (prismSimplex n i z).1) := by
  let lower := (TopCat.toSSet.obj X).σ i s
  let interval := SSet.stdSimplex.toSSetObjI.app (op ⦋n + 1⦌) (SSet.stdSimplex.objMk₁ i.succ.castSucc)
  change H.h ((X ⊗ TopCat.I).toSSetObjEquiv (op ⦋n + 1⦌)
    ((μ TopCat.toSSet X TopCat.I).app (op ⦋n + 1⦌) (lower, interval)) z) = _
  rw [toSSet_product_eval]
  have hi := toSSetObjI_eval.{u} (n + 1) (timeIndex i) z
  change TopCat.I.{u}.toSSetObjEquiv (op ⦋n + 1⦌) interval z = _ at hi
  rw [hi]
  rfl

/-- The singular simplex obtained by applying the homotopy to one prism term. -/
def prismSummand {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (n : ℕ) (i : Fin (n + 1)) (s : Simplex X n) : Simplex Y (n + 1) :=
  (Y.toSSetObjEquiv (op ⦋n + 1⦌)).symm
    ⟨fun z => H ((prismSimplex n i z).2, X.toSSetObjEquiv (op ⦋n⦌) s (prismSimplex n i z).1),
      H.continuous.comp ((prismSimplex n i).continuous.snd.prodMk
        ((X.toSSetObjEquiv (op ⦋n⦌) s).continuous.comp (prismSimplex n i).continuous.fst))⟩

private theorem prismSummand_eq {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (n : ℕ) (i : Fin (n + 1)) (s : Simplex X n) :
    (combinatorialHomotopy H).h i s = prismSummand H n i s := by
  apply (Y.toSSetObjEquiv (op ⦋n + 1⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [prismSummand_eval]
  unfold prismSummand
  rw [Equiv.apply_symm_apply]
  rfl

/-- The prism operator with sign chosen so that `∂P + P∂ = g♯ - f♯`. -/
def prismOperator {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) (n : ℕ) :
    (chains X).X n ⟶ (chains Y).X (n + 1) :=
  -(H.singularChainComplexFunctorObjMap (C := ModuleCat.{u} ℤ) integerCoefficients).hom n (n + 1)

private abbrev freeHomotopy {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :=
  (combinatorialHomotopy H).whiskerRight (sigmaConst.obj integerCoefficients)

private theorem generator_freeHomotopy {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (n : ℕ) (i : Fin (n + 1)) (s : Simplex X n) :
    simplexGenerator X n s ≫ (freeHomotopy H).h i = simplexGenerator Y (n + 1) (prismSummand H n i s) := by
  change Sigma.ι (fun _ : Simplex X n => integerCoefficients) s ≫
    (sigmaConst.obj integerCoefficients).map ((combinatorialHomotopy H).h i) = _
  rw [sigmaConst_obj_map]
  have h := Sigma.ι_comp_map' (f := fun _ : Simplex X n => integerCoefficients)
    (g := fun _ : Simplex Y (n + 1) => integerCoefficients) ((combinatorialHomotopy H).h i)
    (fun _ => 𝟙 integerCoefficients) s
  rw [Category.id_comp, prismSummand_eq H n i s] at h
  exact h

/-- On each singular simplex, the prism operator is the alternating sum of the prism terms. -/
theorem prismOperator_on_simplex {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (n : ℕ) (s : Simplex X n) :
    simplexGenerator X n s ≫ prismOperator H n =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • simplexGenerator Y (n + 1) (prismSummand H n i s) := by
  change simplexGenerator X n s ≫
    (-CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom (freeHomotopy H) n (n + 1)) = _
  rw [CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, neg_neg]
  refine (Preadditive.comp_sum Finset.univ (simplexGenerator X n s)
    (fun i : Fin (n + 1) => (-1 : ℤ) ^ (i : ℕ) • (freeHomotopy H).h i)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact (Preadditive.comp_zsmul (simplexGenerator X n s) ((freeHomotopy H).h i) _).trans
    (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (generator_freeHomotopy H n i s))

private abbrev integerChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficients

/-- In degree zero the prism boundary is the difference of the two endpoint maps. -/
theorem prismIdentity_zero {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    prismOperator H 0 ≫ (chains Y).d 1 0 = (integerChains.map g).f 0 - (integerChains.map f).f 0 := by
  let h := (H.singularChainComplexFunctorObjMap (C := ModuleCat.{u} ℤ) integerCoefficients).symm
  have hc := h.comm 0
  rw [dNext_eq_zero h.hom 0 (by simp), prevD_eq h.hom (j' := 1) (w := rfl), zero_add] at hc
  exact eq_sub_iff_add_eq.mpr hc.symm

/-- Math Workspace anchor: h-68301f728710e501. The prism identity in positive degrees,
in the textbook's sign convention. -/
theorem prismIdentity_succ {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) (n : ℕ) :
    prismOperator H (n + 1) ≫ (chains Y).d (n + 2) (n + 1) +
      (chains X).d (n + 1) n ≫ prismOperator H n =
        (integerChains.map g).f (n + 1) - (integerChains.map f).f (n + 1) := by
  let h := (H.singularChainComplexFunctorObjMap (C := ModuleCat.{u} ℤ) integerCoefficients).symm
  have hc := h.comm (n + 1)
  rw [dNext_eq h.hom (i' := n) (w := rfl), prevD_eq h.hom (j' := n + 2) (w := rfl)] at hc
  apply eq_sub_iff_add_eq.mpr
  change (prismOperator H (n + 1) ≫ (chains Y).d (n + 2) (n + 1) +
      (chains X).d (n + 1) n ≫ prismOperator H n) + (integerChains.map f).f (n + 1) = _
  rw [add_comm (prismOperator H (n + 1) ≫ (chains Y).d (n + 2) (n + 1))]
  exact hc.symm

end

end MathLibrary.AlgebraicTopology.SingularPrism
