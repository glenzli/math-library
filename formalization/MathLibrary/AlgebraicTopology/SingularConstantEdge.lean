import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.Basic

namespace MathLibrary.AlgebraicTopology.SingularConstantEdge

open CategoryTheory CategoryTheory.Limits Simplicial
open _root_.AlgebraicTopology

universe u

noncomputable section

/-- The coefficient module `ℤ`, lifted to the universe of the space. -/
abbrev integerCoefficients : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

/-- The integer singular chain complex of `X` from Mathlib. -/
abbrev chains (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficients).obj X

/-- The singular simplex given by the constant continuous map with value `x`. -/
def constantSimplex (X : TopCat.{u}) (n : ℕ) (x : X) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  ULift.up (TopCat.ofHom (ContinuousMap.const _ x))

private theorem constantSimplex_face (X : TopCat.{u}) (n : ℕ) (x : X) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (constantSimplex X (n + 1) x) = constantSimplex X n x := rfl

private abbrev singularSimplicialModule (X : TopCat.{u}) : SimplicialObject (ModuleCat.{u} ℤ) :=
  TopCat.toSSet.obj X ⋙ sigmaConst.obj integerCoefficients

/-- Inclusion of the coefficient summand indexed by the constant simplex at `x`. -/
def constantGenerator (X : TopCat.{u}) (n : ℕ) (x : X) :
    integerCoefficients ⟶ (chains X).X n :=
  Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => integerCoefficients) (constantSimplex X n x)

private theorem constantGenerator_face (X : TopCat.{u}) (n : ℕ) (x : X) (i : Fin (n + 2)) :
    constantGenerator X (n + 1) x ≫ (singularSimplicialModule X).δ i = constantGenerator X n x := by
  change Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋n + 1⦌ => integerCoefficients)
      (constantSimplex X (n + 1) x) ≫
    (sigmaConst.obj integerCoefficients).map ((TopCat.toSSet.obj X).δ i) = _
  rw [sigmaConst_obj_map]
  have h := Sigma.ι_comp_map'
    (f := fun _ : (TopCat.toSSet.obj X) _⦋n + 1⦌ => integerCoefficients)
    (g := fun _ : (TopCat.toSSet.obj X) _⦋n⦌ => integerCoefficients)
    ((TopCat.toSSet.obj X).δ i) (fun _ => 𝟙 integerCoefficients) (constantSimplex X (n + 1) x)
  rw [Category.id_comp, constantSimplex_face] at h
  exact h

private theorem constantGenerator_boundary (X : TopCat.{u}) (x : X) :
    constantGenerator X 2 x ≫ (chains X).d 2 1 = constantGenerator X 1 x := by
  change constantGenerator X 2 x ≫ (AlternatingFaceMapComplex.obj (singularSimplicialModule X)).d 2 1 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  refine (Preadditive.comp_sum Finset.univ (constantGenerator X 2 x)
    (fun i : Fin 3 => (-1 : ℤ) ^ (i : ℕ) • (singularSimplicialModule X).δ i)).trans ?_
  calc
    _ = ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • constantGenerator X 1 x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Preadditive.comp_zsmul (constantGenerator X 2 x) ((singularSimplicialModule X).δ i) _).trans
        (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (constantGenerator_face X 1 x i))
    _ = _ := by norm_num [Fin.sum_univ_three]

/-- The integer chain with coefficient one on the constant simplex at `x`. -/
def constantChain (X : TopCat.{u}) (n : ℕ) (x : X) : (chains X).X n :=
  constantGenerator X n x ⟨1⟩

/-- Math Workspace anchor: h-7eee59f895b3714d. The boundary of the constant singular
triangle is its constant edge. -/
theorem constantTriangle_boundary (X : TopCat.{u}) (x : X) :
    (chains X).d 2 1 (constantChain X 2 x) = constantChain X 1 x := by
  have h := congrArg (fun f : integerCoefficients ⟶ (chains X).X 1 => f ⟨1⟩)
    (constantGenerator_boundary X x)
  simpa only [ModuleCat.comp_apply, constantChain] using h

private theorem constantGenerator_cycle (X : TopCat.{u}) (x : X) :
    constantGenerator X 1 x ≫ (chains X).d 1 0 = 0 := by
  rw [← constantGenerator_boundary X x, Category.assoc, (chains X).d_comp_d, comp_zero]

/-- The constant edge is a cycle in degree one. -/
theorem constantEdge_cycle (X : TopCat.{u}) (x : X) :
    (chains X).d 1 0 (constantChain X 1 x) = 0 := by
  have h := congrArg (fun f : integerCoefficients ⟶ (chains X).X 0 => f ⟨1⟩)
    (constantGenerator_cycle X x)
  simpa only [ModuleCat.comp_apply, constantChain, ModuleCat.hom_zero, LinearMap.zero_apply] using h

/-- The class of the constant edge in integer singular homology in degree one. -/
def constantEdgeClass (X : TopCat.{u}) (x : X) : (chains X).homology 1 :=
  ((chains X).liftCycles (constantGenerator X 1 x) 0 (ChainComplex.next_nat_succ 0)
    (constantGenerator_cycle X x) ≫ (chains X).homologyπ 1) ⟨1⟩

/-- The constant path represents zero in integer singular `H₁`, since it is a boundary. -/
theorem constantEdgeClass_eq_zero (X : TopCat.{u}) (x : X) : constantEdgeClass X x = 0 := by
  have h := (chains X).liftCycles_homologyπ_eq_zero_of_boundary (constantGenerator X 1 x) 0
    (ChainComplex.next_nat_succ 0) (constantGenerator X 2 x) (constantGenerator_boundary X x).symm
  exact congrArg (fun f : integerCoefficients ⟶ (chains X).homology 1 => f ⟨1⟩) h

end

end MathLibrary.AlgebraicTopology.SingularConstantEdge
