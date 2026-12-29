import MathLibrary.DifferentialGeometry.OneFormPullback
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

namespace MathLibrary.DifferentialGeometry.CoordinateConnection
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback

noncomputable section
variable {n : ℕ}
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {U : Opens (Euclidean n)} [Nonempty ↥U]

/-- The genuine inherited coordinate chart of an arbitrary nonempty open
subset of Euclidean space. -/
def coordinates (U : Opens (Euclidean n)) [Nonempty ↥U] :
    OpenPartialHomeomorph U (Euclidean n) :=
  chartAt (Euclidean n) (Classical.choice (inferInstance : Nonempty ↥U))

theorem coordinates_mem : coordinates U ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U :=
  chart_mem_maximalAtlas _

omit [Nonempty ↥U] in
theorem local_coordinates_source (p q : U) : q ∈ (chartAt (Euclidean n) p).source := by
  change q ∈ ((OpenPartialHomeomorph.refl (Euclidean n)).subtypeRestr ⟨p⟩).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  simp

theorem coordinates_source (p : U) : p ∈ (coordinates U).source :=
  local_coordinates_source _ _

@[simp] theorem coordinates_apply (p : U) : coordinates U p = (p : Euclidean n) := rfl

theorem coordinates_target : (coordinates U).target = (U : Set (Euclidean n)) := by
  change ((OpenPartialHomeomorph.refl (Euclidean n)).subtypeRestr _).target = _
  rw [OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_target]
  change univ ∩ _ = _
  simp [Opens.openPartialHomeomorphSubtypeCoe_target]

/-- All genuinely smooth scalar functions on the open domain. -/
abbrev Scalar (U : Opens (Euclidean n)) :=
  C^∞⟮𝓘(ℝ,Euclidean n), U; 𝓘(ℝ,ℝ), ℝ⟯

/-- The complete coordinate representation of smooth fields. -/
abbrev Field (U : Opens (Euclidean n)) := Fin n → Scalar U

/-- Actual coordinate tangent basis in the curve-quotient tangent space. -/
def tangentBasis (p : U) : Basis (Fin n) ℝ (Tangent (Euclidean n) p) :=
  coordBasis coordinates_mem (coordinates_source p)

/-- Realization as a true section of curve-class tangent spaces. -/
def realize (X : Field U) (p : U) : Tangent (Euclidean n) p :=
  ∑ i, X i p • tangentBasis p i

/-- The actual smooth sections are exactly those with all coordinates smooth. -/
def SmoothSection (U : Opens (Euclidean n)) [Nonempty ↥U] :=
  {X : ∀ p : U, Tangent (Euclidean n) p //
    ∀ i : Fin n, ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,ℝ)) ∞
      (fun p : U => (tangentBasis p).repr (X p) i)}

@[simp] theorem realize_coordinate (X : Field U) (p : U) (i : Fin n) :
    (tangentBasis p).repr (realize X p) i = X i p := by
  simp [realize, Finsupp.finset_sum_apply, smul_eq_mul,
    Basis.repr_self, Finsupp.single_apply]

/-- Math Workspace anchor: h-1953f41a565b1f91
There is a bijection with all actual smooth curve-quotient tangent sections. -/
def fieldEquiv : Field U ≃ SmoothSection U where
  toFun X := ⟨realize X, fun i => by
    simpa only [realize_coordinate] using (X i).contMDiff⟩
  invFun X i := ⟨fun p => (tangentBasis p).repr (X.1 p) i, X.2 i⟩
  left_inv X := by
    funext i
    apply ContMDiffMap.ext
    intro p
    exact realize_coordinate X p i
  right_inv X := by
    apply Subtype.ext
    funext p
    exact (tangentBasis p).sum_repr (X.1 p)

def unit (i : Fin n) : Field U := fun k => if k = i then 1 else 0

omit [Nonempty ↥U] in
@[simp] theorem unit_apply (i k : Fin n) :
    (unit (U := U) i) k = if k = i then 1 else 0 := rfl

theorem unit_realization (i : Fin n) (p : U) :
    realize (unit i) p = tangentBasis p i := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [realize_coordinate, Basis.repr_self]
  by_cases h : i = k <;> simp [unit,h,eq_comm]

theorem realize_add (X Y : Field U) (p : U) :
    realize (X+Y) p = realize X p + realize Y p := by
  simp [realize,Pi.add_apply,ContMDiffMap.coe_add,add_smul,Finset.sum_add_distrib]

theorem realize_smul (r : ℝ) (X : Field U) (p : U) :
    realize (r • X) p = r • realize X p := by
  simp [realize,Pi.smul_apply,ContMDiffMap.coe_smul,Finset.smul_sum,smul_smul]

def scale (f : Scalar U) (X : Field U) : Field U := fun i => f * X i

omit [Nonempty ↥U] in
@[simp] theorem scale_apply (f : Scalar U) (X : Field U) (i : Fin n) :
    scale f X i = f * X i := rfl

theorem scale_realization (f : Scalar U) (X : Field U) (p : U) :
    realize (scale f X) p = f p • realize X p := by
  simp [realize,scale,ContMDiffMap.coe_mul,Finset.smul_sum,smul_smul]

omit [Nonempty ↥U] in
theorem field_expand (X : Field U) : X = ∑ i, scale (X i) (unit i) := by
  funext k
  simp [Finset.sum_apply,unit,mul_ite]

/-- Chart representation of a smooth scalar; its unrestricted values outside the
target do not enter any derivative within the open domain. -/
def chartFunction (f : Scalar U) : Euclidean n → ℝ := f ∘ (coordinates U).symm

theorem chartFunction_smooth (f : Scalar U) :
    ContDiffOn ℝ ∞ (chartFunction f) (U : Set (Euclidean n)) := by
  rw [← coordinates_target]
  exact contMDiffOn_iff_contDiffOn.mp
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas coordinates_mem))

theorem chartFunction_diff (f : Scalar U) (p : U) :
    DifferentiableAt ℝ (chartFunction f) (p : Euclidean n) :=
  ((chartFunction_smooth f).contDiffAt (U.isOpen.mem_nhds p.property)).differentiableAt
    (by simp)

/-- The actual partial derivative of a genuinely smooth function. -/
def partialD (i : Fin n) (f : Scalar U) : Scalar U :=
  ⟨fun p => fderiv ℝ (chartFunction f) (p : Euclidean n) (EuclideanSpace.basisFun (Fin n) ℝ i),
   by
    rw [← contMDiffOn_univ]
    have h := ((chartFunction_smooth f).fderiv_of_isOpen U.isOpen
      (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Euclidean n => EuclideanSpace.basisFun (Fin n) ℝ i) U)
    exact h.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn (fun p _ => p.property)⟩

/-- Math Workspace anchor: h-1953f41a565b1f91
The derivative really is the preceding true differential evaluated on the
actual coordinate tangent basis. -/
theorem partial_actual (i : Fin n) (f : Scalar U) (p : U) :
    partialD i f p = dFunction f f.contMDiff p (tangentBasis p i) := by
  change _ = localDf f (f.contMDiff p) _
  rw [localDf_coordinate (he := coordinates_mem) (hp := coordinates_source p),
    tangentBasis,coordBasis_component,coordinates_apply]
  rfl

theorem partial_add (i : Fin n) (f g : Scalar U) :
    partialD i (f+g) = partialD i f + partialD i g := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (chartFunction f + chartFunction g) (p : Euclidean n) _ = _
  rw [fderiv_add (chartFunction_diff f p) (chartFunction_diff g p)]
  rfl

theorem partial_smul (i : Fin n) (r : ℝ) (f : Scalar U) :
    partialD i (r • f) = r • partialD i f := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (r • chartFunction f) (p : Euclidean n) _ = _
  rw [fderiv_const_smul (chartFunction_diff f p)]
  rfl

theorem partial_mul (i : Fin n) (f g : Scalar U) :
    partialD i (f*g) = partialD i f * g + f * partialD i g := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (chartFunction f * chartFunction g) (p : Euclidean n) _ = _
  rw [fderiv_mul (chartFunction_diff f p) (chartFunction_diff g p)]
  have hp : (coordinates U).symm (p : Euclidean n) = p := by
    simpa only [coordinates_apply] using (coordinates U).left_inv (coordinates_source p)
  simp [chartFunction,hp,partialD, mul_comm]
  ring

@[simp] theorem partial_zero (i : Fin n) : partialD i (0 : Scalar U) = 0 := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (fun _ : Euclidean n => (0:ℝ)) (p : Euclidean n) _ = _
  simp

@[simp] theorem partial_one (i : Fin n) : partialD i (1 : Scalar U) = 0 := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (fun _ : Euclidean n => (1:ℝ)) (p : Euclidean n) _ = _
  simp

def direction (X : Field U) (f : Scalar U) : Scalar U :=
  ∑ i, X i * partialD i f

/-- Math Workspace anchor: h-1953f41a565b1f91
The directional derivative is the actual differential applied to the section. -/
theorem direction_actual (X : Field U) (f : Scalar U) (p : U) :
    direction X f p = dFunction f f.contMDiff p (realize X p) := by
  change (ContMDiffMap.evalRingHom p) (∑ i, X i * partialD i f) = _
  rw [map_sum]
  simp only [realize,map_sum,map_smul,smul_eq_mul,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  change X i p * partialD i f p = _
  rw [partial_actual]

theorem direction_add_left (X Y : Field U) (f : Scalar U) :
    direction (X+Y) f = direction X f + direction Y f := by
  simp [direction,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem direction_add_right (X : Field U) (f g : Scalar U) :
    direction X (f+g) = direction X f + direction X g := by
  simp [direction,partial_add,mul_add,Finset.sum_add_distrib]

theorem direction_scale (g : Scalar U) (X : Field U) (f : Scalar U) :
    direction (scale g X) f = g * direction X f := by
  simp [direction,scale,mul_assoc,Finset.mul_sum]

theorem direction_mul (X : Field U) (f g : Scalar U) :
    direction X (f*g) = direction X f * g + f * direction X g := by
  simp only [direction,partial_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

theorem direction_smul_left (r : ℝ) (X : Field U) (f : Scalar U) :
    direction (r • X) f = r • direction X f := by
  simp [direction,Algebra.smul_def,Finset.mul_sum,mul_assoc]

theorem direction_smul_right (r : ℝ) (X : Field U) (f : Scalar U) :
    direction X (r • f) = r • direction X f := by
  simp only [direction,partial_smul]
  simp [Algebra.smul_def,Finset.mul_sum,mul_left_comm]

@[simp] theorem direction_unit (i : Fin n) (f : Scalar U) :
    direction (unit i) f = partialD i f := by
  simp [direction,unit,ite_mul]

@[simp] theorem direction_unit_component (X : Field U) (i k : Fin n) :
    direction X (unit i k) = 0 := by
  by_cases h : k = i <;> simp [h,direction,unit]

/-- Math Workspace anchor: h-1953f41a565b1f91
Exactly the real-bilinear connections on smooth fields with the two scalar
multiplication laws in Definition 8.1. -/
structure Connection (U : Opens (Euclidean n)) [Nonempty ↥U] where
  nabla : Field U →ₗ[ℝ] Field U →ₗ[ℝ] Field U
  first_module : ∀ f X Y, nabla (scale f X) Y = scale f (nabla X Y)
  leibniz : ∀ f X Y, nabla X (scale f Y) = scale (direction X f) Y + scale f (nabla X Y)

abbrev Coefficients (U : Opens (Euclidean n)) := Fin n → Fin n → Fin n → Scalar U

def coefficients (c : Connection U) : Coefficients U :=
  fun k i j => c.nabla (unit i) (unit j) k

def connectionFormula (Γ : Coefficients U) (X Y : Field U) : Field U :=
  fun k => direction X (Y k) + ∑ i, ∑ j, X i * Y j * Γ k i j

private theorem formula_add_left (Γ : Coefficients U) (X Y Z : Field U) :
    connectionFormula Γ (X+Y) Z = connectionFormula Γ X Z + connectionFormula Γ Y Z := by
  funext k
  simp only [connectionFormula,Pi.add_apply,direction_add_left,add_mul,Finset.sum_add_distrib]
  ring

private theorem formula_add_right (Γ : Coefficients U) (X Y Z : Field U) :
    connectionFormula Γ X (Y+Z) = connectionFormula Γ X Y + connectionFormula Γ X Z := by
  funext k
  simp only [connectionFormula,Pi.add_apply,direction_add_right,mul_add,add_mul,Finset.sum_add_distrib]
  ring

private theorem formula_smul_left (Γ : Coefficients U) (r : ℝ) (X Y : Field U) :
    connectionFormula Γ (r • X) Y = r • connectionFormula Γ X Y := by
  funext k
  simp only [connectionFormula,Pi.smul_apply,direction_smul_left]
  simp only [Algebra.smul_def,Finset.mul_sum,mul_add]
  simp only [mul_assoc]

private theorem formula_smul_right (Γ : Coefficients U) (r : ℝ) (X Y : Field U) :
    connectionFormula Γ X (r • Y) = r • connectionFormula Γ X Y := by
  funext k
  simp only [connectionFormula,Pi.smul_apply,direction_smul_right]
  simp only [Algebra.smul_def,Finset.mul_sum,mul_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem formula_scale_left (Γ : Coefficients U) (f : Scalar U) (X Y : Field U) :
    connectionFormula Γ (scale f X) Y = scale f (connectionFormula Γ X Y) := by
  funext k
  simp only [connectionFormula,scale_apply,direction_scale,Finset.mul_sum,mul_add,mul_assoc]

private theorem formula_scale_right (Γ : Coefficients U) (f : Scalar U) (X Y : Field U) :
    connectionFormula Γ X (scale f Y) =
      scale (direction X f) Y + scale f (connectionFormula Γ X Y) := by
  funext k
  simp only [connectionFormula,scale_apply,Pi.add_apply,direction_mul,mul_add,
    Finset.mul_sum]
  rw [add_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Math Workspace anchor: h-22945379a4ba8e86
Arbitrary smooth coefficients produce a genuine real-bilinear connection,
with the two field-scaling rules proved rather than assumed. -/
def ofCoefficients (Γ : Coefficients U) : Connection U where
  nabla :=
    { toFun := fun X =>
        { toFun := connectionFormula Γ X
          map_add' := formula_add_right Γ X
          map_smul' := fun r => formula_smul_right Γ r X }
      map_add' := fun X Y => LinearMap.ext (formula_add_left Γ X Y)
      map_smul' := fun r X => LinearMap.ext (formula_smul_left Γ r X) }
  first_module := formula_scale_left Γ
  leibniz := formula_scale_right Γ

@[simp] theorem ofCoefficients_formula (Γ : Coefficients U) (X Y : Field U) :
    (ofCoefficients Γ).nabla X Y = connectionFormula Γ X Y := rfl

/-- Math Workspace anchor: h-22945379a4ba8e86
The constructed connection has exactly the prescribed smooth coefficients. -/
theorem ofCoefficients_coefficients (Γ : Coefficients U) :
    coefficients (ofCoefficients Γ) = Γ := by
  funext k i j
  simp only [coefficients,ofCoefficients_formula,connectionFormula,direction_unit_component,zero_add]
  simp [unit,ite_mul,mul_ite]

private theorem nabla_unit_expansion (c : Connection U) (X : Field U) (j : Fin n) :
    c.nabla X (unit j) = ∑ i, scale (X i) (c.nabla (unit i) (unit j)) := by
  conv_lhs => rw [field_expand X]
  rw [map_sum]
  simp [LinearMap.sum_apply,c.first_module]

/-- Math Workspace anchor: h-22945379a4ba8e86
The coefficient formula for every connection and every pair of smooth fields. -/
theorem nabla_formula (c : Connection U) (X Y : Field U) :
    c.nabla X Y = connectionFormula (coefficients c) X Y := by
  calc
    c.nabla X Y = ∑ j, c.nabla X (scale (Y j) (unit j)) := by
      conv_lhs => rw [field_expand Y]
      rw [map_sum]
    _ = connectionFormula (coefficients c) X Y := by
      funext k
      simp only [c.leibniz,nabla_unit_expansion c X,Pi.add_apply,Finset.sum_add_distrib,
        Finset.sum_apply,scale_apply,unit_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
        Finset.mem_univ,if_true,Finset.mul_sum,connectionFormula,coefficients]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Math Workspace anchor: h-22945379a4ba8e86
Equation (8.1) on actual tangent vectors in the coordinate basis. -/
theorem nabla_realization (c : Connection U) (X Y : Field U) (p : U) :
    realize (c.nabla X Y) p =
      ∑ k, (direction X (Y k) p +
        ∑ i, ∑ j, X i p * Y j p * coefficients c k i j p) • tangentBasis p k := by
  rw [nabla_formula]
  unfold realize
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change (ContMDiffMap.evalRingHom p) (direction X (Y k) + ∑ i, ∑ j,
    X i * Y j * coefficients c k i j) = _
  simp only [map_add,map_sum,map_mul]
  rfl

/-- Math Workspace anchor: h-22945379a4ba8e86
The smooth coefficients uniquely determine the whole connection, not merely
its values on constant fields. -/
theorem coefficients_injective : Function.Injective (coefficients (U := U)) := by
  intro c d h
  have hn : c.nabla = d.nabla := by
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro Y
    rw [nabla_formula c,nabla_formula d,h]
  cases c
  cases d
  cases hn
  rfl

/-- Math Workspace anchor: h-22945379a4ba8e86
Existence and uniqueness for every arbitrary group of smooth coefficients. -/
theorem existsUnique_connection (Γ : Coefficients U) :
    ∃! c : Connection U, coefficients c = Γ :=
  ⟨ofCoefficients Γ,ofCoefficients_coefficients Γ,
    fun _ hc => coefficients_injective (hc.trans (ofCoefficients_coefficients Γ).symm)⟩

end
end MathLibrary.DifferentialGeometry.CoordinateConnection
