import MathLibrary.DifferentialGeometry.CoordinateConnection
import MathLibrary.DifferentialGeometry.RiemannianMetrics
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace MathLibrary.DifferentialGeometry.ConnectionConstraints
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.RiemannianMetrics

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

private theorem chart_partial_eq (i : Fin n) (f : Scalar U) (p : U) :
    chartFunction (partialD i f) =ᶠ[𝓝 (p : Euclidean n)]
      (fun x => fderiv ℝ (chartFunction f) x (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  filter_upwards [U.isOpen.mem_nhds p.property] with x hx
  have hx' : x ∈ (coordinates U).target := by rwa [coordinates_target]
  change fderiv ℝ (chartFunction f) (↑((coordinates U).symm x) : Euclidean n) _ = _
  rw [← coordinates_apply ((coordinates U).symm x), (coordinates U).right_inv hx']

/-- Genuine equality of the two mixed partials on the open coordinate domain. -/
theorem second_partial (i j : Fin n) (f : Scalar U) (p : U) :
    partialD i (partialD j f) p =
      fderiv ℝ (fderiv ℝ (chartFunction f)) (p : Euclidean n)
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  change fderiv ℝ (chartFunction (partialD j f)) (p : Euclidean n) _ = _
  rw [(chart_partial_eq j f p).fderiv_eq]
  have H₁ : ContDiffOn ℝ ∞ (fderiv ℝ (chartFunction f)) (U : Set (Euclidean n)) :=
    (chartFunction_smooth f).fderiv_of_isOpen U.isOpen (by simp)
  have H : DifferentiableAt ℝ (fderiv ℝ (chartFunction f)) (p : Euclidean n) :=
    (H₁.contDiffAt (U.isOpen.mem_nhds p.property)).differentiableAt (by simp)
  rw [fderiv_clm_apply H (differentiableAt_const _)]
  simp

/-- Math Workspace anchor: h-f1b1dd3bc1a5574c
The real second derivatives commute by Mathlib's Schwarz theorem, without
postulating commutation for abstract derivations. -/
theorem partial_comm (i j : Fin n) (f : Scalar U) :
    partialD i (partialD j f) = partialD j (partialD i f) := by
  apply ContMDiffMap.ext
  intro p
  rw [second_partial,second_partial]
  have h := (chartFunction_smooth f).contDiffAt (U.isOpen.mem_nhds p.property)
  exact (h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq _ _

def partialLinear (i : Fin n) : Scalar U →ₗ[ℝ] Scalar U :=
  { toFun := partialD i, map_add' := partial_add i, map_smul' := partial_smul i }

theorem partial_sum {ι : Type*} (i : Fin n) (s : Finset ι) (f : ι → Scalar U) :
    partialD i (∑ j ∈ s, f j) = ∑ j ∈ s, partialD i (f j) :=
  map_sum (partialLinear i) f s

theorem direction_sub_left (X Y : CoordinateConnection.Field U) (f : Scalar U) :
    direction (X-Y) f = direction X f - direction Y f := by
  simp [direction,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

def directionLinear (X : CoordinateConnection.Field U) : Scalar U →ₗ[ℝ] Scalar U :=
  { toFun := direction X, map_add' := direction_add_right X, map_smul' := fun r => direction_smul_right r X }

theorem direction_sum {ι : Type*} (X : CoordinateConnection.Field U) (s : Finset ι) (f : ι → Scalar U) :
    direction X (∑ j ∈ s, f j) = ∑ j ∈ s, direction X (f j) :=
  map_sum (directionLinear X) f s

def bracket (X Y : CoordinateConnection.Field U) : CoordinateConnection.Field U :=
  fun k => direction X (Y k) - direction Y (X k)

@[simp] theorem bracket_units (i j : Fin n) : bracket (unit i) (unit j) = (0 : CoordinateConnection.Field U) := by
  funext k
  simp only [bracket,direction_unit_component,sub_self,Pi.zero_apply]

private def hessianTerm (X Y : CoordinateConnection.Field U) (f : Scalar U) : Scalar U :=
  ∑ i, ∑ j, X i * Y j * partialD i (partialD j f)

private theorem hessianTerm_comm (X Y : CoordinateConnection.Field U) (f : Scalar U) :
    hessianTerm X Y f = hessianTerm Y X f := by
  unfold hessianTerm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [partial_comm j i]
  ring

private theorem direction_iterated (X Y : CoordinateConnection.Field U) (f : Scalar U) :
    direction X (direction Y f) =
      (∑ j, direction X (Y j) * partialD j f) + hessianTerm X Y f := by
  change direction X (∑ j, Y j * partialD j f) = _
  rw [direction_sum]
  simp only [direction_mul,Finset.sum_add_distrib]
  congr 1
  unfold hessianTerm
  rw [Finset.sum_comm]
  simp only [direction,Finset.mul_sum,mul_assoc]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Math Workspace anchor: h-f1b1dd3bc1a5574c
The source coordinate bracket is exactly the commutator on every genuinely
smooth scalar, using actual mixed-partial symmetry. -/
theorem bracket_commutator (X Y : CoordinateConnection.Field U) (f : Scalar U) :
    direction (bracket X Y) f = direction X (direction Y f) - direction Y (direction X f) := by
  rw [direction_iterated,direction_iterated,hessianTerm_comm X Y]
  change (∑ i, (direction X (Y i) - direction Y (X i)) * partialD i f) = _
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

/-- The actual symmetric bilinear field, with the source smoothness condition
in the full open-domain coordinate chart. No positivity is required here so
the same compatibility condition applies to the later degenerate example. -/
structure SmoothTensor (U : Opens (Euclidean n)) [Nonempty ↥U] where
  bilinear : BilinField (ι := Fin n) (M := U)
  symmetric : ∀ p v w, bilinear p v w = bilinear p w v
  coeff_smooth : ∀ i j : Fin n,
    ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,ℝ)) ∞
      (fun p : U => bilinear p (tangentBasis p i) (tangentBasis p j))

/-- Every actual Chapter 7 Riemannian metric yields such a tensor. -/
def metricTensor (g : RiemannianMetric (ι := Fin n) (M := U)) : SmoothTensor U where
  bilinear := g.bilinear
  symmetric := g.symmetric
  coeff_smooth := by
    intro i j
    rw [← contMDiffOn_univ]
    have h := (smooth_chart_iff g.bilinear coordinates_mem).mp
      (g.smooth (coordinates U) coordinates_mem) i j
    have H := h.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn
      (show (Set.univ : Set U) ⊆ (fun p : U => (p : Euclidean n)) ⁻¹' (coordinates U).target from
        fun p _ => by simpa only [coordinates_target] using p.property)
    apply H.congr
    intro p _
    rw [Function.comp_apply,← coordinates_apply p,chartCoeff_at _ coordinates_mem (coordinates_source p),
      matrix_apply]
    rfl

def metricCoeff (g : SmoothTensor U) (i j : Fin n) : Scalar U :=
  ⟨fun p => g.bilinear p (tangentBasis p i) (tangentBasis p j),g.coeff_smooth i j⟩

theorem metricCoeff_symm (g : SmoothTensor U) (i j : Fin n) :
    metricCoeff g i j = metricCoeff g j i := by
  apply ContMDiffMap.ext
  exact fun p => g.symmetric p _ _

/-- The actual metric in the previous chapter has positive definite coordinate
matrix with exactly these smooth coefficients. -/
theorem metricTensor_posDef (g : RiemannianMetric (ι := Fin n) (M := U)) (p : U) :
    (Matrix.of (fun i j => metricCoeff (metricTensor g) i j p) : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  have h := metric_matrix_posDef g coordinates_mem (coordinates_source p)
  convert h using 1
  ext i j
  rw [matrix_apply]
  rfl

/-- The smooth pairing of fields defined by the source's finite coordinate
expansion, verified below to be the actual tangent-space bilinear pairing. -/
def pairing (g : SmoothTensor U) (Y Z : CoordinateConnection.Field U) : Scalar U :=
  ∑ j, ∑ k, metricCoeff g j k * Y j * Z k

/-- Math Workspace anchor: h-f1b1dd3bc1a5574c
Every pairing is a smooth scalar and really evaluates the true metric on both
actual smooth tangent sections. -/
theorem pairing_actual (g : SmoothTensor U) (Y Z : CoordinateConnection.Field U) (p : U) :
    pairing g Y Z p = g.bilinear p (realize Y p) (realize Z p) := by
  let ev : Scalar U →+* ℝ := ContMDiffMap.evalRingHom p
  change ev (∑ j, ∑ k, metricCoeff g j k * Y j * Z k) = _
  rw [bilin_reading_sum _ coordinates_mem (coordinates_source p)]
  have read (X : CoordinateConnection.Field U) (i : Fin n) :
      column coordinates_mem (coordinates_source p) (realize X p) i = X i p := by
    change coordinateLinearEquiv coordinates_mem (coordinates_source p) (realize X p) i = _
    rw [← dx_component,dx,Basis.dualBasis_apply]
    exact realize_coordinate X p i
  simp only [map_sum,map_mul,read,matrix_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change g.bilinear p (tangentBasis p j) (tangentBasis p k) * Y j p * Z k p = _
  unfold tangentBasis
  ring

theorem pairing_symm (g : SmoothTensor U) (Y Z : CoordinateConnection.Field U) :
    pairing g Y Z = pairing g Z Y := by
  apply ContMDiffMap.ext
  intro p
  simp only [pairing_actual,g.symmetric p (realize Y p) (realize Z p)]

@[simp] theorem pairing_units (g : SmoothTensor U) (i j : Fin n) :
    pairing g (unit i) (unit j) = metricCoeff g i j := by
  apply ContMDiffMap.ext
  intro p
  rw [pairing_actual,unit_realization,unit_realization]
  rfl

theorem pairing_add_left (g : SmoothTensor U) (X Y Z : CoordinateConnection.Field U) :
    pairing g (X+Y) Z = pairing g X Z + pairing g Y Z := by
  apply ContMDiffMap.ext
  intro p
  simp only [ContMDiffMap.coe_add,Pi.add_apply,pairing_actual,realize_add,map_add,LinearMap.add_apply]

theorem pairing_add_right (g : SmoothTensor U) (X Y Z : CoordinateConnection.Field U) :
    pairing g X (Y+Z) = pairing g X Y + pairing g X Z := by
  apply ContMDiffMap.ext
  intro p
  simp only [ContMDiffMap.coe_add,Pi.add_apply,pairing_actual,realize_add,map_add]

/-- Math Workspace anchor: h-f1b1dd3bc1a5574c -/
def TorsionFree (c : Connection U) : Prop :=
  ∀ X Y, c.nabla X Y - c.nabla Y X = bracket X Y

/-- Math Workspace anchor: h-f1b1dd3bc1a5574c -/
def MetricCompatible (c : Connection U) (g : SmoothTensor U) : Prop :=
  ∀ X Y Z, direction X (pairing g Y Z) = pairing g (c.nabla X Y) Z + pairing g Y (c.nabla X Z)

theorem compatible_length_squared (c : Connection U) (g : SmoothTensor U)
    (h : MetricCompatible c g) (X Y : CoordinateConnection.Field U) :
    direction X (pairing g Y Y) = 2 * pairing g (c.nabla X Y) Y := by
  rw [h, pairing_symm g Y (c.nabla X Y)]
  ring

def lowered (c : Connection U) (g : SmoothTensor U) (i j k : Fin n) : Scalar U :=
  pairing g (c.nabla (unit i) (unit j)) (unit k)

/-- The exact coefficient contraction in the source. -/
theorem lowered_formula (c : Connection U) (g : SmoothTensor U) (i j k : Fin n) :
    lowered c g i j k = ∑ l, coefficients c l i j * metricCoeff g l k := by
  unfold lowered pairing
  simp only [unit_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,coefficients]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem pairing_scale_left (g : SmoothTensor U) (f : Scalar U)
    (Y Z : CoordinateConnection.Field U) :
    pairing g (scale f Y) Z = f * pairing g Y Z := by
  apply ContMDiffMap.ext
  intro p
  simp only [ContMDiffMap.coe_mul,Pi.mul_apply,pairing_actual,scale_realization,map_smul,
    LinearMap.smul_apply,smul_eq_mul]

theorem pairing_scale_right (g : SmoothTensor U) (f : Scalar U)
    (Y Z : CoordinateConnection.Field U) :
    pairing g Y (scale f Z) = f * pairing g Y Z := by
  apply ContMDiffMap.ext
  intro p
  simp only [ContMDiffMap.coe_mul,Pi.mul_apply,pairing_actual,scale_realization,map_smul,smul_eq_mul]

/-- Math Workspace anchor: h-4dcde5005f0a0e11
Exact torsion components on arbitrary smooth fields. -/
theorem torsion_formula (c : Connection U) (X Y : CoordinateConnection.Field U) (k : Fin n) :
    (c.nabla X Y - c.nabla Y X - bracket X Y) k =
      ∑ i, ∑ j, X i * Y j * (coefficients c k i j - coefficients c k j i) := by
  simp only [Pi.sub_apply,nabla_formula,connectionFormula,bracket,mul_sub,Finset.sum_sub_distrib]
  have H : (∑ i, ∑ j, Y i * X j * coefficients c k i j) =
      ∑ i, ∑ j, X i * Y j * coefficients c k j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H]
  ring

/-- Math Workspace anchor: h-4dcde5005f0a0e11
Torsion vanishes exactly when the prescribed lower indices are symmetric. -/
theorem torsion_iff (c : Connection U) :
    TorsionFree c ↔ ∀ i j k, coefficients c k i j = coefficients c k j i := by
  constructor
  · intro h i j k
    have H := congrFun (h (unit i) (unit j)) k
    rw [bracket_units,Pi.zero_apply,Pi.sub_apply,sub_eq_zero] at H
    exact H
  · intro h X Y
    funext k
    apply sub_eq_zero.mp
    change (c.nabla X Y - c.nabla Y X - bracket X Y) k = 0
    rw [torsion_formula]
    simp [h]

/-- The actual smooth scalar compatibility defect, with no positivity
assumption; genuine metric compatibility means precisely its vanishing. -/
def compatibilityDefect (c : Connection U) (g : SmoothTensor U)
    (X Y Z : CoordinateConnection.Field U) : Scalar U :=
  direction X (pairing g Y Z) -
    (pairing g (c.nabla X Y) Z + pairing g Y (c.nabla X Z))

private theorem defect_add_first (c : Connection U) (g : SmoothTensor U)
    (X X' Y Z : CoordinateConnection.Field U) :
    compatibilityDefect c g (X+X') Y Z =
      compatibilityDefect c g X Y Z + compatibilityDefect c g X' Y Z := by
  simp only [compatibilityDefect,direction_add_left,map_add,LinearMap.add_apply,
    pairing_add_left,pairing_add_right]
  ring

private theorem defect_add_second (c : Connection U) (g : SmoothTensor U)
    (X Y Y' Z : CoordinateConnection.Field U) :
    compatibilityDefect c g X (Y+Y') Z =
      compatibilityDefect c g X Y Z + compatibilityDefect c g X Y' Z := by
  simp only [compatibilityDefect,pairing_add_left,direction_add_right,map_add]
  ring

private theorem defect_add_third (c : Connection U) (g : SmoothTensor U)
    (X Y Z Z' : CoordinateConnection.Field U) :
    compatibilityDefect c g X Y (Z+Z') =
      compatibilityDefect c g X Y Z + compatibilityDefect c g X Y Z' := by
  simp only [compatibilityDefect,pairing_add_right,direction_add_right,map_add]
  ring

private theorem defect_scale_first (c : Connection U) (g : SmoothTensor U)
    (f : Scalar U) (X Y Z : CoordinateConnection.Field U) :
    compatibilityDefect c g (scale f X) Y Z = f * compatibilityDefect c g X Y Z := by
  simp only [compatibilityDefect,direction_scale,c.first_module,pairing_scale_left,pairing_scale_right]
  ring

private theorem defect_scale_second (c : Connection U) (g : SmoothTensor U)
    (f : Scalar U) (X Y Z : CoordinateConnection.Field U) :
    compatibilityDefect c g X (scale f Y) Z = f * compatibilityDefect c g X Y Z := by
  simp only [compatibilityDefect,pairing_scale_left,direction_mul,c.leibniz,pairing_add_left]
  ring

private theorem defect_scale_third (c : Connection U) (g : SmoothTensor U)
    (f : Scalar U) (X Y Z : CoordinateConnection.Field U) :
    compatibilityDefect c g X Y (scale f Z) = f * compatibilityDefect c g X Y Z := by
  simp only [compatibilityDefect,pairing_scale_right,direction_mul,c.leibniz,pairing_add_right]
  ring

private def defectLinearFirst (c : Connection U) (g : SmoothTensor U)
    (Y Z : CoordinateConnection.Field U) :
    CoordinateConnection.Field U →ₗ[Scalar U] Scalar U where
  toFun X := compatibilityDefect c g X Y Z
  map_add' X X' := defect_add_first c g X X' Y Z
  map_smul' f X := defect_scale_first c g f X Y Z

private def defectLinearSecond (c : Connection U) (g : SmoothTensor U)
    (X Z : CoordinateConnection.Field U) :
    CoordinateConnection.Field U →ₗ[Scalar U] Scalar U where
  toFun Y := compatibilityDefect c g X Y Z
  map_add' Y Y' := defect_add_second c g X Y Y' Z
  map_smul' f Y := defect_scale_second c g f X Y Z

private def defectLinearThird (c : Connection U) (g : SmoothTensor U)
    (X Y : CoordinateConnection.Field U) :
    CoordinateConnection.Field U →ₗ[Scalar U] Scalar U where
  toFun Z := compatibilityDefect c g X Y Z
  map_add' Z Z' := defect_add_third c g X Y Z Z'
  map_smul' f Z := defect_scale_third c g f X Y Z

omit [Nonempty ↥U] in
private theorem linear_expand (L : CoordinateConnection.Field U →ₗ[Scalar U] Scalar U)
    (X : CoordinateConnection.Field U) : L X = ∑ i, X i * L (unit i) := by
  conv_lhs => rw [field_expand X]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change L (X i • unit i) = _
  rw [map_smul]
  rfl

/-- The source exact basis components of the metric compatibility defect. -/
theorem compatibilityDefect_units (c : Connection U) (g : SmoothTensor U) (i j k : Fin n) :
    compatibilityDefect c g (unit i) (unit j) (unit k) =
      partialD i (metricCoeff g j k) - (lowered c g i j k + lowered c g i k j) := by
  unfold compatibilityDefect
  rw [pairing_units,direction_unit, pairing_symm g (unit j) _]
  rfl

/-- Math Workspace anchor: h-4dcde5005f0a0e11
The metric-compatibility defect equals the complete coordinate triple sum,
with no assumption of compatibility on the fields. -/
theorem compatibility_formula (c : Connection U) (g : SmoothTensor U)
    (X Y Z : CoordinateConnection.Field U) :
    compatibilityDefect c g X Y Z =
      ∑ i, ∑ j, ∑ k, X i * Y j * Z k *
        (partialD i (metricCoeff g j k) - lowered c g i j k - lowered c g i k j) := by
  change defectLinearFirst c g Y Z X = _
  rw [linear_expand]
  apply Finset.sum_congr rfl
  intro i _
  change X i * defectLinearSecond c g (unit i) Z Y = _
  rw [linear_expand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change X i * (Y j * defectLinearThird c g (unit i) (unit j) Z) = _
  rw [linear_expand,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change X i * (Y j * (Z k * compatibilityDefect c g (unit i) (unit j) (unit k))) = _
  rw [compatibilityDefect_units]
  ring

/-- Math Workspace anchor: h-4dcde5005f0a0e11
Metric compatibility holds precisely under the exact coefficient relation
(8.2), including all arbitrary smooth fields in the reverse direction. -/
theorem compatibility_iff (c : Connection U) (g : SmoothTensor U) :
    MetricCompatible c g ↔ ∀ i j k,
      partialD i (metricCoeff g j k) = lowered c g i j k + lowered c g i k j := by
  constructor
  · intro h i j k
    have H : compatibilityDefect c g (unit i) (unit j) (unit k) = 0 :=
      sub_eq_zero.mpr (h _ _ _)
    rw [compatibilityDefect_units] at H
    exact sub_eq_zero.mp H
  · intro h X Y Z
    apply sub_eq_zero.mp
    change compatibilityDefect c g X Y Z = 0
    rw [compatibility_formula]
    simp [h]

/-- Math Workspace anchor: h-4dcde5005f0a0e11
Both coefficient criteria in Proposition 8.4 for every actual Chapter 7
Riemannian metric and actual connection. -/
theorem metric_constraints (c : Connection U) (g : RiemannianMetric (ι := Fin n) (M := U)) :
    (TorsionFree c ↔ ∀ i j k, coefficients c k i j = coefficients c k j i) ∧
      (MetricCompatible c (metricTensor g) ↔ ∀ i j k,
        partialD i (metricCoeff (metricTensor g) j k) =
          lowered c (metricTensor g) i j k + lowered c (metricTensor g) i k j) :=
  ⟨torsion_iff c,compatibility_iff c (metricTensor g)⟩

end
end MathLibrary.DifferentialGeometry.ConnectionConstraints
