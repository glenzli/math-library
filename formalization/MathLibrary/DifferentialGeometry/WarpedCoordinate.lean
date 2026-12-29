import MathLibrary.DifferentialGeometry.LineParallel

namespace MathLibrary.DifferentialGeometry.WarpedCoordinate
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.LineParallel

noncomputable section
variable {I J : Opens ℝ}

instance realDomain_nonempty (I : Opens ℝ) [Nonempty ↥I] : Nonempty ↥(realDomain I) :=
  ⟨(realDomainEquiv I).symm (Classical.choice inferInstance)⟩

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]

/-- The actual product I×J of two real open intervals. -/
def stripDomain (I J : Opens ℝ) : Opens Plane :=
  ⟨{p | p 0 ∈ I ∧ p 1 ∈ J},
    (I.isOpen.preimage (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous).inter
      (J.isOpen.preimage (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous)⟩

abbrev Strip (I J : Opens ℝ) := ↥(stripDomain I J)

def stripPoint (x : ↥I) (y : ↥J) : Strip I J :=
  ⟨planePoint x y, by simp [stripDomain,point_x,point_y,x.property,y.property]⟩

instance stripNonempty (I J : Opens ℝ) [Nonempty ↥I] [Nonempty ↥J] :
    Nonempty (Strip I J) := ⟨stripPoint (Classical.choice inferInstance) (Classical.choice inferInstance)⟩

/-- True real coordinate bijection with the actual product of source domains. -/
def stripEquiv (I J : Opens ℝ) : Strip I J ≃ (↥I × ↥J) where
  toFun p := (⟨(p:Plane) 0,p.property.1⟩,⟨(p:Plane) 1,p.property.2⟩)
  invFun p := stripPoint p.1 p.2
  left_inv p := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [stripPoint,point_x,point_y]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [stripPoint,point_x,point_y]

variable [Nonempty ↥I] [Nonempty ↥J]

/-- Real x-projection as a continuous linear map into the actual 1D model. -/
def xLinear : Plane →L[ℝ] Line :=
  (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight
    (EuclideanSpace.basisFun (Fin 1) ℝ 0)

theorem xLinear_real (p : Plane) : lineHomeomorph (xLinear p) = p 0 := by
  simp [xLinear,lineHomeomorph,EuclideanSpace.basisFun_apply]

theorem xLinear_basis_r : xLinear (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
    EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  ext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  simp [xLinear,EuclideanSpace.basisFun_apply]

theorem xLinear_basis_theta : xLinear (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
  ext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  simp [xLinear,EuclideanSpace.basisFun_apply]

/-- The actual x-coordinate as a point of the original open real interval I,
using its genuine 1D Euclidean representation. -/
def firstPoint (p : Strip I J) : ↥(realDomain I) :=
  ⟨xLinear p,by change lineHomeomorph (xLinear p) ∈ (I : Set ℝ); rw [xLinear_real]; exact p.property.1⟩

omit [Nonempty ↥I] in
theorem firstPoint_surjective : Function.Surjective (firstPoint (I := I) (J := J)) := by
  intro p
  let x := realDomainEquiv I p
  let y : ↥J := Classical.choice inferInstance
  refine ⟨stripPoint x y,?_⟩
  apply Subtype.ext
  apply lineHomeomorph.injective
  rw [show lineHomeomorph (firstPoint (stripPoint x y) : Line) = (stripPoint x y : Plane) 0 from xLinear_real _]
  rw [show (stripPoint x y : Plane) 0 = (x:ℝ) from point_x _ _]
  rfl

private theorem general_chart_inverse {m : ℕ} {U : Opens (Euclidean m)}
    [Nonempty ↥U] (p : U) : (coordinates U).symm (p : Euclidean m) = p := by
  simpa only [coordinates_apply] using (coordinates U).left_inv (coordinates_source p)

private theorem chart_value_one (b : Scalar (realDomain I)) (p : ↥(realDomain I)) :
    chartFunction b p = b p := by
  unfold chartFunction
  rw [Function.comp_apply,general_chart_inverse]

/-- Lift the actual C∞ scalar on the true interval I to I×J, using its actual
projection, without extending b smoothly past I. -/
def liftX (b : Scalar (realDomain I)) : Scalar (stripDomain I J) :=
  ⟨fun p => b (firstPoint p),by
    rw [← contMDiffOn_univ]
    have hc : ContDiffOn ℝ ∞ (chartFunction b ∘ xLinear) (stripDomain I J : Set Plane) :=
      (chartFunction_smooth b).comp xLinear.contDiff.contDiffOn
        (fun p hp => by change lineHomeomorph (xLinear p) ∈ (I : Set ℝ); rw [xLinear_real]; exact hp.1)
    apply (hc.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn (fun p _ => p.property)).congr
    intro p _
    change b (firstPoint p) = chartFunction b (xLinear p)
    exact (chart_value_one b (firstPoint p)).symm⟩

omit [Nonempty ↥J] in
theorem liftX_apply (b : Scalar (realDomain I)) (p : Strip I J) :
    liftX b p = b (firstPoint p) := rfl

private theorem liftX_chart (b : Scalar (realDomain I)) (p : Strip I J) :
    chartFunction (liftX (J := J) b) =ᶠ[𝓝 (p : Plane)] chartFunction b ∘ xLinear := by
  filter_upwards [(stripDomain I J).isOpen.mem_nhds p.property] with x hx
  let q : Strip I J := ⟨x,hx⟩
  change liftX b ((coordinates (stripDomain I J)).symm x) = chartFunction b (xLinear x)
  have he : (coordinates (stripDomain I J)).symm x = q := general_chart_inverse q
  rw [he,liftX_apply]
  exact (chart_value_one b (firstPoint q)).symm

/-- Math Workspace anchor: h-887417eb92aa8a8c
True x partial of a source interval scalar is its ordinary real derivative
lifted back to the actual product domain. -/
theorem liftX_partial_x (b : Scalar (realDomain I)) :
    partialD 0 (liftX (J := J) b) = liftX (partialD 0 b) := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (chartFunction (liftX b)) (p : Plane) _ = _
  rw [(liftX_chart b p).fderiv_eq]
  have h := (chartFunction_diff b (firstPoint p)).hasFDerivAt
  have H := h.comp (p:Plane) xLinear.hasFDerivAt
  rw [H.fderiv,ContinuousLinearMap.comp_apply,xLinear_basis_r]
  rfl

theorem liftX_partial_y (b : Scalar (realDomain I)) :
    partialD 1 (liftX (J := J) b) = 0 := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (chartFunction (liftX b)) (p : Plane) _ = 0
  rw [(liftX_chart b p).fderiv_eq]
  have h := (chartFunction_diff b (firstPoint p)).hasFDerivAt
  have H := h.comp (p:Plane) xLinear.hasFDerivAt
  rw [H.fderiv,ContinuousLinearMap.comp_apply,xLinear_basis_theta,map_zero]

def stripCoord (i : Fin 2) : Scalar (stripDomain I J) :=
  ⟨fun p => (p : Plane) i,
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val⟩

theorem strip_partial_coord (i j : Fin 2) :
    partialD i (stripCoord (I := I) (J := J) j) = if i=j then 1 else 0 := by
  apply ContMDiffMap.ext
  intro p
  have h : chartFunction (stripCoord (I := I) (J := J) j) =ᶠ[𝓝 (p : Plane)] (fun x : Plane => x j) := by
    filter_upwards [(stripDomain I J).isOpen.mem_nhds p.property] with x hx
    have ht : x ∈ (coordinates (stripDomain I J)).target := by rwa [coordinates_target]
    change ((coordinates (stripDomain I J)).symm x : Plane) j = x j
    rw [← coordinates_apply ((coordinates (stripDomain I J)).symm x),
      (coordinates (stripDomain I J)).right_inv ht]
  change fderiv ℝ (chartFunction (stripCoord (I := I) (J := J) j)) (p : Plane) _ = _
  rw [h.fderiv_eq]
  change fderiv ℝ (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) (p : Plane)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
  rw [ContinuousLinearMap.fderiv]
  by_cases hij : i = j <;> simp [hij,eq_comm]

def stripDx (i : Fin 2) (p : Strip I J) : Tangent Plane p →ₗ[ℝ] ℝ :=
  dFunction (stripCoord i) (stripCoord i).contMDiff p

theorem stripDx_basis (i j : Fin 2) (p : Strip I J) :
    stripDx i p (tangentBasis p j) = if i = j then 1 else 0 := by
  rw [stripDx,← partial_actual,strip_partial_coord]
  by_cases hij : i = j <;> simp [hij,eq_comm]

theorem stripDx_coord (i : Fin 2) (p : Strip I J) :
    stripDx i p = dx coordinates_mem (coordinates_source p) i := by
  apply (tangentBasis p).ext
  intro j
  rw [stripDx_basis]
  exact (dx_on_basis coordinates_mem (coordinates_source p) i j).symm

variable (b : Scalar (realDomain I))
abbrev B := liftX (J := J) b
abbrev B₁ := liftX (J := J) (partialD 0 b)
abbrev B₂ := liftX (J := J) (partialD 0 (partialD 0 b))

def warpTensor (p : Strip I J) : TangentBilin (ι := Fin 2) p :=
  (stripDx 0 p).smulRight (stripDx 0 p) + (B b p)^2 • (stripDx 1 p).smulRight (stripDx 1 p)

omit [Nonempty ↥J] in
theorem warp_reading (p : Strip I J) (v w : Tangent Plane p) :
    warpTensor b p v w = stripDx 0 p v*stripDx 0 p w +
      B b p ^2 * (stripDx 1 p v * stripDx 1 p w) := by
  simp [warpTensor,LinearMap.smulRight_apply,smul_eq_mul]

omit [Nonempty ↥J] in
theorem warp_smooth : SmoothBilinField (warpTensor (J := J) b) := by
  rw [smooth_field_iff]
  intro e he i j
  have hB : ContDiffOn ℝ ∞ (B b ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp ((B b).contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hxi := dFunction_smooth (stripCoord 0).contMDiff e he i
  have hxj := dFunction_smooth (stripCoord 0).contMDiff e he j
  have hyi := dFunction_smooth (stripCoord 1).contMDiff e he i
  have hyj := dFunction_smooth (stripCoord 1).contMDiff e he j
  apply ((hxi.mul hxj).add ((hB.pow 2).mul (hyi.mul hyj))).congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,warp_reading]
  simp only [stripDx,coordinateCoeff,dif_pos hx,Function.comp_apply]

omit [Nonempty ↥J] in
theorem B_pos (hb : ∀ p, 0<b p) (p : Strip I J) : 0 < B b p := hb (firstPoint p)

theorem warp_positive (hb : ∀ p, 0<b p) (p : Strip I J) (v : Tangent Plane p) (hv : v ≠ 0) :
    0 < warpTensor b p v v := by
  rw [warp_reading]
  have h0 : stripDx 0 p v ≠ 0 ∨ stripDx 1 p v ≠ 0 := by
    by_contra! h
    apply hv
    apply (coordinateLinearEquiv coordinates_mem (coordinates_source p)).injective
    ext i
    simp only [map_zero,PiLp.zero_apply]
    fin_cases i
    · simpa only [stripDx_coord,dx_component] using h.1
    · simpa only [stripDx_coord,dx_component] using h.2
  rcases h0 with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos (sq_pos_of_pos (B_pos b hb p)) (mul_self_pos.mpr h))

/-- Math Workspace anchor: h-887417eb92aa8a8c
The actual smooth positive metric dx²+b(x)²dy² on the actual product. -/
def warpMetric (hb : ∀ p, 0<b p) : Metric (stripDomain I J) where
  bilinear := warpTensor b
  symmetric p v w := by simp only [warp_reading]; ring
  positive := warp_positive b hb
  smooth := warp_smooth b

theorem warp_matrix (hb : ∀ p, 0<b p) : metricMatrix (warpMetric (J := J) b hb) = !![1,0;0,B b*B b] := by
  ext i j p
  change warpTensor b p (tangentBasis p i) (tangentBasis p j) = _
  simp only [warp_reading,stripDx_basis]
  fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero,Matrix.cons_val_one,ContMDiffMap.coe_mul,pow_two]

variable (hb : ∀ p, 0<b p)

def bi : Scalar (stripDomain I J) :=
  ⟨fun p => (B b p)⁻¹,(B b).contMDiff.inv₀ (fun p => (B_pos b hb p).ne')⟩

omit [Nonempty ↥J] in
@[simp] theorem bi_mul : bi (J := J) b hb * B b = 1 := by
  apply ContMDiffMap.ext
  intro p
  change (B b p)⁻¹ * B b p = 1
  exact inv_mul_cancel₀ (B_pos b hb p).ne'

omit [Nonempty ↥J] in
@[simp] theorem mul_bi : B b * bi (J := J) b hb = 1 := by rw [mul_comm,bi_mul]

theorem bi_partial (i : Fin 2) :
    partialD i (bi (J := J) b hb) = -(partialD i (B b) * bi b hb * bi b hb) := by
  have h := congrArg (partialD i) (mul_bi (J := J) b hb)
  rw [partial_mul,partial_one] at h
  calc
    _ = bi b hb * (B b * partialD i (bi b hb)) := by rw [← mul_assoc,bi_mul,one_mul]
    _ = bi b hb * (-(partialD i (B b) * bi b hb)) := by rw [eq_neg_of_add_eq_zero_right h]
    _ = _ := by ring

theorem warp_inverse_matrix :
    inverseMetric (warpMetric (J := J) b hb) = !![1,0;0,bi b hb*bi b hb] := by
  apply Matrix.left_inv_eq_left_inv (inverseMetric_mul (warpMetric (J := J) b hb))
  rw [warp_matrix]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_assoc]
  calc
    _ = (bi b hb * B b) * (bi b hb * B b) := by ring
    _ = 1 := by simp

def slope : Scalar (stripDomain I J) := B₁ b * bi b hb
def dropCoeff : Scalar (stripDomain I J) := -(B b * B₁ b)

theorem slope_x_plus_square :
    partialD 0 (slope (J := J) b hb) + slope b hb * slope b hb = B₂ b * bi b hb := by
  simp only [slope,partial_mul,liftX_partial_x,bi_partial]
  ring

theorem slope_y : partialD 1 (slope (J := J) b hb) = 0 := by
  simp [slope,partial_mul,liftX_partial_y,bi_partial]

theorem drop_x : partialD 0 (dropCoeff (J := J) b) =
    -(B₁ b * B₁ b + B b * B₂ b) := by
  unfold dropCoeff
  have H := map_neg (partialLinear (U := stripDomain I J) 0) (B b * B₁ b)
  change partialD 0 (-(B b * B₁ b)) = -partialD 0 (B b * B₁ b) at H
  rw [H,partial_mul,liftX_partial_x,liftX_partial_x]

omit [Nonempty ↥J] in
theorem slope_drop : slope (J := J) b hb * dropCoeff b = -(B₁ b * B₁ b) := by
  unfold slope dropCoeff
  calc
    _ = -(B₁ b * B₁ b * (bi b hb * B b)) := by ring
    _ = _ := by rw [bi_mul,mul_one]

omit [Nonempty ↥I] [Nonempty ↥J] in
private theorem half_two : halfScalar (stripDomain I J) * 2 = 1 := by
  rw [mul_two,halfScalar_twice]

/-- Math Workspace anchor: h-887417eb92aa8a8c
All eight actual Christoffel coefficients, computed by the genuine inverse
metric and genuine partial derivatives. -/
theorem warp_christoffel (k i j : Fin 2) :
    christoffel (warpMetric (J := J) b hb) k i j =
      if k=0 ∧ i=1 ∧ j=1 then dropCoeff b
      else if k=1 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) then slope b hb else 0 := by
  rw [christoffel_formula,warp_inverse_matrix,warp_matrix]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two,partial_mul,liftX_partial_x,liftX_partial_y,dropCoeff,slope]
  · calc
      _ = -(halfScalar (stripDomain I J)*2) * (B b * B₁ b) := by ring
      _ = _ := by rw [half_two]; ring
  · calc
      _ = (halfScalar (stripDomain I J)*2) * (B₁ b * bi b hb * (bi b hb * B b)) := by ring
      _ = _ := by rw [half_two,one_mul,bi_mul,mul_one]
  · calc
      _ = (halfScalar (stripDomain I J)*2) * (B₁ b * bi b hb * (bi b hb * B b)) := by ring
      _ = _ := by rw [half_two,one_mul,bi_mul,mul_one]

def warpNabla : Connection (stripDomain I J) := leviCivita (warpMetric b hb)

theorem warp_coeff (k i j : Fin 2) :
    coefficients (warpNabla (J := J) b hb) k i j =
      if k=0 ∧ i=1 ∧ j=1 then dropCoeff b
      else if k=1 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) then slope b hb else 0 := by
  rw [warpNabla,leviCivita_coefficients,warp_christoffel]

abbrev P : VField (stripDomain I J) := unit 0
abbrev Q : VField (stripDomain I J) := unit 1

@[simp] theorem warp_PP : (warpNabla (J := J) b hb).nabla P P = 0 := by
  funext k
  change coefficients (warpNabla b hb) k 0 0 = _
  fin_cases k <;> simp [warp_coeff]

@[simp] theorem warp_PQ : (warpNabla (J := J) b hb).nabla P Q = scale (slope b hb) Q := by
  funext k
  change coefficients (warpNabla b hb) k 0 1 = _
  fin_cases k <;> simp [warp_coeff]

@[simp] theorem warp_QP : (warpNabla (J := J) b hb).nabla Q P = scale (slope b hb) Q := by
  funext k
  change coefficients (warpNabla b hb) k 1 0 = _
  fin_cases k <;> simp [warp_coeff]

@[simp] theorem warp_QQ : (warpNabla (J := J) b hb).nabla Q Q = scale (dropCoeff b) P := by
  funext k
  change coefficients (warpNabla b hb) k 1 1 = _
  fin_cases k <;> simp [warp_coeff]

/-- Math Workspace anchor: h-887417eb92aa8a8c
The first actual curvature formula: R(P,Q)P=(b″/b)Q. -/
theorem warp_curvature_PQP :
    curvature (warpNabla (J := J) b hb) P Q P = scale (B₂ b * bi b hb) Q := by
  simp only [curvature,warp_QP,warp_PP,map_zero,bracket_units,LinearMap.zero_apply,
    sub_zero,(warpNabla b hb).leibniz,direction_unit,warp_PQ]
  funext k
  simp only [scale_apply,Pi.add_apply,← mul_assoc,← add_mul,slope_x_plus_square]

/-- Math Workspace anchor: h-887417eb92aa8a8c
The second actual curvature formula: R(P,Q)Q=−bb″P. -/
theorem warp_curvature_PQQ :
    curvature (warpNabla (J := J) b hb) P Q Q = scale (-(B b * B₂ b)) P := by
  simp only [curvature,warp_QQ,warp_PQ,bracket_units,map_zero,LinearMap.zero_apply,sub_zero,
    (warpNabla b hb).leibniz,direction_unit,slope_y,warp_PP]
  funext k
  simp only [scale_apply,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,mul_zero,zero_mul,zero_add,add_zero,
    drop_x,← mul_assoc,slope_drop]
  ring

theorem liftX_injective : Function.Injective (liftX (I := I) (J := J)) := by
  intro f g h
  apply ContMDiffMap.ext
  intro x
  obtain ⟨p,rfl⟩ := firstPoint_surjective (I := I) (J := J) x
  have H := congrArg (fun k : Scalar (stripDomain I J) => k p) h
  exact H

omit [Nonempty ↥J] in
theorem liftX_zero : liftX (I := I) (J := J) (0 : Scalar (realDomain I)) = 0 := by
  apply ContMDiffMap.ext
  intro p
  rfl

/-- Math Workspace anchor: h-887417eb92aa8a8c
Flatness of the actual genuine Levi-Civita connection is equivalent to the
actual second derivative of b vanishing everywhere on the original interval. -/
theorem warp_flat_iff :
    Flat (warpNabla (J := J) b hb) ↔ partialD 0 (partialD 0 b) = 0 := by
  constructor
  · intro h
    have H := h P Q P
    rw [warp_curvature_PQP] at H
    have h1 := congrFun H 1
    simp [Q,unit,scale_apply] at h1
    have h2 := congrArg (fun f : Scalar (stripDomain I J) => f * B b) h1
    change (B₂ b * bi b hb) * B b = 0*B b at h2
    rw [mul_assoc,bi_mul,mul_one,zero_mul] at h2
    apply liftX_injective (J := J)
    rw [liftX_zero]
    exact h2
  · intro h
    have hB : B₂ (J := J) b = 0 := by rw [B₂,h,liftX_zero]
    have H1 := warp_curvature_PQP (J := J) b hb
    have H2 := warp_curvature_PQQ (J := J) b hb
    rw [hB,zero_mul] at H1
    rw [hB,mul_zero,neg_zero] at H2
    have zeroScale (X : VField (stripDomain I J)) : scale 0 X = 0 := by
      funext k
      simp [scale]
    rw [zeroScale] at H1 H2
    apply (flat_iff _).mpr
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact curvature_same _ _ _
    · exact curvature_same _ _ _
    · exact H1
    · exact H2
    · change curvature (warpNabla b hb) Q P P = 0
      rw [curvature_antisymm (warpNabla b hb) P Q P,H1,neg_zero]
    · change curvature (warpNabla b hb) Q P Q = 0
      rw [curvature_antisymm (warpNabla b hb) P Q Q,H2,neg_zero]
    · exact curvature_same _ _ _
    · exact curvature_same _ _ _

omit [Nonempty ↥J] in
/-- The actual first and second ordinary real derivatives on the open interval
agree with the lifted smooth partial fields, not hypothetical coefficients. -/
theorem warp_ordinary_derivatives (p : Strip I J) :
    B₁ b p = deriv (chartFunction b ∘ lineHomeomorph.symm) ((p : Plane) 0) ∧
    B₂ b p = deriv (deriv (chartFunction b ∘ lineHomeomorph.symm)) ((p : Plane) 0) := by
  have hx : lineHomeomorph (firstPoint p : Line) = (p : Plane) 0 := xLinear_real _
  have h₁ := ordinary_derivative b (firstPoint p)
  rw [hx] at h₁
  constructor
  · exact h₁.symm
  · have he : deriv (chartFunction b ∘ lineHomeomorph.symm) =ᶠ[𝓝 ((p:Plane) 0)]
        chartFunction (partialD 0 b) ∘ lineHomeomorph.symm := by
      filter_upwards [I.isOpen.mem_nhds p.property.1] with t ht
      let q : ↥(realDomain I) := (realDomainEquiv I).symm ⟨t,ht⟩
      have hqt : lineHomeomorph (q:Line) = t := lineHomeomorph.apply_symm_apply t
      have H := ordinary_derivative b q
      rw [hqt] at H
      change deriv (chartFunction b ∘ lineHomeomorph.symm) t =
        chartFunction (partialD 0 b) (lineHomeomorph.symm t)
      rw [H]
      exact (chart_value_one (partialD 0 b) q).symm
    rw [he.deriv_eq]
    have H := ordinary_derivative (partialD 0 b) (firstPoint p)
    rw [hx] at H
    exact H.symm

omit [Nonempty ↥I] [Nonempty ↥J] in
private theorem realDomain_preconnected (hI : IsPreconnected (I : Set ℝ)) :
    PreconnectedSpace ↥(realDomain I) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  have H := hI.image lineHomeomorph.symm lineHomeomorph.symm.continuous.continuousOn
  convert H using 1
  ext x
  constructor
  · intro hx
    exact ⟨lineHomeomorph x,hx,lineHomeomorph.symm_apply_apply x⟩
  · rintro ⟨t,ht,rfl⟩
    change lineHomeomorph (lineHomeomorph.symm t) ∈ (I : Set ℝ)
    simpa

def realConstant (c : ℝ) : Scalar (realDomain I) :=
  componentScalar (fun _ => c)

omit [Nonempty ↥J] in
private theorem constant_partial (c : ℝ) :
    partialD 0 (realConstant (I := I) c) = 0 := by
  apply (partial_zero_iff_locallyConstant _).mpr
  change IsLocallyConstant (componentFunction (U := realDomain I) (fun _ => c))
  exact componentFunction_locallyConstant _

omit [Nonempty ↥J] in
def affineScalar (c d : ℝ) : Scalar (realDomain I) :=
  realConstant c * xCoord (realDomain I) + realConstant d

omit [Nonempty ↥I] [Nonempty ↥J] in
theorem affineScalar_apply (c d : ℝ) (p : ↥(realDomain I)) :
    affineScalar c d p = c * lineHomeomorph (p : Line) + d := rfl

omit [Nonempty ↥J] in
theorem affineScalar_partial (c d : ℝ) :
    partialD 0 (affineScalar (I := I) c d) = realConstant c := by
  rw [affineScalar,partial_add,partial_mul,constant_partial,xCoord_partial,constant_partial]
  simp

omit [Nonempty ↥J] in
/-- Math Workspace anchor: h-887417eb92aa8a8c
The actual interval function has vanishing second derivative iff it is affine.
No connectedness outside I, extension beyond I, or uniform bound is assumed. -/
theorem second_zero_iff_affine (hI : IsPreconnected (I : Set ℝ)) :
    partialD 0 (partialD 0 b) = 0 ↔ ∃ c d : ℝ, b = affineScalar c d := by
  letI : PreconnectedSpace ↥(realDomain I) := realDomain_preconnected hI
  constructor
  · intro h
    let p₀ : ↥(realDomain I) := Classical.choice inferInstance
    let c : ℝ := partialD 0 b p₀
    have hconst : partialD 0 b = realConstant c := by
      apply ContMDiffMap.ext
      intro p
      exact ((partial_zero_iff_locallyConstant _).mp h).apply_eq_of_preconnectedSpace p p₀
    let f : Scalar (realDomain I) := b - affineScalar c 0
    have hf : partialD 0 f = 0 := by
      change partialLinear (U := realDomain I) 0 (b-affineScalar c 0) = 0
      rw [map_sub]
      change partialD 0 b - partialD 0 (affineScalar c 0) = 0
      rw [hconst,affineScalar_partial,sub_self]
    let d : ℝ := f p₀
    have H : ∀ p, f p = d := fun p =>
      ((partial_zero_iff_locallyConstant _).mp hf).apply_eq_of_preconnectedSpace p p₀
    refine ⟨c,d,?_⟩
    apply ContMDiffMap.ext
    intro p
    rw [affineScalar_apply]
    have h' := H p
    change b p - affineScalar c 0 p = d at h'
    rw [affineScalar_apply,add_zero] at h'
    linarith
  · rintro ⟨c,d,rfl⟩
    rw [affineScalar_partial,constant_partial]

/-- Math Workspace anchor: h-887417eb92aa8a8c
Complete classification of the source metric with zero curvature: the
genuine positive C∞ interval function is affine and positive throughout I. -/
theorem warp_flat_iff_affine (hI : IsPreconnected (I : Set ℝ)) :
    Flat (warpNabla (J := J) b hb) ↔ ∃ c d : ℝ, ∀ p : ↥(realDomain I),
      b p = c * lineHomeomorph (p : Line) + d ∧ 0 < c * lineHomeomorph (p : Line) + d := by
  rw [warp_flat_iff,second_zero_iff_affine b hI]
  constructor
  · rintro ⟨c,d,h⟩
    refine ⟨c,d,fun p => ⟨?_,?_⟩⟩
    · rw [h,affineScalar_apply]
    · simpa only [h,affineScalar_apply] using hb p
  · rintro ⟨c,d,h⟩
    refine ⟨c,d,?_⟩
    apply ContMDiffMap.ext
    intro p
    rw [affineScalar_apply]
    exact (h p).1

/-- Math Workspace anchor: h-887417eb92aa8a8c
On the entire real line, the positive affine functions are precisely the
strictly positive constants. In particular no nonzero slopes are permitted. -/
theorem warp_flat_full_real (hI : I = ⊤) :
    Flat (warpNabla (J := J) b hb) ↔ ∃ d : ℝ, 0<d ∧ ∀ p, b p=d := by
  have hconn : IsPreconnected (I : Set ℝ) := by
    rw [hI]
    exact isPreconnected_univ
  rw [warp_flat_iff_affine b hb hconn]
  constructor
  · rintro ⟨c,d,h⟩
    have hc : c=0 := by
      by_contra hne
      let t : ℝ := (-d-1)/c
      let p : ↥(realDomain I) := (realDomainEquiv I).symm ⟨t,by rw [hI]; trivial⟩
      have hpt : lineHomeomorph (p:Line)=t := lineHomeomorph.apply_symm_apply t
      have hp := (h p).2
      rw [hpt] at hp
      have ht : c*t+d = -1 := by
        dsimp only [t]
        field_simp [hne]
        ring
      rw [ht] at hp
      linarith
    let p₀ : ↥(realDomain I) := Classical.choice inferInstance
    refine ⟨d,?_,fun p => ?_⟩
    · simpa [hc] using (h p₀).2
    · simpa [hc] using (h p).1
  · rintro ⟨d,hd,h⟩
    refine ⟨0,d,fun p => ?_⟩
    simpa using And.intro (h p) hd

end
end MathLibrary.DifferentialGeometry.WarpedCoordinate
