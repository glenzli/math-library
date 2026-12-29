import MathLibrary.DifferentialGeometry.PolarMetrics
import MathLibrary.DifferentialGeometry.OneFormPullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace MathLibrary.DifferentialGeometry.PuncturedConeMetric
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace
open scoped Topology ContDiff Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]
private theorem point_eta (p : Plane) : planePoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp [point_x,point_y]

private noncomputable def pr0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
private noncomputable def pr1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

/-- The actual open submanifold of Euclidean plane, with its inherited atlas. -/
def puncturedDomain : Opens Plane := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

abbrev Punctured := ↥puncturedDomain

private theorem point_ne_zero (p : Punctured) : (p : Plane) ≠ 0 := p.property

private theorem plane_nonzero_sq {p : Plane} (hp : p ≠ 0) : 0 < (p 0)^2+(p 1)^2 := by
  by_contra! h
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  apply hp
  ext i
  fin_cases i <;> assumption

noncomputable def eastPoint : Punctured := ⟨planePoint 1 0,by
  intro h
  have H := congrArg (fun p : Plane => p 0) h
  norm_num [point_x] at H⟩

/-- The actual Cartesian coordinate chart of the open submanifold. -/
noncomputable def puncturedChart : OpenPartialHomeomorph Punctured Plane :=
  chartAt Plane eastPoint

theorem punctured_chart_mem : puncturedChart ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured :=
  chart_mem_maximalAtlas eastPoint

theorem punctured_chart_source (p : Punctured) : p ∈ puncturedChart.source := by
  change p ∈ (xyChart.subtypeRestr ⟨eastPoint⟩).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact xy_source p

@[simp] theorem punctured_chart_forward (p : Punctured) : puncturedChart p = (p : Plane) := rfl

theorem punctured_chart_target (x : Plane) : x ∈ puncturedChart.target ↔ x ≠ 0 := by
  change x ∈ (xyChart.subtypeRestr ⟨eastPoint⟩).target ↔ x ≠ 0
  rw [OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_target]
  change x ∈ univ ∩ _ ↔ _
  simp [xyChart,Opens.openPartialHomeomorphSubtypeCoe_target,puncturedDomain]

/-- Math Workspace anchor: h-697db4aad4cf0e30
The open submanifold's actual inclusion and its inverse Cartesian chart. -/
def embed (p : Punctured) : Plane := p.val

theorem embed_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ embed :=
  contMDiff_subtype_val

theorem embed_chart_inverse {x : Plane} (hx : x ∈ puncturedChart.target) :
    embed (puncturedChart.symm x) = x := puncturedChart.right_inv hx

/-- The genuine radial function on the Euclidean plane, and its restriction. -/
noncomputable def radius (p : Plane) : ℝ := Real.sqrt ((p 0)^2+(p 1)^2)

noncomputable def radial (p : Punctured) : ℝ := radius (p : Plane)

theorem radial_pos (p : Punctured) : 0 < radial p := Real.sqrt_pos_of_pos (plane_nonzero_sq (point_ne_zero p))

theorem radial_sq (p : Punctured) : radial p^2 = ((p : Plane) 0)^2+((p : Plane) 1)^2 :=
  Real.sq_sqrt (plane_nonzero_sq (point_ne_zero p)).le

theorem radius_smooth : ContDiffOn ℝ ∞ radius (puncturedDomain : Set Plane) := by
  apply ((pr0.contDiff.pow 2).add (pr1.contDiff.pow 2)).contDiffOn.sqrt
  intro p hp
  exact (plane_nonzero_sq hp).ne'

/-- Math Workspace anchor: h-697db4aad4cf0e30 -/
theorem radial_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,ℝ)) ∞ radial := by
  rw [← contMDiffOn_univ]
  exact radius_smooth.contMDiffOn.comp embed_smooth.contMDiffOn (fun p _ => p.property)

/-- Math Workspace anchor: h-697db4aad4cf0e30
Genuine Fréchet derivative of the radial function on the ambient punctured set. -/
theorem radius_fderiv {p : Plane} (hp : p ≠ 0) (w : Plane) :
    fderiv ℝ radius p w = (p 0*w 0+p 1*w 1)/radius p := by
  have H0 := (pr0.hasFDerivAt (x := p)).pow 2
  have H1 := (pr1.hasFDerivAt (x := p)).pow 2
  have H := (Real.hasDerivAt_sqrt (plane_nonzero_sq hp).ne').comp_hasFDerivAt p (H0.add H1)
  have HE : radius = (fun x => Real.sqrt x) ∘ ((fun x : Plane => (pr0 x)^2)+(fun x : Plane => (pr1 x)^2)) := by rfl
  rw [HE,H.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,nsmul_eq_mul,
    Nat.cast_ofNat,show (2-1:ℕ)=1 by decide,pow_one,smul_eq_mul]
  change (1/(2*radius p))*(2*p 0*w 0+2*p 1*w 1) = (p 0*w 0+p 1*w 1)/radius p
  ring

/-- The actual differential of r on the genuine punctured-plane curve-class
tangent spaces. -/
noncomputable def radialDf (p : Punctured) : Cotangent Plane p :=
  dFunction radial radial_smooth p

/-- The Euclidean metric pulled back by the actual open inclusion. -/
noncomputable def inducedEuclidean : BilinField (ι := Fin 2) (M := Punctured) :=
  fun p => (euclideanField (p : Plane)).comp
    (differential embed embed_smooth) (differential embed embed_smooth)

/-- Math Workspace anchor: h-697db4aad4cf0e30
One global bilinear tensor on the actual punctured plane: 4gᴱ−3(dr)². -/
noncomputable def coneField : BilinField (ι := Fin 2) (M := Punctured) :=
  fun p => (4:ℝ) • inducedEuclidean p - (3:ℝ) • (radialDf p).smulRight (radialDf p)

theorem cone_reading (p : Punctured) (v w : Tangent Plane p) :
    coneField p v w = 4*inducedEuclidean p v w-3*(radialDf p v*radialDf p w) := by
  simp [coneField,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul]

/-- Math Workspace anchor: h-697db4aad4cf0e30
The inclusion sends genuine Cartesian tangent class components to themselves. -/
theorem inclusion_cartesian (p : Punctured) (v : Tangent Plane p) :
    coordinateLinearEquiv xy_mem (xy_source (p : Plane)) (differential embed embed_smooth v) =
      coordinateLinearEquiv punctured_chart_mem (punctured_chart_source p) v := by
  have H := differential_linear_coordinate_formula embed_smooth punctured_chart_mem (punctured_chart_source p)
    xy_mem (xy_source (embed p)) v
  have HE : (xyChart ∘ embed ∘ puncturedChart.symm) =ᶠ[𝓝 (puncturedChart p)] (id : Plane → Plane) := by
    filter_upwards [puncturedChart.open_target.mem_nhds (puncturedChart.map_source (punctured_chart_source p))] with x hx
    exact embed_chart_inverse hx
  change coordinateLinearEquiv xy_mem (xy_source (embed p)) (differential embed embed_smooth v) =
    fderiv ℝ (xyChart ∘ embed ∘ puncturedChart.symm) (puncturedChart p)
      (coordinateLinearEquiv punctured_chart_mem (punctured_chart_source p) v) at H
  rw [HE.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply] at H
  exact H

/-- Math Workspace anchor: h-697db4aad4cf0e30 -/
theorem radial_cartesian (p : Punctured) (v : Tangent Plane p) :
    radialDf p v =
      ((p : Plane) 0 * dx punctured_chart_mem (punctured_chart_source p) 0 v +
      (p : Plane) 1 * dx punctured_chart_mem (punctured_chart_source p) 1 v)/radial p := by
  have H := localDf_coordinate (radial_smooth p) punctured_chart_mem (punctured_chart_source p) v
  have HE : (radial ∘ puncturedChart.symm) =ᶠ[𝓝 (puncturedChart p)] radius := by
    filter_upwards [puncturedChart.open_target.mem_nhds (puncturedChart.map_source (punctured_chart_source p))] with x hx
    exact congrArg radius (embed_chart_inverse hx)
  change radialDf p v = _ at H
  rw [HE.fderiv_eq,punctured_chart_forward,radius_fderiv (point_ne_zero p)] at H
  simpa only [dx_component,radial] using H

/-- Math Workspace anchor: h-697db4aad4cf0e30
The Euclidean pullback is the actual ordinary dot product in Cartesian components. -/
theorem induced_cartesian (p : Punctured) (v w : Tangent Plane p) :
    inducedEuclidean p v w =
      dx punctured_chart_mem (punctured_chart_source p) 0 v * dx punctured_chart_mem (punctured_chart_source p) 0 w +
      dx punctured_chart_mem (punctured_chart_source p) 1 v * dx punctured_chart_mem (punctured_chart_source p) 1 w := by
  change euclideanField (p : Plane) (differential embed embed_smooth v)
    (differential embed embed_smooth w) = _
  rw [euclidean_reading]
  simp only [dx0,dy1,dx_component,inclusion_cartesian]

/-- Math Workspace anchor: h-697db4aad4cf0e30
The global form is symmetric and strictly positive, using Cauchy–Schwarz in
its exact two-dimensional coordinate form. -/
theorem cone_positive (p : Punctured) (v : Tangent Plane p) (hv : v ≠ 0) : 0 < coneField p v v := by
  let a := dx punctured_chart_mem (punctured_chart_source p) 0 v
  let b := dx punctured_chart_mem (punctured_chart_source p) 1 v
  let x := (p : Plane) 0
  let y := (p : Plane) 1
  have Hn : 0 < a^2+b^2 := by
    by_contra! Hn
    have Ha : a = 0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    have Hb : b = 0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    apply hv
    apply (coordinateLinearEquiv punctured_chart_mem (punctured_chart_source p)).injective
    ext i
    fin_cases i
    · simpa [a,dx_component] using Ha
    · simpa [b,dx_component] using Hb
  have Hcs : (x*a+y*b)^2 ≤ radial p^2*(a^2+b^2) := by
    have H := radial_sq p
    change radial p^2=x^2+y^2 at H
    rw [H]
    nlinarith [sq_nonneg (x*b-y*a)]
  have Hdr : ((x*a+y*b)/radial p)^2 ≤ a^2+b^2 := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos (radial_pos p))]
    simpa [mul_comm] using Hcs
  rw [cone_reading,induced_cartesian,radial_cartesian]
  change 0 < 4*(a*a+b*b)-3*((x*a+y*b)/radial p*((x*a+y*b)/radial p))
  nlinarith

theorem cone_symmetric (p : Punctured) (v w : Tangent Plane p) :
    coneField p v w = coneField p w v := by
  rw [cone_reading,cone_reading,induced_cartesian,induced_cartesian]
  ring


/-- Math Workspace anchor: h-697db4aad4cf0e30
The exact cone tensor coefficients in any legitimate chart, computed using
actual ambient inclusion and true radial function derivatives. -/
theorem cone_coeff {e : OpenPartialHomeomorph Punctured Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured) {p : Punctured} (hp : p ∈ e.source)
    (i j : Fin 2) :
    let A := fderiv ℝ (embed ∘ e.symm) (e p)
    let Dr := fderiv ℝ (radial ∘ e.symm) (e p)
    matrixOf (coneField p) he hp i j =
      4*(A (EuclideanSpace.basisFun (Fin 2) ℝ i) 0 * A (EuclideanSpace.basisFun (Fin 2) ℝ j) 0 +
         A (EuclideanSpace.basisFun (Fin 2) ℝ i) 1 * A (EuclideanSpace.basisFun (Fin 2) ℝ j) 1) -
      3*(Dr (EuclideanSpace.basisFun (Fin 2) ℝ i) * Dr (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  intro A Dr
  have HA (k : Fin 2) :
      coordinateLinearEquiv xy_mem (xy_source (p : Plane))
        (differential embed embed_smooth (coordBasis he hp k)) = A (EuclideanSpace.basisFun (Fin 2) ℝ k) := by
    have H := differential_linear_coordinate_formula embed_smooth he hp xy_mem
      (xy_source (embed p)) (coordBasis he hp k)
    rw [coordBasis_component] at H
    exact H
  have HD (k : Fin 2) : radialDf p (coordBasis he hp k) = Dr (EuclideanSpace.basisFun (Fin 2) ℝ k) := by
    have H := localDf_coordinate (radial_smooth p) he hp (coordBasis he hp k)
    rw [coordBasis_component] at H
    exact H
  rw [matrix_apply,cone_reading,HD i,HD j]
  change 4*euclideanField (p : Plane) (differential embed embed_smooth (coordBasis he hp i))
      (differential embed embed_smooth (coordBasis he hp j)) - _ = _
  rw [euclidean_reading]
  simp only [dx0,dy1,dx_component,HA i,HA j]

/-- Math Workspace anchor: h-697db4aad4cf0e30
The global tensor is smooth in every legitimate chart, including those whose
polar angles cross a chosen branch cut in other charts. -/
theorem cone_smooth : SmoothBilinField coneField := by
  intro e he
  apply (smooth_chart_iff _ he).mpr
  intro i j
  have HF : ContDiffOn ℝ ∞ (embed ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (embed_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have HR : ContDiffOn ℝ ∞ (radial ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (radial_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have HAD := HF.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have HRD := HR.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  let A : Plane → Fin 2 → Fin 2 → ℝ := fun x a b =>
    fderiv ℝ (embed ∘ e.symm) x (EuclideanSpace.basisFun (Fin 2) ℝ b) a
  let Dr : Plane → Fin 2 → ℝ := fun x b =>
    fderiv ℝ (radial ∘ e.symm) x (EuclideanSpace.basisFun (Fin 2) ℝ b)
  have HA (a b : Fin 2) : ContDiffOn ℝ ∞ (fun x => A x a b) e.target := by
    let proj : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) a
    exact proj.contDiff.comp_contDiffOn (HAD.clm_apply contDiffOn_const)
  have HD (b : Fin 2) : ContDiffOn ℝ ∞ (fun x => Dr x b) e.target :=
    HRD.clm_apply contDiffOn_const
  have HS : ContDiffOn ℝ ∞ (fun x =>
    4*(A x 0 i*A x 0 j+A x 1 i*A x 1 j)-3*(Dr x i*Dr x j)) e.target :=
    (contDiffOn_const.mul (((HA 0 i).mul (HA 0 j)).add ((HA 1 i).mul (HA 1 j)))).sub
      (contDiffOn_const.mul ((HD i).mul (HD j)))
  apply HS.congr
  intro x hx
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hx
  have Hx : e p = x := e.right_inv hx
  have H := chartCoeff_at coneField he hp i j
  rw [cone_coeff he hp,Hx] at H
  exact H

/-- Math Workspace anchor: h-697db4aad4cf0e30
The actual punctured plane has a globally defined smooth positive metric. -/
noncomputable def coneMetric : RiemannianMetric (ι := Fin 2) (M := Punctured) where
  bilinear := coneField
  symmetric := cone_symmetric
  positive := cone_positive
  smooth := cone_smooth

private theorem radius_polar (q : Plane) (hq : 0 < q 0) : radius (polarInverse q) = q 0 := by
  have H : (q 0 * Real.cos (q 1))^2+(q 0*Real.sin (q 1))^2 = (q 0)^2 := by
    calc
      _ = (q 0)^2 * (Real.cos (q 1)^2+Real.sin (q 1)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]
  simp only [radius,polarInverse,point_x,point_y,H,Real.sqrt_sq hq.le]

/-- Math Workspace anchor: h-697db4aad4cf0e30
For every legitimate local polar chart with true positive radius and literal
Cartesian inverse (r cos θ,r sin θ), the same global tensor has the required
diagonal matrix. No choice of a privileged angular branch occurs. -/
theorem cone_polar_matrix {e : OpenPartialHomeomorph Punctured Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured)
    (H : EqOn (embed ∘ e.symm) polarInverse e.target)
    (Hpos : ∀ q ∈ e.target, 0 < q 0)
    {p : Punctured} (hp : p ∈ e.source) :
    matrixOf (coneMetric.bilinear p) he hp = Matrix.diagonal ![1,4*(e p 0)^2] := by
  have HE : embed ∘ e.symm =ᶠ[𝓝 (e p)] polarInverse := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with q hq
    exact H hq
  have HR : radial ∘ e.symm =ᶠ[𝓝 (e p)] ⇑pr0 := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with q hq
    change radius (embed (e.symm q)) = q 0
    have Hq := H hq
    change embed (e.symm q) = polarInverse q at Hq
    rw [Hq,radius_polar q (Hpos q hq)]
  ext i j
  change matrixOf (coneField p) he hp i j = _
  rw [cone_coeff he hp]
  dsimp only
  rw [HE.fderiv_eq,HR.fderiv_eq,pr0.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [polar_inverse_derivative,pr0,EuclideanSpace.basisFun_apply,point_x,point_y] <;>
    nlinarith [Real.cos_sq_add_sin_sq (e p 1)]

/-- Math Workspace anchor: h-697db4aad4cf0e30
The literal covector tensor readings in all local polar charts coincide with
the given (dr)²+4r²(dθ)² expression on the same genuine tangents. -/
theorem cone_polar_reading {e : OpenPartialHomeomorph Punctured Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured)
    (H : EqOn (embed ∘ e.symm) polarInverse e.target)
    (Hpos : ∀ q ∈ e.target, 0 < q 0)
    {p : Punctured} (hp : p ∈ e.source) (v w : Tangent Plane p) :
    coneMetric.bilinear p v w = dx he hp 0 v * dx he hp 0 w +
      4*(e p 0)^2 * (dx he hp 1 v * dx he hp 1 w) := by
  rw [tensor_expansion _ he hp,cone_polar_matrix he H Hpos hp]
  simp [Fin.sum_univ_two,Matrix.diagonal_apply]


/- The construction below verifies coverage by true local polar charts, in
addition to the preceding assertion for every legitimate polar chart. -/

noncomputable def rotateMap (a : ℝ) (p : Plane) : Plane :=
  planePoint (Real.cos a*p 0-Real.sin a*p 1) (Real.sin a*p 0+Real.cos a*p 1)

private theorem rotate_smooth (a : ℝ) : ContDiff ℝ ∞ (rotateMap a) :=
  (((contDiff_const.mul pr0.contDiff).sub (contDiff_const.mul pr1.contDiff)).smul_const _).add
    (((contDiff_const.mul pr0.contDiff).add (contDiff_const.mul pr1.contDiff)).smul_const _)

private theorem rotate_inverse (a : ℝ) (p : Plane) : rotateMap (-a) (rotateMap a p) = p := by
  rw [← point_eta p]
  simp only [rotateMap,point_x,point_y,Real.cos_neg,Real.sin_neg]
  congr 1 <;> nlinarith [show (Real.cos a^2+Real.sin a^2)*p 0=p 0 by rw [Real.cos_sq_add_sin_sq,one_mul],
    show (Real.cos a^2+Real.sin a^2)*p 1=p 1 by rw [Real.cos_sq_add_sin_sq,one_mul]]

noncomputable def rotateChart (a : ℝ) : OpenPartialHomeomorph Plane Plane where
  toFun := rotateMap a
  invFun := rotateMap (-a)
  source := univ
  target := univ
  map_source' := mapsTo_univ _ _
  map_target' := mapsTo_univ _ _
  left_inv' p _ := rotate_inverse a p
  right_inv' p _ := by simpa using rotate_inverse (-a) p
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (rotate_smooth a).continuous.continuousOn
  continuousOn_invFun := (rotate_smooth (-a)).continuous.continuousOn

private theorem rotate_groupoid (a : ℝ) : rotateChart a ∈ contDiffGroupoid ∞ (𝓘(ℝ,Plane)) := by
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm]
  simpa [rotateChart] using And.intro (rotate_smooth a).contDiffOn (rotate_smooth (-a)).contDiffOn

noncomputable def shiftMap (a : ℝ) (p : Plane) : Plane := planePoint (p 0) (p 1+a)

private theorem shift_smooth (a : ℝ) : ContDiff ℝ ∞ (shiftMap a) :=
  (pr0.contDiff.smul_const _).add ((pr1.contDiff.add contDiff_const).smul_const _)

private theorem shift_inverse (a : ℝ) (p : Plane) : shiftMap (-a) (shiftMap a p) = p := by
  simp only [shiftMap,point_x,point_y,add_neg_cancel_right,point_eta]

noncomputable def shiftChart (a : ℝ) : OpenPartialHomeomorph Plane Plane where
  toFun := shiftMap a
  invFun := shiftMap (-a)
  source := univ
  target := univ
  map_source' := mapsTo_univ _ _
  map_target' := mapsTo_univ _ _
  left_inv' p _ := shift_inverse a p
  right_inv' p _ := by simpa using shift_inverse (-a) p
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (shift_smooth a).continuous.continuousOn
  continuousOn_invFun := (shift_smooth (-a)).continuous.continuousOn

private theorem shift_groupoid (a : ℝ) : shiftChart a ∈ contDiffGroupoid ∞ (𝓘(ℝ,Plane)) := by
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm]
  simpa [shiftChart] using And.intro (shift_smooth a).contDiffOn (shift_smooth (-a)).contDiffOn

private theorem polar_groupoid : polarChart ∈ contDiffGroupoid ∞ (𝓘(ℝ,Plane)) := by
  have H := compatible_of_mem_maximalAtlas xy_mem polar_mem
  simpa [xyChart] using H

private theorem trans_mem {e : OpenPartialHomeomorph Punctured Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured)
    {f : OpenPartialHomeomorph Plane Plane} (hf : f ∈ contDiffGroupoid ∞ (𝓘(ℝ,Plane))) :
    e.trans f ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured := by
  let G := contDiffGroupoid ∞ (𝓘(ℝ,Plane))
  change e.trans f ∈ G.maximalAtlas Punctured
  intro e' h
  have he' := G.subset_maximalAtlas h
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm hf) (G.compatible_of_mem_maximalAtlas he he')
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.compatible_of_mem_maximalAtlas he' he) hf

/-- A true polar chart with its angular branch centred at a. -/
noncomputable def concretePolarChart (a : ℝ) : OpenPartialHomeomorph Punctured Plane :=
  ((puncturedChart.trans (rotateChart (-a))).trans polarChart).trans (shiftChart a)

/-- Math Workspace anchor: h-697db4aad4cf0e30 -/
theorem concretePolar_mem (a : ℝ) :
    concretePolarChart a ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Punctured :=
  trans_mem (trans_mem (trans_mem punctured_chart_mem (rotate_groupoid (-a))) polar_groupoid) (shift_groupoid a)

/-- Math Workspace anchor: h-697db4aad4cf0e30 -/
theorem concretePolar_positive (a : ℝ) (q : Plane) (hq : q ∈ (concretePolarChart a).target) :
    0 < q 0 := by
  have H : (shiftChart a).symm q ∈ polarChart.target := hq.2.1
  change 0 < shiftMap (-a) q 0 ∧ _ at H
  simpa [shiftMap,point_x] using H.1

/-- Math Workspace anchor: h-697db4aad4cf0e30
All these genuine covering charts have exactly the original polar inverse. -/
theorem concretePolar_inverse (a : ℝ) :
    EqOn (embed ∘ (concretePolarChart a).symm) polarInverse (concretePolarChart a).target := by
  intro q hq
  have HP : (rotateChart (-a)).symm (polarChart.symm ((shiftChart a).symm q)) ∈ puncturedChart.target :=
    hq.2.2.2
  change embed (puncturedChart.symm ((rotateChart (-a)).symm (polarChart.symm ((shiftChart a).symm q)))) = _
  rw [embed_chart_inverse HP]
  change rotateMap (-(-a)) (polarInverse (shiftMap (-a) q)) = polarInverse q
  simp only [neg_neg,rotateMap,polarInverse,shiftMap,point_x,point_y,Real.cos_add,Real.sin_add,
    Real.cos_neg,Real.sin_neg]
  congr 1 <;>
    nlinarith [show (Real.cos a^2+Real.sin a^2)*(q 0*Real.cos (q 1))=q 0*Real.cos (q 1) by
      rw [Real.cos_sq_add_sin_sq,one_mul],
      show (Real.cos a^2+Real.sin a^2)*(q 0*Real.sin (q 1))=q 0*Real.sin (q 1) by
      rw [Real.cos_sq_add_sin_sq,one_mul]]

private theorem concretePolar_source_of (a : ℝ) (p : Punctured)
    (H : 0 < rotateMap (-a) (p : Plane) 0) : p ∈ (concretePolarChart a).source :=
  ⟨⟨⟨punctured_chart_source p,mem_univ _⟩,H⟩,mem_univ _⟩

/-- Math Workspace anchor: h-697db4aad4cf0e30
Actual local polar charts cover the full genuine punctured plane. -/
theorem polar_coverage (p : Punctured) :
    ∃ a : ℝ, p ∈ (concretePolarChart a).source := by
  rcases lt_trichotomy ((p : Plane) 0) 0 with Hx | Hx | Hx
  · refine ⟨Real.pi,concretePolar_source_of _ _ ?_⟩
    simp [rotateMap,point_x]
    linarith
  · rcases lt_trichotomy ((p : Plane) 1) 0 with Hy | Hy | Hy
    · refine ⟨-(Real.pi/2),concretePolar_source_of _ _ ?_⟩
      simpa [rotateMap,point_x] using neg_pos.mpr Hy
    · exfalso
      apply point_ne_zero p
      ext i
      fin_cases i <;> assumption
    · refine ⟨Real.pi/2,concretePolar_source_of _ _ ?_⟩
      simpa [rotateMap,point_x,neg_div] using Hy
  · exact ⟨0,concretePolar_source_of _ _ (by simpa [rotateMap,point_x] using Hx)⟩

/-- Math Workspace anchor: h-697db4aad4cf0e30
Every point lies in a legitimate polar chart with the common metric. -/
theorem concrete_polar_matrix (a : ℝ) {p : Punctured} (hp : p ∈ (concretePolarChart a).source) :
    matrixOf (coneMetric.bilinear p) (concretePolar_mem a) hp =
      Matrix.diagonal ![1,4*(concretePolarChart a p 0)^2] :=
  cone_polar_matrix (concretePolar_mem a) (concretePolar_inverse a) (concretePolar_positive a) hp


/-- Math Workspace anchor: h-697db4aad4cf0e30
The exact Cartesian coefficient b(∂x,∂x) on the true punctured submanifold. -/
theorem cone_cartesian_xCoeff (p : Punctured) :
    matrixOf (coneMetric.bilinear p) punctured_chart_mem (punctured_chart_source p) 0 0 =
      4-3*((p : Plane) 0)^2/(((p : Plane) 0)^2+((p : Plane) 1)^2) := by
  rw [matrix_apply]
  change coneField p _ _ = _
  rw [cone_reading,induced_cartesian,radial_cartesian]
  simp [dx_on_basis]
  rw [show ((p : Plane) 0/radial p)*((p : Plane) 0/radial p) =
    ((p : Plane) 0/radial p)^2 by ring,div_pow,radial_sq]
  ring

/-- The actual continuous-field condition in local tangent coordinates,
analogous to the previously established smooth-field condition. -/
def ContinuousBilinField (B : BilinField (ι := Fin 2) (M := Plane)) : Prop :=
  ∀ (e : OpenPartialHomeomorph Plane Plane)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane),
    ContinuousOn (chartValue B he) (pairDomain e)

/-- A genuine continuous bilinear field on the whole plane in particular has
continuous Cartesian coefficient b(∂x,∂x). -/
theorem continuous_cartesian_xCoeff (B : BilinField (ι := Fin 2) (M := Plane))
    (h : ContinuousBilinField B) :
    Continuous (fun p : Plane => matrixOf (B p) xy_mem (xy_source p) 0 0) := by
  let A : Plane → Plane × Plane × Plane :=
    fun p => (p,EuclideanSpace.basisFun (Fin 2) ℝ 0,EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have HA : Continuous A := continuous_id.prodMk continuous_const
  have H : Continuous (chartValue B xy_mem ∘ A) := by
    apply continuousOn_univ.mp
    exact (h xyChart xy_mem).comp HA.continuousOn (fun _ _ => mem_univ _)
  have HE : chartValue B xy_mem ∘ A = fun p : Plane => matrixOf (B p) xy_mem (xy_source p) 0 0 := by
    funext p
    change chartValue B xy_mem (p,EuclideanSpace.basisFun (Fin 2) ℝ 0,
      EuclideanSpace.basisFun (Fin 2) ℝ 0) = _
    rw [chartValue_on_basis B xy_mem (show p ∈ xyChart.target from mem_univ _) 0 0]
    exact chartCoeff_at B xy_mem (xy_source p) 0 0
  rwa [← HE]

/-- Actual comparison of an ambient extension with the genuine punctured
metric using the inclusion differential on every pair of tangent vectors. -/
def ExtendsCone (B : BilinField (ι := Fin 2) (M := Plane)) : Prop :=
  ∀ p : Punctured, ∀ v w : Tangent Plane p,
    B (p : Plane) (differential embed embed_smooth v) (differential embed embed_smooth w) =
      coneMetric.bilinear p v w

private theorem inclusion_cartesian_basis (p : Punctured) (i : Fin 2) :
    differential embed embed_smooth (coordBasis punctured_chart_mem (punctured_chart_source p) i) =
      coordBasis xy_mem (xy_source (p : Plane)) i := by
  apply (coordinateLinearEquiv xy_mem (xy_source (p : Plane))).injective
  rw [inclusion_cartesian,coordBasis_component,coordBasis_component]

/-- Math Workspace anchor: h-697db4aad4cf0e30
Any genuine extension, if it existed, would have the exact Cartesian
coefficient from the source on every nonorigin point. -/
theorem extension_coeff_formula (B : BilinField (ι := Fin 2) (M := Plane))
    (H : ExtendsCone B) (p : Punctured) :
    matrixOf (B (p : Plane)) xy_mem (xy_source (p : Plane)) 0 0 =
      4-3*((p : Plane) 0)^2/(((p : Plane) 0)^2+((p : Plane) 1)^2) := by
  have H' := H p (coordBasis punctured_chart_mem (punctured_chart_source p) 0)
    (coordBasis punctured_chart_mem (punctured_chart_source p) 0)
  rw [inclusion_cartesian_basis] at H'
  rw [matrix_apply,← cone_cartesian_xCoeff p,matrix_apply]
  exact H'

/-- Math Workspace anchor: h-697db4aad4cf0e30
The literal two axis limits of the exact Cartesian coefficient are 1 and 4. -/
theorem cone_axis_coefficients (t : ℝ) (ht : t ≠ 0) :
    let px : Punctured := ⟨planePoint t 0,by
      intro h
      have H := congrArg (fun p : Plane => p 0) h
      exact ht (by simpa [point_x] using H)⟩
    let py : Punctured := ⟨planePoint 0 t,by
      intro h
      have H := congrArg (fun p : Plane => p 1) h
      exact ht (by simpa [point_y] using H)⟩
    matrixOf (coneMetric.bilinear px) punctured_chart_mem (punctured_chart_source px) 0 0 = 1 ∧
      matrixOf (coneMetric.bilinear py) punctured_chart_mem (punctured_chart_source py) 0 0 = 4 := by
  dsimp only
  rw [cone_cartesian_xCoeff,cone_cartesian_xCoeff]
  simp only [point_x,point_y,show (0:ℝ)^2=0 by norm_num,add_zero,zero_add,mul_zero,zero_div,sub_zero,and_true]
  rw [mul_div_assoc,div_self (pow_ne_zero _ ht)]
  norm_num

/-- Math Workspace anchor: h-697db4aad4cf0e30
No continuous scalar function on the real plane can equal the indicated
Cartesian coefficient on the whole punctured plane. The contradiction uses
the actual two coordinate-axis approaches to the same origin. -/
theorem no_scalar_extension (f : Plane → ℝ) (Hf : Continuous f)
    (H : ∀ p : Punctured, f (p : Plane) =
      4-3*((p : Plane) 0)^2/(((p : Plane) 0)^2+((p : Plane) 1)^2)) : False := by
  have Hx : ∀ᶠ t in 𝓝[>] (0:ℝ), f (planePoint t 0) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < t := ht
    let p : Punctured := ⟨planePoint t 0,by
      intro h
      have H0 := congrArg (fun q : Plane => q 0) h
      exact hpos.ne' (by simpa [point_x] using H0)⟩
    have H' := H p
    change f (planePoint t 0) = 4-3*(planePoint t 0 0)^2/
      ((planePoint t 0 0)^2+(planePoint t 0 1)^2) at H'
    simp only [point_x,point_y,show (0:ℝ)^2=0 by norm_num,add_zero,mul_div_assoc,
      div_self (pow_ne_zero _ hpos.ne')] at H'
    norm_num at H'
    exact H'
  have Hy : ∀ᶠ t in 𝓝[>] (0:ℝ), f (planePoint 0 t) = 4 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < t := ht
    let p : Punctured := ⟨planePoint 0 t,by
      intro h
      have H0 := congrArg (fun q : Plane => q 1) h
      exact hpos.ne' (by simpa [point_y] using H0)⟩
    have H' := H p
    change f (planePoint 0 t) = 4-3*(planePoint 0 t 0)^2/
      ((planePoint 0 t 0)^2+(planePoint 0 t 1)^2) at H'
    simpa [point_x,point_y] using H'
  have HCx : Continuous (fun t : ℝ => planePoint t 0) :=
    (continuous_id.smul continuous_const).add (continuous_const.smul continuous_const)
  have HCy : Continuous (fun t : ℝ => planePoint 0 t) :=
    (continuous_const.smul continuous_const).add (continuous_id.smul continuous_const)
  have Htx : Tendsto (fun t : ℝ => f (planePoint t 0)) (𝓝[>] 0) (𝓝 (f (planePoint 0 0))) :=
    (Hf.comp HCx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Hty : Tendsto (fun t : ℝ => f (planePoint 0 t)) (𝓝[>] 0) (𝓝 (f (planePoint 0 0))) :=
    (Hf.comp HCy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have H1 : f (planePoint 0 0) = 1 :=
    tendsto_nhds_unique_of_eventuallyEq Htx (tendsto_const_nhds (x := (1:ℝ))) Hx
  have H4 : f (planePoint 0 0) = 4 :=
    tendsto_nhds_unique_of_eventuallyEq Hty (tendsto_const_nhds (x := (4:ℝ))) Hy
  linarith

/-- Math Workspace anchor: h-697db4aad4cf0e30
The actual metric admits no continuous ambient bilinear-form field extension,
even without positive definiteness or smoothness of a prospective extension. -/
theorem cone_no_continuous_extension :
    ¬ ∃ B : BilinField (ι := Fin 2) (M := Plane), ContinuousBilinField B ∧ ExtendsCone B := by
  rintro ⟨B,hB,hext⟩
  exact no_scalar_extension (fun p => matrixOf (B p) xy_mem (xy_source p) 0 0)
    (continuous_cartesian_xCoeff B hB) (extension_coeff_formula B hext)

/-- Math Workspace anchor: h-697db4aad4cf0e30
In particular no globally smooth Riemannian metric can extend it. -/
theorem cone_no_metric_extension :
    ¬ ∃ g : RiemannianMetric (ι := Fin 2) (M := Plane), ExtendsCone g.bilinear := by
  rintro ⟨g,hg⟩
  exact cone_no_continuous_extension ⟨g.bilinear,(fun e he => (g.smooth e he).continuousOn),hg⟩

end MathLibrary.DifferentialGeometry.PuncturedConeMetric
