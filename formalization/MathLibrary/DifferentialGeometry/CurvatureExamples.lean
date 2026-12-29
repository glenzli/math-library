import MathLibrary.DifferentialGeometry.WarpedSectional
import MathLibrary.DifferentialGeometry.GeodesicConformalCircle
import MathLibrary.DifferentialGeometry.PolarConnection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace MathLibrary.DifferentialGeometry.CurvatureExamples
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.RicciCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.WarpedSectional

noncomputable section
local notation "Plane" => Euclidean 2
local notation "Space3" => Euclidean 3

def vec3 (a b c : ℝ) : Space3 := WithLp.toLp 2 ![a,b,c]
@[simp] theorem vec3_0 (a b c : ℝ) : vec3 a b c 0=a := rfl
@[simp] theorem vec3_1 (a b c : ℝ) : vec3 a b c 1=b := rfl
@[simp] theorem vec3_2 (a b c : ℝ) : vec3 a b c 2=c := rfl

theorem vec3_smooth {f g h : Plane→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (fun q => vec3 (f q) (g q) (h q)) := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  apply e.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> first | exact hf | exact hg | exact hh

theorem vec3_dot (a b c d e f : ℝ) :
    ⟪vec3 a b c,vec3 d e f⟫_ℝ=a*d+b*e+c*f := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three,vec3_0,vec3_1,vec3_2]
  change d*a+e*b+f*c = _
  ring

abbrev UnitSphere := {q : Space3 // q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2=1}

theorem sphere_norm (q : UnitSphere) : ‖(q:Space3)‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (q:Space3)
  rw [Fin.sum_univ_three,q.property] at H
  nlinarith [norm_nonneg (q:Space3)]

theorem norm_sphere (q : Space3) (hq : ‖q‖=1) :
    q 0 ^ 2+q 1 ^ 2+q 2 ^ 2=1 := by
  have H := EuclideanSpace.real_norm_sq_eq q
  rw [hq,Fin.sum_univ_three] at H
  linarith

def sphereRaw (q : Plane) : Space3 :=
  vec3 (Real.sin (q 0)*Real.cos (q 1)) (Real.sin (q 0)*Real.sin (q 1)) (Real.cos (q 0))

theorem sphereRaw_smooth : ContDiff ℝ ∞ sphereRaw := by
  let pr0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact vec3_smooth ((Real.contDiff_sin.comp pr0.contDiff).mul (Real.contDiff_cos.comp pr1.contDiff))
    ((Real.contDiff_sin.comp pr0.contDiff).mul (Real.contDiff_sin.comp pr1.contDiff))
    (Real.contDiff_cos.comp pr0.contDiff)

theorem sphereRaw_norm (q : Plane) : ‖sphereRaw q‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (sphereRaw q)
  rw [Fin.sum_univ_three] at H
  simp only [sphereRaw,vec3_0,vec3_1,vec3_2] at H
  have Hx := Real.sin_sq_add_cos_sq (q 0)
  have Hy := Real.sin_sq_add_cos_sq (q 1)
  have HH : (Real.sin (q 0)*Real.cos (q 1))^2+(Real.sin (q 0)*Real.sin (q 1))^2+
      Real.cos (q 0)^2=1 := by
    calc
      _ = Real.sin (q 0)^2*(Real.sin (q 1)^2+Real.cos (q 1)^2)+Real.cos (q 0)^2 := by ring
      _ = _ := by rw [Hy,mul_one,Hx]
  have Hnorm : ‖sphereRaw q‖ ^ 2=1 := H.trans HH
  nlinarith [norm_nonneg (sphereRaw q)]

def sphereParam (A : Space3 ≃ₗᵢ[ℝ] Space3) (q : Plane) : UnitSphere :=
  ⟨A.symm (sphereRaw q),norm_sphere _ (by rw [A.symm.norm_map,sphereRaw_norm])⟩

def colatitudeDomain : Opens ℝ := ⟨Ioo 0 Real.pi,isOpen_Ioo⟩
instance colatitudeNonempty : Nonempty ↥colatitudeDomain :=
  ⟨⟨Real.pi/2,by constructor <;> linarith [Real.pi_pos]⟩⟩
def longitudeDomain : Opens ℝ := ⟨Ioo (-(Real.pi/2)) (Real.pi/2),isOpen_Ioo⟩
instance longitudeNonempty : Nonempty ↥longitudeDomain :=
  ⟨⟨0,by constructor <;> linarith [Real.pi_pos]⟩⟩

abbrev angularStrip : Opens Plane := stripDomain colatitudeDomain longitudeDomain

def angleRead (q : Space3) : Plane :=
  planePoint (Real.arccos (q 2)) (Real.arctan (q 1/q 0))

theorem angleRead_target (q : Space3) (hq : ‖q‖=1) (h0 : 0<q 0) :
    angleRead q ∈ angularStrip := by
  have H := norm_sphere q hq
  have hlt : q 2<1 := by nlinarith [sq_nonneg (q 1),sq_pos_of_pos h0]
  have hgt : -1<q 2 := by nlinarith [sq_nonneg (q 1),sq_pos_of_pos h0]
  change (angleRead q 0∈colatitudeDomain) ∧ (angleRead q 1∈longitudeDomain)
  have hX : angleRead q 0 = Real.arccos (q 2) := by simp [angleRead,planePoint,planeSingle]
  have hY : angleRead q 1 = Real.arctan (q 1/q 0) := by simp [angleRead,planePoint,planeSingle]
  rw [hX,hY]
  exact ⟨⟨Real.arccos_pos.mpr hlt,Real.arccos_lt_pi.mpr hgt⟩,Real.arctan_mem_Ioo _⟩

theorem sphereRaw_positive (q : Plane) (hq : q ∈ angularStrip) :
    0<sphereRaw q 0 := by
  change (q 0∈colatitudeDomain) ∧ (q 1∈longitudeDomain) at hq
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2) (Real.cos_pos_of_mem_Ioo hq.2)

theorem angleRead_right (q : Plane) (hq : q ∈ angularStrip) : angleRead (sphereRaw q)=q := by
  change (q 0∈colatitudeDomain) ∧ (q 1∈longitudeDomain) at hq
  have hs := Real.sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2
  have hc := Real.cos_pos_of_mem_Ioo hq.2
  have Hr : Real.sin (q 0)*Real.sin (q 1)/(Real.sin (q 0)*Real.cos (q 1))=Real.tan (q 1) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hs.ne',hc.ne']
  ext i
  fin_cases i
  · simpa [angleRead,sphereRaw,planePoint,planeSingle] using Real.arccos_cos hq.1.1.le hq.1.2.le
  · simp only [angleRead,sphereRaw,vec3_0,vec3_1,planePoint,planeSingle]
    rw [Hr,Real.arctan_tan hq.2.1 hq.2.2]
    simp

theorem angleRead_left (q : Space3) (hq : ‖q‖=1) (h0 : 0<q 0) :
    sphereRaw (angleRead q)=q := by
  let x := Real.arccos (q 2)
  let y := Real.arctan (q 1/q 0)
  have H := norm_sphere q hq
  have hlt : q 2<1 := by nlinarith [sq_nonneg (q 1),sq_pos_of_pos h0]
  have hgt : -1<q 2 := by nlinarith [sq_nonneg (q 1),sq_pos_of_pos h0]
  have hx : Real.cos x=q 2 := Real.cos_arccos hgt.le hlt.le
  have hs : 0<Real.sin x := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hlt) (Real.arccos_lt_pi.mpr hgt)
  have hc : 0<Real.cos y := Real.cos_arctan_pos _
  have htan : Real.sin y / Real.cos y=q 1/q 0 := by
    rw [← Real.tan_eq_sin_div_cos,Real.tan_arctan]
  let a := Real.sin x*Real.cos y
  let b := Real.sin x*Real.sin y
  have ha : 0<a := mul_pos hs hc
  have hratio : b*q 0=a*q 1 := by
    have HH := (div_eq_div_iff hc.ne' h0.ne').mp htan
    dsimp [a,b]
    linear_combination Real.sin x*HH
  have hsum : a^2+b^2=q 0^2+q 1^2 := by
    dsimp [a,b]
    have Hx := Real.sin_sq_add_cos_sq x
    rw [hx] at Hx
    calc
      _ = Real.sin x^2 * (Real.sin y^2+Real.cos y^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]; linarith
  have hsquare : a^2=q 0^2 := by
    have HH : (a^2-q 0^2)*(q 0^2+q 1^2)=0 := by
      linear_combination q 0^2*hsum - (b*q 0+a*q 1)*hratio
    have hp : q 0^2+q 1^2≠0 := (by positivity : 0<q 0^2+q 1^2).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp HH).resolve_right hp)
  have haeq : a=q 0 := by nlinarith
  have hbeq : b=q 1 := by
    rw [haeq] at hratio
    exact mul_right_cancel₀ h0.ne' (by simpa [mul_comm] using hratio)
  ext i
  fin_cases i
  · simpa [sphereRaw,angleRead,planePoint,planeSingle,a,x,y] using haeq
  · simpa [sphereRaw,angleRead,planePoint,planeSingle,b,x,y] using hbeq
  · simpa [sphereRaw,angleRead,planePoint,planeSingle,x] using hx

theorem angleRead_smooth :
    ContDiffOn ℝ ∞ angleRead {q : Space3 | 0<q 0 ∧ -1<q 2 ∧ q 2<1} := by
  let pr0 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let pr2 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have h0 : ContDiffOn ℝ ∞ (fun q : Space3 => Real.arccos (q 2)) {q | 0<q 0 ∧ -1<q 2 ∧ q 2<1} := by
    apply Real.contDiffOn_arccos.comp pr2.contDiff.contDiffOn
    intro q hq
    have hlt := hq.2.2
    have hgt := hq.2.1
    change q 2∈({-1,1} : Set ℝ)ᶜ
    simp [ne_of_gt hgt,ne_of_lt hlt]
  have h1 : ContDiffOn ℝ ∞ (fun q : Space3 => Real.arctan (q 1/q 0)) {q | 0<q 0 ∧ -1<q 2 ∧ q 2<1} :=
    Real.contDiff_arctan.comp_contDiffOn
      (pr1.contDiff.contDiffOn.div pr0.contDiff.contDiffOn (fun q h => h.1.ne'))
  have H := (h0.smul (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Space3 => planeSingle 0 1) _)).add
    (h1.smul (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Space3 => planeSingle 1 1) _))
  exact H.congr (fun q _ => by ext i; fin_cases i <;> simp [angleRead,planePoint,planeSingle])

theorem sphere_hemisphere_bounds (q : Space3) (hq : ‖q‖=1) (h0 : 0<q 0) :
    0<q 0 ∧ -1<q 2 ∧ q 2<1 := by
  have H := norm_sphere q hq
  refine ⟨h0,?_,?_⟩ <;> nlinarith [sq_nonneg (q 1),sq_pos_of_pos h0]

/-- Genuine local angular charts of the unit sphere, in an arbitrary
orthogonal ambient frame. All have exactly the same open strip target. -/
def sphereChart (A : Space3 ≃ₗᵢ[ℝ] Space3) : OpenPartialHomeomorph UnitSphere Plane where
  toFun p := angleRead (A (p:Space3))
  invFun := sphereParam A
  source := {p | 0<A (p:Space3) 0}
  target := angularStrip
  map_source' p hp := angleRead_target _ (by rw [A.norm_map,sphere_norm]) hp
  map_target' q hq := by
    change 0<A (A.symm (sphereRaw q)) 0
    rw [A.apply_symm_apply]
    exact sphereRaw_positive q hq
  left_inv' p hp := by
    apply Subtype.ext
    change A.symm (sphereRaw (angleRead (A (p:Space3))))=(p:Space3)
    rw [angleRead_left _ (by rw [A.norm_map,sphere_norm]) hp,A.symm_apply_apply]
  right_inv' q hq := by
    change angleRead (A (A.symm (sphereRaw q)))=q
    rw [A.apply_symm_apply]
    exact angleRead_right q hq
  open_source := isOpen_lt continuous_const (((EuclideanSpace.proj (0:Fin 3) : Space3 →L[ℝ] ℝ).continuous.comp
      A.continuous).comp continuous_subtype_val)
  open_target := angularStrip.isOpen
  continuousOn_toFun := angleRead_smooth.continuousOn.comp
    (A.continuous.comp continuous_subtype_val).continuousOn
    (fun p hp => sphere_hemisphere_bounds _ (by rw [A.norm_map,sphere_norm]) hp)
  continuousOn_invFun := ((A.symm.continuous.comp sphereRaw_smooth.continuous).subtype_mk _).continuousOn

theorem exists_sphere_orientation (p : UnitSphere) : ∃ A : Space3 ≃ₗᵢ[ℝ] Space3, 0<A (p:Space3) 0 := by
  classical
  let s : Set (Fin 3) := {0}
  let f : Fin 3 → Space3 := fun _ => p
  have H : Orthonormal ℝ (s.restrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i=j := by
      apply Subtype.ext
      have h₁ : (i:Fin 3)=0 := i.property
      have h₂ : (j:Fin 3)=0 := j.property
      exact h₁.trans h₂.symm
    rw [if_pos hij]
    change ⟪(p:Space3),(p:Space3)⟫_ℝ=1
    rw [real_inner_self_eq_norm_sq,sphere_norm]
    norm_num
  have hfin : Module.finrank ℝ Space3=Fintype.card (Fin 3) := by simp
  obtain ⟨b,hb⟩ := H.exists_orthonormalBasis_extension_of_card_eq hfin
  refine ⟨b.repr,?_⟩
  have h : b 0=(p:Space3) := hb 0 (by simp [s])
  rw [← h,b.repr_self]
  simp

instance sphereChartedSpace : ChartedSpace Plane UnitSphere where
  atlas := range sphereChart
  chartAt p := sphereChart (Classical.choose (exists_sphere_orientation p))
  mem_chart_source p := Classical.choose_spec (exists_sphere_orientation p)
  chart_mem_atlas p := mem_range_self (Classical.choose (exists_sphere_orientation p))

theorem sphere_transition_smooth (A B : Space3 ≃ₗᵢ[ℝ] Space3) :
    ContDiffOn ℝ ∞ ((sphereChart A).symm.trans (sphereChart B))
      ((sphereChart A).symm.trans (sphereChart B)).source := by
  have H : ContDiff ℝ ∞ (fun q : Plane => B (A.symm (sphereRaw q))) :=
    B.toContinuousLinearEquiv.contDiff.comp (A.symm.toContinuousLinearEquiv.contDiff.comp sphereRaw_smooth)
  change ContDiffOn ℝ ∞ (angleRead ∘ fun q : Plane => B (A.symm (sphereRaw q))) _
  apply angleRead_smooth.comp H.contDiffOn
  intro q hq
  exact sphere_hemisphere_bounds _
    (by rw [B.norm_map,A.symm.norm_map,sphereRaw_norm]) hq.2

instance sphereManifold : IsManifold (𝓘(ℝ,Plane)) ∞ UnitSphere := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨A,rfl⟩ := he
  obtain ⟨B,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,Set.preimage_id_eq,Set.range_id,inter_univ]
    using sphere_transition_smooth A B

theorem sphereChart_mem (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    sphereChart A ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ UnitSphere := subset_maximalAtlas (mem_range_self A)

def sphereInclusion (q : UnitSphere) : Space3 := q.val

theorem sphereInclusion_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) ∞ sphereInclusion := by
  rw [contMDiff_iff]
  constructor
  · exact continuous_subtype_val
  · intro p q
    let A := Classical.choose (exists_sphere_orientation p)
    change ContDiffOn ℝ ∞ (fun x : Plane => A.symm (sphereRaw x)) _
    exact (A.symm.toContinuousLinearEquiv.contDiff.comp sphereRaw_smooth).contDiffOn


section Induced
variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]
variable (F : M→Euclidean m) (hF : ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,Euclidean m)) ∞ F)

def embeddingComponent (i : Fin m) (p : M) : ℝ := F p i

include hF in
omit [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M] in
theorem embeddingComponent_smooth (i : Fin m) :
    ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,ℝ)) ∞ (embeddingComponent F i) :=
  (EuclideanSpace.proj i : Euclidean m →L[ℝ] ℝ).contDiff.contMDiff.comp hF

/-- Induced Euclidean first fundamental form by the actual coordinate
differentials on the genuine source curve-quotient tangent space. -/
def inducedField (p : M) : TangentBilin (ι:=Fin n) p :=
  ∑ k, (dFunction (embeddingComponent F k) (embeddingComponent_smooth F hF k) p).smulRight
    (dFunction (embeddingComponent F k) (embeddingComponent_smooth F hF k) p)

theorem induced_reading (p : M) (v w : Tangent (Euclidean n) p) :
    inducedField F hF p v w = ∑ k,
      dFunction (embeddingComponent F k) (embeddingComponent_smooth F hF k) p v *
        dFunction (embeddingComponent F k) (embeddingComponent_smooth F hF k) p w := by
  simp [inducedField,smul_eq_mul]

theorem induced_component_basis {e : OpenPartialHomeomorph M (Euclidean n)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M) {p : M} (hp : p∈e.source)
    (i : Fin n) (k : Fin m) :
    dFunction (embeddingComponent F k) (embeddingComponent_smooth F hF k) p (coordBasis he hp i) =
      fderiv ℝ (F ∘ e.symm) (e p) (EuclideanSpace.basisFun (Fin n) ℝ i) k := by
  rw [dFunction,localDf_coordinate (embeddingComponent_smooth F hF k p) he hp,coordBasis_component]
  let pr : Euclidean m →L[ℝ] ℝ := EuclideanSpace.proj k
  have HF : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have HD : DifferentiableAt ℝ (F ∘ e.symm) (e p) :=
    (HF.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)
  have H' := pr.hasFDerivAt.comp (e p) HD.hasFDerivAt
  change HasFDerivAt (embeddingComponent F k ∘ e.symm) _ (e p) at H'
  rw [H'.fderiv]
  rfl

theorem induced_coeff {e : OpenPartialHomeomorph M (Euclidean n)}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ M) {p : M} (hp : p∈e.source) (i j : Fin n) :
    matrixOf (inducedField F hF p) he hp i j =
      ∑ k, fderiv ℝ (F ∘ e.symm) (e p) (EuclideanSpace.basisFun (Fin n) ℝ i) k *
        fderiv ℝ (F ∘ e.symm) (e p) (EuclideanSpace.basisFun (Fin n) ℝ j) k := by
  rw [matrix_apply,induced_reading]
  simp only [induced_component_basis F hF he hp]

theorem induced_smooth : SmoothBilinField (inducedField F hF) := by
  intro e he
  apply (smooth_chart_iff _ he).mpr
  intro i j
  have HF : ContDiffOn ℝ ∞ (F ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have HD := HF.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have HJ (k : Fin m) (i : Fin n) : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (F ∘ e.symm) x (EuclideanSpace.basisFun (Fin n) ℝ i) k) e.target :=
    (EuclideanSpace.proj k : Euclidean m →L[ℝ] ℝ).contDiff.comp_contDiffOn (HD.clm_apply contDiffOn_const)
  have HS : ContDiffOn ℝ ∞
      (fun x => ∑ k, fderiv ℝ (F ∘ e.symm) x (EuclideanSpace.basisFun (Fin n) ℝ i) k *
        fderiv ℝ (F ∘ e.symm) x (EuclideanSpace.basisFun (Fin n) ℝ j) k) e.target :=
    ContDiffOn.sum (fun k _ => (HJ k i).mul (HJ k j))
  apply HS.congr
  intro x hx
  let p := e.symm x
  have hp : p∈e.source := e.map_target hx
  have H := chartCoeff_at (inducedField F hF) he hp i j
  rw [induced_coeff F hF he hp,e.right_inv hx] at H
  exact H

end Induced

theorem vec3_fderiv (f g h : Plane→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (q v : Plane) :
    fderiv ℝ (fun x => vec3 (f x) (g x) (h x)) q v =
      vec3 (fderiv ℝ f q v) (fderiv ℝ g q v) (fderiv ℝ h q v) := by
  have H := ((vec3_smooth hf hg hh).differentiable (by simp) q).hasFDerivAt
  have Hr (i : Fin 3) :=
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp q H
  ext i
  fin_cases i
  · have H0 := Hr 0
    change HasFDerivAt f _ q at H0
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A v) H0.fderiv.symm
  · have H1 := Hr 1
    change HasFDerivAt g _ q at H1
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A v) H1.fderiv.symm
  · have H2 := Hr 2
    change HasFDerivAt h _ q at H2
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A v) H2.fderiv.symm

def sphereDx (q : Plane) : Space3 :=
  vec3 (Real.cos (q 0)*Real.cos (q 1)) (Real.cos (q 0)*Real.sin (q 1)) (-Real.sin (q 0))
def sphereDy (q : Plane) : Space3 :=
  vec3 (-Real.sin (q 0)*Real.sin (q 1)) (Real.sin (q 0)*Real.cos (q 1)) 0

theorem sphere_raw_derivs (q : Plane) :
    fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 0)=sphereDx q ∧
    fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 1)=sphereDy q := by
  let pr0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have Hs0 := (Real.hasDerivAt_sin (q 0)).hasFDerivAt.comp q pr0.hasFDerivAt
  have Hc0 := (Real.hasDerivAt_cos (q 0)).hasFDerivAt.comp q pr0.hasFDerivAt
  have Hs1 := (Real.hasDerivAt_sin (q 1)).hasFDerivAt.comp q pr1.hasFDerivAt
  have Hc1 := (Real.hasDerivAt_cos (q 1)).hasFDerivAt.comp q pr1.hasFDerivAt
  have H0 := Hs0.mul Hc1
  have H1 := Hs0.mul Hs1
  change HasFDerivAt (fun q : Plane => Real.sin (q 0)*Real.cos (q 1)) _ q at H0
  change HasFDerivAt (fun q : Plane => Real.sin (q 0)*Real.sin (q 1)) _ q at H1
  change HasFDerivAt (fun q : Plane => Real.cos (q 0)) _ q at Hc0
  have Hf (v : Plane) := vec3_fderiv (fun q => Real.sin (q 0)*Real.cos (q 1))
    (fun q => Real.sin (q 0)*Real.sin (q 1)) (fun q => Real.cos (q 0))
    ((Real.contDiff_sin.comp pr0.contDiff).mul (Real.contDiff_cos.comp pr1.contDiff))
    ((Real.contDiff_sin.comp pr0.contDiff).mul (Real.contDiff_sin.comp pr1.contDiff))
    (Real.contDiff_cos.comp pr0.contDiff) q v
  unfold sphereRaw
  rw [Hf,Hf]
  rw [H0.fderiv,H1.fderiv,Hc0.fderiv]
  simp [sphereDx,sphereDy,pr0,pr1,ContinuousLinearMap.comp_apply,
    EuclideanSpace.basisFun_apply,smul_eq_mul,mul_comm]

theorem sphere_dot_derivs (q : Plane) :
    ⟪sphereDx q,sphereDx q⟫_ℝ=1 ∧ ⟪sphereDx q,sphereDy q⟫_ℝ=0 ∧
      ⟪sphereDy q,sphereDy q⟫_ℝ=Real.sin (q 0)^2 := by
  have Hx := Real.sin_sq_add_cos_sq (q 0)
  have Hy := Real.sin_sq_add_cos_sq (q 1)
  unfold sphereDx sphereDy
  simp only [vec3_dot]
  constructor
  · linear_combination Real.cos (q 0)^2*Hy+Hx
  constructor
  · ring
  · linear_combination Real.sin (q 0)^2*Hy

def sphereField : BilinField (ι:=Fin 2) (M:=UnitSphere) :=
  inducedField sphereInclusion sphereInclusion_smooth

theorem sphere_angular_coeff (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : UnitSphere)
    (hp : p∈(sphereChart A).source) :
    matrixOf (sphereField p) (sphereChart_mem A) hp =
      !![1,0;0,Real.sin (sphereChart A p 0)^2] := by
  let q := sphereChart A p
  have H : sphereInclusion ∘ (sphereChart A).symm = A.symm ∘ sphereRaw := rfl
  have HA := (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp q
    ((sphereRaw_smooth.differentiable (by simp) q).hasFDerivAt)
  have Hd (i : Fin 2) : fderiv ℝ (sphereInclusion ∘ (sphereChart A).symm) q
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        A.symm (fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    change HasFDerivAt (A.symm ∘ sphereRaw) _ q at HA
    rw [H,HA.fderiv]
    rfl
  have Hinner (u v : Space3) : (∑ k : Fin 3, u k*v k)=⟪u,v⟫_ℝ := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro k _
    change u k*v k=v k*u k
    ring
  have ⟨hdx,hdy⟩ := sphere_raw_derivs q
  have ⟨hxx,hxy,hyy⟩ := sphere_dot_derivs q
  ext i j
  rw [sphereField,induced_coeff sphereInclusion sphereInclusion_smooth (sphereChart_mem A) hp]
  change (∑ k : Fin 3, fderiv ℝ (sphereInclusion ∘ (sphereChart A).symm) q
      (EuclideanSpace.basisFun (Fin 2) ℝ i) k *
      fderiv ℝ (sphereInclusion ∘ (sphereChart A).symm) q
      (EuclideanSpace.basisFun (Fin 2) ℝ j) k) = _
  rw [Hinner,Hd,Hd,A.symm.inner_map_map]
  fin_cases i <;> fin_cases j
  · change ⟪fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 0)⟫_ℝ=1
    rw [hdx,hxx]
  · change ⟪fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 1)⟫_ℝ=0
    rw [hdx,hdy,hxy]
  · change ⟪fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 1),
        fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 0)⟫_ℝ=0
    rw [hdy,hdx,real_inner_comm,hxy]
  · change ⟪fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 1),
        fderiv ℝ sphereRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 1)⟫_ℝ=Real.sin (q 0)^2
    rw [hdy,hyy]

def sphereMetric : RiemannianMetric (ι:=Fin 2) (M:=UnitSphere) where
  bilinear := sphereField
  symmetric p v w := by
    unfold sphereField
    rw [induced_reading,induced_reading]
    apply Finset.sum_congr rfl
    intro i _
    ring
  positive p := by
    obtain ⟨A,hA⟩ := exists_sphere_orientation p
    have hp : p∈(sphereChart A).source := hA
    have hq := (sphereChart A).map_source hp
    have Hpos : 0<Real.sin (sphereChart A p 0) :=
      Real.sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2
    have H : (matrixOf (sphereField p) (sphereChart_mem A) hp).PosDef := by
      rw [sphere_angular_coeff A p hp]
      have E : (!![1,0;0,Real.sin (sphereChart A p 0)^2] : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal ![1,Real.sin (sphereChart A p 0)^2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      rw [E]
      rw [Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i
      · norm_num
      · exact sq_pos_of_pos Hpos
    exact ((posDef_iff _ (sphereChart_mem A) hp).mpr H).2
  smooth := induced_smooth sphereInclusion sphereInclusion_smooth

def sinWarp : Metric angularStrip :=
  warpMetric (J:=longitudeDomain) (restrictedScalar colatitudeDomain Real.sin Real.contDiff_sin)
    (fun q => Real.sin_pos_of_pos_of_lt_pi q.property.1 q.property.2)

theorem sin_warp_K (q : ↥angularStrip) :
    sectionalCurvature sinWarp q (wholeSection q rfl)=1 := by
  unfold sinWarp
  rw [restricted_sectional (I:=colatitudeDomain) (J:=longitudeDomain) Real.sin Real.contDiff_sin
    (fun _ hx => Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) q]
  rw [Real.deriv_sin,Real.deriv_cos,neg_neg]
  exact div_self (Real.sin_pos_of_pos_of_lt_pi q.property.1.1 q.property.1.2).ne'

/-- The actual sphere's induced metric in every genuine rotated angular chart
is the actual warped metric used to compute its curvature. -/
theorem sphere_chart_metric_reading (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : UnitSphere)
    (hp : p∈(sphereChart A).source) (i j : Fin 2) :
    let q : ↥angularStrip := ⟨sphereChart A p,(sphereChart A).map_source hp⟩
    sphereMetric.bilinear p (coordBasis (sphereChart_mem A) hp i) (coordBasis (sphereChart_mem A) hp j) =
      sinWarp.bilinear q (tangentBasis q i) (tangentBasis q j) := by
  intro q
  have H := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) (sphere_angular_coeff A p hp)
  change matrixOf (sphereField p) (sphereChart_mem A) hp i j = _ at H
  rw [matrix_apply] at H
  change sphereField p _ _ = sinWarp.bilinear q _ _
  rw [H]
  change _ = warpTensor (restrictedScalar colatitudeDomain Real.sin Real.contDiff_sin) q _ _
  rw [warp_reading,stripDx_basis,stripDx_basis,stripDx_basis,stripDx_basis]
  have Hb : B (J:=longitudeDomain) (restrictedScalar colatitudeDomain Real.sin Real.contDiff_sin) q =
      Real.sin (sphereChart A p 0) := by
    change Real.sin (lineHomeomorph (firstPoint q : Line))=_
    rw [show lineHomeomorph (firstPoint q : Line)=(q:Plane) 0 from xLinear_real _]
  rw [Hb]
  fin_cases i <;> fin_cases j <;> simp

/-- Intrinsic chartwise curvature for the actual sphere atlas, with actual
overlap agreement and no singular coordinate chart at any point. -/
def sphereK (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : UnitSphere) (hp : p∈(sphereChart A).source) : ℝ :=
  sectionalCurvature sinWarp ⟨sphereChart A p,(sphereChart A).map_source hp⟩
    (wholeSection ⟨sphereChart A p,(sphereChart A).map_source hp⟩ rfl)

theorem sphereK_eq_one (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : UnitSphere) (hp : p∈(sphereChart A).source) :
    sphereK A p hp=1 := sin_warp_K _

theorem sphereK_agrees (A B : Space3 ≃ₗᵢ[ℝ] Space3) (p : UnitSphere)
    (hp : p∈(sphereChart A).source) (hq : p∈(sphereChart B).source) :
    sphereK A p hp=sphereK B p hq := by rw [sphereK_eq_one,sphereK_eq_one]

/-- Each point of the actual unit sphere, in particular both poles of the
usual angular chart, belongs to some genuine nonsingular angular chart. -/
theorem sphere_every_point_K (p : UnitSphere) :
    ∃ (A : Space3 ≃ₗᵢ[ℝ] Space3) (hp : p∈(sphereChart A).source), sphereK A p hp=1 := by
  obtain ⟨A,hA⟩ := exists_sphere_orientation p
  exact ⟨A,hA,sphereK_eq_one A p hA⟩


def sphereChartParam (A : Space3 ≃ₗᵢ[ℝ] Space3) (q : ↥angularStrip) : UnitSphere :=
  (sphereChart A).symm (q:Plane)

theorem sphereChartParam_smooth (A : Space3 ≃ₗᵢ[ℝ] Space3) :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ (sphereChartParam A) := by
  rw [← contMDiffOn_univ]
  exact (contMDiffOn_symm_of_mem_maximalAtlas (sphereChart_mem A)).comp
    contMDiff_subtype_val.contMDiffOn (fun q _ => q.property)

theorem sphereChartParam_diff_basis (A : Space3 ≃ₗᵢ[ℝ] Space3) (q : ↥angularStrip)
    (i : Fin 2) :
    differential (sphereChartParam A) (sphereChartParam_smooth A) (tangentBasis q i) =
      coordBasis (sphereChart_mem A) ((sphereChart A).map_target q.property) i := by
  have Hp := (sphereChart A).map_target q.property
  have H := differential_linear_coordinate_formula (sphereChartParam_smooth A) coordinates_mem
    (coordinates_source q) (sphereChart_mem A) Hp (tangentBasis q i)
  change coordinateLinearEquiv (sphereChart_mem A) Hp
    (differential (sphereChartParam A) (sphereChartParam_smooth A) (tangentBasis q i)) = _ at H
  have He : (sphereChart A ∘ sphereChartParam A ∘ (coordinates angularStrip).symm) =ᶠ[𝓝 (q:Plane)] id := by
    filter_upwards [angularStrip.isOpen.mem_nhds q.property] with x hx
    have ht : x∈(coordinates angularStrip).target := by rwa [coordinates_target]
    have hx' : ((coordinates angularStrip).symm x : Plane)=x := (coordinates angularStrip).right_inv ht
    change sphereChart A ((sphereChart A).symm ((coordinates angularStrip).symm x : Plane))=x
    rw [hx',(sphereChart A).right_inv hx]
  rw [coordinates_apply,He.fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply] at H
  have Hcoord : coordinateLinearEquiv coordinates_mem (coordinates_source q) (tangentBasis q i) =
      EuclideanSpace.basisFun (Fin 2) ℝ i := coordBasis_component _ _ _
  rw [Hcoord,← coordBasis_component (sphereChart_mem A) Hp i] at H
  exact (coordinateLinearEquiv (sphereChart_mem A) Hp).injective H

theorem sphere_actual_pullback (A : Space3 ≃ₗᵢ[ℝ] Space3) (q : ↥angularStrip)
    (v w : Tangent Plane q) :
    sinWarp.bilinear q v w =
      sphereMetric.bilinear (sphereChartParam A q)
        (differential (sphereChartParam A) (sphereChartParam_smooth A) v)
        (differential (sphereChartParam A) (sphereChartParam_smooth A) w) := by
  let p := sphereChartParam A q
  let D : Tangent Plane q →ₗ[ℝ] Tangent Plane p := differential (sphereChartParam A) (sphereChartParam_smooth A)
  let B' : TangentBilin (ι:=Fin 2) q := (sphereMetric.bilinear p).comp D D
  have H : sinWarp.bilinear q=B' := by
    apply (tangentBasis q).ext
    intro i
    apply (tangentBasis q).ext
    intro j
    change sinWarp.bilinear q (tangentBasis q i) (tangentBasis q j) =
      sphereMetric.bilinear p (D (tangentBasis q i)) (D (tangentBasis q j))
    rw [show D (tangentBasis q i)=coordBasis (sphereChart_mem A) ((sphereChart A).map_target q.property) i from
      sphereChartParam_diff_basis A q i,
      show D (tangentBasis q j)=coordBasis (sphereChart_mem A) ((sphereChart A).map_target q.property) j from
      sphereChartParam_diff_basis A q j]
    have H' := sphere_chart_metric_reading A p ((sphereChart A).map_target q.property) i j
    dsimp at H'
    have hq : (⟨sphereChart A p,(sphereChart A).map_source ((sphereChart A).map_target q.property)⟩ : ↥angularStrip)=q := by
      apply Subtype.ext
      exact (sphereChart A).right_inv q.property
    -- Rewrite the dependent point and its actual coordinate vectors together.
    have He : (fun x : ↥angularStrip => sinWarp.bilinear x (tangentBasis x i) (tangentBasis x j))
        ⟨sphereChart A p,(sphereChart A).map_source ((sphereChart A).map_target q.property)⟩ =
      (fun x : ↥angularStrip => sinWarp.bilinear x (tangentBasis x i) (tangentBasis x j)) q :=
        congrArg (fun x : ↥angularStrip => sinWarp.bilinear x (tangentBasis x i) (tangentBasis x j)) hq
    exact He.symm.trans H'.symm
  exact congrArg (fun b : TangentBilin (ι:=Fin 2) q => b v w) H

/-- Sectional curvature in the actual coordinate basis of a two-dimensional
open domain; the entire tangent space is the unique genuine two-plane. -/
theorem K_coordinate {U : Opens Plane} [Nonempty ↥U] (g : Metric U) (p : U) :
    sectionalCurvature g p (wholeSection p rfl) =
      sectionalRatio g p (tangentBasis p 0) (tangentBasis p 1) := by
  let e := tangentBasis p
  have h : (0:Fin 2)≠1 := by decide
  let σ := spanPlane p e 0 1 h
  let b := spanPlaneBasis p e 0 1 h
  have b0 : (b 0 : Tangent Plane p)=e 0 := by
    change (Basis.span (pairVec_li p e 0 1 h) 0 : Tangent Plane p)=e 0
    rw [Basis.coe_span_apply]
    simp [pairVec,pairIndex]
  have b1 : (b 1 : Tangent Plane p)=e 1 := by
    change (Basis.span (pairVec_li p e 0 1 h) 1 : Tangent Plane p)=e 1
    rw [Basis.coe_span_apply]
    simp [pairVec,pairIndex]
  rw [← unique_section_in_two p rfl σ,sectionalCurvature_eq g p σ b,b0,b1]

-- Cylindrical local parameterization (x,y) ↦ (r cos y, r sin y, x).
def cylinderRaw (r : ℝ) (q : Plane) : Space3 :=
  vec3 (r*Real.cos (q 1)) (r*Real.sin (q 1)) (q 0)

theorem cylinderRaw_smooth (r : ℝ) : ContDiff ℝ ∞ (cylinderRaw r) := by
  let pr0 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 1
  exact vec3_smooth (contDiff_const.mul (Real.contDiff_cos.comp pr1.contDiff))
    (contDiff_const.mul (Real.contDiff_sin.comp pr1.contDiff)) pr0.contDiff

theorem cylinder_surface (r : ℝ) (q : Plane) :
    cylinderRaw r q 0 ^2+cylinderRaw r q 1 ^2=r^2 := by
  simp only [cylinderRaw,vec3_0,vec3_1]
  linear_combination r^2*Real.sin_sq_add_cos_sq (q 1)

theorem cylinder_raw_derivs (r : ℝ) (q : Plane) :
    fderiv ℝ (cylinderRaw r) q (EuclideanSpace.basisFun (Fin 2) ℝ 0)=vec3 0 0 1 ∧
    fderiv ℝ (cylinderRaw r) q (EuclideanSpace.basisFun (Fin 2) ℝ 1)=
      vec3 (-r*Real.sin (q 1)) (r*Real.cos (q 1)) 0 := by
  let pr0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have H0 := ((Real.hasDerivAt_cos (q 1)).hasFDerivAt.comp q pr1.hasFDerivAt).const_mul r
  have H1 := ((Real.hasDerivAt_sin (q 1)).hasFDerivAt.comp q pr1.hasFDerivAt).const_mul r
  change HasFDerivAt (fun q : Plane => r*Real.cos (q 1)) _ q at H0
  change HasFDerivAt (fun q : Plane => r*Real.sin (q 1)) _ q at H1
  have H2 := pr0.hasFDerivAt (x:=q)
  change HasFDerivAt (fun q : Plane => q 0) _ q at H2
  have H (v : Plane) := vec3_fderiv (fun q => r*Real.cos (q 1)) (fun q => r*Real.sin (q 1))
    (fun q => q 0) (contDiff_const.mul (Real.contDiff_cos.comp pr1.contDiff))
    (contDiff_const.mul (Real.contDiff_sin.comp pr1.contDiff)) pr0.contDiff q v
  unfold cylinderRaw
  rw [H,H,H0.fderiv,H1.fderiv,H2.fderiv]
  simp [pr0,pr1,EuclideanSpace.basisFun_apply,smul_eq_mul]

def cylinderRead (q : Space3) : Plane := planePoint (q 2) (Real.arctan (q 1/q 0))

theorem cylinder_local_inverse (r : ℝ) (hr : 0<r) (q : Plane) (hq : q 1∈longitudeDomain) :
    cylinderRead (cylinderRaw r q)=q := by
  have hc := Real.cos_pos_of_mem_Ioo hq
  have H : r*Real.sin (q 1)/(r*Real.cos (q 1)) = Real.tan (q 1) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hr.ne',hc.ne']
  ext i
  fin_cases i
  · simp [cylinderRead,cylinderRaw,planePoint,planeSingle]
  · simp only [cylinderRead,cylinderRaw,vec3_0,vec3_1,vec3_2,planePoint,planeSingle]
    rw [H,Real.arctan_tan hq.1 hq.2]
    simp

abbrev cylinderStrip := stripDomain realAxis longitudeDomain

def cylinderMap (r : ℝ) (q : ↥cylinderStrip) : Space3 := cylinderRaw r q
theorem cylinderMap_smooth (r : ℝ) :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Space3)) ∞ (cylinderMap r) :=
  (cylinderRaw_smooth r).contMDiff.comp contMDiff_subtype_val

def cylinderMetric (r : ℝ) (hr : 0<r) : Metric cylinderStrip :=
  warpMetric (J:=longitudeDomain) (restrictedScalar realAxis (fun _=>r) contDiff_const) (fun _=>hr)

theorem cylinder_metric_induced (r : ℝ) (hr : 0<r) (q : ↥cylinderStrip) :
    (cylinderMetric r hr).bilinear q = inducedField (cylinderMap r) (cylinderMap_smooth r) q := by
  have H : cylinderMap r ∘ (coordinates cylinderStrip).symm =ᶠ[𝓝 (q:Plane)] cylinderRaw r := by
    filter_upwards [cylinderStrip.isOpen.mem_nhds q.property] with x hx
    have ht : x∈(coordinates cylinderStrip).target := by rwa [coordinates_target]
    change cylinderRaw r ((coordinates cylinderStrip).symm x : Plane)=cylinderRaw r x
    rw [show ((coordinates cylinderStrip).symm x : Plane)=x from (coordinates cylinderStrip).right_inv ht]
  have ⟨hdx,hdy⟩ := cylinder_raw_derivs r q
  apply (tangentBasis q).ext
  intro i
  apply (tangentBasis q).ext
  intro j
  have H' := induced_coeff (cylinderMap r) (cylinderMap_smooth r) coordinates_mem
    (coordinates_source q) i j
  rw [matrix_apply] at H'
  change (inducedField (cylinderMap r) (cylinderMap_smooth r) q) (tangentBasis q i) (tangentBasis q j)=_ at H'
  change _ = (inducedField (cylinderMap r) (cylinderMap_smooth r) q) (tangentBasis q i) (tangentBasis q j)
  rw [H']
  rw [coordinates_apply,H.fderiv_eq]
  change warpTensor (restrictedScalar realAxis (fun _=>r) contDiff_const) q _ _ = _
  rw [warp_reading,stripDx_basis,stripDx_basis,stripDx_basis,stripDx_basis]
  change _ + r^2 * _ = _
  have HF (i : Fin 2) : fderiv ℝ (cylinderRaw r) (q:Plane) (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      if i=0 then vec3 0 0 1 else vec3 (-r*Real.sin ((q:Plane) 1)) (r*Real.cos ((q:Plane) 1)) 0 := by
    fin_cases i
    · exact hdx
    · exact hdy
  simp_rw [HF]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three]
  linear_combination -r^2*Real.sin_sq_add_cos_sq ((q:Plane) 1)

theorem cylinder_K (r : ℝ) (hr : 0<r) (q : ↥cylinderStrip) :
    sectionalCurvature (cylinderMetric r hr) q (wholeSection q rfl)=0 := by
  unfold cylinderMetric
  rw [restricted_sectional (I:=realAxis) (J:=longitudeDomain) (fun _=>r) contDiff_const (fun _ _=>hr) q]
  simp

open MathLibrary.DifferentialGeometry.PolarConnection in
theorem euclidean_polar_K (p : Param) :
    sectionalCurvature polarMetric p (wholeSection p rfl)=0 := by
  rw [K_coordinate,sectionalRatio,curvature4]
  have H : curvatureAt polarNabla p (tangentBasis p 0) (tangentBasis p 1) (tangentBasis p 1)=0 := by
    rw [← unit_realization 0 p,← unit_realization 1 p,curvatureAt_fields]
    change realize (curvature polarNabla P Q Q) p=0
    rw [curvature_PQQ]
    simp [realize]
  change polarMetric.bilinear p (curvatureAt polarNabla p _ _ _) _ / _=_
  rw [H]
  simp


open MathLibrary.DifferentialGeometry.GeodesicConformalCircle

def positiveAxis : Opens ℝ := ⟨Ioi 0,isOpen_Ioi⟩
instance positiveAxisNonempty : Nonempty ↥positiveAxis := ⟨⟨1,by change 0<(1:ℝ); norm_num⟩⟩
abbrev upperDomain := stripDomain realAxis positiveAxis
abbrev fullDomain := stripDomain realAxis realAxis

def upperEuclidean : Metric upperDomain :=
  warpMetric (J:=positiveAxis) (restrictedScalar realAxis (fun _=>1) contDiff_const) (fun _ => zero_lt_one)

def upperWeight : Scalar upperDomain :=
  ⟨fun q => ((q:Plane) 1)⁻¹^2,
    ((stripCoord (I:=realAxis) (J:=positiveAxis) 1).contMDiff.inv₀
      (fun q => (show 0<(q:Plane) 1 from q.property.2).ne')).pow 2⟩

theorem upperWeight_pos (q : ↥upperDomain) : 0<upperWeight q := by
  change 0<((q:Plane) 1)⁻¹^2
  exact sq_pos_of_pos (inv_pos.mpr q.property.2)

def hyperMetric : Metric upperDomain := scaleMetric upperEuclidean upperWeight upperWeight_pos

theorem hyper_reading (q : ↥upperDomain) (v w : Tangent Plane q) :
    hyperMetric.bilinear q v w =
      (stripDx 0 q v*stripDx 0 q w+stripDx 1 q v*stripDx 1 q w)/((q:Plane) 1)^2 := by
  rw [hyperMetric,scaleMetric,scaledTensor_reading]
  change ((q:Plane) 1)⁻¹^2 * warpTensor
    (restrictedScalar realAxis (fun _=>1) contDiff_const) q v w=_
  rw [warp_reading]
  change _ * (_ + (1:ℝ)^2 * _) = _
  simp [inv_pow,div_eq_mul_inv,mul_comm]

def hyperForward (q : ↥fullDomain) : ↥upperDomain :=
  ⟨planePoint ((q:Plane) 1) (Real.exp ((q:Plane) 0)),
    by constructor
       · simp [realAxis]
       · change 0 < planePoint ((q:Plane) 1) (Real.exp ((q:Plane) 0)) 1
         simpa [planePoint,planeSingle] using Real.exp_pos ((q:Plane) 0)⟩
def hyperBackward (q : ↥upperDomain) : ↥fullDomain :=
  ⟨planePoint (Real.log ((q:Plane) 1)) ((q:Plane) 0),by constructor <;> simp [realAxis]⟩

@[simp] theorem hyperForward_0 (q : ↥fullDomain) : (hyperForward q : Plane) 0=(q:Plane) 1 := by
  simp [hyperForward,planePoint,planeSingle]
@[simp] theorem hyperForward_1 (q : ↥fullDomain) : (hyperForward q : Plane) 1=Real.exp ((q:Plane) 0) := by
  simp [hyperForward,planePoint,planeSingle]
@[simp] theorem hyperBackward_0 (q : ↥upperDomain) : (hyperBackward q : Plane) 0=Real.log ((q:Plane) 1) := by
  simp [hyperBackward,planePoint,planeSingle]
@[simp] theorem hyperBackward_1 (q : ↥upperDomain) : (hyperBackward q : Plane) 1=(q:Plane) 0 := by
  simp [hyperBackward,planePoint,planeSingle]

theorem hyper_left_inverse (q : ↥fullDomain) : hyperBackward (hyperForward q)=q := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change (hyperBackward (hyperForward q) : Plane) 0=(q:Plane) 0
    rw [hyperBackward_0,hyperForward_1,Real.log_exp]
  · change (hyperBackward (hyperForward q) : Plane) 1=(q:Plane) 1
    rw [hyperBackward_1,hyperForward_0]
theorem hyper_right_inverse (q : ↥upperDomain) : hyperForward (hyperBackward q)=q := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change (hyperForward (hyperBackward q) : Plane) 0=(q:Plane) 0
    rw [hyperForward_0,hyperBackward_1]
  · change (hyperForward (hyperBackward q) : Plane) 1=(q:Plane) 1
    rw [hyperForward_1,hyperBackward_0,Real.exp_log q.property.2]

def hyperRaw (q : Plane) : Plane := planePoint (q 1) (Real.exp (q 0))
theorem hyperRaw_smooth : ContDiff ℝ ∞ hyperRaw := by
  let pr0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact (pr1.contDiff.smul contDiff_const).add
    ((Real.contDiff_exp.comp pr0.contDiff).smul contDiff_const)

theorem hyperForward_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ hyperForward := by
  have H : hyperForward = (coordinates upperDomain).symm ∘ hyperRaw ∘ ((↑) : ↥fullDomain→Plane) := by
    funext q
    apply Subtype.ext
    change hyperRaw q = (((coordinates upperDomain).symm (hyperRaw q)):Plane)
    rw [← coordinates_apply ((coordinates upperDomain).symm (hyperRaw q)),
      (coordinates upperDomain).right_inv (by rw [coordinates_target]; exact (hyperForward q).property)]
  rw [H,← contMDiffOn_univ]
  apply (contMDiffOn_symm_of_mem_maximalAtlas
    (show coordinates upperDomain ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ ↥upperDomain from coordinates_mem)).comp
    (hyperRaw_smooth.contMDiff.comp contMDiff_subtype_val).contMDiffOn
  intro q _
  rw [coordinates_target]
  exact (hyperForward q).property

theorem hyperBackward_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ hyperBackward := by
  let raw : Plane→Plane := fun q => planePoint (Real.log (q 1)) (q 0)
  have H : hyperBackward=(coordinates fullDomain).symm ∘ raw ∘ ((↑) : ↥upperDomain→Plane) := by
    funext q
    apply Subtype.ext
    change raw q = (((coordinates fullDomain).symm (raw q)):Plane)
    rw [← coordinates_apply ((coordinates fullDomain).symm (raw q)),
      (coordinates fullDomain).right_inv (by rw [coordinates_target]; exact (hyperBackward q).property)]
  have Hr : ContDiffOn ℝ ∞ raw (upperDomain:Set Plane) := by
    let pr0 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 0
    let pr1 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 1
    have hlog := Real.contDiffOn_log.comp (pr1.contDiff.contDiffOn :
        ContDiffOn ℝ ∞ pr1 (upperDomain:Set Plane)) (fun q hq => (show 0<q 1 from hq.2).ne')
    exact (hlog.smul contDiffOn_const).add (pr0.contDiff.contDiffOn.smul contDiffOn_const)
  rw [H,← contMDiffOn_univ]
  apply (contMDiffOn_symm_of_mem_maximalAtlas
    (show coordinates fullDomain ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ ↥fullDomain from coordinates_mem)).comp
    (Hr.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn (fun p _ => p.property))
  intro q _
  rw [coordinates_target]
  exact (hyperBackward q).property

theorem hyper_raw_derivs (q : Plane) :
    fderiv ℝ hyperRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 0)=
      Real.exp (q 0) • EuclideanSpace.basisFun (Fin 2) ℝ 1 ∧
    fderiv ℝ hyperRaw q (EuclideanSpace.basisFun (Fin 2) ℝ 1)=
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  let pr0 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 1
  have H := (pr1.hasFDerivAt (x:=q)).smul_const (planeSingle 0 1)
  have H' := ((Real.hasDerivAt_exp (q 0)).hasFDerivAt.comp q pr0.hasFDerivAt).smul_const (planeSingle 1 1)
  have HH := H.add H'
  change HasFDerivAt hyperRaw _ q at HH
  rw [HH.fderiv]
  simp [pr0,pr1,ContinuousLinearMap.comp_apply,EuclideanSpace.basisFun_apply,planeSingle,
    smul_eq_mul]

theorem hyper_actual_diff (q : ↥fullDomain) :
    differential hyperForward hyperForward_smooth (tangentBasis q 0)=
      Real.exp ((q:Plane) 0) • tangentBasis (hyperForward q) 1 ∧
    differential hyperForward hyperForward_smooth (tangentBasis q 1)=tangentBasis (hyperForward q) 0 := by
  have HE : (coordinates upperDomain ∘ hyperForward ∘ (coordinates fullDomain).symm) =ᶠ[𝓝 (q:Plane)] hyperRaw := by
    filter_upwards [fullDomain.isOpen.mem_nhds q.property] with x hx
    have ht : x∈(coordinates fullDomain).target := by rwa [coordinates_target]
    change hyperRaw (((coordinates fullDomain).symm x):Plane)=hyperRaw x
    rw [show (((coordinates fullDomain).symm x):Plane)=x from (coordinates fullDomain).right_inv ht]
  have H (i : Fin 2) := differential_linear_coordinate_formula hyperForward_smooth coordinates_mem
    (coordinates_source q) coordinates_mem (coordinates_source (hyperForward q)) (tangentBasis q i)
  have Hb (i : Fin 2) : coordinateLinearEquiv coordinates_mem (coordinates_source q) (tangentBasis q i) =
      EuclideanSpace.basisFun (Fin 2) ℝ i := coordBasis_component _ _ _
  have Hb' (i : Fin 2) :
      coordinateLinearEquiv coordinates_mem (coordinates_source (hyperForward q)) (tangentBasis (hyperForward q) i) =
        EuclideanSpace.basisFun (Fin 2) ℝ i := coordBasis_component _ _ _
  have H0 := H 0
  have H1 := H 1
  rw [coordinates_apply,HE.fderiv_eq,Hb,(hyper_raw_derivs q).1] at H0
  rw [coordinates_apply,HE.fderiv_eq,Hb,(hyper_raw_derivs q).2] at H1
  constructor
  · apply (coordinateLinearEquiv coordinates_mem (coordinates_source (hyperForward q))).injective
    rw [H0,map_smul,Hb']
  · apply (coordinateLinearEquiv coordinates_mem (coordinates_source (hyperForward q))).injective
    rw [H1,Hb']

def expNegFun (x : ℝ) := Real.exp (-x)
theorem expNeg_smooth : ContDiff ℝ ∞ expNegFun := Real.contDiff_exp.comp contDiff_id.neg
theorem expNeg_pos (x : ℝ) : 0<expNegFun x := Real.exp_pos _

def hyperLogMetric : Metric fullDomain :=
  warpMetric (J:=realAxis) (restrictedScalar realAxis expNegFun expNeg_smooth) (fun q => expNeg_pos ((q:Line) 0))

theorem hyper_log_pullback (q : ↥fullDomain) (v w : Tangent Plane q) :
    hyperLogMetric.bilinear q v w = hyperMetric.bilinear (hyperForward q)
      (differential hyperForward hyperForward_smooth v) (differential hyperForward hyperForward_smooth w) := by
  let D := differential hyperForward hyperForward_smooth (p:=q)
  let bil : TangentBilin (ι:=Fin 2) q := (hyperMetric.bilinear (hyperForward q)).comp D D
  have H : hyperLogMetric.bilinear q=bil := by
    apply (tangentBasis q).ext
    intro i
    apply (tangentBasis q).ext
    intro j
    change hyperLogMetric.bilinear q (tangentBasis q i) (tangentBasis q j) =
      hyperMetric.bilinear (hyperForward q) (D (tangentBasis q i)) (D (tangentBasis q j))
    have HD (i : Fin 2) : D (tangentBasis q i) = if i=0 then
        Real.exp ((q:Plane) 0) • tangentBasis (hyperForward q) 1 else tangentBasis (hyperForward q) 0 := by
      fin_cases i
      · exact (hyper_actual_diff q).1
      · exact (hyper_actual_diff q).2
    rw [HD,HD,hyper_reading]
    change warpTensor (restrictedScalar realAxis expNegFun expNeg_smooth) q _ _=_
    rw [warp_reading,stripDx_basis,stripDx_basis,stripDx_basis,stripDx_basis]
    have Hexp : B (J:=realAxis) (restrictedScalar realAxis expNegFun expNeg_smooth) q = Real.exp (-((q:Plane) 0)) := by
      change Real.exp (-lineHomeomorph (firstPoint q : Line))=_
      rw [show lineHomeomorph (firstPoint q : Line)=(q:Plane) 0 from xLinear_real _]
    rw [Hexp,hyperForward_1]
    fin_cases i <;> fin_cases j <;> simp [stripDx_basis,Real.exp_neg,inv_pow,one_div]
    rw [← pow_two,div_self (by positivity)]
  exact congrArg (fun b : TangentBilin (ι:=Fin 2) q => b v w) H

theorem expNeg_deriv (x : ℝ) : deriv expNegFun x= -expNegFun x := by
  have H := (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id' x).neg)
  change HasDerivAt expNegFun _ x at H
  rw [H.deriv]
  unfold expNegFun
  ring
theorem expNeg_second (x : ℝ) : deriv (deriv expNegFun) x=expNegFun x := by
  rw [show deriv expNegFun = -expNegFun from funext expNeg_deriv,deriv.neg,expNeg_deriv,neg_neg]

/-- Math Workspace anchor: h-3c6f2c0196b2875a
The true upper half-plane metric, in its actual smooth global logarithmic
coordinates, has constant sectional curvature -1. -/
theorem hyper_log_K (q : ↥fullDomain) :
    sectionalCurvature hyperLogMetric q (wholeSection q rfl)= -1 := by
  unfold hyperLogMetric
  rw [restricted_sectional (I:=realAxis) (J:=realAxis) expNegFun expNeg_smooth
    (fun x _=>expNeg_pos x) q,expNeg_second,neg_div,div_self (expNeg_pos _).ne']

theorem hyper_every_point_K (p : ↥upperDomain) :
    ∃ q : ↥fullDomain, hyperForward q=p ∧ sectionalCurvature hyperLogMetric q (wholeSection q rfl)= -1 :=
  ⟨hyperBackward p,hyper_right_inverse p,hyper_log_K _⟩


/-- A global chart-independent curvature function for the constructed
genuine atlas of the actual unit sphere. -/
def sphereGlobalK (p : UnitSphere) : ℝ :=
  sphereK (Classical.choose (exists_sphere_orientation p)) p
    (Classical.choose_spec (exists_sphere_orientation p))

theorem sphereGlobalK_reading (A : Space3 ≃ₗᵢ[ℝ] Space3) (p : UnitSphere)
    (hp : p∈(sphereChart A).source) : sphereGlobalK p=sphereK A p hp :=
  sphereK_agrees _ A p _ hp

theorem sphereGlobalK_one (p : UnitSphere) : sphereGlobalK p=1 :=
  sphereK_eq_one _ p _

theorem sphereGlobalK_continuous : Continuous sphereGlobalK := by
  rw [show sphereGlobalK=(fun _ : UnitSphere => (1:ℝ)) from funext sphereGlobalK_one]
  exact continuous_const

open MathLibrary.DifferentialGeometry.PolarConnection in
theorem euclidean_polar_nonzero_coeff (p : Param) :
    coefficients polarNabla 1 0 1 p≠0 := by
  rw [polar_coefficients]
  change (r p)⁻¹≠0
  exact inv_ne_zero (radius_pos p).ne'

-- Independent native upper-half-plane curvature computation. This agrees
-- with the actual log-coordinate computation without assuming invariance.
def hyperV : Scalar upperDomain := stripCoord (I:=realAxis) (J:=positiveAxis) 1

def hyperVI : Scalar upperDomain :=
  ⟨fun p => (hyperV p)⁻¹,hyperV.contMDiff.inv₀
    (fun p => (show 0<(p:Plane) 1 from p.property.2).ne')⟩

theorem hyperVI_mul : hyperVI*hyperV=1 := by
  apply ContMDiffMap.ext
  intro p
  change ((p:Plane) 1)⁻¹ * ((p:Plane) 1)=1
  exact inv_mul_cancel₀ (show 0<(p:Plane) 1 from p.property.2).ne'
theorem hyper_mulVI : hyperV*hyperVI=1 := by rw [mul_comm,hyperVI_mul]

theorem hyperV_partial (i : Fin 2) : partialD i hyperV = if i=1 then 1 else 0 :=
  strip_partial_coord i 1

theorem hyperVI_partial (i : Fin 2) :
    partialD i hyperVI = -(partialD i hyperV * hyperVI * hyperVI) := by
  have H := congrArg (partialD i) hyper_mulVI
  rw [partial_mul,partial_one] at H
  calc
    _ = hyperVI*(hyperV*partialD i hyperVI) := by rw [← mul_assoc,hyperVI_mul,one_mul]
    _ = hyperVI*(-(partialD i hyperV*hyperVI)) := by rw [eq_neg_of_add_eq_zero_right H]
    _ = _ := by ring

theorem hyper_weight_eq : upperWeight=hyperVI*hyperVI := by
  ext p
  change ((p:Plane) 1)⁻¹^2 = ((p:Plane) 1)⁻¹*((p:Plane) 1)⁻¹
  ring

theorem hyper_matrix : metricMatrix hyperMetric=!![upperWeight,0;0,upperWeight] := by
  ext i j p
  change hyperMetric.bilinear p (tangentBasis p i) (tangentBasis p j)=_
  rw [hyper_reading,stripDx_basis,stripDx_basis,stripDx_basis,stripDx_basis]
  fin_cases i <;> fin_cases j <;> simp [upperWeight,inv_pow,one_div]

theorem hyper_inverse_matrix :
    inverseMetric hyperMetric=!![hyperV*hyperV,0;0,hyperV*hyperV] := by
  apply Matrix.left_inv_eq_left_inv (inverseMetric_mul hyperMetric)
  rw [hyper_matrix,hyper_weight_eq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  all_goals
    calc
      _ = (hyperV*hyperVI)*(hyperV*hyperVI) := by ring
      _ = 1 := by rw [hyper_mulVI,one_mul]

theorem hyper_christoffel (k i j : Fin 2) :
    christoffel hyperMetric k i j =
      if k=1 ∧ i=0 ∧ j=0 then hyperVI
      else if (k=0 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0))) ∨ (k=1 ∧ i=1 ∧ j=1) then -hyperVI
      else 0 := by
  rw [christoffel_formula,hyper_inverse_matrix,hyper_matrix,hyper_weight_eq]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two,partial_mul,hyperVI_partial,hyperV_partial]
  all_goals
    apply ContMDiffMap.ext
    intro p
    simp [hyperV,hyperVI,stripCoord,halfScalar,ContMDiffMap.coe_mul,ContMDiffMap.coe_add,
      ContMDiffMap.coe_neg]
    field_simp [(show 0<(p:Plane) 1 from p.property.2).ne']
    norm_num [ContMDiffMap.const]

def hyperNabla : Connection upperDomain := leviCivita hyperMetric

theorem hyper_coeff (k i j : Fin 2) :
    coefficients hyperNabla k i j =
      if k=1 ∧ i=0 ∧ j=0 then hyperVI
      else if (k=0 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0))) ∨ (k=1 ∧ i=1 ∧ j=1) then -hyperVI
      else 0 := by rw [hyperNabla,leviCivita_coefficients,hyper_christoffel]

abbrev Hx : VField upperDomain := unit 0
abbrev Hy : VField upperDomain := unit 1

theorem hyper_XX : hyperNabla.nabla Hx Hx=scale hyperVI Hy := by
  funext k
  change coefficients hyperNabla k 0 0=_
  fin_cases k <;> simp [hyper_coeff]

theorem hyper_XY : hyperNabla.nabla Hx Hy=scale (-hyperVI) Hx := by
  funext k
  change coefficients hyperNabla k 0 1=_
  fin_cases k <;> simp [hyper_coeff]

theorem hyper_YX : hyperNabla.nabla Hy Hx=scale (-hyperVI) Hx := by
  funext k
  change coefficients hyperNabla k 1 0=_
  fin_cases k <;> simp [hyper_coeff]

theorem hyper_YY : hyperNabla.nabla Hy Hy=scale (-hyperVI) Hy := by
  funext k
  change coefficients hyperNabla k 1 1=_
  fin_cases k <;> simp [hyper_coeff]

theorem hyper_Rxyy : curvature hyperNabla Hx Hy Hy=scale (-(hyperVI*hyperVI)) Hx := by
  simp only [curvature,hyper_XY,hyper_YY,bracket_units,map_zero,LinearMap.zero_apply,
    sub_zero,hyperNabla.leibniz,direction_unit,hyper_YX]
  funext k
  simp only [scale_apply,Pi.add_apply,Pi.sub_apply]
  have H0 := map_neg (partialLinear (U:=upperDomain) 0) hyperVI
  have H1 := map_neg (partialLinear (U:=upperDomain) 1) hyperVI
  change partialD 0 (-hyperVI) = -partialD 0 hyperVI at H0
  change partialD 1 (-hyperVI) = -partialD 1 hyperVI at H1
  rw [H0,H1,hyperVI_partial,hyperVI_partial,hyperV_partial,hyperV_partial]
  norm_num
  by_cases hk : k=0 <;> simp [hk]

theorem hyper_native_curvature (p : ↥upperDomain) :
    sectionalCurvature hyperMetric p (wholeSection p rfl)= -1 := by
  rw [K_coordinate,sectionalRatio,curvature4]
  have H : curvatureAt hyperNabla p (tangentBasis p 0) (tangentBasis p 1) (tangentBasis p 1) =
      (-(hyperVI p*hyperVI p)) • tangentBasis p 0 := by
    rw [← unit_realization 0 p,← unit_realization 1 p,curvatureAt_fields]
    change realize (curvature hyperNabla Hx Hy Hy) p=_
    rw [hyper_Rxyy,scale_realization]
    rfl
  change hyperMetric.bilinear p (curvatureAt hyperNabla p _ _ _) _ / _=_
  rw [H,map_smul,LinearMap.smul_apply,smul_eq_mul,gramDet]
  simp only [hyper_reading,stripDx_basis]
  have hp : ((p:Plane) 1)≠0 := (show 0<(p:Plane) 1 from p.property.2).ne'
  change (-(((p:Plane) 1)⁻¹*((p:Plane) 1)⁻¹))*_ / _ = _
  norm_num
  field_simp [hp]


theorem cylinder_derivative_lengths (r : ℝ) (hr : 0<r) (q : Plane) :
    ‖fderiv ℝ (cylinderRaw r) q (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖=1 ∧
    ‖fderiv ℝ (cylinderRaw r) q (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖=r ∧
    ⟪fderiv ℝ (cylinderRaw r) q (EuclideanSpace.basisFun (Fin 2) ℝ 0),
      fderiv ℝ (cylinderRaw r) q (EuclideanSpace.basisFun (Fin 2) ℝ 1)⟫_ℝ=0 := by
  obtain ⟨h0,h1⟩ := cylinder_raw_derivs r q
  rw [h0,h1]
  have H₀ : ‖vec3 0 0 1‖^2=1 := by rw [← real_inner_self_eq_norm_sq,vec3_dot]; norm_num
  have H₁ : ‖vec3 (-r*Real.sin (q 1)) (r*Real.cos (q 1)) 0‖^2=r^2 := by
    rw [← real_inner_self_eq_norm_sq,vec3_dot]
    linear_combination r^2*Real.sin_sq_add_cos_sq (q 1)
  refine ⟨?_,?_,?_⟩
  · nlinarith [norm_nonneg (vec3 0 0 1)]
  · nlinarith [norm_nonneg (vec3 (-r*Real.sin (q 1)) (r*Real.cos (q 1)) 0)]
  · rw [vec3_dot]; ring

def northPole : UnitSphere := ⟨vec3 0 0 1,by norm_num⟩
def southPole : UnitSphere := ⟨vec3 0 0 (-1),by norm_num⟩

theorem sphere_original_poles_excluded_and_curvature :
    northPole∉(sphereChart (LinearIsometryEquiv.refl ℝ Space3)).source ∧
    southPole∉(sphereChart (LinearIsometryEquiv.refl ℝ Space3)).source ∧
    sphereGlobalK northPole=1 ∧ sphereGlobalK southPole=1 := by
  refine ⟨?_,?_,sphereGlobalK_one _,sphereGlobalK_one _⟩
  · change ¬ 0<(vec3 0 0 1) 0
    norm_num
  · change ¬ 0<(vec3 0 0 (-1)) 0
    norm_num


end
end MathLibrary.DifferentialGeometry.CurvatureExamples
