import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

open Set Function Filter Metric
open scoped Topology
namespace MathLibrary.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The chapter explicitly imports the C¹ maximal local-flow theorem in
finite dimensions as a prerequisite. Its relevant conclusions are recorded
here, not proved or asserted as global existence. Arguments are ordered
(state,time); values outside the actual open domain have no flow semantics. -/
structure C1LocalFlow (U : Set E) (X : E → E) where
  domain : Set (E × ℝ)
  curve : E × ℝ → E
  open_domain : IsOpen domain
  smooth : ContDiffOn ℝ 1 curve domain
  range_mem : MapsTo curve domain U
  initial_mem : ∀ x ∈ U, (x,0) ∈ domain
  initial : ∀ x ∈ U, curve (x,0) = x
  time_ordConnected : ∀ x ∈ U, OrdConnected {t | (x,t) ∈ domain}
  velocity : ∀ x t, (x,t) ∈ domain →
    HasDerivAt (fun s => curve (x,s)) (X (curve (x,t))) t
  translate_domain : ∀ x s, (x,s) ∈ domain → ∀ t,
    (curve (x,s),t) ∈ domain ↔ (x,s+t) ∈ domain
  translate_value : ∀ x s t, (x,s) ∈ domain → (curve (x,s),t) ∈ domain →
    curve (curve (x,s),t) = curve (x,s+t)

/-- A genuine one-dimensional continuous linear map with nonzero value at
one is invertible; the inverse is scalar multiplication by the reciprocal. -/
theorem real_clm_invertible_of_one_ne_zero (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) :
    L.IsInvertible := by
  have hL (r : ℝ) : L r = r * L 1 := by
    simpa [smul_eq_mul] using L.map_smul r (1:ℝ)
  let M : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := M)
  · apply ContinuousLinearMap.ext
    intro r
    change L ((L 1)⁻¹*r) = r
    rw [hL ((L 1)⁻¹*r)]
    field_simp [h]
  · apply ContinuousLinearMap.ext
    intro r
    change (L 1)⁻¹ * L r = r
    rw [hL r]
    field_simp [h]

omit [CompleteSpace E] in
/-- The partial time derivative is the derivative along the actual fixed
state time curve at the point, not an assumed coordinate formula. -/
theorem c1_local_flow_partial_time {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (T : ℝ) (hp : (p,T) ∈ Φ.domain) :
    fderiv ℝ Φ.curve (p,T) (0,1) = X (Φ.curve (p,T)) := by
  have hΦ := (Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hp)).differentiableAt (by norm_num)
  have harg : HasDerivAt (fun t : ℝ => (p,t)) ((0:E),1) T :=
    (hasDerivAt_const T p).prodMk (hasDerivAt_id T)
  have h := hΦ.hasFDerivAt.comp_hasDerivAt T harg
  exact h.unique (Φ.velocity p T hp)

/-- The implicit scalar time equation, using the actual Mathlib implicit
function theorem and shrinking to a common symmetric positive time window.
No existence or uniqueness of a return branch is assumed. -/
theorem scalar_implicit_positive_window (F : E × ℝ → ℝ) (p : E) (T : ℝ)
    (hT : 0 < T) (hF : ContDiffAt ℝ 1 F (p,T)) (hzero : F (p,T) = 0)
    (hpartial : fderiv ℝ F (p,T) (0,1) ≠ 0)
    (S : Set (E × ℝ)) (hS : S ∈ 𝓝 (p,T)) (N : Set E) (hN : N ∈ 𝓝 p) :
    ∃ W : Set E, ∃ δ : ℝ, ∃ τ : E → ℝ,
      IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧ 0 < δ ∧ δ < T ∧
      W ×ˢ Ioo (T-δ) (T+δ) ⊆ S ∧ ContDiffOn ℝ 1 τ W ∧ τ p = T ∧
      ∀ x ∈ W, τ x ∈ Ioo (T-δ) (T+δ) ∧
        ∀ t ∈ Ioo (T-δ) (T+δ), F (x,t) = 0 ↔ t = τ x := by
  have hi : (fderiv ℝ F (p,T) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    real_clm_invertible_of_one_ne_zero _ hpartial
  let τ := hF.implicitFunction (by norm_num : (1 : WithTop ℕ∞) ≠ 0) hi
  have hτp : τ p = T := hF.implicitFunction_apply_self _ hi
  have hτC : ContDiffAt ℝ 1 τ p := hF.contDiffAt_implicitFunction _ hi
  have hgraph : {q : E × ℝ | F q = 0 ↔ q.2 = τ q.1} ∈ 𝓝 (p,T) := by
    filter_upwards [hF.eventually_apply_eq_iff_implicitFunction
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0) hi] with q hq
    simpa [τ,hzero,eq_comm] using hq
  obtain ⟨V,hV,J,hJ,hprod⟩ := mem_nhds_prod_iff.mp (inter_mem hS hgraph)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hJ
  let δ := min r T/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδT : δ < T := by dsimp [δ]; linarith [min_le_right r T]
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r T]
  let I := Ioo (T-δ) (T+δ)
  have hI : I ∈ 𝓝 T := Ioo_mem_nhds (by linarith) (by linarith)
  have hIJ : I ⊆ J := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hpre : τ ⁻¹' I ∈ 𝓝 p := hτC.continuousAt (by rw [hτp]; exact hI)
  have hCnear : {x | ContDiffAt ℝ 1 τ x} ∈ 𝓝 p := hτC.eventually (by simp)
  obtain ⟨W,hWsub,hWo,hWp⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem hV hN)
    (inter_mem hpre hCnear))
  have hWV : W ⊆ V := fun x hx => (hWsub hx).1.1
  have hWN : W ⊆ N := fun x hx => (hWsub hx).1.2
  have hWIt : ∀ x ∈ W, τ x ∈ I := fun x hx => (hWsub hx).2.1
  have hWcont : ContDiffOn ℝ 1 τ W :=
    by
      intro x hx
      have hc : ContDiffAt ℝ 1 τ x := (hWsub hx).2.2
      exact hc.contDiffWithinAt
  refine ⟨W,δ,τ,hWo,hWp,hWN,hδ,hδT, ?_,hWcont,hτp,?_⟩
  · intro q hq
    exact (hprod ⟨hWV hq.1,hIJ hq.2⟩).1
  · intro x hx
    exact ⟨hWIt x hx,fun t ht => (hprod ⟨hWV hx,hIJ ht⟩).2⟩

/-- Actual return branch with a common positive time window. The predicate
records exact local zero-set uniqueness, not first-return uniqueness. The
ambient C¹ return map restricts to the embedded section, with its actual
values in that section. -/
structure PoincareBranch {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (T : ℝ) (N : Set E) (h : E → ℝ) where
  states : Set E
  δ : ℝ
  time : E → ℝ
  open_states : IsOpen states
  center_mem : p ∈ states
  states_subset : states ⊆ N
  δ_pos : 0 < δ
  δ_lt : δ < T
  valid : ∀ x ∈ states, ∀ t ∈ Ioo (T-δ) (T+δ),
    (x,t) ∈ Φ.domain ∧ Φ.curve (x,t) ∈ N
  time_smooth : ContDiffOn ℝ 1 time states
  time_center : time p = T
  time_mem : ∀ x ∈ states, time x ∈ Ioo (T-δ) (T+δ)
  unique : ∀ x ∈ states, ∀ t ∈ Ioo (T-δ) (T+δ),
    h (Φ.curve (x,t)) = 0 ↔ t = time x

namespace PoincareBranch

def returnMap {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (x : E) : E := Φ.curve (x,B.time x)

omit [CompleteSpace E] in
theorem returnMap_mem_section {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (x : E) (hx : x ∈ B.states) :
    B.returnMap x ∈ N ∩ h ⁻¹' {0} :=
  ⟨(B.valid x hx _ (B.time_mem x hx)).2,
    (B.unique x hx _ (B.time_mem x hx)).mpr rfl⟩

omit [CompleteSpace E] in
theorem returnMap_smooth {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) :
    ContDiffOn ℝ 1 B.returnMap B.states := by
  apply Φ.smooth.comp (contDiffOn_id.prodMk B.time_smooth)
  intro x hx
  exact (B.valid x hx _ (B.time_mem x hx)).1

omit [CompleteSpace E] in
theorem returnMap_center {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (hp : Φ.curve (p,T) = p) : B.returnMap p = p := by
  simp [returnMap,B.time_center,hp]

/-- The return map on the true section subtype, rather than a total map
whose values outside its admissible domain are mistakenly interpreted. -/
noncomputable def sectionReturn {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) :
    ↥(B.states ∩ (N ∩ h ⁻¹' {0})) → ↥(N ∩ h ⁻¹' {0}) :=
  fun x => ⟨B.returnMap x,B.returnMap_mem_section x x.property.1⟩

omit [CompleteSpace E] in
theorem sectionReturn_continuous {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) : Continuous B.sectionReturn :=
  ((B.returnMap_smooth.mono inter_subset_left).continuousOn.restrict).subtype_mk _

end PoincareBranch

/-- Math Workspace anchor: h-ff455fc9a2f6c1bf
Actual construction of the source's return branch from the stated
finite-dimensional C¹ local-flow prerequisite and transversality. -/
theorem poincare_return_branch {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (T : ℝ) (hT : 0 < T) (hpT : (p,T) ∈ Φ.domain)
    (hp : Φ.curve (p,T) = p)
    (N : Set E) (hN : IsOpen N) (hpN : p ∈ N) (h : E → ℝ)
    (hh : ContDiffOn ℝ 1 h N) (hzero : h p = 0)
    (htrans : fderiv ℝ h p (X p) ≠ 0) :
    ∃ B : PoincareBranch Φ p T N h,
      ContDiffOn ℝ 1 B.returnMap (B.states ∩ (N ∩ h ⁻¹' {0})) ∧
      MapsTo B.returnMap (B.states ∩ (N ∩ h ⁻¹' {0})) (N ∩ h ⁻¹' {0}) ∧
      B.returnMap p = p := by
  have hΦC := Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hpT)
  have hhC := hh.contDiffAt (hN.mem_nhds hpN)
  let F : E × ℝ → ℝ := h ∘ Φ.curve
  have hFC : ContDiffAt ℝ 1 F (p,T) :=
    (hp.symm ▸ hhC).comp (p,T) hΦC
  have hFzero : F (p,T) = 0 := by simp [F,hp,hzero]
  have hΦD := hΦC.differentiableAt (by norm_num)
  have hhD := hhC.differentiableAt (by norm_num)
  have hdF : HasFDerivAt F (fderiv ℝ h p ∘L fderiv ℝ Φ.curve (p,T)) (p,T) :=
    by
      apply HasFDerivAt.comp (p,T) _ hΦD.hasFDerivAt
      rw [hp]
      exact hhD.hasFDerivAt
  have hFtrans : fderiv ℝ F (p,T) (0,1) ≠ 0 := by
    rw [hdF.fderiv,ContinuousLinearMap.comp_apply,c1_local_flow_partial_time Φ p T hpT,hp]
    exact htrans
  let S := Φ.domain ∩ Φ.curve ⁻¹' N
  have hS : S ∈ 𝓝 (p,T) := inter_mem (Φ.open_domain.mem_nhds hpT)
    (hΦC.continuousAt (by rw [hp]; exact hN.mem_nhds hpN))
  obtain ⟨W,δ,τ,hWo,hWp,hWN,hδ,hδT,hsub,hτ,hτp,hH⟩ :=
    scalar_implicit_positive_window F p T hT hFC hFzero hFtrans S hS N (hN.mem_nhds hpN)
  let B : PoincareBranch Φ p T N h := {
    states := W
    δ := δ
    time := τ
    open_states := hWo
    center_mem := hWp
    states_subset := hWN
    δ_pos := hδ
    δ_lt := hδT
    valid := fun x hx t ht => hsub ⟨hx,ht⟩
    time_smooth := hτ
    time_center := hτp
    time_mem := fun x hx => (hH x hx).1
    unique := fun x hx t ht => (hH x hx).2 t ht }
  exact ⟨B,B.returnMap_smooth.mono inter_subset_left,
    fun x hx => B.returnMap_mem_section x hx.1,B.returnMap_center hp⟩

omit [CompleteSpace E] in
/-- The fixed-time derivative is the state component of the joint derivative. -/
theorem c1_local_flow_partial_state {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (T : ℝ) (hp : (p,T) ∈ Φ.domain) (v : E) :
    fderiv ℝ Φ.curve (p,T) (v,0) = fderiv ℝ (fun x => Φ.curve (x,T)) p v := by
  have hΦ := (Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hp)).differentiableAt (by norm_num)
  have ha : HasFDerivAt (fun x : E => (x,T)) (ContinuousLinearMap.inl ℝ E ℝ) p := by
    convert (hasFDerivAt_id p).prodMk (hasFDerivAt_const T p) using 1
  have h := hΦ.hasFDerivAt.comp p ha
  exact congrArg (fun L : E →L[ℝ] E => L v) h.fderiv.symm

omit [CompleteSpace E] in
/-- Math Workspace anchor: h-077b1e97a61e00aa
The time derivative and return-map derivative including the time
correction, with genuine Fréchet derivatives of the return branch. -/
theorem poincare_return_derivatives {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (hN : IsOpen N)
    (hh : ContDiffOn ℝ 1 h N) (hp : Φ.curve (p,T) = p)
    (htrans : fderiv ℝ h p (X p) ≠ 0) :
    let A := fderiv ℝ (fun x => Φ.curve (x,T)) p
    let u := X p
    let ℓ := fderiv ℝ h p
    (∀ v : E, fderiv ℝ B.time p v = -(ℓ (A v))/(ℓ u)) ∧
    (∀ v : E, fderiv ℝ B.returnMap p v = A v - (ℓ (A v)/(ℓ u)) • u) ∧
    (∀ v : E, ℓ (fderiv ℝ B.returnMap p v) = 0) := by
  dsimp only
  let A := fderiv ℝ (fun x => Φ.curve (x,T)) p
  let u := X p
  let ℓ := fderiv ℝ h p
  let Dτ := fderiv ℝ B.time p
  let DQ := fderiv ℝ B.returnMap p
  have hpT : (p,T) ∈ Φ.domain := (B.valid p B.center_mem _ (by
    constructor <;> linarith [B.δ_pos])).1
  have hΦD := (Φ.smooth.contDiffAt (Φ.open_domain.mem_nhds hpT)).differentiableAt (by norm_num)
  have hτD := (B.time_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).differentiableAt (by norm_num)
  have hQD : HasFDerivAt B.returnMap (fderiv ℝ Φ.curve (p,T) ∘L
      (ContinuousLinearMap.id ℝ E).prod Dτ) p := by
    have harg := (hasFDerivAt_id p).prodMk hτD.hasFDerivAt
    have hΦD' : HasFDerivAt Φ.curve (fderiv ℝ Φ.curve (p,T)) (p,B.time p) := by
      rw [B.time_center]
      exact hΦD.hasFDerivAt
    exact hΦD'.comp p harg
  have hDQ (v : E) : DQ v = A v + Dτ v • u := by
    have hL := congrArg (fun L : E →L[ℝ] E => L v) hQD.fderiv
    change DQ v = fderiv ℝ Φ.curve (p,T) (v,Dτ v) at hL
    rw [hL,show (v,Dτ v) = (v,0)+(0,Dτ v) by simp, map_add,
      c1_local_flow_partial_state Φ p T hpT v]
    change A v + fderiv ℝ Φ.curve (p,T) (0,Dτ v) = A v + Dτ v • u
    rw [show ((0:E),Dτ v) = Dτ v • ((0:E),(1:ℝ)) by simp, map_smul,
      c1_local_flow_partial_time Φ p T hpT,hp]
  have hhD := (hh.contDiffAt (hN.mem_nhds (B.states_subset B.center_mem))).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (h ∘ B.returnMap) (ℓ ∘L DQ) p := by
    have hhd : HasFDerivAt h ℓ (B.returnMap p) := by
      rw [B.returnMap_center hp]
      exact hhD.hasFDerivAt
    have hqd : HasFDerivAt B.returnMap DQ p := by
      rw [show DQ = _ from hQD.fderiv]
      exact hQD
    exact hhd.comp p hqd
  have hev : h ∘ B.returnMap =ᶠ[𝓝 p] fun _ => (0:ℝ) := by
    filter_upwards [B.open_states.mem_nhds B.center_mem] with x hx
    exact (B.returnMap_mem_section x hx).2
  have hz : ℓ ∘L DQ = 0 := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const 0 p)
  have hzero (v : E) : ℓ (DQ v) = 0 := congrArg (fun L : E →L[ℝ] ℝ => L v) hz
  have ht (v : E) : Dτ v = -(ℓ (A v))/(ℓ u) := by
    have hzv := hzero v
    rw [hDQ,map_add,map_smul,smul_eq_mul] at hzv
    apply (eq_div_iff htrans).mpr
    linarith
  refine ⟨ht,?_,hzero⟩
  intro v
  rw [hDQ,ht,neg_div,neg_smul,sub_eq_add_neg]

/-- A tangent vector is an actual velocity of a differentiable ambient
curve through the base point, with its values eventually in the section. -/
def SectionTangent (N : Set E) (h : E → ℝ) (p v : E) : Prop :=
  ∃ q : ℝ → E, q 0 = p ∧ HasDerivAt q v 0 ∧
    ∀ᶠ s in 𝓝 (0:ℝ), q s ∈ N ∩ h ⁻¹' {0}

omit [CompleteSpace E] in
/-- Every genuine section-curve velocity lies in the kernel of Dh. -/
theorem section_tangent_kernel {N : Set E} {h : E → ℝ} {p v : E}
    (hh : DifferentiableAt ℝ h p) (hv : SectionTangent N h p v) :
    fderiv ℝ h p v = 0 := by
  obtain ⟨q,hq,hqd,hmem⟩ := hv
  have hd : HasFDerivAt h (fderiv ℝ h p) (q 0) := by rw [hq]; exact hh.hasFDerivAt
  have hder := hd.comp_hasDerivAt 0 hqd
  have he : (fun s => h (q s)) =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [hmem] with s hs
    exact hs.2
  exact (hder.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (0:ℝ))

omit [CompleteSpace E] in
/-- For a regular real level set, every vector in the kernel is realized
as an actual section-curve derivative, by a genuine scalar implicit solve.
Thus the real tangent-space semantics do not rely on a surrogate vector. -/
theorem section_tangent_iff_kernel {N : Set E} {h : E → ℝ} {p : E}
    (hN : IsOpen N) (hpN : p ∈ N) (hh : ContDiffOn ℝ 1 h N)
    (hzero : h p = 0) (u : E) (hu : fderiv ℝ h p u ≠ 0) (v : E) :
    SectionTangent N h p v ↔ fderiv ℝ h p v = 0 := by
  let ℓ := fderiv ℝ h p
  have hhC := hh.contDiffAt (hN.mem_nhds hpN)
  have hhD := hhC.differentiableAt (by norm_num)
  refine ⟨section_tangent_kernel hhD,?_⟩
  intro hv
  let G : ℝ × ℝ → E := fun q => p+q.1 • v+(q.2-1) • u
  let F : ℝ × ℝ → ℝ := h ∘ G
  have hGp : G (0,1) = p := by simp [G]
  have hGC : ContDiff ℝ 1 G := by dsimp [G]; fun_prop
  have hF : ContDiffAt ℝ 1 F (0,1) := (hGp.symm ▸ hhC).comp _ hGC.contDiffAt
  have hF0 : F (0,1) = 0 := by simp [F,hGp,hzero]
  have htime : HasDerivAt (fun z : ℝ => G (0,z)) u 1 := by
    have h := (((hasDerivAt_id (1:ℝ)).sub_const 1).smul_const u).const_add p
    simpa [G] using h
  have hFtime : HasDerivAt (fun z : ℝ => F (0,z)) (ℓ u) 1 := by
    have hhd : HasFDerivAt h ℓ (G (0,1)) := by rw [hGp]; exact hhD.hasFDerivAt
    exact hhd.comp_hasDerivAt 1 htime
  have hFx : fderiv ℝ F (0,1) (0,1) = ℓ u := by
    have hfD := hF.differentiableAt (by norm_num)
    have ha : HasDerivAt (fun z : ℝ => ((0:ℝ),z)) ((0:ℝ),1) 1 :=
      (hasDerivAt_const (1:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (1:ℝ))
    exact (hfD.hasFDerivAt.comp_hasDerivAt 1 ha).unique hFtime
  have htrans : fderiv ℝ F (0,1) (0,1) ≠ 0 := by rw [hFx]; exact hu
  obtain ⟨W,d,τ,hWo,hW0,_,_,_,_,hτ,hτ0,heq⟩ :=
    scalar_implicit_positive_window F 0 1 (by norm_num) hF hF0 htrans univ univ_mem univ univ_mem
  let q : ℝ → E := fun s => G (s,τ s)
  have hq0 : q 0 = p := by simp [q,G,hτ0]
  have hdτ := (hτ.contDiffAt (hWo.mem_nhds hW0)).differentiableAt (by norm_num)
  let k := deriv τ 0
  have hqd : HasDerivAt q (v+k • u) 0 := by
    have ha := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
    have hb := (hdτ.hasDerivAt.sub_const 1).smul_const u
    simpa [q,G,k] using ha.add hb
  have hqN : ∀ᶠ s in 𝓝 (0:ℝ), q s ∈ N :=
    hqd.continuousAt.eventually_mem (by rw [hq0]; exact hN.mem_nhds hpN)
  have hqS : ∀ᶠ s in 𝓝 (0:ℝ), q s ∈ N ∩ h ⁻¹' {0} := by
    filter_upwards [hqN,hWo.mem_nhds hW0] with s hsN hsW
    exact ⟨hsN, ((heq s hsW).2 (τ s) (heq s hsW).1).mpr rfl⟩
  have hz := section_tangent_kernel hhD ⟨q,hq0,hqd,hqS⟩
  rw [map_add,map_smul,smul_eq_mul,hv,zero_add] at hz
  have hk : k = 0 := (mul_eq_zero.mp hz).resolve_right hu
  exact ⟨q,hq0,by simpa [hk] using hqd,hqS⟩

omit [CompleteSpace E] in
/-- On any genuine section curve, the ambient derivative formula computes
the actual return-point curve derivative and that derivative is tangent. -/
theorem poincare_tangent_derivative {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (hN : IsOpen N)
    (hh : ContDiffOn ℝ 1 h N) (hp : Φ.curve (p,T) = p)
    (htrans : fderiv ℝ h p (X p) ≠ 0)
    (q : ℝ → E) (v : E) (hq0 : q 0 = p) (hqd : HasDerivAt q v 0)
    (hqS : ∀ᶠ s in 𝓝 (0:ℝ), q s ∈ N ∩ h ⁻¹' {0}) :
    let A := fderiv ℝ (fun x => Φ.curve (x,T)) p
    let ℓ := fderiv ℝ h p
    HasDerivAt (B.returnMap ∘ q) (A v - (ℓ (A v)/(ℓ (X p))) • X p) 0 ∧
    SectionTangent N h p (A v - (ℓ (A v)/(ℓ (X p))) • X p) := by
  dsimp only
  have hD := (B.returnMap_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).differentiableAt
    (by norm_num)
  have hD' : HasFDerivAt B.returnMap (fderiv ℝ B.returnMap p) (q 0) := by
    rw [hq0]; exact hD.hasFDerivAt
  have hd := hD'.comp_hasDerivAt 0 hqd
  have hformula := (poincare_return_derivatives B hN hh hp htrans).2.1 v
  rw [hformula] at hd
  have hqW : ∀ᶠ s in 𝓝 (0:ℝ), q s ∈ B.states := hqd.continuousAt.eventually_mem
    (by rw [hq0]; exact B.open_states.mem_nhds B.center_mem)
  have hmem : ∀ᶠ s in 𝓝 (0:ℝ), (B.returnMap ∘ q) s ∈ N ∩ h ⁻¹' {0} := by
    filter_upwards [hqW,hqS] with s hs _
    exact B.returnMap_mem_section (q s) hs
  exact ⟨hd,⟨B.returnMap ∘ q,by simp [hq0,B.returnMap_center hp],hd,hmem⟩⟩

omit [CompleteSpace E] in
/-- On a sufficiently small neighborhood of the periodic point the branch
near twice a period equals two successive branches near the original period,
including their actual return times and states. -/
theorem poincare_double_branch_identity {U : Set E} {X : E → E} {Φ : C1LocalFlow U X}
    {p : E} {T : ℝ} {N : Set E} {h : E → ℝ}
    (B : PoincareBranch Φ p T N h) (B₂ : PoincareBranch Φ p (2*T) N h)
    (hp : Φ.curve (p,T) = p) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ B.states ∩ B₂.states ∧
      ∀ x ∈ W, B.returnMap x ∈ B.states ∧
        B₂.time x = B.time x + B.time (B.returnMap x) ∧
        B₂.returnMap x = B.returnMap (B.returnMap x) := by
  have hPp := B.returnMap_center hp
  have htC := (B.time_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).continuousAt
  have hPC := (B.returnMap_smooth.contDiffAt (B.open_states.mem_nhds B.center_mem)).continuousAt
  have htP : ContinuousAt (B.time ∘ B.returnMap) p :=
    (by rw [hPp]; exact htC : ContinuousAt B.time (B.returnMap p)).comp hPC
  let σ : E → ℝ := fun x => B.time x+B.time (B.returnMap x)
  have hσC : ContinuousAt σ p := htC.add htP
  have hσp : σ p = 2*T := by simp [σ,hPp,B.time_center]; ring
  have hσnear : σ ⁻¹' Ioo (2*T-B₂.δ) (2*T+B₂.δ) ∈ 𝓝 p :=
    hσC (by rw [hσp]; exact Ioo_mem_nhds (by linarith [B₂.δ_pos]) (by linarith [B₂.δ_pos]))
  have hPnear : B.returnMap ⁻¹' B.states ∈ 𝓝 p :=
    hPC (by rw [hPp]; exact B.open_states.mem_nhds B.center_mem)
  obtain ⟨W,hW,hWo,hWp⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem (B.open_states.mem_nhds B.center_mem)
       (B₂.open_states.mem_nhds B₂.center_mem)) (inter_mem hPnear hσnear))
  refine ⟨W,hWo,hWp,fun x hx => (hW hx).1,?_⟩
  intro x hx
  have hx1 := (hW hx).1.1
  have hx2 := (hW hx).1.2
  have hPx : B.returnMap x ∈ B.states := (hW hx).2.1
  have hσx : σ x ∈ Ioo (2*T-B₂.δ) (2*T+B₂.δ) := (hW hx).2.2
  have hd1 := (B.valid x hx1 (B.time x) (B.time_mem x hx1)).1
  have hd2 := (B.valid (B.returnMap x) hPx _ (B.time_mem _ hPx)).1
  have he := Φ.translate_value x (B.time x) (B.time (B.returnMap x)) hd1 hd2
  have he' : B.returnMap (B.returnMap x) = Φ.curve (x,σ x) := he
  have hz : h (Φ.curve (x,σ x)) = 0 := by
    rw [← he']
    exact (B.returnMap_mem_section _ hPx).2
  have hτ := (B₂.unique x hx2 (σ x) hσx).mp hz
  refine ⟨hPx,hτ.symm,?_⟩
  rw [PoincareBranch.returnMap,hτ.symm]
  exact he'.symm

/-- Math Workspace anchor: h-b3dac7bcb243c1ac
Source exercise 4.3: the period 2T is genuinely available by the given
local-flow translation; construct both branches by the proven IFT theorem
and prove their local composition identity. -/
theorem poincare_double_return_exercise {U : Set E} {X : E → E} (Φ : C1LocalFlow U X)
    (p : E) (T : ℝ) (hT : 0 < T) (hpT : (p,T) ∈ Φ.domain)
    (hp : Φ.curve (p,T) = p)
    (N : Set E) (hN : IsOpen N) (hpN : p ∈ N) (h : E → ℝ)
    (hh : ContDiffOn ℝ 1 h N) (hzero : h p = 0)
    (htrans : fderiv ℝ h p (X p) ≠ 0) :
    (p,2*T) ∈ Φ.domain ∧ Φ.curve (p,2*T) = p ∧
    ∃ B : PoincareBranch Φ p T N h, ∃ B₂ : PoincareBranch Φ p (2*T) N h,
      ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ B.states ∩ B₂.states ∧
      ∀ x ∈ W ∩ (N ∩ h ⁻¹' {0}), B.returnMap x ∈ B.states ∩ (N ∩ h ⁻¹' {0}) ∧
        B₂.time x = B.time x + B.time (B.returnMap x) ∧
        B₂.returnMap x = B.returnMap (B.returnMap x) := by
  have hd : (Φ.curve (p,T),T) ∈ Φ.domain := by rw [hp]; exact hpT
  have h2d := (Φ.translate_domain p T hpT T).mp hd
  have h2v := Φ.translate_value p T T hpT hd
  rw [hp,hp,← two_mul] at h2v
  rw [← two_mul] at h2d
  obtain ⟨B,_,_,_⟩ := poincare_return_branch Φ p T hT hpT hp N hN hpN h hh hzero htrans
  obtain ⟨B₂,_,_,_⟩ := poincare_return_branch Φ p (2*T) (by positivity) h2d h2v.symm
    N hN hpN h hh hzero htrans
  obtain ⟨W,hWo,hWp,hsub,H⟩ := poincare_double_branch_identity B B₂ hp
  refine ⟨h2d,h2v.symm,B,B₂,W,hWo,hWp,hsub,?_⟩
  intro x hx
  obtain ⟨hb,ht,hr⟩ := H x hx.1
  exact ⟨⟨hb,B.returnMap_mem_section x (hsub hx.1).1⟩,ht,hr⟩

end MathLibrary.Dynamics
