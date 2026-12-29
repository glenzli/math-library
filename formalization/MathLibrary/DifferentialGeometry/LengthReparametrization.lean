import MathLibrary.DifferentialGeometry.PiecewiseLength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

namespace MathLibrary.DifferentialGeometry.LengthReparametrization
open Set Filter Manifold ChartedSpace IsManifold MeasureTheory
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PiecewiseLength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model (ι := ι)) M]
variable [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]

/-- A real local smooth extension of a parameter map at a point of a closed piece.
There is no requirement outside the piece, nor any nonzero derivative requirement. -/
structure ScalarExtension (φ : ℝ → ℝ) (a b t : ℝ) where
  left : ℝ
  right : ℝ
  toFun : ℝ → ℝ
  mem : t ∈ Ioo left right
  smooth : ContDiffOn ℝ ∞ toFun (Ioo left right)
  agrees : EqOn toFun φ (Icc a b ∩ Ioo left right)

structure ScalarPiece (φ : ℝ → ℝ) (a b : ℝ) where
  positive : a < b
  localExtension : ∀ t ∈ Icc a b, ScalarExtension φ a b t

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem scalar_hasDerivWithin {φ : ℝ → ℝ} {a b t : ℝ} (P : ScalarPiece φ a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt φ (derivWithin φ (Icc a b) t) (Icc a b) t := by
  let A := P.localExtension t ht
  have HA := (A.smooth.contDiffAt (isOpen_Ioo.mem_nhds A.mem)).differentiableAt (by simp)
  have HE : φ =ᶠ[𝓝[Icc a b] t] A.toFun := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hau
    exact (A.agrees ⟨hu,hau⟩).symm
  have HD := HA.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem HE ht
  rw [HD.derivWithin (uniqueDiffOn_Icc P.positive t ht)]
  exact HD

private theorem scalar_deriv_extension_eq {φ : ℝ → ℝ} {a b s t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b)
    (A : ScalarExtension φ a b s) (hA : t ∈ Ioo A.left A.right) :
    derivWithin φ (Icc a b) t = deriv A.toFun t := by
  have HA := (A.smooth.contDiffAt (isOpen_Ioo.mem_nhds hA)).differentiableAt (by simp)
  have HE : φ =ᶠ[𝓝[Icc a b] t] A.toFun := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hA)] with u hu hau
    exact (A.agrees ⟨hu,hau⟩).symm
  exact (HA.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem HE ht).derivWithin (uniqueDiffOn_Icc hab t ht)

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem scalar_deriv_continuous {φ : ℝ → ℝ} {a b : ℝ} (P : ScalarPiece φ a b) :
    ContinuousOn (derivWithin φ (Icc a b)) (Icc a b) := by
  intro t ht
  let A := P.localExtension t ht
  have HD := (A.smooth.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).continuousOn
  have H := (HD.continuousAt (isOpen_Ioo.mem_nhds A.mem)).continuousWithinAt (s := Icc a b)
  apply H.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hau
  exact scalar_deriv_extension_eq P.positive hu A hau

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem scalar_continuous {φ : ℝ → ℝ} {a b : ℝ} (P : ScalarPiece φ a b) :
    ContinuousOn φ (Icc a b) :=
  fun _ ht => (scalar_hasDerivWithin P ht).continuousWithinAt

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
def restrictScalar {φ : ℝ → ℝ} {a b c d : ℝ}
    (P : ScalarPiece φ a b) (h : Icc c d ⊆ Icc a b) (hcd : c < d) :
    ScalarPiece φ c d where
  positive := hcd
  localExtension t ht :=
    let A := P.localExtension t (h ht)
    { left := A.left
      right := A.right
      toFun := A.toFun
      mem := A.mem
      smooth := A.smooth
      agrees := fun _ hz => A.agrees ⟨h hz.1,hz.2⟩ }

/-- A finite ordered real-parameter subdivision. -/
inductive ScalarPieces (φ : ℝ → ℝ) : ℝ → ℝ → Type
  | singleton (a : ℝ) : ScalarPieces φ a a
  | cons {a b c : ℝ} : ScalarPiece φ a b → ScalarPieces φ b c → ScalarPieces φ a c

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem ScalarPieces.ordered {φ : ℝ → ℝ} {a b : ℝ} (P : ScalarPieces φ a b) : a ≤ b := by
  induction P with
  | singleton => exact le_rfl
  | cons head tail ih => exact head.positive.le.trans ih

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem ScalarPieces.continuousOn {φ : ℝ → ℝ} {a b : ℝ} (P : ScalarPieces φ a b) :
    ContinuousOn φ (Icc a b) := by
  induction P with
  | singleton => simp [Icc_self]
  | cons head tail ih =>
    rw [← Icc_union_Icc_eq_Icc head.positive.le tail.ordered]
    exact (scalar_continuous head).union_of_isClosed ih isClosed_Icc isClosed_Icc

/-- Any finite actual sequence of parameter breakpoints yields a parameter subdivision. -/
def ScalarPieces.ofPoints {φ : ℝ → ℝ} :
    (n : ℕ) → (ts : Fin (n+1) → ℝ) →
    (∀ i : Fin n, ScalarPiece φ (ts i.castSucc) (ts i.succ)) →
      ScalarPieces φ (ts 0) (ts (Fin.last n))
  | 0,ts,_ => .singleton (ts 0)
  | n+1,ts,H => .cons (H 0) (ScalarPieces.ofPoints n (fun i => ts i.succ) (fun i => H i.succ))

/-- Actual restriction of a smooth closed curve piece. -/
def restrictPiece {γ : ℝ → M} {a b c d : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) (h : Icc c d ⊆ Icc a b) (hcd : c < d) :
    SmoothPiece (ι := ι) γ c d where
  positive := hcd
  localExtension t ht :=
    let A := P.localExtension t (h ht)
    { arc := A.arc
      mem := A.mem
      agrees := fun _ hz => A.agrees ⟨h hz.1,hz.2⟩ }

/-- Finite actual piece chains concatenate at their shared endpoint. -/
def appendPieces {γ : ℝ → M} {a b c : ℝ}
    (P : Pieces (ι := ι) γ a b) (Q : Pieces (ι := ι) γ b c) : Pieces (ι := ι) γ a c :=
  match P with
  | .singleton _ => Q
  | .cons head tail => .cons head (appendPieces tail Q)

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem append_length (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a b c : ℝ} (P : Pieces (ι := ι) γ a b) (Q : Pieces (ι := ι) γ b c) :
    lengthSum g (appendPieces P Q) = lengthSum g P + lengthSum g Q := by
  rw [(lengthSum_canonical g P).2,(lengthSum_canonical g Q).2,
    (lengthSum_canonical g (appendPieces P Q)).2]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (lengthSum_canonical g P).1 (lengthSum_canonical g Q).1).symm

/-- Math Workspace anchor: h-5e071f7e66ea89ef
An actual finite subdivision may be restricted to any closed subinterval,
inserting new cut points only when they lie within an actual original piece. -/
noncomputable def restrictPieces {γ : ℝ → M} :
    {a b : ℝ} → Pieces (ι := ι) γ a b → {c d : ℝ} →
      a ≤ c → c ≤ d → d ≤ b → Pieces (ι := ι) γ c d
  | _,_,.singleton a,c,d,hac,hcd,hda => by
    have he : c = d := le_antisymm hcd (hda.trans hac)
    subst d
    exact .singleton c
  | a,b,.cons (b := t) head tail,c,d,hac,hcd,hdb => by
    classical
    by_cases he : c = d
    · subst d; exact .singleton c
    by_cases hd : d ≤ t
    · exact .cons (restrictPiece head (Icc_subset_Icc hac hd) (lt_of_le_of_ne hcd he)) (.singleton d)
    by_cases hc : t ≤ c
    · exact restrictPieces tail hc hcd hdb
    · exact .cons (restrictPiece head (Icc_subset_Icc hac le_rfl) (lt_of_not_ge hc))
        (restrictPieces tail le_rfl (le_of_not_ge hd) hdb)


/-- Math Workspace anchor: h-5e071f7e66ea89ef
Actual local composition extends smoothly near every point of a new closed
piece, including both endpoints. The scalar extension is shrunk only to ensure
its image lies in the actual manifold curve's local extension domain. -/
noncomputable def composePiece {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) (Q : ScalarPiece φ c d)
    (hmap : MapsTo φ (Icc c d) (Icc a b)) : SmoothPiece (ι := ι) (γ ∘ φ) c d where
  positive := Q.positive
  localExtension s hs := by
    classical
    let A := Q.localExtension s hs
    let B := P.localExtension (φ s) (hmap hs)
    let U := Ioo A.left A.right ∩ A.toFun ⁻¹' B.arc.domain
    have hU : IsOpen U :=
      A.smooth.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
    have hval : A.toFun s = φ s := A.agrees ⟨hs,A.mem⟩
    have hsU : s ∈ U := ⟨A.mem,by change A.toFun s ∈ B.arc.domain; rw [hval]; exact B.mem⟩
    let H := Metric.isOpen_iff.mp hU s hsU
    let ε := Classical.choose H
    have hε := (Classical.choose_spec H).1
    have hball := (Classical.choose_spec H).2
    have Hsub : Ioo (s-ε) (s+ε) ⊆ U := by
      intro u hu
      apply hball
      simp only [Metric.mem_ball,Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    let C : OpenCurve (ι := ι) (M := M) :=
      { left := s-ε
        right := s+ε
        toFun := B.arc.toFun ∘ A.toFun
        smooth := B.arc.smooth.comp
          ((A.smooth.mono (Hsub.trans inter_subset_left)).contMDiffOn)
          (fun _ hu => (Hsub hu).2) }
    exact
      { arc := C
        mem := ⟨by linarith,by linarith⟩
        agrees := by
          intro u hu
          have hAu := (Hsub hu.2).1
          have hBu := (Hsub hu.2).2
          have hv : A.toFun u = φ u := A.agrees ⟨hu.1,hAu⟩
          change B.arc.toFun (A.toFun u) = γ (φ u)
          rw [hv]
          change A.toFun u ∈ B.arc.domain at hBu
          rw [hv] at hBu
          exact B.agrees ⟨hmap hu.1,hBu⟩ }

omit [DecidableEq ι] in
private theorem piece_chart_hasDerivWithin {γ : ℝ → M} {a b t : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) (ht : t ∈ Icc a b)
    {e : OpenPartialHomeomorph M (Model (ι := ι))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M) (hp : γ t ∈ e.source) :
    HasDerivWithinAt (e ∘ γ) (derivWithin (e ∘ γ) (Icc a b) t) (Icc a b) t := by
  let A := P.localExtension t ht
  have hpa : A.arc.toFun t ∈ e.source := (A.agrees ⟨ht,A.mem⟩).symm ▸ hp
  have H := (contMDiffAt_of_mem_maximalAtlas he hpa).comp t
    (A.arc.smooth.contMDiffAt (isOpen_Ioo.mem_nhds A.mem))
  have HD := (H.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have HE : (e ∘ γ) =ᶠ[𝓝[Icc a b] t] (e ∘ A.arc.toFun) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds A.mem)] with u hu hau
    exact congrArg e (A.agrees ⟨hu,hau⟩).symm
  have Hd := HD.hasDerivWithinAt.congr_of_eventuallyEq_of_mem HE ht
  rw [Hd.derivWithin (uniqueDiffOn_Icc P.positive t ht)]
  exact Hd

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-5e071f7e66ea89ef
The actual closed-piece chain rule in the true curve-quotient tangent space.
No hypothesis on the sign or nonvanishing of the scalar derivative. -/
theorem compose_velocity {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d s : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) (Q : ScalarPiece φ c d)
    (hmap : MapsTo φ (Icc c d) (Icc a b)) (hs : s ∈ Icc c d) :
    pieceVelocity (composePiece P Q hmap) hs =
      derivWithin φ (Icc c d) s • pieceVelocity P (hmap hs) := by
  let e := chartAt (Model (ι := ι)) (γ (φ s))
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M := chart_mem_maximalAtlas (γ (φ s))
  have hp : γ (φ s) ∈ e.source := mem_chart_source _ _
  apply (coordinateLinearEquiv he hp).injective
  rw [map_smul,pieceVelocity_coordinate P (hmap hs) he hp]
  have HV := pieceVelocity_coordinate (composePiece P Q hmap) hs he
    (show (γ ∘ φ) s ∈ e.source from hp)
  have H := (piece_chart_hasDerivWithin P (hmap hs) he hp).scomp s (scalar_hasDerivWithin Q hs) hmap
  exact HV.trans (H.derivWithin (uniqueDiffOn_Icc Q.positive s hs))

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-5e071f7e66ea89ef
Length speed scales with the absolute value, not the signed derivative. -/
theorem compose_speed (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d s : ℝ}
    (P : SmoothPiece (ι := ι) γ a b) (Q : ScalarPiece φ c d)
    (hmap : MapsTo φ (Icc c d) (Icc a b)) (hs : s ∈ Icc c d) :
    pieceSpeed g (composePiece P Q hmap) s =
      |derivWithin φ (Icc c d) s| * pieceSpeed g P (φ s) := by
  rw [pieceSpeed_velocity g _ hs,pieceSpeed_velocity g P (hmap hs),compose_velocity P Q hmap hs]
  let v := pieceVelocity P (hmap hs)
  let r := derivWithin φ (Icc c d) s
  let b₀ := g.bilinear (γ (φ s))
  change Real.sqrt (b₀ (r • v) (r • v)) = |r| * Real.sqrt (b₀ v v)
  have H : b₀ (r • v) (r • v) = r^2 * b₀ v v := by
    simp [map_smul,LinearMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]
  rw [H,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs]

/-- Math Workspace anchor: h-5e071f7e66ea89ef
Local change of variables for a monotone actual scalar piece, with no
nonzero derivative assumption (nor strict monotonicity for this local formula). -/
theorem compose_piece_integral (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d : ℝ}
    (P : SmoothPiece (ι := ι) γ a b)
    (Q : ScalarPiece φ c d)
    (hmap : MapsTo φ (Icc c d) (Icc a b))
    (hmin : min (φ c) (φ d) = a) (hmax : max (φ c) (φ d) = b)
    (hm : MonotoneOn φ (Icc c d) ∨ AntitoneOn φ (Icc c d)) :
    (∫ s in c..d, pieceSpeed g (composePiece P Q hmap) s) =
      ∫ t in a..b, pieceSpeed g P t := by
  have Hc : c ∈ Icc c d := left_mem_Icc.mpr Q.positive.le
  have Hd : d ∈ Icc c d := right_mem_Icc.mpr Q.positive.le
  have hf : ContinuousOn (pieceSpeed g P) (φ '' uIcc c d) := (pieceSpeed_continuousOn g P).mono (by
    rw [uIcc_of_le Q.positive.le]
    rintro _ ⟨s,hs,rfl⟩
    exact hmap hs)
  have HC : (∫ s in c..d, pieceSpeed g P (φ s) * derivWithin φ (Icc c d) s) =
      ∫ t in φ c..φ d, pieceSpeed g P t :=
    intervalIntegral.integral_comp_mul_deriv''
      (by simpa only [uIcc_of_le Q.positive.le] using scalar_continuous Q)
      (by
        rw [min_eq_left Q.positive.le,max_eq_right Q.positive.le]
        intro s hs
        exact ((scalar_hasDerivWithin Q (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
      (by simpa only [uIcc_of_le Q.positive.le] using scalar_deriv_continuous Q) hf
  rcases hm with hm | hm
  · have he := hm Hc Hd Q.positive.le
    have H1 : φ c = a := (min_eq_left he).symm.trans hmin
    have H2 : φ d = b := (max_eq_right he).symm.trans hmax
    calc
      _ = ∫ s in c..d, pieceSpeed g P (φ s) * derivWithin φ (Icc c d) s := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le Q.positive.le]
        intro s hs
        rw [compose_speed g P Q hmap hs,abs_of_nonneg hm.derivWithin_nonneg,mul_comm]
      _ = ∫ t in φ c..φ d, pieceSpeed g P t := HC
      _ = _ := by rw [H1,H2]
  · have he := hm Hc Hd Q.positive.le
    have H1 : φ d = a := (min_eq_right he).symm.trans hmin
    have H2 : φ c = b := (max_eq_left he).symm.trans hmax
    calc
      _ = ∫ s in c..d, -(pieceSpeed g P (φ s) * derivWithin φ (Icc c d) s) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le Q.positive.le]
        intro s hs
        rw [compose_speed g P Q hmap hs,abs_of_nonpos hm.derivWithin_nonpos,neg_mul,mul_comm]
      _ = ∫ t in φ d..φ c, pieceSpeed g P t := by
        rw [intervalIntegral.integral_neg,HC,intervalIntegral.integral_symm (φ d) (φ c),neg_neg]
      _ = _ := by rw [H1,H2]



private theorem mono_maps_interval {φ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hm : MonotoneOn φ (Icc c d)) : MapsTo φ (Icc c d) (Icc (φ c) (φ d)) :=
  fun _ hs => ⟨hm (left_mem_Icc.mpr hcd) hs hs.1,hm hs (right_mem_Icc.mpr hcd) hs.2⟩

private theorem anti_maps_interval {φ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hm : AntitoneOn φ (Icc c d)) : MapsTo φ (Icc c d) (Icc (φ d) (φ c)) :=
  fun _ hs => ⟨hm hs (right_mem_Icc.mpr hcd) hs.2,hm (left_mem_Icc.mpr hcd) hs hs.1⟩

private theorem length_at_equal (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {a : ℝ} (P : Pieces (ι := ι) γ a a) : lengthSum g P = 0 := by
  rw [(lengthSum_canonical g P).2,intervalIntegral.integral_same]

/-- Math Workspace anchor: h-5e071f7e66ea89ef
Pull back every actual original cut through a strictly increasing continuous
smooth scalar piece. Endpoints and the degenerate final interval are respected. -/
theorem pullback_increasing (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b : ℝ} (P : Pieces (ι := ι) γ a b)
    {c d : ℝ} (hcd : c ≤ d) (Q : c < d → ScalarPiece φ c d)
    (hm : StrictMonoOn φ (Icc c d)) (hleft : φ c = a) (hright : φ d = b) :
    ∃ R : Pieces (ι := ι) (γ ∘ φ) c d, lengthSum g R = lengthSum g P := by
  induction P generalizing c d with
  | singleton a =>
    have he : c = d := by
      by_contra h
      have hlt := lt_of_le_of_ne hcd h
      have hh := hm (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hlt
      rw [hleft,hright] at hh
      exact (lt_irrefl _ hh)
    subst d
    exact ⟨.singleton c,rfl⟩
  | @cons a t b head tail ih =>
    have hab : a < b := head.positive.trans_le tail.ordered
    have hcdlt : c < d := by
      rcases hcd.eq_or_lt with h | h
      · rw [h] at hleft
        exact False.elim ((ne_of_lt hab) (hleft.symm.trans hright))
      · exact h
    let QS := Q hcdlt
    have hti : t ∈ Icc (φ c) (φ d) := by
      rw [hleft,hright]
      exact ⟨head.positive.le,tail.ordered⟩
    rw [← (scalar_continuous QS).image_Icc_of_monotoneOn hcd hm.monotoneOn] at hti
    obtain ⟨s,hs,hsφ⟩ := hti
    have hcs : c < s := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h,hleft] at hsφ
        exact False.elim (head.positive.ne hsφ)
      · exact h
    have Hsub1 : Icc c s ⊆ Icc c d := Icc_subset_Icc_right hs.2
    have Hsub2 : Icc s d ⊆ Icc c d := Icc_subset_Icc_left hs.1
    let Q1 := restrictScalar QS Hsub1 hcs
    have HM1 : MonotoneOn φ (Icc c s) := hm.monotoneOn.mono Hsub1
    have Hmap : MapsTo φ (Icc c s) (Icc a t) := by
      simpa only [hleft,hsφ] using mono_maps_interval hcs.le HM1
    let N := composePiece head Q1 Hmap
    obtain ⟨R,HR⟩ := ih hs.2 (fun h => restrictScalar QS Hsub2 h)
      (hm.mono Hsub2) hsφ hright
    refine ⟨.cons N R,?_⟩
    have Hlen := compose_piece_integral g head Q1 Hmap
      (by rw [hleft,hsφ,min_eq_left head.positive.le])
      (by rw [hleft,hsφ,max_eq_right head.positive.le]) (Or.inl HM1)
    rw [lengthSum,lengthSum,HR]
    exact congrArg (fun z => z + lengthSum g tail) Hlen

/-- Math Workspace anchor: h-5e071f7e66ea89ef
Pull back the original pieces through a decreasing real parameter map in
reverse order, concatenating the actual preimage pieces. -/
theorem pullback_decreasing (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b : ℝ} (P : Pieces (ι := ι) γ a b)
    {c d : ℝ} (hcd : c ≤ d) (Q : c < d → ScalarPiece φ c d)
    (hm : StrictAntiOn φ (Icc c d)) (hleft : φ c = b) (hright : φ d = a) :
    ∃ R : Pieces (ι := ι) (γ ∘ φ) c d, lengthSum g R = lengthSum g P := by
  induction P generalizing c d with
  | singleton a =>
    have he : c = d := by
      by_contra h
      have hlt := lt_of_le_of_ne hcd h
      have hh := hm (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hlt
      rw [hleft,hright] at hh
      exact (lt_irrefl _ hh)
    subst d
    exact ⟨.singleton c,rfl⟩
  | @cons a t b head tail ih =>
    have hab : a < b := head.positive.trans_le tail.ordered
    have hcdlt : c < d := by
      rcases hcd.eq_or_lt with h | h
      · rw [h] at hleft
        exact False.elim ((ne_of_lt hab) (hright.symm.trans hleft))
      · exact h
    let QS := Q hcdlt
    have hti : t ∈ Icc (φ d) (φ c) := by
      rw [hleft,hright]
      exact ⟨head.positive.le,tail.ordered⟩
    rw [← (scalar_continuous QS).image_Icc_of_antitoneOn hcd hm.antitoneOn] at hti
    obtain ⟨s,hs,hsφ⟩ := hti
    have hsd : s < d := by
      rcases hs.2.eq_or_lt with h | h
      · rw [h,hright] at hsφ
        exact False.elim (head.positive.ne hsφ)
      · exact h
    have Hsub1 : Icc c s ⊆ Icc c d := Icc_subset_Icc_right hs.2
    have Hsub2 : Icc s d ⊆ Icc c d := Icc_subset_Icc_left hs.1
    let Q2 := restrictScalar QS Hsub2 hsd
    have HM2 : AntitoneOn φ (Icc s d) := hm.antitoneOn.mono Hsub2
    have Hmap : MapsTo φ (Icc s d) (Icc a t) := by
      simpa only [hright,hsφ] using anti_maps_interval hsd.le HM2
    let N := composePiece head Q2 Hmap
    obtain ⟨R,HR⟩ := ih hs.1 (fun h => restrictScalar QS Hsub1 h)
      (hm.mono Hsub1) hleft hsφ
    refine ⟨appendPieces R (.cons N (.singleton d)),?_⟩
    have Hlen := compose_piece_integral g head Q2 Hmap
      (by rw [hright,hsφ,min_eq_right head.positive.le])
      (by rw [hright,hsφ,max_eq_left head.positive.le]) (Or.inr HM2)
    rw [append_length,HR,lengthSum,lengthSum_singleton,add_zero,lengthSum]
    rw [Hlen,add_comm]


/-- Math Workspace anchor: h-5e071f7e66ea89ef
For every actual scalar smooth-piece subdivision, refine the original curve
on the image of each scalar piece and pull those cuts back. This is a
construction of an actual finite subdivision of the composed curve. -/
theorem reparam_increasing_pieces (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b : ℝ} (P : Pieces (ι := ι) γ a b)
    {c d : ℝ} (S : ScalarPieces φ c d)
    (hm : StrictMonoOn φ (Icc c d)) (hmap : MapsTo φ (Icc c d) (Icc a b)) :
    ∃ R : Pieces (ι := ι) (γ ∘ φ) c d,
      IntervalIntegrable (canonicalSpeed g γ) volume (φ c) (φ d) ∧
      lengthSum g R = ∫ t in φ c..φ d, canonicalSpeed g γ t := by
  induction S with
  | singleton c => exact ⟨.singleton c,IntervalIntegrable.refl,by simp⟩
  | @cons c s d head tail ih =>
    have hcd : c ≤ d := head.positive.le.trans tail.ordered
    have Hsub1 : Icc c s ⊆ Icc c d := Icc_subset_Icc_right tail.ordered
    have Hsub2 : Icc s d ⊆ Icc c d := Icc_subset_Icc_left head.positive.le
    have hc : c ∈ Icc c d := left_mem_Icc.mpr hcd
    have hs : s ∈ Icc c d := ⟨head.positive.le,tail.ordered⟩
    let T := restrictPieces P (hmap hc).1 (hm.monotoneOn hc hs head.positive.le) (hmap hs).2
    obtain ⟨R1,L1⟩ := pullback_increasing g T head.positive.le (fun _ => head)
      (hm.mono Hsub1) rfl rfl
    obtain ⟨R2,I2,L2⟩ := ih (hm.mono Hsub2) (hmap.mono Hsub2 Subset.rfl)
    have I1 := lengthSum_canonical g T
    refine ⟨appendPieces R1 R2,I1.1.trans I2,?_⟩
    rw [append_length,L1,I1.2,L2]
    exact intervalIntegral.integral_add_adjacent_intervals I1.1 I2

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem reparam_decreasing_pieces (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b : ℝ} (P : Pieces (ι := ι) γ a b)
    {c d : ℝ} (S : ScalarPieces φ c d)
    (hm : StrictAntiOn φ (Icc c d)) (hmap : MapsTo φ (Icc c d) (Icc a b)) :
    ∃ R : Pieces (ι := ι) (γ ∘ φ) c d,
      IntervalIntegrable (canonicalSpeed g γ) volume (φ d) (φ c) ∧
      lengthSum g R = ∫ t in φ d..φ c, canonicalSpeed g γ t := by
  induction S with
  | singleton c => exact ⟨.singleton c,IntervalIntegrable.refl,by simp⟩
  | @cons c s d head tail ih =>
    have hcd : c ≤ d := head.positive.le.trans tail.ordered
    have Hsub1 : Icc c s ⊆ Icc c d := Icc_subset_Icc_right tail.ordered
    have Hsub2 : Icc s d ⊆ Icc c d := Icc_subset_Icc_left head.positive.le
    have hc : c ∈ Icc c d := left_mem_Icc.mpr hcd
    have hs : s ∈ Icc c d := ⟨head.positive.le,tail.ordered⟩
    let T := restrictPieces P (hmap hs).1 (hm.antitoneOn hc hs head.positive.le) (hmap hc).2
    obtain ⟨R1,L1⟩ := pullback_decreasing g T head.positive.le (fun _ => head)
      (hm.mono Hsub1) rfl rfl
    obtain ⟨R2,I2,L2⟩ := ih (hm.mono Hsub2) (hmap.mono Hsub2 Subset.rfl)
    have I1 := lengthSum_canonical g T
    refine ⟨appendPieces R1 R2,I2.trans I1.1,?_⟩
    rw [append_length,L1,I1.2,L2,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals I2 I1.1

/-- Math Workspace anchor: h-5e071f7e66ea89ef
An increasing onto parameter map has the actual expected endpoint values. -/
theorem increasing_endpoints {φ : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hm : MonotoneOn φ (Icc c d)) (hmap : MapsTo φ (Icc c d) (Icc a b))
    (hsurj : SurjOn φ (Icc c d) (Icc a b)) :
    φ c = a ∧ φ d = b := by
  have hc := left_mem_Icc.mpr hcd
  have hd := right_mem_Icc.mpr hcd
  obtain ⟨s,hs,hsa⟩ := hsurj (left_mem_Icc.mpr hab)
  obtain ⟨t,ht,htb⟩ := hsurj (right_mem_Icc.mpr hab)
  exact ⟨le_antisymm (hsa ▸ hm hc hs hs.1) (hmap hc).1,
    le_antisymm (hmap hd).2 (htb ▸ hm ht hd ht.2)⟩

/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem decreasing_endpoints {φ : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hm : AntitoneOn φ (Icc c d)) (hmap : MapsTo φ (Icc c d) (Icc a b))
    (hsurj : SurjOn φ (Icc c d) (Icc a b)) :
    φ c = b ∧ φ d = a := by
  have hc := left_mem_Icc.mpr hcd
  have hd := right_mem_Icc.mpr hcd
  obtain ⟨s,hs,hsa⟩ := hsurj (left_mem_Icc.mpr hab)
  obtain ⟨t,ht,htb⟩ := hsurj (right_mem_Icc.mpr hab)
  exact ⟨le_antisymm (hmap hc).2 (htb ▸ hm hc ht ht.1),
    le_antisymm (hsa ▸ hm hs hd hs.2) (hmap hd).1⟩

/-- Math Workspace anchor: h-5e071f7e66ea89ef
Exact piecewise smooth reparametrization theorem: original curve and parameter
map really have finite subdivisions; the composed curve gets one, and the
actual length sum is preserved. No nonzero derivative or smooth inverse. -/
theorem reparam_length_sum (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (P : Pieces (ι := ι) γ a b) (S : ScalarPieces φ c d)
    (hm : StrictMonoOn φ (Icc c d) ∨ StrictAntiOn φ (Icc c d))
    (hmap : MapsTo φ (Icc c d) (Icc a b)) (hsurj : SurjOn φ (Icc c d) (Icc a b)) :
    ∃ R : Pieces (ι := ι) (γ ∘ φ) c d, lengthSum g R = lengthSum g P := by
  rcases hm with hm | hm
  · obtain ⟨Hc,Hd⟩ := increasing_endpoints hab.le hcd.le hm.monotoneOn hmap hsurj
    obtain ⟨R,_,HR⟩ := reparam_increasing_pieces g P S hm hmap
    rw [Hc,Hd] at HR
    exact ⟨R,HR.trans (lengthSum_canonical g P).2.symm⟩
  · obtain ⟨Hc,Hd⟩ := decreasing_endpoints hab.le hcd.le hm.antitoneOn hmap hsurj
    obtain ⟨R,_,HR⟩ := reparam_decreasing_pieces g P S hm hmap
    rw [Hc,Hd] at HR
    exact ⟨R,HR.trans (lengthSum_canonical g P).2.symm⟩

/-- Math Workspace anchor: h-5e071f7e66ea89ef
The source's actual theorem for piecewise smooth paths and parameters on
nondegenerate compact intervals. -/
theorem reparametrize (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hγ : PiecewiseSmooth (ι := ι) γ a b) (hφ : Nonempty (ScalarPieces φ c d))
    (hm : StrictMonoOn φ (Icc c d) ∨ StrictAntiOn φ (Icc c d))
    (hmap : MapsTo φ (Icc c d) (Icc a b)) (hsurj : SurjOn φ (Icc c d) (Icc a b)) :
    ∃ h : PiecewiseSmooth (ι := ι) (γ ∘ φ) c d,
      curveLength g (γ ∘ φ) h = curveLength g γ hγ := by
  let P := Classical.choice hγ
  let Q := Classical.choice hφ
  obtain ⟨R,HR⟩ := reparam_length_sum g hab hcd P Q hm hmap hsurj
  exact ⟨⟨R⟩,(curveLength_eq_sum g ⟨R⟩ R).trans
    (HR.trans (curveLength_eq_sum g hγ P).symm)⟩

/-- A closed parameter piece whose actual curve values are constant has genuine
local smooth extensions and zero tangent velocity. This also covers a constant
scalar parameter piece if a weaker, non-strict local monotonicity is considered. -/
def constantPiece {ψ : ℝ → M} {c d : ℝ} (hcd : c < d) (p : M)
    (H : EqOn ψ (fun _ => p) (Icc c d)) : SmoothPiece (ι := ι) ψ c d where
  positive := hcd
  localExtension t _ :=
    { arc := { left := t-1, right := t+1, toFun := fun _ => p, smooth := contMDiffOn_const }
      mem := ⟨by linarith,by linarith⟩
      agrees := fun _ hu => (H hu.1).symm }

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-5e071f7e66ea89ef -/
theorem constant_piece_velocity {ψ : ℝ → M} {c d s : ℝ} (hcd : c < d) (p : M)
    (H : EqOn ψ (fun _ => p) (Icc c d)) (hs : s ∈ Icc c d) :
    pieceVelocity (constantPiece (ι := ι) hcd p H) hs = 0 := by
  let e := chartAt (Model (ι := ι)) (ψ s)
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model (ι := ι))) ∞ M := chart_mem_maximalAtlas (ψ s)
  have hp : ψ s ∈ e.source := mem_chart_source _ _
  apply (coordinateLinearEquiv he hp).injective
  rw [map_zero,pieceVelocity_coordinate _ hs he hp]
  have HC : HasDerivWithinAt (fun _ : ℝ => e p) 0 (Icc c d) s :=
    (hasDerivAt_const s (e p)).hasDerivWithinAt
  have HE : EqOn (e ∘ ψ) (fun _ : ℝ => e p) (Icc c d) := fun t ht => congrArg e (H ht)
  exact (HC.congr_of_mem HE hs).derivWithin (uniqueDiffOn_Icc hcd s hs)

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-5e071f7e66ea89ef
Constant portions have zero actual length: no regular-curve assumption and
no artificial exclusion of vanishing velocities is involved. -/
theorem constant_piece_integral (g : RiemannianMetric (ι := ι) (M := M))
    {ψ : ℝ → M} {c d : ℝ} (hcd : c < d) (p : M)
    (H : EqOn ψ (fun _ => p) (Icc c d)) :
    (∫ s in c..d, pieceSpeed g (constantPiece (ι := ι) hcd p H) s) = 0 := by
  have HH : (∫ s in c..d, pieceSpeed g (constantPiece (ι := ι) hcd p H) s) = ∫ _ in c..d, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcd.le]
    intro s hs
    rw [pieceSpeed_velocity g _ hs,constant_piece_velocity hcd p H hs]
    simp
  simpa using HH

omit [DecidableEq ι] in
/-- Math Workspace anchor: h-5e071f7e66ea89ef
Even a constant scalar parameter piece has the expected zero change-of-variables
formula over a singleton image; the full source theorem explicitly asks for
strict monotonicity, so this stronger local fact is supplementary. -/
theorem constant_parameter_piece (g : RiemannianMetric (ι := ι) (M := M))
    {γ : ℝ → M} {φ : ℝ → ℝ} {c d t : ℝ} (hcd : c < d)
    (H : EqOn φ (fun _ => t) (Icc c d)) :
    ∃ P : SmoothPiece (ι := ι) (γ ∘ φ) c d,
      (∫ s in c..d, pieceSpeed g P s) = ∫ u in t..t, canonicalSpeed g γ u := by
  have HC : EqOn (γ ∘ φ) (fun _ => γ t) (Icc c d) := fun s hs => congrArg γ (H hs)
  exact ⟨constantPiece (ι := ι) hcd (γ t) HC,by simpa using constant_piece_integral g hcd (γ t) HC⟩

end MathLibrary.DifferentialGeometry.LengthReparametrization
