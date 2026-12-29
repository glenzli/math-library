import MathLibrary.Dynamics.ScalarGlobalFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Function Filter Metric
open scoped Topology NNReal
namespace MathLibrary.Dynamics

/-- On every compact subinterval of the actual state domain, the source
hypothesis provides a single Lipschitz constant. -/
theorem scalar_interval_lipschitz {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ L : NNReal, LipschitzWith L f))
    {l u : ℝ} (hsub : Icc l u ⊆ I) :
    ∃ L : NNReal, LipschitzOnWith L f (Icc l u) := by
  rcases hf with h | ⟨_,L,hL⟩
  · obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((h.continuousOn_deriv_of_isOpen hI le_rfl).mono hsub)
    let L : NNReal := ⟨max C 0, le_max_right _ _⟩
    refine ⟨L, ?_⟩
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le _ _ (convex_Icc l u)
    · intro x hx
      exact (h x (hsub hx)).differentiableWithinAt (by norm_num) |>.differentiableAt
        (hI.mem_nhds (hsub hx))
    · intro x hx
      change ‖deriv f x‖ ≤ max C 0
      exact (hC x hx).trans (le_max_left _ _)
  · exact ⟨L,hL.lipschitzOnWith⟩

/-- A compact nonempty image inside an open real interval admits a compact
interval enclosure with a strictly positive margin at both ends. -/
theorem scalar_compact_enclosure {I K : Set ℝ} (hI : IsOpen I) (hIo : OrdConnected I)
    (hK : IsCompact K) (hKn : K.Nonempty) (hsub : K ⊆ I) :
    ∃ l u d : ℝ, 0 < d ∧ l ≤ u ∧ Icc l u ⊆ I ∧
      ∀ z ∈ K, l+d ≤ z ∧ z ≤ u-d := by
  obtain ⟨m,hm⟩ := hK.exists_isLeast hKn
  obtain ⟨M,hM⟩ := hK.exists_isGreatest hKn
  obtain ⟨e,he,heb⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (hsub hm.1))
  obtain ⟨e',he',heb'⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (hsub hM.1))
  let d := min e e'/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d < e := by dsimp [d]; linarith [min_le_left e e']
  have hd2 : d < e' := by dsimp [d]; linarith [min_le_right e e']
  have hml : m-d ∈ I := by
    apply heb
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hMu : M+d ∈ I := by
    apply heb'
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  refine ⟨m-d,M+d,d,hd,by linarith [hm.2 hM.1],hIo.out hml hMu,?_⟩
  intro z hz
  exact ⟨by linarith [hm.2 hz],by linarith [hM.2 hz]⟩

/-- Local continuous dependence at arbitrary already-defined times.
The comparison field is globally Lipschitz because it is clamped outside
a compact interval containing the actual reference orbit with margin.
All comparison trajectories used in this rectangle remain in the original
state domain, and hence are actual solutions of the original field there. -/
theorem scalar_local_chart {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I) (hIo : OrdConnected I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ L : NNReal, LipschitzWith L f))
    (x : ∀ a : I, ScalarSolution I f a) (hx : ∀ a, (x a).Maximal)
    (a : I) (t₀ : ℝ) (ht₀ : t₀ ∈ (x a).domain) :
    ∃ u v ε : ℝ, 0 < ε ∧ t₀ ∈ Ioo u v ∧
      ∃ G : ℝ × ℝ → ℝ, Continuous G ∧
        ∀ b : I, dist (b : ℝ) a < ε → ∀ t ∈ Ioo u v,
          t ∈ (x b).domain ∧ (x b).curve t = G (t,b) := by
  let X := x a
  have hmin : min 0 t₀ ∈ X.domain := by rcases min_choice (0:ℝ) t₀ with h | h <;> rw [h] <;>
    first | exact X.zero_mem | exact ht₀
  have hmax : max 0 t₀ ∈ X.domain := by rcases max_choice (0:ℝ) t₀ with h | h <;> rw [h] <;>
    first | exact X.zero_mem | exact ht₀
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp (X.open_domain.mem_nhds hmin)
  obtain ⟨s,hs,hsb⟩ := Metric.mem_nhds_iff.mp (X.open_domain.mem_nhds hmax)
  let u := min 0 t₀ - r/2
  let v := max 0 t₀ + s/2
  have hu : u ∈ X.domain := by
    apply hrb
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [u]
    constructor <;> linarith
  have hv : v ∈ X.domain := by
    apply hsb
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [v]
    constructor <;> linarith
  have hu0 : u < 0 := by dsimp [u]; linarith [min_le_left 0 t₀]
  have hv0 : 0 < v := by dsimp [v]; linarith [le_max_left 0 t₀]
  have ht : t₀ ∈ Ioo u v := by
    constructor
    · dsimp [u]; linarith [min_le_right 0 t₀]
    · dsimp [v]; linarith [le_max_right 0 t₀]
  have hdom : Icc u v ⊆ X.domain := X.ord_domain.out hu hv
  let K := X.curve '' Icc u v
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (X.continuousOn.mono hdom)
  have hKn : K.Nonempty := ⟨X.curve 0, ⟨0,⟨hu0.le,hv0.le⟩,rfl⟩⟩
  have hKI : K ⊆ I := by rintro _ ⟨t,ht,rfl⟩; exact X.range_mem (hdom ht)
  obtain ⟨l,w,d,hd,hlw,hKI',hmargin⟩ := scalar_compact_enclosure hI hIo hK hKn hKI
  obtain ⟨L,hL⟩ := scalar_interval_lipschitz hI hf hKI'
  let g : ℝ → ℝ := fun q => f (projIcc l w hlw q)
  have hg (q : ℝ) (hq : q ∈ Icc l w) : g q = f q := by
    dsimp [g]; rw [projIcc_of_mem hlw hq]
  have hLg : LipschitzWith L g := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    calc
      dist (g p) (g q) ≤ (L : ℝ) * dist (projIcc l w hlw p : ℝ) (projIcc l w hlw q : ℝ) :=
        hL.dist_le_mul _ (projIcc l w hlw p).property _ (projIcc l w hlw q).property
      _ ≤ (L : ℝ) * dist p q := by
        apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
        simpa [Subtype.dist_eq] using (LipschitzWith.projIcc hlw).dist_le_mul p q
  have hgcond : ContDiffOn ℝ 1 g univ ∨
      ((univ : Set ℝ) = univ ∧ ∃ L' : NNReal, LipschitzWith L' g) :=
    Or.inr ⟨rfl,L,hLg⟩
  have hlocg := scalar_local_lipschitz_of_smooth_or_global isOpen_univ hgcond
  have hey (b : ℝ) : ∃ y : ScalarSolution univ g b, y.Maximal := by
    obtain ⟨y,hy,_,_⟩ := scalar_maximal_union hlocg
      (scalar_local_exists isOpen_univ hlocg b (mem_univ b))
    exact ⟨y,hy⟩
  choose Y hY using hey
  have hYdom (b : ℝ) : (Y b).domain = univ := scalar_global_maximal_domain hLg _ (hY b)
  have hXm (t : ℝ) (ht : t ∈ Icc u v) :
      l+d ≤ X.curve t ∧ X.curve t ≤ w-d := hmargin _ ⟨t,ht,rfl⟩
  let z : ScalarSolution univ g (a : ℝ) := {
    domain := Ioo u v
    curve := X.curve
    open_domain := isOpen_Ioo
    ord_domain := ordConnected_Ioo
    zero_mem := ⟨hu0,hv0⟩
    initial := X.initial
    range_mem := fun _ _ => mem_univ _
    ode := by
      intro t ht
      have hm := hXm t (Ioo_subset_Icc_self ht)
      rw [hg _ ⟨by linarith [hm.1],by linarith [hm.2]⟩]
      exact X.ode t (hdom (Ioo_subset_Icc_self ht)) }
  have hXeq (t : ℝ) (ht : t ∈ Ioo u v) : X.curve t = (Y a).curve t :=
    scalar_overlap_unique hlocg z (Y a) ⟨ht,by rw [hYdom]; trivial⟩
  let T := max |u| |v|
  let B := Real.exp ((L : ℝ)*T)
  let ε := d/(B+1)
  have hB : 0 < B := Real.exp_pos _
  have hε : 0 < ε := div_pos hd (by linarith)
  have hYmargin (b : I) (hb : dist (b : ℝ) a < ε) (t : ℝ) (ht : t ∈ Ioo u v) :
      (Y b).curve t ∈ Icc l w := by
    have hT : |t| ≤ T := by
      apply abs_le.mpr
      constructor
      · dsimp [T]; linarith [neg_abs_le u, le_max_left |u| |v|,ht.1]
      · dsimp [T]; linarith [le_abs_self v, le_max_right |u| |v|,ht.2]
    have hde := scalar_global_distance hLg (Y b) (Y a) (hYdom _) (hYdom _) t
    have hbound : dist ((Y b).curve t) ((Y a).curve t) < d := by
      calc
        dist ((Y b).curve t) ((Y a).curve t) ≤ dist (b : ℝ) a * Real.exp ((L : ℝ)*|t|) := hde
        _ ≤ dist (b : ℝ) a * B := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT L.coe_nonneg)) dist_nonneg
        _ < ε * B := mul_lt_mul_of_pos_right hb hB
        _ < d := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < B+1)]
          nlinarith
    rw [← hXeq t ht,Real.dist_eq,abs_lt] at hbound
    have hm := hXm t (Ioo_subset_Icc_self ht)
    exact ⟨by linarith [hm.1,hbound.1],by linarith [hm.2,hbound.2]⟩
  refine ⟨u,v,ε,hε,ht,(fun p => (Y p.2).curve p.1),
    scalar_global_joint_continuity hLg Y hYdom,?_⟩
  intro b hb t ht
  let z' : ScalarSolution I f (b : ℝ) := {
    domain := Ioo u v
    curve := (Y b).curve
    open_domain := isOpen_Ioo
    ord_domain := ordConnected_Ioo
    zero_mem := ⟨hu0,hv0⟩
    initial := (Y b).initial
    range_mem := fun t ht => hKI' (hYmargin b hb t ht)
    ode := by
      intro t ht
      rw [← hg _ (hYmargin b hb t ht)]
      exact (Y b).ode t (by rw [hYdom]; trivial) }
  have hzg := (x b).maximal_greatest (scalar_local_lipschitz_of_smooth_or_global hI hf)
    (hx b) z'
  exact ⟨hzg.1 ht,(hzg.2 ht).symm⟩

/-- The genuine maximal local-flow domain, as a subset of time × state. -/
def ScalarFlowDomain {I : Set ℝ} {f : ℝ → ℝ} (x : ∀ a : I, ScalarSolution I f a) :
    Set (ℝ × I) := {p | p.1 ∈ (x p.2).domain}

/-- Math Workspace anchor: h-25fc0b1878458ca7
General maximum flow domain openness and joint continuity, not restricted
to globally Lipschitz fields. The codomain of the restricted map really is
the original state subtype I. -/
theorem scalar_maximal_local_flow_continuous {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hIo : OrdConnected I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ L : NNReal, LipschitzWith L f))
    (x : ∀ a : I, ScalarSolution I f a) (hx : ∀ a, (x a).Maximal) :
    IsOpen (ScalarFlowDomain x) ∧
    ContinuousOn (fun p : ℝ × I => (x p.2).curve p.1) (ScalarFlowDomain x) ∧
    Continuous (fun p : ScalarFlowDomain x =>
      (⟨(x p.1.2).curve p.1.1,(x p.1.2).range_mem p.2⟩ : I)) := by
  let F : ℝ × I → ℝ := fun p => (x p.2).curve p.1
  have hchart (p : ℝ × I) (hp : p ∈ ScalarFlowDomain x) :
      ∃ U : Set (ℝ × I), U ∈ 𝓝 p ∧ U ⊆ ScalarFlowDomain x ∧
        ∃ G : ℝ × I → ℝ, Continuous G ∧ EqOn F G U := by
    obtain ⟨u,v,ε,hε,ht,G,hG,H⟩ := scalar_local_chart hI hIo hf x hx p.2 p.1 hp
    let U : Set (ℝ × I) := Ioo u v ×ˢ ball p.2 ε
    have hU : U ∈ 𝓝 p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Ioo_mem_nhds ht.1 ht.2) (ball_mem_nhds _ hε)
    have hH (q : ℝ × I) (hq : q ∈ U) :=
      H q.2 (show dist (q.2 : ℝ) p.2 < ε from hq.2) q.1 hq.1
    let G' : ℝ × I → ℝ := fun q => G (q.1,q.2)
    have hG' : Continuous G' := hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact ⟨U,hU,fun q hq => (hH q hq).1,G',hG',fun q hq => (hH q hq).2⟩
  have hO : IsOpen (ScalarFlowDomain x) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨U,hU,hsub,_⟩ := hchart p hp
    exact Filter.mem_of_superset hU hsub
  have hF : ContinuousOn F (ScalarFlowDomain x) := by
    intro p hp
    obtain ⟨U,hU,_,G,hG,heq⟩ := hchart p hp
    have hev : F =ᶠ[𝓝 p] G := Filter.mem_of_superset hU heq
    exact (hG.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
  exact ⟨hO,hF,hF.restrict.subtype_mk _⟩

/-- The actual restriction of maximal scalar trajectories to an invariant
state set and continuous additive set of available times. This construction
is shared by the real flow and its nonnegative-time semiflow. -/
theorem scalar_restricted_flow {I X : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hIo : OrdConnected I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ L : NNReal, LipschitzWith L f))
    (x : ∀ a : I, ScalarSolution I f a) (hx : ∀ a, (x a).Maximal)
    (hX : X ⊆ I) {T : Type*} [TopologicalSpace T] [AddMonoid T] [ContinuousAdd T]
    (e : T →+ ℝ) (he : Continuous e)
    (hd : ∀ (a : X) (t : T), e t ∈ (x ⟨a,hX a.property⟩).domain)
    (hstate : ∀ (a : X) (t : T), (x ⟨a,hX a.property⟩).curve (e t) ∈ X) :
    ∃ Φ : Flow T X, ∀ (a : X) (t : T),
      (Φ t a : ℝ) = (x ⟨a,hX a.property⟩).curve (e t) := by
  let i : X → I := fun a => ⟨a,hX a.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let F : T → X → X := fun t a => ⟨(x (i a)).curve (e t),hstate a t⟩
  let j : T × X → ℝ × I := fun p => (e p.1,i p.2)
  have hj : Continuous j := (he.comp continuous_fst).prodMk (hi.comp continuous_snd)
  have hjdom : ∀ p, j p ∈ ScalarFlowDomain x := fun p => hd p.2 p.1
  have hC := (scalar_maximal_local_flow_continuous hI hIo hf x hx).2.1
  have hcont : Continuous (fun p : T × X => F p.1 p.2) :=
    (hC.comp_continuous hj hjdom).subtype_mk _
  let Φ : Flow T X := {
    toFun := F
    cont' := hcont
    map_zero' := by
      intro a
      apply Subtype.ext
      change (x (i a)).curve (e 0) = (a : ℝ)
      rw [map_zero]
      exact (x (i a)).initial
    map_add' := by
      intro s t a
      apply Subtype.ext
      let b := F t a
      have heq : (i b : ℝ) = (x (i a)).curve (e t) := rfl
      let y := (x (i b)).rebase heq
      have hy : y.Maximal := by
        intro z hz hEq
        let z' := z.rebase heq.symm
        exact (hx (i b)) z' hz hEq
      have H := (scalar_time_translation hI hf (x (i a)) (hx (i a)) (e t) (hd a t)
        y hy).2.1 (e s) (hd b s)
      change (x (i a)).curve (e (s+t)) = (x (i b)).curve (e s)
      rw [map_add,add_comm]
      exact H.symm }
  exact ⟨Φ,fun _ _ => rfl⟩

/-- Math Workspace anchor: h-a4f80cbdf06277a9
Both original cases of the textbook restriction proposition: real-time
flow and genuinely nonnegative real semiflow. -/
theorem scalar_local_flow_restrictions {I X : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hIo : OrdConnected I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ L : NNReal, LipschitzWith L f))
    (x : ∀ a : I, ScalarSolution I f a) (hx : ∀ a, (x a).Maximal)
    (hX : X ⊆ I) :
    ((∀ (a : X) (t : ℝ), t ∈ (x ⟨a,hX a.property⟩).domain) →
      (∀ (a : X) (t : ℝ), (x ⟨a,hX a.property⟩).curve t ∈ X) →
      ∃ Φ : Flow ℝ X, ∀ (a : X) (t : ℝ),
        (Φ t a : ℝ) = (x ⟨a,hX a.property⟩).curve t) ∧
    ((∀ (a : X) (t : NNReal), (t : ℝ) ∈ (x ⟨a,hX a.property⟩).domain) →
      (∀ (a : X) (t : NNReal), (x ⟨a,hX a.property⟩).curve t ∈ X) →
      ∃ Φ : Flow NNReal X, ∀ (a : X) (t : NNReal),
        (Φ t a : ℝ) = (x ⟨a,hX a.property⟩).curve t) := by
  constructor
  · intro hd hs
    exact scalar_restricted_flow hI hIo hf x hx hX (AddMonoidHom.id ℝ) continuous_id hd hs
  · intro hd hs
    exact scalar_restricted_flow hI hIo hf x hx hX NNReal.toRealHom.toAddMonoidHom
      continuous_subtype_val hd hs

end MathLibrary.Dynamics
