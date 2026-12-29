import MathLibrary.Dynamics.ScalarContinuation

open Set Function Filter Metric
open scoped Topology NNReal
namespace MathLibrary.Dynamics

/-- A finite-time growth bound along an actual maximal or nonmaximal trajectory,
in both time directions, using Mathlib's norm form of Gronwall. -/
theorem scalar_global_growth {f : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L f)
    {a : ℝ} (x : ScalarSolution univ f a) (t : ℝ) (ht : t ∈ x.domain) :
    ‖x.curve t‖ ≤ gronwallBound ‖a‖ L ‖f 0‖ |t| := by
  have hb (z : ℝ) : ‖f z‖ ≤ (L : ℝ)*‖z‖+‖f 0‖ := by
    calc
      ‖f z‖ ≤ ‖f z-f 0‖+‖f 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ)*‖z‖+‖f 0‖ := by
        have h := hL.norm_sub_le z 0
        rw [sub_zero] at h
        exact add_le_add_left h _
  by_cases h : 0 ≤ t
  · have hdom : Icc 0 t ⊆ x.domain := x.ord_domain.out x.zero_mem ht
    have hc := x.continuousOn.mono hdom
    have hd (v : ℝ) (hv : v ∈ Ico 0 t) :
        HasDerivWithinAt x.curve (f (x.curve v)) (Ici v) v :=
      (x.ode v (hdom ⟨hv.1,hv.2.le⟩)).hasDerivWithinAt
    have hbound := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
      (by rw [x.initial] : ‖x.curve 0‖ ≤ ‖a‖) (fun v _ => hb (x.curve v)) t ⟨h,le_rfl⟩
    simpa [abs_of_nonneg h] using hbound
  · have hneg : t ≤ 0 := le_of_not_ge h
    let g : ℝ → ℝ := fun v => x.curve (-v)
    have hdom (v : ℝ) (hv : v ∈ Icc 0 (-t)) : -v ∈ x.domain :=
      x.ord_domain.out ht x.zero_mem ⟨by linarith [hv.2],by linarith [hv.1]⟩
    have hd (v : ℝ) (hv : v ∈ Icc 0 (-t)) :
        HasDerivAt g (-f (g v)) v := by
      have h' := (x.ode (-v) (hdom v hv)).comp v (hasDerivAt_id v).neg
      simpa [g] using h'
    have hc := HasDerivAt.continuousOn hd
    have hn : ‖g 0‖ ≤ ‖a‖ := by simp [g,x.initial]
    have hbound := norm_le_gronwallBound_of_norm_deriv_right_le hc
      (fun v hv => (hd v ⟨hv.1,hv.2.le⟩).hasDerivWithinAt) hn
      (fun v _ => by simpa using hb (g v)) (-t) ⟨by linarith,le_rfl⟩
    simpa [g,abs_of_nonpos hneg] using hbound

/-- A globally Lipschitz scalar vector field has no finite maximal endpoint,
by the genuine compact continuation lemma. -/
theorem scalar_global_maximal_domain {f : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L f)
    {a : ℝ} (x : ScalarSolution univ f a) (hx : x.Maximal) : x.domain = univ := by
  have hcond : ContDiffOn ℝ 1 f univ ∨
      ((univ : Set ℝ) = univ ∧ ∃ K : NNReal, LipschitzWith K f) :=
    Or.inr ⟨rfl,L,hL⟩
  have hmono := gronwallBound_mono (norm_nonneg a) (norm_nonneg (f 0)) L.coe_nonneg
  have hne : x.domain.Nonempty := ⟨0,x.zero_mem⟩
  have hupper : ¬ BddAbove x.domain := by
    intro h
    let β := sSup x.domain
    have hβ : IsLUB x.domain β := isLUB_csSup hne h
    let M := gronwallBound ‖a‖ L ‖f 0‖ β
    obtain ⟨t, ht, ht0, htβ, hnot⟩ := (scalar_finite_endpoint_escape
      (I := univ) (K := closedBall 0 M) isOpen_univ hcond x hx
      (isCompact_closedBall 0 M) (subset_univ _) 0 x.zero_mem).1 β hβ
    apply hnot
    rw [mem_closedBall_iff_norm,sub_zero]
    exact (scalar_global_growth hL x t ht).trans (hmono (by rw [abs_of_nonneg ht0]; exact htβ.le))
  have hlower : ¬ BddBelow x.domain := by
    intro h
    let α := sInf x.domain
    have hα : IsGLB x.domain α := isGLB_csInf hne h
    let M := gronwallBound ‖a‖ L ‖f 0‖ (-α)
    obtain ⟨t, ht, htα, ht0, hnot⟩ := (scalar_finite_endpoint_escape
      (I := univ) (K := closedBall 0 M) isOpen_univ hcond x hx
      (isCompact_closedBall 0 M) (subset_univ _) 0 x.zero_mem).2 α hα
    apply hnot
    rw [mem_closedBall_iff_norm,sub_zero]
    exact (scalar_global_growth hL x t ht).trans (hmono (by rw [abs_of_nonpos ht0]; linarith))
  apply Set.eq_univ_of_forall
  intro t
  obtain ⟨u,hu,hut⟩ := not_bddBelow_iff.mp hlower t
  obtain ⟨v,hv,htv⟩ := not_bddAbove_iff.mp hupper t
  exact x.ord_domain.out hu hv ⟨hut.le,htv.le⟩

/-- Global exact trajectories satisfy the two-sided Gronwall distance estimate. -/
theorem scalar_global_distance {f : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L f)
    {a b : ℝ} (x : ScalarSolution univ f a) (y : ScalarSolution univ f b)
    (hx : x.domain = univ) (hy : y.domain = univ) (t : ℝ) :
    dist (x.curve t) (y.curve t) ≤ dist a b * Real.exp ((L : ℝ)*|t|) := by
  have hxd (v : ℝ) : HasDerivAt x.curve (f (x.curve v)) v := x.ode v (by rw [hx]; trivial)
  have hyd (v : ℝ) : HasDerivAt y.curve (f (y.curve v)) v := y.ode v (by rw [hy]; trivial)
  by_cases ht : 0 ≤ t
  · have hh := dist_le_of_trajectories_ODE (v := fun _ => f) (a := 0) (b := t)
      (δ := dist a b) (fun _ => hL)
      (fun v _ => (hxd v).continuousAt.continuousWithinAt)
      (fun v _ => (hxd v).hasDerivWithinAt)
      (fun v _ => (hyd v).continuousAt.continuousWithinAt)
      (fun v _ => (hyd v).hasDerivWithinAt)
      (by rw [x.initial,y.initial]) t ⟨ht,le_rfl⟩
    simpa [abs_of_nonneg ht] using hh
  · let X : ℝ → ℝ := fun t => x.curve (-t)
    let Y : ℝ → ℝ := fun t => y.curve (-t)
    have hX (v : ℝ) : HasDerivAt X (-f (X v)) v := by
      simpa [X] using (hxd (-v)).comp v (hasDerivAt_id v).neg
    have hY (v : ℝ) : HasDerivAt Y (-f (Y v)) v := by
      simpa [Y] using (hyd (-v)).comp v (hasDerivAt_id v).neg
    have hLm : LipschitzWith L (fun v => -f v) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [dist_neg_neg]
      exact hL.dist_le_mul u v
    have hh := dist_le_of_trajectories_ODE (v := fun _ v => -f v) (a := 0) (b := -t)
      (δ := dist a b) (fun _ => hLm)
      (fun v _ => (hX v).continuousAt.continuousWithinAt)
      (fun v _ => (hX v).hasDerivWithinAt)
      (fun v _ => (hY v).continuousAt.continuousWithinAt)
      (fun v _ => (hY v).hasDerivWithinAt)
      (by simp [X,Y,x.initial,y.initial]) (-t) ⟨by linarith,le_rfl⟩
    simpa [X,Y,abs_of_nonpos (le_of_not_ge ht)] using hh

/-- Given the family of exact global solutions, joint continuity follows
from the uniform-on-compact-time exponential Lipschitz estimate. -/
theorem scalar_global_joint_continuity {f : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L f)
    (x : ∀ a : ℝ, ScalarSolution univ f a) (hx : ∀ a, (x a).domain = univ) :
    Continuous (fun p : ℝ × ℝ => (x p.2).curve p.1) := by
  have hC : ∀ a, Continuous (x a).curve := fun a =>
    continuousOn_univ.mp (by simpa [hx a] using (x a).continuousOn)
  have hlocal (T : ℝ) (hT : 0 ≤ T) :
      ContinuousOn (fun p : ℝ × ℝ => (x p.1).curve p.2)
        (univ ×ˢ Icc (-T) T) := by
    let K : NNReal := ⟨Real.exp ((L : ℝ)*T), (Real.exp_pos _).le⟩
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ K
    · intro a _
      exact (hC a).continuousOn
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro a _ b _
      calc
        dist ((x a).curve t) ((x b).curve t) ≤
            dist a b * Real.exp ((L : ℝ)*|t|) := scalar_global_distance hL (x a) (x b) (hx a) (hx b) t
        _ ≤ (K : ℝ) * dist a b := by
          rw [mul_comm (K : ℝ)]
          apply mul_le_mul_of_nonneg_left _ dist_nonneg
          change Real.exp ((L : ℝ)*|t|) ≤ Real.exp ((L : ℝ)*T)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) L.coe_nonneg)
  have hswap : Continuous (fun p : ℝ × ℝ => (x p.1).curve p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    let T := |p.2|+1
    have hpT : p.2 ∈ Ioo (-T) T := by
      constructor
      · dsimp [T]; linarith [neg_abs_le p.2]
      · dsimp [T]; linarith [le_abs_self p.2]
    have hn : (univ : Set ℝ) ×ˢ Icc (-T) T ∈ 𝓝 p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod univ_mem (Icc_mem_nhds hpT.1 hpT.2)
    exact (hlocal T (by dsimp [T]; positivity) p (mem_of_mem_nhds hn)).continuousAt hn
  exact hswap.comp continuous_swap

/-- Math Workspace anchor: h-c56df1340cd8669b
The source's global Lipschitz proposition: every actual maximal
trajectory is global, and the unique trajectories form a genuine continuous
Mathlib Flow on the whole real line. -/
theorem scalar_global_lipschitz_flow {f : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L f) :
    (∀ a : ℝ, ∀ x : ScalarSolution univ f a, x.Maximal → x.domain = univ) ∧
    ∃ Φ : Flow ℝ ℝ,
      ∀ a : ℝ, ∀ x : ScalarSolution univ f a, x.Maximal → ∀ t : ℝ, Φ t a = x.curve t := by
  classical
  have hc : ContDiffOn ℝ 1 f univ ∨
      ((univ : Set ℝ) = univ ∧ ∃ K : NNReal, LipschitzWith K f) :=
    Or.inr ⟨rfl,L,hL⟩
  have hl := scalar_local_lipschitz_of_smooth_or_global isOpen_univ hc
  have h (a : ℝ) : ∃ x : ScalarSolution univ f a, x.Maximal := by
    obtain ⟨x,hx,_,_⟩ := scalar_maximal_union hl (scalar_local_exists isOpen_univ hl a (mem_univ a))
    exact ⟨x,hx⟩
  choose x hx using h
  have hdom (a : ℝ) : (x a).domain = univ := scalar_global_maximal_domain hL _ (hx a)
  let Φ : Flow ℝ ℝ := {
    toFun := fun t a => (x a).curve t
    cont' := scalar_global_joint_continuity hL x hdom
    map_add' := by
      intro s t a
      have hs : t ∈ (x a).domain := by rw [hdom]; trivial
      have hh := (scalar_time_translation isOpen_univ hc (x a) (hx a) t hs
        (x ((x a).curve t)) (hx _)).2.1 s (by rw [hdom]; trivial)
      simpa [add_comm s t] using hh.symm
    map_zero' := fun a => (x a).initial }
  refine ⟨fun _ y hy => scalar_global_maximal_domain hL y hy, Φ, ?_⟩
  intro a y hy t
  change (x a).curve t = y.curve t
  exact (scalar_overlap_unique hl (x a) y) ⟨by rw [hdom]; trivial,
    by rw [scalar_global_maximal_domain hL y hy]; trivial⟩

/-- Two actual globally defined scalar trajectories cannot meet if their
initial states differ. This uses uniqueness of translated solutions. -/
theorem scalar_global_no_crossing {I : Set ℝ} {f : ℝ → ℝ}
    (hl : ScalarLocalLipschitz I f) {a b : ℝ}
    (x : ScalarSolution I f a) (y : ScalarSolution I f b)
    (hx : x.domain = univ) (hy : y.domain = univ) (t : ℝ)
    (he : x.curve t = y.curve t) : a = b := by
  let X := (x.shift t (by rw [hx]; trivial)).rebase he
  let Y := y.shift t (by rw [hy]; trivial)
  have hm : -t ∈ X.domain ∩ Y.domain := by
    change (t+(-t) ∈ x.domain) ∧ (t+(-t) ∈ y.domain)
    simp [hx,hy]
  have h := scalar_overlap_unique hl X Y hm
  change x.curve (t+(-t)) = y.curve (t+(-t)) at h
  simpa [x.initial,y.initial] using h

/-- An equilibrium in the valid state domain has a genuine constant
solution on all real times. -/
def scalarEquilibriumSolution {I : Set ℝ} {f : ℝ → ℝ} (a : ℝ)
    (ha : a ∈ I) (he : f a = 0) : ScalarSolution I f a where
  domain := univ
  curve := fun _ => a
  open_domain := isOpen_univ
  ord_domain := ordConnected_univ
  zero_mem := mem_univ _
  initial := rfl
  range_mem := fun _ _ => ha
  ode := fun t _ => by simpa [he] using hasDerivAt_const t a

/-- Math Workspace anchor: h-2af39c17f612d5a5
The full order-preservation and positive-time fixed-point conclusions
for actual globally defined trajectories under the source's C¹ hypothesis.
The equilibrium result is derived using Rolle's theorem, not a given flow. -/
theorem scalar_global_order_and_fixed_points {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 1 f I)
    {a b : ℝ} (x : ScalarSolution I f a) (y : ScalarSolution I f b)
    (hx : x.domain = univ) (hy : y.domain = univ) :
    (a < b → ∀ t : ℝ, x.curve t < y.curve t) ∧
    (∀ τ > 0, x.curve τ = a ↔ f a = 0) := by
  have hl := scalar_local_lipschitz_of_smooth_or_global hI (Or.inl hf)
  have hxc : Continuous x.curve := continuousOn_univ.mp (by simpa [hx] using x.continuousOn)
  have hyc : Continuous y.curve := continuousOn_univ.mp (by simpa [hy] using y.continuousOn)
  constructor
  · intro hab t
    by_contra! h
    let g : ℝ → ℝ := fun s => y.curve s - x.curve s
    have hg : Continuous g := hyc.sub hxc
    have hg0 : 0 ≤ g 0 := by simp [g,x.initial,y.initial,hab.le]
    have hgt : g t ≤ 0 := sub_nonpos.mpr h
    obtain ⟨u,hu⟩ := intermediate_value_univ t 0 hg (show 0 ∈ Icc (g t) (g 0) from ⟨hgt,hg0⟩)
    have he : x.curve u = y.curve u := by dsimp [g] at hu; linarith
    exact hab.ne (scalar_global_no_crossing hl x y hx hy u he)
  · intro τ hτ
    constructor
    · intro ht
      obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_zero (f := x.curve)
        (f' := fun s => f (x.curve s)) hτ hxc.continuousOn
        (x.initial.trans ht.symm) (fun s _ => x.ode s (by rw [hx]; trivial))
      let c := x.curve r
      have hc : c ∈ I := x.range_mem (by rw [hx]; trivial)
      let z := scalarEquilibriumSolution c hc he
      have hac : a = c := scalar_global_no_crossing hl x z hx rfl r rfl
      rw [hac]; exact he
    · intro ha
      have haI : a ∈ I := x.initial ▸ x.range_mem x.zero_mem
      let z := scalarEquilibriumSolution a haI ha
      exact scalar_overlap_unique hl x z ⟨by rw [hx]; trivial,mem_univ τ⟩

end MathLibrary.Dynamics
