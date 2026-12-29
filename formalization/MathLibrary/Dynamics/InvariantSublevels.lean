import MathLibrary.Dynamics.NonlinearSink

open Set Metric Filter
open scoped Topology
namespace MathLibrary.Dynamics
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def LieEnergy (X : E→E) (V : E→ℝ) (x : E) : ℝ := fderiv ℝ V x (X x)

def PosInvariant {U : Set E} {X : E→E} (Φ : C1LocalFlow U X) (K : Set E) : Prop :=
  K⊆U ∧ ∀ x∈K, ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain → Φ.curve (x,t)∈K

theorem posInvariant_global {U : Set E} {X : E→E} (Φ : C1LocalFlow U X) {K : Set E}
    (hK : IsCompact K) (hi : PosInvariant Φ K) (x : E) (hx : x∈K) (t : ℝ) (ht : 0≤t) :
    (x,t)∈Φ.domain ∧ Φ.curve (x,t)∈K := by
  have hd := compact_flow_continues Φ hK hi.1 x (hi.1 hx) (hi.2 x hx) t ht
  exact ⟨hd,hi.2 x hx t ht hd⟩

theorem posInvariant_time_continuous {U : Set E} {X : E→E} (Φ : C1LocalFlow U X) {K : Set E}
    (hK : IsCompact K) (hi : PosInvariant Φ K) (t : ℝ) (ht : 0≤t) :
    ContinuousOn (fun x => Φ.curve (x,t)) K := by
  have hc : ContinuousOn (fun x : E => (x,t)) K := (continuous_id.prodMk continuous_const).continuousOn
  exact Φ.smooth.continuousOn.comp hc (fun x hx => (posInvariant_global Φ hK hi x hx t ht).1)

theorem energy_along_flow_derivative {U : Set E} {X : E→E} (Φ : C1LocalFlow U X)
    (hU : IsOpen U) {V : E→ℝ} (hV : ContDiffOn ℝ 1 V U)
    (x : E) (t : ℝ) (hd : (x,t)∈Φ.domain) :
    HasDerivAt (fun s => V (Φ.curve (x,s))) (LieEnergy X V (Φ.curve (x,t))) t := by
  have h := ((hV.contDiffAt (hU.mem_nhds (Φ.range_mem hd))).differentiableAt (by norm_num)).hasFDerivAt
  exact h.comp_hasDerivAt t (Φ.velocity x t hd)

theorem energy_antitone_segment {U : Set E} {X : E→E} (Φ : C1LocalFlow U X)
    (hU : IsOpen U) {V : E→ℝ} (hV : ContDiffOn ℝ 1 V U)
    (x : E) (t : ℝ) (ht : 0≤t) (hx : x∈U) (hd : (x,t)∈Φ.domain)
    (hLie : ∀ s∈Icc 0 t, LieEnergy X V (Φ.curve (x,s))≤0) :
    AntitoneOn (fun s => V (Φ.curve (x,s))) (Icc 0 t) := by
  have hseg (s : ℝ) (hs : s∈Icc 0 t) : (x,s)∈Φ.domain :=
    (ordConnected_iff.mp (Φ.time_ordConnected x hx)) 0 (Φ.initial_mem x hx) t hd ht hs
  have hdV (s : ℝ) (hs : s∈Icc 0 t) := energy_along_flow_derivative Φ hU hV x s (hseg s hs)
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
  · exact fun s hs => (hdV s hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hdV s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hdV s (interior_subset hs)).deriv]
    exact hLie s (interior_subset hs)

theorem energy_decrease_on_region {U : Set E} {X : E→E} (Φ : C1LocalFlow U X)
    (hU : IsOpen U) {V : E→ℝ} (hV : ContDiffOn ℝ 1 V U)
    {K : Set E} (hK : K⊆U) (hLie : ∀ z∈K, LieEnergy X V z≤0)
    (x : E) (t : ℝ) (ht : 0≤t) (hx : x∈K) (hd : (x,t)∈Φ.domain)
    (hstay : ∀ s∈Icc 0 t, Φ.curve (x,s)∈K) :
    V (Φ.curve (x,t))≤V x := by
  have h := energy_antitone_segment Φ hU hV x t ht (hK hx) hd (fun s hs => hLie _ (hstay s hs))
  have hh := h ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  simpa [Φ.initial x (hK hx)] using hh

def ballSublevel (V : E→ℝ) (p : E) (r a : ℝ) : Set E :=
  closedBall p r ∩ {z | V z≤a}

omit [NormedSpace ℝ E] in
theorem ballSublevel_inside {V : E→ℝ} {p : E} {r a : ℝ}
    (hboundary : ∀ z : E, ‖z-p‖=r → a<V z) : ballSublevel V p r a⊆ball p r := by
  intro z hz
  have h1 : ‖z-p‖≤r := by simpa [mem_closedBall,dist_eq_norm] using hz.1
  rw [mem_ball,dist_eq_norm]
  exact lt_of_le_of_ne h1 (fun he => not_lt_of_ge hz.2 (hboundary z he))

/-- Math Workspace anchor: h-9db2671954e7951b
Sublevel compactness and positive invariance on the actual closed ball,
with a genuine first crossing argument and no assumed global flow. -/
theorem ballSublevel_positiveInvariant [ProperSpace E] {U : Set E} {X : E→E} (Φ : C1LocalFlow U X)
    (hU : IsOpen U) {V : E→ℝ} (hV : ContDiffOn ℝ 1 V U)
    (p : E) (r a : ℝ) (_hr : 0<r) (hball : closedBall p r⊆U)
    (hLie : ∀ z∈closedBall p r, LieEnergy X V z≤0)
    (hboundary : ∀ z : E, ‖z-p‖=r → a<V z) :
    IsCompact (ballSublevel V p r a) ∧ PosInvariant Φ (ballSublevel V p r a) ∧
      ∀ x∈ballSublevel V p r a, ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain ∧ Φ.curve (x,t)∈ballSublevel V p r a := by
  have hClosed : IsClosed (ballSublevel V p r a) :=
    (hV.continuousOn.mono hball).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hK : IsCompact (ballSublevel V p r a) :=
    (isCompact_closedBall p r).of_isClosed_subset hClosed inter_subset_left
  have hi : PosInvariant Φ (ballSublevel V p r a) := by
    refine ⟨inter_subset_left.trans hball,?_⟩
    intro x hx t ht hd
    have hxU := hball hx.1
    have hseg (s : ℝ) (hs : s∈Icc 0 t) : (x,s)∈Φ.domain :=
      (ordConnected_iff.mp (Φ.time_ordConnected x hxU)) 0 (Φ.initial_mem x hxU) t hd ht hs
    let q := fun s : ℝ => ‖Φ.curve (x,s)-p‖
    have hqc : ContinuousOn q (Icc 0 t) :=
      fun s hs => ((Φ.velocity x s (hseg s hs)).sub_const p).continuousAt.norm.continuousWithinAt
    have hq0 : q 0<r := by simpa [q,Φ.initial x hxU,mem_ball,dist_eq_norm] using (ballSublevel_inside hboundary hx)
    have hstay (s : ℝ) (hs : s∈Icc 0 t) : q s<r := by
      by_contra! hbad
      obtain ⟨u,hu,he,hprior⟩ := continuous_first_radius_crossing hs.1
        (hqc.mono (fun z hz => ⟨hz.1,hz.2.trans hs.2⟩)) hq0 hbad
      have huD := hseg u ⟨hu.1,hu.2.trans hs.2⟩
      have hstay' : ∀ v∈Icc 0 u, Φ.curve (x,v)∈closedBall p r := by
        intro v hv
        simpa [q,mem_closedBall,dist_eq_norm] using hprior v hv
      have hE := energy_decrease_on_region Φ hU hV hball hLie x u hu.1 hx.1 huD hstay'
      have hB := hboundary (Φ.curve (x,u)) he
      exact (not_lt_of_ge (hE.trans hx.2)) hB
    have hstay' : ∀ s∈Icc 0 t, Φ.curve (x,s)∈closedBall p r := by
      intro s hs
      simpa [q,mem_closedBall,dist_eq_norm] using (hstay s hs).le
    exact ⟨hstay' t ⟨ht,le_rfl⟩,
      (energy_decrease_on_region Φ hU hV hball hLie x t ht hx.1 hd hstay').trans hx.2⟩
  exact ⟨hK,hi,posInvariant_global Φ hK hi⟩

theorem globalSublevel_positiveInvariant {U : Set E} {X : E→E} (Φ : C1LocalFlow U X)
    (hU : IsOpen U) {V : E→ℝ} (hV : ContDiffOn ℝ 1 V U)
    (a : ℝ) (hLie : ∀ z∈U, LieEnergy X V z≤0) (hK : IsCompact (U∩{z | V z≤a})) :
    PosInvariant Φ (U∩{z | V z≤a}) ∧
      ∀ x∈U∩{z | V z≤a}, ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain ∧ Φ.curve (x,t)∈U∩{z | V z≤a} := by
  have hi : PosInvariant Φ (U∩{z | V z≤a}) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx t ht hd
    have hseg (s : ℝ) (hs : s∈Icc 0 t) : (x,s)∈Φ.domain :=
      (ordConnected_iff.mp (Φ.time_ordConnected x hx.1)) 0 (Φ.initial_mem x hx.1) t hd ht hs
    exact ⟨Φ.range_mem hd,
      (energy_decrease_on_region Φ hU hV (Subset.rfl : U⊆U) hLie x t ht hx.1 hd
        (fun s hs => Φ.range_mem (hseg s hs))).trans hx.2⟩
  exact ⟨hi,posInvariant_global Φ hK hi⟩

def sublevelCounterFlow : C1LocalFlow (univ : Set ℝ) (fun _ => 1) where
  domain := univ
  curve z := z.1+z.2
  open_domain := isOpen_univ
  smooth := (contDiff_fst.add contDiff_snd).contDiffOn
  range_mem := fun _ _ => mem_univ _
  initial_mem := fun _ _ => mem_univ _
  initial := by intro x _; simp
  time_ordConnected := by intro x _; simpa using (ordConnected_univ : OrdConnected (univ : Set ℝ))
  velocity := by intro x t _; simpa using (hasDerivAt_id t).const_add x
  translate_domain := by intro x s _ t; simp
  translate_value := by intro x s t _ _; simp; ring

theorem sublevel_counterexample :
    (∀ x∈({z : ℝ | z^2≤0}), LieEnergy (fun _ : ℝ => 1) (fun z => z^2) x≤0) ∧
    ¬ PosInvariant sublevelCounterFlow {z : ℝ | z^2≤0} := by
  constructor
  · intro x hx
    have hx0 : x=0 := by change x^2≤0 at hx; nlinarith
    subst x
    have h : HasFDerivAt (fun z : ℝ => z^2) (0 : ℝ→L[ℝ] ℝ) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).pow 2).hasFDerivAt
    simp [LieEnergy,h.fderiv]
  · intro hi
    have h := hi.2 0 (by norm_num) 1 (by norm_num) (mem_univ _)
    norm_num [sublevelCounterFlow] at h

end
end MathLibrary.Dynamics
